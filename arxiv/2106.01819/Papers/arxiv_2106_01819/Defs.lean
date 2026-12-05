/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Maciążek, Uzy Smilansky, "Can one
   hear a matrix? Recovering a real symmetric matrix from its spectral data", arXiv:2106.01819,
   https://arxiv.org/abs/2106.01819, DOI: https://doi.org/10.1007/s00023-021-01135-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.BorderedSpectral

/-!
# Core Definitions and Regularity Infrastructure for Matrix Spectral Inversion

This module defines the paper-level mathematical primitives on real symmetric matrices
`A : Matrix (Fin N) (Fin N) ℝ`, built directly on canonical `Matrix`, `EuclideanSpace`,
`Matrix.IsLeadingRegular`, `Matrix.IsBanded`, and `Matrix.symBorderMatrix`:

1. **Sign indicators (`signInd`)**: the `{+1, -1}` sign convention `Sign(x) = +1` for
   `0 ≤ x` and `-1` for `x < 0`.
2. **Leading principal border decompositions and spectral invariants**:
   `leadingBorderVec` (`|a^{(n)}⟩`), `leadingTraceDiff` (`h`),
   `leadingBorderNormSq` (`R^{(n)}`), and `leadingBorderRadius` (`‖a^{(n)}‖`).
3. **Canonical positive-last-coordinate eigenbasis tower**: recursive construction
   `leadingEigenbasisPosLast` of orthonormal eigenbases for all leading principal
   submatrices `A^{(n)}` of a leading regular matrix with strictly positive final eigenvector
   entry, together with canonical sign indicators `leadingSignIndicators`.
4. **Sliding principal minors and pentadiagonal conic forms**:
   `slidingPrincipalSubmatrix` (`M_{k+1}^{(m)}`), `slidingBorderVec`,
   `IsSlidingMinorRegular`, `IsSlidingStepRegular`, `conicFirstForm`,
   `conicInvForm`, and `pentaCommutesCondition`.
5. **Non-vacuity intended-domain witnesses**: regularity of `Matrix.symTridiag N 0 (fun _ ↦ 1)`
   on all sliding minors, concrete `3 × 3`, `4 × 4`, `5 × 5`, and `6 × 6` pentadiagonal witnesses,
   and an explicit non-tridiagonal integer `5 × 5` regular invertible pentadiagonal matrix
   `pentaWitnessFive`.

## Main declarations

* `signInd`, `signInd_def`, `signInd_sq`, `signInd_mul_nonneg`,
  `signInd_eq_div_abs`
* `leadingBorderVec`, `isHermitian_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix`,
  `leadingTraceDiff`, `leadingBorderNormSq`, `leadingBorderRadius`
* `leadingEigenbasisPosLast`, `leadingEigenbasisPosLast_mulVec`,
  `leadingEigenbasisPosLast_last_pos`, `leadingEigenbasisPosLast_unique`,
  `leadingSignIndicators`
* `slidingPrincipalSubmatrix`, `slidingBorderVec`,
  `IsSlidingMinorRegular`, `IsSlidingStepRegular`, `conicFirstForm`,
  `conicInvForm`, `pentaCommutesCondition`,
  `pentaCommutesCondition_iff_commute`
* `isSlidingMinorRegular_symTridiag_zero_one`, `pentaWitnessFive`,
  `pentaWitnessFive_isLeadingRegular`, `pentaWitnessFive_isBanded`

## Source correspondence

* `Inversion.tex` (`arXiv:2106.01819`):
  - `\label{notations}` and `\label{signind}`: `signInd`, `leadingBorderVec`,
    `leadingEigenbasisPosLast`, `leadingSignIndicators`.
  - `\label{find h}` and `\label{radius}`: `leadingTraceDiff`,
    `leadingBorderNormSq`, `leadingBorderRadius`.
  - `\label{subsec:pentaconicsection}` and `\label{penta-degenerate}`:
    `conicFirstForm`, `conicInvForm`, `pentaCommutesCondition`.
  - `\label{sec:optimal}`, and `\label{bigframes}`:
    `slidingPrincipalSubmatrix`, `slidingBorderVec`,
    `IsSlidingMinorRegular`, `IsSlidingStepRegular`.

## Formalization notes

None in the definitions collected here; verified discrepancies in downstream formulas and
algorithms are isolated in `Papers/arxiv_2106_01819/Counterexamples.lean`.
-/

public section

open scoped BigOperators
open Finset Polynomial

namespace Papers.arxiv_2106_01819

open Matrix

/-! ### 1. Sign Indicators -/

section SignInd

/-- The paper's sign indicator taking `+1` for `0 ≤ x` and `-1` for `x < 0`. -/
@[expose] noncomputable def signInd (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem signInd_def (x : ℝ) : signInd x = if 0 ≤ x then 1 else -1 := rfl

theorem signInd_pos_of_nonneg {x : ℝ} (hx : 0 ≤ x) : signInd x = 1 := by
  simp only [signInd_def, hx, ↓reduceIte]

theorem signInd_neg_of_neg {x : ℝ} (hx : x < 0) : signInd x = -1 := by
  simp only [signInd_def, not_le.mpr hx, ↓reduceIte]

@[simp, grind =] theorem signInd_sq (x : ℝ) : signInd x ^ 2 = 1 := by
  rw [signInd_def]
  split_ifs <;> norm_num

@[simp] theorem signInd_mul_self (x : ℝ) : signInd x * signInd x = 1 := by
  rw [← sq, signInd_sq]

theorem signInd_mul_nonneg (x : ℝ) : 0 ≤ signInd x * x := by
  rw [signInd_def]
  split_ifs with h
  · simpa using h
  · nlinarith [not_le.mp h]

theorem signInd_mul_eq_abs (x : ℝ) : signInd x * x = |x| := by
  rw [signInd_def]
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (not_le.mp h)]

theorem signInd_eq_one_or_neg_one (x : ℝ) : signInd x = 1 ∨ signInd x = -1 := by
  rw [signInd_def]
  split_ifs <;> simp

theorem signInd_ne_zero (x : ℝ) : signInd x ≠ 0 := by
  rcases signInd_eq_one_or_neg_one x with h | h <;> simp [h]

theorem signInd_eq_div_abs {x : ℝ} (hx : x ≠ 0) : signInd x = x / |x| := by
  rw [signInd_def]
  split_ifs with h
  · have hpos : 0 < x := lt_of_le_of_ne h hx.symm
    rw [abs_of_pos hpos, div_self hpos.ne']
  · have hneg : x < 0 := not_le.mp h
    rw [abs_of_neg hneg, div_neg, div_self hneg.ne]

end SignInd

/-! ### 2. Leading Border Vector, Trace Differences, and Spectral Traces -/

section LeadingBorder

/-- The upper off-diagonal part `|a^{(n)}⟩` of the `(n + 1)`-th column of `A`. -/
@[expose] def leadingBorderVec {N : ℕ} {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    {n : ℕ} (hn : n + 1 ≤ N) : Fin n → R :=
  fun i ↦ A (Fin.castLE hn i.castSucc) (Fin.castLE hn (Fin.last n))

theorem leadingBorderVec_def {N : ℕ} {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    {n : ℕ} (hn : n + 1 ≤ N) :
    leadingBorderVec A hn =
      fun i ↦ A (Fin.castLE hn i.castSucc) (Fin.castLE hn (Fin.last n)) := rfl

@[simp, grind =] theorem leadingBorderVec_apply {N : ℕ} {R : Type*}
    (A : Matrix (Fin N) (Fin N) R) {n : ℕ} (hn : n + 1 ≤ N) (i : Fin n) :
    leadingBorderVec A hn i = A (Fin.castLE hn i.castSucc) (Fin.castLE hn (Fin.last n)) := rfl

/-- Symmetry decomposes `A^{(n+1)}` as `symBorderMatrix A^{(n)} |a^{(n)}⟩ A_{n,n}`. -/
theorem isSymm_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix {N n : ℕ} {R : Type*}
    {A : Matrix (Fin N) (Fin N) R} (hA : A.IsSymm) (hn : n + 1 ≤ N) :
    A.leadingPrincipalSubmatrix hn =
      symBorderMatrix (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn))
        (leadingBorderVec A hn) (A ⟨n, hn⟩ ⟨n, hn⟩) := by
  have hsub : (A.leadingPrincipalSubmatrix hn).IsSymm :=
    hA.submatrix (Fin.castLE hn)
  have heq := eq_symBorderMatrix_of_isSymm hsub
  have hcast :
      (A.leadingPrincipalSubmatrix hn).leadingPrincipalSubmatrix (Nat.le_succ n) =
        A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) := rfl
  have hvec :
      (fun i : Fin n ↦ A.leadingPrincipalSubmatrix hn i.castSucc (Fin.last n)) =
        leadingBorderVec A hn := rfl
  have hcorn : A.leadingPrincipalSubmatrix hn (Fin.last n) (Fin.last n) = A ⟨n, hn⟩ ⟨n, hn⟩ :=
    rfl
  rwa [hcast, hvec, hcorn] at heq

/-- Hermitian specialization of `isSymm_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix`
over `ℝ`. -/
theorem isHermitian_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix {N n : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hn : n + 1 ≤ N) :
    A.leadingPrincipalSubmatrix hn =
      symBorderMatrix (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn))
        (leadingBorderVec A hn) (A ⟨n, hn⟩ ⟨n, hn⟩) :=
  isSymm_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix (isHermitian_iff_isSymm.mp hA) hn

/-- The trace difference `h = tr A^{(n+1)} - tr A^{(n)}`. -/
@[expose] def leadingTraceDiff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {n : ℕ} (hn : n + 1 ≤ N) :
    ℝ :=
  (A.leadingPrincipalSubmatrix hn).trace -
    (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).trace

theorem leadingTraceDiff_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {n : ℕ} (hn : n + 1 ≤ N) :
    leadingTraceDiff A hn =
      (A.leadingPrincipalSubmatrix hn).trace -
        (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).trace := rfl

/-- The squared Euclidean norm `R^{(n)} = |a^{(n)}|^2` recovered from quadratic traces. -/
@[expose] noncomputable def leadingBorderNormSq {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {n : ℕ}
    (hn : n + 1 ≤ N) : ℝ :=
  ((A.leadingPrincipalSubmatrix hn ^ 2).trace -
    (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) ^ 2).trace -
    leadingTraceDiff A hn ^ 2) / 2

theorem leadingBorderNormSq_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {n : ℕ} (hn : n + 1 ≤ N) :
    leadingBorderNormSq A hn =
      ((A.leadingPrincipalSubmatrix hn ^ 2).trace -
        (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn) ^ 2).trace -
        leadingTraceDiff A hn ^ 2) / 2 := rfl

/-- The Euclidean radius `‖a^{(n)}‖ = √(R^{(n)})`. -/
@[expose] noncomputable def leadingBorderRadius {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {n : ℕ} (hn : n + 1 ≤ N) : ℝ :=
  Real.sqrt (leadingBorderNormSq A hn)

theorem leadingBorderRadius_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {n : ℕ} (hn : n + 1 ≤ N) :
    leadingBorderRadius A hn = Real.sqrt (leadingBorderNormSq A hn) := rfl

theorem leadingBorderRadius_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {n : ℕ} (hn : n + 1 ≤ N) : 0 ≤ leadingBorderRadius A hn :=
  Real.sqrt_nonneg _

theorem isHermitian_trace_eq_sum_eigenvaluesInc {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    A.trace = ∑ k : Fin m, hA.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm k) := by
  rw [hA.trace_eq_sum_eigenvalues]
  let eqv := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let e : Fin m ≃ Fin (Fintype.card (Fin m)) :=
    (finCongr (Fintype.card_fin m)).symm.trans Fin.revPerm
  refine (Equiv.sum_comp (e.trans eqv) fun i ↦ (hA.eigenvalues i : ℝ)).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change ((hA.eigenvalues (eqv (e k)) : ℝ)) = _
  simp [IsHermitian.eigenvalues, IsHermitian.eigenvaluesInc_def, eqv, e]

theorem isHermitian_trace_sq_eq_sum_sq_eigenvaluesInc {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) :
    (A ^ 2).trace =
      ∑ k : Fin m, hA.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm k) ^ 2 := by
  rw [sq, hA.trace_mul_self_eq_sum_sq_eigenvalues₀]
  let e : Fin m ≃ Fin (Fintype.card (Fin m)) :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin m).symm)
  refine (Equiv.sum_comp e (fun i ↦ hA.eigenvalues₀ i ^ 2)).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrev : (Fin.cast (Fintype.card_fin m).symm k).rev = e k :=
    Fin.ext (by simp [e, Fin.val_rev])
  rw [IsHermitian.eigenvaluesInc_def, hrev]

theorem isHermitian_leadingTraceDiff_eq_diag {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hn : n + 1 ≤ N) :
    leadingTraceDiff A hn = A ⟨n, hn⟩ ⟨n, hn⟩ := by
  rw [leadingTraceDiff_def, isHermitian_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix hA hn,
    trace_symBorderMatrix]
  ring

theorem isHermitian_leadingTraceDiff_eq_sum_eigenvaluesInc {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hn : n + 1 ≤ N) :
    leadingTraceDiff A hn =
      (∑ k : Fin (n + 1),
          (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc
            (Fin.cast (Fintype.card_fin (n + 1)).symm k)) -
        ∑ r : Fin n,
          (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).eigenvaluesInc
            (Fin.cast (Fintype.card_fin n).symm r) := by
  rw [leadingTraceDiff_def,
    isHermitian_trace_eq_sum_eigenvaluesInc (hA.leadingPrincipalSubmatrix hn),
    isHermitian_trace_eq_sum_eigenvaluesInc
      (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn))]

theorem isHermitian_leadingBorderNormSq_eq_dotProduct {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hn : n + 1 ≤ N) :
    leadingBorderNormSq A hn = leadingBorderVec A hn ⬝ᵥ leadingBorderVec A hn := by
  rw [leadingBorderNormSq_def, isHermitian_leadingTraceDiff_eq_diag hA hn]
  conv_lhs =>
    arg 1; arg 1; arg 1
    rw [isHermitian_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix hA hn,
      trace_symBorderMatrix_sq]
  ring

theorem isHermitian_leadingBorderNormSq_nonneg {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hn : n + 1 ≤ N) : 0 ≤ leadingBorderNormSq A hn := by
  rw [isHermitian_leadingBorderNormSq_eq_dotProduct hA hn, dotProduct]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

theorem isHermitian_leadingBorderRadius_sq {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hn : n + 1 ≤ N) :
    leadingBorderRadius A hn ^ 2 = leadingBorderNormSq A hn := by
  rw [leadingBorderRadius_def, Real.sq_sqrt (isHermitian_leadingBorderNormSq_nonneg hA hn)]

theorem isHermitian_leadingBorderNormSq_eq_sum_eigenvaluesInc {N n : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hn : n + 1 ≤ N) :
    leadingBorderNormSq A hn =
      ((∑ k : Fin (n + 1),
          (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc
            (Fin.cast (Fintype.card_fin (n + 1)).symm k) ^ 2) -
        (∑ r : Fin n,
          (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).eigenvaluesInc
            (Fin.cast (Fintype.card_fin n).symm r) ^ 2) -
        leadingTraceDiff A hn ^ 2) / 2 := by
  rw [leadingBorderNormSq_def,
    isHermitian_trace_sq_eq_sum_sq_eigenvaluesInc (hA.leadingPrincipalSubmatrix hn),
    isHermitian_trace_sq_eq_sum_sq_eigenvaluesInc
      (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn))]

end LeadingBorder

/-! ### 3. Leading Regularity Spectral Helpers and Canonical Positive-Last Eigenbasis Tower -/

section CanonicalEigenbasis

theorem isLeadingRegular_strictMono_eigenvaluesInc_fin {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hn : n ≤ N) :
    StrictMono (fun k : Fin n ↦
      (hreg.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc
        (Fin.cast (Fintype.card_fin n).symm k)) := by
  intro i j hij
  exact hreg.strictMono_eigenvaluesInc hreg.isHermitian hn hij

theorem isLeadingRegular_leadingEigenvalues_strictInterlacing {N n : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hreg : A.IsLeadingRegular) (hn : n + 1 ≤ N) (i : Fin n) :
    let hAn := hreg.isHermitian.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)
    let hAn1 := hreg.isHermitian.leadingPrincipalSubmatrix hn
    hAn1.eigenvaluesInc (Fin.cast (Fintype.card_fin (n + 1)).symm i.castSucc) <
        hAn.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) ∧
      hAn.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) <
        hAn1.eigenvaluesInc (Fin.cast (Fintype.card_fin (n + 1)).symm i.succ) := by
  have hinter := hreg.isHermitian.stepInterlaces_leadingPrincipalSubmatrix hn
  have hdisj := hreg.disjoint_eigenvaluesInc hreg.isHermitian hn
  have hlt1 := hinter.lt_eigenvaluesInc_of_disjoint hdisj
    (Fin.cast (Fintype.card_fin n).symm i)
  have hlt2 := hinter.eigenvaluesInc_lt_of_disjoint hdisj
    (Fin.cast (Fintype.card_fin n).symm i)
  have hc1 :
      Fin.cast hinter.card_succ_eq (Fin.cast (Fintype.card_fin n).symm i).castSucc =
        Fin.cast (Fintype.card_fin (n + 1)).symm i.castSucc :=
    Fin.ext (by simp)
  have hc2 :
      Fin.cast hinter.card_succ_eq (Fin.cast (Fintype.card_fin n).symm i).succ =
        Fin.cast (Fintype.card_fin (n + 1)).symm i.succ :=
    Fin.ext (by simp)
  rw [hc1] at hlt1
  rw [hc2] at hlt2
  exact ⟨hlt1, hlt2⟩

private noncomputable def leadingEigenbasisPosLastAux {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) :
    (n : ℕ) → ∀ hn : n ≤ N,
      { b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) //
        (∀ i : Fin n,
          A.leadingPrincipalSubmatrix hn *ᵥ ⇑(b i) =
            (hreg.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc
              (Fin.cast (Fintype.card_fin n).symm i) • ⇑(b i)) ∧
        (∀ (hn0 : 0 < n) (i : Fin n),
          0 < ⇑(b i) ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩) }
  | 0 => fun _ ↦
    ⟨EuclideanSpace.basisFun (Fin 0) ℝ, fun i ↦ Fin.elim0 i, fun hn0 _ ↦ by omega⟩
  | k + 1 => fun hk ↦ by
    let hk0 : k ≤ N := Nat.le_of_succ_le hk
    let prev := leadingEigenbasisPosLastAux hreg k hk0
    let hbPrev := prev.2.1
    let An := A.leadingPrincipalSubmatrix hk0
    let hAn := hreg.isHermitian.leadingPrincipalSubmatrix hk0
    let An1 := A.leadingPrincipalSubmatrix hk
    let hAn1 := hreg.isHermitian.leadingPrincipalSubmatrix hk
    let lam : Fin k → ℝ := fun r ↦ hAn.eigenvaluesInc (Fin.cast (Fintype.card_fin k).symm r)
    let mu : Fin (k + 1) → ℝ :=
      fun j ↦ hAn1.eigenvaluesInc (Fin.cast (Fintype.card_fin (k + 1)).symm j)
    have hmu : Function.Injective mu :=
      (isLeadingRegular_strictMono_eigenvaluesInc_fin hreg hk).injective
    have hdisj : ∀ j r, mu j ≠ lam r := fun j r heq ↦
      hreg.ne_eigenvaluesInc hreg.isHermitian hk
        (Fin.cast (Fintype.card_fin k).symm r)
        (Fin.cast (Fintype.card_fin (k + 1)).symm j) heq.symm
    have hborder : An1 = symBorderMatrix An (leadingBorderVec A hk) (A ⟨k, hk⟩ ⟨k, hk⟩) :=
      isHermitian_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix hreg.isHermitian hk
    have hM : (symBorderMatrix An (leadingBorderVec A hk) (A ⟨k, hk⟩ ⟨k, hk⟩)).IsHermitian :=
      hborder ▸ hAn1
    have heig : ∀ j : Fin (Fintype.card (Fin (k + 1))),
        hM.eigenvaluesInc j = mu (Fin.cast (Fintype.card_fin (k + 1)) j) := fun j ↦ by
      have heq_eig := IsHermitian.eigenvaluesInc_congr hborder hAn1 hM
      rw [← heq_eig]
      rfl
    have hexU := existsUnique_orthonormalBasis_last_pos_of_disjoint
      hAn hbPrev hmu hdisj hM heig
    let wb := Classical.choose hexU.exists
    have hwb := Classical.choose_spec hexU.exists
    refine ⟨wb, fun i ↦ ?_, fun _ i ↦ ?_⟩
    · change An1 *ᵥ ⇑(wb i) = mu i • ⇑(wb i)
      rw [hborder]
      exact (hwb i).1
    · exact (hwb i).2

/-- Canonical orthonormal eigenbasis of `A^{(n)}` for a leading regular real symmetric matrix `A`,
recursively normalized so every eigenvector of `A^{(n)}` (`n ≥ 1`) has strictly positive last
coordinate. -/
noncomputable def leadingEigenbasisPosLast {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (n : ℕ) (hn : n ≤ N) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (leadingEigenbasisPosLastAux hreg n hn).1

theorem leadingEigenbasisPosLast_mulVec {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hn : n ≤ N) (i : Fin n) :
    A.leadingPrincipalSubmatrix hn *ᵥ ⇑(leadingEigenbasisPosLast hreg n hn i) =
      (hreg.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc
        (Fin.cast (Fintype.card_fin n).symm i) •
        ⇑(leadingEigenbasisPosLast hreg n hn i) :=
  (leadingEigenbasisPosLastAux hreg n hn).2.1 i

theorem leadingEigenbasisPosLast_last_pos {N k : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hk : k + 1 ≤ N) (i : Fin (k + 1)) :
    0 < ⇑(leadingEigenbasisPosLast hreg (k + 1) hk i) (Fin.last k) :=
  (leadingEigenbasisPosLastAux hreg (k + 1) hk).2.2 (Nat.succ_pos k) i

theorem leadingEigenbasisPosLast_unique {N k : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hk : k + 1 ≤ N)
    (wb : OrthonormalBasis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin (k + 1))))
    (hmul : ∀ i : Fin (k + 1),
      A.leadingPrincipalSubmatrix hk *ᵥ ⇑(wb i) =
        (hreg.isHermitian.leadingPrincipalSubmatrix hk).eigenvaluesInc
          (Fin.cast (Fintype.card_fin (k + 1)).symm i) • ⇑(wb i))
    (hpos : ∀ i : Fin (k + 1), 0 < ⇑(wb i) (Fin.last k)) :
    wb = leadingEigenbasisPosLast hreg (k + 1) hk := by
  have hk0 : k ≤ N := Nat.le_of_succ_le hk
  let hAn := hreg.isHermitian.leadingPrincipalSubmatrix hk0
  let hAn1 := hreg.isHermitian.leadingPrincipalSubmatrix hk
  let lam : Fin k → ℝ := fun r ↦ hAn.eigenvaluesInc (Fin.cast (Fintype.card_fin k).symm r)
  let mu : Fin (k + 1) → ℝ :=
    fun j ↦ hAn1.eigenvaluesInc (Fin.cast (Fintype.card_fin (k + 1)).symm j)
  have hmu : Function.Injective mu :=
    (isLeadingRegular_strictMono_eigenvaluesInc_fin hreg hk).injective
  have hdisj : ∀ j r, mu j ≠ lam r := fun j r heq ↦
    hreg.ne_eigenvaluesInc hreg.isHermitian hk
      (Fin.cast (Fintype.card_fin k).symm r)
      (Fin.cast (Fintype.card_fin (k + 1)).symm j) heq.symm
  have hborder :=
    isHermitian_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix hreg.isHermitian hk
  have hM : (symBorderMatrix (A.leadingPrincipalSubmatrix hk0) (leadingBorderVec A hk)
      (A ⟨k, hk⟩ ⟨k, hk⟩)).IsHermitian := hborder ▸ hAn1
  have heig : ∀ j : Fin (Fintype.card (Fin (k + 1))),
      hM.eigenvaluesInc j = mu (Fin.cast (Fintype.card_fin (k + 1)) j) := fun j ↦ by
    have heq_eig := IsHermitian.eigenvaluesInc_congr hborder hAn1 hM
    rw [← heq_eig]
    rfl
  have hexU := existsUnique_orthonormalBasis_last_pos_of_disjoint
    hAn (leadingEigenbasisPosLast_mulVec hreg hk0) hmu hdisj hM heig
  have hwb1 : ∀ j : Fin (k + 1),
      symBorderMatrix (A.leadingPrincipalSubmatrix hk0) (leadingBorderVec A hk)
          (A ⟨k, hk⟩ ⟨k, hk⟩) *ᵥ ⇑(wb j) =
        mu j • ⇑(wb j) ∧ 0 < ⇑(wb j) (Fin.last k) := fun j ↦
    ⟨hborder ▸ hmul j, hpos j⟩
  have hwb2 : ∀ j : Fin (k + 1),
      symBorderMatrix (A.leadingPrincipalSubmatrix hk0) (leadingBorderVec A hk)
          (A ⟨k, hk⟩ ⟨k, hk⟩) *ᵥ ⇑(leadingEigenbasisPosLast hreg (k + 1) hk j) =
        mu j • ⇑(leadingEigenbasisPosLast hreg (k + 1) hk j) ∧
          0 < ⇑(leadingEigenbasisPosLast hreg (k + 1) hk j) (Fin.last k) := fun j ↦
    ⟨hborder ▸ leadingEigenbasisPosLast_mulVec hreg hk j,
      leadingEigenbasisPosLast_last_pos hreg hk j⟩
  exact hexU.unique hwb1 hwb2

theorem leadingEigenbasisPosLast_fin_one {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (h1 : 1 ≤ N) :
    ⇑(leadingEigenbasisPosLast hreg 1 h1 0) = fun _ : Fin 1 ↦ 1 := by
  let b1 := leadingEigenbasisPosLast hreg 1 h1
  have hnorm : ‖b1 0‖ = 1 := b1.orthonormal.1 0
  have hsq : (⇑(b1 0) 0) ^ 2 = 1 := by
    have hn2 : ‖b1 0‖ ^ 2 = ∑ i : Fin 1, ‖⇑(b1 0) i‖ ^ 2 := EuclideanSpace.norm_sq_eq (b1 0)
    rw [hnorm, one_pow, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hn2
    exact hn2.symm
  have hpos : 0 < ⇑(b1 0) 0 := leadingEigenbasisPosLast_last_pos hreg h1 0
  have heq1 : ⇑(b1 0) 0 = 1 := by nlinarith
  ext i
  rw [Subsingleton.elim i 0]
  exact heq1

/-- Canonical sign indicators `{ s^{(n)}_r }` of `|a^{(n)}⟩` with respect to
`leadingEigenbasisPosLast`. -/
@[expose] noncomputable def leadingSignIndicators {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) {n : ℕ} (hn : n + 1 ≤ N) : Fin n → ℝ :=
  fun r ↦ signInd
    (leadingBorderVec A hn ⬝ᵥ ⇑(leadingEigenbasisPosLast hreg n (Nat.le_of_succ_le hn) r))

theorem leadingSignIndicators_def {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hn : n + 1 ≤ N) :
    leadingSignIndicators hreg hn = fun r ↦ signInd
      (leadingBorderVec A hn ⬝ᵥ ⇑(leadingEigenbasisPosLast hreg n (Nat.le_of_succ_le hn) r)) :=
  rfl

@[simp, grind =] theorem leadingSignIndicators_apply {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hn : n + 1 ≤ N) (r : Fin n) :
    leadingSignIndicators hreg hn r = signInd
      (leadingBorderVec A hn ⬝ᵥ ⇑(leadingEigenbasisPosLast hreg n (Nat.le_of_succ_le hn) r)) :=
  rfl

theorem leadingSignIndicators_sq {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hn : n + 1 ≤ N) (r : Fin n) :
    leadingSignIndicators hreg hn r ^ 2 = 1 :=
  signInd_sq _

theorem leadingSignIndicators_ne_zero {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hn : n + 1 ≤ N) (r : Fin n) :
    leadingSignIndicators hreg hn r ≠ 0 :=
  signInd_ne_zero _

theorem leadingSignIndicators_mul_dotProduct_nonneg {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hn : n + 1 ≤ N) (r : Fin n) :
    0 ≤ leadingSignIndicators hreg hn r *
      (leadingBorderVec A hn ⬝ᵥ ⇑(leadingEigenbasisPosLast hreg n (Nat.le_of_succ_le hn) r)) :=
  signInd_mul_nonneg _

end CanonicalEigenbasis

/-! ### 4. Sliding Principal Minors and Pentadiagonal Conic Forms -/

section SlidingAndConics

/-- The `m × m` contiguous principal submatrix of `A` starting at `(k, k)` (`M_{k+1}^{(m)}` in
one-based indexing). -/
@[expose] def slidingPrincipalSubmatrix {N : ℕ} {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    (k m : ℕ) (hkm : k + m ≤ N) : Matrix (Fin m) (Fin m) R :=
  A.submatrix (fun i ↦ ⟨k + i.1, by omega⟩) (fun j ↦ ⟨k + j.1, by omega⟩)

theorem slidingPrincipalSubmatrix_def {N : ℕ} {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    (k m : ℕ) (hkm : k + m ≤ N) :
    slidingPrincipalSubmatrix A k m hkm =
      A.submatrix (fun i ↦ ⟨k + i.1, by omega⟩) (fun j ↦ ⟨k + j.1, by omega⟩) := rfl

@[simp, grind =] theorem slidingPrincipalSubmatrix_apply {N : ℕ} {R : Type*}
    (A : Matrix (Fin N) (Fin N) R) (k m : ℕ) (hkm : k + m ≤ N) (i j : Fin m) :
    slidingPrincipalSubmatrix A k m hkm i j = A ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩ := rfl

theorem isSymm_slidingPrincipalSubmatrix {N k m : ℕ} {R : Type*}
    {A : Matrix (Fin N) (Fin N) R} (hA : A.IsSymm) (hkm : k + m ≤ N) :
    (slidingPrincipalSubmatrix A k m hkm).IsSymm := by
  ext i j
  simp only [transpose_apply, slidingPrincipalSubmatrix_apply]
  exact hA.apply _ _

theorem isHermitian_slidingPrincipalSubmatrix {N k m : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hkm : k + m ≤ N) :
    (slidingPrincipalSubmatrix A k m hkm).IsHermitian :=
  isSymm_slidingPrincipalSubmatrix (isHermitian_iff_isSymm.mp hA) hkm

theorem slidingPrincipalSubmatrix_zero_eq_leading {N m : ℕ} {R : Type*}
    (A : Matrix (Fin N) (Fin N) R) (hm : m ≤ N) :
    slidingPrincipalSubmatrix A 0 m (by omega) = A.leadingPrincipalSubmatrix hm := by
  ext i j
  simp only [slidingPrincipalSubmatrix_apply, leadingPrincipalSubmatrix_apply]
  congr 1 <;> exact Fin.ext (by simp)

/-- The off-diagonal border vector of the sliding minor `M_{k+1}^{(m+1)}` extending `M_{k+1}^{(m)}`.
-/
@[expose] def slidingBorderVec {N : ℕ} {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    (k m : ℕ) (hkm : k + (m + 1) ≤ N) : Fin m → R :=
  fun i ↦ A ⟨k + i.1, by omega⟩ ⟨k + m, by omega⟩

theorem slidingBorderVec_def {N : ℕ} {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    (k m : ℕ) (hkm : k + (m + 1) ≤ N) :
    slidingBorderVec A k m hkm = fun i ↦ A ⟨k + i.1, by omega⟩ ⟨k + m, by omega⟩ := rfl

@[simp, grind =] theorem slidingBorderVec_apply {N : ℕ} {R : Type*}
    (A : Matrix (Fin N) (Fin N) R) (k m : ℕ) (hkm : k + (m + 1) ≤ N) (i : Fin m) :
    slidingBorderVec A k m hkm i = A ⟨k + i.1, by omega⟩ ⟨k + m, by omega⟩ := rfl

theorem isHermitian_slidingPrincipalSubmatrix_succ_eq_symBorderMatrix {N k m : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian) (hkm : k + (m + 1) ≤ N) :
    slidingPrincipalSubmatrix A k (m + 1) hkm =
      symBorderMatrix (slidingPrincipalSubmatrix A k m (by omega))
        (slidingBorderVec A k m hkm) (A ⟨k + m, by omega⟩ ⟨k + m, by omega⟩) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp [slidingPrincipalSubmatrix_apply]
  · simp only [symBorderMatrix_apply_last_castSucc, slidingBorderVec_apply,
      slidingPrincipalSubmatrix_apply, Fin.val_last, Fin.val_castSucc]
    exact (isHermitian_iff_isSymm.mp hA).apply _ _
  · simp [slidingPrincipalSubmatrix_apply]
  · simp [slidingPrincipalSubmatrix_apply]

/-- Removing the first row and column of `M_{k+1}^{(m+1)}` yields `M_{k+2}^{(m)}`. -/
theorem slidingPrincipalSubmatrix_trailing_eq {N k m : ℕ} {R : Type*}
    (A : Matrix (Fin N) (Fin N) R) (hkm : k + (m + 1) ≤ N) :
    (slidingPrincipalSubmatrix A k (m + 1) hkm).submatrix Fin.succ Fin.succ =
      slidingPrincipalSubmatrix A (k + 1) m (by omega) := by
  ext i j
  simp [slidingPrincipalSubmatrix_apply, Fin.val_succ, add_assoc, add_comm 1]

/-- Every sliding principal submatrix of a `(d, d)`-banded matrix is `(d, d)`-banded. -/
theorem isBanded_slidingPrincipalSubmatrix {N k m d : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin N) (Fin N) R} (hA : A.IsBanded d d) (hkm : k + m ≤ N) :
    (slidingPrincipalSubmatrix A k m hkm).IsBanded d d := by
  intro i j hgt
  rw [slidingPrincipalSubmatrix_apply]
  exact hA ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩ (by dsimp; omega)

/-- For a `(d, d)`-banded matrix, `slidingBorderVec A k m hkm i = 0` whenever `i.1 + d < m`. -/
theorem isBanded_slidingBorderVec_eq_zero {N k m d : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin N) (Fin N) R} (hA : A.IsBanded d d) (hkm : k + (m + 1) ≤ N)
    {i : Fin m} (hi : i.1 + d < m) :
    slidingBorderVec A k m hkm i = 0 := by
  rw [slidingBorderVec_apply]
  exact hA ⟨k + i.1, by omega⟩ ⟨k + m, by omega⟩ (by dsimp; omega)

/-- Leading regularity on all sliding principal minors of size `m`. -/
@[expose] def IsSlidingMinorRegular {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) : Prop :=
  A.IsHermitian ∧
    ∀ (k : ℕ) (hkm : k + m ≤ N), (slidingPrincipalSubmatrix A k m hkm).IsLeadingRegular

theorem isSlidingMinorRegular_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) :
    IsSlidingMinorRegular A m ↔
      A.IsHermitian ∧
        ∀ (k : ℕ) (hkm : k + m ≤ N), (slidingPrincipalSubmatrix A k m hkm).IsLeadingRegular :=
  Iff.rfl

@[simp, grind =] theorem isSlidingMinorRegular_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) :
    IsSlidingMinorRegular A m ↔
      A.IsHermitian ∧
        ∀ (k : ℕ) (hkm : k + m ≤ N), (slidingPrincipalSubmatrix A k m hkm).IsLeadingRegular :=
  Iff.rfl

/-- Single-step spectral regularity across all sliding minors from size `m` to `m + 1`:
each `M_{k+1}^{(m)}` has simple spectrum disjoint from `σ(M_{k+1}^{(m+1)})`. -/
@[expose] def IsSlidingStepRegular {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) : Prop :=
  A.IsHermitian ∧
    ∀ (k : ℕ) (hkm : k + (m + 1) ≤ N),
      let hk0 : k + m ≤ N := by omega
      ∃ (h0 : (slidingPrincipalSubmatrix A k m hk0).IsHermitian)
        (h1 : (slidingPrincipalSubmatrix A k (m + 1) hkm).IsHermitian),
        StrictMono h0.eigenvaluesInc ∧
        StrictMono h1.eigenvaluesInc ∧
        Disjoint (Set.range h0.eigenvaluesInc) (Set.range h1.eigenvaluesInc)

theorem isSlidingStepRegular_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (m : ℕ) :
    IsSlidingStepRegular A m ↔
      A.IsHermitian ∧
        ∀ (k : ℕ) (hkm : k + (m + 1) ≤ N),
          let hk0 : k + m ≤ N := by omega
          ∃ (h0 : (slidingPrincipalSubmatrix A k m hk0).IsHermitian)
            (h1 : (slidingPrincipalSubmatrix A k (m + 1) hkm).IsHermitian),
            StrictMono h0.eigenvaluesInc ∧
            StrictMono h1.eigenvaluesInc ∧
            Disjoint (Set.range h0.eigenvaluesInc) (Set.range h1.eigenvaluesInc) :=
  Iff.rfl

theorem IsSlidingMinorRegular.isSlidingStepRegular {N m : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : IsSlidingMinorRegular A (m + 1)) : IsSlidingStepRegular A m := by
  refine ⟨hreg.1, fun k hkm ↦ ?_⟩
  have hmk : (slidingPrincipalSubmatrix A k (m + 1) hkm).IsLeadingRegular := hreg.2 k hkm
  have h1 := hmk.isHermitian
  have hlead :
      (slidingPrincipalSubmatrix A k (m + 1) hkm).leadingPrincipalSubmatrix (Nat.le_succ m) =
        slidingPrincipalSubmatrix A k m (by omega) := rfl
  have h0_lead :
      ((slidingPrincipalSubmatrix A k (m + 1) hkm).leadingPrincipalSubmatrix
        (Nat.le_succ m)).IsHermitian := h1.leadingPrincipalSubmatrix (Nat.le_succ m)
  have h0 : (slidingPrincipalSubmatrix A k m (by omega)).IsHermitian := hlead ▸ h0_lead
  have heig_congr : h0_lead.eigenvaluesInc = h0.eigenvaluesInc :=
    IsHermitian.eigenvaluesInc_congr hlead h0_lead h0
  refine ⟨h0, h1, ?_, hmk.strictMono_eigenvaluesInc h1 le_rfl, ?_⟩
  · rw [← heig_congr]
    exact hmk.strictMono_eigenvaluesInc h1 (Nat.le_succ m)
  · rw [← heig_congr]
    exact hmk.disjoint_eigenvaluesInc h1 (le_rfl : m + 1 ≤ m + 1)

/-- The `2 × 2` quadratic-form matrix `Q₁` of the first pentadiagonal conic section:
`[[A_{n-2,n-2} + h, A_{n-2,n-1}], [A_{n-2,n-1}, A_{n-1,n-1} + h]]`. -/
@[expose] def conicFirstForm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {n : ℕ}
    (hn : n + 1 ≤ N) (h2 : 2 ≤ n) : Matrix (Fin 2) (Fin 2) ℝ :=
  let h := A ⟨n, hn⟩ ⟨n, hn⟩
  Matrix.of fun i j : Fin 2 ↦
    let i' : Fin N := ⟨n - 2 + i.1, by omega⟩
    let j' : Fin N := ⟨n - 2 + j.1, by omega⟩
    if i = j then A i' j' + h else A i' j'

theorem conicFirstForm_def {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hn : n + 1 ≤ N) (h2 : 2 ≤ n) :
    conicFirstForm A hn h2 =
      let h := A ⟨n, hn⟩ ⟨n, hn⟩
      Matrix.of fun i j : Fin 2 ↦
        let i' : Fin N := ⟨n - 2 + i.1, by omega⟩
        let j' : Fin N := ⟨n - 2 + j.1, by omega⟩
        if i = j then A i' j' + h else A i' j' := rfl

@[simp, grind =] theorem conicFirstForm_apply {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hn : n + 1 ≤ N) (h2 : 2 ≤ n) (i j : Fin 2) :
    conicFirstForm A hn h2 i j =
      (if i = j then A ⟨n - 2 + i.1, by omega⟩ ⟨n - 2 + j.1, by omega⟩ + A ⟨n, hn⟩ ⟨n, hn⟩
       else A ⟨n - 2 + i.1, by omega⟩ ⟨n - 2 + j.1, by omega⟩) := rfl

/-- The `2 × 2` quadratic-form matrix `Q₂` of the second pentadiagonal conic section, given by the
bottom-right `2 × 2` block of `(A^{(n)})⁻¹`. -/
@[expose] noncomputable def conicInvForm {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {n : ℕ}
    (hn : n ≤ N) (h2 : 2 ≤ n) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    (A.leadingPrincipalSubmatrix hn)⁻¹ ⟨n - 2 + i.1, by omega⟩ ⟨n - 2 + j.1, by omega⟩

theorem conicInvForm_def {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hn : n ≤ N) (h2 : 2 ≤ n) :
    conicInvForm A hn h2 = Matrix.of fun i j : Fin 2 ↦
      (A.leadingPrincipalSubmatrix hn)⁻¹ ⟨n - 2 + i.1, by omega⟩ ⟨n - 2 + j.1, by omega⟩ := rfl

@[simp, grind =] theorem conicInvForm_apply {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hn : n ≤ N) (h2 : 2 ≤ n) (i j : Fin 2) :
    conicInvForm A hn h2 i j =
      (A.leadingPrincipalSubmatrix hn)⁻¹ ⟨n - 2 + i.1, by omega⟩ ⟨n - 2 + j.1, by omega⟩ := rfl

/-- Algebraic commutativity expression `α * β̃ - α̃ * β + γ̃ * β - γ * β̃ = 0` for the
pentadiagonal conic forms `Q₁ = conicFirstForm A hn h2` and `Q₂ = conicInvForm A _ h2`. -/
@[expose] noncomputable def pentaCommutesCondition {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) {n : ℕ}
    (hn : n + 1 ≤ N) (h2 : 2 ≤ n) : Prop :=
  let Q₁ := conicFirstForm A hn h2
  let Q₂ := conicInvForm A (Nat.le_of_succ_le hn) h2
  Q₁ 0 0 * Q₂ 0 1 - Q₂ 0 0 * Q₁ 0 1 + Q₂ 1 1 * Q₁ 0 1 - Q₁ 1 1 * Q₂ 0 1 = 0

theorem pentaCommutesCondition_def {N n : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (hn : n + 1 ≤ N) (h2 : 2 ≤ n) :
    pentaCommutesCondition A hn h2 ↔
      let Q₁ := conicFirstForm A hn h2
      let Q₂ := conicInvForm A (Nat.le_of_succ_le hn) h2
      Q₁ 0 0 * Q₂ 0 1 - Q₂ 0 0 * Q₁ 0 1 + Q₂ 1 1 * Q₁ 0 1 - Q₁ 1 1 * Q₂ 0 1 = 0 := Iff.rfl

theorem pentaCommutesCondition_iff_commute {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hn : n + 1 ≤ N) (h2 : 2 ≤ n) :
    pentaCommutesCondition A hn h2 ↔
      Commute (conicFirstForm A hn h2) (conicInvForm A (Nat.le_of_succ_le hn) h2) := by
  have hsymmA : A.IsSymm := isHermitian_iff_isSymm.mp hA
  have hsymm1 : (conicFirstForm A hn h2).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hsymmA.apply]
  have hsymm2 : (conicInvForm A (Nat.le_of_succ_le hn) h2).IsSymm := by
    have hinv : ((A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn))⁻¹).IsSymm :=
      IsSymm.inv (hsymmA.submatrix (Fin.castLE (Nat.le_of_succ_le hn)))
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hinv.apply]
  let Q₁ := conicFirstForm A hn h2
  let Q₂ := conicInvForm A (Nat.le_of_succ_le hn) h2
  have h10 : Q₁ 1 0 = Q₁ 0 1 := hsymm1.apply 0 1
  have h20 : Q₂ 1 0 = Q₂ 0 1 := hsymm2.apply 0 1
  change Q₁ 0 0 * Q₂ 0 1 - Q₂ 0 0 * Q₁ 0 1 + Q₂ 1 1 * Q₁ 0 1 - Q₁ 1 1 * Q₂ 0 1 = 0 ↔
    Q₁ * Q₂ = Q₂ * Q₁
  constructor
  · intro h
    ext i j
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, h20]
    · ring
    · linarith
    · linarith
    · ring
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h01
    linarith

end SlidingAndConics

/-! ### 5. Non-Vacuity Intended-Domain Witnesses -/

section Witnesses

/-- Every sliding principal submatrix of `symTridiag N a b` is again a `symTridiag` matrix. -/
theorem slidingPrincipalSubmatrix_symTridiag {N k m : ℕ} (hkm : k + m ≤ N)
    (a : Fin N → ℝ) (b : Fin (N - 1) → ℝ) :
    slidingPrincipalSubmatrix (symTridiag N a b) k m hkm =
      symTridiag m (fun i ↦ a ⟨k + i.1, by omega⟩) (fun i ↦ b ⟨k + i.1, by omega⟩) := by
  ext i j
  simp only [slidingPrincipalSubmatrix_apply, symTridiag_def, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hij' : (⟨k + i.1, by omega⟩ : Fin N) ≠ ⟨k + j.1, by omega⟩ := fun h ↦
      hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
    simp only [hij, hij', ↓reduceIte]
    by_cases h1 : i.1 + 1 = j.1
    · have h1' : (k + i.1) + 1 = k + j.1 := by omega
      simp [h1, h1']
    · have h1' : ¬ ((k + i.1) + 1 = k + j.1) := by omega
      by_cases h2 : j.1 + 1 = i.1
      · have h2' : (k + j.1) + 1 = k + i.1 := by omega
        simp [h1, h1', h2, h2']
      · have h2' : ¬ ((k + j.1) + 1 = k + i.1) := by omega
        simp [h1, h1', h2, h2']

/-- `symTridiag N 0 (fun _ ↦ 1)` is `IsSlidingMinorRegular N m` for all `N` and `m`. -/
theorem isSlidingMinorRegular_symTridiag_zero_one (N m : ℕ) :
    IsSlidingMinorRegular (symTridiag N 0 (fun _ ↦ 1)) m := by
  refine ⟨isHermitian_symTridiag N 0 (fun _ ↦ 1), fun k hkm ↦ ?_⟩
  rw [slidingPrincipalSubmatrix_symTridiag hkm]
  exact isLeadingRegular_symTridiag_of_ne_zero _ _ fun _ ↦ one_ne_zero

/-- Concrete regular pentadiagonal witnesses (`3 × 3`, `4 × 4`, `5 × 5`, `6 × 6`) inside
`bandedSymmSubmodule N 2` satisfying both leading and sliding regularity. -/
theorem regular_banded_witnesses_three_to_six :
    ∀ N ∈ ({3, 4, 5, 6} : Finset ℕ),
      let J := symTridiag N 0 (fun _ ↦ 1)
      let Js : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) :=
        ⟨J, Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_symTridiag N 0 (fun _ ↦ 1))⟩
      Js ∈ bandedSymmSubmodule N 2 ∧ J.IsLeadingRegular ∧ IsSlidingMinorRegular J 3 := fun N _ ↦
  ⟨symTridiag_mem_bandedSymmSubmodule (by decide) 0 (fun _ ↦ 1),
    isLeadingRegular_symTridiag_zero_one N,
    isSlidingMinorRegular_symTridiag_zero_one N 3⟩

/-- Concrete all-integer `5 × 5` non-tridiagonal regular invertible pentadiagonal matrix whose
`4 × 4` leading minor has commuting conic matrices `Q₁` and `Q₂` yet only two conic solutions. -/
@[expose] def pentaWitnessFive : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    match i.1, j.1 with
    | 0, 0 => 3 | 0, 1 => 1 | 0, 2 => 1
    | 1, 0 => 1 | 1, 1 => 5 | 1, 2 => 1 | 1, 3 => 1
    | 2, 0 => 1 | 2, 1 => 1 | 2, 4 => 2
    | 3, 1 => 1 | 3, 4 => 1
    | 4, 2 => 2 | 4, 3 => 1
    | _, _ => 0

theorem pentaWitnessFive_def :
    pentaWitnessFive = Matrix.of fun i j : Fin 5 ↦
      match i.1, j.1 with
      | 0, 0 => 3 | 0, 1 => 1 | 0, 2 => 1
      | 1, 0 => 1 | 1, 1 => 5 | 1, 2 => 1 | 1, 3 => 1
      | 2, 0 => 1 | 2, 1 => 1 | 2, 4 => 2
      | 3, 1 => 1 | 3, 4 => 1
      | 4, 2 => 2 | 4, 3 => 1
      | _, _ => 0 := rfl

@[simp, grind =] theorem pentaWitnessFive_apply (i j : Fin 5) :
    pentaWitnessFive i j =
      match i.1, j.1 with
      | 0, 0 => 3 | 0, 1 => 1 | 0, 2 => 1
      | 1, 0 => 1 | 1, 1 => 5 | 1, 2 => 1 | 1, 3 => 1
      | 2, 0 => 1 | 2, 1 => 1 | 2, 4 => 2
      | 3, 1 => 1 | 3, 4 => 1
      | 4, 2 => 2 | 4, 3 => 1
      | _, _ => 0 := rfl

theorem pentaWitnessFive_isHermitian : pentaWitnessFive.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem pentaWitnessFive_isBanded :
    pentaWitnessFive.IsBanded 2 2 ∧ ¬ pentaWitnessFive.IsBanded 1 1 := by
  refine ⟨fun i j hgt ↦ ?_, fun h1 ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · have h02 : pentaWitnessFive 0 2 = 0 := h1 0 2 (by decide)
    simp at h02

private lemma C_two_eq : (C (2 : ℝ) : ℝ[X]) = 2 := map_ofNat C 2
private lemma C_three_eq : (C (3 : ℝ) : ℝ[X]) = 3 := map_ofNat C 3
private lemma C_five_eq : (C (5 : ℝ) : ℝ[X]) = 5 := map_ofNat C 5
private lemma C_nine_eq : (C (9 : ℝ) : ℝ[X]) = 9 := map_ofNat C 9

private lemma charmatrix_pentaWitnessFive_entry (i j : Fin 5) :
    pentaWitnessFive.charmatrix i j =
      match i.1, j.1 with
      | 0, 0 => X - 3 | 0, 1 => -1 | 0, 2 => -1
      | 1, 0 => -1 | 1, 1 => X - 5 | 1, 2 => -1 | 1, 3 => -1
      | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => X | 2, 4 => -2
      | 3, 1 => -1 | 3, 3 => X | 3, 4 => -1
      | 4, 2 => -2 | 4, 3 => -1 | 4, 4 => X
      | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [charmatrix, pentaWitnessFive_apply, C_two_eq, C_three_eq, C_five_eq]

private lemma charmatrix_leading_pentaWitnessFive {n : ℕ} (hn : n ≤ 5) (i j : Fin n) :
    (pentaWitnessFive.leadingPrincipalSubmatrix hn).charmatrix i j =
      pentaWitnessFive.charmatrix (Fin.castLE hn i) (Fin.castLE hn j) := by
  by_cases hij : i = j
  · subst hij
    simp [charmatrix_apply_eq]
  · have hne : Fin.castLE hn i ≠ Fin.castLE hn j := fun h ↦ hij (Fin.castLE_injective hn h)
    simp [hij, hne]

private lemma det_fin_three_eq {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R)
    {a00 a01 a02 a10 a11 a12 a20 a21 a22 : R}
    (h00 : A 0 0 = a00) (h01 : A 0 1 = a01) (h02 : A 0 2 = a02)
    (h10 : A 1 0 = a10) (h11 : A 1 1 = a11) (h12 : A 1 2 = a12)
    (h20 : A 2 0 = a20) (h21 : A 2 1 = a21) (h22 : A 2 2 = a22) :
    A.det = a00 * a11 * a22 + a01 * a12 * a20 + a02 * a10 * a21 -
      a02 * a11 * a20 - a01 * a10 * a22 - a00 * a12 * a21 := by
  rw [det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  ring

private lemma pentaWitnessFive_charpoly_one :
    (pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 1 ≤ 5)).charpoly = X - 3 := by
  rw [charpoly, det_fin_one, charmatrix_leading_pentaWitnessFive]
  exact charmatrix_pentaWitnessFive_entry 0 0

private lemma pentaWitnessFive_charpoly_two :
    (pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 2 ≤ 5)).charpoly =
      X ^ 2 - 8 * X + 14 := by
  let M := (pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 2 ≤ 5)).charmatrix
  change M.det = _
  rw [det_fin_two]
  have h00 : M 0 0 = X - 3 := by
    dsimp only [M]; rw [charmatrix_leading_pentaWitnessFive]
    exact charmatrix_pentaWitnessFive_entry 0 0
  have h01 : M 0 1 = -1 := by
    dsimp only [M]; rw [charmatrix_leading_pentaWitnessFive]
    exact charmatrix_pentaWitnessFive_entry 0 1
  have h10 : M 1 0 = -1 := by
    dsimp only [M]; rw [charmatrix_leading_pentaWitnessFive]
    exact charmatrix_pentaWitnessFive_entry 1 0
  have h11 : M 1 1 = X - 5 := by
    dsimp only [M]; rw [charmatrix_leading_pentaWitnessFive]
    exact charmatrix_pentaWitnessFive_entry 1 1
  rw [h00, h01, h10, h11]
  ring

private lemma pentaWitnessFive_charpoly_three :
    (pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 3 ≤ 5)).charpoly =
      X ^ 3 - 8 * X ^ 2 + 12 * X + 6 := by
  let M := (pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 3 ≤ 5)).charmatrix
  change M.det = _
  rw [det_fin_three_eq M (a00 := X - 3) (a01 := -1) (a02 := -1)
    (a10 := -1) (a11 := X - 5) (a12 := -1) (a20 := -1) (a21 := -1) (a22 := X)]
  · ring
  all_goals
    dsimp only [M]
    rw [charmatrix_leading_pentaWitnessFive]
    exact charmatrix_pentaWitnessFive_entry _ _

private lemma pentaWitnessFive_charpoly_four :
    (pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 4 ≤ 5)).charpoly =
      X ^ 4 - 8 * X ^ 3 + 11 * X ^ 2 + 9 * X + 1 := by
  let M := (pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 4 ≤ 5)).charmatrix
  have hm0 : M 3 0 = 0 := by
    dsimp only [M]; rw [charmatrix_leading_pentaWitnessFive]
    exact charmatrix_pentaWitnessFive_entry 3 0
  have hm1 : M 3 1 = -1 := by
    dsimp only [M]; rw [charmatrix_leading_pentaWitnessFive]
    exact charmatrix_pentaWitnessFive_entry 3 1
  have hm2 : M 3 2 = 0 := by
    dsimp only [M]; rw [charmatrix_leading_pentaWitnessFive]
    exact charmatrix_pentaWitnessFive_entry 3 2
  have hm3 : M 3 3 = X := by
    dsimp only [M]; rw [charmatrix_leading_pentaWitnessFive]
    exact charmatrix_pentaWitnessFive_entry 3 3
  have hd1 : (M.submatrix (Fin.succAbove (3 : Fin 4)) (Fin.succAbove (1 : Fin 4))).det =
      X ^ 2 - 3 * X - 1 := by
    rw [det_fin_three_eq _ (a00 := X - 3) (a01 := -1) (a02 := 0)
      (a10 := -1) (a11 := -1) (a12 := -1) (a20 := -1) (a21 := X) (a22 := 0)]
    · ring
    all_goals
      dsimp only [M]
      rw [submatrix_apply, charmatrix_leading_pentaWitnessFive]
      exact charmatrix_pentaWitnessFive_entry _ _
  have hd3 : (M.submatrix (Fin.succAbove (3 : Fin 4)) (Fin.succAbove (3 : Fin 4))).det =
      X ^ 3 - 8 * X ^ 2 + 12 * X + 6 := by
    have heq : M.submatrix (Fin.succAbove (3 : Fin 4)) (Fin.succAbove (3 : Fin 4)) =
        (pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 3 ≤ 5)).charmatrix := by
      refine Matrix.ext fun i j ↦ ?_
      dsimp only [M]
      rw [submatrix_apply, show (3 : Fin 4) = Fin.last 3 from rfl, Fin.succAbove_last,
        charmatrix_leading_pentaWitnessFive, charmatrix_leading_pentaWitnessFive]
      rfl
    rw [heq, ← charpoly]
    exact pentaWitnessFive_charpoly_three
  change M.det = _
  rw [Matrix.det_succ_row M 3, Fin.sum_univ_four]
  change (-1 : ℝ[X]) ^ (3 + 0) * M 3 0 *
        (M.submatrix (Fin.succAbove 3) (Fin.succAbove 0)).det +
      (-1 : ℝ[X]) ^ (3 + 1) * M 3 1 *
        (M.submatrix (Fin.succAbove 3) (Fin.succAbove 1)).det +
      (-1 : ℝ[X]) ^ (3 + 2) * M 3 2 *
        (M.submatrix (Fin.succAbove 3) (Fin.succAbove 2)).det +
      (-1 : ℝ[X]) ^ (3 + 3) * M 3 3 *
        (M.submatrix (Fin.succAbove 3) (Fin.succAbove 3)).det = _
  rw [hm0, hm1, hm2, hm3, hd1, hd3]
  ring

private lemma pentaWitnessFive_charpoly_five :
    (pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 5 ≤ 5)).charpoly =
      X ^ 5 - 8 * X ^ 4 + 6 * X ^ 3 + 49 * X ^ 2 - 67 * X - 10 := by
  let M := (pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 5 ≤ 5)).charmatrix
  have hm0 : M 4 0 = 0 := by
    dsimp only [M]; rw [charmatrix_leading_pentaWitnessFive]
    exact charmatrix_pentaWitnessFive_entry 4 0
  have hm1 : M 4 1 = 0 := by
    dsimp only [M]; rw [charmatrix_leading_pentaWitnessFive]
    exact charmatrix_pentaWitnessFive_entry 4 1
  have hm2 : M 4 2 = -2 := by
    dsimp only [M]; rw [charmatrix_leading_pentaWitnessFive]
    exact charmatrix_pentaWitnessFive_entry 4 2
  have hm3 : M 4 3 = -1 := by
    dsimp only [M]; rw [charmatrix_leading_pentaWitnessFive]
    exact charmatrix_pentaWitnessFive_entry 4 3
  have hm4 : M 4 4 = X := by
    dsimp only [M]; rw [charmatrix_leading_pentaWitnessFive]
    exact charmatrix_pentaWitnessFive_entry 4 4
  have hd2 : (M.submatrix (Fin.succAbove (4 : Fin 5)) (Fin.succAbove (2 : Fin 5))).det =
      2 * X ^ 3 - 16 * X ^ 2 + 27 * X + 4 := by
    let N2 := M.submatrix (Fin.succAbove (4 : Fin 5)) (Fin.succAbove (2 : Fin 5))
    have hN2 : N2.det =
        (-1 : ℝ[X]) ^ (0 + 0) * N2 0 0 * (N2.submatrix Fin.succ (Fin.succAbove 0)).det +
        (-1 : ℝ[X]) ^ (0 + 1) * N2 0 1 * (N2.submatrix Fin.succ (Fin.succAbove 1)).det +
        (-1 : ℝ[X]) ^ (0 + 2) * N2 0 2 * (N2.submatrix Fin.succ (Fin.succAbove 2)).det +
        (-1 : ℝ[X]) ^ (0 + 3) * N2 0 3 * (N2.submatrix Fin.succ (Fin.succAbove 3)).det := by
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
      rfl
    have h00 : N2 0 0 = X - 3 := by
      dsimp only [N2, M]; rw [submatrix_apply, charmatrix_leading_pentaWitnessFive]
      exact charmatrix_pentaWitnessFive_entry 0 0
    have h01 : N2 0 1 = -1 := by
      dsimp only [N2, M]; rw [submatrix_apply, charmatrix_leading_pentaWitnessFive]
      exact charmatrix_pentaWitnessFive_entry 0 1
    have h02 : N2 0 2 = 0 := by
      dsimp only [N2, M]; rw [submatrix_apply, charmatrix_leading_pentaWitnessFive]
      exact charmatrix_pentaWitnessFive_entry 0 3
    have h03 : N2 0 3 = 0 := by
      dsimp only [N2, M]; rw [submatrix_apply, charmatrix_leading_pentaWitnessFive]
      exact charmatrix_pentaWitnessFive_entry 0 4
    have hsub0 : (N2.submatrix Fin.succ (Fin.succAbove 0)).det = 2 * X ^ 2 - 10 * X - 1 := by
      rw [det_fin_three_eq _ (a00 := X - 5) (a01 := -1) (a02 := 0)
        (a10 := -1) (a11 := 0) (a12 := -2) (a20 := -1) (a21 := X) (a22 := -1)]
      · ring
      all_goals
        dsimp only [N2, M]
        rw [submatrix_apply, submatrix_apply, charmatrix_leading_pentaWitnessFive]
        exact charmatrix_pentaWitnessFive_entry _ _
    have hsub1 : (N2.submatrix Fin.succ (Fin.succAbove 1)).det = -2 * X + 1 := by
      rw [det_fin_three_eq _ (a00 := -1) (a01 := -1) (a02 := 0)
        (a10 := -1) (a11 := 0) (a12 := -2) (a20 := 0) (a21 := X) (a22 := -1)]
      · ring
      all_goals
        dsimp only [N2, M]
        rw [submatrix_apply, submatrix_apply, charmatrix_leading_pentaWitnessFive]
        exact charmatrix_pentaWitnessFive_entry _ _
    rw [hN2, h00, h01, h02, h03, hsub0, hsub1]
    ring
  have hd3 : (M.submatrix (Fin.succAbove (4 : Fin 5)) (Fin.succAbove (3 : Fin 5))).det =
      -(X ^ 3 - 8 * X ^ 2 + 14 * X + 2) := by
    let N3 := M.submatrix (Fin.succAbove (4 : Fin 5)) (Fin.succAbove (3 : Fin 5))
    have hN3 : N3.det =
        (-1 : ℝ[X]) ^ (3 + 0) * N3 3 0 *
          (N3.submatrix (Fin.succAbove 3) (Fin.succAbove 0)).det +
        (-1 : ℝ[X]) ^ (3 + 1) * N3 3 1 *
          (N3.submatrix (Fin.succAbove 3) (Fin.succAbove 1)).det +
        (-1 : ℝ[X]) ^ (3 + 2) * N3 3 2 *
          (N3.submatrix (Fin.succAbove 3) (Fin.succAbove 2)).det +
        (-1 : ℝ[X]) ^ (3 + 3) * N3 3 3 *
          (N3.submatrix (Fin.succAbove 3) (Fin.succAbove 3)).det := by
      rw [Matrix.det_succ_row N3 3, Fin.sum_univ_four]
      rfl
    have h30 : N3 3 0 = 0 := by
      dsimp only [N3, M]; rw [submatrix_apply, charmatrix_leading_pentaWitnessFive]
      exact charmatrix_pentaWitnessFive_entry 3 0
    have h31 : N3 3 1 = -1 := by
      dsimp only [N3, M]; rw [submatrix_apply, charmatrix_leading_pentaWitnessFive]
      exact charmatrix_pentaWitnessFive_entry 3 1
    have h32 : N3 3 2 = 0 := by
      dsimp only [N3, M]; rw [submatrix_apply, charmatrix_leading_pentaWitnessFive]
      exact charmatrix_pentaWitnessFive_entry 3 2
    have h33 : N3 3 3 = -1 := by
      dsimp only [N3, M]; rw [submatrix_apply, charmatrix_leading_pentaWitnessFive]
      exact charmatrix_pentaWitnessFive_entry 3 4
    have hsub1 : (N3.submatrix (Fin.succAbove 3) (Fin.succAbove 1)).det = 2 * X - 4 := by
      rw [det_fin_three_eq _ (a00 := X - 3) (a01 := -1) (a02 := 0)
        (a10 := -1) (a11 := -1) (a12 := 0) (a20 := -1) (a21 := X) (a22 := -2)]
      · ring
      all_goals
        dsimp only [N3, M]
        rw [submatrix_apply, submatrix_apply, charmatrix_leading_pentaWitnessFive]
        exact charmatrix_pentaWitnessFive_entry _ _
    have hsub3 : (N3.submatrix (Fin.succAbove 3) (Fin.succAbove 3)).det =
        X ^ 3 - 8 * X ^ 2 + 12 * X + 6 := by
      have heq : N3.submatrix (Fin.succAbove 3) (Fin.succAbove 3) =
          (pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 3 ≤ 5)).charmatrix := by
        refine Matrix.ext fun i j ↦ ?_
        dsimp only [N3, M]
        rw [submatrix_apply, submatrix_apply, charmatrix_leading_pentaWitnessFive,
          charmatrix_leading_pentaWitnessFive]
        fin_cases i <;> fin_cases j <;> rfl
      rw [heq, ← charpoly]
      exact pentaWitnessFive_charpoly_three
    rw [hN3, h30, h31, h32, h33, hsub1, hsub3]
    ring
  have hd4 : (M.submatrix (Fin.succAbove (4 : Fin 5)) (Fin.succAbove (4 : Fin 5))).det =
      X ^ 4 - 8 * X ^ 3 + 11 * X ^ 2 + 9 * X + 1 := by
    have heq : M.submatrix (Fin.succAbove (4 : Fin 5)) (Fin.succAbove (4 : Fin 5)) =
        (pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 4 ≤ 5)).charmatrix := by
      refine Matrix.ext fun i j ↦ ?_
      dsimp only [M]
      rw [submatrix_apply, show (4 : Fin 5) = Fin.last 4 from rfl, Fin.succAbove_last,
        charmatrix_leading_pentaWitnessFive, charmatrix_leading_pentaWitnessFive]
      rfl
    rw [heq, ← charpoly]
    exact pentaWitnessFive_charpoly_four
  change M.det = _
  rw [Matrix.det_succ_row M 4, Fin.sum_univ_five]
  change (-1 : ℝ[X]) ^ (4 + 0) * M 4 0 *
        (M.submatrix (Fin.succAbove 4) (Fin.succAbove 0)).det +
      (-1 : ℝ[X]) ^ (4 + 1) * M 4 1 *
        (M.submatrix (Fin.succAbove 4) (Fin.succAbove 1)).det +
      (-1 : ℝ[X]) ^ (4 + 2) * M 4 2 *
        (M.submatrix (Fin.succAbove 4) (Fin.succAbove 2)).det +
      (-1 : ℝ[X]) ^ (4 + 3) * M 4 3 *
        (M.submatrix (Fin.succAbove 4) (Fin.succAbove 3)).det +
      (-1 : ℝ[X]) ^ (4 + 4) * M 4 4 *
        (M.submatrix (Fin.succAbove 4) (Fin.succAbove 4)).det = _
  rw [hm0, hm1, hm2, hm3, hm4, hd2, hd3, hd4]
  ring

theorem pentaWitnessFive_isLeadingRegular : pentaWitnessFive.IsLeadingRegular := by
  rw [isLeadingRegular_iff_isCoprime_charpoly pentaWitnessFive_isHermitian]
  intro n hn
  have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases hn_cases with rfl | rfl | rfl | rfl | rfl
  · have h0 : (pentaWitnessFive.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).charpoly = 1 :=
      charpoly_isEmpty
    rw [h0]
    exact isCoprime_one_left
  · rw [pentaWitnessFive_charpoly_one, pentaWitnessFive_charpoly_two]
    exact ⟨X - 5, -1, by ring⟩
  · rw [pentaWitnessFive_charpoly_two, pentaWitnessFive_charpoly_three]
    refine ⟨C (1 / 2 : ℝ) * (X ^ 2 - 5 * X - 2), C (1 / 2 : ℝ) * (-X + 5), ?_⟩
    have hid : (X ^ 2 - 5 * X - 2) * (X ^ 2 - 8 * X + 14) +
        (-X + 5) * (X ^ 3 - 8 * X ^ 2 + 12 * X + 6) = C (2 : ℝ) := by
      rw [C_two_eq]
      ring
    calc C (1 / 2 : ℝ) * (X ^ 2 - 5 * X - 2) * (X ^ 2 - 8 * X + 14) +
          C (1 / 2 : ℝ) * (-X + 5) * (X ^ 3 - 8 * X ^ 2 + 12 * X + 6)
        = C (1 / 2 : ℝ) * ((X ^ 2 - 5 * X - 2) * (X ^ 2 - 8 * X + 14) +
            (-X + 5) * (X ^ 3 - 8 * X ^ 2 + 12 * X + 6)) := by ring
      _ = C (1 / 2 : ℝ) * C (2 : ℝ) := by rw [hid]
      _ = 1 := by rw [← C_mul]; norm_num
  · rw [pentaWitnessFive_charpoly_three, pentaWitnessFive_charpoly_four]
    refine ⟨C (1 / 9 : ℝ) * (2 * X ^ 3 - 15 * X ^ 2 + 19 * X + 5),
      C (1 / 9 : ℝ) * (-2 * X ^ 2 + 15 * X - 21), ?_⟩
    have hid : (2 * X ^ 3 - 15 * X ^ 2 + 19 * X + 5) * (X ^ 3 - 8 * X ^ 2 + 12 * X + 6) +
        (-2 * X ^ 2 + 15 * X - 21) * (X ^ 4 - 8 * X ^ 3 + 11 * X ^ 2 + 9 * X + 1) =
        C (9 : ℝ) := by
      rw [C_nine_eq]
      ring
    calc C (1 / 9 : ℝ) * (2 * X ^ 3 - 15 * X ^ 2 + 19 * X + 5) *
            (X ^ 3 - 8 * X ^ 2 + 12 * X + 6) +
          C (1 / 9 : ℝ) * (-2 * X ^ 2 + 15 * X - 21) *
            (X ^ 4 - 8 * X ^ 3 + 11 * X ^ 2 + 9 * X + 1)
        = C (1 / 9 : ℝ) * ((2 * X ^ 3 - 15 * X ^ 2 + 19 * X + 5) *
            (X ^ 3 - 8 * X ^ 2 + 12 * X + 6) +
            (-2 * X ^ 2 + 15 * X - 21) * (X ^ 4 - 8 * X ^ 3 + 11 * X ^ 2 + 9 * X + 1)) := by ring
      _ = C (1 / 9 : ℝ) * C (9 : ℝ) := by rw [hid]
      _ = 1 := by rw [← C_mul]; norm_num
  · rw [pentaWitnessFive_charpoly_four, pentaWitnessFive_charpoly_five]
    refine ⟨258 * X ^ 4 - 2099 * X ^ 3 + 1833 * X ^ 2 + 12392 * X - 18969,
      -258 * X ^ 3 + 2099 * X ^ 2 - 3123 * X - 1897, ?_⟩
    ring

theorem pentaWitnessFive_leading_det_ne_zero :
    (pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 1 ≤ 5)).det ≠ 0 ∧
      (pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 2 ≤ 5)).det ≠ 0 ∧
      (pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 3 ≤ 5)).det ≠ 0 ∧
      (pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 4 ≤ 5)).det ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [det_fin_one]; norm_num
  · rw [det_fin_two]; norm_num
  · rw [det_fin_three]; norm_num
  · have hev := congrArg (eval (0 : ℝ)) pentaWitnessFive_charpoly_four
    simp only [eval_charpoly, scalar_apply, diagonal_zero, zero_sub, det_neg, Fintype.card_fin,
      eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_ofNat] at hev
    norm_num at hev
    linarith

end Witnesses

end Papers.arxiv_2106_01819
