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

public import Papers.arxiv_2106_01819.BandedAlgorithm
public import Papers.arxiv_2106_01819.ThreeByThreeExample

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Analytic.Constructions

/-!
# Pentadiagonal Line-Circle Intersections, the `α`-Condition, and Generic Uniqueness

This module formalizes the pentadiagonal line-intersection analysis of Maciążek–Smilansky
(`arXiv:2106.01819`), proved under standard Lean axioms on canonical `Matrix`, `OrthonormalBasis`,
`Matrix.bandedSymmSubmodule`, and `stepAlgSolutions` carriers:

1. **Active 2-tail projection and line-circle equations**: `tailVecTwo`, `padTailTwo`,
   `(2, 2)`-banded column recovery, circle norm identity, parallel-line equations with positive
   separation under regularity, `pentaLineSolutions`, row-orthonormality of the last two
   eigenvector coordinates, Parseval circle confinement, and bijection with `stepAlgSolutions 2`.
2. **The `α`-condition and pentadiagonal cardinality dichotomy**: `PentaAlphaCondition`,
   orthogonal-slope characterization `pentaAlphaCondition_iff`, eigenvector-sign invariance
   `pentaAlphaCondition_congr_orthonormalBasis`, `IsPentaAlphaMatrix`, and `thm_penta_main`.
3. **Genericity for `n ≥ 3` and line-origin distance bound**: universal validity for `n = 2`
   (`isLeadingRegular_fin_two_pentaAlphaCondition`, `matTwoFromSpectra_isPentaAlphaMatrix`),
   trailing `2 × 2` commutation of `B` and `B ^ 2` (`commute_tailTwo_sq_of_pentaAlphaCondition`),
   Haar nullity and open dense full-measure genericity (`addHaar_isPentaAlphaMatrix_eq_zero`,
   `rem_alpha_generic_banded`), origin-to-line distance bound
   (`penta_line_dist_le_leadingBorderRadius`), and verification on `pentaWitnessFive`.

## Main declarations

* `tailVecTwo`, `padTailTwo`, `bandedTailNormSq_two_eq`, `pentaLineSolutions`,
  `tailVecTwo_row_orthonormal`, `pentaLineSolutions_normSq_eq`,
  `bijOn_padTailTwo_pentaLineSolutions`
* `PentaAlphaCondition`, `pentaAlphaCondition_iff`,
  `pentaAlphaCondition_congr_orthonormalBasis`, `IsPentaAlphaMatrix`, `thm_penta_main`
* `isLeadingRegular_fin_two_pentaAlphaCondition`, `matTwoFromSpectra_isPentaAlphaMatrix`,
  `commute_tailTwo_sq_of_pentaAlphaCondition`, `addHaar_isPentaAlphaMatrix_eq_zero`,
  `rem_alpha_generic_banded`, `penta_line_dist_le_leadingBorderRadius`,
  `pentaWitnessFive_lines_witness`

## Source correspondence

* `Inversion.tex` (`arXiv:2106.01819`), Section 3.2.1
  (`\label{subsec:penta-main-minors}`, lines 483–564): Eq (502), `\label{lines}` (Eq 505),
  line 539, `\label{degenerate-condition}` (Eq 534), `\label{alpha}` (Eq 546), Theorem 7, Remark
  5, and Eq (562).

## Formalization notes

None.
-/

public section

open scoped BigOperators
open Finset MeasureTheory

namespace Papers.arxiv_2106_01819

open Matrix

/-! ### 1. Pentadiagonal Active 2-Tail, Row Orthonormality, and Line-Circle Equations -/

section TailAndLines

/-- The trailing two coordinates `(v_{n-2}, v_{n-1})` of `v : Fin n → ℝ` when `2 ≤ n`. -/
def tailVecTwo {n : ℕ} (h2 : 2 ≤ n) (v : Fin n → ℝ) : Fin 2 → ℝ :=
  fun i ↦ v ⟨n - 2 + i.1, by omega⟩

theorem tailVecTwo_def {n : ℕ} (h2 : 2 ≤ n) (v : Fin n → ℝ) :
    tailVecTwo h2 v = fun i ↦ v ⟨n - 2 + i.1, by omega⟩ := by rfl

@[simp, grind =]
theorem tailVecTwo_apply {n : ℕ} (h2 : 2 ≤ n) (v : Fin n → ℝ) (i : Fin 2) :
    tailVecTwo h2 v i = v ⟨n - 2 + i.1, by omega⟩ := by rfl

@[simp]
theorem tailVecTwo_neg {n : ℕ} (h2 : 2 ≤ n) (v : Fin n → ℝ) :
    tailVecTwo h2 (-v) = -tailVecTwo h2 v := by ext i; simp

/-- Zero-padded extension of `u : Fin 2 → ℝ` to `Fin n → ℝ` (`2 ≤ n`), placing `u 0` at `n - 2`,
`u 1` at `n - 1`, and `0` on `0 .. n - 3`. -/
def padTailTwo {n : ℕ} (h2 : 2 ≤ n) (u : Fin 2 → ℝ) : Fin n → ℝ :=
  fun k ↦ if k = ⟨n - 2, by omega⟩ then u 0 else if k = ⟨n - 1, by omega⟩ then u 1 else 0

theorem padTailTwo_def {n : ℕ} (h2 : 2 ≤ n) (u : Fin 2 → ℝ) :
    padTailTwo h2 u = fun k ↦
      if k = ⟨n - 2, by omega⟩ then u 0 else if k = ⟨n - 1, by omega⟩ then u 1 else 0 := by rfl

@[simp, grind =]
theorem padTailTwo_apply {n : ℕ} (h2 : 2 ≤ n) (u : Fin 2 → ℝ) (k : Fin n) :
    padTailTwo h2 u k =
      if k = ⟨n - 2, by omega⟩ then u 0 else if k = ⟨n - 1, by omega⟩ then u 1 else 0 := by rfl

@[simp]
theorem tailVecTwo_padTailTwo {n : ℕ} (h2 : 2 ≤ n) (u : Fin 2 → ℝ) :
    tailVecTwo h2 (padTailTwo h2 u) = u := by
  ext i
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rw [tailVecTwo_apply, padTailTwo_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd (Fin.ext (by simp)) h]
  · have hne : (⟨n - 2 + (1 : Fin 2).1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have heq : (⟨n - 2 + (1 : Fin 2).1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [tailVecTwo_apply, padTailTwo_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
      ite_eq_left_iff.mpr fun h ↦ absurd heq h]

@[simp]
theorem padTailTwo_neg {n : ℕ} (h2 : 2 ≤ n) (u : Fin 2 → ℝ) :
    padTailTwo h2 (-u) = -padTailTwo h2 u := by
  ext k; simp only [padTailTwo_apply, Pi.neg_apply]; split_ifs <;> simp

/-- `padTailTwo h2` is injective since `tailVecTwo h2` is a left inverse. -/
theorem padTailTwo_injective {n : ℕ} (h2 : 2 ≤ n) : Function.Injective (padTailTwo h2) :=
  Function.LeftInverse.injective (tailVecTwo_padTailTwo h2)

/-- Any vector `v : Fin n → ℝ` vanishing on indices `k.1 + 2 < n` equals the zero-padded extension
of its trailing two coordinates. -/
theorem padTailTwo_tailVecTwo_of_head_zero {n : ℕ} (h2 : 2 ≤ n) {v : Fin n → ℝ}
    (hv : ∀ k : Fin n, k.1 + 2 < n → v k = 0) :
    padTailTwo h2 (tailVecTwo h2 v) = v := by
  ext k
  by_cases hk0 : k = ⟨n - 2, by omega⟩
  · subst hk0; rw [padTailTwo_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, tailVecTwo_apply]
    exact congrArg v (Fin.ext (by simp))
  · by_cases hk1 : k = ⟨n - 1, by omega⟩
    · subst hk1
      rw [padTailTwo_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, tailVecTwo_apply]
      exact congrArg v (Fin.ext (by dsimp; omega))
    · simp only [padTailTwo_apply, hk0, hk1, ↓reduceIte]
      have hne0 : k.1 ≠ n - 2 := fun h ↦ hk0 (Fin.ext h)
      have hne1 : k.1 ≠ n - 1 := fun h ↦ hk1 (Fin.ext h)
      exact (hv k (by omega)).symm

private lemma filter_tail_two_eq {n : ℕ} (h2 : 2 ≤ n) :
    Finset.univ.filter (fun k : Fin n ↦ n ≤ k.1 + 2) =
      {⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩} := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]; omega

/-- For `2 ≤ n`, `bandedTailNormSq 2 v` equals the squared norm of `tailVecTwo h2 v`. -/
theorem bandedTailNormSq_two_eq {n : ℕ} (h2 : 2 ≤ n) (v : Fin n → ℝ) :
    bandedTailNormSq 2 v = tailVecTwo h2 v 0 ^ 2 + tailVecTwo h2 v 1 ^ 2 := by
  have hne : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [bandedTailNormSq_def, filter_tail_two_eq h2, Finset.sum_pair hne, tailVecTwo_apply,
    tailVecTwo_apply]
  congr 2; exact congrArg v (Fin.ext (by simp; omega))

/-- Dot product of `padTailTwo h2 u` with `v : Fin n → ℝ` reduces to the 2D dot product with
`tailVecTwo h2 v`. -/
theorem padTailTwo_dotProduct {n : ℕ} (h2 : 2 ≤ n) (u : Fin 2 → ℝ) (v : Fin n → ℝ) :
    padTailTwo h2 u ⬝ᵥ v = u 0 * tailVecTwo h2 v 0 + u 1 * tailVecTwo h2 v 1 := by
  have hne : (⟨n - 2, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ fun k : Fin n ↦ n ≤ k.1 + 2]
  have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ (n ≤ k.1 + 2)),
      padTailTwo h2 u k * v k) = 0 := Finset.sum_eq_zero fun k hk ↦ by
    have hlt : k.1 + 2 < n := Nat.lt_of_not_le (Finset.mem_filter.mp hk).2
    have h0 : k ≠ ⟨n - 2, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have h1 : k ≠ ⟨n - 1, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    simp [padTailTwo_apply, h0, h1]
  rw [hzero, add_zero, filter_tail_two_eq h2, Finset.sum_pair hne]
  have hp0 : padTailTwo h2 u ⟨n - 2, by omega⟩ = u 0 := by
    rw [padTailTwo_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hp1 : padTailTwo h2 u ⟨n - 1, by omega⟩ = u 1 := by
    rw [padTailTwo_apply,
      ite_eq_right_iff.mpr fun h : (⟨n - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ ↦
        False.elim (hne h.symm),
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hv0 : v ⟨n - 2, by omega⟩ = tailVecTwo h2 v 0 := by
    rw [tailVecTwo_apply]; exact congrArg v (Fin.ext (by simp))
  have hv1 : v ⟨n - 1, by omega⟩ = tailVecTwo h2 v 1 := by
    rw [tailVecTwo_apply]; exact congrArg v (Fin.ext (by simp; omega))
  rw [hp0, hp1, hv0, hv1]

/-- For a `(2, 2)`-banded matrix `A`, `leadingBorderVec A hn` is recovered from its active 2-tail
`tailVecTwo h2 (leadingBorderVec A hn)`. -/
theorem isBanded_two_leadingBorderVec_eq_padTailTwo {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hAb : A.IsBanded 2 2) (h2 : 2 ≤ n) (hn : n + 1 ≤ N) :
    leadingBorderVec A hn = padTailTwo h2 (tailVecTwo h2 (leadingBorderVec A hn)) :=
  (padTailTwo_tailVecTwo_of_head_zero h2 fun _ hk ↦
    isBanded_leadingBorderVec_eq_zero hAb hn hk).symm

/-- For a `(2, 2)`-banded real symmetric matrix `A`, the active 2-tail of `leadingBorderVec A hn`
lies on the circle of squared radius `leadingBorderNormSq A hn`. -/
theorem isBanded_two_tailVecTwo_normSq_eq {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hAb : A.IsBanded 2 2) (h2 : 2 ≤ n) (hn : n + 1 ≤ N) :
    tailVecTwo h2 (leadingBorderVec A hn) 0 ^ 2 +
      tailVecTwo h2 (leadingBorderVec A hn) 1 ^ 2 = leadingBorderNormSq A hn := by
  rw [← bandedTailNormSq_two_eq h2, isBanded_bandedTailNormSq_leadingBorderVec_eq hA hAb hn]

/-- Under `A.IsLeadingRegular`, every overlap `|leadingBorderVec A hn ⬝ᵥ ⇑(b r)|` equals the
strictly positive Gow nodal square-root weight. -/
theorem isLeadingRegular_abs_border_dotProduct_pos {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hn : n + 1 ≤ N) (r : Fin n) :
    let hAn := hreg.isHermitian.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)
    let hAn1 := hreg.isHermitian.leadingPrincipalSubmatrix hn
    let lam : Fin n → ℝ := fun j ↦ hAn.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j)
    let mu : Fin (n + 1) → ℝ :=
      fun k ↦ hAn1.eigenvaluesInc (Fin.cast (Fintype.card_fin (n + 1)).symm k)
    let b := leadingEigenbasisPosLast hreg n (Nat.le_of_succ_le hn)
    |leadingBorderVec A hn ⬝ᵥ ⇑(b r)| =
        Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r))) ∧
      0 < |leadingBorderVec A hn ⬝ᵥ ⇑(b r)| := by
  dsimp only
  have hAn := hreg.isHermitian.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)
  have hAn1 := hreg.isHermitian.leadingPrincipalSubmatrix hn
  let lam : Fin n → ℝ := fun j ↦ hAn.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm j)
  let mu : Fin (n + 1) → ℝ :=
    fun k ↦ hAn1.eigenvaluesInc (Fin.cast (Fintype.card_fin (n + 1)).symm k)
  have hlam := isLeadingRegular_strictMono_eigenvaluesInc_fin hreg (Nat.le_of_succ_le hn)
  have hmu := isLeadingRegular_strictMono_eigenvaluesInc_fin hreg hn
  have hinter := isLeadingRegular_leadingEigenvalues_strictInterlacing hreg hn
  have hdisj : ∀ k j, mu k ≠ lam j := fun k j hEq ↦
    hreg.ne_eigenvaluesInc hreg.isHermitian hn
      (Fin.cast (Fintype.card_fin n).symm j) (Fin.cast (Fintype.card_fin (n + 1)).symm k) hEq.symm
  have hborder :=
    isHermitian_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix hreg.isHermitian hn
  have heig_ex : ∀ k : Fin (n + 1), ∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧
      symBorderMatrix (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn))
        (leadingBorderVec A hn) (A ⟨n, hn⟩ ⟨n, hn⟩) *ᵥ v = mu k • v := fun k ↦
    ⟨⇑(hAn1.eigenvectorBasisInc k), fun h0 ↦
      (hAn1.eigenvectorBasisInc.orthonormal.ne_zero k) (WithLp.ofLp_injective 2 h0),
      hborder ▸ hAn1.mulVec_eigenvectorBasisInc k⟩
  have hsq := (xiSq_eq_cauchyInv_and_nodal hAn
    (leadingEigenbasisPosLast_mulVec hreg (Nat.le_of_succ_le hn))
    hlam.injective hmu.injective hdisj heig_ex r).2
  have heq :
      |leadingBorderVec A hn ⬝ᵥ ⇑(leadingEigenbasisPosLast hreg n (Nat.le_of_succ_le hn) r)| =
        Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r))) := by
    rw [← Real.sqrt_sq_eq_abs, hsq]
  exact ⟨heq, heq ▸ Real.sqrt_pos.mpr (nodalProd_div_nodalEraseProd_neg_pos hlam hmu hinter r)⟩

/-- For a regular `(2, 2)`-banded symmetric matrix `A`, the active 2-tail of `leadingBorderVec A hn`
lies on one of two disjoint parallel lines `u ⬝ v_r = ± ξ_r` (`ξ_r > 0`) for every `r : Fin n`. -/
theorem penta_leadingBorderVec_line_or {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hAb : A.IsBanded 2 2) (h2 : 2 ≤ n) (hn : n + 1 ≤ N)
    (r : Fin n) :
    let a := leadingBorderVec A hn
    let b := leadingEigenbasisPosLast hreg n (Nat.le_of_succ_le hn)
    let xi := |a ⬝ᵥ ⇑(b r)|
    (tailVecTwo h2 a 0 * tailVecTwo h2 ⇑(b r) 0 +
        tailVecTwo h2 a 1 * tailVecTwo h2 ⇑(b r) 1 = xi ∨
      tailVecTwo h2 a 0 * tailVecTwo h2 ⇑(b r) 0 +
        tailVecTwo h2 a 1 * tailVecTwo h2 ⇑(b r) 1 = -xi) ∧
      0 < xi ∧ xi ≠ -xi := by
  dsimp only
  let b := leadingEigenbasisPosLast hreg n (Nat.le_of_succ_le hn)
  have hdot : leadingBorderVec A hn ⬝ᵥ ⇑(b r) =
      tailVecTwo h2 (leadingBorderVec A hn) 0 * tailVecTwo h2 ⇑(b r) 0 +
        tailVecTwo h2 (leadingBorderVec A hn) 1 * tailVecTwo h2 ⇑(b r) 1 := by
    conv_lhs => rw [isBanded_two_leadingBorderVec_eq_padTailTwo hAb h2 hn]
    exact padTailTwo_dotProduct h2 _ ⇑(b r)
  have hpos := (isLeadingRegular_abs_border_dotProduct_pos hreg hn r).2
  refine ⟨?_, hpos, by linarith⟩
  rw [← hdot]
  rcases le_or_gt 0 (leadingBorderVec A hn ⬝ᵥ ⇑(b r)) with hle | hlt
  · exact Or.inl (abs_of_nonneg hle).symm
  · exact Or.inr (by rw [abs_of_neg hlt, neg_neg])

/-- Planar solution set of the pentadiagonal parallel-line system
`|u_0 v_{r,0} + u_1 v_{r,1}| = ξ_r` across all `r : Fin n`. -/
def pentaLineSolutions {n : ℕ} (h2 : 2 ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (xi : Fin n → ℝ) : Set (Fin 2 → ℝ) :=
  {u : Fin 2 → ℝ | ∀ r : Fin n,
    |u 0 * tailVecTwo h2 ⇑(b r) 0 + u 1 * tailVecTwo h2 ⇑(b r) 1| = xi r}

theorem pentaLineSolutions_def {n : ℕ} (h2 : 2 ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (xi : Fin n → ℝ) :
    pentaLineSolutions h2 b xi =
      {u : Fin 2 → ℝ | ∀ r : Fin n,
        |u 0 * tailVecTwo h2 ⇑(b r) 0 + u 1 * tailVecTwo h2 ⇑(b r) 1| = xi r} := by rfl

@[simp, grind =]
theorem mem_pentaLineSolutions_iff {n : ℕ} {h2 : 2 ≤ n}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    {xi : Fin n → ℝ} {u : Fin 2 → ℝ} :
    u ∈ pentaLineSolutions h2 b xi ↔
      ∀ r : Fin n, |u 0 * tailVecTwo h2 ⇑(b r) 0 + u 1 * tailVecTwo h2 ⇑(b r) 1| = xi r := by rfl

/-- Antipodal symmetry of `pentaLineSolutions`: `-u` is a solution iff `u` is a solution. -/
theorem neg_mem_pentaLineSolutions_iff {n : ℕ} {h2 : 2 ≤ n}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    {xi : Fin n → ℝ} {u : Fin 2 → ℝ} :
    -u ∈ pentaLineSolutions h2 b xi ↔ u ∈ pentaLineSolutions h2 b xi := by
  have hfwd : ∀ w : Fin 2 → ℝ, w ∈ pentaLineSolutions h2 b xi →
      -w ∈ pentaLineSolutions h2 b xi := fun w hw r ↦ by
    rw [mem_pentaLineSolutions_iff] at hw
    rw [Pi.neg_apply, Pi.neg_apply, show -w 0 * tailVecTwo h2 ⇑(b r) 0 +
      -w 1 * tailVecTwo h2 ⇑(b r) 1 =
        -(w 0 * tailVecTwo h2 ⇑(b r) 0 + w 1 * tailVecTwo h2 ⇑(b r) 1) by ring, abs_neg]
    exact hw r
  exact ⟨fun h ↦ by simpa using hfwd (-u) h, hfwd u⟩

private lemma sum_basis_apply_smul_eq {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (x : Fin n → ℝ) :
    ∑ r : Fin n, (x ⬝ᵥ ⇑(b r)) • (⇑(b r) : Fin n → ℝ) = x := by
  have hrepr : ∀ r : Fin n, inner ℝ (b r) (WithLp.toLp 2 x) = x ⬝ᵥ ⇑(b r) := fun r ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hlp := congrArg WithLp.ofLp (b.sum_repr' (WithLp.toLp 2 x))
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at hlp
  exact (Finset.sum_congr rfl fun r _ ↦ by rw [hrepr r]).symm.trans hlp

private lemma single_one_dotProduct {n : ℕ} (k : Fin n) (v : Fin n → ℝ) :
    Pi.single k (1 : ℝ) ⬝ᵥ v = v k := by simp [dotProduct, Pi.single_apply]

private lemma sum_orthonormalBasis_coord_mul {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (k l : Fin n) :
    ∑ r : Fin n, ⇑(b r) k * ⇑(b r) l = if k = l then 1 else 0 := by
  have hx := congrFun (sum_basis_apply_smul_eq b (Pi.single k (1 : ℝ))) l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, single_one_dotProduct,
    Pi.single_apply, eq_comm (a := l)] at hx
  exact hx

/-- Row-orthonormality of the last two coordinates `(v_{r, n-2}, v_{r, n-1})` across any
orthonormal basis `b` of `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`). -/
theorem tailVecTwo_row_orthonormal {n : ℕ} (h2 : 2 ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    (∑ r : Fin n, (tailVecTwo h2 ⇑(b r) 0) ^ 2 = 1) ∧
      (∑ r : Fin n, (tailVecTwo h2 ⇑(b r) 1) ^ 2 = 1) ∧
      (∑ r : Fin n, tailVecTwo h2 ⇑(b r) 0 * tailVecTwo h2 ⇑(b r) 1 = 0) := by
  let k0 : Fin n := ⟨n - 2, by omega⟩
  let k1 : Fin n := ⟨n - 1, by omega⟩
  have hne : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; dsimp [k0, k1] at this; omega
  have ht0 : ∀ r : Fin n, tailVecTwo h2 ⇑(b r) 0 = ⇑(b r) k0 := fun _ ↦ rfl
  have ht1 : ∀ r : Fin n, tailVecTwo h2 ⇑(b r) 1 = ⇑(b r) k1 := fun r ↦
    congrArg ⇑(b r) (Fin.ext (by simp [k1]; omega))
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [ht0, sq]; simpa using sum_orthonormalBasis_coord_mul b k0 k0
  · simp_rw [ht1, sq]; simpa using sum_orthonormalBasis_coord_mul b k1 k1
  · simp_rw [ht0, ht1]; simpa [hne] using sum_orthonormalBasis_coord_mul b k0 k1

/-- Parseval circle identity for `pentaLineSolutions`: every solution of the parallel-line system
automatically lies on the circle `u 0 ^ 2 + u 1 ^ 2 = ∑ r, xi r ^ 2`. -/
theorem pentaLineSolutions_normSq_eq {n : ℕ} {h2 : 2 ≤ n}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    {xi : Fin n → ℝ} {u : Fin 2 → ℝ} (hu : u ∈ pentaLineSolutions h2 b xi) :
    u 0 ^ 2 + u 1 ^ 2 = ∑ r : Fin n, xi r ^ 2 := by
  obtain ⟨hr0, hr1, hr01⟩ := tailVecTwo_row_orthonormal h2 b
  have hsum : (∑ r : Fin n, xi r ^ 2) =
      ∑ r : Fin n, (u 0 * tailVecTwo h2 ⇑(b r) 0 + u 1 * tailVecTwo h2 ⇑(b r) 1) ^ 2 :=
    Finset.sum_congr rfl fun r _ ↦ by rw [← mem_pentaLineSolutions_iff.mp hu r, sq_abs]
  have hexp : (∑ r : Fin n, (u 0 * tailVecTwo h2 ⇑(b r) 0 + u 1 * tailVecTwo h2 ⇑(b r) 1) ^ 2) =
      u 0 ^ 2 * (∑ r : Fin n, (tailVecTwo h2 ⇑(b r) 0) ^ 2) +
        (2 * u 0 * u 1) * (∑ r : Fin n, tailVecTwo h2 ⇑(b r) 0 * tailVecTwo h2 ⇑(b r) 1) +
        u 1 ^ 2 * (∑ r : Fin n, (tailVecTwo h2 ⇑(b r) 1) ^ 2) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, hexp, hr0, hr1, hr01]; ring

/-- When `∀ r, 0 ≤ xi r`, `u ∈ pentaLineSolutions h2 b xi` holds iff `padTailTwo h2 u` belongs to
`stepAlgSolutions 2 b xi (∑ r, xi r ^ 2) 0`. -/
theorem mem_pentaLineSolutions_iff_padTailTwo_mem {n : ℕ} (h2 : 2 ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {xi : Fin n → ℝ} (hxi : ∀ r : Fin n, 0 ≤ xi r) (u : Fin 2 → ℝ) :
    u ∈ pentaLineSolutions h2 b xi ↔
      padTailTwo h2 u ∈ stepAlgSolutions 2 b xi (∑ r : Fin n, xi r ^ 2) 0 := by
  constructor
  · intro hu
    let v := padTailTwo h2 u
    let s : Fin n → Bool := fun r ↦ decide (0 ≤ v ⬝ᵥ ⇑(b r))
    have hv_dot : ∀ r : Fin n, |v ⬝ᵥ ⇑(b r)| = xi r := fun r ↦ by
      rw [padTailTwo_dotProduct h2 u ⇑(b r)]; exact mem_pentaLineSolutions_iff.mp hu r
    have hcand : bandedCandidateVec b xi s = v := by
      rw [bandedCandidateVec_def, ← sum_basis_apply_smul_eq b v]
      refine Finset.sum_congr rfl fun r _ ↦ congrArg (· • ⇑(b r)) ?_
      rw [abs_of_nonneg (hxi r), ← hv_dot r]; dsimp only [s]
      by_cases hnonneg : 0 ≤ v ⬝ᵥ ⇑(b r)
      · simp [hnonneg, abs_of_nonneg hnonneg]
      · simp [hnonneg, abs_of_neg (not_le.mp hnonneg)]
    have htail : bandedTailNormSq 2 v = ∑ r : Fin n, xi r ^ 2 := by
      rw [bandedTailNormSq_two_eq h2 v, tailVecTwo_padTailTwo h2 u]
      exact pentaLineSolutions_normSq_eq hu
    exact mem_stepAlgSolutions_iff.mpr ⟨s, by rw [hcand, htail, sub_self, abs_zero], hcand⟩
  · intro hv
    obtain ⟨s, _, hs_eq⟩ := mem_stepAlgSolutions_iff.mp hv
    refine mem_pentaLineSolutions_iff.mpr fun r ↦ ?_
    have hdot := bandedCandidateVec_dotProduct b xi s r
    rw [hs_eq, padTailTwo_dotProduct h2 u ⇑(b r)] at hdot
    rw [hdot, abs_mul, abs_abs, abs_of_nonneg (hxi r)]
    cases s r <;> simp

/-- When `∀ r, 0 ≤ xi r`, `padTailTwo h2` maps `pentaLineSolutions h2 b xi` bijectively onto
`stepAlgSolutions 2 b xi (∑ r, xi r ^ 2) 0`. -/
theorem bijOn_padTailTwo_pentaLineSolutions {n : ℕ} (h2 : 2 ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {xi : Fin n → ℝ} (hxi : ∀ r : Fin n, 0 ≤ xi r) :
    Set.BijOn (padTailTwo h2) (pentaLineSolutions h2 b xi)
      (stepAlgSolutions 2 b xi (∑ r : Fin n, xi r ^ 2) 0 : Set (Fin n → ℝ)) := by
  refine ⟨fun u hu ↦ Finset.mem_coe.mpr
      ((mem_pentaLineSolutions_iff_padTailTwo_mem h2 b hxi u).mp hu),
    (padTailTwo_injective h2).injOn, fun v hv ↦ ?_⟩
  obtain ⟨s, hs_le, rfl⟩ := mem_stepAlgSolutions_iff.mp (Finset.mem_coe.mp hv)
  let cand := bandedCandidateVec b xi s
  have htail : bandedTailNormSq 2 cand = ∑ r : Fin n, xi r ^ 2 :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hs_le)
  have hpad : padTailTwo h2 (tailVecTwo h2 cand) = cand :=
    padTailTwo_tailVecTwo_of_head_zero h2
      ((forall_lt_eq_zero_iff_bandedTailNormSq_eq 2
        (bandedCandidateVec_dotProduct_self b xi s)).mpr htail)
  exact ⟨tailVecTwo h2 cand, (mem_pentaLineSolutions_iff_padTailTwo_mem h2 b hxi _).mpr
    (hpad.symm ▸ Finset.mem_coe.mp hv), hpad⟩

end TailAndLines

/-! ### 2. The `α`-Condition and Pentadiagonal Step Dichotomy -/

section AlphaAndMainTheorem

/-- The pentadiagonal `α`-condition on an orthonormal basis `b` (`2 ≤ n`): there exist a nonempty
proper index set `I ⊂ Finset.univ` with `0 < ∑_{i ∈ I} v_{i, n-1}^2 < 1` and a nonzero slope
`α = ± √(1 / S_I - 1)` such that every basis vector has nonvanishing last coordinate and ratio
`v_{r, n-2} / v_{r, n-1}` equal to `α` on `I` and `-1 / α` outside `I`. -/
def PentaAlphaCondition {n : ℕ} (h2 : 2 ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ I : Finset (Fin n), I.Nonempty ∧ I ≠ Finset.univ ∧
    let S := ∑ i ∈ I, tailVecTwo h2 ⇑(b i) 1 ^ 2
    0 < S ∧ S < 1 ∧
      ∃ α : ℝ, α ≠ 0 ∧
        (α = Real.sqrt (1 / S - 1) ∨ α = -Real.sqrt (1 / S - 1)) ∧
        ∀ r : Fin n, tailVecTwo h2 ⇑(b r) 1 ≠ 0 ∧
          if r ∈ I then tailVecTwo h2 ⇑(b r) 0 / tailVecTwo h2 ⇑(b r) 1 = α
          else tailVecTwo h2 ⇑(b r) 0 / tailVecTwo h2 ⇑(b r) 1 = -1 / α

theorem pentaAlphaCondition_def {n : ℕ} (h2 : 2 ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    PentaAlphaCondition h2 b ↔
      ∃ I : Finset (Fin n), I.Nonempty ∧ I ≠ Finset.univ ∧
        let S := ∑ i ∈ I, tailVecTwo h2 ⇑(b i) 1 ^ 2
        0 < S ∧ S < 1 ∧
          ∃ α : ℝ, α ≠ 0 ∧
            (α = Real.sqrt (1 / S - 1) ∨ α = -Real.sqrt (1 / S - 1)) ∧
            ∀ r : Fin n, tailVecTwo h2 ⇑(b r) 1 ≠ 0 ∧
              if r ∈ I then tailVecTwo h2 ⇑(b r) 0 / tailVecTwo h2 ⇑(b r) 1 = α
              else tailVecTwo h2 ⇑(b r) 0 / tailVecTwo h2 ⇑(b r) 1 = -1 / α := by rfl

/-- Orthogonal-slope characterization of `PentaAlphaCondition`: row-orthonormality forces any
two-slope partition `{α, -1 / α}` (`α ≠ 0`) with nonvanishing last coordinates to have nonempty
proper parts, `0 < S_I < 1`, and `α = ± √(1 / S_I - 1)`. -/
theorem pentaAlphaCondition_iff {n : ℕ} (h2 : 2 ≤ n)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    PentaAlphaCondition h2 b ↔
      (∀ r : Fin n, tailVecTwo h2 ⇑(b r) 1 ≠ 0) ∧
        ∃ α : ℝ, α ≠ 0 ∧ ∀ r : Fin n,
          tailVecTwo h2 ⇑(b r) 0 / tailVecTwo h2 ⇑(b r) 1 = α ∨
            tailVecTwo h2 ⇑(b r) 0 / tailVecTwo h2 ⇑(b r) 1 = -1 / α := by
  classical
  rw [pentaAlphaCondition_def]
  constructor
  · rintro ⟨I, -, -, -, -, α, hα, -, hr⟩
    refine ⟨fun r ↦ (hr r).1, α, hα, fun r ↦ ?_⟩
    have hrr := (hr r).2
    by_cases hmem : r ∈ I
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h] at hrr; exact Or.inl hrr
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem] at hrr; exact Or.inr hrr
  · rintro ⟨hv1, α, hα, hrat⟩
    obtain ⟨-, hsum1, hsum01⟩ := tailVecTwo_row_orthonormal h2 b
    let I : Finset (Fin n) :=
      Finset.univ.filter fun r : Fin n ↦ tailVecTwo h2 ⇑(b r) 0 / tailVecTwo h2 ⇑(b r) 1 = α
    let S := ∑ i ∈ I, tailVecTwo h2 ⇑(b i) 1 ^ 2
    let SJ := ∑ j ∈ Iᶜ, tailVecTwo h2 ⇑(b j) 1 ^ 2
    have hpart : S + SJ = 1 := by dsimp only [S, SJ]; rw [Finset.sum_add_sum_compl, hsum1]
    have hv0_I : ∀ r ∈ I, tailVecTwo h2 ⇑(b r) 0 = α * tailVecTwo h2 ⇑(b r) 1 := fun r hr ↦
      (div_eq_iff (hv1 r)).mp (Finset.mem_filter.mp hr).2
    have hv0_Ic : ∀ r ∈ Iᶜ, tailVecTwo h2 ⇑(b r) 0 = (-1 / α) * tailVecTwo h2 ⇑(b r) 1 :=
      fun r hr ↦ by
        have hnot : tailVecTwo h2 ⇑(b r) 0 / tailVecTwo h2 ⇑(b r) 1 ≠ α := fun heq ↦
          (Finset.mem_compl.mp hr) (Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq⟩)
        exact (div_eq_iff (hv1 r)).mp ((hrat r).resolve_left hnot)
    have horth_S : α * S + (-1 / α) * SJ = 0 := by
      have hsplit := (Finset.sum_add_sum_compl I
        (fun r : Fin n ↦ tailVecTwo h2 ⇑(b r) 0 * tailVecTwo h2 ⇑(b r) 1)).symm
      rw [hsum01] at hsplit
      have h1 : (∑ r ∈ I, tailVecTwo h2 ⇑(b r) 0 * tailVecTwo h2 ⇑(b r) 1) = α * S := by
        dsimp only [S]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r hr ↦ by rw [hv0_I r hr]; ring
      have h2' : (∑ r ∈ Iᶜ, tailVecTwo h2 ⇑(b r) 0 * tailVecTwo h2 ⇑(b r) 1) = (-1 / α) * SJ := by
        dsimp only [SJ]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r hr ↦ by rw [hv0_Ic r hr]; ring
      linarith
    have hSJ_eq : SJ = α ^ 2 * S := by
      have hm := congrArg (α * ·) horth_S
      have hc : α * (α * S + (-1 / α) * SJ) = α ^ 2 * S - SJ := by field_simp [hα]; ring
      rw [hc, mul_zero] at hm; linarith
    have hα_pos : 0 < α ^ 2 := sq_pos_of_ne_zero hα
    have hS_pos : 0 < S := by nlinarith
    have hS_lt : S < 1 := by nlinarith
    have hI_ne : I.Nonempty := by
      by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
      have h0 : S = 0 := by simp [S, hem]
      linarith
    have hI_proper : I ≠ Finset.univ := fun huniv ↦ by
      have h1 : S = 1 := by dsimp only [S]; rw [huniv, hsum1]
      linarith
    have hα_sq : 1 / S - 1 = α ^ 2 := by field_simp [hS_pos.ne']; linarith
    have hα_sqrt : α = Real.sqrt (1 / S - 1) ∨ α = -Real.sqrt (1 / S - 1) := by
      rw [hα_sq, Real.sqrt_sq_eq_abs]
      rcases le_or_gt 0 α with hle | hlt
      · exact Or.inl (abs_of_nonneg hle).symm
      · exact Or.inr (by rw [abs_of_neg hlt, neg_neg])
    refine ⟨I, hI_ne, hI_proper, hS_pos, hS_lt, α, hα, hα_sqrt, fun r ↦ ⟨hv1 r, ?_⟩⟩
    by_cases hmem : r ∈ I
    · simp only [hmem, ↓reduceIte]; exact (Finset.mem_filter.mp hmem).2
    · simp only [hmem, ↓reduceIte]
      exact (div_eq_iff (hv1 r)).mpr (hv0_Ic r (Finset.mem_compl.mpr hmem))

/-- `PentaAlphaCondition` is invariant under permuting basis vectors and multiplying each vector
by a nonzero scalar (in particular `±1` eigenvector sign changes). -/
theorem pentaAlphaCondition_congr_orthonormalBasis {n : ℕ} (h2 : 2 ≤ n)
    {b b' : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} (σ : Fin n ≃ Fin n)
    {s : Fin n → ℝ} (hs : ∀ r : Fin n, s r ≠ 0)
    (hb' : ∀ r : Fin n, ⇑(b' r) = s r • ⇑(b (σ r))) :
    PentaAlphaCondition h2 b ↔ PentaAlphaCondition h2 b' := by
  rw [pentaAlphaCondition_iff h2 b, pentaAlphaCondition_iff h2 b']
  have hratio : ∀ r : Fin n,
      tailVecTwo h2 ⇑(b' r) 0 / tailVecTwo h2 ⇑(b' r) 1 =
        tailVecTwo h2 ⇑(b (σ r)) 0 / tailVecTwo h2 ⇑(b (σ r)) 1 := fun r ↦ by
    simp only [hb' r, tailVecTwo_apply, Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ (hs r)
  have hlast : (∀ r : Fin n, tailVecTwo h2 ⇑(b r) 1 ≠ 0) ↔
      (∀ r : Fin n, tailVecTwo h2 ⇑(b' r) 1 ≠ 0) :=
    ⟨fun h r ↦ by
      simp only [hb' r, tailVecTwo_apply, Pi.smul_apply, smul_eq_mul]
      exact mul_ne_zero (hs r) (h (σ r)),
     fun h j ↦ by
      have hj := h (σ.symm j)
      simp only [hb' (σ.symm j), Equiv.apply_symm_apply, tailVecTwo_apply, Pi.smul_apply,
        smul_eq_mul] at hj
      exact right_ne_zero_of_mul hj⟩
  refine and_congr hlast (exists_congr fun α ↦ and_congr_right fun _ ↦ ?_)
  exact ⟨fun h r ↦ by rw [hratio r]; exact h (σ r), fun h j ↦ by
    have hj := h (σ.symm j); rwa [hratio (σ.symm j), Equiv.apply_symm_apply] at hj⟩

/-- Matrix-level predicate stating that an `m × m` real matrix (`2 ≤ m`) is leading regular and
its canonical eigenbasis `leadingEigenbasisPosLast` satisfies `PentaAlphaCondition`. -/
def IsPentaAlphaMatrix {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (hm2 : 2 ≤ m) : Prop :=
  ∃ hreg : B.IsLeadingRegular, PentaAlphaCondition hm2 (leadingEigenbasisPosLast hreg m le_rfl)

theorem isPentaAlphaMatrix_def {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (hm2 : 2 ≤ m) :
    IsPentaAlphaMatrix B hm2 ↔
      ∃ hreg : B.IsLeadingRegular,
        PentaAlphaCondition hm2 (leadingEigenbasisPosLast hreg m le_rfl) := by rfl

@[simp, grind =]
theorem isPentaAlphaMatrix_iff {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (hm2 : 2 ≤ m) :
    IsPentaAlphaMatrix B hm2 ↔
      ∃ hreg : B.IsLeadingRegular,
        PentaAlphaCondition hm2 (leadingEigenbasisPosLast hreg m le_rfl) := by rfl

private lemma isLeadingRegular_leadingPrincipalSubmatrix {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hn : n ≤ N) :
    (A.leadingPrincipalSubmatrix hn).IsLeadingRegular := by
  have hB : (A.leadingPrincipalSubmatrix hn).IsHermitian :=
    hreg.isHermitian.leadingPrincipalSubmatrix hn
  refine ⟨hB, fun m hm ↦ ?_, fun m hm ↦ ?_⟩
  · have hcast : (A.leadingPrincipalSubmatrix hn).leadingPrincipalSubmatrix hm =
        A.leadingPrincipalSubmatrix (hm.trans hn) := rfl
    rw [IsHermitian.eigenvaluesInc_congr hcast (hB.leadingPrincipalSubmatrix hm)
      (hreg.isHermitian.leadingPrincipalSubmatrix (hm.trans hn))]
    exact hreg.strictMono_eigenvaluesInc hreg.isHermitian (hm.trans hn)
  · have hcast0 : (A.leadingPrincipalSubmatrix hn).leadingPrincipalSubmatrix
        (Nat.le_of_succ_le hm) =
        A.leadingPrincipalSubmatrix ((Nat.le_of_succ_le hm).trans hn) := rfl
    have hcast1 : (A.leadingPrincipalSubmatrix hn).leadingPrincipalSubmatrix hm =
        A.leadingPrincipalSubmatrix (hm.trans hn) := rfl
    rw [IsHermitian.eigenvaluesInc_congr hcast0 _
        (hreg.isHermitian.leadingPrincipalSubmatrix ((Nat.le_of_succ_le hm).trans hn)),
      IsHermitian.eigenvaluesInc_congr hcast1 _
        (hreg.isHermitian.leadingPrincipalSubmatrix (hm.trans hn))]
    exact hreg.disjoint_eigenvaluesInc hreg.isHermitian (hm.trans hn)

private lemma leadingEigenbasisPosLast_tailVecTwo_one_pos {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (h2 : 2 ≤ n) (hn : n ≤ N) (r : Fin n) :
    0 < tailVecTwo h2 ⇑(leadingEigenbasisPosLast hreg n hn r) 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hlast := leadingEigenbasisPosLast_last_pos hreg hn r
  have hidx : (⟨k + 1 - 2 + (1 : Fin 2).1, by omega⟩ : Fin (k + 1)) = Fin.last k :=
    Fin.ext (by simp; omega)
  rw [tailVecTwo_apply, hidx]; exact hlast

/-- Under `A.IsLeadingRegular`, `A.leadingPrincipalSubmatrix hn` (`2 ≤ n`, `n ≤ N`) satisfies
`IsPentaAlphaMatrix` iff `leadingEigenbasisPosLast hreg n hn` satisfies `PentaAlphaCondition`. -/
theorem isLeadingRegular_isPentaAlphaMatrix_iff {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (h2 : 2 ≤ n) (hn : n ≤ N) :
    IsPentaAlphaMatrix (A.leadingPrincipalSubmatrix hn) h2 ↔
      PentaAlphaCondition h2 (leadingEigenbasisPosLast hreg n hn) := by
  rw [isPentaAlphaMatrix_iff]
  have hregB := isLeadingRegular_leadingPrincipalSubmatrix hreg hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hbeq : ∀ hreg' : (A.leadingPrincipalSubmatrix hn).IsLeadingRegular,
      leadingEigenbasisPosLast hreg (k + 1) hn =
        leadingEigenbasisPosLast hreg' (k + 1) le_rfl := fun hreg' ↦
    leadingEigenbasisPosLast_unique hreg' le_rfl _
      (fun i ↦ by
        have hcast : (A.leadingPrincipalSubmatrix hn).leadingPrincipalSubmatrix le_rfl =
            A.leadingPrincipalSubmatrix hn := rfl
        rw [IsHermitian.eigenvaluesInc_congr hcast _
          (hreg.isHermitian.leadingPrincipalSubmatrix hn)]
        exact leadingEigenbasisPosLast_mulVec hreg hn i)
      (fun i ↦ leadingEigenbasisPosLast_last_pos hreg hn i)
  exact ⟨fun ⟨hreg', hα⟩ ↦ (hbeq hreg').symm ▸ hα, fun hα ↦ ⟨hregB, hbeq hregB ▸ hα⟩⟩

private lemma exists_extra_implies_pentaAlphaCondition {n : ℕ} (h2 : 2 ≤ n)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {xi : Fin n → ℝ}
    (hv1 : ∀ r : Fin n, tailVecTwo h2 ⇑(b r) 1 ≠ 0)
    {u₀ u₁ : Fin 2 → ℝ} (hu₀ : u₀ ∈ pentaLineSolutions h2 b xi)
    (hu₁ : u₁ ∈ pentaLineSolutions h2 b xi) (hne_pos : u₁ ≠ u₀) (hne_neg : u₁ ≠ -u₀) :
    PentaAlphaCondition h2 b := by
  let v : Fin n → Fin 2 → ℝ := fun r ↦ tailVecTwo h2 ⇑(b r)
  have hnorm_eq := (pentaLineSolutions_normSq_eq hu₁).trans (pentaLineSolutions_normSq_eq hu₀).symm
  let dp : Fin 2 → ℝ := u₁ - u₀
  let dm : Fin 2 → ℝ := u₁ + u₀
  have hdp_ne : dp 0 ≠ 0 ∨ dp 1 ≠ 0 := by
    by_contra! h
    have h0 : u₁ 0 = u₀ 0 := sub_eq_zero.mp h.1
    have h1 : u₁ 1 = u₀ 1 := sub_eq_zero.mp h.2
    exact hne_pos (by ext i; fin_cases i <;> assumption)
  have hdm_ne : dm 0 ≠ 0 ∨ dm 1 ≠ 0 := by
    by_contra! h
    have h0 : u₁ 0 = (-u₀) 0 := eq_neg_of_add_eq_zero_left h.1
    have h1 : u₁ 1 = (-u₀) 1 := eq_neg_of_add_eq_zero_left h.2
    exact hne_neg (by ext i; fin_cases i <;> assumption)
  have horth : dp 0 * dm 0 + dp 1 * dm 1 = 0 := by dsimp [dp, dm]; linear_combination hnorm_eq
  have hprod_zero : ∀ r : Fin n,
      dp 0 * v r 0 + dp 1 * v r 1 = 0 ∨ dm 0 * v r 0 + dm 1 * v r 1 = 0 := fun r ↦ by
    have hsq : (u₁ 0 * v r 0 + u₁ 1 * v r 1) ^ 2 = (u₀ 0 * v r 0 + u₀ 1 * v r 1) ^ 2 := by
      rw [← sq_abs, ← sq_abs (u₀ 0 * _ + _), mem_pentaLineSolutions_iff.mp hu₁ r,
        mem_pentaLineSolutions_iff.mp hu₀ r]
    exact mul_eq_zero.mp (by dsimp [dp, dm, v]; linear_combination hsq)
  obtain ⟨hsum0, -, -⟩ := tailVecTwo_row_orthonormal h2 b
  have hnot_all_v0 : ¬ (∀ r : Fin n, v r 0 = 0) := fun hall ↦ by
    have hz : (∑ r : Fin n, (tailVecTwo h2 ⇑(b r) 0) ^ 2) = 0 := Finset.sum_eq_zero fun r _ ↦ by
      change v r 0 ^ 2 = 0; rw [hall r]; norm_num
    linarith
  have hdp0 : dp 0 ≠ 0 := fun h0 ↦ hnot_all_v0 fun r ↦ by
    have hdp1 : dp 1 ≠ 0 := hdp_ne.resolve_left (not_not.mpr h0)
    have hdm1 : dm 1 = 0 := by
      rw [h0, zero_mul, zero_add] at horth; exact (mul_eq_zero.mp horth).resolve_left hdp1
    have hdm0 : dm 0 ≠ 0 := hdm_ne.resolve_right (not_not.mpr hdm1)
    rcases hprod_zero r with hp | hm
    · rw [h0, zero_mul, zero_add] at hp; exact absurd hp (mul_ne_zero hdp1 (hv1 r))
    · rw [hdm1, zero_mul, add_zero] at hm; exact (mul_eq_zero.mp hm).resolve_left hdm0
  have hdp1 : dp 1 ≠ 0 := fun h1 ↦ hnot_all_v0 fun r ↦ by
    have hdm0 : dm 0 = 0 := by
      rw [h1, zero_mul, add_zero] at horth; exact (mul_eq_zero.mp horth).resolve_left hdp0
    have hdm1 : dm 1 ≠ 0 := hdm_ne.resolve_left (not_not.mpr hdm0)
    rcases hprod_zero r with hp | hm
    · rw [h1, zero_mul, add_zero] at hp; exact (mul_eq_zero.mp hp).resolve_left hdp0
    · rw [hdm0, zero_mul, zero_add] at hm; exact absurd hm (mul_ne_zero hdm1 (hv1 r))
  have hdm0 : dm 0 ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, zero_add] at horth
    exact hdm_ne.elim (fun h ↦ h h0) (fun h ↦ h ((mul_eq_zero.mp horth).resolve_left hdp1))
  let α := -dp 1 / dp 0
  have hα : α ≠ 0 := div_ne_zero (neg_ne_zero.mpr hdp1) hdp0
  have hdm_slope : -dm 1 / dm 0 = -1 / α := by dsimp [α]; field_simp [hdp0, hdp1, hdm0]; linarith
  refine (pentaAlphaCondition_iff h2 b).mpr ⟨hv1, α, hα, fun r ↦ ?_⟩
  rcases hprod_zero r with hp | hm
  · exact Or.inl ((div_eq_iff (hv1 r)).mpr (by dsimp [α]; field_simp [hdp0]; linarith))
  · exact Or.inr ((div_eq_iff (hv1 r)).mpr (by rw [← hdm_slope]; field_simp [hdm0]; linarith))

private lemma pentaAlphaCondition_four_line_solutions {n : ℕ} (h2 : 2 ≤ n)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {xi : Fin n → ℝ}
    (hxi_pos : ∀ r : Fin n, 0 < xi r)
    {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ∈ pentaLineSolutions h2 b xi)
    (hα_cond : PentaAlphaCondition h2 b) :
    ∃ u₁ : Fin 2 → ℝ,
      u₁ ≠ u₀ ∧ u₁ ≠ -u₀ ∧ u₀ ≠ -u₀ ∧ u₁ ≠ -u₁ ∧
        pentaLineSolutions h2 b xi = ({u₀, -u₀, u₁, -u₁} : Set (Fin 2 → ℝ)) := by
  classical
  obtain ⟨I, ⟨i₀, hi₀⟩, hI_proper, -, -, α, hα, -, hr⟩ := (pentaAlphaCondition_def h2 b).mp hα_cond
  have hIc_ne : Iᶜ.Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty, compl_eq_empty_iff] at hem
    exact hI_proper hem
  obtain ⟨j₀, hj₀⟩ := hIc_ne
  have hj₀_not : j₀ ∉ I := Finset.mem_compl.mp hj₀
  let L₁ : (Fin 2 → ℝ) → ℝ := fun u ↦ α * u 0 + u 1
  let L₂ : (Fin 2 → ℝ) → ℝ := fun u ↦ (-1 / α) * u 0 + u 1
  have hL_inj : ∀ x y : Fin 2 → ℝ, L₁ x = L₁ y → L₂ x = L₂ y → x = y := fun x y h1 h2 ↦ by
    dsimp only [L₁, L₂] at h1 h2
    have hd : (α + 1 / α) * (x 0 - y 0) = 0 := by linear_combination h1 - h2
    have hcoeff : α + 1 / α ≠ 0 := fun hz ↦ by
      have hm := congrArg (α * ·) hz
      have hc : α * (α + 1 / α) = α ^ 2 + 1 := by field_simp [hα]
      rw [hc, mul_zero] at hm; nlinarith
    have hx0 : x 0 = y 0 := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hcoeff)
    have hx1 : x 1 = y 1 := by rw [hx0] at h1; linarith
    ext k; fin_cases k <;> assumption
  have hrel_I : ∀ (u : Fin 2 → ℝ), ∀ r ∈ I,
      u 0 * tailVecTwo h2 ⇑(b r) 0 + u 1 * tailVecTwo h2 ⇑(b r) 1 =
        tailVecTwo h2 ⇑(b r) 1 * L₁ u := fun u r hmem ↦ by
    have hrr := (hr r).2; simp only [hmem, ↓reduceIte] at hrr
    rw [(div_eq_iff (hr r).1).mp hrr]; dsimp [L₁]; ring
  have hrel_Ic : ∀ (u : Fin 2 → ℝ), ∀ r ∉ I,
      u 0 * tailVecTwo h2 ⇑(b r) 0 + u 1 * tailVecTwo h2 ⇑(b r) 1 =
        tailVecTwo h2 ⇑(b r) 1 * L₂ u := fun u r hmem ↦ by
    have hrr := (hr r).2; simp only [hmem, ↓reduceIte] at hrr
    rw [(div_eq_iff (hr r).1).mp hrr]; dsimp [L₂]; ring
  have hu₀' := mem_pentaLineSolutions_iff.mp hu₀
  have hchar : ∀ u : Fin 2 → ℝ,
      u ∈ pentaLineSolutions h2 b xi ↔ |L₁ u| = |L₁ u₀| ∧ |L₂ u| = |L₂ u₀| := fun u ↦ by
    rw [mem_pentaLineSolutions_iff]
    refine ⟨fun hu ↦ ⟨mul_left_cancel₀ (abs_ne_zero.mpr (hr i₀).1) ?_,
        mul_left_cancel₀ (abs_ne_zero.mpr (hr j₀).1) ?_⟩, fun ⟨h1, h2'⟩ r ↦ ?_⟩
    · rw [← abs_mul, ← abs_mul, ← hrel_I u i₀ hi₀, ← hrel_I u₀ i₀ hi₀, hu i₀, hu₀' i₀]
    · rw [← abs_mul, ← abs_mul, ← hrel_Ic u j₀ hj₀_not, ← hrel_Ic u₀ j₀ hj₀_not, hu j₀, hu₀' j₀]
    · by_cases hmem : r ∈ I
      · rw [hrel_I u r hmem, abs_mul, h1, ← abs_mul, ← hrel_I u₀ r hmem, hu₀' r]
      · rw [hrel_Ic u r hmem, abs_mul, h2', ← abs_mul, ← hrel_Ic u₀ r hmem, hu₀' r]
  have hp0_ne : L₁ u₀ ≠ 0 := fun hz ↦ by
    have := hxi_pos i₀; rw [← hu₀' i₀, hrel_I u₀ i₀ hi₀, hz, mul_zero, abs_zero] at this
    exact lt_irrefl 0 this
  have hq0_ne : L₂ u₀ ≠ 0 := fun hz ↦ by
    have := hxi_pos j₀; rw [← hu₀' j₀, hrel_Ic u₀ j₀ hj₀_not, hz, mul_zero, abs_zero] at this
    exact lt_irrefl 0 this
  let u₁ : Fin 2 → ℝ :=
    ![α / (α ^ 2 + 1) * (-L₁ u₀ - L₂ u₀), (-L₁ u₀ + α ^ 2 * L₂ u₀) / (α ^ 2 + 1)]
  have hden : α ^ 2 + 1 ≠ 0 := by positivity
  have hL₁_u₁ : L₁ u₁ = -L₁ u₀ := by
    simp only [L₁, u₁, cons_val_zero, cons_val_one]; field_simp [hden]; ring
  have hL₂_u₁ : L₂ u₁ = L₂ u₀ := by
    simp only [L₂, u₁, cons_val_zero, cons_val_one]; field_simp [hα, hden]; ring
  have hL₁_neg : ∀ x : Fin 2 → ℝ, L₁ (-x) = -L₁ x := fun x ↦ by dsimp [L₁]; simp; ring
  have hL₂_neg : ∀ x : Fin 2 → ℝ, L₂ (-x) = -L₂ x := fun x ↦ by dsimp [L₂]; simp; ring
  refine ⟨u₁,
    fun h ↦ hp0_ne (by linarith [congrArg L₁ h, hL₁_u₁]),
    fun h ↦ hq0_ne (by linarith [congrArg L₂ h, hL₂_u₁, hL₂_neg u₀]),
    fun h ↦ hp0_ne (by linarith [congrArg L₁ h, hL₁_neg u₀]),
    fun h ↦ hq0_ne (by linarith [congrArg L₂ h, hL₂_u₁, hL₂_neg u₁]), ?_⟩
  ext u
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, hchar u]
  constructor
  · rintro ⟨h1, h2'⟩
    rcases abs_eq_abs.mp h1 with h1p | h1n <;> rcases abs_eq_abs.mp h2' with h2p | h2n
    · exact Or.inl (hL_inj u u₀ h1p h2p)
    · exact Or.inr (Or.inr (Or.inr (hL_inj u (-u₁)
        (by rw [hL₁_neg, hL₁_u₁, neg_neg, h1p]) (by rw [hL₂_neg, hL₂_u₁, h2n]))))
    · exact Or.inr (Or.inr (Or.inl (hL_inj u u₁ (by rw [hL₁_u₁, h1n]) (by rw [hL₂_u₁, h2p]))))
    · exact Or.inr (Or.inl (hL_inj u (-u₀) (by rw [hL₁_neg, h1n]) (by rw [hL₂_neg, h2n])))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨rfl, rfl⟩
    · rw [hL₁_neg, hL₂_neg, abs_neg, abs_neg]; exact ⟨rfl, rfl⟩
    · rw [hL₁_u₁, hL₂_u₁, abs_neg]; exact ⟨rfl, rfl⟩
    · rw [hL₁_neg, hL₂_neg, hL₁_u₁, hL₂_u₁, neg_neg, abs_neg]; exact ⟨rfl, rfl⟩

/-- Pentadiagonal bordered reconstruction dichotomy: for any regular `(2, 2)`-banded symmetric
matrix `A` and step `2 ≤ n` (`n + 1 ≤ N`), Algorithm 1 at tolerance `0` produces either 2
antipodal solutions `{a, -a}` (when `¬ PentaAlphaCondition`, uniquely disambiguated by the sign of
a nonzero superdiagonal entry `A_{n-2, n}`) or 4 solutions `{a, -a, w, -w}` (if and only if
`PentaAlphaCondition` holds). -/
theorem thm_penta_main {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hAb : A.IsBanded 2 2) (h2 : 2 ≤ n) (hn : n + 1 ≤ N) :
    let a := leadingBorderVec A hn
    let b := leadingEigenbasisPosLast hreg n (Nat.le_of_succ_le hn)
    let xi : Fin n → ℝ := fun r ↦ |a ⬝ᵥ ⇑(b r)|
    let Rsq := leadingBorderNormSq A hn
    a ≠ 0 ∧ a ≠ -a ∧
      2 ≤ (stepAlgSolutions 2 b xi Rsq 0).card ∧
      (stepAlgSolutions 2 b xi Rsq 0).card ≤ 4 ∧
      (¬ PentaAlphaCondition h2 b ↔
        (stepAlgSolutions 2 b xi Rsq 0 : Set (Fin n → ℝ)) = {a, -a} ∧
          (stepAlgSolutions 2 b xi Rsq 0).card = 2) ∧
      (¬ PentaAlphaCondition h2 b → A ⟨n - 2, by omega⟩ ⟨n, hn⟩ ≠ 0 →
        ∀ v : Fin n → ℝ,
          (v ∈ stepAlgSolutions 2 b xi Rsq 0 ∧
              signInd (v ⟨n - 2, by omega⟩) = signInd (A ⟨n - 2, by omega⟩ ⟨n, hn⟩)) ↔
            v = a) ∧
      (PentaAlphaCondition h2 b ↔ (stepAlgSolutions 2 b xi Rsq 0).card = 4) ∧
      (PentaAlphaCondition h2 b ↔
        ∃ w ∈ stepAlgSolutions 2 b xi Rsq 0, w ≠ a ∧ w ≠ -a ∧
          (stepAlgSolutions 2 b xi Rsq 0 : Set (Fin n → ℝ)) = {a, -a, w, -w}) := by
  classical
  dsimp only
  let a := leadingBorderVec A hn
  let b := leadingEigenbasisPosLast hreg n (Nat.le_of_succ_le hn)
  let xi : Fin n → ℝ := fun r ↦ |a ⬝ᵥ ⇑(b r)|
  let Rsq := leadingBorderNormSq A hn
  have hxi_pos : ∀ r : Fin n, 0 < xi r := fun r ↦
    (isLeadingRegular_abs_border_dotProduct_pos hreg hn r).2
  have hRsq_eq : Rsq = ∑ r : Fin n, xi r ^ 2 := by
    rw [show Rsq = a ⬝ᵥ a from isHermitian_leadingBorderNormSq_eq_dotProduct hreg.isHermitian hn,
      dotProduct_self_eq_sum_orthonormalBasis b a]
    exact Finset.sum_congr rfl fun r _ ↦ (sq_abs _).symm
  let u₀ := tailVecTwo h2 a
  have ha_pad : padTailTwo h2 u₀ = a := (isBanded_two_leadingBorderVec_eq_padTailTwo hAb h2 hn).symm
  have hu₀ : u₀ ∈ pentaLineSolutions h2 b xi := mem_pentaLineSolutions_iff.mpr fun r ↦ by
    dsimp only [xi]; conv_rhs => arg 1; rw [← ha_pad, padTailTwo_dotProduct h2 u₀ ⇑(b r)]
  have hv1_ne : ∀ r : Fin n, tailVecTwo h2 ⇑(b r) 1 ≠ 0 := fun r ↦
    (leadingEigenbasisPosLast_tailVecTwo_one_pos hreg h2 (Nat.le_of_succ_le hn) r).ne'
  have ha_ne0 : a ≠ 0 := fun hz ↦ by
    have h0 := hxi_pos ⟨0, by omega⟩; dsimp only [xi] at h0
    rw [hz, zero_dotProduct, abs_zero] at h0; exact lt_irrefl 0 h0
  have ha_ne_neg : a ≠ -a := fun heq ↦ ha_ne0 <| by
    ext k; have hk := congrFun heq k; simp only [Pi.neg_apply, Pi.zero_apply] at hk ⊢; linarith
  have hbij := bijOn_padTailTwo_pentaLineSolutions h2 b fun r ↦ (hxi_pos r).le
  rw [← hRsq_eq] at hbij
  have hcase_not : ¬ PentaAlphaCondition h2 b →
      (stepAlgSolutions 2 b xi Rsq 0 : Set (Fin n → ℝ)) = {a, -a} ∧
        (stepAlgSolutions 2 b xi Rsq 0).card = 2 := fun hnot ↦ by
    have hS : pentaLineSolutions h2 b xi = ({u₀, -u₀} : Set (Fin 2 → ℝ)) := by
      ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hu ↦ ?_, fun h ↦ h.elim (· ▸ hu₀) (· ▸ neg_mem_pentaLineSolutions_iff.mpr hu₀)⟩
      by_contra! hne
      exact hnot (exists_extra_implies_pentaAlphaCondition h2 hv1_ne hu₀ hu hne.1 hne.2)
    have hset : (stepAlgSolutions 2 b xi Rsq 0 : Set (Fin n → ℝ)) = {a, -a} := by
      rw [← hbij.image_eq, hS, Set.image_insert_eq, Set.image_singleton, ha_pad, padTailTwo_neg,
        ha_pad]
    have hfset : stepAlgSolutions 2 b xi Rsq 0 = ({a, -a} : Finset (Fin n → ℝ)) :=
      Finset.coe_inj.mp (by simpa using hset)
    exact ⟨hset, by rw [hfset, Finset.card_pair ha_ne_neg]⟩
  have hcase_yes : PentaAlphaCondition h2 b →
      ∃ w ∈ stepAlgSolutions 2 b xi Rsq 0, w ≠ a ∧ w ≠ -a ∧
        (stepAlgSolutions 2 b xi Rsq 0 : Set (Fin n → ℝ)) = {a, -a, w, -w} ∧
        (stepAlgSolutions 2 b xi Rsq 0).card = 4 := fun hα ↦ by
    obtain ⟨u₁, hne1, hne2, _, hne4, hS⟩ :=
      pentaAlphaCondition_four_line_solutions h2 hxi_pos hu₀ hα
    let w := padTailTwo h2 u₁
    have hw_ne_a : w ≠ a := fun h ↦ hne1 (padTailTwo_injective h2 (h.trans ha_pad.symm))
    have hw_ne_na : w ≠ -a := fun h ↦
      hne2 (padTailTwo_injective h2 (h.trans (by rw [← ha_pad, padTailTwo_neg])))
    have hw_ne_nw : w ≠ -w := fun h ↦
      hne4 (padTailTwo_injective h2 (h.trans (padTailTwo_neg h2 u₁).symm))
    have hset : (stepAlgSolutions 2 b xi Rsq 0 : Set (Fin n → ℝ)) = {a, -a, w, -w} := by
      rw [← hbij.image_eq, hS]
      simp [Set.image_insert_eq, ha_pad, w]
    have hfset : stepAlgSolutions 2 b xi Rsq 0 = ({a, -a, w, -w} : Finset (Fin n → ℝ)) :=
      Finset.coe_inj.mp (by simpa using hset)
    have hm1 : a ∉ ({-a, w, -w} : Finset (Fin n → ℝ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨ha_ne_neg, hw_ne_a.symm, fun h ↦ hw_ne_na ?_⟩
      ext k; have hk := congrFun h k; simp only [Pi.neg_apply] at hk ⊢; linarith
    have hm2 : -a ∉ ({w, -w} : Finset (Fin n → ℝ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hw_ne_na.symm, fun h ↦ hw_ne_a ?_⟩
      ext k; have hk := congrFun h k; simp only [Pi.neg_apply] at hk ⊢; linarith
    have hc4 : (stepAlgSolutions 2 b xi Rsq 0).card = 4 := by
      rw [hfset, Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
        Finset.card_pair hw_ne_nw]
    exact ⟨w, Finset.mem_coe.mp (by rw [hset]; simp), hw_ne_a, hw_ne_na, hset, hc4⟩
  have hcard_bounds : 2 ≤ (stepAlgSolutions 2 b xi Rsq 0).card ∧
      (stepAlgSolutions 2 b xi Rsq 0).card ≤ 4 := by
    by_cases hα : PentaAlphaCondition h2 b
    · obtain ⟨_, _, _, _, _, hc4⟩ := hcase_yes hα; exact ⟨by linarith, by linarith⟩
    · obtain ⟨_, hc2⟩ := hcase_not hα; exact ⟨by linarith, by linarith⟩
  have hsign_sel : ¬ PentaAlphaCondition h2 b → A ⟨n - 2, by omega⟩ ⟨n, hn⟩ ≠ 0 →
      ∀ v : Fin n → ℝ,
        (v ∈ stepAlgSolutions 2 b xi Rsq 0 ∧
            signInd (v ⟨n - 2, by omega⟩) = signInd (A ⟨n - 2, by omega⟩ ⟨n, hn⟩)) ↔
          v = a := fun hnot hAne v ↦ by
    have hset := (hcase_not hnot).1
    have ha_entry : a ⟨n - 2, by omega⟩ = A ⟨n - 2, by omega⟩ ⟨n, hn⟩ := by
      dsimp only [a]; rw [leadingBorderVec_apply]; rfl
    rw [← Finset.mem_coe, hset, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hv ↦ by subst hv; exact ⟨Or.inl rfl, by rw [ha_entry]⟩⟩
    rintro ⟨rfl | rfl, hsgn⟩
    · rfl
    · exfalso; simp only [Pi.neg_apply, ha_entry] at hsgn
      rcases lt_trichotomy (A ⟨n - 2, by omega⟩ ⟨n, hn⟩) 0 with hlt | heq | hgt
      · rw [signInd_neg_of_neg hlt, signInd_pos_of_nonneg (by linarith)] at hsgn; norm_num at hsgn
      · exact hAne heq
      · rw [signInd_pos_of_nonneg hgt.le, signInd_neg_of_neg (by linarith)] at hsgn
        norm_num at hsgn
  refine ⟨ha_ne0, ha_ne_neg, hcard_bounds.1, hcard_bounds.2, ?_, hsign_sel, ?_, ?_⟩
  · exact ⟨hcase_not, fun ⟨_, hc2⟩ hα ↦ by linarith [(hcase_yes hα).choose_spec.2.2.2.2]⟩
  · exact ⟨fun hα ↦ (hcase_yes hα).choose_spec.2.2.2.2, fun hc4 ↦ by
      by_contra hnot; linarith [(hcase_not hnot).2]⟩
  · refine ⟨fun hα ↦ ?_, fun ⟨w, hw_mem, hw1, hw2, _⟩ ↦ ?_⟩
    · obtain ⟨w, hw_mem, hw1, hw2, hset, _⟩ := hcase_yes hα
      exact ⟨w, hw_mem, hw1, hw2, hset⟩
    · by_contra hnot
      have hmem : w ∈ ({a, -a} : Set (Fin n → ℝ)) := (hcase_not hnot).1 ▸ Finset.mem_coe.mpr hw_mem
      exact hmem.elim hw1 hw2

end AlphaAndMainTheorem

/-! ### 3. `n = 2` Validity, Trailing `2 × 2` Commutativity, Genericity, and Line Distance Bound -/

section GenericityAndDistance

/-- Every regular real symmetric matrix `A` with `2 ≤ N` satisfies `PentaAlphaCondition` on its
`2 × 2` leading principal minor. -/
theorem isLeadingRegular_fin_two_pentaAlphaCondition {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (h2 : 2 ≤ N) :
    PentaAlphaCondition (le_rfl : 2 ≤ 2) (leadingEigenbasisPosLast hreg 2 h2) := by
  let b := leadingEigenbasisPosLast hreg 2 h2
  have hv0_pos : 0 < ⇑(b 0) 1 := leadingEigenbasisPosLast_last_pos hreg h2 0
  have hv1_pos : 0 < ⇑(b 1) 1 := leadingEigenbasisPosLast_last_pos hreg h2 1
  have hv1_ne : ∀ r : Fin 2, tailVecTwo le_rfl ⇑(b r) 1 ≠ 0 := fun r ↦ by
    fin_cases r <;> [exact hv0_pos.ne'; exact hv1_pos.ne']
  obtain ⟨hsum0, -, hsum01⟩ := tailVecTwo_row_orthonormal le_rfl b
  rw [Fin.sum_univ_two, tailVecTwo_apply, tailVecTwo_apply] at hsum0
  rw [Fin.sum_univ_two, tailVecTwo_apply, tailVecTwo_apply, tailVecTwo_apply, tailVecTwo_apply]
    at hsum01
  change (⇑(b 0) 0) ^ 2 + (⇑(b 1) 0) ^ 2 = 1 at hsum0
  change ⇑(b 0) 0 * ⇑(b 0) 1 + ⇑(b 1) 0 * ⇑(b 1) 1 = 0 at hsum01
  have hb00_ne : ⇑(b 0) 0 ≠ 0 := fun hz ↦ by
    rw [hz, zero_mul, zero_add] at hsum01
    have hb10 : ⇑(b 1) 0 = 0 := (mul_eq_zero.mp hsum01).resolve_right hv1_pos.ne'
    rw [hz, hb10] at hsum0; norm_num at hsum0
  have horth_col : ⇑(b 0) 0 * ⇑(b 1) 0 + ⇑(b 0) 1 * ⇑(b 1) 1 = 0 := by
    have hinner := orthonormal_iff_ite.mp b.orthonormal 0 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two] at hinner
    simp only [Fin.isValue, Fin.zero_eq_one_iff, Nat.succ_ne_self, ↓reduceIte] at hinner
    linarith
  refine (pentaAlphaCondition_iff le_rfl b).mpr
    ⟨hv1_ne, ⇑(b 0) 0 / ⇑(b 0) 1, div_ne_zero hb00_ne hv0_pos.ne', fun r ↦ ?_⟩
  fin_cases r
  · rw [tailVecTwo_apply, tailVecTwo_apply]; exact Or.inl rfl
  · refine Or.inr ?_
    rw [tailVecTwo_apply, tailVecTwo_apply]
    change ⇑(b 1) 0 / ⇑(b 1) 1 = -1 / (⇑(b 0) 0 / ⇑(b 0) 1)
    field_simp [hb00_ne, hv0_pos.ne', hv1_pos.ne']; linarith

/-- Every regular `2 × 2` symmetric matrix satisfies `IsPentaAlphaMatrix`, including every
`matTwoFromSpectra a00 lam1 lam2 s` with `lam1 < a00 < lam2` and `s ^ 2 = 1`. -/
theorem matTwoFromSpectra_isPentaAlphaMatrix {a00 lam1 lam2 s : ℝ}
    (h1 : lam1 < a00) (h2 : a00 < lam2) (hs : s ^ 2 = 1) :
    IsPentaAlphaMatrix (matTwoFromSpectra a00 lam1 lam2 s) le_rfl ∧
      ∀ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsLeadingRegular → IsPentaAlphaMatrix B le_rfl := by
  have hall : ∀ B : Matrix (Fin 2) (Fin 2) ℝ, B.IsLeadingRegular → IsPentaAlphaMatrix B le_rfl :=
    fun B hreg ↦ (isPentaAlphaMatrix_iff B le_rfl).mpr
      ⟨hreg, isLeadingRegular_fin_two_pentaAlphaCondition hreg le_rfl⟩
  refine ⟨hall _ ?_, hall⟩
  let M := matTwoFromSpectra a00 lam1 lam2 s
  have hM : M.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M, matTwoFromSpectra_apply]
  rw [isLeadingRegular_iff_isCoprime_charpoly hM]
  intro k hk
  have hk_cases : k = 0 ∨ k = 1 := by omega
  rcases hk_cases with rfl | rfl
  · rw [Matrix.charpoly_isEmpty]; exact isCoprime_one_left
  · let c := (a00 - lam1) * (lam2 - a00)
    have hc_ne : c ≠ 0 := (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)).ne'
    have hc1 : (M.leadingPrincipalSubmatrix (Nat.le_of_succ_le hk)).charpoly =
        Polynomial.X - Polynomial.C a00 := by
      rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]; simp [M]
    have hc2 : (M.leadingPrincipalSubmatrix hk).charpoly =
        (Polynomial.X - Polynomial.C a00) * (Polynomial.X - Polynomial.C (lam1 + lam2 - a00)) -
          Polynomial.C c := by
      have hsub : M.leadingPrincipalSubmatrix hk = M := rfl
      have h00 : M 0 0 = a00 := by simp [M]
      have h11 : M 1 1 = lam1 + lam2 - a00 := by simp [M]
      have h01 : M 0 1 = s * Real.sqrt c := by simp [M, c]
      have h10 : M 1 0 = s * Real.sqrt c := by simp [M, c]
      have hoff : (s * Real.sqrt c) ^ 2 = c := by
        rw [mul_pow, hs, one_mul, Real.sq_sqrt (mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)).le]
      rw [hsub, Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply_eq,
        Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ (by decide),
        Matrix.charmatrix_apply_ne _ _ _ (by decide), h00, h11, h01, h10, neg_mul_neg,
        ← Polynomial.C_mul, ← sq, hoff]
    rw [hc1, hc2]
    refine ⟨Polynomial.C c⁻¹ * (Polynomial.X - Polynomial.C (lam1 + lam2 - a00)),
      -Polynomial.C c⁻¹, ?_⟩
    have hinv : Polynomial.C c⁻¹ * Polynomial.C c = 1 := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hc_ne, Polynomial.C_1]
    linear_combination hinv

private def tailSubTwo {n : ℕ} (h2 : 2 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  M.submatrix (fun i : Fin 2 ↦ ⟨n - 2 + i.1, by omega⟩)
    (fun j : Fin 2 ↦ ⟨n - 2 + j.1, by omega⟩)

private lemma matrix_entry_eq_sum_eigenbasis {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {μ : Fin n → ℝ}
    (hb : ∀ r : Fin n, M *ᵥ ⇑(b r) = μ r • ⇑(b r)) (k l : Fin n) :
    M k l = ∑ r : Fin n, μ r * ⇑(b r) k * ⇑(b r) l := by
  have hcol : M k l = (M *ᵥ Pi.single l (1 : ℝ)) k := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [hcol, ← sum_basis_apply_smul_eq b (Pi.single l (1 : ℝ)), mulVec_sum]
  simp only [Finset.sum_apply, mulVec_smul, hb, Pi.smul_apply, smul_eq_mul, single_one_dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tailSubTwo_decomp_of_pentaAlpha {n : ℕ} (h2 : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {μ : Fin n → ℝ}
    (hb : ∀ r : Fin n, M *ᵥ ⇑(b r) = μ r • ⇑(b r)) {I : Finset (Fin n)} {α : ℝ}
    (hr : ∀ r : Fin n, tailVecTwo h2 ⇑(b r) 1 ≠ 0 ∧
      if r ∈ I then tailVecTwo h2 ⇑(b r) 0 / tailVecTwo h2 ⇑(b r) 1 = α
      else tailVecTwo h2 ⇑(b r) 0 / tailVecTwo h2 ⇑(b r) 1 = -1 / α) :
    ∃ cI cJ : ℝ,
      tailSubTwo h2 M 0 0 = α ^ 2 * cI + (1 / α ^ 2) * cJ ∧
      tailSubTwo h2 M 0 1 = α * cI - (1 / α) * cJ ∧
      tailSubTwo h2 M 1 0 = α * cI - (1 / α) * cJ ∧
      tailSubTwo h2 M 1 1 = cI + cJ := by
  classical
  have hv0_I : ∀ r ∈ I, tailVecTwo h2 ⇑(b r) 0 = α * tailVecTwo h2 ⇑(b r) 1 := fun r hmem ↦ by
    have hrr := (hr r).2; simp only [hmem, ↓reduceIte] at hrr; exact (div_eq_iff (hr r).1).mp hrr
  have hv0_Ic : ∀ r ∈ Iᶜ, tailVecTwo h2 ⇑(b r) 0 = (-1 / α) * tailVecTwo h2 ⇑(b r) 1 :=
    fun r hmem ↦ by
      have hnot : r ∉ I := Finset.mem_compl.mp hmem
      have hrr := (hr r).2; simp only [hnot, ↓reduceIte] at hrr; exact (div_eq_iff (hr r).1).mp hrr
  have hentry : ∀ i j : Fin 2, tailSubTwo h2 M i j =
      (∑ r ∈ I, μ r * tailVecTwo h2 ⇑(b r) i * tailVecTwo h2 ⇑(b r) j) +
        (∑ r ∈ Iᶜ, μ r * tailVecTwo h2 ⇑(b r) i * tailVecTwo h2 ⇑(b r) j) := fun i j ↦ by
    rw [tailSubTwo, submatrix_apply, matrix_entry_eq_sum_eigenbasis hb,
      ← Finset.sum_add_sum_compl I]
    rfl
  refine ⟨∑ r ∈ I, μ r * tailVecTwo h2 ⇑(b r) 1 ^ 2,
    ∑ r ∈ Iᶜ, μ r * tailVecTwo h2 ⇑(b r) 1 ^ 2, ?_, ?_, ?_, ?_⟩
  · rw [hentry 0 0, Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun r hm ↦ by rw [hv0_I r hm]; ring)
      (Finset.sum_congr rfl fun r hm ↦ by rw [hv0_Ic r hm]; ring)
  · rw [hentry 0 1, sub_eq_add_neg, Finset.mul_sum, ← neg_mul, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun r hm ↦ by rw [hv0_I r hm]; ring)
      (Finset.sum_congr rfl fun r hm ↦ by rw [hv0_Ic r hm]; ring)
  · rw [hentry 1 0, sub_eq_add_neg, Finset.mul_sum, ← neg_mul, Finset.mul_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun r hm ↦ by rw [hv0_I r hm]; ring)
      (Finset.sum_congr rfl fun r hm ↦ by rw [hv0_Ic r hm]; ring)
  · rw [hentry 1 1]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      (Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Necessary polynomial condition for `PentaAlphaCondition`: if `B` has an orthonormal eigenbasis
satisfying `PentaAlphaCondition h2 b`, then the trailing `2 × 2` principal blocks of `B` and
`B ^ 2` commute. -/
theorem commute_tailTwo_sq_of_pentaAlphaCondition {n : ℕ} (h2 : 2 ≤ n)
    {B : Matrix (Fin n) (Fin n) ℝ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r : Fin n, B *ᵥ ⇑(b r) = lam r • ⇑(b r))
    (hα_cond : PentaAlphaCondition h2 b) :
    Commute
      (B.submatrix (fun i : Fin 2 ↦ ⟨n - 2 + i.1, by omega⟩)
        (fun j : Fin 2 ↦ ⟨n - 2 + j.1, by omega⟩))
      ((B ^ 2).submatrix (fun i : Fin 2 ↦ ⟨n - 2 + i.1, by omega⟩)
        (fun j : Fin 2 ↦ ⟨n - 2 + j.1, by omega⟩)) := by
  obtain ⟨I, -, -, -, -, α, hα, -, hr⟩ := (pentaAlphaCondition_def h2 b).mp hα_cond
  have hb2 : ∀ r : Fin n, (B ^ 2) *ᵥ ⇑(b r) = (lam r ^ 2) • ⇑(b r) := fun r ↦ by
    rw [sq, ← mulVec_mulVec, hb r, mulVec_smul, hb r, smul_smul, ← sq]
  obtain ⟨c₁, d₁, h1_00, h1_01, h1_10, h1_11⟩ := tailSubTwo_decomp_of_pentaAlpha h2 hb hr
  obtain ⟨c₂, d₂, h2_00, h2_01, h2_10, h2_11⟩ := tailSubTwo_decomp_of_pentaAlpha h2 hb2 hr
  change tailSubTwo h2 B * tailSubTwo h2 (B ^ 2) = tailSubTwo h2 (B ^ 2) * tailSubTwo h2 B
  ext i j
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, h1_00, h1_01, h1_10, h2_00,
      h2_01, h2_10]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, h1_00, h1_01, h1_11, h2_00,
      h2_01, h2_11]; field_simp [hα]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, h1_00, h1_10, h1_11, h2_00,
      h2_10, h2_11]; field_simp [hα]; ring
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, h1_01, h1_10, h1_11, h2_01,
      h2_10, h2_11]; ring

private noncomputable def tailCommutatorPoly {N n : ℕ} (h2 : 2 ≤ n) (hn : n ≤ N)
    (w : bandedSymmSubmodule N 2) : ℝ :=
  let B := (((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
    Matrix (Fin N) (Fin N) ℝ)).leadingPrincipalSubmatrix hn
  (tailSubTwo h2 B * tailSubTwo h2 (B ^ 2) - tailSubTwo h2 (B ^ 2) * tailSubTwo h2 B) 0 1

private lemma analyticOnNhd_tailCommutatorPoly {N n : ℕ} (h2 : 2 ≤ n) (hn : n ≤ N) :
    AnalyticOnNhd ℝ (tailCommutatorPoly h2 hn) Set.univ := by
  let emb : bandedSymmSubmodule N 2 →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
    { toFun := fun w ↦ ((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
        Matrix (Fin N) (Fin N) ℝ)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_subtype_val.comp continuous_subtype_val }
  have hentry : ∀ i j : Fin N, AnalyticOnNhd ℝ (fun w ↦ emb w i j) Set.univ := fun i j ↦ by
    let proj : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (continuous_apply j).comp (continuous_apply i) }
    exact (proj.comp emb).analyticOnNhd Set.univ
  have hB : ∀ i j : Fin n,
      AnalyticOnNhd ℝ (fun w ↦ (emb w).leadingPrincipalSubmatrix hn i j) Set.univ :=
    fun i j ↦ hentry (Fin.castLE hn i) (Fin.castLE hn j)
  have hB2 : ∀ i j : Fin n,
      AnalyticOnNhd ℝ (fun w ↦ ((emb w).leadingPrincipalSubmatrix hn ^ 2) i j) Set.univ :=
    fun i j ↦ by
      simp_rw [sq, Matrix.mul_apply]
      exact Finset.analyticOnNhd_fun_sum _ fun k _ ↦ (hB i k).mul (hB k j)
  let k0 : Fin n := ⟨n - 2, by omega⟩
  let k1 : Fin n := ⟨n - 2 + 1, by omega⟩
  have heq : tailCommutatorPoly h2 hn = fun w : bandedSymmSubmodule N 2 ↦
      ((emb w).leadingPrincipalSubmatrix hn k0 k0 *
          ((emb w).leadingPrincipalSubmatrix hn ^ 2) k0 k1 +
        (emb w).leadingPrincipalSubmatrix hn k0 k1 *
          ((emb w).leadingPrincipalSubmatrix hn ^ 2) k1 k1) -
      (((emb w).leadingPrincipalSubmatrix hn ^ 2) k0 k0 *
          (emb w).leadingPrincipalSubmatrix hn k0 k1 +
        ((emb w).leadingPrincipalSubmatrix hn ^ 2) k0 k1 *
          (emb w).leadingPrincipalSubmatrix hn k1 k1) := by
    funext w; simp [tailCommutatorPoly, tailSubTwo, emb, Matrix.mul_apply, Fin.sum_univ_two, k0, k1]
  rw [heq]
  exact (((hB k0 k0).mul (hB2 k0 k1)).fun_add ((hB k0 k1).mul (hB2 k1 k1))).fun_sub
    (((hB2 k0 k0).mul (hB k0 k1)).fun_add ((hB2 k0 k1).mul (hB k1 k1)))

private lemma exists_tailCommutatorPoly_ne_zero {N n : ℕ} (h3 : 3 ≤ n) (hn : n ≤ N) :
    ∃ w₀ : bandedSymmSubmodule N 2, tailCommutatorPoly (by omega) hn w₀ ≠ 0 := by
  let i0 : Fin N := ⟨n - 3, by omega⟩
  let i1 : Fin N := ⟨n - 2, by omega⟩
  let i2 : Fin N := ⟨n - 2 + 1, by omega⟩
  let M₀ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
    if (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0) ∨ (i = i1 ∧ j = i2) ∨ (i = i2 ∧ j = i1)
    then 1 else 0
  have hsymm : M₀.IsHermitian := by
    ext i j; simp only [conjTranspose_apply, star_trivial, M₀, Matrix.of_apply]
    have hiff : ((j = i0 ∧ i = i1) ∨ (j = i1 ∧ i = i0) ∨ (j = i1 ∧ i = i2) ∨ (j = i2 ∧ i = i1)) ↔
        ((i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0) ∨ (i = i1 ∧ j = i2) ∨ (i = i2 ∧ j = i1)) := by
      tauto
    simp [hiff]
  have hband : M₀.IsBanded 2 2 := by
    rw [isBanded_def]; intro i j hgt; simp only [M₀, Matrix.of_apply]
    refine ite_eq_right_iff.mpr ?_
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      · simp only [i0, i1, i2] at hgt; omega
  let w₀ : bandedSymmSubmodule N 2 := ⟨⟨M₀, Matrix.isHermitian_iff_isSelfAdjoint.mp hsymm⟩, hband⟩
  refine ⟨w₀, ?_⟩
  let j0 : Fin n := ⟨n - 3, by omega⟩
  let j1 : Fin n := ⟨n - 2, by omega⟩
  let j2 : Fin n := ⟨n - 2 + 1, by omega⟩
  let B₀ := M₀.leadingPrincipalSubmatrix hn
  have hB₀ : ∀ a b : Fin n, B₀ a b =
      if (a = j0 ∧ b = j1) ∨ (a = j1 ∧ b = j0) ∨ (a = j1 ∧ b = j2) ∨ (a = j2 ∧ b = j1)
      then 1 else 0 := fun a b ↦ by
    have hc0 : ∀ x : Fin n, Fin.castLE hn x = i0 ↔ x = j0 := fun x ↦ by simp [Fin.ext_iff, i0, j0]
    have hc1 : ∀ x : Fin n, Fin.castLE hn x = i1 ↔ x = j1 := fun x ↦ by simp [Fin.ext_iff, i1, j1]
    have hc2 : ∀ x : Fin n, Fin.castLE hn x = i2 ↔ x = j2 := fun x ↦ by simp [Fin.ext_iff, i2, j2]
    simp only [B₀, leadingPrincipalSubmatrix_apply, M₀, Matrix.of_apply, hc0, hc1, hc2]
  have hj01 : j0 ≠ j1 := fun h ↦ by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
  have hj12 : j1 ≠ j2 := fun h ↦ by have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
  have hj02 : j0 ≠ j2 := fun h ↦ by have := congrArg Fin.val h; dsimp [j0, j2] at this; omega
  have hB00 : B₀ j1 j1 = 0 := by rw [hB₀]; simp [hj01.symm, hj12]
  have hB01 : B₀ j1 j2 = 1 := by rw [hB₀]; simp
  have hB11 : B₀ j2 j2 = 0 := by rw [hB₀]; simp [hj02.symm, hj12.symm]
  have hB2_00 : (B₀ ^ 2) j1 j1 = 2 := by
    rw [sq, Matrix.mul_apply,
      ← Finset.sum_subset (Finset.subset_univ ({j0, j2} : Finset (Fin n))), Finset.sum_pair hj02]
    · have h1 : B₀ j1 j0 = 1 := by rw [hB₀]; simp
      have h2' : B₀ j0 j1 = 1 := by rw [hB₀]; simp
      have h3' : B₀ j2 j1 = 1 := by rw [hB₀]; simp
      rw [h1, h2', hB01, h3']; norm_num
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hz : B₀ j1 k = 0 := by rw [hB₀]; simp [hj01.symm, hj12, hk.1, hk.2]
      rw [hz, zero_mul]
  have hB2_01 : (B₀ ^ 2) j1 j2 = 0 := by
    rw [sq, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = j1
    · subst hk; rw [hB00, zero_mul]
    · have hz : B₀ k j2 = 0 := by rw [hB₀]; simp [hj12.symm, hk]
      rw [hz, mul_zero]
  have hB2_11 : (B₀ ^ 2) j2 j2 = 1 := by
    rw [sq, Matrix.mul_apply, Finset.sum_eq_single j1]
    · have h3' : B₀ j2 j1 = 1 := by rw [hB₀]; simp
      rw [h3', hB01, mul_one]
    · intro k _ hk
      have hz : B₀ j2 k = 0 := by rw [hB₀]; simp [hj02.symm, hj12.symm, hk]
      rw [hz, zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_univ j1) hmem
  have hval : tailCommutatorPoly (by omega : 2 ≤ n) hn w₀ = -1 := by
    simp only [tailCommutatorPoly, tailSubTwo, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_two, submatrix_apply, Fin.isValue, Fin.val_zero, add_zero, Fin.val_one]
    change (B₀ j1 j1 * (B₀ ^ 2) j1 j2 + B₀ j1 j2 * (B₀ ^ 2) j2 j2) -
      ((B₀ ^ 2) j1 j1 * B₀ j1 j2 + (B₀ ^ 2) j1 j2 * B₀ j2 j2) = -1
    rw [hB00, hB01, hB11, hB2_00, hB2_01, hB2_11]; norm_num
  rw [hval]; norm_num

private lemma tailCommutatorPoly_eq_zero_of_isPentaAlphaMatrix {N n : ℕ}
    (h2 : 2 ≤ n) (hn : n ≤ N) {w : bandedSymmSubmodule N 2}
    (hα : IsPentaAlphaMatrix
      (((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
        Matrix (Fin N) (Fin N) ℝ).leadingPrincipalSubmatrix hn) h2) :
    tailCommutatorPoly h2 hn w = 0 := by
  let B := (((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
    Matrix (Fin N) (Fin N) ℝ)).leadingPrincipalSubmatrix hn
  obtain ⟨hregB, hαB⟩ := (isPentaAlphaMatrix_iff B h2).mp hα
  have hbB : ∀ r : Fin n, B *ᵥ ⇑(leadingEigenbasisPosLast hregB n le_rfl r) =
      (hregB.isHermitian.leadingPrincipalSubmatrix le_rfl).eigenvaluesInc
        (Fin.cast (Fintype.card_fin n).symm r) •
      ⇑(leadingEigenbasisPosLast hregB n le_rfl r) :=
    leadingEigenbasisPosLast_mulVec hregB le_rfl
  have heq : tailSubTwo h2 B * tailSubTwo h2 (B ^ 2) = tailSubTwo h2 (B ^ 2) * tailSubTwo h2 B :=
    commute_tailTwo_sq_of_pentaAlphaCondition h2 hbB hαB
  change (tailSubTwo h2 B * tailSubTwo h2 (B ^ 2) - tailSubTwo h2 (B ^ 2) * tailSubTwo h2 B) 0 1 = 0
  rw [heq, sub_self, Matrix.zero_apply]

/-- For every `3 ≤ n` and `n ≤ N`, the set of pentadiagonal symmetric matrices in
`bandedSymmSubmodule N 2` whose `n × n` leading principal submatrix satisfies `IsPentaAlphaMatrix`
has measure zero with respect to every additive Haar measure `μ` on `bandedSymmSubmodule N 2`. -/
theorem addHaar_isPentaAlphaMatrix_eq_zero {N n : ℕ} (h3 : 3 ≤ n) (hn : n ≤ N)
    (μ : Measure (bandedSymmSubmodule N 2)) [μ.IsAddHaarMeasure] :
    μ {w : bandedSymmSubmodule N 2 |
      IsPentaAlphaMatrix
        (((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
          Matrix (Fin N) (Fin N) ℝ).leadingPrincipalSubmatrix hn) (by omega)} = 0 := by
  have h2 : 2 ≤ n := by omega
  obtain ⟨w₀, hw₀⟩ := exists_tailCommutatorPoly_ne_zero h3 hn
  have hnull : μ {w ∈ (Set.univ : Set (bandedSymmSubmodule N 2)) |
      tailCommutatorPoly h2 hn w = 0} = 0 :=
    (analyticOnNhd_tailCommutatorPoly h2 hn).measure_setOf_eq_zero isPreconnected_univ
      ⟨w₀, Set.mem_univ w₀, hw₀⟩
  refine measure_mono_null (fun w hw ↦ ?_) hnull
  exact ⟨Set.mem_univ w, tailCommutatorPoly_eq_zero_of_isPentaAlphaMatrix h2 hn hw⟩

private lemma dense_inter_of_isOpen {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hUo : IsOpen U) (hUd : Dense U) (hVd : Dense V) : Dense (U ∩ V) := by
  rw [dense_iff_inter_open]; intro W hWo hWne
  obtain ⟨x, hxW, hxU⟩ := dense_iff_inter_open.mp hUd W hWo hWne
  obtain ⟨y, ⟨hyW, hyU⟩, hyV⟩ :=
    dense_iff_inter_open.mp hVd (W ∩ U) (hWo.inter hUo) ⟨x, hxW, hxU⟩
  exact ⟨y, hyW, hyU, hyV⟩

/-- Generic absence of the `α`-condition in `bandedSymmSubmodule N 2`: there exists an open, dense
subset `U` of full additive Haar measure inside `bandedSymmSubmodule N 2` on which every matrix is
leading regular and no step `3 ≤ n` (`n + 1 ≤ N`) satisfies `PentaAlphaCondition`; consequently
that generic set itself is dense and its complement has measure zero for every additive Haar
measure. -/
theorem rem_alpha_generic_banded (N : ℕ) :
    let Generic : Set (bandedSymmSubmodule N 2) :=
      {w : bandedSymmSubmodule N 2 |
        ∃ hreg : (((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
          Matrix (Fin N) (Fin N) ℝ)).IsLeadingRegular,
          ∀ (n : ℕ) (h3 : 3 ≤ n) (hn : n + 1 ≤ N),
            ¬ PentaAlphaCondition (by omega : 2 ≤ n)
              (leadingEigenbasisPosLast hreg n (Nat.le_of_succ_le hn))}
    (∃ U : Set (bandedSymmSubmodule N 2),
      IsOpen U ∧ Dense U ∧
        (∀ (μ : Measure (bandedSymmSubmodule N 2)) [μ.IsAddHaarMeasure], μ Uᶜ = 0) ∧
        U ⊆ Generic) ∧
      Dense Generic ∧
      (∀ (μ : Measure (bandedSymmSubmodule N 2)) [μ.IsAddHaarMeasure], μ Genericᶜ = 0) := by
  dsimp only
  let Reg : Set (bandedSymmSubmodule N 2) :=
    {w : bandedSymmSubmodule N 2 |
      (((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
        Matrix (Fin N) (Fin N) ℝ)).IsLeadingRegular}
  let StepOpen : Fin N → Set (bandedSymmSubmodule N 2) := fun k ↦
    if hk : 3 ≤ k.1 then
      {w | tailCommutatorPoly (by omega : 2 ≤ k.1) (Nat.le_of_lt k.isLt) w ≠ 0}
    else Set.univ
  let U : Set (bandedSymmSubmodule N 2) := Reg ∩ ⋂ k : Fin N, StepOpen k
  have hStep_open : ∀ k : Fin N, IsOpen (StepOpen k) := fun k ↦ by
    dsimp only [StepOpen]; split_ifs with hk
    · exact isOpen_ne.preimage
        (continuousOn_univ.mp (analyticOnNhd_tailCommutatorPoly _ _).continuousOn)
    · exact isOpen_univ
  have hStep_dense : ∀ k : Fin N, Dense (StepOpen k) := fun k ↦ by
    dsimp only [StepOpen]; split_ifs with hk
    · obtain ⟨w₀, hw₀⟩ := exists_tailCommutatorPoly_ne_zero hk (Nat.le_of_lt k.isLt)
      rw [dense_iff_closure_eq, closure_eq_compl_interior_compl]
      have hcompl : {w : bandedSymmSubmodule N 2 |
          tailCommutatorPoly (by omega : 2 ≤ k.1) (Nat.le_of_lt k.isLt) w ≠ 0}ᶜ =
          {w ∈ Set.univ | tailCommutatorPoly (by omega : 2 ≤ k.1) (Nat.le_of_lt k.isLt) w = 0} := by
        ext w; simp
      rw [hcompl, (analyticOnNhd_tailCommutatorPoly _ _).interior_setOf_eq_zero_eq_empty
        isPreconnected_univ ⟨w₀, Set.mem_univ w₀, hw₀⟩, Set.compl_empty]
    · exact dense_univ
  have hStep_null : ∀ (μ : Measure (bandedSymmSubmodule N 2)) [μ.IsAddHaarMeasure] (k : Fin N),
      μ (StepOpen k)ᶜ = 0 := fun μ _ k ↦ by
    dsimp only [StepOpen]; split_ifs with hk
    · obtain ⟨w₀, hw₀⟩ := exists_tailCommutatorPoly_ne_zero hk (Nat.le_of_lt k.isLt)
      have hcompl : {w : bandedSymmSubmodule N 2 |
          tailCommutatorPoly (by omega : 2 ≤ k.1) (Nat.le_of_lt k.isLt) w ≠ 0}ᶜ =
          {w ∈ Set.univ | tailCommutatorPoly (by omega : 2 ≤ k.1) (Nat.le_of_lt k.isLt) w = 0} := by
        ext w; simp
      rw [hcompl]
      exact (analyticOnNhd_tailCommutatorPoly _ _).measure_setOf_eq_zero isPreconnected_univ
        ⟨w₀, Set.mem_univ w₀, hw₀⟩
    · simp
  have hU_open : IsOpen U :=
    (isOpen_isLeadingRegular_bandedSymmSubmodule N 2).inter (isOpen_iInter_of_finite hStep_open)
  have hInter_dense : ∀ s : Finset (Fin N),
      IsOpen (⋂ k ∈ s, StepOpen k) ∧ Dense (⋂ k ∈ s, StepOpen k) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [isOpen_univ, dense_univ]
    | insert a t _ ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(hStep_open a).inter ih.1, dense_inter_of_isOpen (hStep_open a) (hStep_dense a) ih.2⟩
  have hU_dense : Dense U := by
    have heq : (⋂ k : Fin N, StepOpen k) = ⋂ k ∈ (Finset.univ : Finset (Fin N)), StepOpen k := by
      simp
    rw [show U = Reg ∩ ⋂ k : Fin N, StepOpen k from rfl, heq]
    exact dense_inter_of_isOpen (isOpen_isLeadingRegular_bandedSymmSubmodule N 2)
      (dense_isLeadingRegular_bandedSymmSubmodule (Or.inl (by decide)))
      (hInter_dense Finset.univ).2
  have hU_null : ∀ (μ : Measure (bandedSymmSubmodule N 2)) [μ.IsAddHaarMeasure], μ Uᶜ = 0 :=
    fun μ _ ↦ by
      have hcompl : Uᶜ = Regᶜ ∪ ⋃ k : Fin N, (StepOpen k)ᶜ := by simp [U, Set.compl_iInter]
      rw [hcompl]
      exact measure_union_null
        (addHaar_not_isLeadingRegular_bandedSymmSubmodule_eq_zero (Or.inl (by decide)) μ)
        (measure_iUnion_null fun k ↦ hStep_null μ k)
  have hU_sub : U ⊆
      {w : bandedSymmSubmodule N 2 |
        ∃ hreg : (((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
          Matrix (Fin N) (Fin N) ℝ)).IsLeadingRegular,
          ∀ (n : ℕ) (h3 : 3 ≤ n) (hn : n + 1 ≤ N),
            ¬ PentaAlphaCondition (by omega : 2 ≤ n)
              (leadingEigenbasisPosLast hreg n (Nat.le_of_succ_le hn))} := by
    rintro w ⟨hwReg, hwInter⟩
    refine ⟨hwReg, fun n h3 hn hα ↦ ?_⟩
    have hwk := Set.mem_iInter.mp hwInter ⟨n, by omega⟩
    dsimp only [StepOpen] at hwk; simp only [h3, ↓reduceDIte] at hwk
    exact hwk (tailCommutatorPoly_eq_zero_of_isPentaAlphaMatrix (by omega) (Nat.le_of_succ_le hn)
      ((isLeadingRegular_isPentaAlphaMatrix_iff hwReg (by omega) (Nat.le_of_succ_le hn)).mpr hα))
  exact ⟨⟨U, hU_open, hU_dense, hU_null, hU_sub⟩, hU_dense.mono hU_sub, fun μ _ ↦
    measure_mono_null (Set.compl_subset_compl.mpr hU_sub) (hU_null μ)⟩

/-- Necessary origin-to-line distance bound for regular pentadiagonal matrices: for every
`r : Fin n`, the trailing 2-vector of `b r` has strictly positive squared norm and the Euclidean
distance from the origin to each parallel line `L_r^{(n), ±}` is at most `leadingBorderRadius`. -/
theorem penta_line_dist_le_leadingBorderRadius {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hAb : A.IsBanded 2 2) (h2 : 2 ≤ n) (hn : n + 1 ≤ N)
    (r : Fin n) :
    let b := leadingEigenbasisPosLast hreg n (Nat.le_of_succ_le hn)
    0 < tailVecTwo h2 ⇑(b r) 0 ^ 2 + tailVecTwo h2 ⇑(b r) 1 ^ 2 ∧
      |leadingBorderVec A hn ⬝ᵥ ⇑(b r)| /
          Real.sqrt (tailVecTwo h2 ⇑(b r) 0 ^ 2 + tailVecTwo h2 ⇑(b r) 1 ^ 2) ≤
        leadingBorderRadius A hn := by
  dsimp only
  let b := leadingEigenbasisPosLast hreg n (Nat.le_of_succ_le hn)
  have hv1_pos := leadingEigenbasisPosLast_tailVecTwo_one_pos hreg h2 (Nat.le_of_succ_le hn) r
  have hnorm_pos : 0 < tailVecTwo h2 ⇑(b r) 0 ^ 2 + tailVecTwo h2 ⇑(b r) 1 ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hv1_pos)
  refine ⟨hnorm_pos, ?_⟩
  rw [← bandedTailNormSq_two_eq h2]
  exact isBanded_hyperplane_dist_le_leadingBorderRadius hreg.isHermitian hAb hn b
    (by rwa [bandedTailNormSq_two_eq h2])

/-- Concrete intended-domain non-vacuity witness on the regular non-tridiagonal `5 × 5`
pentadiagonal matrix `pentaWitnessFive`: at step `n = 2`, `PentaAlphaCondition` holds and yields
`4` candidate solutions, whereas at step `n = 3`, `¬ PentaAlphaCondition` holds, yielding `2`
antipodal solutions from which `signInd (pentaWitnessFive 1 3) = 1` uniquely recovers
`leadingBorderVec`. -/
theorem pentaWitnessFive_lines_witness :
    let P := pentaWitnessFive
    let hreg := pentaWitnessFive_isLeadingRegular
    let b₂ := leadingEigenbasisPosLast hreg 2 (by decide : 2 ≤ 5)
    let a₂ := leadingBorderVec P (by decide : 2 + 1 ≤ 5)
    let xi₂ : Fin 2 → ℝ := fun r ↦ |a₂ ⬝ᵥ ⇑(b₂ r)|
    let Rsq₂ := leadingBorderNormSq P (by decide : 2 + 1 ≤ 5)
    let b₃ := leadingEigenbasisPosLast hreg 3 (by decide : 3 ≤ 5)
    let a₃ := leadingBorderVec P (by decide : 3 + 1 ≤ 5)
    let xi₃ : Fin 3 → ℝ := fun r ↦ |a₃ ⬝ᵥ ⇑(b₃ r)|
    let Rsq₃ := leadingBorderNormSq P (by decide : 3 + 1 ≤ 5)
    P.IsBanded 2 2 ∧ ¬ P.IsBanded 1 1 ∧
      PentaAlphaCondition (by decide : 2 ≤ 2) b₂ ∧
      (stepAlgSolutions 2 b₂ xi₂ Rsq₂ 0).card = 4 ∧
      ¬ PentaAlphaCondition (by decide : 2 ≤ 3) b₃ ∧
      (stepAlgSolutions 2 b₃ xi₃ Rsq₃ 0 : Set (Fin 3 → ℝ)) = {a₃, -a₃} ∧
      (stepAlgSolutions 2 b₃ xi₃ Rsq₃ 0).card = 2 ∧
      (∀ v : Fin 3 → ℝ,
        (v ∈ stepAlgSolutions 2 b₃ xi₃ Rsq₃ 0 ∧ signInd (v 1) = signInd (P 1 3)) ↔ v = a₃) := by
  dsimp only
  have hreg := pentaWitnessFive_isLeadingRegular
  have hPb := pentaWitnessFive_isBanded
  have hα2 := isLeadingRegular_fin_two_pentaAlphaCondition hreg (by decide : 2 ≤ 5)
  have hthm2 := thm_penta_main hreg hPb.1 (by decide : 2 ≤ 2) (by decide : 2 + 1 ≤ 5)
  have hnot_α3 : ¬ PentaAlphaCondition (by decide : 2 ≤ 3)
      (leadingEigenbasisPosLast hreg 3 (by decide : 3 ≤ 5)) := fun hα3 ↦ by
    let wP : bandedSymmSubmodule 5 2 :=
      ⟨⟨pentaWitnessFive, Matrix.isHermitian_iff_isSelfAdjoint.mp pentaWitnessFive_isHermitian⟩,
        hPb.1⟩
    have hz := tailCommutatorPoly_eq_zero_of_isPentaAlphaMatrix (by decide : 2 ≤ 3)
      (by decide : 3 ≤ 5) (w := wP)
      ((isLeadingRegular_isPentaAlphaMatrix_iff hreg (by decide) (by decide)).mpr hα3)
    have hval : tailCommutatorPoly (by decide : 2 ≤ 3) (by decide : 3 ≤ 5) wP = 5 := by
      simp [tailCommutatorPoly, tailSubTwo, wP, sq, Matrix.mul_apply, Fin.sum_univ_three,
        Fin.sum_univ_two, pentaWitnessFive_apply]
      norm_num
    linarith
  have hthm3 := thm_penta_main hreg hPb.1 (by decide : 2 ≤ 3) (by decide : 3 + 1 ≤ 5)
  have h23 := hthm3.2.2.2.2.1.mp hnot_α3
  have hsel := hthm3.2.2.2.2.2.1 hnot_α3 (by simp [pentaWitnessFive_apply])
  exact ⟨hPb.1, hPb.2, hα2, hthm2.2.2.2.2.2.2.1.mp hα2, hnot_α3, h23.1, h23.2, hsel⟩

end GenericityAndDistance

end Papers.arxiv_2106_01819
