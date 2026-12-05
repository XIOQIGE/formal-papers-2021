module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Loučka, Petr Vašík, "On
   multi-conditioned conic fitting in Geometric algebra for conics", arXiv:2103.14072,
   https://arxiv.org/abs/2103.14072. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14072.Blocks

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General and Axes-Aligned Conic Fitting in GAC

This module formalizes the general conic fitting algorithm and the axes-aligned conic fitting
algorithm in Geometric Algebra for Conics, including the non-degeneracy characterizations of the
reduced data matrices, Lagrangian stationarity reductions, global optimality theorems, reduced
implementation matrices, projective scaling invariance, and singularity characterization of the
aligned scalar block, all under standard Lean axioms.

## Main Definitions

- `gacGeneralLagrangian`: the constrained GAC fitting Lagrangian `Qᵀ P Q + λ (1 - Qᵀ B Q)`.
- `reducedEmbed`, `reducedMetric`: the `6`-dimensional reduced point embedding and `6 × 6`
  reduced inner-product matrix for general conic fitting.
- `reducedAlignedEmbed`, `reducedAlignedMetric`: the `5`-dimensional reduced point embedding and
  `5 × 5` reduced inner-product matrix for axes-aligned conic fitting.

## Main Theorems

- `reducedDataMatrix_posDef_iff`, `reducedAlignedDataMatrix_posDef_iff`: positive definiteness of
  the reduced data matrices iff no nonzero conic in the family passes through all data points.
- `general_stationary_iff_eigenvector`, `general_stationary_cost_eq_eigenvalue`,
  `general_stationary_eigenvalue_nonneg`: Lagrangian stationarity reduction for general conics.
- `proposition_solution_of_blocks`, `proposition_solution`: global optimality and eigenvector
  characterization for general conic fitting.
- `reducedDataMatrix_eq_sum_reducedEmbed`, `gacCost_eq_reducedDataMatrix`: reduced `6 × 6`
  implementation identities.
- `conicEval_smul_eq_zero_iff`, `smul_dataMatrix_scales_Pcon`: projective scaling and positive
  objective-scaling invariance.
- `p0Al_eq_sum`, `p0Al_eq_zero_iff`: singularity characterization of the aligned scalar block.
- `aligned_stationary_iff_eigenvector`, `proposition_solution_aligned_of_blocks`,
  `proposition_solution_aligned`, `proposition_solution_aligned_of_reduced`: Lagrangian
  stationarity and global optimality for axes-aligned conic fitting.
- `reducedAlignedDataMatrix_eq_sum_reducedAlignedEmbed`, `gacCost_eq_reducedAlignedDataMatrix`:
  reduced `5 × 5` implementation identities.
-/

namespace Papers.arxiv_2103_14072

open Matrix

public section

noncomputable section

/-! ## Section 1: Reduced Implementation Matrices and Non-Degeneracy -/

/-- The `6`-dimensional reduced GAC point vector `P̂_i` obtained by omitting the two leading
zeros of `gacEmbed p`. -/
def reducedEmbed (p : ℝ × ℝ) : Fin 6 → ℝ :=
  ![1, p.1, p.2, (p.1 ^ 2 + p.2 ^ 2) / 2, (p.1 ^ 2 - p.2 ^ 2) / 2, p.1 * p.2]

/-- Definitional equation for `reducedEmbed`. -/
theorem reducedEmbed_def :
    reducedEmbed = fun p : ℝ × ℝ ↦
      ![1, p.1, p.2, (p.1 ^ 2 + p.2 ^ 2) / 2, (p.1 ^ 2 - p.2 ^ 2) / 2, p.1 * p.2] := by rfl

/-- Coordinate 0 of `reducedEmbed`. -/
@[simp] theorem reducedEmbed_zero (p : ℝ × ℝ) : reducedEmbed p 0 = 1 := by rfl
/-- Coordinate 1 of `reducedEmbed`. -/
@[simp] theorem reducedEmbed_one (p : ℝ × ℝ) : reducedEmbed p 1 = p.1 := by rfl
/-- Coordinate 2 of `reducedEmbed`. -/
@[simp] theorem reducedEmbed_two (p : ℝ × ℝ) : reducedEmbed p 2 = p.2 := by rfl
/-- Coordinate 3 of `reducedEmbed`. -/
@[simp] theorem reducedEmbed_three (p : ℝ × ℝ) :
    reducedEmbed p 3 = (p.1 ^ 2 + p.2 ^ 2) / 2 := by rfl
/-- Coordinate 4 of `reducedEmbed`. -/
@[simp] theorem reducedEmbed_four (p : ℝ × ℝ) :
    reducedEmbed p 4 = (p.1 ^ 2 - p.2 ^ 2) / 2 := by rfl
/-- Coordinate 5 of `reducedEmbed`. -/
@[simp] theorem reducedEmbed_five (p : ℝ × ℝ) : reducedEmbed p 5 = p.1 * p.2 := by rfl

/-- The `6 × 6` reduced GAC inner-product matrix `B̂` obtained by removing the first two columns
and the last two rows of `gacMetricMatrix`. -/
def reducedMetric : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 5 | 1, 4 | 2, 3 | 5, 0 => -1
    | 3, 1 | 4, 2 => 1
    | _, _ => 0

/-- Definitional equation for `reducedMetric`. -/
theorem reducedMetric_def :
    reducedMetric =
      Matrix.of fun i j : Fin 6 ↦
        match i.val, j.val with
        | 0, 5 | 1, 4 | 2, 3 | 5, 0 => (-1 : ℝ)
        | 3, 1 | 4, 2 => 1
        | _, _ => 0 := by rfl

/-- Entrywise evaluation of `reducedMetric`. -/
theorem reducedMetric_apply (i j : Fin 6) :
    reducedMetric i j =
      match i.val, j.val with
      | 0, 5 | 1, 4 | 2, 3 | 5, 0 => (-1 : ℝ)
      | 3, 1 | 4, 2 => 1
      | _, _ => 0 := by rfl

/-- Explicit action of `reducedMetric` on `reducedEmbed p`. -/
theorem reducedMetric_mulVec_reducedEmbed (p : ℝ × ℝ) :
    reducedMetric *ᵥ reducedEmbed p =
      ![-(p.1 * p.2), -((p.1 ^ 2 - p.2 ^ 2) / 2), -((p.1 ^ 2 + p.2 ^ 2) / 2),
        p.1, p.2, -1] := by
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_six, reducedMetric_apply]

/-- Coordinatewise agreement between `reducedMetric *ᵥ reducedEmbed p` and the leading six
coordinates of `gacMetricMatrix *ᵥ gacEmbed p`. -/
theorem reducedMetric_mulVec_reducedEmbed_eq_gac (p : ℝ × ℝ) (j : Fin 6) :
    (reducedMetric *ᵥ reducedEmbed p) j =
      (gacMetricMatrix *ᵥ gacEmbed p) ⟨j.val, by omega⟩ := by
  rw [reducedMetric_mulVec_reducedEmbed, gacMetricMatrix_mulVec_gacEmbed]
  fin_cases j <;> rfl

/-- The reduced `6 × 6` data matrix `P̂` is the rank-one sum of `B̂ P̂_i`. -/
theorem reducedDataMatrix_eq_sum_reducedEmbed {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    reducedDataMatrix pts =
      ∑ i : Fin N,
        Matrix.vecMulVec (reducedMetric *ᵥ reducedEmbed (pts i))
          (reducedMetric *ᵥ reducedEmbed (pts i)) := by
  ext j k
  simp only [reducedDataMatrix_apply, gacDataMatrix_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, reducedMetric_mulVec_reducedEmbed_eq_gac]

/-- For any IPNS conic `Q`, the GAC cost `gacCost pts Q` equals the quadratic form of
`reducedDataMatrix pts` on the six active coordinates of `Q`. -/
theorem gacCost_eq_reducedDataMatrix {N : ℕ} (pts : Fin N → ℝ × ℝ)
    {Q : Fin 8 → ℝ} (hQ : IsIPNSConic Q) :
    gacCost pts Q =
      (fun i : Fin 6 ↦ Q ⟨i.val, by omega⟩) ⬝ᵥ
        (reducedDataMatrix pts *ᵥ fun i : Fin 6 ↦ Q ⟨i.val, by omega⟩) := by
  rcases (isIPNSConic_iff Q).mp hQ with ⟨h6, h7⟩
  rw [gacCost_eq_quadForm]
  simp only [dotProduct, mulVec, Fin.sum_univ_eight, Fin.sum_univ_six, reducedDataMatrix_apply,
    h6, h7, zero_mul, mul_zero, add_zero, Fin.isValue]
  rfl

/-- The `5`-dimensional reduced axes-aligned GAC point vector `P̂_i^{al}`. -/
def reducedAlignedEmbed (p : ℝ × ℝ) : Fin 5 → ℝ :=
  ![1, p.1, p.2, (p.1 ^ 2 + p.2 ^ 2) / 2, (p.1 ^ 2 - p.2 ^ 2) / 2]

/-- Definitional equation for `reducedAlignedEmbed`. -/
theorem reducedAlignedEmbed_def :
    reducedAlignedEmbed = fun p : ℝ × ℝ ↦
      ![1, p.1, p.2, (p.1 ^ 2 + p.2 ^ 2) / 2, (p.1 ^ 2 - p.2 ^ 2) / 2] := by rfl

/-- Coordinate 0 of `reducedAlignedEmbed`. -/
@[simp] theorem reducedAlignedEmbed_zero (p : ℝ × ℝ) : reducedAlignedEmbed p 0 = 1 := by rfl
/-- Coordinate 1 of `reducedAlignedEmbed`. -/
@[simp] theorem reducedAlignedEmbed_one (p : ℝ × ℝ) : reducedAlignedEmbed p 1 = p.1 := by rfl
/-- Coordinate 2 of `reducedAlignedEmbed`. -/
@[simp] theorem reducedAlignedEmbed_two (p : ℝ × ℝ) : reducedAlignedEmbed p 2 = p.2 := by rfl
/-- Coordinate 3 of `reducedAlignedEmbed`. -/
@[simp] theorem reducedAlignedEmbed_three (p : ℝ × ℝ) :
    reducedAlignedEmbed p 3 = (p.1 ^ 2 + p.2 ^ 2) / 2 := by rfl
/-- Coordinate 4 of `reducedAlignedEmbed`. -/
@[simp] theorem reducedAlignedEmbed_four (p : ℝ × ℝ) :
    reducedAlignedEmbed p 4 = (p.1 ^ 2 - p.2 ^ 2) / 2 := by rfl

/-- The `5 × 5` reduced axes-aligned GAC inner-product matrix `B̂^{al}`. -/
def reducedAlignedMetric : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 4 | 1, 3 | 4, 0 => -1
    | 2, 1 | 3, 2 => 1
    | _, _ => 0

/-- Definitional equation for `reducedAlignedMetric`. -/
theorem reducedAlignedMetric_def :
    reducedAlignedMetric =
      Matrix.of fun i j : Fin 5 ↦
        match i.val, j.val with
        | 0, 4 | 1, 3 | 4, 0 => (-1 : ℝ)
        | 2, 1 | 3, 2 => 1
        | _, _ => 0 := by rfl

/-- Entrywise evaluation of `reducedAlignedMetric`. -/
theorem reducedAlignedMetric_apply (i j : Fin 5) :
    reducedAlignedMetric i j =
      match i.val, j.val with
      | 0, 4 | 1, 3 | 4, 0 => (-1 : ℝ)
      | 2, 1 | 3, 2 => 1
      | _, _ => 0 := by rfl

/-- Explicit action of `reducedAlignedMetric` on `reducedAlignedEmbed p`. -/
theorem reducedAlignedMetric_mulVec_reducedAlignedEmbed (p : ℝ × ℝ) :
    reducedAlignedMetric *ᵥ reducedAlignedEmbed p =
      ![-((p.1 ^ 2 - p.2 ^ 2) / 2), -((p.1 ^ 2 + p.2 ^ 2) / 2), p.1, p.2, -1] := by
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_five, reducedAlignedMetric_apply]

/-- Coordinatewise agreement between `reducedAlignedMetric *ᵥ reducedAlignedEmbed p` and
coordinates `1..5` of `gacMetricMatrix *ᵥ gacEmbed p`. -/
theorem reducedAlignedMetric_mulVec_reducedAlignedEmbed_eq_gac (p : ℝ × ℝ) (j : Fin 5) :
    (reducedAlignedMetric *ᵥ reducedAlignedEmbed p) j =
      (gacMetricMatrix *ᵥ gacEmbed p) ⟨j.val + 1, by omega⟩ := by
  rw [reducedAlignedMetric_mulVec_reducedAlignedEmbed, gacMetricMatrix_mulVec_gacEmbed]
  fin_cases j <;> rfl

/-- The reduced `5 × 5` axes-aligned data matrix `P̂^{al}` is the rank-one sum of
`B̂^{al} P̂_i^{al}`. -/
theorem reducedAlignedDataMatrix_eq_sum_reducedAlignedEmbed {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    reducedAlignedDataMatrix pts =
      ∑ i : Fin N,
        Matrix.vecMulVec (reducedAlignedMetric *ᵥ reducedAlignedEmbed (pts i))
          (reducedAlignedMetric *ᵥ reducedAlignedEmbed (pts i)) := by
  ext j k
  simp only [reducedAlignedDataMatrix_apply, gacDataMatrix_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, reducedAlignedMetric_mulVec_reducedAlignedEmbed_eq_gac]

/-- For any axes-aligned IPNS conic `Q`, the GAC cost `gacCost pts Q` equals the quadratic form of
`reducedAlignedDataMatrix pts` on coordinates `1..5` of `Q`. -/
theorem gacCost_eq_reducedAlignedDataMatrix {N : ℕ} (pts : Fin N → ℝ × ℝ)
    {Q : Fin 8 → ℝ} (hQ : IsAlignedIPNSConic Q) :
    gacCost pts Q =
      (fun i : Fin 5 ↦ Q ⟨i.val + 1, by omega⟩) ⬝ᵥ
        (reducedAlignedDataMatrix pts *ᵥ fun i : Fin 5 ↦ Q ⟨i.val + 1, by omega⟩) := by
  rcases (isAlignedIPNSConic_iff Q).mp hQ with ⟨hIPNS, h0⟩
  rcases (isIPNSConic_iff Q).mp hIPNS with ⟨h6, h7⟩
  rw [gacCost_eq_quadForm]
  simp only [dotProduct, mulVec, Fin.sum_univ_eight, Fin.sum_univ_five,
    reducedAlignedDataMatrix_apply, h0, h6, h7, zero_mul, mul_zero, zero_add, add_zero, Fin.isValue]
  rfl

private theorem gacCost_eq_zero_iff {N : ℕ} (pts : Fin N → ℝ × ℝ) (Q : Fin 8 → ℝ) :
    gacCost pts Q = 0 ↔ ∀ i : Fin N, conicEval Q (pts i) = 0 := by
  rw [gacCost_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  simp [conicEval_apply]

/-- The `6 × 6` reduced data matrix is positive definite if and only if no nonzero IPNS conic
passes through all data points. -/
theorem reducedDataMatrix_posDef_iff {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    (reducedDataMatrix pts).PosDef ↔
      ∀ Q : Fin 8 → ℝ, IsIPNSConic Q → (∀ i : Fin N, conicEval Q (pts i) = 0) → Q = 0 := by
  have hHerm : (reducedDataMatrix pts).IsHermitian := by
    ext i j
    have hsym := congrFun (congrFun (gacDataMatrix_isSymm pts) ⟨i.val, by omega⟩) ⟨j.val, by omega⟩
    simpa [conjTranspose_apply, star_trivial, reducedDataMatrix_apply] using hsym
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩ Q hQ hzero
    by_contra hQne
    let x : Fin 6 → ℝ := fun i ↦ Q ⟨i.val, by omega⟩
    have hxne : x ≠ 0 := by
      intro hx0
      apply hQne
      rcases (isIPNSConic_iff Q).mp hQ with ⟨h6, h7⟩
      ext k
      fin_cases k
      · exact congrFun hx0 0
      · exact congrFun hx0 1
      · exact congrFun hx0 2
      · exact congrFun hx0 3
      · exact congrFun hx0 4
      · exact congrFun hx0 5
      · exact h6
      · exact h7
    have hgt : 0 < x ⬝ᵥ (reducedDataMatrix pts *ᵥ x) := by
      simpa [star_trivial] using hpos hxne
    have hcost0 : x ⬝ᵥ (reducedDataMatrix pts *ᵥ x) = 0 := by
      rw [← gacCost_eq_reducedDataMatrix pts hQ, gacCost_eq_zero_iff]
      exact hzero
    linarith
  · intro hnd
    refine ⟨hHerm, fun x hx ↦ ?_⟩
    let Q : Fin 8 → ℝ := ![x 0, x 1, x 2, x 3, x 4, x 5, 0, 0]
    have hQ : IsIPNSConic Q := (isIPNSConic_iff Q).mpr ⟨rfl, rfl⟩
    have hxQ : (fun i : Fin 6 ↦ Q ⟨i.val, by omega⟩) = x := by
      ext i; fin_cases i <;> rfl
    have hquad : star x ⬝ᵥ (reducedDataMatrix pts *ᵥ x) = gacCost pts Q := by
      rw [star_trivial, ← hxQ, ← gacCost_eq_reducedDataMatrix pts hQ]
    have hnn : 0 ≤ gacCost pts Q := by
      rw [gacCost_apply]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hne : gacCost pts Q ≠ 0 := by
      intro hc0
      have hQ0 : Q = 0 := hnd Q hQ ((gacCost_eq_zero_iff pts Q).mp hc0)
      apply hx
      ext i
      rw [← hxQ]
      exact congrFun hQ0 ⟨i.val, by omega⟩
    rw [hquad]
    exact lt_of_le_of_ne hnn (Ne.symm hne)

/-- The `5 × 5` reduced axes-aligned data matrix is positive definite if and only if no nonzero
axes-aligned IPNS conic passes through all data points. -/
theorem reducedAlignedDataMatrix_posDef_iff {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    (reducedAlignedDataMatrix pts).PosDef ↔
      ∀ Q : Fin 8 → ℝ, IsAlignedIPNSConic Q → (∀ i : Fin N, conicEval Q (pts i) = 0) → Q = 0 := by
  have hHerm : (reducedAlignedDataMatrix pts).IsHermitian := by
    ext i j
    have hsym :=
      congrFun (congrFun (gacDataMatrix_isSymm pts) ⟨i.val + 1, by omega⟩) ⟨j.val + 1, by omega⟩
    simpa [conjTranspose_apply, star_trivial, reducedAlignedDataMatrix_apply] using hsym
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩ Q hQ hzero
    by_contra hQne
    let x : Fin 5 → ℝ := fun i ↦ Q ⟨i.val + 1, by omega⟩
    have hxne : x ≠ 0 := by
      intro hx0
      apply hQne
      rcases (isAlignedIPNSConic_iff Q).mp hQ with ⟨hIPNS, h0⟩
      rcases (isIPNSConic_iff Q).mp hIPNS with ⟨h6, h7⟩
      ext k
      fin_cases k
      · exact h0
      · exact congrFun hx0 0
      · exact congrFun hx0 1
      · exact congrFun hx0 2
      · exact congrFun hx0 3
      · exact congrFun hx0 4
      · exact h6
      · exact h7
    have hgt : 0 < x ⬝ᵥ (reducedAlignedDataMatrix pts *ᵥ x) := by
      simpa [star_trivial] using hpos hxne
    have hcost0 : x ⬝ᵥ (reducedAlignedDataMatrix pts *ᵥ x) = 0 := by
      rw [← gacCost_eq_reducedAlignedDataMatrix pts hQ, gacCost_eq_zero_iff]
      exact hzero
    linarith
  · intro hnd
    refine ⟨hHerm, fun x hx ↦ ?_⟩
    let Q : Fin 8 → ℝ := ![0, x 0, x 1, x 2, x 3, x 4, 0, 0]
    have hQ : IsAlignedIPNSConic Q :=
      (isAlignedIPNSConic_iff Q).mpr ⟨(isIPNSConic_iff Q).mpr ⟨rfl, rfl⟩, rfl⟩
    have hxQ : (fun i : Fin 5 ↦ Q ⟨i.val + 1, by omega⟩) = x := by
      ext i; fin_cases i <;> rfl
    have hquad : star x ⬝ᵥ (reducedAlignedDataMatrix pts *ᵥ x) = gacCost pts Q := by
      rw [star_trivial, ← hxQ, ← gacCost_eq_reducedAlignedDataMatrix pts hQ]
    have hnn : 0 ≤ gacCost pts Q := by
      rw [gacCost_apply]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hne : gacCost pts Q ≠ 0 := by
      intro hc0
      have hQ0 : Q = 0 := hnd Q hQ ((gacCost_eq_zero_iff pts Q).mp hc0)
      apply hx
      ext i
      rw [← hxQ]
      exact congrFun hQ0 ⟨i.val + 1, by omega⟩
    rw [hquad]
    exact lt_of_le_of_ne hnn (Ne.symm hne)

/-! ## Section 2: General Conic Fitting (Lagrangian Stationarity and Optimality) -/

/-- The constrained GAC fitting Lagrangian `P_λ(Q) = Qᵀ P Q + λ (1 - Qᵀ B Q)`. -/
def gacGeneralLagrangian {N : ℕ} (pts : Fin N → ℝ × ℝ) (lam : ℝ) (Q : Fin 8 → ℝ) : ℝ :=
  gacCost pts Q + lam * (1 - gacInner Q Q)

/-- Definitional equation for `gacGeneralLagrangian`. -/
theorem gacGeneralLagrangian_def {N : ℕ} (pts : Fin N → ℝ × ℝ) (lam : ℝ) :
    gacGeneralLagrangian pts lam = fun Q ↦ gacCost pts Q + lam * (1 - gacInner Q Q) := by rfl

/-- Pointwise evaluation of `gacGeneralLagrangian`. -/
@[simp]
theorem gacGeneralLagrangian_apply {N : ℕ} (pts : Fin N → ℝ × ℝ) (lam : ℝ) (Q : Fin 8 → ℝ) :
    gacGeneralLagrangian pts lam Q = gacCost pts Q + lam * (1 - gacInner Q Q) := by rfl

/-- On `gacGeneralConic w v`, the GAC Lagrangian reduces to the block Lagrangian with
blocks `(P_0, P_1, P_c)` and constraint metric `B_c`. -/
theorem gacGeneralLagrangian_eq_blockLagrangian {N : ℕ} (pts : Fin N → ℝ × ℝ) (lam : ℝ)
    (w : Fin 2 → ℝ) (v : Fin 4 → ℝ) :
    gacGeneralLagrangian pts lam (gacGeneralConic w v) =
      blockLagrangian (dataBlockP0 pts) (dataBlockP1 pts) (dataBlockPc pts)
        craMetricMatrix lam w v := by
  rw [gacGeneralLagrangian_apply, gacCost_general_eq_blockQuadForm, gacInner_gacGeneralConic,
    blockLagrangian_apply, blockQuadForm_apply]

/-- First-order stationarity for general conic fitting is equivalent to `w = generalW pts v`
and `(v, lam)` being a normalized eigenpair of `Pcon pts`. -/
theorem general_stationary_iff_eigenvector {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) (lam : ℝ) (w : Fin 2 → ℝ) (v : Fin 4 → ℝ) :
    IsLagrangianStationary (dataBlockP0 pts) (dataBlockP1 pts) (dataBlockPc pts)
        craMetricMatrix lam w v ↔
      w = generalW pts v ∧ Pcon pts *ᵥ v = lam • v ∧ v ⬝ᵥ (craMetricMatrix *ᵥ v) = 1 := by
  rw [isLagrangianStationary_iff_eigenvector hP0 (dataBlockP1 pts) (dataBlockPc pts)
    craMetricMatrix_mul_self lam w v, generalW_def, Pcon_def]

/-- At any stationary point of the general conic fitting Lagrangian, the objective value equals
the Lagrange multiplier `lam`. -/
theorem general_stationary_cost_eq_eigenvalue {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) {lam : ℝ} {w : Fin 2 → ℝ} {v : Fin 4 → ℝ}
    (hstat : IsLagrangianStationary (dataBlockP0 pts) (dataBlockP1 pts) (dataBlockPc pts)
      craMetricMatrix lam w v) :
    gacCost pts (gacGeneralConic w v) = lam := by
  rw [gacCost_general_eq_blockQuadForm]
  exact blockQuadForm_eq_eigenvalue_of_stationary hP0 craMetricMatrix_mul_self hstat

/-- Every stationary Lagrange multiplier for general conic fitting is non-negative. -/
theorem general_stationary_eigenvalue_nonneg {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) {lam : ℝ} {w : Fin 2 → ℝ} {v : Fin 4 → ℝ}
    (hstat : IsLagrangianStationary (dataBlockP0 pts) (dataBlockP1 pts) (dataBlockPc pts)
      craMetricMatrix lam w v) :
    0 ≤ lam := by
  rw [← general_stationary_cost_eq_eigenvalue hP0 hstat, gacCost_apply]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

/-- An eigenvector of `Pcon pts` corresponding to a negative eigenvalue cannot satisfy the
normalization constraint `vᵀ B_c v = 1`. -/
theorem general_neg_eigenvalue_not_normalizable {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) {lam : ℝ} (hlam : lam < 0) {v : Fin 4 → ℝ}
    (heig : Pcon pts *ᵥ v = lam • v) :
    v ⬝ᵥ (craMetricMatrix *ᵥ v) ≠ 1 := by
  intro hv
  have hstat : IsLagrangianStationary (dataBlockP0 pts) (dataBlockP1 pts) (dataBlockPc pts)
      craMetricMatrix lam (generalW pts v) v :=
    (general_stationary_iff_eigenvector hP0 lam (generalW pts v) v).mpr ⟨rfl, heig, hv⟩
  linarith [general_stationary_eigenvalue_nonneg hP0 hstat]

private theorem gacGeneralConic_eq_iff {w₁ w₂ : Fin 2 → ℝ} {v₁ v₂ : Fin 4 → ℝ} :
    gacGeneralConic w₁ v₁ = gacGeneralConic w₂ v₂ ↔ w₁ = w₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    constructor
    · ext i
      fin_cases i
      · simpa using congrFun h 0
      · simpa using congrFun h 1
    · ext i
      fin_cases i
      · simpa using congrFun h 2
      · simpa using congrFun h 3
      · simpa using congrFun h 4
      · simpa using congrFun h 5
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Sharp block form of the general conic fitting optimality theorem: when `P_0` and the Schur
complement `P_c - P_1ᵀ P_0⁻¹ P_1` are positive definite, the global minimum of `gacCost pts Q`
subject to `IsIPNSConic Q` and `gacInner Q Q = 1` is the unique minimal non-negative eigenvalue
`lam_star > 0` of `Pcon pts`, attained exactly by `Q = gacGeneralConic (generalW pts v) v` for
normalized `lam_star`-eigenvectors `v` of `Pcon pts`. -/
theorem proposition_solution_of_blocks {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef)
    (hS : (schurMatrix (dataBlockP0 pts) (dataBlockP1 pts) (dataBlockPc pts)).PosDef) :
    ∃! lam_star : ℝ,
      0 < lam_star ∧
      IsMinNonnegEigenvalue (Pcon pts) lam_star ∧
      (∃ Q : Fin 8 → ℝ, IsIPNSConic Q ∧ gacInner Q Q = 1 ∧ gacCost pts Q = lam_star) ∧
      (∀ Q : Fin 8 → ℝ, IsIPNSConic Q → gacInner Q Q = 1 → lam_star ≤ gacCost pts Q) ∧
      (∀ Q : Fin 8 → ℝ, IsIPNSConic Q → gacInner Q Q = 1 →
        ((∀ Q' : Fin 8 → ℝ, IsIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost pts Q ≤ gacCost pts Q') ↔
          ∃ v : Fin 4 → ℝ, v ⬝ᵥ (craMetricMatrix *ᵥ v) = 1 ∧
            Pcon pts *ᵥ v = lam_star • v ∧ Q = gacGeneralConic (generalW pts v) v)) := by
  obtain ⟨lam_star, ⟨hpos, hmin, ⟨w₀, v₀, hv₀, hval₀⟩, hlb, hchar⟩, huniq⟩ :=
    blockQuadForm_global_min_iff hP0 hS craMetricMatrix_isSymm craMetricMatrix_mul_self
      craMetricMatrix_exists_pos
  have hmin' : IsMinNonnegEigenvalue (Pcon pts) lam_star := by
    simpa [Pcon_def] using hmin
  refine ⟨lam_star, ⟨hpos, hmin', ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨gacGeneralConic w₀ v₀, isIPNSConic_gacGeneralConic w₀ v₀, ?_, ?_⟩
    · rw [gacInner_gacGeneralConic, hv₀]
    · rw [gacCost_general_eq_blockQuadForm, hval₀]
  · intro Q hQ hnorm
    rw [eq_gacGeneralConic_of_isIPNSConic hQ] at hnorm ⊢
    rw [gacInner_gacGeneralConic] at hnorm
    rw [gacCost_general_eq_blockQuadForm]
    exact hlb _ _ hnorm
  · intro Q hQ hnorm
    set w : Fin 2 → ℝ := ![Q 0, Q 1]
    set v : Fin 4 → ℝ := ![Q 2, Q 3, Q 4, Q 5]
    have hQeq : Q = gacGeneralConic w v := eq_gacGeneralConic_of_isIPNSConic hQ
    have hv : v ⬝ᵥ (craMetricMatrix *ᵥ v) = 1 := by
      rw [hQeq, gacInner_gacGeneralConic] at hnorm
      exact hnorm
    have hmin_equiv :
        (∀ Q' : Fin 8 → ℝ, IsIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost pts Q ≤ gacCost pts Q') ↔
          (∀ (w' : Fin 2 → ℝ) (v' : Fin 4 → ℝ), v' ⬝ᵥ (craMetricMatrix *ᵥ v') = 1 →
            blockQuadForm (dataBlockP0 pts) (dataBlockP1 pts) (dataBlockPc pts) w v ≤
              blockQuadForm (dataBlockP0 pts) (dataBlockP1 pts) (dataBlockPc pts) w' v') := by
      constructor
      · intro hopt w' v' hv'
        have h' := hopt (gacGeneralConic w' v') (isIPNSConic_gacGeneralConic w' v')
          (by rw [gacInner_gacGeneralConic, hv'])
        rw [hQeq, gacCost_general_eq_blockQuadForm, gacCost_general_eq_blockQuadForm] at h'
        exact h'
      · intro hopt Q' hQ' hnorm'
        rw [eq_gacGeneralConic_of_isIPNSConic hQ'] at hnorm' ⊢
        rw [gacInner_gacGeneralConic] at hnorm'
        rw [hQeq, gacCost_general_eq_blockQuadForm, gacCost_general_eq_blockQuadForm]
        exact hopt _ _ hnorm'
    rw [hmin_equiv, hchar w v hv]
    constructor
    · rintro ⟨hw, heig⟩
      refine ⟨v, hv, ?_, ?_⟩
      · simpa [Pcon_def] using heig
      · rw [hQeq, hw, generalW_def]
    · rintro ⟨v', _, heig', hQv'⟩
      have hpair : w = generalW pts v' ∧ v = v' := gacGeneralConic_eq_iff.mp (hQeq.symm.trans hQv')
      rcases hpair with ⟨hw, rfl⟩
      exact ⟨by simpa [generalW_def] using hw, by simpa [Pcon_def] using heig'⟩
  · rintro lam' ⟨_, hmin_lam', _, _, _⟩
    exact eq_of_isMinNonnegEigenvalue hmin_lam' hmin'

/-- General conic fitting optimality theorem: when the reduced `6 × 6` data matrix
`reducedDataMatrix pts` is positive definite, the constrained GAC fitting problem has a unique
minimal objective value `lam_star > 0`, equal to the minimal non-negative eigenvalue of
`Pcon pts`, attained precisely by `Q = gacGeneralConic (generalW pts v) v` for normalized
`lam_star`-eigenvectors `v` of `Pcon pts`. -/
theorem proposition_solution {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedDataMatrix pts).PosDef) :
    ∃! lam_star : ℝ,
      0 < lam_star ∧
      IsMinNonnegEigenvalue (Pcon pts) lam_star ∧
      (∃ Q : Fin 8 → ℝ, IsIPNSConic Q ∧ gacInner Q Q = 1 ∧ gacCost pts Q = lam_star) ∧
      (∀ Q : Fin 8 → ℝ, IsIPNSConic Q → gacInner Q Q = 1 → lam_star ≤ gacCost pts Q) ∧
      (∀ Q : Fin 8 → ℝ, IsIPNSConic Q → gacInner Q Q = 1 →
        ((∀ Q' : Fin 8 → ℝ, IsIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost pts Q ≤ gacCost pts Q') ↔
          ∃ v : Fin 4 → ℝ, v ⬝ᵥ (craMetricMatrix *ᵥ v) = 1 ∧
            Pcon pts *ᵥ v = lam_star • v ∧ Q = gacGeneralConic (generalW pts v) v)) := by
  obtain ⟨hP0, hS⟩ := general_blocks_posDef hP
  exact proposition_solution_of_blocks hP0 hS

/-! ## Section 3: Projective Scaling and Positive Data-Matrix Scaling -/

/-- Evaluating the implicit conic polynomial scales linearly with the GAC vector `Q`. -/
theorem conicEval_smul (c : ℝ) (Q : Fin 8 → ℝ) (p : ℝ × ℝ) :
    conicEval (c • Q) p = c * conicEval Q p := by
  rw [conicEval_apply, conicEval_apply, gacInner_apply, gacInner_apply, mulVec_smul,
    dotProduct_smul, smul_eq_mul]

/-- Multiplying a conic vector `Q` by a nonzero scalar preserves its Euclidean zero locus. -/
theorem conicEval_smul_eq_zero_iff {c : ℝ} (hc : c ≠ 0) (Q : Fin 8 → ℝ) (p : ℝ × ℝ) :
    conicEval (c • Q) p = 0 ↔ conicEval Q p = 0 := by
  rw [conicEval_smul, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left hc, Or.inr⟩

private theorem smul_posDef_inv {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℝ} (hA : A.PosDef) {c : ℝ} (hc : 0 < c) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  have hcne : c ≠ 0 := ne_of_gt hc
  have hdet : IsUnit A.det := hA.det_pos.ne'.isUnit
  exact Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hcne, one_smul,
      Matrix.mul_nonsing_inv A hdet])

/-- Scaling the data matrix `P` (equivalently the objective `gacCost pts`) by a positive factor
`c > 0` (such as `1 / N`) scales `Pcon pts` and all its eigenvalues by `c`, leaves the recovery
map `generalW pts` invariant, and preserves all eigenvectors, the minimal non-negative
eigenvalue correspondence, and all global minimizers. -/
theorem smul_dataMatrix_scales_Pcon {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) {c : ℝ} (hc : 0 < c) :
    craMetricMatrix *
        schurMatrix (c • dataBlockP0 pts) (c • dataBlockP1 pts) (c • dataBlockPc pts) =
      c • Pcon pts ∧
    (∀ v : Fin 4 → ℝ,
      -((c • dataBlockP0 pts)⁻¹ *ᵥ ((c • dataBlockP1 pts) *ᵥ v)) = generalW pts v) ∧
    (∀ (lam : ℝ) (v : Fin 4 → ℝ),
      (c • Pcon pts) *ᵥ v = (c * lam) • v ↔ Pcon pts *ᵥ v = lam • v) ∧
    (∀ lam : ℝ,
      IsMinNonnegEigenvalue (c • Pcon pts) (c * lam) ↔ IsMinNonnegEigenvalue (Pcon pts) lam) ∧
    (∀ Q Q' : Fin 8 → ℝ,
      c * gacCost pts Q ≤ c * gacCost pts Q' ↔ gacCost pts Q ≤ gacCost pts Q') := by
  have hcne : c ≠ 0 := ne_of_gt hc
  have hinv : (c • dataBlockP0 pts)⁻¹ = c⁻¹ • (dataBlockP0 pts)⁻¹ := smul_posDef_inv hP0 hc
  have hschur :
      schurMatrix (c • dataBlockP0 pts) (c • dataBlockP1 pts) (c • dataBlockPc pts) =
        c • schurMatrix (dataBlockP0 pts) (dataBlockP1 pts) (dataBlockPc pts) := by
    have hinner : (c • dataBlockP1 pts)ᵀ * (c • dataBlockP0 pts)⁻¹ =
        (dataBlockP1 pts)ᵀ * (dataBlockP0 pts)⁻¹ := by
      rw [hinv, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ hcne, one_smul]
    rw [schurMatrix_def, schurMatrix_def, hinner, Matrix.mul_smul, smul_sub]
  have hPcon :
      craMetricMatrix *
          schurMatrix (c • dataBlockP0 pts) (c • dataBlockP1 pts) (c • dataBlockPc pts) =
        c • Pcon pts := by
    rw [hschur, Matrix.mul_smul, Pcon_def]
  have heig : ∀ (lam : ℝ) (v : Fin 4 → ℝ),
      (c • Pcon pts) *ᵥ v = (c * lam) • v ↔ Pcon pts *ᵥ v = lam • v := by
    intro lam v
    rw [Matrix.smul_mulVec, mul_smul]
    exact smul_right_inj hcne
  refine ⟨hPcon, ?_, heig, ?_, fun Q Q' ↦ mul_le_mul_iff_right₀ hc⟩
  · intro v
    rw [hinv, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
      smul_smul, inv_mul_cancel₀ hcne, one_smul, generalW_def]
  · intro lam
    rw [isMinNonnegEigenvalue_iff, isMinNonnegEigenvalue_iff]
    constructor
    · rintro ⟨⟨u, hu, heu⟩, hnn, hmin⟩
      refine ⟨⟨u, hu, (heig lam u).mp heu⟩, nonneg_of_mul_nonneg_right hnn hc, ?_⟩
      intro μ v hv hμ hv_eig
      have hle := hmin (c * μ) v hv (mul_nonneg (le_of_lt hc) hμ) ((heig μ v).mpr hv_eig)
      exact le_of_mul_le_mul_left hle hc
    · rintro ⟨⟨u, hu, heu⟩, hnn, hmin⟩
      refine ⟨⟨u, hu, (heig lam u).mpr heu⟩, mul_nonneg (le_of_lt hc) hnn, ?_⟩
      intro μ v hv hμ hv_eig
      have hv_eig' : Pcon pts *ᵥ v = (c⁻¹ * μ) • v := by
        refine (heig (c⁻¹ * μ) v).mp ?_
        rwa [← mul_assoc, mul_inv_cancel₀ hcne, one_mul]
      have hle := hmin (c⁻¹ * μ) v hv (mul_nonneg (inv_nonneg.mpr (le_of_lt hc)) hμ) hv_eig'
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hc)
      rwa [← mul_assoc, mul_inv_cancel₀ hcne, one_mul] at hmul

/-! ## Section 4: Axes-Aligned Conic Fitting (Singularity, Stationarity, and Optimality) -/

/-- Explicit sum-of-squares formula for the scalar aligned block `P_0^{al}`. -/
theorem p0Al_eq_sum {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    p0Al pts = ∑ i : Fin N, ((pts i).1 ^ 2 - (pts i).2 ^ 2) ^ 2 / 4 := by
  rw [p0Al_apply, gacDataMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gacMetricMatrix_mulVec_gacEmbed]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- The scalar aligned block `P_0^{al}` vanishes if and only if all data points lie on the
double line `x² - y² = 0`. -/
theorem p0Al_eq_zero_iff {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    p0Al pts = 0 ↔ ∀ i : Fin N, (pts i).1 ^ 2 - (pts i).2 ^ 2 = 0 := by
  rw [p0Al_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ by positivity]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    have hsq : ((pts i).1 ^ 2 - (pts i).2 ^ 2) ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp hsq
  · intro h i _
    rw [h i]
    norm_num

/-- On `gacAlignedConic w v`, the GAC Lagrangian reduces to the axes-aligned block Lagrangian
with blocks `(P_0^{al}, P_1^{al}, P_c)` and constraint metric `B_c`. -/
theorem gacGeneralLagrangian_aligned_eq_blockLagrangian {N : ℕ} (pts : Fin N → ℝ × ℝ) (lam : ℝ)
    (w : ℝ) (v : Fin 4 → ℝ) :
    gacGeneralLagrangian pts lam (gacAlignedConic w v) =
      blockLagrangian (dataBlockP0Al pts) (dataBlockP1Al pts) (dataBlockPc pts)
        craMetricMatrix lam (fun _ ↦ w) v := by
  rw [gacGeneralLagrangian_apply, gacCost_aligned_eq_blockQuadForm, gacInner_gacAlignedConic,
    blockLagrangian_apply, blockQuadForm_apply]

/-- First-order stationarity for axes-aligned conic fitting is equivalent to `w = alignedW pts v`
and `(v, lam)` being a normalized eigenpair of `PconAl pts`. -/
theorem aligned_stationary_iff_eigenvector {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hp0 : 0 < p0Al pts) (lam : ℝ) (w : ℝ) (v : Fin 4 → ℝ) :
    IsLagrangianStationary (dataBlockP0Al pts) (dataBlockP1Al pts) (dataBlockPc pts)
        craMetricMatrix lam (fun _ ↦ w) v ↔
      w = alignedW pts v ∧ PconAl pts *ᵥ v = lam • v ∧ v ⬝ᵥ (craMetricMatrix *ᵥ v) = 1 := by
  have hP0 : (dataBlockP0Al pts).PosDef := (dataBlockP0Al_posDef_iff pts).mpr hp0
  rw [isLagrangianStationary_iff_eigenvector hP0 (dataBlockP1Al pts) (dataBlockPc pts)
    craMetricMatrix_mul_self lam (fun _ ↦ w) v, ← alignedW_eq_neg_inv_mulVec, PconAl_def]
  have hw_iff : (fun _ : Fin 1 ↦ w) = (fun _ : Fin 1 ↦ alignedW pts v) ↔ w = alignedW pts v :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ by rw [h]⟩
  rw [hw_iff]

/-- At any stationary point of the axes-aligned fitting Lagrangian, the objective value equals
the Lagrange multiplier `lam`. -/
theorem aligned_stationary_cost_eq_eigenvalue {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hp0 : 0 < p0Al pts) {lam : ℝ} {w : ℝ} {v : Fin 4 → ℝ}
    (hstat : IsLagrangianStationary (dataBlockP0Al pts) (dataBlockP1Al pts) (dataBlockPc pts)
      craMetricMatrix lam (fun _ ↦ w) v) :
    gacCost pts (gacAlignedConic w v) = lam := by
  rw [gacCost_aligned_eq_blockQuadForm]
  exact blockQuadForm_eq_eigenvalue_of_stationary ((dataBlockP0Al_posDef_iff pts).mpr hp0)
    craMetricMatrix_mul_self hstat

/-- Every stationary Lagrange multiplier for axes-aligned conic fitting is non-negative. -/
theorem aligned_stationary_eigenvalue_nonneg {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hp0 : 0 < p0Al pts) {lam : ℝ} {w : ℝ} {v : Fin 4 → ℝ}
    (hstat : IsLagrangianStationary (dataBlockP0Al pts) (dataBlockP1Al pts) (dataBlockPc pts)
      craMetricMatrix lam (fun _ ↦ w) v) :
    0 ≤ lam := by
  rw [← aligned_stationary_cost_eq_eigenvalue hp0 hstat, gacCost_apply]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

private theorem gacAlignedConic_eq_iff {w₁ w₂ : ℝ} {v₁ v₂ : Fin 4 → ℝ} :
    gacAlignedConic w₁ v₁ = gacAlignedConic w₂ v₂ ↔ w₁ = w₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    constructor
    · simpa [gacAlignedConic_def] using congrFun h 1
    · ext i
      fin_cases i
      · simpa [gacAlignedConic_def] using congrFun h 2
      · simpa [gacAlignedConic_def] using congrFun h 3
      · simpa [gacAlignedConic_def] using congrFun h 4
      · simpa [gacAlignedConic_def] using congrFun h 5
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Sharp block form of the axes-aligned conic fitting optimality theorem. -/
theorem proposition_solution_aligned_of_blocks {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0Al pts).PosDef)
    (hS : (schurMatrix (dataBlockP0Al pts) (dataBlockP1Al pts) (dataBlockPc pts)).PosDef) :
    ∃! lam_star : ℝ,
      0 < lam_star ∧
      IsMinNonnegEigenvalue (PconAl pts) lam_star ∧
      (∃ Q : Fin 8 → ℝ, IsAlignedIPNSConic Q ∧ gacInner Q Q = 1 ∧ gacCost pts Q = lam_star) ∧
      (∀ Q : Fin 8 → ℝ, IsAlignedIPNSConic Q → gacInner Q Q = 1 → lam_star ≤ gacCost pts Q) ∧
      (∀ Q : Fin 8 → ℝ, IsAlignedIPNSConic Q → gacInner Q Q = 1 →
        ((∀ Q' : Fin 8 → ℝ, IsAlignedIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost pts Q ≤ gacCost pts Q') ↔
          ∃ v : Fin 4 → ℝ, v ⬝ᵥ (craMetricMatrix *ᵥ v) = 1 ∧
            PconAl pts *ᵥ v = lam_star • v ∧ Q = gacAlignedConic (alignedW pts v) v)) := by
  obtain ⟨lam_star, ⟨hpos, hmin, ⟨w₀, v₀, hv₀, hval₀⟩, hlb, hchar⟩, _⟩ :=
    blockQuadForm_global_min_iff hP0 hS craMetricMatrix_isSymm craMetricMatrix_mul_self
      craMetricMatrix_exists_pos
  have hmin' : IsMinNonnegEigenvalue (PconAl pts) lam_star := by
    simpa [PconAl_def] using hmin
  refine ⟨lam_star, ⟨hpos, hmin', ?_, ?_, ?_⟩, ?_⟩
  · refine ⟨gacAlignedConic (w₀ 0) v₀, isAlignedIPNSConic_gacAlignedConic (w₀ 0) v₀, ?_, ?_⟩
    · rw [gacInner_gacAlignedConic, hv₀]
    · have hw₀ : (fun _ : Fin 1 ↦ w₀ 0) = w₀ := by ext i; fin_cases i; rfl
      rw [gacCost_aligned_eq_blockQuadForm, hw₀, hval₀]
  · intro Q hQ hnorm
    rw [eq_gacAlignedConic_of_isAligned hQ] at hnorm ⊢
    rw [gacInner_gacAlignedConic] at hnorm
    rw [gacCost_aligned_eq_blockQuadForm]
    exact hlb _ _ hnorm
  · intro Q hQ hnorm
    set w : ℝ := Q 1
    set v : Fin 4 → ℝ := ![Q 2, Q 3, Q 4, Q 5]
    have hQeq : Q = gacAlignedConic w v := eq_gacAlignedConic_of_isAligned hQ
    have hv : v ⬝ᵥ (craMetricMatrix *ᵥ v) = 1 := by
      rw [hQeq, gacInner_gacAlignedConic] at hnorm
      exact hnorm
    have hmin_equiv :
        (∀ Q' : Fin 8 → ℝ, IsAlignedIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost pts Q ≤ gacCost pts Q') ↔
          (∀ (w' : Fin 1 → ℝ) (v' : Fin 4 → ℝ), v' ⬝ᵥ (craMetricMatrix *ᵥ v') = 1 →
            blockQuadForm (dataBlockP0Al pts) (dataBlockP1Al pts) (dataBlockPc pts)
                (fun _ ↦ w) v ≤
              blockQuadForm (dataBlockP0Al pts) (dataBlockP1Al pts) (dataBlockPc pts) w' v') := by
      constructor
      · intro hopt w' v' hv'
        have hw' : (fun _ : Fin 1 ↦ w' 0) = w' := by ext i; fin_cases i; rfl
        have h' := hopt (gacAlignedConic (w' 0) v') (isAlignedIPNSConic_gacAlignedConic (w' 0) v')
          (by rw [gacInner_gacAlignedConic, hv'])
        rw [hQeq, gacCost_aligned_eq_blockQuadForm, gacCost_aligned_eq_blockQuadForm, hw'] at h'
        exact h'
      · intro hopt Q' hQ' hnorm'
        rw [eq_gacAlignedConic_of_isAligned hQ'] at hnorm' ⊢
        rw [gacInner_gacAlignedConic] at hnorm'
        rw [hQeq, gacCost_aligned_eq_blockQuadForm, gacCost_aligned_eq_blockQuadForm]
        exact hopt _ _ hnorm'
    rw [hmin_equiv, hchar (fun _ ↦ w) v hv, ← alignedW_eq_neg_inv_mulVec]
    constructor
    · rintro ⟨hw, heig⟩
      have hw0 : w = alignedW pts v := congrFun hw 0
      refine ⟨v, hv, ?_, ?_⟩
      · simpa [PconAl_def] using heig
      · rw [hQeq, hw0]
    · rintro ⟨v', _, heig', hQv'⟩
      have hpair : w = alignedW pts v' ∧ v = v' :=
        gacAlignedConic_eq_iff.mp (hQeq.symm.trans hQv')
      rcases hpair with ⟨hw, rfl⟩
      exact ⟨by ext i; fin_cases i; exact hw, by simpa [PconAl_def] using heig'⟩
  · rintro lam' ⟨_, hmin_lam', _, _, _⟩
    exact eq_of_isMinNonnegEigenvalue hmin_lam' hmin'

/-- Axes-aligned conic fitting optimality theorem: when the reduced `5 × 5` axes-aligned data
matrix `reducedAlignedDataMatrix pts` is positive definite, the constrained fitting problem has a
unique minimal objective value `lam_star > 0`, equal to the minimal non-negative eigenvalue of
`PconAl pts`, attained precisely by `Q = gacAlignedConic (alignedW pts v) v` for normalized
`lam_star`-eigenvectors `v` of `PconAl pts`. -/
theorem proposition_solution_aligned {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedAlignedDataMatrix pts).PosDef) :
    ∃! lam_star : ℝ,
      0 < lam_star ∧
      IsMinNonnegEigenvalue (PconAl pts) lam_star ∧
      (∃ Q : Fin 8 → ℝ, IsAlignedIPNSConic Q ∧ gacInner Q Q = 1 ∧ gacCost pts Q = lam_star) ∧
      (∀ Q : Fin 8 → ℝ, IsAlignedIPNSConic Q → gacInner Q Q = 1 → lam_star ≤ gacCost pts Q) ∧
      (∀ Q : Fin 8 → ℝ, IsAlignedIPNSConic Q → gacInner Q Q = 1 →
        ((∀ Q' : Fin 8 → ℝ, IsAlignedIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost pts Q ≤ gacCost pts Q') ↔
          ∃ v : Fin 4 → ℝ, v ⬝ᵥ (craMetricMatrix *ᵥ v) = 1 ∧
            PconAl pts *ᵥ v = lam_star • v ∧ Q = gacAlignedConic (alignedW pts v) v)) := by
  obtain ⟨hP0, hS⟩ := aligned_blocks_posDef hP
  exact proposition_solution_aligned_of_blocks hP0 hS

/-- Corollary of `proposition_solution_aligned` under positive definiteness of the full
`6 × 6` reduced data matrix `reducedDataMatrix pts`. -/
theorem proposition_solution_aligned_of_reduced {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedDataMatrix pts).PosDef) :
    ∃! lam_star : ℝ,
      0 < lam_star ∧
      IsMinNonnegEigenvalue (PconAl pts) lam_star ∧
      (∃ Q : Fin 8 → ℝ, IsAlignedIPNSConic Q ∧ gacInner Q Q = 1 ∧ gacCost pts Q = lam_star) ∧
      (∀ Q : Fin 8 → ℝ, IsAlignedIPNSConic Q → gacInner Q Q = 1 → lam_star ≤ gacCost pts Q) ∧
      (∀ Q : Fin 8 → ℝ, IsAlignedIPNSConic Q → gacInner Q Q = 1 →
        ((∀ Q' : Fin 8 → ℝ, IsAlignedIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost pts Q ≤ gacCost pts Q') ↔
          ∃ v : Fin 4 → ℝ, v ⬝ᵥ (craMetricMatrix *ᵥ v) = 1 ∧
            PconAl pts *ᵥ v = lam_star • v ∧ Q = gacAlignedConic (alignedW pts v) v)) :=
  proposition_solution_aligned (reducedAlignedDataMatrix_posDef_of_reduced hP)

end

end

end Papers.arxiv_2103_14072
