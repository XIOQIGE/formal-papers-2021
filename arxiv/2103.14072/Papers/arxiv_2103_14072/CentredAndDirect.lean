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
# Origin-Centred, Axes-Aligned Origin-Centred, and Direct Closed-Form Conic Fitting in GAC

This module formalizes origin-centred and axes-aligned origin-centred conic fitting in Geometric
Algebra for Conics, including the reduced implementation matrices and non-degeneracy
characterizations, the symmetry pattern of `Pcon` and its corner-entry reduction to `PconCentred`,
the eigenvector and direct fourth-root closed-form optimality theorems, and the monotonicity of
the optimal objective values across the four nested conic families, all under standard Lean axioms.

## Main Definitions

- `reducedCentredEmbed`, `reducedCentredMetric`: the `4`-dimensional reduced point embedding and
  `4 × 4` reduced inner-product matrix for origin-centred conic fitting.
- `reducedAlignedCentredEmbed`, `reducedAlignedCentredMetric`: the `3`-dimensional reduced point
  embedding and `3 × 3` reduced inner-product matrix for axes-aligned origin-centred conic fitting.

## Main Theorems

- `reducedCentredDataMatrix_eq_sum_reducedCentredEmbed`, `gacCost_eq_reducedCentredDataMatrix`,
  `reducedCentredDataMatrix_posDef_iff`: reduced `4 × 4` implementation identities and
  non-degeneracy characterization.
- `reducedAlignedCentredDataMatrix_eq_sum_reducedAlignedCentredEmbed`,
  `gacCost_eq_reducedAlignedCentredDataMatrix`, `reducedAlignedCentredDataMatrix_posDef_iff`:
  reduced `3 × 3` implementation identities and non-degeneracy characterization.
- `Pcon_symmetry_pattern`, `PconCentred_eq_corners_of_Pcon`: symmetry pattern of `Pcon` and exact
  corner-entry identity linking `PconCentred` to `Pcon`.
- `centred_stationary_iff_eigenvector`, `proposition_solution_centred`,
  `proposition_solution_centred_substitution`: Lagrangian stationarity, eigenvector optimality, and
  direct closed-form solution for origin-centred conic fitting.
- `aligned_centred_stationary_iff_eigenvector`, `proposition_solution_aligned_centred`,
  `proposition_solution_aligned_centred_substitution`: Lagrangian stationarity, eigenvector
  optimality, and direct closed-form solution for axes-aligned origin-centred conic fitting.
- `nested_optima_monotonicity`: ordering of optimal objective values across the four nested GAC
  conic fitting families.
-/

namespace Papers.arxiv_2103_14072

open Matrix

public section

noncomputable section

/-! ## Section 1: Reduced Implementation Matrices and Non-Degeneracy -/

/-- The `4`-dimensional reduced origin-centred GAC point vector `P̂_i^0`. -/
def reducedCentredEmbed (p : ℝ × ℝ) : Fin 4 → ℝ :=
  ![1, (p.1 ^ 2 + p.2 ^ 2) / 2, (p.1 ^ 2 - p.2 ^ 2) / 2, p.1 * p.2]

/-- Definitional equation for `reducedCentredEmbed`. -/
theorem reducedCentredEmbed_def :
    reducedCentredEmbed = fun p : ℝ × ℝ ↦
      ![1, (p.1 ^ 2 + p.2 ^ 2) / 2, (p.1 ^ 2 - p.2 ^ 2) / 2, p.1 * p.2] := by rfl

/-- Coordinate 0 of `reducedCentredEmbed`. -/
@[simp] theorem reducedCentredEmbed_zero (p : ℝ × ℝ) : reducedCentredEmbed p 0 = 1 := by rfl

/-- Coordinate 1 of `reducedCentredEmbed`. -/
@[simp] theorem reducedCentredEmbed_one (p : ℝ × ℝ) :
    reducedCentredEmbed p 1 = (p.1 ^ 2 + p.2 ^ 2) / 2 := by rfl

/-- Coordinate 2 of `reducedCentredEmbed`. -/
@[simp] theorem reducedCentredEmbed_two (p : ℝ × ℝ) :
    reducedCentredEmbed p 2 = (p.1 ^ 2 - p.2 ^ 2) / 2 := by rfl

/-- Coordinate 3 of `reducedCentredEmbed`. -/
@[simp] theorem reducedCentredEmbed_three (p : ℝ × ℝ) :
    reducedCentredEmbed p 3 = p.1 * p.2 := by rfl

/-- The `4 × 4` reduced origin-centred GAC inner-product matrix `B̂^0` (anti-diagonal `-1`). -/
def reducedCentredMetric : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 3 | 1, 2 | 2, 1 | 3, 0 => -1
    | _, _ => 0

/-- Definitional equation for `reducedCentredMetric`. -/
theorem reducedCentredMetric_def :
    reducedCentredMetric =
      Matrix.of fun i j : Fin 4 ↦
        match i.val, j.val with
        | 0, 3 | 1, 2 | 2, 1 | 3, 0 => (-1 : ℝ)
        | _, _ => 0 := by rfl

/-- Entrywise evaluation of `reducedCentredMetric`. -/
theorem reducedCentredMetric_apply (i j : Fin 4) :
    reducedCentredMetric i j =
      match i.val, j.val with
      | 0, 3 | 1, 2 | 2, 1 | 3, 0 => (-1 : ℝ)
      | _, _ => 0 := by rfl

/-- Explicit action of `reducedCentredMetric` on `reducedCentredEmbed p`. -/
theorem reducedCentredMetric_mulVec_reducedCentredEmbed (p : ℝ × ℝ) :
    reducedCentredMetric *ᵥ reducedCentredEmbed p =
      ![-(p.1 * p.2), -((p.1 ^ 2 - p.2 ^ 2) / 2), -((p.1 ^ 2 + p.2 ^ 2) / 2), -1] := by
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_four, reducedCentredMetric_apply]

/-- Coordinatewise agreement between `reducedCentredMetric *ᵥ reducedCentredEmbed p` and the
active origin-centred coordinates `(0, 1, 2, 5)` of `gacMetricMatrix *ᵥ gacEmbed p`. -/
theorem reducedCentredMetric_mulVec_reducedCentredEmbed_eq_gac (p : ℝ × ℝ) (j : Fin 4) :
    (reducedCentredMetric *ᵥ reducedCentredEmbed p) j =
      (gacMetricMatrix *ᵥ gacEmbed p) (centredFullIdx j) := by
  rw [reducedCentredMetric_mulVec_reducedCentredEmbed, gacMetricMatrix_mulVec_gacEmbed]
  fin_cases j <;> simp

/-- The reduced `4 × 4` origin-centred data matrix `P̂^0` is the rank-one sum of
`B̂^0 P̂_i^0`. -/
theorem reducedCentredDataMatrix_eq_sum_reducedCentredEmbed {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    reducedCentredDataMatrix pts =
      ∑ i : Fin N,
        Matrix.vecMulVec (reducedCentredMetric *ᵥ reducedCentredEmbed (pts i))
          (reducedCentredMetric *ᵥ reducedCentredEmbed (pts i)) := by
  ext j k
  simp only [reducedCentredDataMatrix_apply, gacDataMatrix_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, reducedCentredMetric_mulVec_reducedCentredEmbed_eq_gac]

/-- For any origin-centred IPNS conic `Q`, the GAC cost `gacCost pts Q` equals the quadratic form
of `reducedCentredDataMatrix pts` on the four active coordinates `(Q 0, Q 1, Q 2, Q 5)`. -/
theorem gacCost_eq_reducedCentredDataMatrix {N : ℕ} (pts : Fin N → ℝ × ℝ)
    {Q : Fin 8 → ℝ} (hQ : IsCentredIPNSConic Q) :
    gacCost pts Q =
      (fun i : Fin 4 ↦ Q (centredFullIdx i)) ⬝ᵥ
        (reducedCentredDataMatrix pts *ᵥ fun i : Fin 4 ↦ Q (centredFullIdx i)) := by
  rcases (isCentredIPNSConic_iff Q).mp hQ with ⟨hIPNS, h3, h4⟩
  rcases (isIPNSConic_iff Q).mp hIPNS with ⟨h6, h7⟩
  rw [gacCost_eq_quadForm]
  simp only [dotProduct, mulVec, Fin.sum_univ_eight, Fin.sum_univ_four,
    reducedCentredDataMatrix_apply, centredFullIdx_zero, centredFullIdx_one, centredFullIdx_two,
    centredFullIdx_three, h3, h4, h6, h7, zero_mul, mul_zero, add_zero, Fin.isValue]

/-- The `3`-dimensional reduced axes-aligned origin-centred GAC point vector `P̂_i^{al,0}`. -/
def reducedAlignedCentredEmbed (p : ℝ × ℝ) : Fin 3 → ℝ :=
  ![1, (p.1 ^ 2 + p.2 ^ 2) / 2, (p.1 ^ 2 - p.2 ^ 2) / 2]

/-- Definitional equation for `reducedAlignedCentredEmbed`. -/
theorem reducedAlignedCentredEmbed_def :
    reducedAlignedCentredEmbed = fun p : ℝ × ℝ ↦
      ![1, (p.1 ^ 2 + p.2 ^ 2) / 2, (p.1 ^ 2 - p.2 ^ 2) / 2] := by rfl

/-- Coordinate 0 of `reducedAlignedCentredEmbed`. -/
@[simp] theorem reducedAlignedCentredEmbed_zero (p : ℝ × ℝ) :
    reducedAlignedCentredEmbed p 0 = 1 := by rfl

/-- Coordinate 1 of `reducedAlignedCentredEmbed`. -/
@[simp] theorem reducedAlignedCentredEmbed_one (p : ℝ × ℝ) :
    reducedAlignedCentredEmbed p 1 = (p.1 ^ 2 + p.2 ^ 2) / 2 := by rfl

/-- Coordinate 2 of `reducedAlignedCentredEmbed`. -/
@[simp] theorem reducedAlignedCentredEmbed_two (p : ℝ × ℝ) :
    reducedAlignedCentredEmbed p 2 = (p.1 ^ 2 - p.2 ^ 2) / 2 := by rfl

/-- The `3 × 3` reduced axes-aligned origin-centred GAC inner-product matrix `B̂^{al,0}`
(anti-diagonal `-1`). -/
def reducedAlignedCentredMetric : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 2 | 1, 1 | 2, 0 => -1
    | _, _ => 0

/-- Definitional equation for `reducedAlignedCentredMetric`. -/
theorem reducedAlignedCentredMetric_def :
    reducedAlignedCentredMetric =
      Matrix.of fun i j : Fin 3 ↦
        match i.val, j.val with
        | 0, 2 | 1, 1 | 2, 0 => (-1 : ℝ)
        | _, _ => 0 := by rfl

/-- Entrywise evaluation of `reducedAlignedCentredMetric`. -/
theorem reducedAlignedCentredMetric_apply (i j : Fin 3) :
    reducedAlignedCentredMetric i j =
      match i.val, j.val with
      | 0, 2 | 1, 1 | 2, 0 => (-1 : ℝ)
      | _, _ => 0 := by rfl

/-- Explicit action of `reducedAlignedCentredMetric` on `reducedAlignedCentredEmbed p`. -/
theorem reducedAlignedCentredMetric_mulVec_reducedAlignedCentredEmbed (p : ℝ × ℝ) :
    reducedAlignedCentredMetric *ᵥ reducedAlignedCentredEmbed p =
      ![-((p.1 ^ 2 - p.2 ^ 2) / 2), -((p.1 ^ 2 + p.2 ^ 2) / 2), -1] := by
  ext i
  fin_cases i <;>
    simp [mulVec, dotProduct, Fin.sum_univ_three, reducedAlignedCentredMetric_apply]

/-- Coordinatewise agreement between
`reducedAlignedCentredMetric *ᵥ reducedAlignedCentredEmbed p` and the active axes-aligned
origin-centred coordinates `(1, 2, 5)` of `gacMetricMatrix *ᵥ gacEmbed p`. -/
theorem reducedAlignedCentredMetric_mulVec_reducedAlignedCentredEmbed_eq_gac
    (p : ℝ × ℝ) (j : Fin 3) :
    (reducedAlignedCentredMetric *ᵥ reducedAlignedCentredEmbed p) j =
      (gacMetricMatrix *ᵥ gacEmbed p) (alignedCentredFullIdx j) := by
  rw [reducedAlignedCentredMetric_mulVec_reducedAlignedCentredEmbed,
    gacMetricMatrix_mulVec_gacEmbed]
  fin_cases j <;> simp

/-- The reduced `3 × 3` axes-aligned origin-centred data matrix `P̂^{al,0}` is the rank-one sum of
`B̂^{al,0} P̂_i^{al,0}`. -/
theorem reducedAlignedCentredDataMatrix_eq_sum_reducedAlignedCentredEmbed
    {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    reducedAlignedCentredDataMatrix pts =
      ∑ i : Fin N,
        Matrix.vecMulVec (reducedAlignedCentredMetric *ᵥ reducedAlignedCentredEmbed (pts i))
          (reducedAlignedCentredMetric *ᵥ reducedAlignedCentredEmbed (pts i)) := by
  ext j k
  simp only [reducedAlignedCentredDataMatrix_apply, gacDataMatrix_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply,
    reducedAlignedCentredMetric_mulVec_reducedAlignedCentredEmbed_eq_gac]

/-- For any axes-aligned origin-centred IPNS conic `Q`, the GAC cost `gacCost pts Q` equals the
quadratic form of `reducedAlignedCentredDataMatrix pts` on the three active coordinates
`(Q 1, Q 2, Q 5)`. -/
theorem gacCost_eq_reducedAlignedCentredDataMatrix {N : ℕ} (pts : Fin N → ℝ × ℝ)
    {Q : Fin 8 → ℝ} (hQ : IsAlignedCentredIPNSConic Q) :
    gacCost pts Q =
      (fun i : Fin 3 ↦ Q (alignedCentredFullIdx i)) ⬝ᵥ
        (reducedAlignedCentredDataMatrix pts *ᵥ
          fun i : Fin 3 ↦ Q (alignedCentredFullIdx i)) := by
  rcases (isAlignedCentredIPNSConic_iff Q).mp hQ with ⟨hIPNS, h0, h3, h4⟩
  rcases (isIPNSConic_iff Q).mp hIPNS with ⟨h6, h7⟩
  rw [gacCost_eq_quadForm]
  simp only [dotProduct, mulVec, Fin.sum_univ_eight, Fin.sum_univ_three,
    reducedAlignedCentredDataMatrix_apply, alignedCentredFullIdx_zero, alignedCentredFullIdx_one,
    alignedCentredFullIdx_two, h0, h3, h4, h6, h7, zero_mul, mul_zero, zero_add, add_zero,
    Fin.isValue]

private theorem gacCost_eq_zero_iff_centred {N : ℕ} (pts : Fin N → ℝ × ℝ) (Q : Fin 8 → ℝ) :
    gacCost pts Q = 0 ↔ ∀ i : Fin N, conicEval Q (pts i) = 0 := by
  rw [gacCost_apply, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _]
  simp [conicEval_apply]

/-- The `4 × 4` reduced origin-centred data matrix is positive definite if and only if no nonzero
origin-centred IPNS conic passes through all data points. -/
theorem reducedCentredDataMatrix_posDef_iff {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    (reducedCentredDataMatrix pts).PosDef ↔
      ∀ Q : Fin 8 → ℝ, IsCentredIPNSConic Q → (∀ i : Fin N, conicEval Q (pts i) = 0) → Q = 0 := by
  have hHerm : (reducedCentredDataMatrix pts).IsHermitian := by
    ext i j
    have hsym :=
      congrFun (congrFun (gacDataMatrix_isSymm pts) (centredFullIdx i)) (centredFullIdx j)
    simpa [conjTranspose_apply, star_trivial, reducedCentredDataMatrix_apply] using hsym
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩ Q hQ hzero
    by_contra hQne
    let x : Fin 4 → ℝ := fun i ↦ Q (centredFullIdx i)
    have hxne : x ≠ 0 := by
      intro hx0
      apply hQne
      rcases (isCentredIPNSConic_iff Q).mp hQ with ⟨hIPNS, h3, h4⟩
      rcases (isIPNSConic_iff Q).mp hIPNS with ⟨h6, h7⟩
      ext k
      fin_cases k
      · simpa [x] using congrFun hx0 0
      · simpa [x] using congrFun hx0 1
      · simpa [x] using congrFun hx0 2
      · exact h3
      · exact h4
      · simpa [x] using congrFun hx0 3
      · exact h6
      · exact h7
    have hgt : 0 < x ⬝ᵥ (reducedCentredDataMatrix pts *ᵥ x) := by
      simpa [star_trivial] using hpos hxne
    have hcost0 : x ⬝ᵥ (reducedCentredDataMatrix pts *ᵥ x) = 0 := by
      rw [← gacCost_eq_reducedCentredDataMatrix pts hQ, gacCost_eq_zero_iff_centred]
      exact hzero
    linarith
  · intro hnd
    refine ⟨hHerm, fun x hx ↦ ?_⟩
    let Q : Fin 8 → ℝ := ![x 0, x 1, x 2, 0, 0, x 3, 0, 0]
    have hQ : IsCentredIPNSConic Q :=
      (isCentredIPNSConic_iff Q).mpr ⟨(isIPNSConic_iff Q).mpr ⟨rfl, rfl⟩, rfl, rfl⟩
    have hxQ : (fun i : Fin 4 ↦ Q (centredFullIdx i)) = x := by
      ext i; fin_cases i <;> simp [Q]
    have hquad : star x ⬝ᵥ (reducedCentredDataMatrix pts *ᵥ x) = gacCost pts Q := by
      rw [star_trivial, ← hxQ, ← gacCost_eq_reducedCentredDataMatrix pts hQ]
    have hnn : 0 ≤ gacCost pts Q := by
      rw [gacCost_apply]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hne : gacCost pts Q ≠ 0 := by
      intro hc0
      have hQ0 : Q = 0 := hnd Q hQ ((gacCost_eq_zero_iff_centred pts Q).mp hc0)
      apply hx
      ext i
      rw [← hxQ]
      exact congrFun hQ0 (centredFullIdx i)
    rw [hquad]
    exact lt_of_le_of_ne hnn (Ne.symm hne)

/-- The `3 × 3` reduced axes-aligned origin-centred data matrix is positive definite if and only if
no nonzero axes-aligned origin-centred IPNS conic passes through all data points. -/
theorem reducedAlignedCentredDataMatrix_posDef_iff {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    (reducedAlignedCentredDataMatrix pts).PosDef ↔
      ∀ Q : Fin 8 → ℝ, IsAlignedCentredIPNSConic Q →
        (∀ i : Fin N, conicEval Q (pts i) = 0) → Q = 0 := by
  have hHerm : (reducedAlignedCentredDataMatrix pts).IsHermitian := by
    ext i j
    have hsym :=
      congrFun (congrFun (gacDataMatrix_isSymm pts) (alignedCentredFullIdx i))
        (alignedCentredFullIdx j)
    simpa [conjTranspose_apply, star_trivial, reducedAlignedCentredDataMatrix_apply] using hsym
  rw [posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩ Q hQ hzero
    by_contra hQne
    let x : Fin 3 → ℝ := fun i ↦ Q (alignedCentredFullIdx i)
    have hxne : x ≠ 0 := by
      intro hx0
      apply hQne
      rcases (isAlignedCentredIPNSConic_iff Q).mp hQ with ⟨hIPNS, h0, h3, h4⟩
      rcases (isIPNSConic_iff Q).mp hIPNS with ⟨h6, h7⟩
      ext k
      fin_cases k
      · exact h0
      · simpa [x] using congrFun hx0 0
      · simpa [x] using congrFun hx0 1
      · exact h3
      · exact h4
      · simpa [x] using congrFun hx0 2
      · exact h6
      · exact h7
    have hgt : 0 < x ⬝ᵥ (reducedAlignedCentredDataMatrix pts *ᵥ x) := by
      simpa [star_trivial] using hpos hxne
    have hcost0 : x ⬝ᵥ (reducedAlignedCentredDataMatrix pts *ᵥ x) = 0 := by
      rw [← gacCost_eq_reducedAlignedCentredDataMatrix pts hQ, gacCost_eq_zero_iff_centred]
      exact hzero
    linarith
  · intro hnd
    refine ⟨hHerm, fun x hx ↦ ?_⟩
    let Q : Fin 8 → ℝ := ![0, x 0, x 1, 0, 0, x 2, 0, 0]
    have hQ : IsAlignedCentredIPNSConic Q :=
      (isAlignedCentredIPNSConic_iff Q).mpr ⟨(isIPNSConic_iff Q).mpr ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    have hxQ : (fun i : Fin 3 ↦ Q (alignedCentredFullIdx i)) = x := by
      ext i; fin_cases i <;> simp [Q]
    have hquad : star x ⬝ᵥ (reducedAlignedCentredDataMatrix pts *ᵥ x) = gacCost pts Q := by
      rw [star_trivial, ← hxQ, ← gacCost_eq_reducedAlignedCentredDataMatrix pts hQ]
    have hnn : 0 ≤ gacCost pts Q := by
      rw [gacCost_apply]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hne : gacCost pts Q ≠ 0 := by
      intro hc0
      have hQ0 : Q = 0 := hnd Q hQ ((gacCost_eq_zero_iff_centred pts Q).mp hc0)
      apply hx
      ext i
      rw [← hxQ]
      exact congrFun hQ0 (alignedCentredFullIdx i)
    rw [hquad]
    exact lt_of_le_of_ne hnn (Ne.symm hne)

/-! ## Section 2: Symmetry Structure of `Pcon` and Corner-Entry Reduction -/

private theorem dataBlockPc_isSymm {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    (dataBlockPc pts).IsSymm := by
  ext i j
  have hsym :=
    congrFun (congrFun (gacDataMatrix_isSymm pts) ⟨i.val + 2, by omega⟩) ⟨j.val + 2, by omega⟩
  simpa [Matrix.transpose_apply, dataBlockPc_apply] using hsym

/-- Exact `4 × 4` symmetry pattern of `Pcon pts` arising from symmetry of the Schur complement
`P_c - P_1ᵀ P_0⁻¹ P_1` and the structure of `B_c`. -/
theorem Pcon_symmetry_pattern {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) :
    Pcon pts 3 3 = Pcon pts 0 0 ∧
      Pcon pts 1 3 = -(Pcon pts 0 1) ∧
      Pcon pts 2 3 = -(Pcon pts 0 2) ∧
      Pcon pts 3 1 = -(Pcon pts 1 0) ∧
      Pcon pts 3 2 = -(Pcon pts 2 0) ∧
      Pcon pts 2 1 = Pcon pts 1 2 := by
  set S : Matrix (Fin 4) (Fin 4) ℝ :=
    schurMatrix (dataBlockP0 pts) (dataBlockP1 pts) (dataBlockPc pts)
  have hSsym : S.IsSymm := schurMatrix_isSymm hP0 (dataBlockP1 pts) (dataBlockPc_isSymm pts)
  have hS : ∀ i j : Fin 4, S j i = S i j := fun i j ↦ congrFun (congrFun hSsym i) j
  have hrow0 : ∀ j : Fin 4, Pcon pts 0 j = -S 3 j := fun j ↦ by
    simp [Pcon_def, S, Matrix.mul_apply, Fin.sum_univ_four, craMetricMatrix_apply]
  have hrow1 : ∀ j : Fin 4, Pcon pts 1 j = S 1 j := fun j ↦ by
    simp [Pcon_def, S, Matrix.mul_apply, Fin.sum_univ_four, craMetricMatrix_apply]
  have hrow2 : ∀ j : Fin 4, Pcon pts 2 j = S 2 j := fun j ↦ by
    simp [Pcon_def, S, Matrix.mul_apply, Fin.sum_univ_four, craMetricMatrix_apply]
  have hrow3 : ∀ j : Fin 4, Pcon pts 3 j = -S 0 j := fun j ↦ by
    simp [Pcon_def, S, Matrix.mul_apply, Fin.sum_univ_four, craMetricMatrix_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrow3, hrow0, hS 0 3]
  · rw [hrow1, hrow0, neg_neg, hS 1 3]
  · rw [hrow2, hrow0, neg_neg, hS 2 3]
  · rw [hrow3, hrow1, hS 0 1]
  · rw [hrow3, hrow2, hS 0 2]
  · rw [hrow2, hrow1, hS 1 2]

/-- The `2 × 2` operator `PconCentred pts` consists unconditionally of the four corner entries
of the `4 × 4` operator `Pcon pts`. -/
theorem PconCentred_eq_corners_of_Pcon {N : ℕ} (pts : Fin N → ℝ × ℝ) :
    PconCentred pts 0 0 = Pcon pts 0 0 ∧
      PconCentred pts 0 1 = Pcon pts 0 3 ∧
      PconCentred pts 1 0 = Pcon pts 3 0 ∧
      PconCentred pts 1 1 = Pcon pts 3 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [PconCentred_def, Pcon_def, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four,
      craCentredMetricMatrix_apply, craMetricMatrix_apply]

/-! ## Section 3: Origin-Centred Conic Fitting (Eigenvector and Direct Closed-Form Solutions) -/

/-- First-order Lagrangian stationarity for origin-centred conic fitting is equivalent to
`w = centredW pts v0` and `(v0, lam)` being a normalized eigenpair of `PconCentred pts`. -/
theorem centred_stationary_iff_eigenvector {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) (lam : ℝ) (w : Fin 2 → ℝ) (v0 : Fin 2 → ℝ) :
    IsLagrangianStationary (dataBlockP0 pts) (dataBlockP1Centred pts) (dataBlockPcCentred pts)
        craCentredMetricMatrix lam w v0 ↔
      w = centredW pts v0 ∧ PconCentred pts *ᵥ v0 = lam • v0 ∧
        v0 ⬝ᵥ (craCentredMetricMatrix *ᵥ v0) = 1 := by
  rw [isLagrangianStationary_iff_eigenvector hP0 (dataBlockP1Centred pts) (dataBlockPcCentred pts)
    craCentredMetricMatrix_mul_self lam w v0, centredW_def, PconCentred_def]

/-- At any stationary point of the origin-centred fitting Lagrangian, the objective value equals
the Lagrange multiplier `lam`. -/
theorem centred_stationary_cost_eq_eigenvalue {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) {lam : ℝ} {w : Fin 2 → ℝ} {v0 : Fin 2 → ℝ}
    (hstat : IsLagrangianStationary (dataBlockP0 pts) (dataBlockP1Centred pts)
      (dataBlockPcCentred pts) craCentredMetricMatrix lam w v0) :
    gacCost pts (gacCentredConic w v0) = lam := by
  rw [gacCost_centred_eq_blockQuadForm]
  exact blockQuadForm_eq_eigenvalue_of_stationary hP0 craCentredMetricMatrix_mul_self hstat

/-- Every stationary Lagrange multiplier for origin-centred conic fitting is non-negative. -/
theorem centred_stationary_eigenvalue_nonneg {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP0 : (dataBlockP0 pts).PosDef) {lam : ℝ} {w : Fin 2 → ℝ} {v0 : Fin 2 → ℝ}
    (hstat : IsLagrangianStationary (dataBlockP0 pts) (dataBlockP1Centred pts)
      (dataBlockPcCentred pts) craCentredMetricMatrix lam w v0) :
    0 ≤ lam := by
  rw [← centred_stationary_cost_eq_eigenvalue hP0 hstat, gacCost_apply]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

private theorem gacCentredConic_eq_iff {w₁ w₂ : Fin 2 → ℝ} {v₁ v₂ : Fin 2 → ℝ} :
    gacCentredConic w₁ v₁ = gacCentredConic w₂ v₂ ↔ w₁ = w₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    constructor
    · ext i
      fin_cases i
      · simpa [gacCentredConic_def] using congrFun h 0
      · simpa [gacCentredConic_def] using congrFun h 1
    · ext i
      fin_cases i
      · simpa [gacCentredConic_def] using congrFun h 2
      · simpa [gacCentredConic_def] using congrFun h 5
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Origin-centred conic fitting optimality theorem: when the reduced `4 × 4` origin-centred data
matrix is positive definite, the closed-form quantity
`lam_star = PconCentred 0 0 + √(PconCentred 0 1 * PconCentred 1 0)` is strictly positive, is the
unique minimal non-negative eigenvalue of `PconCentred pts`, equals the global minimum of
`gacCost pts Q` over normalized origin-centred IPNS conics, and characterizes all global minimizers
via `Q = gacCentredConic (centredW pts v0) v0`. -/
theorem proposition_solution_centred {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedCentredDataMatrix pts).PosDef) :
    let lam_star := PconCentred pts 0 0 + Real.sqrt (PconCentred pts 0 1 * PconCentred pts 1 0)
    0 < lam_star ∧
      IsMinNonnegEigenvalue (PconCentred pts) lam_star ∧
      (∃ Q : Fin 8 → ℝ, IsCentredIPNSConic Q ∧ gacInner Q Q = 1 ∧ gacCost pts Q = lam_star) ∧
      (∀ Q : Fin 8 → ℝ, IsCentredIPNSConic Q → gacInner Q Q = 1 → lam_star ≤ gacCost pts Q) ∧
      (∀ Q : Fin 8 → ℝ, IsCentredIPNSConic Q → gacInner Q Q = 1 →
        ((∀ Q' : Fin 8 → ℝ, IsCentredIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost pts Q ≤ gacCost pts Q') ↔
          ∃ v0 : Fin 2 → ℝ, v0 ⬝ᵥ (craCentredMetricMatrix *ᵥ v0) = 1 ∧
            PconCentred pts *ᵥ v0 = lam_star • v0 ∧ Q = gacCentredConic (centredW pts v0) v0)) := by
  intro lam_star
  obtain ⟨hP0, hS⟩ := centred_blocks_posDef hP
  set S : Matrix (Fin 2) (Fin 2) ℝ :=
    schurMatrix (dataBlockP0 pts) (dataBlockP1Centred pts) (dataBlockPcCentred pts)
  have hPcon_eq : PconCentred pts = J2 * S := by
    rw [PconCentred_def, craCentredMetricMatrix_eq_J2]
  have hpos : 0 < lam_star := by
    have h := (J2_mul_entries_of_posDef hS).2.2.2.2.2.2.2.1
    simpa [lam_star, hPcon_eq] using h
  have hmin : IsMinNonnegEigenvalue (PconCentred pts) lam_star := by
    simpa [lam_star, hPcon_eq] using isMinNonnegEigenvalue_J2_mul_posDef hS
  have hmin_blk : IsMinNonnegEigenvalue (craCentredMetricMatrix * S) lam_star := by
    simpa [PconCentred_def] using hmin
  obtain ⟨lam₀, ⟨_, hmin₀, ⟨w₀, v₀, hv₀, hval₀⟩, hlb, hchar⟩, _⟩ :=
    blockQuadForm_global_min_iff hP0 hS craCentredMetricMatrix_isSymm
      craCentredMetricMatrix_mul_self craCentredMetricMatrix_exists_pos
  have hlam_eq : lam_star = lam₀ := eq_of_isMinNonnegEigenvalue hmin_blk hmin₀
  refine ⟨hpos, hmin, ?_, ?_, ?_⟩
  · refine ⟨gacCentredConic w₀ v₀, isCentredIPNSConic_gacCentredConic w₀ v₀, ?_, ?_⟩
    · rw [gacInner_gacCentredConic, hv₀]
    · rw [gacCost_centred_eq_blockQuadForm, hval₀, hlam_eq]
  · intro Q hQ hnorm
    rw [eq_gacCentredConic_of_isCentred hQ] at hnorm ⊢
    rw [gacInner_gacCentredConic] at hnorm
    rw [gacCost_centred_eq_blockQuadForm, hlam_eq]
    exact hlb _ _ hnorm
  · intro Q hQ hnorm
    set w : Fin 2 → ℝ := ![Q 0, Q 1]
    set v0 : Fin 2 → ℝ := ![Q 2, Q 5]
    have hQeq : Q = gacCentredConic w v0 := eq_gacCentredConic_of_isCentred hQ
    have hv : v0 ⬝ᵥ (craCentredMetricMatrix *ᵥ v0) = 1 := by
      rw [hQeq, gacInner_gacCentredConic] at hnorm
      exact hnorm
    have hmin_equiv :
        (∀ Q' : Fin 8 → ℝ, IsCentredIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost pts Q ≤ gacCost pts Q') ↔
          (∀ (w' : Fin 2 → ℝ) (v' : Fin 2 → ℝ), v' ⬝ᵥ (craCentredMetricMatrix *ᵥ v') = 1 →
            blockQuadForm (dataBlockP0 pts) (dataBlockP1Centred pts) (dataBlockPcCentred pts)
                w v0 ≤
              blockQuadForm (dataBlockP0 pts) (dataBlockP1Centred pts) (dataBlockPcCentred pts)
                w' v') := by
      constructor
      · intro hopt w' v' hv'
        have h' := hopt (gacCentredConic w' v') (isCentredIPNSConic_gacCentredConic w' v')
          (by rw [gacInner_gacCentredConic, hv'])
        rw [hQeq, gacCost_centred_eq_blockQuadForm, gacCost_centred_eq_blockQuadForm] at h'
        exact h'
      · intro hopt Q' hQ' hnorm'
        rw [eq_gacCentredConic_of_isCentred hQ'] at hnorm' ⊢
        rw [gacInner_gacCentredConic] at hnorm'
        rw [hQeq, gacCost_centred_eq_blockQuadForm, gacCost_centred_eq_blockQuadForm]
        exact hopt _ _ hnorm'
    rw [hmin_equiv, hchar w v0 hv, ← hlam_eq]
    constructor
    · rintro ⟨hw, heig⟩
      refine ⟨v0, hv, ?_, ?_⟩
      · simpa [PconCentred_def] using heig
      · rw [hQeq, hw, centredW_def]
    · rintro ⟨v', _, heig', hQv'⟩
      have hpair : w = centredW pts v' ∧ v0 = v' :=
        gacCentredConic_eq_iff.mp (hQeq.symm.trans hQv')
      rcases hpair with ⟨hw, rfl⟩
      exact ⟨by simpa [centredW_def] using hw, by simpa [PconCentred_def] using heig'⟩

/-- Direct closed-form fourth-root solution for origin-centred conic fitting without computing
eigenvalues: `r = PconCentred 0 1 < 0`, `s = PconCentred 1 0 < 0`, the diagonal entries of
`PconCentred pts` are equal, the two closed-form vectors `directCentredVec r s (±1)` are
normalized eigenvectors for the optimal eigenvalue, and a normalized origin-centred conic `Q` is
a global minimizer if and only if it equals one of these two antipodal closed-form solutions. -/
theorem proposition_solution_centred_substitution {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedCentredDataMatrix pts).PosDef) :
    let r := PconCentred pts 0 1
    let s := PconCentred pts 1 0
    (r < 0 ∧ s < 0 ∧ PconCentred pts 1 1 = PconCentred pts 0 0) ∧
      (∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        directCentredVec r s sgn ⬝ᵥ (craCentredMetricMatrix *ᵥ directCentredVec r s sgn) = 1 ∧
          PconCentred pts *ᵥ directCentredVec r s sgn =
            (PconCentred pts 0 0 + Real.sqrt (r * s)) • directCentredVec r s sgn) ∧
      (∀ Q : Fin 8 → ℝ, IsCentredIPNSConic Q → gacInner Q Q = 1 →
        ((∀ Q' : Fin 8 → ℝ, IsCentredIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost pts Q ≤ gacCost pts Q') ↔
          Q = gacCentredConic (centredW pts (directCentredVec r s 1)) (directCentredVec r s 1) ∨
            Q = gacCentredConic (centredW pts (directCentredVec r s (-1)))
              (directCentredVec r s (-1)))) := by
  intro r s
  obtain ⟨hP0, hS⟩ := centred_blocks_posDef hP
  set S : Matrix (Fin 2) (Fin 2) ℝ :=
    schurMatrix (dataBlockP0 pts) (dataBlockP1Centred pts) (dataBlockPcCentred pts)
  have hPcon_eq : PconCentred pts = J2 * S := by
    rw [PconCentred_def, craCentredMetricMatrix_eq_J2]
  obtain ⟨h11, _, hr, _, hs, _, _, _, _⟩ := J2_mul_entries_of_posDef hS
  have hr' : r < 0 := by simpa [r, hPcon_eq] using hr
  have hs' : s < 0 := by simpa [s, hPcon_eq] using hs
  have h11' : PconCentred pts 1 1 = PconCentred pts 0 0 := by simpa [hPcon_eq] using h11
  refine ⟨⟨hr', hs', h11'⟩, ?_, ?_⟩
  · intro sgn hsgn
    refine ⟨?_, ?_⟩
    · rw [craCentredMetricMatrix_eq_J2]
      exact directCentredVec_dotProduct_J2 hr' hs' hsgn
    · simpa [r, s, hPcon_eq] using directCentredVec_eigenvector hS sgn
  · intro Q hQ hnorm
    obtain ⟨_, _, ⟨Q₀, hQ₀, hnorm₀, hval₀⟩, hlb, _⟩ := proposition_solution_centred hP
    set lam_star : ℝ := PconCentred pts 0 0 + Real.sqrt (r * s)
    set w : Fin 2 → ℝ := ![Q 0, Q 1]
    set v0 : Fin 2 → ℝ := ![Q 2, Q 5]
    have hQeq : Q = gacCentredConic w v0 := eq_gacCentredConic_of_isCentred hQ
    have hvJ2 : v0 ⬝ᵥ (J2 *ᵥ v0) = 1 := by
      rw [hQeq, gacInner_gacCentredConic, craCentredMetricMatrix_eq_J2] at hnorm
      exact hnorm
    have hopt_iff_eq :
        (∀ Q' : Fin 8 → ℝ, IsCentredIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost pts Q ≤ gacCost pts Q') ↔ gacCost pts Q = lam_star := by
      constructor
      · intro hopt
        exact le_antisymm (hval₀ ▸ hopt Q₀ hQ₀ hnorm₀) (hlb Q hQ hnorm)
      · intro heq Q' hQ' hnorm'
        rw [heq]
        exact hlb Q' hQ' hnorm'
    rw [hopt_iff_eq]
    constructor
    · intro hval
      have hcost : blockQuadForm (dataBlockP0 pts) (dataBlockP1Centred pts)
          (dataBlockPcCentred pts) w v0 = lam_star := by
        rwa [hQeq, gacCost_centred_eq_blockQuadForm] at hval
      have hge1 : lam_star ≤ v0 ⬝ᵥ (S *ᵥ v0) := by
        simpa [lam_star, r, s, hPcon_eq] using quadForm_ge_minEigenvalue_fin2 hS hvJ2
      have hge2 : v0 ⬝ᵥ (S *ᵥ v0) ≤
          blockQuadForm (dataBlockP0 pts) (dataBlockP1Centred pts)
            (dataBlockPcCentred pts) w v0 :=
        blockQuadForm_ge_schur hP0 (dataBlockP1Centred pts) (dataBlockPcCentred pts) w v0
      have hschur_eq : blockQuadForm (dataBlockP0 pts) (dataBlockP1Centred pts)
          (dataBlockPcCentred pts) w v0 = v0 ⬝ᵥ (S *ᵥ v0) := by linarith
      have hw : w = centredW pts v0 := by
        rw [centredW_def]
        exact (blockQuadForm_eq_schur_iff hP0 (dataBlockP1Centred pts)
          (dataBlockPcCentred pts) w v0).mp hschur_eq
      have hv_val : v0 ⬝ᵥ (S *ᵥ v0) = (J2 * S) 0 0 + Real.sqrt ((J2 * S) 0 1 * (J2 * S) 1 0) := by
        have h1 : v0 ⬝ᵥ (S *ᵥ v0) = lam_star := by linarith
        simpa [lam_star, r, s, hPcon_eq] using h1
      rcases (quadForm_eq_minEigenvalue_iff_directCentredVec hS hvJ2).mp hv_val with hv1 | hvm1
      · left
        have hv1' : v0 = directCentredVec r s 1 := by simpa [r, s, hPcon_eq] using hv1
        rw [hQeq, hw, hv1']
      · right
        have hvm1' : v0 = directCentredVec r s (-1) := by simpa [r, s, hPcon_eq] using hvm1
        rw [hQeq, hw, hvm1']
    · rintro (hpos1 | hneg1)
      · rw [hpos1, gacCost_centred_eq_blockQuadForm,
          (blockQuadForm_eq_schur_iff hP0 (dataBlockP1Centred pts)
            (dataBlockPcCentred pts) _ _).mpr (centredW_def pts _)]
        simpa [lam_star, r, s, hPcon_eq] using directCentredVec_quadForm hS (Or.inl rfl)
      · rw [hneg1, gacCost_centred_eq_blockQuadForm,
          (blockQuadForm_eq_schur_iff hP0 (dataBlockP1Centred pts)
            (dataBlockPcCentred pts) _ _).mpr (centredW_def pts _)]
        simpa [lam_star, r, s, hPcon_eq] using directCentredVec_quadForm hS (Or.inr rfl)

/-! ## Section 4: Axes-Aligned Origin-Centred Conic Fitting (Eigenvector and Direct Solutions) -/

/-- First-order Lagrangian stationarity for axes-aligned origin-centred conic fitting is equivalent
to `w = alignedCentredW pts v0` and `(v0, lam)` being a normalized eigenpair of
`PconAlCentred pts`. -/
theorem aligned_centred_stationary_iff_eigenvector {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hp0 : 0 < p0Al pts) (lam : ℝ) (w : ℝ) (v0 : Fin 2 → ℝ) :
    IsLagrangianStationary (dataBlockP0Al pts) (dataBlockP1AlCentred pts) (dataBlockPcCentred pts)
        craCentredMetricMatrix lam (fun _ ↦ w) v0 ↔
      w = alignedCentredW pts v0 ∧ PconAlCentred pts *ᵥ v0 = lam • v0 ∧
        v0 ⬝ᵥ (craCentredMetricMatrix *ᵥ v0) = 1 := by
  have hP0 : (dataBlockP0Al pts).PosDef := (dataBlockP0Al_posDef_iff pts).mpr hp0
  rw [isLagrangianStationary_iff_eigenvector hP0 (dataBlockP1AlCentred pts)
    (dataBlockPcCentred pts) craCentredMetricMatrix_mul_self lam (fun _ ↦ w) v0,
    ← alignedCentredW_eq_neg_inv_mulVec, PconAlCentred_def]
  have hw_iff :
      (fun _ : Fin 1 ↦ w) = (fun _ : Fin 1 ↦ alignedCentredW pts v0) ↔
        w = alignedCentredW pts v0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ by rw [h]⟩
  rw [hw_iff]

/-- At any stationary point of the axes-aligned origin-centred fitting Lagrangian, the objective
value equals the Lagrange multiplier `lam`. -/
theorem aligned_centred_stationary_cost_eq_eigenvalue {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hp0 : 0 < p0Al pts) {lam : ℝ} {w : ℝ} {v0 : Fin 2 → ℝ}
    (hstat : IsLagrangianStationary (dataBlockP0Al pts) (dataBlockP1AlCentred pts)
      (dataBlockPcCentred pts) craCentredMetricMatrix lam (fun _ ↦ w) v0) :
    gacCost pts (gacAlignedCentredConic w v0) = lam := by
  rw [gacCost_aligned_centred_eq_blockQuadForm]
  exact blockQuadForm_eq_eigenvalue_of_stationary ((dataBlockP0Al_posDef_iff pts).mpr hp0)
    craCentredMetricMatrix_mul_self hstat

/-- Every stationary Lagrange multiplier for axes-aligned origin-centred conic fitting is
non-negative. -/
theorem aligned_centred_stationary_eigenvalue_nonneg {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hp0 : 0 < p0Al pts) {lam : ℝ} {w : ℝ} {v0 : Fin 2 → ℝ}
    (hstat : IsLagrangianStationary (dataBlockP0Al pts) (dataBlockP1AlCentred pts)
      (dataBlockPcCentred pts) craCentredMetricMatrix lam (fun _ ↦ w) v0) :
    0 ≤ lam := by
  rw [← aligned_centred_stationary_cost_eq_eigenvalue hp0 hstat, gacCost_apply]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _

private theorem gacAlignedCentredConic_eq_iff {w₁ w₂ : ℝ} {v₁ v₂ : Fin 2 → ℝ} :
    gacAlignedCentredConic w₁ v₁ = gacAlignedCentredConic w₂ v₂ ↔ w₁ = w₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    constructor
    · simpa [gacAlignedCentredConic_def] using congrFun h 1
    · ext i
      fin_cases i
      · simpa [gacAlignedCentredConic_def] using congrFun h 2
      · simpa [gacAlignedCentredConic_def] using congrFun h 5
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Axes-aligned origin-centred conic fitting optimality theorem: when the reduced `3 × 3`
axes-aligned origin-centred data matrix is positive definite, the closed-form quantity
`lam_star = PconAlCentred 0 0 + √(PconAlCentred 0 1 * PconAlCentred 1 0)` is strictly positive, is
the unique minimal non-negative eigenvalue of `PconAlCentred pts`, equals the global minimum of
`gacCost pts Q` over normalized axes-aligned origin-centred IPNS conics, and characterizes all
global minimizers via `Q = gacAlignedCentredConic (alignedCentredW pts v0) v0`. -/
theorem proposition_solution_aligned_centred {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedAlignedCentredDataMatrix pts).PosDef) :
    let lam_star :=
      PconAlCentred pts 0 0 + Real.sqrt (PconAlCentred pts 0 1 * PconAlCentred pts 1 0)
    0 < lam_star ∧
      IsMinNonnegEigenvalue (PconAlCentred pts) lam_star ∧
      (∃ Q : Fin 8 → ℝ,
        IsAlignedCentredIPNSConic Q ∧ gacInner Q Q = 1 ∧ gacCost pts Q = lam_star) ∧
      (∀ Q : Fin 8 → ℝ,
        IsAlignedCentredIPNSConic Q → gacInner Q Q = 1 → lam_star ≤ gacCost pts Q) ∧
      (∀ Q : Fin 8 → ℝ, IsAlignedCentredIPNSConic Q → gacInner Q Q = 1 →
        ((∀ Q' : Fin 8 → ℝ, IsAlignedCentredIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost pts Q ≤ gacCost pts Q') ↔
          ∃ v0 : Fin 2 → ℝ, v0 ⬝ᵥ (craCentredMetricMatrix *ᵥ v0) = 1 ∧
            PconAlCentred pts *ᵥ v0 = lam_star • v0 ∧
            Q = gacAlignedCentredConic (alignedCentredW pts v0) v0)) := by
  intro lam_star
  obtain ⟨hP0, hS⟩ := aligned_centred_blocks_posDef hP
  set S : Matrix (Fin 2) (Fin 2) ℝ :=
    schurMatrix (dataBlockP0Al pts) (dataBlockP1AlCentred pts) (dataBlockPcCentred pts)
  have hPcon_eq : PconAlCentred pts = J2 * S := by
    rw [PconAlCentred_def, craCentredMetricMatrix_eq_J2]
  have hpos : 0 < lam_star := by
    have h := (J2_mul_entries_of_posDef hS).2.2.2.2.2.2.2.1
    simpa [lam_star, hPcon_eq] using h
  have hmin : IsMinNonnegEigenvalue (PconAlCentred pts) lam_star := by
    simpa [lam_star, hPcon_eq] using isMinNonnegEigenvalue_J2_mul_posDef hS
  have hmin_blk : IsMinNonnegEigenvalue (craCentredMetricMatrix * S) lam_star := by
    simpa [PconAlCentred_def] using hmin
  obtain ⟨lam₀, ⟨_, hmin₀, ⟨w₀, v₀, hv₀, hval₀⟩, hlb, hchar⟩, _⟩ :=
    blockQuadForm_global_min_iff hP0 hS craCentredMetricMatrix_isSymm
      craCentredMetricMatrix_mul_self craCentredMetricMatrix_exists_pos
  have hlam_eq : lam_star = lam₀ := eq_of_isMinNonnegEigenvalue hmin_blk hmin₀
  refine ⟨hpos, hmin, ?_, ?_, ?_⟩
  · refine ⟨gacAlignedCentredConic (w₀ 0) v₀,
      isAlignedCentredIPNSConic_gacAlignedCentredConic (w₀ 0) v₀, ?_, ?_⟩
    · rw [gacInner_gacAlignedCentredConic, hv₀]
    · have hw₀ : (fun _ : Fin 1 ↦ w₀ 0) = w₀ := by ext i; fin_cases i; rfl
      rw [gacCost_aligned_centred_eq_blockQuadForm, hw₀, hval₀, hlam_eq]
  · intro Q hQ hnorm
    rw [eq_gacAlignedCentredConic_of_isAlignedCentred hQ] at hnorm ⊢
    rw [gacInner_gacAlignedCentredConic] at hnorm
    rw [gacCost_aligned_centred_eq_blockQuadForm, hlam_eq]
    exact hlb _ _ hnorm
  · intro Q hQ hnorm
    set w : ℝ := Q 1
    set v0 : Fin 2 → ℝ := ![Q 2, Q 5]
    have hQeq : Q = gacAlignedCentredConic w v0 := eq_gacAlignedCentredConic_of_isAlignedCentred hQ
    have hv : v0 ⬝ᵥ (craCentredMetricMatrix *ᵥ v0) = 1 := by
      rw [hQeq, gacInner_gacAlignedCentredConic] at hnorm
      exact hnorm
    have hmin_equiv :
        (∀ Q' : Fin 8 → ℝ, IsAlignedCentredIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost pts Q ≤ gacCost pts Q') ↔
          (∀ (w' : Fin 1 → ℝ) (v' : Fin 2 → ℝ), v' ⬝ᵥ (craCentredMetricMatrix *ᵥ v') = 1 →
            blockQuadForm (dataBlockP0Al pts) (dataBlockP1AlCentred pts) (dataBlockPcCentred pts)
                (fun _ ↦ w) v0 ≤
              blockQuadForm (dataBlockP0Al pts) (dataBlockP1AlCentred pts) (dataBlockPcCentred pts)
                w' v') := by
      constructor
      · intro hopt w' v' hv'
        have hw' : (fun _ : Fin 1 ↦ w' 0) = w' := by ext i; fin_cases i; rfl
        have h' := hopt (gacAlignedCentredConic (w' 0) v')
          (isAlignedCentredIPNSConic_gacAlignedCentredConic (w' 0) v')
          (by rw [gacInner_gacAlignedCentredConic, hv'])
        rw [hQeq, gacCost_aligned_centred_eq_blockQuadForm,
          gacCost_aligned_centred_eq_blockQuadForm, hw'] at h'
        exact h'
      · intro hopt Q' hQ' hnorm'
        rw [eq_gacAlignedCentredConic_of_isAlignedCentred hQ'] at hnorm' ⊢
        rw [gacInner_gacAlignedCentredConic] at hnorm'
        rw [hQeq, gacCost_aligned_centred_eq_blockQuadForm,
          gacCost_aligned_centred_eq_blockQuadForm]
        exact hopt _ _ hnorm'
    rw [hmin_equiv, hchar (fun _ ↦ w) v0 hv, ← hlam_eq, ← alignedCentredW_eq_neg_inv_mulVec]
    constructor
    · rintro ⟨hw, heig⟩
      have hw0 : w = alignedCentredW pts v0 := congrFun hw 0
      refine ⟨v0, hv, ?_, ?_⟩
      · simpa [PconAlCentred_def] using heig
      · rw [hQeq, hw0]
    · rintro ⟨v', _, heig', hQv'⟩
      have hpair : w = alignedCentredW pts v' ∧ v0 = v' :=
        gacAlignedCentredConic_eq_iff.mp (hQeq.symm.trans hQv')
      rcases hpair with ⟨hw, rfl⟩
      exact ⟨by ext i; fin_cases i; exact hw, by simpa [PconAlCentred_def] using heig'⟩

/-- Direct closed-form fourth-root solution for axes-aligned origin-centred conic fitting without
computing eigenvalues: `r' = PconAlCentred 0 1 < 0`, `s' = PconAlCentred 1 0 < 0`, the diagonal
entries of `PconAlCentred pts` are equal, the two closed-form vectors `directCentredVec r' s' (±1)`
are normalized eigenvectors for the optimal eigenvalue, and a normalized axes-aligned
origin-centred conic `Q` is a global minimizer if and only if it equals one of these two antipodal
closed-form solutions. -/
theorem proposition_solution_aligned_centred_substitution {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedAlignedCentredDataMatrix pts).PosDef) :
    let r' := PconAlCentred pts 0 1
    let s' := PconAlCentred pts 1 0
    (r' < 0 ∧ s' < 0 ∧ PconAlCentred pts 1 1 = PconAlCentred pts 0 0) ∧
      (∀ sgn : ℝ, sgn = 1 ∨ sgn = -1 →
        directCentredVec r' s' sgn ⬝ᵥ (craCentredMetricMatrix *ᵥ directCentredVec r' s' sgn) = 1 ∧
          PconAlCentred pts *ᵥ directCentredVec r' s' sgn =
            (PconAlCentred pts 0 0 + Real.sqrt (r' * s')) • directCentredVec r' s' sgn) ∧
      (∀ Q : Fin 8 → ℝ, IsAlignedCentredIPNSConic Q → gacInner Q Q = 1 →
        ((∀ Q' : Fin 8 → ℝ, IsAlignedCentredIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost pts Q ≤ gacCost pts Q') ↔
          Q = gacAlignedCentredConic (alignedCentredW pts (directCentredVec r' s' 1))
              (directCentredVec r' s' 1) ∨
            Q = gacAlignedCentredConic (alignedCentredW pts (directCentredVec r' s' (-1)))
              (directCentredVec r' s' (-1)))) := by
  intro r' s'
  obtain ⟨hP0, hS⟩ := aligned_centred_blocks_posDef hP
  set S : Matrix (Fin 2) (Fin 2) ℝ :=
    schurMatrix (dataBlockP0Al pts) (dataBlockP1AlCentred pts) (dataBlockPcCentred pts)
  have hPcon_eq : PconAlCentred pts = J2 * S := by
    rw [PconAlCentred_def, craCentredMetricMatrix_eq_J2]
  obtain ⟨h11, _, hr, _, hs, _, _, _, _⟩ := J2_mul_entries_of_posDef hS
  have hr' : r' < 0 := by simpa [r', hPcon_eq] using hr
  have hs' : s' < 0 := by simpa [s', hPcon_eq] using hs
  have h11' : PconAlCentred pts 1 1 = PconAlCentred pts 0 0 := by simpa [hPcon_eq] using h11
  refine ⟨⟨hr', hs', h11'⟩, ?_, ?_⟩
  · intro sgn hsgn
    refine ⟨?_, ?_⟩
    · rw [craCentredMetricMatrix_eq_J2]
      exact directCentredVec_dotProduct_J2 hr' hs' hsgn
    · simpa [r', s', hPcon_eq] using directCentredVec_eigenvector hS sgn
  · intro Q hQ hnorm
    obtain ⟨_, _, ⟨Q₀, hQ₀, hnorm₀, hval₀⟩, hlb, _⟩ := proposition_solution_aligned_centred hP
    set lam_star : ℝ := PconAlCentred pts 0 0 + Real.sqrt (r' * s')
    set w : ℝ := Q 1
    set v0 : Fin 2 → ℝ := ![Q 2, Q 5]
    have hQeq : Q = gacAlignedCentredConic w v0 := eq_gacAlignedCentredConic_of_isAlignedCentred hQ
    have hvJ2 : v0 ⬝ᵥ (J2 *ᵥ v0) = 1 := by
      rw [hQeq, gacInner_gacAlignedCentredConic, craCentredMetricMatrix_eq_J2] at hnorm
      exact hnorm
    have hopt_iff_eq :
        (∀ Q' : Fin 8 → ℝ, IsAlignedCentredIPNSConic Q' → gacInner Q' Q' = 1 →
            gacCost pts Q ≤ gacCost pts Q') ↔ gacCost pts Q = lam_star := by
      constructor
      · intro hopt
        exact le_antisymm (hval₀ ▸ hopt Q₀ hQ₀ hnorm₀) (hlb Q hQ hnorm)
      · intro heq Q' hQ' hnorm'
        rw [heq]
        exact hlb Q' hQ' hnorm'
    rw [hopt_iff_eq]
    constructor
    · intro hval
      have hcost : blockQuadForm (dataBlockP0Al pts) (dataBlockP1AlCentred pts)
          (dataBlockPcCentred pts) (fun _ ↦ w) v0 = lam_star := by
        rwa [hQeq, gacCost_aligned_centred_eq_blockQuadForm] at hval
      have hge1 : lam_star ≤ v0 ⬝ᵥ (S *ᵥ v0) := by
        simpa [lam_star, r', s', hPcon_eq] using quadForm_ge_minEigenvalue_fin2 hS hvJ2
      have hge2 : v0 ⬝ᵥ (S *ᵥ v0) ≤
          blockQuadForm (dataBlockP0Al pts) (dataBlockP1AlCentred pts)
            (dataBlockPcCentred pts) (fun _ ↦ w) v0 :=
        blockQuadForm_ge_schur hP0 (dataBlockP1AlCentred pts) (dataBlockPcCentred pts)
          (fun _ ↦ w) v0
      have hschur_eq : blockQuadForm (dataBlockP0Al pts) (dataBlockP1AlCentred pts)
          (dataBlockPcCentred pts) (fun _ ↦ w) v0 = v0 ⬝ᵥ (S *ᵥ v0) := by linarith
      have hw_vec : (fun _ : Fin 1 ↦ w) = (fun _ : Fin 1 ↦ alignedCentredW pts v0) := by
        rw [alignedCentredW_eq_neg_inv_mulVec]
        exact (blockQuadForm_eq_schur_iff hP0 (dataBlockP1AlCentred pts)
          (dataBlockPcCentred pts) (fun _ ↦ w) v0).mp hschur_eq
      have hw : w = alignedCentredW pts v0 := congrFun hw_vec 0
      have hv_val : v0 ⬝ᵥ (S *ᵥ v0) = (J2 * S) 0 0 + Real.sqrt ((J2 * S) 0 1 * (J2 * S) 1 0) := by
        have h1 : v0 ⬝ᵥ (S *ᵥ v0) = lam_star := by linarith
        simpa [lam_star, r', s', hPcon_eq] using h1
      rcases (quadForm_eq_minEigenvalue_iff_directCentredVec hS hvJ2).mp hv_val with hv1 | hvm1
      · left
        have hv1' : v0 = directCentredVec r' s' 1 := by simpa [r', s', hPcon_eq] using hv1
        rw [hQeq, hw, hv1']
      · right
        have hvm1' : v0 = directCentredVec r' s' (-1) := by simpa [r', s', hPcon_eq] using hvm1
        rw [hQeq, hw, hvm1']
    · rintro (hpos1 | hneg1)
      · rw [hpos1, gacCost_aligned_centred_eq_blockQuadForm,
          (blockQuadForm_eq_schur_iff hP0 (dataBlockP1AlCentred pts)
            (dataBlockPcCentred pts) _ _).mpr (alignedCentredW_eq_neg_inv_mulVec pts _)]
        simpa [lam_star, r', s', hPcon_eq] using directCentredVec_quadForm hS (Or.inl rfl)
      · rw [hneg1, gacCost_aligned_centred_eq_blockQuadForm,
          (blockQuadForm_eq_schur_iff hP0 (dataBlockP1AlCentred pts)
            (dataBlockPcCentred pts) _ _).mpr (alignedCentredW_eq_neg_inv_mulVec pts _)]
        simpa [lam_star, r', s', hPcon_eq] using directCentredVec_quadForm hS (Or.inr rfl)

/-! ## Section 5: Monotonicity of Nested Optimal Objective Values -/

/-- Monotonicity of the optimal GAC conic-fitting objective values across the four nested families
(general, axes-aligned, origin-centred, and axes-aligned origin-centred conics). -/
theorem nested_optima_monotonicity {N : ℕ} {pts : Fin N → ℝ × ℝ}
    (hP : (reducedDataMatrix pts).PosDef)
    {lamGen lamAl lamCent lamAlCent : ℝ}
    (hGen : IsMinNonnegEigenvalue (Pcon pts) lamGen)
    (hAl : IsMinNonnegEigenvalue (PconAl pts) lamAl)
    (hCent : IsMinNonnegEigenvalue (PconCentred pts) lamCent)
    (hAlCent : IsMinNonnegEigenvalue (PconAlCentred pts) lamAlCent) :
    0 < lamGen ∧ lamGen ≤ lamAl ∧ lamGen ≤ lamCent ∧
      lamAl ≤ lamAlCent ∧ lamCent ≤ lamAlCent := by
  obtain ⟨hP0_gen, hS_gen⟩ := general_blocks_posDef hP
  obtain ⟨hP0_al, hS_al⟩ := aligned_blocks_posDef (reducedAlignedDataMatrix_posDef_of_reduced hP)
  have hP_cent : (reducedCentredDataMatrix pts).PosDef :=
    reducedCentredDataMatrix_posDef_of_reduced hP
  have hP_alCent : (reducedAlignedCentredDataMatrix pts).PosDef :=
    reducedAlignedCentredDataMatrix_posDef_of_reduced hP
  obtain ⟨lamGen₀, ⟨hposGen, hminGen₀, _, hlbGen, _⟩, _⟩ :=
    blockQuadForm_global_min_iff hP0_gen hS_gen craMetricMatrix_isSymm craMetricMatrix_mul_self
      craMetricMatrix_exists_pos
  have hGen_eq : lamGen = lamGen₀ :=
    eq_of_isMinNonnegEigenvalue (by simpa [Pcon_def] using hGen) hminGen₀
  obtain ⟨lamAl₀, ⟨_, hminAl₀, ⟨wAl, vAl, hvAl, hvalAl⟩, hlbAl, _⟩, _⟩ :=
    blockQuadForm_global_min_iff hP0_al hS_al craMetricMatrix_isSymm craMetricMatrix_mul_self
      craMetricMatrix_exists_pos
  have hAl_eq : lamAl = lamAl₀ :=
    eq_of_isMinNonnegEigenvalue (by simpa [PconAl_def] using hAl) hminAl₀
  obtain ⟨_, hminCent₀, ⟨QCent, hQCent, hnormCent, hvalCent⟩, hlbCent, _⟩ :=
    proposition_solution_centred hP_cent
  have hCent_eq : lamCent =
      PconCentred pts 0 0 + Real.sqrt (PconCentred pts 0 1 * PconCentred pts 1 0) :=
    eq_of_isMinNonnegEigenvalue hCent hminCent₀
  obtain ⟨_, hminAlCent₀, ⟨QAlCent, hQAlCent, hnormAlCent, hvalAlCent⟩, _, _⟩ :=
    proposition_solution_aligned_centred hP_alCent
  have hAlCent_eq : lamAlCent =
      PconAlCentred pts 0 0 + Real.sqrt (PconAlCentred pts 0 1 * PconAlCentred pts 1 0) :=
    eq_of_isMinNonnegEigenvalue hAlCent hminAlCent₀
  have hlbGen_Q : ∀ Q : Fin 8 → ℝ, IsIPNSConic Q → gacInner Q Q = 1 → lamGen ≤ gacCost pts Q := by
    intro Q hQ hnorm
    rw [eq_gacGeneralConic_of_isIPNSConic hQ] at hnorm ⊢
    rw [gacInner_gacGeneralConic] at hnorm
    rw [gacCost_general_eq_blockQuadForm, hGen_eq]
    exact hlbGen _ _ hnorm
  have hlbAl_Q :
      ∀ Q : Fin 8 → ℝ, IsAlignedIPNSConic Q → gacInner Q Q = 1 → lamAl ≤ gacCost pts Q := by
    intro Q hQ hnorm
    rw [eq_gacAlignedConic_of_isAligned hQ] at hnorm ⊢
    rw [gacInner_gacAlignedConic] at hnorm
    rw [gacCost_aligned_eq_blockQuadForm, hAl_eq]
    exact hlbAl _ _ hnorm
  have hQAl_att :
      ∃ Q : Fin 8 → ℝ, IsAlignedIPNSConic Q ∧ gacInner Q Q = 1 ∧ gacCost pts Q = lamAl := by
    refine ⟨gacAlignedConic (wAl 0) vAl, isAlignedIPNSConic_gacAlignedConic (wAl 0) vAl, ?_, ?_⟩
    · rw [gacInner_gacAlignedConic, hvAl]
    · have hwAl : (fun _ : Fin 1 ↦ wAl 0) = wAl := by ext i; fin_cases i; rfl
      rw [gacCost_aligned_eq_blockQuadForm, hwAl, hvalAl, hAl_eq]
  obtain ⟨QAl, hQAl, hnormAl, hcostAl⟩ := hQAl_att
  rcases (isAlignedCentredIPNSConic_iff QAlCent).mp hQAlCent with
    ⟨hQAlCent_ipns, hQAlCent_0, hQAlCent_3, hQAlCent_4⟩
  have hQAlCent_al : IsAlignedIPNSConic QAlCent :=
    (isAlignedIPNSConic_iff QAlCent).mpr ⟨hQAlCent_ipns, hQAlCent_0⟩
  have hQAlCent_cent : IsCentredIPNSConic QAlCent :=
    (isCentredIPNSConic_iff QAlCent).mpr ⟨hQAlCent_ipns, hQAlCent_3, hQAlCent_4⟩
  refine ⟨by rwa [hGen_eq], ?_, ?_, ?_, ?_⟩
  · rw [← hcostAl]
    exact hlbGen_Q QAl ((isAlignedIPNSConic_iff QAl).mp hQAl).1 hnormAl
  · rw [hCent_eq, ← hvalCent]
    exact hlbGen_Q QCent ((isCentredIPNSConic_iff QCent).mp hQCent).1 hnormCent
  · rw [hAlCent_eq, ← hvalAlCent]
    exact hlbAl_Q QAlCent hQAlCent_al hnormAlCent
  · rw [hCent_eq, hAlCent_eq, ← hvalAlCent]
    exact hlbCent QAlCent hQAlCent_cent hnormAlCent

end

end

end Papers.arxiv_2103_14072
