module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Giuliani, Ann S. Almgren, John B.
   Bell, Marsha J. Berger, Marc T. Henry de Frahan, Deepak Rangarajan, "A Weighted State
   Redistribution Algorithm for Embedded Boundary Grids", arXiv:2112.12360v2,
   https://arxiv.org/abs/2112.12360v2, DOI: https://doi.org/10.1016/j.jcp.2022.111305. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2112_12360.Defs
import Mathlib.Tactic.Ring

/-!
# Matrix Formulation, Conservation, and Linearity Preservation of Weighted SRD

This module formalizes the matrix representation of original and weighted State Redistribution,
column-stochasticity (`eᵀ A = eᵀ`), the general column-stochastic SRD operator family, exact
discrete mass conservation with and without reconstructed linear slopes, and linearity
preservation on affine states.

## Main declarations

- `matOrig`, `matWght`: redistribution matrices `A^{orig}` and `A^{wght}`.
- `matOrig_nonneg`, `matOrig_col_sum`, `matWght_nonneg`, `matWght_col_sum`: entry nonnegativity
  and unit column sums `eᵀ A = eᵀ`.
- `VhatMat`, `centroidHatMat`, `QhatMat`, `updateMat`: general matrix-induced SRD operators.
- `updateMat_matOrig_eq_updateOrig`, `updateMat_matWght_eq_updateWght`: exact equivalence
  between the matrix formulation and explicit cell-sum formulas.
- `updateMat_eq_matrix_form`, `slope_correction_orthogonal`: matrix decomposition with linear
  slopes and discrete volume orthogonality of the slope correction.
- `updateMat_conserves`, `updateOrig_conserves`, `updateWght_conserves`: exact discrete
  conservation `Vᵀ U^{n+1} = Vᵀ Û` with arbitrary reconstructed slopes.
- `updateMat_linearity_preserving`, `updateOrig_linearity_preserving`,
  `updateWght_linearity_preserving`: exact reproduction of affine functions on cell centroids.

## Source correspondence

- `main.tex` (`arXiv:2112.12360v2`), Section 3.1: redistribution matrices `A^{orig}` and
  `A^{wght}`, column-stochasticity `eᵀ A = eᵀ`, discrete conservation without and with linear
  slopes, general nonnegative column-stochastic SRD framework, and linearity preservation of
  original and weighted SRD.
- See `README.md#formalization-notes` regarding the verbal index-order description of matrix
  entries in Section 3.1 of `main.tex` (`i ∈ M_j` in prose vs `j ∈ M_i` in the explicit
  matrices and `V̂ = A V`).
-/

public section

namespace Papers.arxiv_2112_12360

open Matrix

section Matrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Redistribution matrix `A^{orig}` for original 3D SRD: `A_{i,j} = 1 / N_j` if `j ∈ M_i`
and `0` otherwise. -/
noncomputable def matOrig (M : ι → Finset ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if j ∈ M i then 1 / (overlapCount M j : ℝ) else 0

@[simp]
theorem matOrig_apply (M : ι → Finset ι) (i j : ι) :
    matOrig M i j = if j ∈ M i then 1 / (overlapCount M j : ℝ) else 0 := by
  unfold matOrig; rfl

theorem matOrig_nonneg (M : ι → Finset ι) (i j : ι) :
    0 ≤ matOrig M i j := by
  simp only [matOrig_apply]
  split_ifs
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

/-- Column sums of `A^{orig}` equal `1` (`eᵀ A^{orig} = eᵀ`). -/
theorem matOrig_col_sum {M : ι → Finset ι} (hself : ∀ i, i ∈ M i) (j : ι) :
    ∑ i, matOrig M i j = 1 := by
  have hmem : ∀ i : ι, (j ∈ M i) ↔ i ∈ overlapSet M j := fun i => mem_overlapSet.symm
  simp only [matOrig_apply, hmem]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, ← overlapCount_def]
  exact mul_one_div_cancel (overlapCount_ne_zero hself j)

/-- Redistribution matrix `A^{wght}` for weighted SRD: diagonal entries `α_i`, off-diagonal
entries `β_i / N_j` when `j ∈ M⁻_i`, and `0` otherwise. -/
noncomputable def matWght (vTarget : ℝ) (M : ι → Finset ι) (V : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    if j = i then alpha vTarget M V i
    else if j ∈ puncturedNbhd M i then beta vTarget M V i / (overlapCount M j : ℝ)
    else 0

@[simp]
theorem matWght_apply (vTarget : ℝ) (M : ι → Finset ι) (V : ι → ℝ) (i j : ι) :
    matWght vTarget M V i j =
      if j = i then alpha vTarget M V i
      else if j ∈ puncturedNbhd M i then beta vTarget M V i / (overlapCount M j : ℝ)
      else 0 := by
  unfold matWght; rfl

theorem matWght_nonneg {vTarget : ℝ} {M : ι → Finset ι} (hself : ∀ k, k ∈ M k)
    {V : ι → ℝ} (hV : ∀ k, 0 < V k) (hvol : ∀ k, vTarget ≤ ∑ r ∈ M k, V r) (i j : ι) :
    0 ≤ matWght vTarget M V i j := by
  simp only [matWght_apply]
  split_ifs
  · exact alpha_nonneg hself hvol i
  · exact div_nonneg (beta_nonneg hV i) (Nat.cast_nonneg _)
  · exact le_rfl

/-- Column sums of `A^{wght}` equal `1` (`eᵀ A^{wght} = eᵀ`). -/
theorem matWght_col_sum (vTarget : ℝ) (M : ι → Finset ι) (V : ι → ℝ) (j : ι) :
    ∑ i, matWght vTarget M V i j = 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hdiag : matWght vTarget M V j j = alpha vTarget M V j := by simp
  rw [hdiag]
  have hoff : ∑ i ∈ Finset.univ.erase j, matWght vTarget M V i j =
      (∑ i ∈ puncturedOverlapSet M j, beta vTarget M V i) / (overlapCount M j : ℝ) := by
    rw [div_eq_inv_mul, Finset.mul_sum]
    have h1 : ∑ i ∈ Finset.univ.erase j, matWght vTarget M V i j =
        ∑ i ∈ Finset.univ.erase j,
          if i ∈ puncturedOverlapSet M j then
            (overlapCount M j : ℝ)⁻¹ * beta vTarget M V i
          else 0 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : j ≠ i := (Finset.ne_of_mem_erase hi).symm
      simp only [matWght_apply, hij, ↓reduceIte,
        mem_puncturedOverlapSet_iff_mem_puncturedNbhd]
      split_ifs
      · ring
      · rfl
    rw [h1, ← Finset.sum_filter]
    congr 1
    ext i
    simp [puncturedOverlapSet_def, overlapSet_def]
  rw [hoff, alpha_def]
  ring

end Matrices

section GeneralFramework

variable {ι : Type*} [Fintype ι]

/-- Matrix-induced weighted neighborhood volume `V̂ = A V`. -/
noncomputable def VhatMat (A : Matrix ι ι ℝ) (V : ι → ℝ) : ι → ℝ :=
  A *ᵥ V

theorem VhatMat_apply (A : Matrix ι ι ℝ) (V : ι → ℝ) (i : ι) :
    VhatMat A V i = ∑ j, A i j * V j := by
  unfold VhatMat; rfl

/-- Matrix-induced weighted neighborhood centroid. -/
noncomputable def centroidHatMat (A : Matrix ι ι ℝ) (V : ι → ℝ) (centroid : ι → Fin 3 → ℝ)
    (i : ι) (d : Fin 3) : ℝ :=
  (A *ᵥ fun j => V j * centroid j d) i / VhatMat A V i

theorem centroidHatMat_apply (A : Matrix ι ι ℝ) (V : ι → ℝ) (centroid : ι → Fin 3 → ℝ)
    (i : ι) (d : Fin 3) :
    centroidHatMat A V centroid i d =
      (∑ j, A i j * (V j * centroid j d)) / VhatMat A V i := by
  unfold centroidHatMat; rfl

/-- Matrix-induced weighted neighborhood solution average `Q̂ = Diag(V̂)⁻¹ A Diag(V) Û`. -/
noncomputable def QhatMat (A : Matrix ι ι ℝ) (V Uhat : ι → ℝ) (i : ι) : ℝ :=
  (A *ᵥ fun j => V j * Uhat j) i / VhatMat A V i

theorem QhatMat_apply (A : Matrix ι ι ℝ) (V Uhat : ι → ℝ) (i : ι) :
    QhatMat A V Uhat i = (∑ j, A i j * (V j * Uhat j)) / VhatMat A V i := by
  unfold QhatMat; rfl

/-- Matrix-induced final redistributed cell update `U^{n+1}_i = ∑_r A_{r,i} q̂_r(x_i, y_i, z_i)`. -/
noncomputable def updateMat (A : Matrix ι ι ℝ) (V : ι → ℝ) (centroid σ : ι → Fin 3 → ℝ)
    (Uhat : ι → ℝ) (i : ι) : ℝ :=
  ∑ r, A r i * qRecon (QhatMat A V Uhat) (centroidHatMat A V centroid) σ r (centroid i)

theorem updateMat_apply (A : Matrix ι ι ℝ) (V : ι → ℝ) (centroid σ : ι → Fin 3 → ℝ)
    (Uhat : ι → ℝ) (i : ι) :
    updateMat A V centroid σ Uhat i =
      ∑ r, A r i * qRecon (QhatMat A V Uhat) (centroidHatMat A V centroid) σ r (centroid i) := by
  unfold updateMat; rfl

/-- Exact discrete conservation without slopes: `Vᵀ (Aᵀ Q̂) = Vᵀ Û` whenever `eᵀ A = eᵀ` and
`V̂_r ≠ 0`. -/
theorem zero_slope_conserves (A : Matrix ι ι ℝ) (V Uhat : ι → ℝ)
    (hcol : ∀ j, ∑ r, A r j = 1) (hVhat : ∀ r, VhatMat A V r ≠ 0) :
    dotProduct V (Aᵀ *ᵥ QhatMat A V Uhat) = dotProduct V Uhat := by
  simp only [dotProduct, mulVec, transpose_apply]
  have h1 : ∑ i, V i * ∑ r, A r i * QhatMat A V Uhat r =
      ∑ r, QhatMat A V Uhat r * ∑ i, A r i * V i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  have h2 : ∀ r, QhatMat A V Uhat r * ∑ i, A r i * V i = ∑ j, A r j * (V j * Uhat j) := by
    intro r
    rw [QhatMat_apply, ← VhatMat_apply A V r, div_mul_cancel₀ _ (hVhat r)]
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, hcol j, one_mul]

/-- Linearity preservation of general column-stochastic SRD: if `Û_i = c₀ + c · x_i` is affine
in cell centroids and reconstructed slopes equal `c`, then `U^{n+1}_i = Û_i`. -/
theorem updateMat_linearity_preserving (A : Matrix ι ι ℝ) (V : ι → ℝ)
    (centroid σ : ι → Fin 3 → ℝ) (Uhat : ι → ℝ) (c₀ : ℝ) (c : Fin 3 → ℝ)
    (hcol : ∀ j, ∑ r, A r j = 1) (hVhat : ∀ r, VhatMat A V r ≠ 0)
    (haff : ∀ j, Uhat j = c₀ + ∑ d : Fin 3, c d * centroid j d)
    (hslp : ∀ r d, σ r d = c d) (i : ι) :
    updateMat A V centroid σ Uhat i = Uhat i := by
  have hQ : ∀ r, QhatMat A V Uhat r = c₀ + ∑ d : Fin 3, c d * centroidHatMat A V centroid r d := by
    intro r
    rw [QhatMat_apply, div_eq_iff (hVhat r)]
    have hnum : ∑ j, A r j * (V j * Uhat j) =
        c₀ * VhatMat A V r + ∑ d : Fin 3, c d * (∑ j, A r j * (V j * centroid j d)) := by
      have hterm : ∀ j, A r j * (V j * Uhat j) =
          c₀ * (A r j * V j) + ∑ d : Fin 3, c d * (A r j * (V j * centroid j d)) := by
        intro j
        rw [haff j, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun d _ => ?_
          ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, VhatMat_apply]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => (Finset.mul_sum _ _ _).symm
    rw [hnum, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [centroidHatMat_apply, mul_assoc, div_mul_cancel₀ _ (hVhat r)]
  have hq : ∀ r, qRecon (QhatMat A V Uhat) (centroidHatMat A V centroid) σ r (centroid i) =
      Uhat i := by
    intro r
    rw [qRecon_def, hQ r, haff i, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hslp r d]
    ring
  rw [updateMat_apply]
  simp_rw [hq]
  rw [← Finset.sum_mul, hcol i, one_mul]

/-- Constant-state preservation and discrete maximum-principle bounds when slopes vanish
(`σ = 0`). -/
theorem updateMat_bounds_of_zero_slope (A : Matrix ι ι ℝ) (V Uhat : ι → ℝ)
    (centroid : ι → Fin 3 → ℝ) (lo hi : ℝ)
    (hnonneg : ∀ i j, 0 ≤ A i j) (hcol : ∀ j, ∑ r, A r j = 1)
    (hV : ∀ j, 0 ≤ V j) (hVhat : ∀ r, 0 < VhatMat A V r)
    (hbnd : ∀ j, lo ≤ Uhat j ∧ Uhat j ≤ hi) (i : ι) :
    lo ≤ updateMat A V centroid (fun _ _ => 0) Uhat i ∧
      updateMat A V centroid (fun _ _ => 0) Uhat i ≤ hi := by
  have hQ : ∀ r, lo ≤ QhatMat A V Uhat r ∧ QhatMat A V Uhat r ≤ hi := by
    intro r
    rw [QhatMat_apply, le_div_iff₀ (hVhat r), div_le_iff₀ (hVhat r)]
    constructor
    · calc
        lo * VhatMat A V r = ∑ j, A r j * (V j * lo) := by
          rw [VhatMat_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j, A r j * (V j * Uhat j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hbnd j).1 (hV j)) (hnonneg r j)
    · calc
        ∑ j, A r j * (V j * Uhat j) ≤ ∑ j, A r j * (V j * hi) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hbnd j).2 (hV j)) (hnonneg r j)
        _ = hi * VhatMat A V r := by
          rw [VhatMat_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hq : ∀ r, lo ≤ qRecon (QhatMat A V Uhat) (centroidHatMat A V centroid)
      (fun _ _ => 0) r (centroid i) ∧
      qRecon (QhatMat A V Uhat) (centroidHatMat A V centroid)
        (fun _ _ => 0) r (centroid i) ≤ hi := by
    intro r
    simp only [qRecon_def, zero_mul, Finset.sum_const_zero, add_zero]
    exact hQ r
  rw [updateMat_apply]
  constructor
  · calc
      lo = (∑ r, A r i) * lo := by rw [hcol i, one_mul]
      _ = ∑ r, A r i * lo := Finset.sum_mul _ _ _
      _ ≤ ∑ r, A r i * qRecon (QhatMat A V Uhat) (centroidHatMat A V centroid)
            (fun _ _ => 0) r (centroid i) :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hq r).1 (hnonneg r i)
  · calc
      ∑ r, A r i * qRecon (QhatMat A V Uhat) (centroidHatMat A V centroid)
            (fun _ _ => 0) r (centroid i) ≤
          ∑ r, A r i * hi :=
          Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hq r).2 (hnonneg r i)
      _ = (∑ r, A r i) * hi := (Finset.sum_mul _ _ _).symm
      _ = hi := by rw [hcol i, one_mul]

end GeneralFramework

section EquivalenceAndDiagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Equivalence between `VhatMat (matOrig M)` and `VhatOrig M`. -/
theorem VhatMat_matOrig_eq (M : ι → Finset ι) (V : ι → ℝ) :
    VhatMat (matOrig M) V = VhatOrig M V := by
  ext i
  simp only [VhatMat_apply, matOrig_apply, VhatOrig_def, ite_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Equivalence between `centroidHatMat (matOrig M)` and `centroidHatOrig M`. -/
theorem centroidHatMat_matOrig_eq (M : ι → Finset ι) (V : ι → ℝ) (centroid : ι → Fin 3 → ℝ) :
    centroidHatMat (matOrig M) V centroid = centroidHatOrig M V centroid := by
  ext i d
  simp only [centroidHatMat_apply, matOrig_apply, centroidHatOrig_def, VhatMat_matOrig_eq,
    ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Equivalence between `QhatMat (matOrig M)` and `QhatOrig M`. -/
theorem QhatMat_matOrig_eq (M : ι → Finset ι) (V Uhat : ι → ℝ) :
    QhatMat (matOrig M) V Uhat = QhatOrig M V Uhat := by
  ext i
  simp only [QhatMat_apply, matOrig_apply, QhatOrig_def, VhatMat_matOrig_eq,
    ite_mul, zero_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Equivalence between `updateMat (matOrig M)` and `updateOrig M`. -/
theorem updateMat_matOrig_eq_updateOrig (M : ι → Finset ι)
    (V : ι → ℝ) (centroid σ : ι → Fin 3 → ℝ) (Uhat : ι → ℝ) :
    updateMat (matOrig M) V centroid σ Uhat =
      updateOrig M (QhatOrig M V Uhat) (centroidHatOrig M V centroid) centroid σ := by
  ext i
  rw [updateMat_apply, QhatMat_matOrig_eq, centroidHatMat_matOrig_eq,
    updateOrig_def, div_eq_inv_mul, Finset.mul_sum]
  have hmem : ∀ r : ι, (i ∈ M r) ↔ r ∈ overlapSet M i := fun r => mem_overlapSet.symm
  simp only [matOrig_apply, hmem, ite_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

private lemma sum_matWght_mul (vTarget : ℝ) (M : ι → Finset ι) (V f : ι → ℝ) (i : ι) :
    ∑ j, matWght vTarget M V i j * f j =
      alpha vTarget M V i * f i +
        beta vTarget M V i * ∑ j ∈ puncturedNbhd M i, f j / (overlapCount M j : ℝ) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : matWght vTarget M V i i * f i = alpha vTarget M V i * f i := by simp
  rw [hdiag, Finset.mul_sum]
  congr 1
  have h1 : ∑ j ∈ Finset.univ.erase i, matWght vTarget M V i j * f j =
      ∑ j ∈ Finset.univ.erase i,
        if j ∈ puncturedNbhd M i then beta vTarget M V i * (f j / (overlapCount M j : ℝ))
        else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [matWght_apply, hji, ↓reduceIte, ite_mul, zero_mul]
    split_ifs
    · ring
    · rfl
  rw [h1, ← Finset.sum_filter]
  congr 1
  ext j
  simp [puncturedNbhd_def]

/-- Equivalence between `VhatMat (matWght vTarget M V)` and `VhatWght vTarget M V`. -/
theorem VhatMat_matWght_eq (vTarget : ℝ) (M : ι → Finset ι) (V : ι → ℝ) :
    VhatMat (matWght vTarget M V) V = VhatWght vTarget M V := by
  ext i
  rw [VhatMat_apply, sum_matWght_mul, VhatWght_def]

/-- Equivalence between `centroidHatMat (matWght vTarget M V)` and `centroidHatWght`. -/
theorem centroidHatMat_matWght_eq (vTarget : ℝ) (M : ι → Finset ι) (V : ι → ℝ)
    (centroid : ι → Fin 3 → ℝ) :
    centroidHatMat (matWght vTarget M V) V centroid =
      centroidHatWght vTarget M V centroid := by
  ext i d
  rw [centroidHatMat_apply, sum_matWght_mul, VhatMat_matWght_eq, centroidHatWght_def]
  congr 1
  have hmul : alpha vTarget M V i * (V i * centroid i d) =
      alpha vTarget M V i * V i * centroid i d := by ring
  rw [hmul]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Equivalence between `QhatMat (matWght vTarget M V)` and `QhatWght vTarget M V`. -/
theorem QhatMat_matWght_eq (vTarget : ℝ) (M : ι → Finset ι) (V Uhat : ι → ℝ) :
    QhatMat (matWght vTarget M V) V Uhat = QhatWght vTarget M V Uhat := by
  ext i
  rw [QhatMat_apply, sum_matWght_mul, VhatMat_matWght_eq, QhatWght_def]
  congr 1
  have hmul : alpha vTarget M V i * (V i * Uhat i) =
      alpha vTarget M V i * V i * Uhat i := by ring
  rw [hmul]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Equivalence between `updateMat (matWght vTarget M V)` and `updateWght`. -/
theorem updateMat_matWght_eq_updateWght (vTarget : ℝ) (M : ι → Finset ι) (V : ι → ℝ)
    (Qhat : ι → ℝ) (centroidHat centroid σ : ι → Fin 3 → ℝ) (Uhat : ι → ℝ)
    (hQ : Qhat = QhatWght vTarget M V Uhat)
    (hc : centroidHat = centroidHatWght vTarget M V centroid) :
    updateMat (matWght vTarget M V) V centroid σ Uhat =
      updateWght vTarget M V Qhat centroidHat centroid σ := by
  ext i
  rw [updateMat_apply, QhatMat_matWght_eq, centroidHatMat_matWght_eq, ← hQ, ← hc, updateWght_def]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hdiag : matWght vTarget M V i i * qRecon Qhat centroidHat σ i (centroid i) =
      alpha vTarget M V i * qRecon Qhat centroidHat σ i (centroid i) := by simp
  rw [hdiag]
  congr 1
  rw [div_eq_inv_mul, Finset.mul_sum]
  have h1 : ∑ r ∈ Finset.univ.erase i,
        matWght vTarget M V r i * qRecon Qhat centroidHat σ r (centroid i) =
      ∑ r ∈ Finset.univ.erase i,
        if r ∈ puncturedOverlapSet M i then
          (overlapCount M i : ℝ)⁻¹ *
            (beta vTarget M V r * qRecon Qhat centroidHat σ r (centroid i))
        else 0 := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hri : i ≠ r := (Finset.ne_of_mem_erase hr).symm
    simp only [matWght_apply, hri, ↓reduceIte,
      mem_puncturedOverlapSet_iff_mem_puncturedNbhd, ite_mul, zero_mul]
    split_ifs
    · ring
    · rfl
  rw [h1, ← Finset.sum_filter]
  congr 1
  ext r
  simp [puncturedOverlapSet_def, overlapSet_def]

/-- Entry formula `(Diag(f) * Aᵀ)_{i,r} = f i * A r i`. -/
private lemma diagonal_mul_transpose_apply (A : Matrix ι ι ℝ) (f : ι → ℝ) (i r : ι) :
    (Matrix.diagonal f * Aᵀ) i r = f i * A r i := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]

/-- Entry formula `(Aᵀ * Diag(g))_{i,r} = A r i * g r`. -/
private lemma transpose_mul_diagonal_apply (A : Matrix ι ι ℝ) (g : ι → ℝ) (i r : ι) :
    (Aᵀ * Matrix.diagonal g) i r = A r i * g r := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]

/-- Matrix decomposition of `updateMat` into the zero-slope term `Aᵀ Q̂` plus the three
coordinate slope correction matrices `[Diag(x_d) Aᵀ - Aᵀ Diag(x̂_d)] σ_d`. -/
theorem updateMat_eq_matrix_form (A : Matrix ι ι ℝ) (V : ι → ℝ) (centroid σ : ι → Fin 3 → ℝ)
    (Uhat : ι → ℝ) :
    updateMat A V centroid σ Uhat =
      Aᵀ *ᵥ QhatMat A V Uhat +
        ∑ d : Fin 3,
          (Matrix.diagonal (fun i => centroid i d) * Aᵀ -
            Aᵀ * Matrix.diagonal (fun r => centroidHatMat A V centroid r d)) *ᵥ
            (fun r => σ r d) := by
  ext i
  simp only [updateMat_apply, qRecon_def, Pi.add_apply, Finset.sum_apply, mulVec, dotProduct,
    transpose_apply, Matrix.sub_apply, diagonal_mul_transpose_apply,
    transpose_mul_diagonal_apply]
  have hsum : ∀ r : ι, A r i * (QhatMat A V Uhat r +
      ∑ d : Fin 3, σ r d * (centroid i d - centroidHatMat A V centroid r d)) =
      A r i * QhatMat A V Uhat r +
        ∑ d : Fin 3, (centroid i d * A r i - A r i * centroidHatMat A V centroid r d) * σ r d := by
    intro r
    rw [mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  simp_rw [hsum, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]

/-- Discrete volume orthogonality of each coordinate slope correction matrix:
`Vᵀ [Diag(x_d) Aᵀ - Aᵀ Diag(x̂_d)] s = 0`. -/
theorem slope_correction_orthogonal (A : Matrix ι ι ℝ) (V : ι → ℝ) (centroid : ι → Fin 3 → ℝ)
    (hVhat : ∀ r, VhatMat A V r ≠ 0) (d : Fin 3) (s : ι → ℝ) :
    dotProduct V
      ((Matrix.diagonal (fun i => centroid i d) * Aᵀ -
        Aᵀ * Matrix.diagonal (fun r => centroidHatMat A V centroid r d)) *ᵥ s) = 0 := by
  simp only [dotProduct, mulVec, Matrix.sub_apply, diagonal_mul_transpose_apply,
    transpose_mul_diagonal_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  have hterm : ∀ i : ι,
      V i * ((centroid i d * A r i - A r i * centroidHatMat A V centroid r d) * s r) =
      s r * (A r i * (V i * centroid i d) - centroidHatMat A V centroid r d * (A r i * V i)) := by
    intro i
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hcent : ∑ i, A r i * (V i * centroid i d) =
      centroidHatMat A V centroid r d * (∑ i, A r i * V i) := by
    rw [centroidHatMat_apply, ← VhatMat_apply A V r, div_mul_cancel₀ _ (hVhat r)]
  rw [hcent, sub_self, mul_zero]

omit [DecidableEq ι] in
/-- Exact discrete conservation of general column-stochastic SRD with arbitrary reconstructed
linear slopes: `Vᵀ U^{n+1} = Vᵀ Û`. -/
theorem updateMat_conserves (A : Matrix ι ι ℝ) (V : ι → ℝ) (centroid σ : ι → Fin 3 → ℝ)
    (Uhat : ι → ℝ) (hcol : ∀ j, ∑ r, A r j = 1) (hVhat : ∀ r, VhatMat A V r ≠ 0) :
    dotProduct V (updateMat A V centroid σ Uhat) = dotProduct V Uhat := by
  classical
  rw [updateMat_eq_matrix_form, dotProduct_add, zero_slope_conserves A V Uhat hcol hVhat]
  have hslope : dotProduct V
      (∑ d : Fin 3,
        (Matrix.diagonal (fun i => centroid i d) * Aᵀ -
          Aᵀ * Matrix.diagonal (fun r => centroidHatMat A V centroid r d)) *ᵥ
          (fun r => σ r d)) = 0 := by
    simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun d _ => ?_
    exact slope_correction_orthogonal A V centroid hVhat d (fun r => σ r d)
  rw [hslope, add_zero]

/-- Exact discrete conservation for the original 3D SRD algorithm with arbitrary slopes. -/
theorem updateOrig_conserves {M : ι → Finset ι} (hself : ∀ i, i ∈ M i)
    {V : ι → ℝ} (hV : ∀ i, 0 < V i) (centroid σ : ι → Fin 3 → ℝ) (Uhat : ι → ℝ) :
    dotProduct V (updateOrig M (QhatOrig M V Uhat) (centroidHatOrig M V centroid) centroid σ) =
      dotProduct V Uhat := by
  rw [← updateMat_matOrig_eq_updateOrig M V centroid σ Uhat]
  refine updateMat_conserves (matOrig M) V centroid σ Uhat (matOrig_col_sum hself) ?_
  intro r
  rw [VhatMat_matOrig_eq]
  exact ne_of_gt (VhatOrig_pos hself hV r)

/-- Exact discrete conservation for the weighted 3D SRD algorithm with arbitrary slopes. -/
theorem updateWght_conserves {vTarget : ℝ} {M : ι → Finset ι} (hself : ∀ i, i ∈ M i)
    {V : ι → ℝ} (hV : ∀ i, 0 < V i) (hvol : ∀ i, vTarget ≤ ∑ j ∈ M i, V j)
    (centroid σ : ι → Fin 3 → ℝ) (Uhat : ι → ℝ) :
    dotProduct V
      (updateWght vTarget M V (QhatWght vTarget M V Uhat)
        (centroidHatWght vTarget M V centroid) centroid σ) =
      dotProduct V Uhat := by
  rw [← updateMat_matWght_eq_updateWght vTarget M V _ _ centroid σ Uhat rfl rfl]
  refine updateMat_conserves (matWght vTarget M V) V centroid σ Uhat
    (matWght_col_sum vTarget M V) ?_
  intro r
  rw [VhatMat_matWght_eq]
  exact ne_of_gt (VhatWght_pos hself hV hvol r)

/-- Linearity preservation for the original 3D SRD algorithm. -/
theorem updateOrig_linearity_preserving {M : ι → Finset ι} (hself : ∀ i, i ∈ M i)
    {V : ι → ℝ} (hV : ∀ i, 0 < V i) (centroid σ : ι → Fin 3 → ℝ) (Uhat : ι → ℝ)
    (c₀ : ℝ) (c : Fin 3 → ℝ)
    (haff : ∀ j, Uhat j = c₀ + ∑ d : Fin 3, c d * centroid j d)
    (hslp : ∀ r d, σ r d = c d) (i : ι) :
    updateOrig M (QhatOrig M V Uhat) (centroidHatOrig M V centroid) centroid σ i = Uhat i := by
  have h := congr_fun (updateMat_matOrig_eq_updateOrig M V centroid σ Uhat) i
  rw [← h]
  refine updateMat_linearity_preserving (matOrig M) V centroid σ Uhat c₀ c
    (matOrig_col_sum hself) ?_ haff hslp i
  intro r
  rw [VhatMat_matOrig_eq]
  exact ne_of_gt (VhatOrig_pos hself hV r)

/-- Linearity preservation for the weighted 3D SRD algorithm. -/
theorem updateWght_linearity_preserving {vTarget : ℝ} {M : ι → Finset ι} (hself : ∀ i, i ∈ M i)
    {V : ι → ℝ} (hV : ∀ i, 0 < V i) (hvol : ∀ i, vTarget ≤ ∑ j ∈ M i, V j)
    (centroid σ : ι → Fin 3 → ℝ) (Uhat : ι → ℝ) (c₀ : ℝ) (c : Fin 3 → ℝ)
    (haff : ∀ j, Uhat j = c₀ + ∑ d : Fin 3, c d * centroid j d)
    (hslp : ∀ r d, σ r d = c d) (i : ι) :
    updateWght vTarget M V (QhatWght vTarget M V Uhat)
      (centroidHatWght vTarget M V centroid) centroid σ i = Uhat i := by
  have h := congr_fun
    (updateMat_matWght_eq_updateWght vTarget M V _ _ centroid σ Uhat rfl rfl) i
  rw [← h]
  refine updateMat_linearity_preserving (matWght vTarget M V) V centroid σ Uhat c₀ c
    (matWght_col_sum vTarget M V) ?_ haff hslp i
  intro r
  rw [VhatMat_matWght_eq]
  exact ne_of_gt (VhatWght_pos hself hV hvol r)

end EquivalenceAndDiagonal

end Papers.arxiv_2112_12360
