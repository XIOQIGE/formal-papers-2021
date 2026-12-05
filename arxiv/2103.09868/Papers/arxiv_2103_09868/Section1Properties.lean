module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakytzhan Kurmanbek, Yogi Erlangga, and
   Yerlan Amanbek, "Inverse properties of a class of seven-diagonal (near) Toeplitz matrices",
   arXiv:2103.09868 (v1), https://arxiv.org/abs/2103.09868. Original paper copyright (c) 2021
   Bakytzhan Kurmanbek, Yogi Erlangga, and Yerlan Amanbek, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5, see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   licensors is implied. See README.md.
-/

public import Papers.arxiv_2103_09868.Defs

/-!
# Section 1 Structural Properties, Induced `ℓ_p` Norm Bridges, and Component Matrices

Matrix norm infrastructure, Section 1 structural properties, nonlinear beam fixed-point iteration,
and component matrix properties for Kurmanbek, Erlangga, and Amanbek (*"Inverse properties of a
class of seven-diagonal (near) Toeplitz matrices"*, `arXiv:2103.09868v1`):

1. **Centrosymmetric helpers**: nonsingular-inverse closure (`isCentrosymmetric_inv`) via
   `Matrix.isCentrosymmetric_inv` and row/column/absolute-row-sum order-reversal invariance
   (`isCentrosymmetric_sum_row_rev`, `isCentrosymmetric_sum_col_rev`,
   `isCentrosymmetric_sum_abs_row_rev`).
2. **Induced `ℓ_p` operator-norm bridges and `p = 0` ratio**: row-sum characterization at `p = ⊤`
   (`lpOpNorm_top_le_iff`), symmetric `1`-norm / `∞`-norm coincidence
   (`isSymm_lpOpNorm_one_eq_top`), Schur Cauchy–Schwarz bound (`isSymm_lpOpNorm_two_le_top`),
   uniform symmetric reduction (`isSymm_lpOpNorm_le_of_rowSum_le`), and the `p = 0` Hamming-support
   ratio `l0SupportRatio` with `l0SupportRatio_le_card` and
   `l0SupportRatio_eq_card_of_forall_ne_zero`.
3. **Seven-diagonal structural properties**: symmetry, centrosymmetry, `(3, 3)`-bandedness
   (`sevenDiagMat_isBanded`), Toeplitz property (`toeplitzSevenDiagMat_isToeplitz`), and failure
   of weak row diagonal dominance (`n ≥ 7`) and the M-matrix property (`n ≥ 3`).
4. **Nonlinear beam fixed-point iteration**: `beamFixedPointStep`, `beamFixedPointStepLp`, Banach
   contraction (`beamFixedPointStepLp_contractingWith`), and existence/uniqueness/geometric
   convergence (`beamFixedPointStep_existsUnique_convergence`,
   `beamFixedPointStep_convergence_of_mem`).
5. **Component matrix properties**: symmetry, centrosymmetry, Toeplitz structure, and bandedness
   for `tridiagCMat`, `pentadiagBMat`, and `pentadiagBTildeMat`; rank-two corner-perturbation
   decomposition and quadratic form of `pentadiagBTildeMat`; reversal symmetries of `cornerUMat`
   and `cornerVMat`; and centrosymmetry/symmetry identities for `prodDMat`, `prodDTildeMat`,
   `capMMat`, and `capMTildeMat`.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2103.09868».SevenDiagToeplitz`:

- `isCentrosymmetric_inv`, `isCentrosymmetric_sum_row_rev`, `isCentrosymmetric_sum_col_rev`,
  `isCentrosymmetric_sum_abs_row_rev`.
- `lpOpNorm_top_le_iff`, `isSymm_lpOpNorm_one_eq_top`, `isSymm_lpOpNorm_two_le_top`,
  `isSymm_lpOpNorm_le_of_rowSum_le`, `l0SupportRatio`, `l0SupportRatio_def`,
  `l0SupportRatio_le_card`, `l0SupportRatio_eq_card_of_forall_ne_zero`.
- `sevenDiagMat_isSymm`, `toeplitzSevenDiagMat_isSymm`, `nearToeplitzSevenDiagMat_isSymm`,
  `sevenDiagMat_isCentrosymmetric`, `toeplitzSevenDiagMat_isCentrosymmetric`,
  `nearToeplitzSevenDiagMat_isCentrosymmetric`, `sevenDiagMat_isBanded`,
  `toeplitzSevenDiagMat_isToeplitz`, `not_isRowDiagDominant_sevenDiagMat`,
  `not_isMMatrix_sevenDiagMat`.
- `beamFixedPointStep`, `beamFixedPointStep_def`, `beamFixedPointStep_apply`,
  `isFixedPt_beamFixedPointStep_iff`, `mulVec_iterate_succ_beamFixedPointStep`,
  `beamFixedPointStepLp`, `beamFixedPointStepLp_def`, `beamFixedPointStepLp_apply`,
  `beamFixedPointStepLp_contractingWith`, `beamFixedPointStep_existsUnique_convergence`,
  `beamFixedPointStep_convergence_of_mem`.
- `tridiagCMat_isSymm`, `tridiagCMat_isCentrosymmetric`, `tridiagCMat_isToeplitz`,
  `tridiagCMat_isBanded`, `pentadiagBMat_isSymm`, `pentadiagBMat_isCentrosymmetric`,
  `pentadiagBMat_isToeplitz`, `pentadiagBMat_isBanded`, `pentadiagBTildeMat_isSymm`,
  `pentadiagBTildeMat_isCentrosymmetric`, `pentadiagBTildeMat_isBanded`,
  `pentadiagBTildeMat_eq_add_single`, `dotProduct_pentadiagBTildeMat_mulVec`,
  `cornerUMat_rev`, `cornerUMat_rev_one`, `cornerUMat_rev_zero`,
  `cornerVMat_rev`, `cornerVMat_rev_one`, `cornerVMat_rev_zero`,
  `prodDMat_isCentrosymmetric`, `prodDMat_inv_isCentrosymmetric`,
  `prodDTildeMat_isCentrosymmetric`, `prodDTildeMat_inv_isCentrosymmetric`,
  `capMMat_isCentrosymmetric`, `capMMat_one_one`, `capMMat_one_zero`, `capMMat_isSymm`,
  `capMTildeMat_isCentrosymmetric`, `capMTildeMat_one_one`, `capMTildeMat_one_zero`,
  `capMTildeMat_isSymm`.

## Source correspondence

Corresponds to `seven_diag_man.tex` (`arXiv:2103.09868v1`),
Section 1 (`\label{form:An}`, line 165, `\label{eq5}`, `\label{eq:fixedpoint}`),
Section 2 (`\label{matCn}`), Section 3 (`\label{banded}`), and
Section 4 (`\label{sec:Toeplitznear}`).

## Formalization notes

None in this module; see `Papers/arxiv-2103.09868/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2103_09868.SevenDiagToeplitz

open Filter
open scoped ENNReal Matrix NNReal Real Topology

/-! ### 1. Centrosymmetric matrix inverse and row/column reversal lemmas -/

section CentrosymmetricAlgebra

variable {n : ℕ}

/-- The nonsingular inverse `M⁻¹` of a centrosymmetric matrix over a commutative ring is
centrosymmetric. -/
theorem isCentrosymmetric_inv {R : Type*} [CommRing R] {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsCentrosymmetric) : M⁻¹.IsCentrosymmetric :=
  Matrix.isCentrosymmetric_inv hM

/-- For a centrosymmetric matrix `M`, the `i.rev`-th row sum equals the `i`-th row sum. -/
theorem isCentrosymmetric_sum_row_rev {R : Type*} [AddCommMonoid R] {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsCentrosymmetric) (i : Fin n) :
    (∑ j : Fin n, M i.rev j) = ∑ j : Fin n, M i j := by
  rw [← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun j _ ↦ (hM.apply i j).symm

/-- For a centrosymmetric matrix `M`, the `j.rev`-th column sum equals the `j`-th column sum. -/
theorem isCentrosymmetric_sum_col_rev {R : Type*} [AddCommMonoid R] {M : Matrix (Fin n) (Fin n) R}
    (hM : M.IsCentrosymmetric) (j : Fin n) :
    (∑ i : Fin n, M i j.rev) = ∑ i : Fin n, M i j := by
  rw [← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun i _ ↦ (hM.apply i j).symm

/-- For a real centrosymmetric matrix `M`, the `ℓ₁` norm of row `i.rev` equals that of row `i`. -/
theorem isCentrosymmetric_sum_abs_row_rev {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsCentrosymmetric) (i : Fin n) :
    (∑ j : Fin n, |M i.rev j|) = ∑ j : Fin n, |M i j| := by
  rw [← Equiv.sum_comp Fin.revPerm]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg abs (hM.apply i j).symm

end CentrosymmetricAlgebra

/-! ### 2. Induced matrix `p`-norm bridges and `p = 0` Hamming-support ratio -/

section LpOpNorm

/-- For `0 ≤ B`, `Matrix.lpOpNorm ⊤ A ≤ B` holds iff every absolute row sum of `A` is at most
`B`. -/
theorem lpOpNorm_top_le_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {B : ℝ} (hB : 0 ≤ B) :
    Matrix.lpOpNorm ⊤ A ≤ B ↔ ∀ i, ∑ j, |A i j| ≤ B := by
  rw [Matrix.lpOpNorm_top_eq_linftyOpNorm]
  rcases isEmpty_or_nonempty m with hEmpty | hne
  · rw [Matrix.linftyOpNorm_def]
    simp [hB]
  · rw [Matrix.linftyOpNorm_eq_sup'_rowSum, Finset.sup'_le_iff]
    simp

/-- For a symmetric matrix `A : Matrix n n ℝ`, the `1`-norm and `∞`-norm coincide. -/
theorem isSymm_lpOpNorm_one_eq_top {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) : Matrix.lpOpNorm 1 A = Matrix.lpOpNorm ⊤ A := by
  rw [Matrix.lpOpNorm_one_eq_l1OpNorm, Matrix.l1OpNorm_def, hA.eq,
    Matrix.lpOpNorm_top_eq_linftyOpNorm]

/-- **Symmetric Schur bound**: for a symmetric matrix `A : Matrix n n ℝ`,
`Matrix.lpOpNorm 2 A ≤ Matrix.lpOpNorm ⊤ A`. -/
theorem isSymm_lpOpNorm_two_le_top {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) : Matrix.lpOpNorm 2 A ≤ Matrix.lpOpNorm ⊤ A := by
  set M : ℝ := Matrix.lpOpNorm ⊤ A
  have hM_nonneg : 0 ≤ M := Matrix.lpOpNorm_nonneg ⊤ A
  have hrow : ∀ i : n, ∑ j : n, |A i j| ≤ M := (lpOpNorm_top_le_iff hM_nonneg).mp le_rfl
  rw [Matrix.lpOpNorm_def]
  refine (Matrix.toPiLpCLM 2 A).opNorm_le_bound hM_nonneg fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nonneg (norm_nonneg x))).mp ?_
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Matrix.toPiLpCLM_apply]
  simp only [Real.norm_eq_abs, sq_abs, Matrix.mulVec, dotProduct]
  have hrow_cs : ∀ i : n, (∑ j : n, A i j * x j) ^ 2 ≤ M * ∑ j : n, |A i j| * (x j) ^ 2 := by
    intro i
    have habs : |∑ j : n, A i j * x j| ≤ ∑ j : n, √(|A i j|) * (√(|A i j|) * |x j|) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg (A i j))]
    have hsq1 : (∑ j : n, A i j * x j) ^ 2 ≤
        (∑ j : n, √(|A i j|) * (√(|A i j|) * |x j|)) ^ 2 := by
      rw [← sq_abs (∑ j : n, A i j * x j)]
      exact (sq_le_sq₀ (abs_nonneg _) (Finset.sum_nonneg fun j _ ↦ by positivity)).mpr habs
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun j : n ↦ √(|A i j|)) (fun j : n ↦ √(|A i j|) * |x j|)
    have hsimp1 : (∑ j : n, (√(|A i j|)) ^ 2) = ∑ j : n, |A i j| :=
      Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg (A i j))
    have hsimp2 : (∑ j : n, (√(|A i j|) * |x j|) ^ 2) = ∑ j : n, |A i j| * (x j) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (abs_nonneg (A i j)), sq_abs]
    rw [hsimp1, hsimp2] at hcs
    exact (hsq1.trans hcs).trans
      (mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun j _ ↦ by positivity))
  calc
    ∑ i : n, (∑ j : n, A i j * x j) ^ 2 ≤ ∑ i : n, M * ∑ j : n, |A i j| * (x j) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hrow_cs i
    _ = M * ∑ j : n, (∑ i : n, |A j i|) * (x j) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hA.apply i j]
    _ ≤ M * ∑ j : n, M * (x j) ^ 2 := by gcongr with j; exact hrow j
    _ = M ^ 2 * ∑ j : n, (x j) ^ 2 := by rw [← Finset.mul_sum, sq, mul_assoc]

/-- For a symmetric matrix `A : Matrix n n ℝ`, any nonnegative upper bound `B` on all absolute row
sums simultaneously bounds `Matrix.lpOpNorm p A` for every `p ∈ {1, 2, ⊤}`. -/
theorem isSymm_lpOpNorm_le_of_rowSum_le {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) {B : ℝ} (hB : 0 ≤ B) (hrow : ∀ i, ∑ j, |A i j| ≤ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ∈ ({1, 2, ⊤} : Set ℝ≥0∞)) : Matrix.lpOpNorm p A ≤ B := by
  have htop : Matrix.lpOpNorm ⊤ A ≤ B := (lpOpNorm_top_le_iff hB).mpr hrow
  rcases hp with rfl | rfl | rfl
  · exact (isSymm_lpOpNorm_one_eq_top hA).trans_le htop
  · exact le_trans (isSymm_lpOpNorm_two_le_top hA) htop
  · exact htop

/-- The `p = 0` Hamming-support ratio `sup_{x ≠ 0} ‖A x‖_0 / ‖x‖_0` on `Matrix m n ℝ`, where
vectors carry the `PiLp 0` support-cardinality norm. -/
@[expose] noncomputable def l0SupportRatio {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ℝ :=
  sSup ((fun x : n → ℝ ↦ ‖WithLp.toLp 0 (A *ᵥ x)‖ / ‖WithLp.toLp 0 x‖) '' {x | x ≠ 0})

/-- Definitional expansion of `l0SupportRatio`. -/
theorem l0SupportRatio_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    l0SupportRatio A =
      sSup ((fun x : n → ℝ ↦ ‖WithLp.toLp 0 (A *ᵥ x)‖ / ‖WithLp.toLp 0 x‖) '' {x | x ≠ 0}) :=
  rfl

private lemma ratio_toLp_zero_le_card {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ)
    {x : n → ℝ} (hx : x ≠ 0) :
    ‖WithLp.toLp 0 (A *ᵥ x)‖ / ‖WithLp.toLp 0 x‖ ≤ Fintype.card m := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
  have hj₀' : x j₀ ≠ 0 := hj₀
  have hden_ge : (1 : ℝ) ≤ ‖WithLp.toLp 0 x‖ := by
    rw [PiLp.norm_eq_card]
    have hmem : j₀ ∈ {j : n | ‖x j‖ ≠ 0}.toFinite.toFinset := by simpa using hj₀'
    exact_mod_cast Finset.card_pos.mpr ⟨j₀, hmem⟩
  have hnum_le : ‖WithLp.toLp 0 (A *ᵥ x)‖ ≤ Fintype.card m := by
    rw [PiLp.norm_eq_card]; exact_mod_cast Finset.card_le_univ _
  calc
    ‖WithLp.toLp 0 (A *ᵥ x)‖ / ‖WithLp.toLp 0 x‖ ≤ (Fintype.card m : ℝ) / 1 :=
      div_le_div₀ (Nat.cast_nonneg _) hnum_le zero_lt_one hden_ge
    _ = Fintype.card m := div_one _

/-- The `p = 0` Hamming-support ratio `l0SupportRatio A` is at most `Fintype.card m`. -/
theorem l0SupportRatio_le_card {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    l0SupportRatio A ≤ Fintype.card m := by
  rw [l0SupportRatio_def]
  let S : Set ℝ := (fun x : n → ℝ ↦ ‖WithLp.toLp 0 (A *ᵥ x)‖ / ‖WithLp.toLp 0 x‖) '' {x | x ≠ 0}
  rcases S.eq_empty_or_nonempty with hE | hne
  · change sSup S ≤ _; rw [hE, Real.sSup_empty]; exact Nat.cast_nonneg _
  · refine csSup_le hne ?_; rintro _ ⟨x, hx, rfl⟩; exact ratio_toLp_zero_le_card A hx

/-- If `n` is nonempty and every entry of `A : Matrix m n ℝ` is nonzero, then
`l0SupportRatio A = Fintype.card m`. -/
theorem l0SupportRatio_eq_card_of_forall_ne_zero {m n : Type*} [Fintype m] [Fintype n] [Nonempty n]
    {A : Matrix m n ℝ} (hA : ∀ i j, A i j ≠ 0) :
    l0SupportRatio A = Fintype.card m := by
  classical
  apply le_antisymm (l0SupportRatio_le_card A)
  obtain ⟨j₀⟩ := ‹Nonempty n›
  let x₀ : n → ℝ := Pi.single j₀ 1
  have hx₀ : x₀ ≠ 0 := fun h ↦ by simpa [x₀] using congr_fun h j₀
  have hden : ‖WithLp.toLp 0 x₀‖ = 1 := by
    rw [PiLp.norm_eq_card]
    have hset : {j : n | ‖(WithLp.toLp 0 x₀) j‖ ≠ 0}.toFinite.toFinset = {j₀} := by
      ext j; by_cases h : j = j₀ <;> simp [x₀, h]
    rw [hset, Finset.card_singleton, Nat.cast_one]
  have hnum : ‖WithLp.toLp 0 (A *ᵥ x₀)‖ = Fintype.card m := by
    rw [PiLp.norm_eq_card]
    have hmv : A *ᵥ x₀ = A.col j₀ := Matrix.mulVec_single_one A j₀
    have hset : {i : m | ‖(WithLp.toLp 0 (A *ᵥ x₀)) i‖ ≠ 0}.toFinite.toFinset = Finset.univ := by
      ext i
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_univ, iff_true]
      rw [hmv, Matrix.col_apply]
      exact norm_ne_zero_iff.mpr (hA i j₀)
    rw [hset, Finset.card_univ]
  rw [l0SupportRatio_def]
  have hbdd :
      BddAbove ((fun x : n → ℝ ↦ ‖WithLp.toLp 0 (A *ᵥ x)‖ / ‖WithLp.toLp 0 x‖) '' {x | x ≠ 0}) :=
    ⟨Fintype.card m, by rintro _ ⟨x, hx, rfl⟩; exact ratio_toLp_zero_le_card A hx⟩
  refine le_trans ?_ (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  dsimp only; rw [hnum, hden, div_one]

end LpOpNorm

/-! ### 3. Seven-diagonal structural properties -/

section SevenDiagonalProperties

private lemma natAbs_sub_rev_fin {n : ℕ} (i j : Fin n) :
    ((i.rev : ℤ) - (j.rev : ℤ)).natAbs = ((i : ℤ) - (j : ℤ)).natAbs := by
  have hi := Fin.val_rev i; have hj := Fin.val_rev j
  have hi_lt := i.isLt; have hj_lt := j.isLt
  omega

/-- Every `sevenDiagMat n a₀ a₁` is symmetric. -/
theorem sevenDiagMat_isSymm (n : ℕ) (a₀ a₁ : ℝ) : (sevenDiagMat n a₀ a₁).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sevenDiagMat_apply]
  have hdist : ((j : ℤ) - (i : ℤ)).natAbs = ((i : ℤ) - (j : ℤ)).natAbs := by omega
  rw [hdist]
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [hij, Ne.symm hij, ↓reduceIte]
    congr 1
    exact ite_congr (propext (by tauto)) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Every `toeplitzSevenDiagMat n` is symmetric. -/
theorem toeplitzSevenDiagMat_isSymm (n : ℕ) : (toeplitzSevenDiagMat n).IsSymm :=
  sevenDiagMat_isSymm n 56 (-39)

/-- Every `nearToeplitzSevenDiagMat n` is symmetric. -/
theorem nearToeplitzSevenDiagMat_isSymm (n : ℕ) : (nearToeplitzSevenDiagMat n).IsSymm :=
  sevenDiagMat_isSymm n 68 (-40)

/-- Every `sevenDiagMat n a₀ a₁` is centrosymmetric. -/
theorem sevenDiagMat_isCentrosymmetric (n : ℕ) (a₀ a₁ : ℝ) :
    (sevenDiagMat n a₀ a₁).IsCentrosymmetric := by
  intro i j
  simp only [sevenDiagMat_apply, Fin.rev_inj, natAbs_sub_rev_fin]
  have hi := Fin.val_rev i; have hj := Fin.val_rev j
  have hi_lt := i.isLt; have hj_lt := j.isLt
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · simp only [hij, ↓reduceIte]; congr 1
    exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Every `toeplitzSevenDiagMat n` is centrosymmetric. -/
theorem toeplitzSevenDiagMat_isCentrosymmetric (n : ℕ) :
    (toeplitzSevenDiagMat n).IsCentrosymmetric :=
  sevenDiagMat_isCentrosymmetric n 56 (-39)

/-- Every `nearToeplitzSevenDiagMat n` is centrosymmetric. -/
theorem nearToeplitzSevenDiagMat_isCentrosymmetric (n : ℕ) :
    (nearToeplitzSevenDiagMat n).IsCentrosymmetric :=
  sevenDiagMat_isCentrosymmetric n 68 (-40)

/-- Every `sevenDiagMat n a₀ a₁` is `(3, 3)`-banded. -/
theorem sevenDiagMat_isBanded (n : ℕ) (a₀ a₁ : ℝ) :
    (sevenDiagMat n a₀ a₁).IsBanded 3 3 := by
  intro i j hgt
  have hgt' : 3 < ((i : ℤ) - (j : ℤ)).natAbs := by omega
  have hne : i ≠ j := fun h ↦ by subst h; simp at hgt'
  rw [sevenDiagMat_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega,
    ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Every `toeplitzSevenDiagMat n` is Toeplitz. -/
theorem toeplitzSevenDiagMat_isToeplitz (n : ℕ) : (toeplitzSevenDiagMat n).IsToeplitz := by
  intro i₁ j₁ i₂ j₂ h
  simp only [toeplitzSevenDiagMat_apply]
  have habs : ((i₁ : ℤ) - (j₁ : ℤ)).natAbs = ((i₂ : ℤ) - (j₂ : ℤ)).natAbs := by omega
  rw [habs]

/-- For `7 ≤ n` and any corner parameters `a₀, a₁ : ℝ`, `sevenDiagMat n a₀ a₁` is not weakly row
diagonally dominant. -/
theorem not_isRowDiagDominant_sevenDiagMat {n : ℕ} (hn : 7 ≤ n) (a₀ a₁ : ℝ) :
    ¬ (sevenDiagMat n a₀ a₁).IsRowDiagDominant := by
  intro hdom
  let i : Fin n := ⟨3, by omega⟩
  let j₁ : Fin n := ⟨2, by omega⟩
  let j₂ : Fin n := ⟨4, by omega⟩
  have hi := hdom i
  have hdiag : ‖sevenDiagMat n a₀ a₁ i i‖ = 56 := by
    have hii : sevenDiagMat n a₀ a₁ i i = 56 := by simp [sevenDiagMat_apply, i]; omega
    rw [hii, Real.norm_eq_abs]; norm_num
  have hij₁_ne : i ≠ j₁ := fun h ↦ by simpa [i, j₁] using congrArg Fin.val h
  have hij₂_ne : i ≠ j₂ := fun h ↦ by simpa [i, j₂] using congrArg Fin.val h
  have hj₁ : ‖sevenDiagMat n a₀ a₁ i j₁‖ = 39 := by
    have hij₁ : sevenDiagMat n a₀ a₁ i j₁ = -39 := by
      simp [sevenDiagMat_apply, hij₁_ne, i, j₁]; omega
    rw [hij₁, Real.norm_eq_abs]; norm_num
  have hj₂ : ‖sevenDiagMat n a₀ a₁ i j₂‖ = 39 := by
    have hij₂ : sevenDiagMat n a₀ a₁ i j₂ = -39 := by
      simp [sevenDiagMat_apply, hij₂_ne, i, j₂]; omega
    rw [hij₂, Real.norm_eq_abs]; norm_num
  have hsub : ({j₁, j₂} : Finset (Fin n)) ⊆ Finset.univ.erase i := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ k⟩
    rcases hk with rfl | rfl <;> intro h <;> simpa [i, j₁, j₂] using congrArg Fin.val h
  have hj₁₂_ne : j₁ ≠ j₂ := fun h ↦ by simpa [j₁, j₂] using congrArg Fin.val h
  have hlow : 78 ≤ (sevenDiagMat n a₀ a₁).offDiagRowSum i := by
    rw [Matrix.offDiagRowSum_def]
    calc
      (78 : ℝ) = ‖sevenDiagMat n a₀ a₁ i j₁‖ + ‖sevenDiagMat n a₀ a₁ i j₂‖ := by
        rw [hj₁, hj₂]; norm_num
      _ = ∑ k ∈ ({j₁, j₂} : Finset (Fin n)), ‖sevenDiagMat n a₀ a₁ i k‖ := by
        rw [Finset.sum_pair hj₁₂_ne]
      _ ≤ ∑ k ∈ Finset.univ.erase i, ‖sevenDiagMat n a₀ a₁ i k‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
  linarith

/-- For `3 ≤ n` and any corner parameters `a₀, a₁ : ℝ`, `sevenDiagMat n a₀ a₁` is not an M-matrix
because its second superdiagonal has positive entry `12`. -/
theorem not_isMMatrix_sevenDiagMat {n : ℕ} (hn : 3 ≤ n) (a₀ a₁ : ℝ) :
    ¬ (sevenDiagMat n a₀ a₁).IsMMatrix := by
  intro hM
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨2, by omega⟩
  have hij : i ≠ j := fun h ↦ by simpa [i, j] using congrArg Fin.val h
  have hnonpos : sevenDiagMat n a₀ a₁ i j ≤ 0 := hM.isZMatrix.offDiag_nonpos hij
  have hval : sevenDiagMat n a₀ a₁ i j = 12 := by simp [sevenDiagMat_apply, hij, i, j]
  linarith

end SevenDiagonalProperties

/-! ### 4. Nonlinear beam fixed-point iteration and `PiLp` convergence -/

section FixedPointIteration

/-- One step `u ↦ A⁻¹ *ᵥ ((h ^ 4 * C_EI) • f u)` of the finite-difference fixed-point iteration
associated with the nonlinear fourth-order beam system `A u = h ^ 4 C_EI f(u)`. -/
@[expose] noncomputable def beamFixedPointStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h C_EI : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (u : Fin n → ℝ) : Fin n → ℝ :=
  A⁻¹ *ᵥ ((h ^ 4 * C_EI) • f u)

/-- Definitional expansion of `beamFixedPointStep`. -/
theorem beamFixedPointStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h C_EI : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) :
    beamFixedPointStep A h C_EI f = fun u ↦ A⁻¹ *ᵥ ((h ^ 4 * C_EI) • f u) := rfl

/-- Evaluation of `beamFixedPointStep` at `u : Fin n → ℝ`. -/
@[simp, grind =] theorem beamFixedPointStep_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h C_EI : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (u : Fin n → ℝ) :
    beamFixedPointStep A h C_EI f u = A⁻¹ *ᵥ ((h ^ 4 * C_EI) • f u) := rfl

/-- When `A` is invertible (`IsUnit A`), fixed points of `beamFixedPointStep A h C_EI f` are
precisely the solutions of `A *ᵥ u = (h ^ 4 * C_EI) • f u`. -/
theorem isFixedPt_beamFixedPointStep_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (h C_EI : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (u : Fin n → ℝ) :
    Function.IsFixedPt (beamFixedPointStep A h C_EI f) u ↔
      A *ᵥ u = (h ^ 4 * C_EI) • f u := by
  have hdet : IsUnit A.det := (A.isUnit_iff_isUnit_det).mp hA
  constructor
  · intro hfix
    conv_lhs => rw [← hfix.eq]
    rw [beamFixedPointStep_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet,
      Matrix.one_mulVec]
  · intro hsol
    rw [Function.IsFixedPt, beamFixedPointStep_apply, ← hsol, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]

/-- When `IsUnit A`, the iterates `u^[ℓ + 1]` of `beamFixedPointStep` satisfy the linear iteration
equation `A *ᵥ u^[ℓ + 1] = (h ^ 4 * C_EI) • f u^[ℓ]`. -/
theorem mulVec_iterate_succ_beamFixedPointStep {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (h C_EI : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (u₀ : Fin n → ℝ) (ℓ : ℕ) :
    A *ᵥ ((beamFixedPointStep A h C_EI f)^[ℓ + 1] u₀) =
      (h ^ 4 * C_EI) • f ((beamFixedPointStep A h C_EI f)^[ℓ] u₀) := by
  have hdet : IsUnit A.det := (A.isUnit_iff_isUnit_det).mp hA
  rw [Function.iterate_succ_apply', beamFixedPointStep_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

/-- The fixed-point map `beamFixedPointStep` transported to `PiLp p (fun _ : Fin n ↦ ℝ)`. -/
@[expose] noncomputable def beamFixedPointStepLp (p : ℝ≥0∞) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h C_EI : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (u : PiLp p (fun _ : Fin n ↦ ℝ)) : PiLp p (fun _ : Fin n ↦ ℝ) :=
  WithLp.toLp p (beamFixedPointStep A h C_EI f u.ofLp)

/-- Definitional expansion of `beamFixedPointStepLp`. -/
theorem beamFixedPointStepLp_def (p : ℝ≥0∞) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h C_EI : ℝ)
    (f : (Fin n → ℝ) → (Fin n → ℝ)) :
    beamFixedPointStepLp p A h C_EI f =
      fun u ↦ WithLp.toLp p (beamFixedPointStep A h C_EI f u.ofLp) := rfl

/-- Evaluation of `beamFixedPointStepLp`. -/
@[simp, grind =] theorem beamFixedPointStepLp_apply (p : ℝ≥0∞) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (h C_EI : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (u : PiLp p (fun _ : Fin n ↦ ℝ)) :
    beamFixedPointStepLp p A h C_EI f u = WithLp.toLp p (beamFixedPointStep A h C_EI f u.ofLp) :=
  rfl

private lemma beamFixedPointStepLp_iterate {p : ℝ≥0∞} {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h C_EI : ℝ) (f : (Fin n → ℝ) → (Fin n → ℝ)) (u₀ : Fin n → ℝ) (ℓ : ℕ) :
    (beamFixedPointStepLp p A h C_EI f)^[ℓ] (WithLp.toLp p u₀) =
      WithLp.toLp p ((beamFixedPointStep A h C_EI f)^[ℓ] u₀) := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, beamFixedPointStepLp_apply,
      WithLp.ofLp_toLp]

/-- **Contraction of the nonlinear beam fixed-point operator on `PiLp p`**: for `1 ≤ p`, if `f` is
`L`-Lipschitz in `PiLp p` and `|h ^ 4 * C_EI| * L * Matrix.lpOpNorm p A⁻¹ < 1`, then
`beamFixedPointStepLp p A h C_EI f` is a strict contraction with constant
`K = |h ^ 4 * C_EI| * L * Matrix.lpOpNorm p A⁻¹`. -/
theorem beamFixedPointStepLp_contractingWith {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A : Matrix (Fin n) (Fin n) ℝ) (h C_EI : ℝ) {f : (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ≥0}
    (hf : LipschitzWith L (fun u : PiLp p (fun _ : Fin n ↦ ℝ) ↦ WithLp.toLp p (f u.ofLp)))
    (hK : |h ^ 4 * C_EI| * (L : ℝ) * Matrix.lpOpNorm p A⁻¹ < 1) :
    ContractingWith
      ⟨|h ^ 4 * C_EI| * (L : ℝ) * Matrix.lpOpNorm p A⁻¹,
        mul_nonneg (mul_nonneg (abs_nonneg _) L.coe_nonneg) (Matrix.lpOpNorm_nonneg p A⁻¹)⟩
      (beamFixedPointStepLp p A h C_EI f) := by
  let K : ℝ≥0 := ⟨|h ^ 4 * C_EI| * (L : ℝ) * Matrix.lpOpNorm p A⁻¹,
    mul_nonneg (mul_nonneg (abs_nonneg _) L.coe_nonneg) (Matrix.lpOpNorm_nonneg p A⁻¹)⟩
  have hK_lt : K < 1 := by exact_mod_cast hK
  refine ⟨hK_lt, lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, beamFixedPointStepLp_apply, beamFixedPointStepLp_apply,
    ← WithLp.toLp_sub, beamFixedPointStep_apply, beamFixedPointStep_apply,
    ← Matrix.mulVec_sub, ← smul_sub]
  calc
    ‖WithLp.toLp p (A⁻¹ *ᵥ ((h ^ 4 * C_EI) • (f u.ofLp - f v.ofLp)))‖ ≤
        Matrix.lpOpNorm p A⁻¹ * ‖WithLp.toLp p ((h ^ 4 * C_EI) • (f u.ofLp - f v.ofLp))‖ :=
      Matrix.norm_toLp_mulVec_le p A⁻¹ _
    _ = Matrix.lpOpNorm p A⁻¹ * (|h ^ 4 * C_EI| * ‖WithLp.toLp p (f u.ofLp - f v.ofLp)‖) := by
      rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ Matrix.lpOpNorm p A⁻¹ * (|h ^ 4 * C_EI| * ((L : ℝ) * ‖u - v‖)) := by
      gcongr
      · exact Matrix.lpOpNorm_nonneg p A⁻¹
      · simpa only [dist_eq_norm, ← WithLp.toLp_sub] using hf.dist_le_mul u v
    _ = (K : ℝ) * ‖u - v‖ := by
      change _ = (|h ^ 4 * C_EI| * (L : ℝ) * Matrix.lpOpNorm p A⁻¹) * ‖u - v‖
      ring

/-- **Existence, uniqueness, and convergence of the nonlinear beam fixed-point iteration**: if
`1 ≤ p`, `IsUnit A`, `f` is `L`-Lipschitz in `PiLp p`, and
`|h ^ 4 * C_EI| * L * Matrix.lpOpNorm p A⁻¹ < 1`, then `A *ᵥ u = (h ^ 4 * C_EI) • f u` admits a
unique solution `u_star : Fin n → ℝ`, and for every initial guess `u₀` the iterates converge to
`u_star` with geometric `PiLp p` error decay. -/
theorem beamFixedPointStep_existsUnique_convergence {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) (h C_EI : ℝ)
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v : Fin n → ℝ, ‖WithLp.toLp p (f u - f v)‖ ≤ L * ‖WithLp.toLp p (u - v)‖)
    (hK : |h ^ 4 * C_EI| * L * Matrix.lpOpNorm p A⁻¹ < 1) :
    ∃! u_star : Fin n → ℝ,
      A *ᵥ u_star = (h ^ 4 * C_EI) • f u_star ∧
      ∀ u₀ : Fin n → ℝ,
        Tendsto (fun ℓ ↦ (beamFixedPointStep A h C_EI f)^[ℓ] u₀) atTop (𝓝 u_star) ∧
        ∀ ℓ : ℕ,
          ‖WithLp.toLp p ((beamFixedPointStep A h C_EI f)^[ℓ] u₀ - u_star)‖ ≤
            ‖WithLp.toLp p (u₀ - beamFixedPointStep A h C_EI f u₀)‖ *
              (|h ^ 4 * C_EI| * L * Matrix.lpOpNorm p A⁻¹) ^ ℓ /
                (1 - |h ^ 4 * C_EI| * L * Matrix.lpOpNorm p A⁻¹) := by
  let Lnn : ℝ≥0 := ⟨L, hL⟩
  have hf_lip : LipschitzWith Lnn
      (fun u : PiLp p (fun _ : Fin n ↦ ℝ) ↦ WithLp.toLp p (f u.ofLp)) :=
    lipschitzWith_iff_dist_le_mul.mpr fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← WithLp.toLp_sub]
      exact hf u.ofLp v.ofLp
  have hcontr := beamFixedPointStepLp_contractingWith A h C_EI hf_lip hK
  let y_star : PiLp p (fun _ : Fin n ↦ ℝ) :=
    ContractingWith.fixedPoint (beamFixedPointStepLp p A h C_EI f) hcontr
  let u_star : Fin n → ℝ := y_star.ofLp
  have hfix_y : Function.IsFixedPt (beamFixedPointStepLp p A h C_EI f) y_star :=
    hcontr.fixedPoint_isFixedPt
  have hfix_u : Function.IsFixedPt (beamFixedPointStep A h C_EI f) u_star := by
    rw [Function.IsFixedPt]
    exact congrArg WithLp.ofLp hfix_y.eq
  have hsol_u : A *ᵥ u_star = (h ^ 4 * C_EI) • f u_star :=
    (isFixedPt_beamFixedPointStep_iff hA h C_EI f u_star).mp hfix_u
  refine ⟨u_star, ⟨hsol_u, fun u₀ ↦ ⟨?_, fun ℓ ↦ ?_⟩⟩, fun v ⟨hv_sol, _⟩ ↦ ?_⟩
  · have htend := hcontr.tendsto_iterate_fixedPoint (WithLp.toLp p u₀)
    have hcont : Continuous (WithLp.ofLp : PiLp p (fun _ : Fin n ↦ ℝ) → (Fin n → ℝ)) :=
      (PiLp.continuousLinearEquiv p ℝ (fun _ : Fin n ↦ ℝ)).continuous
    simpa only [Function.comp_def, beamFixedPointStepLp_iterate, WithLp.ofLp_toLp] using
      (hcont.tendsto y_star).comp htend
  · have hap := hcontr.apriori_dist_iterate_fixedPoint_le (WithLp.toLp p u₀) ℓ
    rw [beamFixedPointStepLp_iterate, dist_eq_norm, dist_eq_norm, beamFixedPointStepLp_apply,
      WithLp.ofLp_toLp] at hap
    exact hap
  · have hv_fix : Function.IsFixedPt (beamFixedPointStep A h C_EI f) v :=
      (isFixedPt_beamFixedPointStep_iff hA h C_EI f v).mpr hv_sol
    have hv_lp : Function.IsFixedPt (beamFixedPointStepLp p A h C_EI f) (WithLp.toLp p v) := by
      rw [Function.IsFixedPt, beamFixedPointStepLp_apply, WithLp.ofLp_toLp, hv_fix.eq]
    exact congrArg WithLp.ofLp (hcontr.fixedPoint_unique hv_lp)

/-- Specialization of `beamFixedPointStep_existsUnique_convergence` dropping the explicit
geometric error rate (`1 ≤ p`, in particular `p ∈ {1, 2, ⊤}`). -/
theorem beamFixedPointStep_convergence_of_mem {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (h C_EI : ℝ) {f : (Fin n → ℝ) → (Fin n → ℝ)} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v : Fin n → ℝ, ‖WithLp.toLp p (f u - f v)‖ ≤ L * ‖WithLp.toLp p (u - v)‖)
    (hK : |h ^ 4 * C_EI| * L * Matrix.lpOpNorm p A⁻¹ < 1) :
    ∃! u_star : Fin n → ℝ,
      A *ᵥ u_star = (h ^ 4 * C_EI) • f u_star ∧
      ∀ u₀ : Fin n → ℝ,
        Tendsto (fun ℓ ↦ (beamFixedPointStep A h C_EI f)^[ℓ] u₀) atTop (𝓝 u_star) := by
  obtain ⟨u_star, ⟨hsol, hconv⟩, _⟩ :=
    beamFixedPointStep_existsUnique_convergence hA h C_EI hL hf hK
  exact ⟨u_star, ⟨hsol, fun u₀ ↦ (hconv u₀).1⟩,
    fun v hv ↦ tendsto_nhds_unique (hv.2 0) (hconv 0).1⟩

end FixedPointIteration

/-! ### 5. Component matrix structural properties -/

section ComponentMatrices

/-- `tridiagCMat n` is symmetric for every `n : ℕ`. -/
theorem tridiagCMat_isSymm (n : ℕ) : (tridiagCMat n).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, tridiagCMat_apply]
  have hdist : ((j : ℤ) - (i : ℤ)).natAbs = ((i : ℤ) - (j : ℤ)).natAbs := by omega
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, hdist]

/-- `tridiagCMat n` is centrosymmetric for every `n : ℕ`. -/
theorem tridiagCMat_isCentrosymmetric (n : ℕ) : (tridiagCMat n).IsCentrosymmetric :=
  fun i j ↦ by simp only [tridiagCMat_apply, Fin.rev_inj, natAbs_sub_rev_fin]

/-- `tridiagCMat n` is Toeplitz for every `n : ℕ`. -/
theorem tridiagCMat_isToeplitz (n : ℕ) : (tridiagCMat n).IsToeplitz := by
  intro i₁ j₁ i₂ j₂ h
  have heq : (i₁ = j₁) ↔ (i₂ = j₂) := by simp only [Fin.ext_iff]; omega
  have habs : ((i₁ : ℤ) - (j₁ : ℤ)).natAbs = ((i₂ : ℤ) - (j₂ : ℤ)).natAbs := by omega
  simp only [tridiagCMat_apply, heq, habs]

/-- `tridiagCMat n` is `(1, 1)`-banded for every `n : ℕ`. -/
theorem tridiagCMat_isBanded (n : ℕ) : (tridiagCMat n).IsBanded 1 1 := by
  intro i j hgt
  have hgt' : 1 < ((i : ℤ) - (j : ℤ)).natAbs := by omega
  have hne : i ≠ j := fun h ↦ by subst h; simp at hgt'
  rw [tridiagCMat_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ite_eq_right_iff.mpr fun h ↦ by omega]

/-- `pentadiagBMat n` is symmetric for every `n : ℕ`. -/
theorem pentadiagBMat_isSymm (n : ℕ) : (pentadiagBMat n).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, pentadiagBMat_apply]
  have hdist : ((j : ℤ) - (i : ℤ)).natAbs = ((i : ℤ) - (j : ℤ)).natAbs := by omega
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, hdist]

/-- `pentadiagBMat n` is centrosymmetric for every `n : ℕ`. -/
theorem pentadiagBMat_isCentrosymmetric (n : ℕ) : (pentadiagBMat n).IsCentrosymmetric :=
  fun i j ↦ by simp only [pentadiagBMat_apply, Fin.rev_inj, natAbs_sub_rev_fin]

/-- `pentadiagBMat n` is Toeplitz for every `n : ℕ`. -/
theorem pentadiagBMat_isToeplitz (n : ℕ) : (pentadiagBMat n).IsToeplitz := by
  intro i₁ j₁ i₂ j₂ h
  have heq : (i₁ = j₁) ↔ (i₂ = j₂) := by simp only [Fin.ext_iff]; omega
  have habs : ((i₁ : ℤ) - (j₁ : ℤ)).natAbs = ((i₂ : ℤ) - (j₂ : ℤ)).natAbs := by omega
  simp only [pentadiagBMat_apply, heq, habs]

/-- `pentadiagBMat n` is `(2, 2)`-banded for every `n : ℕ`. -/
theorem pentadiagBMat_isBanded (n : ℕ) : (pentadiagBMat n).IsBanded 2 2 := by
  intro i j hgt
  have hgt' : 2 < ((i : ℤ) - (j : ℤ)).natAbs := by omega
  have hne : i ≠ j := fun h ↦ by subst h; simp at hgt'
  rw [pentadiagBMat_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- `pentadiagBTildeMat n` is symmetric for every `n : ℕ`. -/
theorem pentadiagBTildeMat_isSymm (n : ℕ) : (pentadiagBTildeMat n).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, pentadiagBTildeMat_apply]
  have hdist : ((j : ℤ) - (i : ℤ)).natAbs = ((i : ℤ) - (j : ℤ)).natAbs := by omega
  by_cases hij : i = j
  · subst hij; rfl
  · simp [hij, Ne.symm hij, hdist]

/-- `pentadiagBTildeMat n` is centrosymmetric for every `n : ℕ`. -/
theorem pentadiagBTildeMat_isCentrosymmetric (n : ℕ) :
    (pentadiagBTildeMat n).IsCentrosymmetric := by
  intro i j
  simp only [pentadiagBTildeMat_apply, Fin.rev_inj, natAbs_sub_rev_fin]
  have hi := Fin.val_rev i; have hi_lt := i.isLt
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    exact ite_congr (propext (by omega)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · simp [hij]

/-- `pentadiagBTildeMat n` is `(2, 2)`-banded for every `n : ℕ`. -/
theorem pentadiagBTildeMat_isBanded (n : ℕ) : (pentadiagBTildeMat n).IsBanded 2 2 := by
  intro i j hgt
  have hgt' : 2 < ((i : ℤ) - (j : ℤ)).natAbs := by omega
  have hne : i ≠ j := fun h ↦ by subst h; simp at hgt'
  rw [pentadiagBTildeMat_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
    ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- For `2 ≤ n`, `pentadiagBTildeMat n` equals `pentadiagBMat n` plus unit corner perturbations
at `(0, 0)` and `(n - 1, n - 1)`. -/
theorem pentadiagBTildeMat_eq_add_single {n : ℕ} (hn : 2 ≤ n) :
    pentadiagBTildeMat n =
      pentadiagBMat n + Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 +
        Matrix.single ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ 1 := by
  ext i j
  have hi_lt := i.isLt
  by_cases hij : i = j
  · subst hij
    dsimp only [Matrix.add_apply, pentadiagBTildeMat_apply, pentadiagBMat_apply,
      Matrix.single_apply]
    simp only [↓reduceIte, and_self, Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | norm_num
  · have hne0 : ¬ (⟨0, by omega⟩ = i ∧ ⟨0, by omega⟩ = j) := fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
    have hnen : ¬ (⟨n - 1, by omega⟩ = i ∧ ⟨n - 1, by omega⟩ = j) :=
      fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)
    simp [Matrix.add_apply, pentadiagBTildeMat_apply, pentadiagBMat_apply, hij, hne0, hnen]

/-- For `2 ≤ n` and any `x : Fin n → ℝ`, the quadratic form of `pentadiagBTildeMat n` equals that
of `pentadiagBMat n` plus `x₀² + x_{n-1}²`. -/
theorem dotProduct_pentadiagBTildeMat_mulVec {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    x ⬝ᵥ (pentadiagBTildeMat n *ᵥ x) =
      x ⬝ᵥ (pentadiagBMat n *ᵥ x) + (x ⟨0, by omega⟩) ^ 2 + (x ⟨n - 1, by omega⟩) ^ 2 := by
  have hsingle : ∀ k : Fin n, x ⬝ᵥ (Matrix.single k k (1 : ℝ) *ᵥ x) = (x k) ^ 2 := fun k ↦ by
    have hmv : Matrix.single k k (1 : ℝ) *ᵥ x = Pi.single k (x k) := by
      ext i
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
      · by_cases hik : k = i
        · subst hik; simp
        · simp [hik, Ne.symm hik]
      · intro j _ hjk; simp [hjk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hmv, dotProduct_single, sq]
  rw [pentadiagBTildeMat_eq_add_single hn, Matrix.add_mulVec, Matrix.add_mulVec,
    dotProduct_add, dotProduct_add, hsingle, hsingle]

/-- Simultaneous reversal `cornerUMat n i.rev c.rev = cornerUMat n i c` for all `i` and `c`. -/
theorem cornerUMat_rev (n : ℕ) (i : Fin n) (c : Fin 2) :
    cornerUMat n i.rev c.rev = cornerUMat n i c := by
  have hi := Fin.val_rev i; have hi_lt := i.isLt
  rcases c with ⟨c_val, hc_lt⟩
  interval_cases c_val
  · have hcrev : ((⟨0, hc_lt⟩ : Fin 2).rev : ℕ) = 1 := rfl
    rw [cornerUMat_apply, cornerUMat_apply, hcrev]
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega)
  · have hcrev : ((⟨1, hc_lt⟩ : Fin 2).rev : ℕ) = 0 := rfl
    rw [cornerUMat_apply, cornerUMat_apply, hcrev]
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega)

/-- Reversal of the second column of `cornerUMat n` recovers the first column. -/
theorem cornerUMat_rev_one (n : ℕ) (i : Fin n) : cornerUMat n i.rev 1 = cornerUMat n i 0 :=
  cornerUMat_rev n i 0

/-- Reversal of the first column of `cornerUMat n` recovers the second column. -/
theorem cornerUMat_rev_zero (n : ℕ) (i : Fin n) : cornerUMat n i.rev 0 = cornerUMat n i 1 :=
  cornerUMat_rev n i 1

/-- Simultaneous reversal `cornerVMat n i.rev c.rev = cornerVMat n i c` for all `i` and `c`. -/
theorem cornerVMat_rev (n : ℕ) (i : Fin n) (c : Fin 2) :
    cornerVMat n i.rev c.rev = cornerVMat n i c := by
  have hi := Fin.val_rev i; have hi_lt := i.isLt
  rcases c with ⟨c_val, hc_lt⟩
  interval_cases c_val
  · have hcrev : ((⟨0, hc_lt⟩ : Fin 2).rev : ℕ) = 1 := rfl
    rw [cornerVMat_apply, cornerVMat_apply, hcrev]
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega)
  · have hcrev : ((⟨1, hc_lt⟩ : Fin 2).rev : ℕ) = 0 := rfl
    rw [cornerVMat_apply, cornerVMat_apply, hcrev]
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega)

/-- Reversal of the second column of `cornerVMat n` recovers the first column. -/
theorem cornerVMat_rev_one (n : ℕ) (i : Fin n) : cornerVMat n i.rev 1 = cornerVMat n i 0 :=
  cornerVMat_rev n i 0

/-- Reversal of the first column of `cornerVMat n` recovers the second column. -/
theorem cornerVMat_rev_zero (n : ℕ) (i : Fin n) : cornerVMat n i.rev 0 = cornerVMat n i 1 :=
  cornerVMat_rev n i 1

/-- `prodDMat n` is centrosymmetric for every `n : ℕ`. -/
theorem prodDMat_isCentrosymmetric (n : ℕ) : (prodDMat n).IsCentrosymmetric :=
  (pentadiagBMat_isCentrosymmetric n).mul (tridiagCMat_isCentrosymmetric n)

/-- `(prodDMat n)⁻¹` is centrosymmetric for every `n : ℕ`. -/
theorem prodDMat_inv_isCentrosymmetric (n : ℕ) : (prodDMat n)⁻¹.IsCentrosymmetric :=
  isCentrosymmetric_inv (prodDMat_isCentrosymmetric n)

/-- `prodDTildeMat n` is centrosymmetric for every `n : ℕ`. -/
theorem prodDTildeMat_isCentrosymmetric (n : ℕ) : (prodDTildeMat n).IsCentrosymmetric :=
  (pentadiagBTildeMat_isCentrosymmetric n).mul (tridiagCMat_isCentrosymmetric n)

/-- `(prodDTildeMat n)⁻¹` is centrosymmetric for every `n : ℕ`. -/
theorem prodDTildeMat_inv_isCentrosymmetric (n : ℕ) : (prodDTildeMat n)⁻¹.IsCentrosymmetric :=
  isCentrosymmetric_inv (prodDTildeMat_isCentrosymmetric n)

private lemma cornerVMat_transpose_mul_cornerUMat_isCentrosymmetric {n : ℕ}
    {K : Matrix (Fin n) (Fin n) ℝ} (hK : K.IsCentrosymmetric) :
    ((cornerVMat n)ᵀ * K * cornerUMat n).IsCentrosymmetric := by
  intro a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change cornerVMat n i.rev a * K i.rev j.rev * cornerUMat n j.rev b =
    cornerVMat n i a.rev * K i j * cornerUMat n j b.rev
  rw [← cornerVMat_rev n i a.rev, Fin.rev_rev, ← hK.apply, ← cornerUMat_rev n j b.rev, Fin.rev_rev]

/-- `capMMat n` is centrosymmetric for every `n : ℕ`. -/
theorem capMMat_isCentrosymmetric (n : ℕ) : (capMMat n).IsCentrosymmetric :=
  Matrix.isCentrosymmetric_one.add
    (cornerVMat_transpose_mul_cornerUMat_isCentrosymmetric (prodDMat_inv_isCentrosymmetric n))

/-- Diagonal equality `capMMat n 1 1 = capMMat n 0 0` from centrosymmetry. -/
theorem capMMat_one_one (n : ℕ) : capMMat n 1 1 = capMMat n 0 0 :=
  ((capMMat_isCentrosymmetric n).apply 0 0).symm

/-- Off-diagonal equality `capMMat n 1 0 = capMMat n 0 1` from centrosymmetry. -/
theorem capMMat_one_zero (n : ℕ) : capMMat n 1 0 = capMMat n 0 1 :=
  ((capMMat_isCentrosymmetric n).apply 0 1).symm

/-- `capMMat n` is symmetric for every `n : ℕ`. -/
theorem capMMat_isSymm (n : ℕ) : (capMMat n).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j
  · rfl
  · exact capMMat_one_zero n
  · exact (capMMat_one_zero n).symm
  · rfl

/-- `capMTildeMat n` is centrosymmetric for every `n : ℕ`. -/
theorem capMTildeMat_isCentrosymmetric (n : ℕ) : (capMTildeMat n).IsCentrosymmetric :=
  Matrix.isCentrosymmetric_one.add <|
    (cornerVMat_transpose_mul_cornerUMat_isCentrosymmetric
      (prodDTildeMat_inv_isCentrosymmetric n)).smul 2

/-- Diagonal equality `capMTildeMat n 1 1 = capMTildeMat n 0 0` from centrosymmetry. -/
theorem capMTildeMat_one_one (n : ℕ) : capMTildeMat n 1 1 = capMTildeMat n 0 0 :=
  ((capMTildeMat_isCentrosymmetric n).apply 0 0).symm

/-- Off-diagonal equality `capMTildeMat n 1 0 = capMTildeMat n 0 1` from centrosymmetry. -/
theorem capMTildeMat_one_zero (n : ℕ) : capMTildeMat n 1 0 = capMTildeMat n 0 1 :=
  ((capMTildeMat_isCentrosymmetric n).apply 0 1).symm

/-- `capMTildeMat n` is symmetric for every `n : ℕ`. -/
theorem capMTildeMat_isSymm (n : ℕ) : (capMTildeMat n).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j
  · rfl
  · exact capMTildeMat_one_zero n
  · exact (capMTildeMat_one_zero n).symm
  · rfl

end ComponentMatrices

end Papers.arxiv_2103_09868.SevenDiagToeplitz
