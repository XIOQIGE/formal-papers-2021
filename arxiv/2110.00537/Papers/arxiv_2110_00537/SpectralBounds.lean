module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Owe Axelsson, Maeddeh Pourbagher, Davod
   Khojasteh Salkuyeh, "Robust iteration methods for complex systems with an indefinite matrix
   term", arXiv:2110.00537, https://arxiv.org/abs/2110.00537. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00537.Defs
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Spectral Bounds for Indefinite Complex Matrix Splittings

Unitary diagonalization calculus for rational functions of Hermitian positive definite matrices
and exact `ℓ²` operator norm formulas and contraction bounds for the alternating splitting
methods studied in Axelsson, Pourbagher, and Salkuyeh (`arXiv:2110.00537`, Section 2):

1. **Unitary conjugation and Hermitian `ℓ²` operator norm**: invariance of `‖·‖` under unitary
   conjugation (`l2_opNorm_unitary_conj`), supremum-eigenvalue characterization and positivity
   for positive definite matrices (`posDef_l2_opNorm_eq_iSup_eigenvalues`, `posDef_l2_opNorm_pos`),
   and invertibility of `I ± i W⁻¹` and `α I ± i W` (`isUnit_one_sub_I_smul_inv`,
   `isUnit_one_add_I_smul_inv`, `isUnit_real_smul_one_add_I_smul`,
   `isUnit_real_smul_one_sub_I_smul`).
2. **Method I and II norm formulas and bounds**: exact factor norms
   `‖(I ∓ i W⁻¹)⁻¹‖ = (1 + ‖W‖⁻²)⁻¹ᐟ²` (`l2_opNorm_inv_one_sub_I_smul_inv`,
   `l2_opNorm_inv_one_add_I_smul_inv`), strict contraction bound `< 1` (`l2_opNorm_methodI_hat_le`,
   `methodI_hat_bound_lt_one`), and `1 / √2` bound when `‖W₁‖ ≤ 1 ∨ ‖W₂‖ ≤ 1`
   (`l2_opNorm_methodI_hat_le_inv_sqrt_two`).
3. **Method III norm formulas, bounds, and parameter optimization**: exact factor norms
   `‖((α - 1) I ∓ i W)(α I ± i W)⁻¹‖ = √(((α - 1)² + ‖W‖²) / (α² + ‖W‖²))`
   (`l2_opNorm_methodIII_sub_add_factor`, `l2_opNorm_methodIII_add_sub_factor`), strict
   contraction bound `< 1` (`l2_opNorm_methodIII_hat_le`, `methodIII_hat_bound_lt_one`), one-sided
   bound identity (`methodIII_one_sided_bound_sq`), and global minimizer
   `α₀ = 1/2 + √(1/4 + c²)` (`one_le_methodIII_minimizer`, `methodIII_minimizer_le`).

## Main declarations

- `Papers.arxiv_2110_00537.l2_opNorm_unitary_conj`,
  `Papers.arxiv_2110_00537.posDef_l2_opNorm_eq_iSup_eigenvalues`,
  `Papers.arxiv_2110_00537.posDef_l2_opNorm_pos`.
- `Papers.arxiv_2110_00537.isUnit_one_sub_I_smul_inv`,
  `Papers.arxiv_2110_00537.isUnit_one_add_I_smul_inv`,
  `Papers.arxiv_2110_00537.isUnit_real_smul_one_add_I_smul`,
  `Papers.arxiv_2110_00537.isUnit_real_smul_one_sub_I_smul`.
- `Papers.arxiv_2110_00537.l2_opNorm_inv_one_sub_I_smul_inv`,
  `Papers.arxiv_2110_00537.l2_opNorm_inv_one_add_I_smul_inv`,
  `Papers.arxiv_2110_00537.l2_opNorm_methodI_hat_le`,
  `Papers.arxiv_2110_00537.methodI_hat_bound_lt_one`,
  `Papers.arxiv_2110_00537.l2_opNorm_methodI_hat_le_inv_sqrt_two`.
- `Papers.arxiv_2110_00537.l2_opNorm_methodIII_sub_add_factor`,
  `Papers.arxiv_2110_00537.l2_opNorm_methodIII_add_sub_factor`,
  `Papers.arxiv_2110_00537.l2_opNorm_methodIII_hat_le`,
  `Papers.arxiv_2110_00537.methodIII_hat_bound_lt_one`,
  `Papers.arxiv_2110_00537.methodIII_one_sided_bound_sq`,
  `Papers.arxiv_2110_00537.one_le_methodIII_minimizer`,
  `Papers.arxiv_2110_00537.methodIII_minimizer_le`.

## Source correspondence

- `OA-MP-DKS.tex` (`arXiv:2110.00537`, Section `\label{sec02}`):
  - Eq. `\label{eq4}` and line 246: `l2_opNorm_inv_one_sub_I_smul_inv`,
    `l2_opNorm_inv_one_add_I_smul_inv`, `l2_opNorm_methodI_hat_le`, `methodI_hat_bound_lt_one`.
  - Line 276: `l2_opNorm_methodI_hat_le_inv_sqrt_two`.
  - Lines 329–332: `l2_opNorm_methodIII_sub_add_factor`, `l2_opNorm_methodIII_add_sub_factor`,
    `l2_opNorm_methodIII_hat_le`, `methodIII_hat_bound_lt_one`.
  - Line 335: `methodIII_one_sided_bound_sq`.
  - Line 337: `one_le_methodIII_minimizer`, `methodIII_minimizer_le`.

## Formalization Notes

- In `OA-MP-DKS.tex`, line 246 displays `‖I - i Ŵᵢ⁻¹‖ = √(1 + ‖Ŵᵢ‖⁻²)` instead of the inverse norm
  `‖(I - i Ŵᵢ⁻¹)⁻¹‖ = (√(1 + ‖Ŵᵢ‖⁻²))⁻¹` used in Eq. `\label{eq4}`; formalized in
  `l2_opNorm_inv_one_sub_I_smul_inv` and `l2_opNorm_inv_one_add_I_smul_inv`.
- In `OA-MP-DKS.tex`, line 337 prints `α = 1/2 + √(1/2 + ‖W₂‖²)` instead of the exact minimizer
  `α₀ = 1/2 + √(1/4 + c²)` of `1 - (2α - 1)/(α² + c²)`; formalized in `methodIII_minimizer_le`.
-/

public section

open Matrix Complex Unitary
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_2110_00537

section UnitarySpectralCalculus

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma l2_opNorm_unitary_le (U : unitaryGroup n ℂ) :
    ‖(U : Matrix n n ℂ)‖ ≤ 1 := by
  have hmul := Matrix.l2_opNorm_conjTranspose_mul_self (U : Matrix n n ℂ)
  have hstar : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := by
    rw [← Matrix.star_eq_conjTranspose, ← Unitary.coe_star]
    exact Unitary.coe_star_mul_self U
  rw [hstar] at hmul
  have hone : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
  have hnonneg : 0 ≤ ‖(U : Matrix n n ℂ)‖ := norm_nonneg _
  nlinarith

private lemma l2_opNorm_star_unitary_le (U : unitaryGroup n ℂ) :
    ‖star (U : Matrix n n ℂ)‖ ≤ 1 := by
  rw [Matrix.star_eq_conjTranspose, Matrix.l2_opNorm_conjTranspose]
  exact l2_opNorm_unitary_le U

/-- The `ℓ²` operator norm is invariant under unitary conjugation `U * D * star U`. -/
theorem l2_opNorm_unitary_conj (U : unitaryGroup n ℂ) (D : Matrix n n ℂ) :
    ‖(U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ)‖ = ‖D‖ := by
  have hU : ‖(U : Matrix n n ℂ)‖ ≤ 1 := l2_opNorm_unitary_le U
  have hUs : ‖star (U : Matrix n n ℂ)‖ ≤ 1 := l2_opNorm_star_unitary_le U
  refine le_antisymm ?_ ?_
  · calc ‖(U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ)‖
        ≤ ‖(U : Matrix n n ℂ) * D‖ * ‖star (U : Matrix n n ℂ)‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(U : Matrix n n ℂ)‖ * ‖D‖) * ‖star (U : Matrix n n ℂ)‖ := by
          gcongr
          exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖D‖) * 1 := by gcongr
      _ = ‖D‖ := by ring
  · have hmul1 : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := by
      rw [← Unitary.coe_star]
      exact Unitary.coe_star_mul_self U
    have hD : D = star (U : Matrix n n ℂ) * ((U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ)) *
        (U : Matrix n n ℂ) := by
      symm
      calc star (U : Matrix n n ℂ) * ((U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ)) *
            (U : Matrix n n ℂ)
          = (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) * D *
              (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) := by
                simp only [Matrix.mul_assoc]
        _ = D := by rw [hmul1, Matrix.one_mul, Matrix.mul_one]
    calc ‖D‖
        = ‖star (U : Matrix n n ℂ) * ((U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ)) *
            (U : Matrix n n ℂ)‖ := by rw [← hD]
      _ ≤ ‖star (U : Matrix n n ℂ) * ((U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ))‖ *
            ‖(U : Matrix n n ℂ)‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖star (U : Matrix n n ℂ)‖ * ‖(U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ)‖) *
            ‖(U : Matrix n n ℂ)‖ := by
            gcongr
            exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖(U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ)‖) * 1 := by gcongr
      _ = ‖(U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ)‖ := by ring

private noncomputable def unitaryConj (U : unitaryGroup n ℂ) (D : Matrix n n ℂ) :
    Matrix n n ℂ :=
  (U : Matrix n n ℂ) * D * star (U : Matrix n n ℂ)

private lemma unitaryConj_diagonal_one (U : unitaryGroup n ℂ) :
    unitaryConj U (diagonal 1) = 1 := by
  have hd : diagonal (1 : n → ℂ) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [unitaryConj, hd, Matrix.mul_one, ← Unitary.coe_star]
  exact Unitary.coe_mul_star_self U

private lemma unitaryConj_diagonal_add (U : unitaryGroup n ℂ) (f g : n → ℂ) :
    unitaryConj U (diagonal f) + unitaryConj U (diagonal g) =
      unitaryConj U (diagonal (f + g)) := by
  have hd : diagonal f + diagonal g = diagonal (f + g) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [unitaryConj, unitaryConj, unitaryConj, ← hd, Matrix.mul_add, Matrix.add_mul]

private lemma unitaryConj_diagonal_sub (U : unitaryGroup n ℂ) (f g : n → ℂ) :
    unitaryConj U (diagonal f) - unitaryConj U (diagonal g) =
      unitaryConj U (diagonal (f - g)) := by
  have hd : diagonal f - diagonal g = diagonal (f - g) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [unitaryConj, unitaryConj, unitaryConj, ← hd, Matrix.mul_sub, Matrix.sub_mul]

private lemma unitaryConj_diagonal_smul (U : unitaryGroup n ℂ) (c : ℂ) (f : n → ℂ) :
    c • unitaryConj U (diagonal f) = unitaryConj U (diagonal (c • f)) := by
  simp only [unitaryConj, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

private lemma unitaryConj_diagonal_mul (U : unitaryGroup n ℂ) (f g : n → ℂ) :
    unitaryConj U (diagonal f) * unitaryConj U (diagonal g) =
      unitaryConj U (diagonal (f * g)) := by
  have hstar : star (U : Matrix n n ℂ) * (U : Matrix n n ℂ) = 1 := by
    rw [← Unitary.coe_star]
    exact Unitary.coe_star_mul_self U
  have hassoc : ((U : Matrix n n ℂ) * diagonal f * star (U : Matrix n n ℂ)) *
      ((U : Matrix n n ℂ) * diagonal g * star (U : Matrix n n ℂ)) =
      (U : Matrix n n ℂ) * (diagonal f *
        (star (U : Matrix n n ℂ) * (U : Matrix n n ℂ)) * diagonal g) *
        star (U : Matrix n n ℂ) := by
    simp only [Matrix.mul_assoc]
  rw [unitaryConj, unitaryConj, unitaryConj, hassoc, hstar, Matrix.mul_one,
    Matrix.diagonal_mul_diagonal]
  rfl

private lemma isUnit_unitaryConj_diagonal (U : unitaryGroup n ℂ) {f : n → ℂ}
    (hf : ∀ i, f i ≠ 0) :
    IsUnit (unitaryConj U (diagonal f)) := by
  refine IsUnit.of_mul_eq_one (unitaryConj U (diagonal (fun i ↦ (f i)⁻¹))) ?_
  rw [unitaryConj_diagonal_mul]
  have h1 : f * (fun i ↦ (f i)⁻¹) = 1 := by
    ext i
    simp [mul_inv_cancel₀ (hf i)]
  rw [h1, unitaryConj_diagonal_one]

private lemma inv_unitaryConj_diagonal (U : unitaryGroup n ℂ) {f : n → ℂ}
    (hf : ∀ i, f i ≠ 0) :
    (unitaryConj U (diagonal f))⁻¹ = unitaryConj U (diagonal (fun i ↦ (f i)⁻¹)) := by
  have hu : IsUnit (unitaryConj U (diagonal f)) := isUnit_unitaryConj_diagonal U hf
  refine hu.mul_left_cancel ?_
  rw [Matrix.mul_nonsing_inv _ ((unitaryConj U (diagonal f)).isUnit_iff_isUnit_det.mp hu),
    unitaryConj_diagonal_mul]
  have h1 : f * (fun i ↦ (f i)⁻¹) = 1 := by
    ext i
    simp [mul_inv_cancel₀ (hf i)]
  rw [h1, unitaryConj_diagonal_one]

private lemma l2_opNorm_unitaryConj_diagonal (U : unitaryGroup n ℂ) (f : n → ℂ) :
    ‖unitaryConj U (diagonal f)‖ = ‖f‖ := by
  rw [unitaryConj, l2_opNorm_unitary_conj, Matrix.l2_opNorm_diagonal]

private lemma hermitian_eq_unitaryConj_diagonal {W : Matrix n n ℂ} (hW : W.IsHermitian) :
    W = unitaryConj hW.eigenvectorUnitary (diagonal (fun i ↦ (hW.eigenvalues i : ℂ))) := by
  conv_lhs => rw [hW.spectral_theorem, conjStarAlgAut_apply]
  rfl

omit [DecidableEq n] in
private lemma l2_opNorm_pi_eq_iSup [Nonempty n] (f : n → ℂ) :
    ‖f‖ = ⨆ i, ‖f i‖ := by
  refine le_antisymm ?_ ?_
  · have hnonneg : 0 ≤ ⨆ i, ‖f i‖ :=
      le_ciSup_of_le (Finite.bddAbove_range fun i ↦ ‖f i‖) (Classical.arbitrary n) (norm_nonneg _)
    rw [pi_norm_le_iff_of_nonneg hnonneg]
    intro i
    exact le_ciSup (Finite.bddAbove_range fun j ↦ ‖f j‖) i
  · exact ciSup_le fun i ↦ norm_le_pi_norm f i

/-- For a Hermitian positive definite matrix `W`, the `ℓ²` operator norm `‖W‖` equals the
supremum of its real eigenvalues. -/
theorem posDef_l2_opNorm_eq_iSup_eigenvalues [Nonempty n] {W : Matrix n n ℂ} (hW : W.PosDef) :
    ‖W‖ = ⨆ i, hW.isHermitian.eigenvalues i := by
  conv_lhs => rw [hermitian_eq_unitaryConj_diagonal hW.isHermitian]
  rw [l2_opNorm_unitaryConj_diagonal, l2_opNorm_pi_eq_iSup]
  congr 1 with i
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hW.eigenvalues_pos i)]

/-- A Hermitian positive definite matrix on a nonempty index type has strictly positive `ℓ²`
operator norm. -/
theorem posDef_l2_opNorm_pos [Nonempty n] {W : Matrix n n ℂ} (hW : W.PosDef) :
    0 < ‖W‖ := by
  rw [posDef_l2_opNorm_eq_iSup_eigenvalues hW]
  let i₀ : n := Classical.arbitrary n
  exact lt_of_lt_of_le (hW.eigenvalues_pos i₀)
    (le_ciSup (Finite.bddAbove_range fun j ↦ hW.isHermitian.eigenvalues j) i₀)

private lemma exists_eigenvalue_eq_l2_opNorm [Nonempty n] {W : Matrix n n ℂ} (hW : W.PosDef) :
    ∃ i, hW.isHermitian.eigenvalues i = ‖W‖ := by
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max hW.isHermitian.eigenvalues
  refine ⟨i₀, le_antisymm ?_ ?_⟩
  · rw [posDef_l2_opNorm_eq_iSup_eigenvalues hW]
    exact le_ciSup (Finite.bddAbove_range fun j ↦ hW.isHermitian.eigenvalues j) i₀
  · rw [posDef_l2_opNorm_eq_iSup_eigenvalues hW]
    exact ciSup_le hi₀

private lemma posDef_iSup_monotone_eigenvalue [Nonempty n] {W : Matrix n n ℂ} (hW : W.PosDef)
    (g : ℝ → ℝ) (hg : ∀ x y : ℝ, 0 < x → x ≤ y → g x ≤ g y) :
    (⨆ i, g (hW.isHermitian.eigenvalues i)) = g ‖W‖ := by
  obtain ⟨imax, himax⟩ := exists_eigenvalue_eq_l2_opNorm hW
  have hbdd : BddAbove (Set.range fun j ↦ g (hW.isHermitian.eigenvalues j)) :=
    Finite.bddAbove_range _
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun i ↦ hg (hW.isHermitian.eigenvalues i) ‖W‖ (hW.eigenvalues_pos i) ?_
    rw [posDef_l2_opNorm_eq_iSup_eigenvalues hW]
    exact le_ciSup (Finite.bddAbove_range fun j ↦ hW.isHermitian.eigenvalues j) i
  · rw [← himax]
    exact le_ciSup hbdd imax

private lemma one_sub_I_mul_inv_ne_zero {x : ℝ} :
    (1 : ℂ) - Complex.I * (x : ℂ)⁻¹ ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp at hre

private lemma one_add_I_mul_inv_ne_zero {x : ℝ} :
    (1 : ℂ) + Complex.I * (x : ℂ)⁻¹ ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp at hre

private lemma real_add_I_mul_ne_zero {α x : ℝ} (hα : α ≠ 0) :
    (α : ℂ) + Complex.I * (x : ℂ) ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp [hα] at hre

private lemma real_sub_I_mul_ne_zero {α x : ℝ} (hα : α ≠ 0) :
    (α : ℂ) - Complex.I * (x : ℂ) ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp [hα] at hre

private lemma one_sub_I_smul_inv_eq_unitaryConj {W : Matrix n n ℂ} (hW : W.PosDef) :
    (1 : Matrix n n ℂ) - Complex.I • W⁻¹ =
      unitaryConj hW.isHermitian.eigenvectorUnitary
        (diagonal (fun i ↦ (1 : ℂ) - Complex.I * (hW.isHermitian.eigenvalues i : ℂ)⁻¹)) := by
  have hW_eq := hermitian_eq_unitaryConj_diagonal hW.isHermitian
  have hinv : W⁻¹ = unitaryConj hW.isHermitian.eigenvectorUnitary
      (diagonal (fun i ↦ (hW.isHermitian.eigenvalues i : ℂ)⁻¹)) := by
    conv_lhs => rw [hW_eq]
    exact inv_unitaryConj_diagonal _ fun i ↦
      Complex.ofReal_ne_zero.mpr (hW.eigenvalues_pos i).ne'
  rw [hinv, ← unitaryConj_diagonal_one hW.isHermitian.eigenvectorUnitary,
    unitaryConj_diagonal_smul, unitaryConj_diagonal_sub]
  rfl

private lemma one_add_I_smul_inv_eq_unitaryConj {W : Matrix n n ℂ} (hW : W.PosDef) :
    (1 : Matrix n n ℂ) + Complex.I • W⁻¹ =
      unitaryConj hW.isHermitian.eigenvectorUnitary
        (diagonal (fun i ↦ (1 : ℂ) + Complex.I * (hW.isHermitian.eigenvalues i : ℂ)⁻¹)) := by
  have hW_eq := hermitian_eq_unitaryConj_diagonal hW.isHermitian
  have hinv : W⁻¹ = unitaryConj hW.isHermitian.eigenvectorUnitary
      (diagonal (fun i ↦ (hW.isHermitian.eigenvalues i : ℂ)⁻¹)) := by
    conv_lhs => rw [hW_eq]
    exact inv_unitaryConj_diagonal _ fun i ↦
      Complex.ofReal_ne_zero.mpr (hW.eigenvalues_pos i).ne'
  rw [hinv, ← unitaryConj_diagonal_one hW.isHermitian.eigenvectorUnitary,
    unitaryConj_diagonal_smul, unitaryConj_diagonal_add]
  rfl

/-- `I - i W⁻¹` is invertible when `W` is Hermitian positive definite. -/
theorem isUnit_one_sub_I_smul_inv {W : Matrix n n ℂ} (hW : W.PosDef) :
    IsUnit (1 - Complex.I • W⁻¹) := by
  rw [one_sub_I_smul_inv_eq_unitaryConj hW]
  exact isUnit_unitaryConj_diagonal _ fun _ ↦ one_sub_I_mul_inv_ne_zero

/-- `I + i W⁻¹` is invertible when `W` is Hermitian positive definite. -/
theorem isUnit_one_add_I_smul_inv {W : Matrix n n ℂ} (hW : W.PosDef) :
    IsUnit (1 + Complex.I • W⁻¹) := by
  rw [one_add_I_smul_inv_eq_unitaryConj hW]
  exact isUnit_unitaryConj_diagonal _ fun _ ↦ one_add_I_mul_inv_ne_zero

private lemma real_smul_one_add_I_smul_eq_unitaryConj {W : Matrix n n ℂ} (hW : W.IsHermitian)
    (α : ℝ) :
    (α : ℂ) • (1 : Matrix n n ℂ) + Complex.I • W =
      unitaryConj hW.eigenvectorUnitary
        (diagonal (fun i ↦ (α : ℂ) + Complex.I * (hW.eigenvalues i : ℂ))) := by
  conv_lhs => rw [hermitian_eq_unitaryConj_diagonal hW]
  rw [← unitaryConj_diagonal_one hW.eigenvectorUnitary, unitaryConj_diagonal_smul,
    unitaryConj_diagonal_smul, unitaryConj_diagonal_add]
  congr 2
  ext i
  simp

private lemma real_smul_one_sub_I_smul_eq_unitaryConj {W : Matrix n n ℂ} (hW : W.IsHermitian)
    (α : ℝ) :
    (α : ℂ) • (1 : Matrix n n ℂ) - Complex.I • W =
      unitaryConj hW.eigenvectorUnitary
        (diagonal (fun i ↦ (α : ℂ) - Complex.I * (hW.eigenvalues i : ℂ))) := by
  conv_lhs => rw [hermitian_eq_unitaryConj_diagonal hW]
  rw [← unitaryConj_diagonal_one hW.eigenvectorUnitary, unitaryConj_diagonal_smul,
    unitaryConj_diagonal_smul, unitaryConj_diagonal_sub]
  congr 2
  ext i
  simp

/-- `α I + i W` is invertible when `W` is Hermitian and `α ≠ 0`. -/
theorem isUnit_real_smul_one_add_I_smul {W : Matrix n n ℂ} (hW : W.IsHermitian)
    {α : ℝ} (hα : α ≠ 0) :
    IsUnit ((α : ℂ) • (1 : Matrix n n ℂ) + Complex.I • W) := by
  rw [real_smul_one_add_I_smul_eq_unitaryConj hW α]
  exact isUnit_unitaryConj_diagonal _ fun _ ↦ real_add_I_mul_ne_zero hα

/-- `α I - i W` is invertible when `W` is Hermitian and `α ≠ 0`. -/
theorem isUnit_real_smul_one_sub_I_smul {W : Matrix n n ℂ} (hW : W.IsHermitian)
    {α : ℝ} (hα : α ≠ 0) :
    IsUnit ((α : ℂ) • (1 : Matrix n n ℂ) - Complex.I • W) := by
  rw [real_smul_one_sub_I_smul_eq_unitaryConj hW α]
  exact isUnit_unitaryConj_diagonal _ fun _ ↦ real_sub_I_mul_ne_zero hα

end UnitarySpectralCalculus

section MethodINormBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_inv_one_sub_I_mul_inv (x : ℝ) :
    ‖((1 : ℂ) - Complex.I * (x : ℂ)⁻¹)⁻¹‖ = (Real.sqrt (1 + x ^ (-2 : ℤ)))⁻¹ := by
  rw [norm_inv, Complex.norm_def, Complex.normSq_apply]
  congr 2
  simp only [sub_re, one_re, mul_re, I_re, zero_mul, I_im, inv_im, ofReal_re, ofReal_im, neg_zero,
    normSq_ofReal, zero_div, sub_self, sub_zero, sub_im, one_im, mul_im, one_mul, inv_re,
    zero_add]
  rw [_root_.zpow_neg]
  norm_cast
  by_cases hx : x = 0
  · simp [hx]
  · field_simp [hx]
    ring

private lemma norm_inv_one_add_I_mul_inv (x : ℝ) :
    ‖((1 : ℂ) + Complex.I * (x : ℂ)⁻¹)⁻¹‖ = (Real.sqrt (1 + x ^ (-2 : ℤ)))⁻¹ := by
  rw [norm_inv, Complex.norm_def, Complex.normSq_apply]
  congr 2
  simp only [add_re, one_re, mul_re, I_re, zero_mul, I_im, inv_im, ofReal_re, ofReal_im, neg_zero,
    normSq_ofReal, zero_div, sub_self, add_zero, add_im, one_im, mul_im, one_mul, inv_re,
    zero_add]
  rw [_root_.zpow_neg]
  norm_cast
  by_cases hx : x = 0
  · simp [hx]
  · field_simp [hx]

private lemma methodI_scalar_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (Real.sqrt (1 + x ^ (-2 : ℤ)))⁻¹ ≤ (Real.sqrt (1 + y ^ (-2 : ℤ)))⁻¹ := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hx2 : 0 < x ^ 2 := sq_pos_of_pos hx
  have hxy2 : x ^ 2 ≤ y ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hx, abs_of_pos hy])
  have hzpow : y ^ (-2 : ℤ) ≤ x ^ (-2 : ℤ) := by
    rw [_root_.zpow_neg, _root_.zpow_neg]
    norm_cast
    exact inv_anti₀ hx2 hxy2
  have hsqrt_pos : 0 < Real.sqrt (1 + y ^ (-2 : ℤ)) := by
    refine Real.sqrt_pos.mpr ?_
    have : 0 ≤ y ^ (-2 : ℤ) := zpow_nonneg hy.le _
    linarith
  exact inv_anti₀ hsqrt_pos (Real.sqrt_le_sqrt (by linarith))

/-- Exact `ℓ²` operator norm of `(I - i W⁻¹)⁻¹` for Hermitian positive definite `W`
(repairing the missing inverse exponent in `OA-MP-DKS.tex`, line 246). -/
theorem l2_opNorm_inv_one_sub_I_smul_inv [Nonempty n] {W : Matrix n n ℂ} (hW : W.PosDef) :
    ‖(1 - Complex.I • W⁻¹)⁻¹‖ = (Real.sqrt (1 + ‖W‖ ^ (-2 : ℤ)))⁻¹ := by
  rw [one_sub_I_smul_inv_eq_unitaryConj hW,
    inv_unitaryConj_diagonal _ fun _ ↦ one_sub_I_mul_inv_ne_zero,
    l2_opNorm_unitaryConj_diagonal, l2_opNorm_pi_eq_iSup]
  simp_rw [norm_inv_one_sub_I_mul_inv]
  exact posDef_iSup_monotone_eigenvalue hW
    (fun x ↦ (Real.sqrt (1 + x ^ (-2 : ℤ)))⁻¹) fun _ _ hx hxy ↦ methodI_scalar_mono hx hxy

/-- Exact `ℓ²` operator norm of `(I + i W⁻¹)⁻¹` for Hermitian positive definite `W`. -/
theorem l2_opNorm_inv_one_add_I_smul_inv [Nonempty n] {W : Matrix n n ℂ} (hW : W.PosDef) :
    ‖(1 + Complex.I • W⁻¹)⁻¹‖ = (Real.sqrt (1 + ‖W‖ ^ (-2 : ℤ)))⁻¹ := by
  rw [one_add_I_smul_inv_eq_unitaryConj hW,
    inv_unitaryConj_diagonal _ fun _ ↦ one_add_I_mul_inv_ne_zero,
    l2_opNorm_unitaryConj_diagonal, l2_opNorm_pi_eq_iSup]
  simp_rw [norm_inv_one_add_I_mul_inv]
  exact posDef_iSup_monotone_eigenvalue hW
    (fun x ↦ (Real.sqrt (1 + x ^ (-2 : ℤ)))⁻¹) fun _ _ hx hxy ↦ methodI_scalar_mono hx hxy

/-- Upper bound on the `ℓ²` operator norm of the similarity-transformed Method I/II iteration
matrix `B̂ = (I - i W₂⁻¹)⁻¹ (I + i W₁⁻¹)⁻¹` (Eq. `\label{eq4}`). -/
theorem l2_opNorm_methodI_hat_le [Nonempty n] {W₁ W₂ : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) :
    ‖(1 - Complex.I • W₂⁻¹)⁻¹ * (1 + Complex.I • W₁⁻¹)⁻¹‖ ≤
      Real.sqrt ((1 + ‖W₂‖ ^ (-2 : ℤ))⁻¹ * (1 + ‖W₁‖ ^ (-2 : ℤ))⁻¹) := by
  calc ‖(1 - Complex.I • W₂⁻¹)⁻¹ * (1 + Complex.I • W₁⁻¹)⁻¹‖
      ≤ ‖(1 - Complex.I • W₂⁻¹)⁻¹‖ * ‖(1 + Complex.I • W₁⁻¹)⁻¹‖ := Matrix.l2_opNorm_mul _ _
    _ = (Real.sqrt (1 + ‖W₂‖ ^ (-2 : ℤ)))⁻¹ * (Real.sqrt (1 + ‖W₁‖ ^ (-2 : ℤ)))⁻¹ := by
          rw [l2_opNorm_inv_one_sub_I_smul_inv hW₂, l2_opNorm_inv_one_add_I_smul_inv hW₁]
    _ = Real.sqrt ((1 + ‖W₂‖ ^ (-2 : ℤ))⁻¹) * Real.sqrt ((1 + ‖W₁‖ ^ (-2 : ℤ))⁻¹) := by
          rw [Real.sqrt_inv, Real.sqrt_inv]
    _ = Real.sqrt ((1 + ‖W₂‖ ^ (-2 : ℤ))⁻¹ * (1 + ‖W₁‖ ^ (-2 : ℤ))⁻¹) := by
          rw [← Real.sqrt_mul (inv_nonneg.mpr (by positivity))]

/-- The Method I/II contraction bound in Eq. `\label{eq4}` is strictly less than `1`. -/
theorem methodI_hat_bound_lt_one [Nonempty n] {W₁ W₂ : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) :
    Real.sqrt ((1 + ‖W₂‖ ^ (-2 : ℤ))⁻¹ * (1 + ‖W₁‖ ^ (-2 : ℤ))⁻¹) < 1 := by
  have h1 : 0 < ‖W₁‖ ^ (-2 : ℤ) := zpow_pos (posDef_l2_opNorm_pos hW₁) _
  have h2 : 0 < ‖W₂‖ ^ (-2 : ℤ) := zpow_pos (posDef_l2_opNorm_pos hW₂) _
  have hb1 : (1 + ‖W₁‖ ^ (-2 : ℤ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hb2 : (1 + ‖W₂‖ ^ (-2 : ℤ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hb1_nonneg : 0 ≤ (1 + ‖W₁‖ ^ (-2 : ℤ))⁻¹ := inv_nonneg.mpr (by linarith)
  have hb2_nonneg : 0 ≤ (1 + ‖W₂‖ ^ (-2 : ℤ))⁻¹ := inv_nonneg.mpr (by linarith)
  have hprod_lt : (1 + ‖W₂‖ ^ (-2 : ℤ))⁻¹ * (1 + ‖W₁‖ ^ (-2 : ℤ))⁻¹ < 1 := by
    nlinarith
  calc Real.sqrt ((1 + ‖W₂‖ ^ (-2 : ℤ))⁻¹ * (1 + ‖W₁‖ ^ (-2 : ℤ))⁻¹)
      < Real.sqrt 1 := Real.sqrt_lt_sqrt (mul_nonneg hb2_nonneg hb1_nonneg) hprod_lt
    _ = 1 := Real.sqrt_one

private lemma inv_one_add_zpow_le_half_of_le_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 + x ^ (-2 : ℤ))⁻¹ ≤ 1 / 2 := by
  have hx2_pos : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hx2_le : x ^ 2 ≤ 1 := by nlinarith
  have hinv_ge : 1 ≤ x ^ (-2 : ℤ) := by
    rw [_root_.zpow_neg]
    norm_cast
    exact (one_le_inv₀ hx2_pos).mpr hx2_le
  have h2 : (2 : ℝ) ≤ 1 + x ^ (-2 : ℤ) := by linarith
  calc (1 + x ^ (-2 : ℤ))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
    _ = 1 / 2 := by norm_num

/-- If `‖W₁‖ ≤ 1` or `‖W₂‖ ≤ 1`, then `‖(I - i W₂⁻¹)⁻¹ (I + i W₁⁻¹)⁻¹‖ ≤ 1 / √2` (line 276). -/
theorem l2_opNorm_methodI_hat_le_inv_sqrt_two [Nonempty n] {W₁ W₂ : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (h : ‖W₁‖ ≤ 1 ∨ ‖W₂‖ ≤ 1) :
    ‖(1 - Complex.I • W₂⁻¹)⁻¹ * (1 + Complex.I • W₁⁻¹)⁻¹‖ ≤ 1 / Real.sqrt 2 := by
  have h1_pos : 0 < ‖W₁‖ := posDef_l2_opNorm_pos hW₁
  have h2_pos : 0 < ‖W₂‖ := posDef_l2_opNorm_pos hW₂
  have hb1_nonneg : 0 ≤ (1 + ‖W₁‖ ^ (-2 : ℤ))⁻¹ := inv_nonneg.mpr (by positivity)
  have hb2_nonneg : 0 ≤ (1 + ‖W₂‖ ^ (-2 : ℤ))⁻¹ := inv_nonneg.mpr (by positivity)
  have hb1_le : (1 + ‖W₁‖ ^ (-2 : ℤ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    have : 0 ≤ ‖W₁‖ ^ (-2 : ℤ) := zpow_nonneg h1_pos.le _
    linarith)
  have hb2_le : (1 + ‖W₂‖ ^ (-2 : ℤ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by
    have : 0 ≤ ‖W₂‖ ^ (-2 : ℤ) := zpow_nonneg h2_pos.le _
    linarith)
  have hprod : (1 + ‖W₂‖ ^ (-2 : ℤ))⁻¹ * (1 + ‖W₁‖ ^ (-2 : ℤ))⁻¹ ≤ 1 / 2 := by
    rcases h with h1 | h2
    · calc (1 + ‖W₂‖ ^ (-2 : ℤ))⁻¹ * (1 + ‖W₁‖ ^ (-2 : ℤ))⁻¹
          ≤ 1 * (1 / 2) := mul_le_mul hb2_le (inv_one_add_zpow_le_half_of_le_one h1_pos h1)
              hb1_nonneg zero_le_one
        _ = 1 / 2 := by ring
    · calc (1 + ‖W₂‖ ^ (-2 : ℤ))⁻¹ * (1 + ‖W₁‖ ^ (-2 : ℤ))⁻¹
          ≤ (1 / 2) * 1 := mul_le_mul (inv_one_add_zpow_le_half_of_le_one h2_pos h2) hb1_le
              hb1_nonneg (by norm_num)
        _ = 1 / 2 := by ring
  calc ‖(1 - Complex.I • W₂⁻¹)⁻¹ * (1 + Complex.I • W₁⁻¹)⁻¹‖
      ≤ Real.sqrt ((1 + ‖W₂‖ ^ (-2 : ℤ))⁻¹ * (1 + ‖W₁‖ ^ (-2 : ℤ))⁻¹) :=
          l2_opNorm_methodI_hat_le hW₁ hW₂
    _ ≤ Real.sqrt (1 / 2) := Real.sqrt_le_sqrt hprod
    _ = 1 / Real.sqrt 2 := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

end MethodINormBounds

section MethodIIINormBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_methodIII_sub_add_scalar (α x : ℝ) :
    ‖(((α - 1 : ℝ) : ℂ) - Complex.I * (x : ℂ)) * ((α : ℂ) + Complex.I * (x : ℂ))⁻¹‖ =
      Real.sqrt (((α - 1) ^ 2 + x ^ 2) / (α ^ 2 + x ^ 2)) := by
  rw [norm_mul, norm_inv, ← div_eq_mul_inv, Complex.norm_def, Complex.norm_def,
    ← Real.sqrt_div (Complex.normSq_nonneg _)]
  congr 1
  simp only [Complex.normSq_apply, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
    mul_zero, sub_self, sub_zero, sub_im, mul_im, one_mul, zero_add, add_re, add_im]
  ring

private lemma norm_methodIII_add_sub_scalar (α x : ℝ) :
    ‖(((α - 1 : ℝ) : ℂ) + Complex.I * (x : ℂ)) * ((α : ℂ) - Complex.I * (x : ℂ))⁻¹‖ =
      Real.sqrt (((α - 1) ^ 2 + x ^ 2) / (α ^ 2 + x ^ 2)) := by
  rw [norm_mul, norm_inv, ← div_eq_mul_inv, Complex.norm_def, Complex.norm_def,
    ← Real.sqrt_div (Complex.normSq_nonneg _)]
  congr 1
  simp only [Complex.normSq_apply, add_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im,
    mul_zero, sub_self, add_zero, add_im, mul_im, one_mul, zero_add, sub_re, sub_im]
  ring

private lemma methodIII_scalar_mono {α x y : ℝ} (hα : 1 ≤ α) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.sqrt (((α - 1) ^ 2 + x ^ 2) / (α ^ 2 + x ^ 2)) ≤
      Real.sqrt (((α - 1) ^ 2 + y ^ 2) / (α ^ 2 + y ^ 2)) := by
  refine Real.sqrt_le_sqrt ?_
  have hy : 0 ≤ y := le_trans hx hxy
  have hxy2 : x ^ 2 ≤ y ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hx, abs_of_nonneg hy])
  have hx_den : 0 < α ^ 2 + x ^ 2 := by nlinarith
  have hy_den : 0 < α ^ 2 + y ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hx_den hy_den]
  have h2α : 0 ≤ 2 * α - 1 := by linarith
  have hdiff : ((α - 1) ^ 2 + y ^ 2) * (α ^ 2 + x ^ 2) -
      ((α - 1) ^ 2 + x ^ 2) * (α ^ 2 + y ^ 2) = (2 * α - 1) * (y ^ 2 - x ^ 2) := by ring
  nlinarith

/-- Exact `ℓ²` operator norm of `((α - 1) I - i W)(α I + i W)⁻¹` for Hermitian positive
definite `W` and `1 ≤ α`. -/
theorem l2_opNorm_methodIII_sub_add_factor [Nonempty n] {W : Matrix n n ℂ} (hW : W.PosDef)
    {α : ℝ} (hα : 1 ≤ α) :
    ‖(((α - 1 : ℝ) : ℂ) • 1 - Complex.I • W) * ((α : ℂ) • 1 + Complex.I • W)⁻¹‖ =
      Real.sqrt (((α - 1) ^ 2 + ‖W‖ ^ 2) / (α ^ 2 + ‖W‖ ^ 2)) := by
  have hα_ne : α ≠ 0 := by linarith
  have h1 := real_smul_one_sub_I_smul_eq_unitaryConj hW.isHermitian (α - 1)
  have h2 := real_smul_one_add_I_smul_eq_unitaryConj hW.isHermitian α
  rw [h1, h2, inv_unitaryConj_diagonal _ fun _ ↦ real_add_I_mul_ne_zero hα_ne,
    unitaryConj_diagonal_mul, l2_opNorm_unitaryConj_diagonal, l2_opNorm_pi_eq_iSup]
  simp_rw [Pi.mul_apply, norm_methodIII_sub_add_scalar]
  exact posDef_iSup_monotone_eigenvalue hW
    (fun x ↦ Real.sqrt (((α - 1) ^ 2 + x ^ 2) / (α ^ 2 + x ^ 2)))
    fun _ _ hx hxy ↦ methodIII_scalar_mono hα hx.le hxy

/-- Exact `ℓ²` operator norm of `((α - 1) I + i W)(α I - i W)⁻¹` for Hermitian positive
definite `W` and `1 ≤ α`. -/
theorem l2_opNorm_methodIII_add_sub_factor [Nonempty n] {W : Matrix n n ℂ} (hW : W.PosDef)
    {α : ℝ} (hα : 1 ≤ α) :
    ‖(((α - 1 : ℝ) : ℂ) • 1 + Complex.I • W) * ((α : ℂ) • 1 - Complex.I • W)⁻¹‖ =
      Real.sqrt (((α - 1) ^ 2 + ‖W‖ ^ 2) / (α ^ 2 + ‖W‖ ^ 2)) := by
  have hα_ne : α ≠ 0 := by linarith
  have h1 := real_smul_one_add_I_smul_eq_unitaryConj hW.isHermitian (α - 1)
  have h2 := real_smul_one_sub_I_smul_eq_unitaryConj hW.isHermitian α
  rw [h1, h2, inv_unitaryConj_diagonal _ fun _ ↦ real_sub_I_mul_ne_zero hα_ne,
    unitaryConj_diagonal_mul, l2_opNorm_unitaryConj_diagonal, l2_opNorm_pi_eq_iSup]
  simp_rw [Pi.mul_apply, norm_methodIII_add_sub_scalar]
  exact posDef_iSup_monotone_eigenvalue hW
    (fun x ↦ Real.sqrt (((α - 1) ^ 2 + x ^ 2) / (α ^ 2 + x ^ 2)))
    fun _ _ hx hxy ↦ methodIII_scalar_mono hα hx.le hxy

/-- Upper bound on the `ℓ²` operator norm of the similarity-transformed Method III iteration
matrix for `1 ≤ α` (line 331). -/
theorem l2_opNorm_methodIII_hat_le [Nonempty n] {W₁ W₂ : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) {α : ℝ} (hα : 1 ≤ α) :
    ‖((((α - 1 : ℝ) : ℂ) • 1 - Complex.I • W₂) * ((α : ℂ) • 1 + Complex.I • W₂)⁻¹) *
        ((((α - 1 : ℝ) : ℂ) • 1 + Complex.I • W₁) * ((α : ℂ) • 1 - Complex.I • W₁)⁻¹)‖ ≤
      Real.sqrt (((α - 1) ^ 2 + ‖W₂‖ ^ 2) / (α ^ 2 + ‖W₂‖ ^ 2)) *
        Real.sqrt (((α - 1) ^ 2 + ‖W₁‖ ^ 2) / (α ^ 2 + ‖W₁‖ ^ 2)) := by
  calc ‖((((α - 1 : ℝ) : ℂ) • 1 - Complex.I • W₂) * ((α : ℂ) • 1 + Complex.I • W₂)⁻¹) *
          ((((α - 1 : ℝ) : ℂ) • 1 + Complex.I • W₁) * ((α : ℂ) • 1 - Complex.I • W₁)⁻¹)‖
      ≤ ‖(((α - 1 : ℝ) : ℂ) • 1 - Complex.I • W₂) * ((α : ℂ) • 1 + Complex.I • W₂)⁻¹‖ *
          ‖(((α - 1 : ℝ) : ℂ) • 1 + Complex.I • W₁) * ((α : ℂ) • 1 - Complex.I • W₁)⁻¹‖ :=
            Matrix.l2_opNorm_mul _ _
    _ = Real.sqrt (((α - 1) ^ 2 + ‖W₂‖ ^ 2) / (α ^ 2 + ‖W₂‖ ^ 2)) *
          Real.sqrt (((α - 1) ^ 2 + ‖W₁‖ ^ 2) / (α ^ 2 + ‖W₁‖ ^ 2)) := by
            rw [l2_opNorm_methodIII_sub_add_factor hW₂ hα,
              l2_opNorm_methodIII_add_sub_factor hW₁ hα]

/-- The Method III contraction bound is strictly less than `1` for all `1 ≤ α`. -/
theorem methodIII_hat_bound_lt_one (W₁ W₂ : Matrix n n ℂ) {α : ℝ} (hα : 1 ≤ α) :
    Real.sqrt (((α - 1) ^ 2 + ‖W₂‖ ^ 2) / (α ^ 2 + ‖W₂‖ ^ 2)) *
      Real.sqrt (((α - 1) ^ 2 + ‖W₁‖ ^ 2) / (α ^ 2 + ‖W₁‖ ^ 2)) < 1 := by
  have h1_lt : Real.sqrt (((α - 1) ^ 2 + ‖W₁‖ ^ 2) / (α ^ 2 + ‖W₁‖ ^ 2)) < 1 := by
    calc Real.sqrt (((α - 1) ^ 2 + ‖W₁‖ ^ 2) / (α ^ 2 + ‖W₁‖ ^ 2))
        < Real.sqrt 1 := by
            refine Real.sqrt_lt_sqrt (by positivity) ?_
            have hden : 0 < α ^ 2 + ‖W₁‖ ^ 2 := by nlinarith [norm_nonneg W₁]
            rw [div_lt_one hden]
            nlinarith
      _ = 1 := Real.sqrt_one
  have h2_lt : Real.sqrt (((α - 1) ^ 2 + ‖W₂‖ ^ 2) / (α ^ 2 + ‖W₂‖ ^ 2)) < 1 := by
    calc Real.sqrt (((α - 1) ^ 2 + ‖W₂‖ ^ 2) / (α ^ 2 + ‖W₂‖ ^ 2))
        < Real.sqrt 1 := by
            refine Real.sqrt_lt_sqrt (by positivity) ?_
            have hden : 0 < α ^ 2 + ‖W₂‖ ^ 2 := by nlinarith [norm_nonneg W₂]
            rw [div_lt_one hden]
            nlinarith
      _ = 1 := Real.sqrt_one
  have h1_nonneg : 0 ≤ Real.sqrt (((α - 1) ^ 2 + ‖W₁‖ ^ 2) / (α ^ 2 + ‖W₁‖ ^ 2)) :=
    Real.sqrt_nonneg _
  have h2_nonneg : 0 ≤ Real.sqrt (((α - 1) ^ 2 + ‖W₂‖ ^ 2) / (α ^ 2 + ‖W₂‖ ^ 2)) :=
    Real.sqrt_nonneg _
  nlinarith

/-- Algebraic decomposition and `≤ 1` bound for the one-sided Method III squared factor
`((α - 1)² + c²) / (α² + c²)` when `1 ≤ α` (line 335). -/
theorem methodIII_one_sided_bound_sq {α c : ℝ} (hα : 1 ≤ α) :
    ((α - 1) ^ 2 + c ^ 2) / (α ^ 2 + c ^ 2) = 1 - (2 * α - 1) / (α ^ 2 + c ^ 2) ∧
      ((α - 1) ^ 2 + c ^ 2) / (α ^ 2 + c ^ 2) ≤ 1 := by
  have hden : 0 < α ^ 2 + c ^ 2 := by nlinarith
  have heq : ((α - 1) ^ 2 + c ^ 2) / (α ^ 2 + c ^ 2) =
      1 - (2 * α - 1) / (α ^ 2 + c ^ 2) := by
    field_simp [hden.ne']
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hnum : 0 ≤ 2 * α - 1 := by linarith
  have hfrac : 0 ≤ (2 * α - 1) / (α ^ 2 + c ^ 2) := div_nonneg hnum hden.le
  linarith

/-- The optimal Method III parameter `α₀ = 1/2 + √(1/4 + c²)` satisfies `1 ≤ α₀`. -/
theorem one_le_methodIII_minimizer (c : ℝ) :
    1 ≤ 1 / 2 + Real.sqrt (1 / 4 + c ^ 2) := by
  have h14 : (1 : ℝ) / 4 ≤ 1 / 4 + c ^ 2 := by nlinarith
  have hsqrt : (1 : ℝ) / 2 ≤ Real.sqrt (1 / 4 + c ^ 2) := by
    have hhalf : (1 : ℝ) / 2 = Real.sqrt (1 / 4) := by
      rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hhalf]
    exact Real.sqrt_le_sqrt h14
  linarith

/-- Global minimization of `1 - (2α - 1)/(α² + c²)` at `α₀ = 1/2 + √(1/4 + c²)` for all `α : ℝ`
(repairing the `1/2` radicand typo in `OA-MP-DKS.tex`, line 337). -/
theorem methodIII_minimizer_le (c α : ℝ) :
    let α₀ := 1 / 2 + Real.sqrt (1 / 4 + c ^ 2)
    1 - (2 * α₀ - 1) / (α₀ ^ 2 + c ^ 2) ≤ 1 - (2 * α - 1) / (α ^ 2 + c ^ 2) := by
  intro α₀
  set r := Real.sqrt (1 / 4 + c ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
  have hr_sq : r ^ 2 = 1 / 4 + c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hα₀_val : (2 * α₀ - 1) / (α₀ ^ 2 + c ^ 2) = 2 / (1 + 2 * r) := by
    have hnum : 2 * α₀ - 1 = 2 * r := by
      simp only [α₀]
      ring
    have hden : α₀ ^ 2 + c ^ 2 = r * (1 + 2 * r) := by
      simp only [α₀]
      nlinarith [hr_sq]
    rw [hnum, hden]
    have h12r : (1 + 2 * r) ≠ 0 := by linarith
    field_simp [hr_pos.ne', h12r]
  rw [hα₀_val]
  suffices h : (2 * α - 1) / (α ^ 2 + c ^ 2) ≤ 2 / (1 + 2 * r) by linarith
  by_cases hden : α ^ 2 + c ^ 2 = 0
  · rw [hden, div_zero]
    positivity
  · have hden_pos : 0 < α ^ 2 + c ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hden)
    have h12r_pos : 0 < 1 + 2 * r := by linarith
    rw [div_le_div_iff₀ hden_pos h12r_pos]
    have hsq := sq_nonneg (α - (1 / 2 + r))
    nlinarith [hr_sq]

end MethodIIINormBounds

end Papers.arxiv_2110_00537
