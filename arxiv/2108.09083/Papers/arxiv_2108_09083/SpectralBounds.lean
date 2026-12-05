module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varsha S. Kulkarni, "A Theoretical Analysis
   of the Stationarity of an Unrestricted Autoregression Process", arXiv:2108.09083,
   https://arxiv.org/abs/2108.09083. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_09083.Defs
import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning

/-!
# Spectral Bounds and Bauer–Fike Eigenvalue Localization

This module establishes the similarity reduction, spectral decomposition, eigenvector
condition-number bounds, Bauer–Fike perturbation disks, Lemma 2 eigenvalue intervals, and
determinant lower-bound positivity for the geometrically discounted unrestricted AR(`k`)
process in Varsha S. Kulkarni, *A Theoretical Analysis of the Stationarity of an Unrestricted
Autoregression Process* (`arXiv:2108.09083`, Section 3):

- `similarity_conj_unperturbedBlockMat` and `lowerTriOnes_add_transpose`: similarity reduction
  of `unperturbedBlockMat m` to upper block-triangular form with top-left block
  `L_m + L_mᵀ = I_m + J_m`.
- `canonicalEigenvectorMat_isUnit`, `one_le_eigenvectorCondFactor`, and `eigenvectorCondFactor_one`:
  invertibility of the canonical eigenvector matrix `canonicalEigenvectorMat m` for `1 ≤ m`, the
  lower bound `1 ≤ eigenvectorCondFactor m`, and the unitary identity `eigenvectorCondFactor 1 = 1`.
- `l2_opNorm_perturbationMat_le` and `perturbation_eigenvalue_disk_of_diag`: Frobenius operator-norm
  bound `‖(perturbationMat k δ).map (algebraMap ℝ ℂ)‖ ≤ frobeniusRadius k δ` and Bauer–Fike
  eigenvalue localization disks of radius `perturbationRadius k δ`.
- `lemma2_eigenvalue_bounds_of_disk` and `lemma2_real_eigenvalue_bounds_of_disk`: complex disk
  and real-part interval bounds for the eigenvalues of `A_k = β (v_k + R_k) + (1 - β) I`.
- `schur_det_lower_bound_pos`: positivity of the lower-bound product
  `((k - κ_k(δ)) β + 1) (1 - κ_k(δ) β)^(k - 1) (1 - (κ_k(δ) + 1) β)^k` for
  `0 < β < 1 / (κ_k(δ) + 1)`.

## Main declarations

- `Papers.arxiv_2108_09083.similarity_conj_unperturbedBlockMat`
- `Papers.arxiv_2108_09083.lowerTriOnes_add_transpose`
- `Papers.arxiv_2108_09083.canonicalEigenvectorMat_isUnit`
- `Papers.arxiv_2108_09083.one_le_eigenvectorCondFactor`
- `Papers.arxiv_2108_09083.eigenvectorCondFactor_one`
- `Papers.arxiv_2108_09083.l2_opNorm_perturbationMat_le`
- `Papers.arxiv_2108_09083.perturbation_eigenvalue_disk_of_diag`
- `Papers.arxiv_2108_09083.lemma2_eigenvalue_bounds_of_disk`
- `Papers.arxiv_2108_09083.lemma2_real_eigenvalue_bounds_of_disk`
- `Papers.arxiv_2108_09083.schur_det_lower_bound_pos`

## Source correspondence

- `paper.tex`, Section 3, Lemma 2 (Eqs. 8–11) and proof.
-/

namespace Papers.arxiv_2108_09083

open Matrix
open scoped Matrix.Norms.L2Operator

public section

/-! ### Similarity Reduction of the Unperturbed Block Matrix -/

/-- Similarity transformation `ζ⁻¹ * v_m * ζ = [[L_m + L_mᵀ, L_mᵀ], [0, 0]]` reducing the
unperturbed block matrix `unperturbedBlockMat m` to block upper-triangular form. -/
theorem similarity_conj_unperturbedBlockMat (m : ℕ) :
    let ζ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 1 1
    let ζInv : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) 0 (-1) 1
    ζInv * ζ = 1 ∧ ζ * ζInv = 1 ∧
      ζInv * unperturbedBlockMat m * ζ =
        Matrix.fromBlocks (lowerTriOnes m + (lowerTriOnes m)ᵀ) (lowerTriOnes m)ᵀ 0 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp
  · rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp
  · rw [unperturbedBlockMat_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp

/-- Identity `L_m + L_mᵀ = I_m + J_m`, where `J_m` is the `m × m` all-ones matrix. -/
theorem lowerTriOnes_add_transpose (m : ℕ) :
    lowerTriOnes m + (lowerTriOnes m)ᵀ = 1 + Matrix.of (fun (_ _ : Fin m) ↦ (1 : ℝ)) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, lowerTriOnes_apply, Matrix.one_apply,
    Matrix.of_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · have hfin : i = j := Fin.ext hij
    subst hfin
    simp
  · have hfin : i ≠ j := fun h ↦ hij (congrArg Fin.val h)
    simp only [hfin, ↓reduceIte, zero_add]
    by_cases hji : (j : ℕ) ≤ (i : ℕ)
    · have hnot : ¬ (i : ℕ) ≤ (j : ℕ) := by omega
      simp [hji, hnot]
    · have hle : (i : ℕ) ≤ (j : ℕ) := by omega
      simp [hji, hle]

/-! ### Invertibility and Condition Number of the Canonical Eigenvector Matrix -/

private theorem upperEigBlock_apply (m : ℕ) (i j : Fin m) :
    upperEigBlock m i j =
      if (j : ℕ) = 0 then 1
      else if (i : ℕ) = 0 then -1
      else if i = j then 1
      else 0 :=
  rfl

private theorem upperRightShear_def (m : ℕ) :
    upperRightShear m =
      (1 - ((m : ℂ) + 1)⁻¹ • Matrix.of (fun (_ _ : Fin m) ↦ (1 : ℂ))) *
        (lowerTriOnes m)ᵀ.map (algebraMap ℝ ℂ) :=
  rfl

private theorem unitaryEigOne_apply (m : ℕ) (a b : Fin m ⊕ Fin m) :
    unitaryEigOne m a b =
      let s : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
      match a, b with
      | Sum.inl _, Sum.inl _ => s
      | Sum.inl _, Sum.inr _ => s
      | Sum.inr _, Sum.inl _ => s
      | Sum.inr _, Sum.inr _ => -s :=
  rfl

private noncomputable def upperEigBlockInv (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun (i j : Fin m) ↦
    if (i : ℕ) = 0 then ((m : ℂ))⁻¹
    else if (j : ℕ) = 0 then -((m : ℂ))⁻¹
    else (if i = j then (1 : ℂ) else 0) - ((m : ℂ))⁻¹

private theorem upperEigBlock_mul_upperEigBlockInv {m : ℕ} (hm : 1 ≤ m) :
    upperEigBlock m * upperEigBlockInv m = 1 := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi0 : (i : ℕ) = 0
  · have hrow : ∀ j : Fin m, upperEigBlock m i j = if (j : ℕ) = 0 then 1 else -1 := by
      intro j
      rw [upperEigBlock_apply]
      by_cases hj0 : (j : ℕ) = 0 <;> simp [hi0, hj0]
    simp_rw [hrow]
    by_cases hk0 : (k : ℕ) = 0
    · have hik : i = k := Fin.ext (hi0.trans hk0.symm)
      simp only [hik, ↓reduceIte]
      have hterm : ∀ j : Fin m,
          (if (j : ℕ) = 0 then (1 : ℂ) else -1) * upperEigBlockInv m j k = ((m : ℂ))⁻¹ := by
        intro j
        by_cases hj0 : (j : ℕ) = 0
        · simp [upperEigBlockInv, hj0]
        · simp [upperEigBlockInv, hj0, hk0]
      simp_rw [hterm]
      simp [mul_inv_cancel₀ hm_ne]
    · have hik : i ≠ k := fun h ↦ hk0 ((congrArg Fin.val h).symm.trans hi0)
      simp only [hik, ↓reduceIte]
      have hterm : ∀ j : Fin m,
          (if (j : ℕ) = 0 then (1 : ℂ) else -1) * upperEigBlockInv m j k =
            ((m : ℂ))⁻¹ - if j = k then 1 else 0 := by
        intro j
        by_cases hj0 : (j : ℕ) = 0
        · have hjk : j ≠ k := fun h ↦ hk0 ((congrArg Fin.val h).symm.trans hj0)
          simp [upperEigBlockInv, hj0, hjk]
        · simp [upperEigBlockInv, hj0, hk0]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib]
      simp [mul_inv_cancel₀ hm_ne]
  · let i0 : Fin m := ⟨0, by omega⟩
    have hi_ne_i0 : i ≠ i0 := fun h ↦ hi0 (congrArg Fin.val h)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have hrest :
        ∑ j ∈ Finset.univ.erase i0, upperEigBlock m i j * upperEigBlockInv m j k =
          upperEigBlockInv m i k := by
      rw [Finset.sum_eq_single i]
      · simp [upperEigBlock_apply, hi0]
      · intro j hj_mem hji
        have hj0 : (j : ℕ) ≠ 0 := fun h ↦
          (Finset.mem_erase.mp hj_mem).1 (Fin.ext h)
        simp [upperEigBlock_apply, hi0, hj0, hji.symm]
      · intro hi_not
        exact False.elim (hi_not (Finset.mem_erase.mpr ⟨hi_ne_i0, Finset.mem_univ i⟩))
    rw [hrest]
    have hi0_term : upperEigBlock m i i0 * upperEigBlockInv m i0 k = ((m : ℂ))⁻¹ := by
      simp [upperEigBlock_apply, upperEigBlockInv, i0]
    rw [hi0_term]
    by_cases hk0 : (k : ℕ) = 0
    · have hik : i ≠ k := fun h ↦ hi0 ((congrArg Fin.val h).trans hk0)
      simp [upperEigBlockInv, hi0, hk0, hik]
    · simp [upperEigBlockInv, hi0, hk0]

private theorem upperEigBlockInv_mul_upperEigBlock {m : ℕ} (hm : 1 ≤ m) :
    upperEigBlockInv m * upperEigBlock m = 1 := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hk0 : (k : ℕ) = 0
  · have hcol : ∀ j : Fin m, upperEigBlock m j k = 1 := by
      intro j
      simp [upperEigBlock_apply, hk0]
    simp_rw [hcol, mul_one]
    by_cases hi0 : (i : ℕ) = 0
    · have hik : i = k := Fin.ext (hi0.trans hk0.symm)
      simp only [hik, ↓reduceIte]
      simp [upperEigBlockInv, hk0, mul_inv_cancel₀ hm_ne]
    · have hik : i ≠ k := fun h ↦ hi0 ((congrArg Fin.val h).trans hk0)
      simp only [hik, ↓reduceIte]
      have hterm : ∀ j : Fin m,
          upperEigBlockInv m i j = (if i = j then (1 : ℂ) else 0) - ((m : ℂ))⁻¹ := by
        intro j
        by_cases hj0 : (j : ℕ) = 0
        · have hij : i ≠ j := fun h ↦ hi0 ((congrArg Fin.val h).trans hj0)
          simp [upperEigBlockInv, hi0, hj0, hij]
        · simp [upperEigBlockInv, hi0, hj0]
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib]
      simp [mul_inv_cancel₀ hm_ne]
  · let j0 : Fin m := ⟨0, by omega⟩
    have hk_ne_j0 : k ≠ j0 := fun h ↦ hk0 (congrArg Fin.val h)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j0)]
    have hrest :
        ∑ j ∈ Finset.univ.erase j0, upperEigBlockInv m i j * upperEigBlock m j k =
          upperEigBlockInv m i k := by
      rw [Finset.sum_eq_single k]
      · simp [upperEigBlock_apply, hk0]
      · intro j hj_mem hjk
        have hj0 : (j : ℕ) ≠ 0 := fun h ↦
          (Finset.mem_erase.mp hj_mem).1 (Fin.ext h)
        simp [upperEigBlock_apply, hk0, hj0, hjk]
      · intro hk_not
        exact False.elim (hk_not (Finset.mem_erase.mpr ⟨hk_ne_j0, Finset.mem_univ k⟩))
    rw [hrest]
    have hj0_term : upperEigBlockInv m i j0 * upperEigBlock m j0 k = -upperEigBlockInv m i j0 := by
      simp [upperEigBlock_apply, j0, hk0]
    rw [hj0_term]
    by_cases hi0 : (i : ℕ) = 0
    · have hik : i ≠ k := fun h ↦ hk0 ((congrArg Fin.val h).symm.trans hi0)
      simp [upperEigBlockInv, hi0, j0, hik]
    · simp [upperEigBlockInv, hi0, hk0, j0]

/-- Column eigenvectors of `I_m + J_m` given by `upperEigBlock m`:
`(I_m + J_m) * W_m = W_m * diag(m + 1, 1, ..., 1)`. -/
theorem one_add_ones_mul_upperEigBlock {m : ℕ} (hm : 1 ≤ m) :
    (1 + Matrix.of (fun (_ _ : Fin m) ↦ (1 : ℂ))) * upperEigBlock m =
      upperEigBlock m * Matrix.diagonal (fun j : Fin m ↦ unperturbedEigVal m (Sum.inl j)) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  by_cases hj0 : (j : ℕ) = 0
  · have hcol : ∀ r : Fin m, upperEigBlock m r j = 1 := by
      intro r
      simp [upperEigBlock_apply, hj0]
    simp_rw [hcol]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, mul_one,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      unperturbedEigVal_def, hj0]
    ring
  · let i0 : Fin m := ⟨0, by omega⟩
    have hj_ne_i0 : j ≠ i0 := fun h ↦ hj0 (congrArg Fin.val h)
    have hsum_col : ∑ r : Fin m, upperEigBlock m r j = 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
      have hrest : ∑ r ∈ Finset.univ.erase i0, upperEigBlock m r j = 1 := by
        rw [Finset.sum_eq_single j]
        · simp [upperEigBlock_apply, hj0]
        · intro r hr_mem hrj
          have hr0 : (r : ℕ) ≠ 0 := fun h ↦
            (Finset.mem_erase.mp hr_mem).1 (Fin.ext h)
          simp [upperEigBlock_apply, hj0, hr0, hrj]
        · intro hj_not
          exact False.elim (hj_not (Finset.mem_erase.mpr ⟨hj_ne_i0, Finset.mem_univ j⟩))
      rw [hrest]
      simp [upperEigBlock_apply, i0, hj0]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, add_mul,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, hsum_col, add_zero, unperturbedEigVal_def, hj0, mul_one]

/-- Annihilation identity `(I_m + J_m) * S_m = L_mᵀ` for the upper-right shear matrix `S_m`. -/
theorem one_add_ones_mul_upperRightShear (m : ℕ) :
    (1 + Matrix.of (fun (_ _ : Fin m) ↦ (1 : ℂ))) * upperRightShear m =
      (lowerTriOnes m)ᵀ.map (algebraMap ℝ ℂ) := by
  let J : Matrix (Fin m) (Fin m) ℂ := Matrix.of (fun (_ _ : Fin m) ↦ (1 : ℂ))
  have hJJ : J * J = (m : ℂ) • J := by
    ext i j
    simp [J, Matrix.mul_apply]
  have hm1 : (m : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (Nat.succ_ne_zero m)
  rw [upperRightShear_def, ← Matrix.mul_assoc]
  have hinv : (1 + J) * (1 - ((m : ℂ) + 1)⁻¹ • J) = 1 := by
    calc
      (1 + J) * (1 - ((m : ℂ) + 1)⁻¹ • J)
          = 1 + J - ((m : ℂ) + 1)⁻¹ • J - ((m : ℂ) + 1)⁻¹ • (J * J) := by
            ext i j
            simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
              Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply,
              Matrix.smul_apply, smul_eq_mul]
            ring
      _ = 1 + J - ((m : ℂ) + 1)⁻¹ • J - ((m : ℂ) + 1)⁻¹ • ((m : ℂ) • J) := by
            rw [hJJ]
      _ = 1 + (1 - ((m : ℂ) + 1)⁻¹ - ((m : ℂ) + 1)⁻¹ * (m : ℂ)) • J := by
            ext i j
            simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            ring
      _ = 1 := by
            have hcoeff : 1 - ((m : ℂ) + 1)⁻¹ - ((m : ℂ) + 1)⁻¹ * (m : ℂ) = 0 := by
              field_simp [hm1]
              ring
            simp [hcoeff]
  rw [hinv, Matrix.one_mul]

private theorem unitaryEigOne_mem_unitaryGroup :
    unitaryEigOne 1 ∈ Matrix.unitaryGroup (Fin 1 ⊕ Fin 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hs2 : (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = ((1 / 2 : ℝ) : ℂ) := by
    norm_cast
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have h2s2 : (2 : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 1 := by
    rw [hs2]
    push_cast
    norm_num
  ext a b
  rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.star_apply, unitaryEigOne_apply, Matrix.one_apply,
      Complex.star_def, map_neg, Complex.conj_ofReal, reduceCtorEq, ↓reduceIte]
  · linear_combination h2s2
  · ring
  · ring
  · linear_combination h2s2

/-- For every `1 ≤ m`, the canonical eigenvector matrix `canonicalEigenvectorMat m` is
invertible. -/
theorem canonicalEigenvectorMat_isUnit {m : ℕ} (hm : 1 ≤ m) :
    IsUnit (canonicalEigenvectorMat m) := by
  rw [canonicalEigenvectorMat_def]
  split_ifs with hm1
  · subst hm1
    have hmul : unitaryEigOne 1 * star (unitaryEigOne 1) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp unitaryEigOne_mem_unitaryGroup
    have hmul' : star (unitaryEigOne 1) * unitaryEigOne 1 = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp unitaryEigOne_mem_unitaryGroup
    exact ⟨⟨unitaryEigOne 1, star (unitaryEigOne 1), hmul, hmul'⟩, rfl⟩
  · let Z : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 1 1
    let ZInv : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 (-1) 1
    have hZ1 : Z * ZInv = 1 := by
      dsimp only [Z, ZInv]
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      simp
    have hZ2 : ZInv * Z = 1 := by
      dsimp only [Z, ZInv]
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      simp
    have hZ : IsUnit Z := ⟨⟨Z, ZInv, hZ1, hZ2⟩, rfl⟩
    let S : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (-(upperRightShear m)) 0 1
    let SInv : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (upperRightShear m) 0 1
    have hS1 : S * SInv = 1 := by
      dsimp only [S, SInv]
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      simp
    have hS2 : SInv * S = 1 := by
      dsimp only [S, SInv]
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      simp
    have hS : IsUnit S := ⟨⟨S, SInv, hS1, hS2⟩, rfl⟩
    let W : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
      Matrix.fromBlocks (upperEigBlock m) 0 0 (1 : Matrix (Fin m) (Fin m) ℂ)
    let WInv : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
      Matrix.fromBlocks (upperEigBlockInv m) 0 0 1
    have hW1 : W * WInv = 1 := by
      dsimp only [W, WInv]
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      simp [upperEigBlock_mul_upperEigBlockInv hm]
    have hW2 : WInv * W = 1 := by
      dsimp only [W, WInv]
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      simp [upperEigBlockInv_mul_upperEigBlock hm]
    have hW : IsUnit W := ⟨⟨W, WInv, hW1, hW2⟩, rfl⟩
    exact (hZ.mul hS).mul hW

/-- Exact diagonalization of `unperturbedBlockMat m` over `ℂ` by `canonicalEigenvectorMat m`
with eigenvalues `unperturbedEigVal m` (`m + 1`, `1` with multiplicity `m - 1`, and `0` with
multiplicity `m`). -/
theorem unperturbedBlockMat_eq_conj_diagonal {m : ℕ} (hm : 1 ≤ m) :
    (unperturbedBlockMat m).map (algebraMap ℝ ℂ) =
      canonicalEigenvectorMat m * Matrix.diagonal (unperturbedEigVal m) *
        (canonicalEigenvectorMat m)⁻¹ := by
  have hunit := canonicalEigenvectorMat_isUnit hm
  let _ := hunit.invertible
  suffices hmul :
      (unperturbedBlockMat m).map (algebraMap ℝ ℂ) * canonicalEigenvectorMat m =
        canonicalEigenvectorMat m * Matrix.diagonal (unperturbedEigVal m) by
    calc
      (unperturbedBlockMat m).map (algebraMap ℝ ℂ)
          = (unperturbedBlockMat m).map (algebraMap ℝ ℂ) *
              (canonicalEigenvectorMat m * (canonicalEigenvectorMat m)⁻¹) := by
            rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
      _ = ((unperturbedBlockMat m).map (algebraMap ℝ ℂ) * canonicalEigenvectorMat m) *
            (canonicalEigenvectorMat m)⁻¹ := by
            rw [Matrix.mul_assoc]
      _ = canonicalEigenvectorMat m * Matrix.diagonal (unperturbedEigVal m) *
            (canonicalEigenvectorMat m)⁻¹ := by
            rw [hmul]
  rw [canonicalEigenvectorMat_def]
  split_ifs with hm1
  · subst hm1
    ext a b
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, unitaryEigOne_apply, unperturbedEigVal_def]
    all_goals ring
  · let Lℂ : Matrix (Fin m) (Fin m) ℂ := (lowerTriOnes m).map (algebraMap ℝ ℂ)
    let Jℂ : Matrix (Fin m) (Fin m) ℂ := Matrix.of (fun (_ _ : Fin m) ↦ (1 : ℂ))
    have hVℂ : (unperturbedBlockMat m).map (algebraMap ℝ ℂ) =
        Matrix.fromBlocks Lℂ Lℂᵀ Lℂ Lℂᵀ := by
      ext a b
      rcases a with i | i <;> rcases b with j | j <;> simp [Lℂ]
    have hLL : Lℂ + Lℂᵀ = 1 + Jℂ := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Lℂ, Jℂ]
      · have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
        by_cases hji : (j : ℕ) ≤ (i : ℕ)
        · have hij' : ¬ (i : ℕ) ≤ (j : ℕ) := by omega
          simp [Lℂ, Jℂ, hij, hji, hij']
        · have hij' : (i : ℕ) ≤ (j : ℕ) := by omega
          simp [Lℂ, Jℂ, hij, hji, hij']
    let Z : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 1 1
    let ZInv : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) 0 (-1) 1
    let S : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
      Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) ℂ) (-(upperRightShear m)) 0 1
    let W : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
      Matrix.fromBlocks (upperEigBlock m) 0 0 (1 : Matrix (Fin m) (Fin m) ℂ)
    let D : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℂ :=
      Matrix.fromBlocks
        (Matrix.diagonal (fun j : Fin m ↦ unperturbedEigVal m (Sum.inl j))) 0 0 0
    have hZInvZ : ZInv * Z = 1 := by
      dsimp only [Z, ZInv]
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      simp
    have hZZInv : Z * ZInv = 1 := by
      dsimp only [Z, ZInv]
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      simp
    have hZVC : ZInv * (unperturbedBlockMat m).map (algebraMap ℝ ℂ) * Z =
        Matrix.fromBlocks (1 + Jℂ) Lℂᵀ 0 0 := by
      rw [hVℂ]
      dsimp only [ZInv, Z]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [hLL]
    have hCSW : Matrix.fromBlocks (1 + Jℂ) Lℂᵀ 0 0 * (S * W) = S * W * D := by
      have hSW : S * W =
          Matrix.fromBlocks (upperEigBlock m) (-(upperRightShear m)) 0 1 := by
        dsimp only [S, W]
        rw [Matrix.fromBlocks_multiply]
        simp
      have hWD : W * D =
          Matrix.fromBlocks
            (upperEigBlock m *
              Matrix.diagonal (fun j : Fin m ↦ unperturbedEigVal m (Sum.inl j))) 0 0 0 := by
        dsimp only [W, D]
        rw [Matrix.fromBlocks_multiply]
        simp
      rw [Matrix.mul_assoc S W D, hSW, hWD]
      dsimp only [S]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      have h1 := one_add_ones_mul_upperEigBlock hm
      have h2 := one_add_ones_mul_upperRightShear m
      simp only [Jℂ, Lℂ] at h1 h2 ⊢
      simp only [h1, h2, Complex.coe_algebraMap, mul_zero, add_zero, mul_neg, mul_one, zero_mul,
        neg_zero, one_mul, Matrix.fromBlocks_inj, and_self, and_true]
      refine ⟨trivial, ?_⟩
      ext i j
      simp
    have hdiag : Matrix.diagonal (unperturbedEigVal m) = D := by
      ext a b
      rcases a with i | i <;> rcases b with j | j <;>
        simp [D, unperturbedEigVal_def, Matrix.diagonal_apply]
    rw [hdiag]
    calc
      (unperturbedBlockMat m).map (algebraMap ℝ ℂ) * (Z * S * W)
          = (Z * ZInv) * (unperturbedBlockMat m).map (algebraMap ℝ ℂ) * (Z * S * W) := by
            rw [hZZInv, Matrix.one_mul]
      _ = Z * ((ZInv * (unperturbedBlockMat m).map (algebraMap ℝ ℂ) * Z) * (S * W)) := by
            simp only [Matrix.mul_assoc]
      _ = Z * (Matrix.fromBlocks (1 + Jℂ) Lℂᵀ 0 0 * (S * W)) := by
            rw [hZVC]
      _ = Z * (S * W * D) := by
            rw [hCSW]
      _ = Z * S * W * D := by
            simp only [Matrix.mul_assoc]

/-- For every `1 ≤ m`, the condition-number factor satisfies `1 ≤ eigenvectorCondFactor m`. -/
theorem one_le_eigenvectorCondFactor {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ eigenvectorCondFactor m := by
  have : Nonempty (Fin m ⊕ Fin m) := ⟨Sum.inl ⟨0, by omega⟩⟩
  rw [eigenvectorCondFactor_def]
  exact Matrix.one_le_l2CondNumber (canonicalEigenvectorMat_isUnit hm)

/-- For `m = 1`, the canonical eigenvector matrix is unitary and hence
`eigenvectorCondFactor 1 = 1`. -/
theorem eigenvectorCondFactor_one : eigenvectorCondFactor 1 = 1 := by
  rw [eigenvectorCondFactor_def, canonicalEigenvectorMat_def]
  simp only [↓reduceIte]
  exact Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup unitaryEigOne_mem_unitaryGroup

/-! ### Bauer–Fike Perturbation Disks and Lemma 2 Eigenvalue Bounds -/

/-- The `ℓ²` operator norm of the complexified perturbation matrix is bounded above by the
Frobenius radius `frobeniusRadius k δ`. -/
theorem l2_opNorm_perturbationMat_le (k : ℕ) (δ : ℝ) :
    ‖(perturbationMat k δ).map (algebraMap ℝ ℂ)‖ ≤ frobeniusRadius k δ := by
  have hbound :=
    (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul
      ((perturbationMat k δ).map (algebraMap ℝ ℂ))).1
  have hsum :
      (∑ i : Fin k ⊕ Fin k, ∑ j : Fin k ⊕ Fin k,
        ‖((perturbationMat k δ).map (algebraMap ℝ ℂ)) i j‖ ^ 2) =
        ∑ i : Fin k ⊕ Fin k, ∑ j : Fin k ⊕ Fin k, (perturbationMat k δ i j) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.map_apply]
  rw [frobeniusRadius_def, ← hsum]
  exact hbound

/-- Bauer–Fike perturbation disk (`paper.tex:220-226`): given the diagonalization of
`unperturbedBlockMat k` via `canonicalEigenvectorMat k`, every eigenvalue `μ` of
`(unperturbedBlockMat k + perturbationMat k δ).map (algebraMap ℝ ℂ)` lies within distance
`perturbationRadius k δ` of at least one unperturbed eigenvalue `unperturbedEigVal k i`. -/
theorem perturbation_eigenvalue_disk_of_diag {k : ℕ} (δ : ℝ)
    (hdiag : (unperturbedBlockMat k).map (algebraMap ℝ ℂ) =
      canonicalEigenvectorMat k * Matrix.diagonal (unperturbedEigVal k) *
        (canonicalEigenvectorMat k)⁻¹)
    (hunit : IsUnit (canonicalEigenvectorMat k))
    {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((unperturbedBlockMat k + perturbationMat k δ).map (algebraMap ℝ ℂ))) μ) :
    ∃ i : Fin k ⊕ Fin k, ‖μ - unperturbedEigVal k i‖ ≤ perturbationRadius k δ := by
  have hmap :
      (unperturbedBlockMat k + perturbationMat k δ).map (algebraMap ℝ ℂ) =
        (unperturbedBlockMat k).map (algebraMap ℝ ℂ) +
          (perturbationMat k δ).map (algebraMap ℝ ℂ) := by
    ext i j
    simp
  rw [hmap] at hμ
  obtain ⟨i, hi⟩ :=
    Matrix.exists_norm_sub_le_l2CondNumber_mul_of_hasEigenvalue hunit hdiag hμ
  refine ⟨i, hi.trans ?_⟩
  rw [perturbationRadius_def, mul_comm, ← eigenvectorCondFactor_def]
  exact mul_le_mul_of_nonneg_right (l2_opNorm_perturbationMat_le k δ)
    (eigenvectorCondFactor_nonneg k)

/-- Complex disk localization (`Lemma 2`, `paper.tex:280-288`) for the eigenvalues of
`A_k = β (v_k + R_k) + (1 - β) I` given the Bauer–Fike disk bound for `v_k + R_k`. -/
theorem lemma2_eigenvalue_bounds_of_disk {k : ℕ} {β δ : ℝ} (hβ : 0 ≤ β)
    (hdisk : ∀ {μ : ℂ},
      Module.End.HasEigenvalue
        (Matrix.toLin' ((unperturbedBlockMat k + perturbationMat k δ).map (algebraMap ℝ ℂ))) μ →
      ∃ i : Fin k ⊕ Fin k, ‖μ - unperturbedEigVal k i‖ ≤ perturbationRadius k δ)
    {lam : ℂ}
    (hlam : Module.End.HasEigenvalue
      (Matrix.toLin' ((β • (unperturbedBlockMat k + perturbationMat k δ) +
        (1 - β) • (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ)).map (algebraMap ℝ ℂ))) lam) :
    ‖lam - (((k : ℂ) * β + 1) : ℂ)‖ ≤ perturbationRadius k δ * β ∨
      ‖lam - 1‖ ≤ perturbationRadius k δ * β ∨
      ‖lam - (1 - (β : ℂ))‖ ≤ perturbationRadius k δ * β := by
  set V : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ :=
    (unperturbedBlockMat k + perturbationMat k δ).map (algebraMap ℝ ℂ)
  set A : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ :=
    (β • (unperturbedBlockMat k + perturbationMat k δ) +
      (1 - β) • (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ)).map (algebraMap ℝ ℂ)
  have hA :
      A = (β : ℂ) • V + ((1 - β : ℝ) : ℂ) • (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ) := by
    ext a b
    by_cases hab : a = b <;> simp [A, V, hab]
  obtain ⟨v, hv_eig, hv_ne⟩ := hlam.exists_hasEigenvector
  have hAv : A *ᵥ v = lam • v := by
    simpa [Module.End.mem_eigenspace_iff] using hv_eig
  by_cases hβ0 : β = 0
  · subst hβ0
    have h1v : (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℂ) *ᵥ v = lam • v := by
      simpa [hA] using hAv
    rw [Matrix.one_mulVec] at h1v
    have hlam1 : lam = 1 := by
      by_contra hne
      apply hv_ne
      ext a
      have ha : v a = lam * v a := congrFun h1v a
      have hfac : (1 - lam) * v a = 0 := by linear_combination ha
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (Ne.symm hne))
    right
    left
    simp [hlam1]
  · have hβc_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0
    let μ : ℂ := (lam - ((1 - β : ℝ) : ℂ)) * (β : ℂ)⁻¹
    have hVv : V *ᵥ v = μ • v := by
      ext a
      have ha : ((β : ℂ) • V + ((1 - β : ℝ) : ℂ) • 1) *ᵥ v = lam • v := by
        simpa [hA] using hAv
      have ha_entry :
          (β : ℂ) * (V *ᵥ v) a + ((1 - β : ℝ) : ℂ) * v a = lam * v a := by
        simpa [Matrix.add_mulVec, Matrix.smul_mulVec] using congrFun ha a
      simp only [Pi.smul_apply, smul_eq_mul, μ]
      calc
        (V *ᵥ v) a = (β : ℂ)⁻¹ * ((β : ℂ) * (V *ᵥ v) a) := by
          rw [inv_mul_cancel_left₀ hβc_ne]
        _ = (β : ℂ)⁻¹ * (lam * v a - ((1 - β : ℝ) : ℂ) * v a) := by
          congr 1
          linear_combination ha_entry
        _ = (lam - ((1 - β : ℝ) : ℂ)) * (β : ℂ)⁻¹ * v a := by
          ring
    have hμ : Module.End.HasEigenvalue (Matrix.toLin' V) μ := by
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hv_ne⟩
      rw [Module.End.mem_eigenspace_iff]
      simpa using hVv
    obtain ⟨i, hi⟩ := hdisk hμ
    have hscaled : ‖(β : ℂ) * (μ - unperturbedEigVal k i)‖ ≤ perturbationRadius k δ * β := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβ, mul_comm]
      exact mul_le_mul_of_nonneg_right hi hβ
    have hshift :
        (β : ℂ) * (μ - unperturbedEigVal k i) =
          lam - ((β : ℂ) * unperturbedEigVal k i + 1 - (β : ℂ)) := by
      simp only [μ, Complex.ofReal_sub, Complex.ofReal_one]
      calc
        (β : ℂ) * ((lam - (1 - (β : ℂ))) * (β : ℂ)⁻¹ - unperturbedEigVal k i)
            = ((β : ℂ) * (β : ℂ)⁻¹) * (lam - (1 - (β : ℂ))) -
                (β : ℂ) * unperturbedEigVal k i := by ring
        _ = lam - ((β : ℂ) * unperturbedEigVal k i + 1 - (β : ℂ)) := by
            rw [mul_inv_cancel₀ hβc_ne, one_mul]
            ring
    rw [hshift] at hscaled
    rcases i with j | j
    · by_cases hj0 : (j : ℕ) = 0
      · left
        have heig : unperturbedEigVal k (Sum.inl j) = (k : ℂ) + 1 := by
          simp [unperturbedEigVal_def, hj0]
        rw [heig] at hscaled
        convert hscaled using 2
        ring
      · right
        left
        have heig : unperturbedEigVal k (Sum.inl j) = 1 := by
          simp [hj0]
        rw [heig] at hscaled
        convert hscaled using 2
        ring
    · right
      right
      rw [unperturbedEigVal_inr] at hscaled
      convert hscaled using 2
      ring

/-- Real-part interval corollary (`Lemma 2`, `paper.tex:282-287`): every eigenvalue `lam` of
`A_k = β (v_k + R_k) + (1 - β) I` has real part lying in one of the three real intervals
`[(k - κ_k(δ)) β + 1, (k + κ_k(δ)) β + 1]`, `[1 - κ_k(δ) β, 1 + κ_k(δ) β]`, or
`[1 - (κ_k(δ) + 1) β, 1 + (κ_k(δ) - 1) β]`. -/
theorem lemma2_real_eigenvalue_bounds_of_disk {k : ℕ} {β δ : ℝ} (hβ : 0 ≤ β)
    (hdisk : ∀ {μ : ℂ},
      Module.End.HasEigenvalue
        (Matrix.toLin' ((unperturbedBlockMat k + perturbationMat k δ).map (algebraMap ℝ ℂ))) μ →
      ∃ i : Fin k ⊕ Fin k, ‖μ - unperturbedEigVal k i‖ ≤ perturbationRadius k δ)
    {lam : ℂ}
    (hlam : Module.End.HasEigenvalue
      (Matrix.toLin' ((β • (unperturbedBlockMat k + perturbationMat k δ) +
        (1 - β) • (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ)).map (algebraMap ℝ ℂ))) lam) :
    (((k : ℝ) - perturbationRadius k δ) * β + 1 ≤ lam.re ∧
        lam.re ≤ ((k : ℝ) + perturbationRadius k δ) * β + 1) ∨
      (1 - perturbationRadius k δ * β ≤ lam.re ∧
        lam.re ≤ 1 + perturbationRadius k δ * β) ∨
      (1 - (perturbationRadius k δ + 1) * β ≤ lam.re ∧
        lam.re ≤ 1 + (perturbationRadius k δ - 1) * β) := by
  have re_bounds_of_norm_sub {c r : ℝ} (h : ‖lam - (c : ℂ)‖ ≤ r) :
      c - r ≤ lam.re ∧ lam.re ≤ c + r := by
    have habs : |lam.re - c| ≤ r := by
      have hre : (lam - (c : ℂ)).re = lam.re - c := by simp
      rw [← hre]
      exact (Complex.abs_re_le_norm (lam - (c : ℂ))).trans h
    rw [abs_le] at habs
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  rcases lemma2_eigenvalue_bounds_of_disk hβ hdisk hlam with h1 | h2 | h3
  · left
    have h1' : ‖lam - (((k : ℝ) * β + 1 : ℝ) : ℂ)‖ ≤ perturbationRadius k δ * β := by
      simpa using h1
    rcases re_bounds_of_norm_sub h1' with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  · right
    left
    have h2' : ‖lam - ((1 : ℝ) : ℂ)‖ ≤ perturbationRadius k δ * β := by
      simpa using h2
    exact re_bounds_of_norm_sub h2'
  · right
    right
    have h3' : ‖lam - ((1 - β : ℝ) : ℂ)‖ ≤ perturbationRadius k δ * β := by
      simpa using h3
    rcases re_bounds_of_norm_sub h3' with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩

/-- Unconditional Bauer–Fike eigenvalue localization (`paper.tex:220-226`) for `1 ≤ k`:
every complex eigenvalue `μ` of `v_k + R_k` lies within distance `κ_k(δ)` of at least one
eigenvalue of `v_k`. -/
theorem perturbation_eigenvalue_disk {k : ℕ} (hk : 1 ≤ k) (δ : ℝ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue
      (Matrix.toLin' ((unperturbedBlockMat k + perturbationMat k δ).map (algebraMap ℝ ℂ))) μ) :
    ∃ i : Fin k ⊕ Fin k, ‖μ - unperturbedEigVal k i‖ ≤ perturbationRadius k δ :=
  perturbation_eigenvalue_disk_of_diag (δ := δ) (unperturbedBlockMat_eq_conj_diagonal hk)
    (canonicalEigenvectorMat_isUnit hk) hμ

/-- Unconditional complex Bauer–Fike eigenvalue disk bounds (`Lemma 2`, `paper.tex:280-288`)
for `1 ≤ k` and `0 ≤ β`. -/
theorem lemma2_eigenvalue_bounds {k : ℕ} (hk : 1 ≤ k) {β δ : ℝ} (hβ : 0 ≤ β) {lam : ℂ}
    (hlam : Module.End.HasEigenvalue
      (Matrix.toLin' ((β • (unperturbedBlockMat k + perturbationMat k δ) +
        (1 - β) • (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ)).map (algebraMap ℝ ℂ))) lam) :
    ‖lam - (((k : ℂ) * (β : ℂ) + 1) : ℂ)‖ ≤ perturbationRadius k δ * β ∨
      ‖lam - 1‖ ≤ perturbationRadius k δ * β ∨
      ‖lam - (1 - (β : ℂ))‖ ≤ perturbationRadius k δ * β :=
  lemma2_eigenvalue_bounds_of_disk hβ (fun hμ ↦ perturbation_eigenvalue_disk hk δ hμ) hlam

/-- Unconditional real-part interval corollary (`Lemma 2`, `paper.tex:282-287`) for `1 ≤ k`
and `0 ≤ β`. -/
theorem lemma2_real_eigenvalue_bounds {k : ℕ} (hk : 1 ≤ k) {β δ : ℝ} (hβ : 0 ≤ β) {lam : ℂ}
    (hlam : Module.End.HasEigenvalue
      (Matrix.toLin' ((β • (unperturbedBlockMat k + perturbationMat k δ) +
        (1 - β) • (1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ)).map (algebraMap ℝ ℂ))) lam) :
    (((k : ℝ) - perturbationRadius k δ) * β + 1 ≤ lam.re ∧
        lam.re ≤ ((k : ℝ) + perturbationRadius k δ) * β + 1) ∨
      (1 - perturbationRadius k δ * β ≤ lam.re ∧
        lam.re ≤ 1 + perturbationRadius k δ * β) ∨
      (1 - (perturbationRadius k δ + 1) * β ≤ lam.re ∧
        lam.re ≤ 1 + (perturbationRadius k δ - 1) * β) :=
  lemma2_real_eigenvalue_bounds_of_disk hβ (fun hμ ↦ perturbation_eigenvalue_disk hk δ hμ) hlam

/-! ### Positivity of the Determinant Lower Bound -/

/-- Positivity of the Lemma 2 determinant lower bound (`paper.tex:362-388`) when
`1 ≤ k`, `0 < β`, and `β < 1 / (perturbationRadius k δ + 1)`. -/
theorem schur_det_lower_bound_pos {k : ℕ} {β δ : ℝ} (hk : 1 ≤ k) (hβ_pos : 0 < β)
    (hβ_lt : β < 1 / (perturbationRadius k δ + 1)) :
    0 < (((k : ℝ) - perturbationRadius k δ) * β + 1) *
      (1 - perturbationRadius k δ * β) ^ (k - 1) *
      (1 - (perturbationRadius k δ + 1) * β) ^ k := by
  have hκ_nonneg : 0 ≤ perturbationRadius k δ := perturbationRadius_nonneg k δ
  have hdenom_pos : 0 < perturbationRadius k δ + 1 := by linarith
  have hprod_lt : (perturbationRadius k δ + 1) * β < 1 := by
    have hlt := (lt_div_iff₀ hdenom_pos).mp hβ_lt
    linarith
  have hfac3 : 0 < 1 - (perturbationRadius k δ + 1) * β := by linarith
  have hfac2 : 0 < 1 - perturbationRadius k δ * β := by nlinarith
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hfac1 : 0 < ((k : ℝ) - perturbationRadius k δ) * β + 1 := by nlinarith
  exact mul_pos (mul_pos hfac1 (pow_pos hfac2 (k - 1))) (pow_pos hfac3 k)

end

end Papers.arxiv_2108_09083
