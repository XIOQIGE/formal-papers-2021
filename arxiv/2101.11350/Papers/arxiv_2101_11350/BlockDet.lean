module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabien Le Floc'h, "Entropy of
   Mersenne-Twisters", arXiv:2101.11350, https://arxiv.org/abs/2101.11350. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11350.Defs

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Block-Shift Determinant Reduction and Companion Matrix Formulas

This module develops the permutation-sign and Schur-complement elimination lemmas used to derive
the characteristic polynomials of twisted GFSR and Mersenne-Twister transition matrices in
Appendices A and B of Fabien Le Floc'h, *"Entropy of Mersenne-Twisters"* (`arXiv:2101.11350`).

## Main results

- `Papers.arxiv_2101_11350.sign_blockSwapPerm` and `sign_mtSwapPerm`: exact signs of block-swap
  permutations.
- `Papers.arxiv_2101_11350.det_blockShift_eq`: general block-shift Schur-complement determinant
  reduction over any commutative ring `R`.
- `Papers.arxiv_2101_11350.det_diagonal_sub_mtMatrixA`: determinant of
  $\mathrm{diag}(d) - A$ for the Mersenne-Twister companion matrix $A$.
- `Papers.arxiv_2101_11350.charpoly_mtMatrixA`: $\phi_A(t) = t^w - \sum_{i=0}^{w-1} a_i t^{w-i-1}$
  (Appendix B, `main.tex:433`).
- `Papers.arxiv_2101_11350.mtMatrixS_eq_of_sub_eq_one`: explicit matrix form of $S$ when
  $w - r = 1$ (Appendix B, `main.tex:435-444`).
- `Papers.arxiv_2101_11350.charpoly_blockShiftFeedback`: shared $w \times w$ Schur-complement
  reduction for both twisted GFSR and Mersenne-Twister characteristic matrices.
-/

public section

namespace Papers.arxiv_2101_11350

open Matrix Polynomial Finset

/-! ### Permutation signs for block swaps -/

private lemma sign_blockSwapPerm_one (b : ℕ) :
    Equiv.Perm.sign (blockSwapPerm 1 b) = (-1 : ℤˣ) ^ b := by
  induction b with
  | zero =>
    have h1 : blockSwapPerm 1 0 = 1 := by
      ext i
      have hlt : i.val < 1 := by omega
      rw [blockSwapPerm_apply_of_lt hlt]
      simp
    simp [h1]
  | succ b ih =>
    let f : Fin (1 + b) ↪ Fin (1 + (b + 1)) :=
      ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ by
        apply Fin.ext
        simpa using congrArg Fin.val h⟩
    have hf_val : ∀ x : Fin (1 + b), (f x).val = x.val := fun _ ↦ rfl
    let last : Fin (1 + (b + 1)) := ⟨b + 1, by omega⟩
    let prev : Fin (1 + (b + 1)) := ⟨b, by omega⟩
    have hne : prev ≠ last := by
      intro h
      have := congrArg Fin.val h
      simp [prev, last] at this
    have hfac : blockSwapPerm 1 (b + 1) =
        Equiv.swap prev last * (blockSwapPerm 1 b).viaFintypeEmbedding f := by
      ext i
      have hilt := i.isLt
      change (blockSwapPerm 1 (b + 1) i).val =
        (Equiv.swap prev last ((blockSwapPerm 1 b).viaFintypeEmbedding f i)).val
      by_cases hi0 : i.val = 0
      · have hmem : i = f ⟨0, by omega⟩ := by apply Fin.ext; rw [hf_val]; exact hi0
        rw [hmem, Equiv.Perm.viaFintypeEmbedding_apply_image]
        have hstep : blockSwapPerm 1 b ⟨0, by omega⟩ = ⟨b, by omega⟩ := by
          apply Fin.ext
          exact blockSwapPerm_apply_of_lt (i := (⟨0, by omega⟩ : Fin (1 + b)))
            (show (0 : ℕ) < 1 by omega)
        rw [hstep]
        have hfprev : f ⟨b, by omega⟩ = prev := by apply Fin.ext; rw [hf_val]
        rw [hfprev, Equiv.swap_apply_left]
        have hlt : (f ⟨0, by omega⟩).val < 1 := by rw [hf_val]; dsimp; omega
        rw [blockSwapPerm_apply_of_lt hlt, hf_val]
        simp [last]
      · by_cases hilast : i.val = b + 1
        · have hil : i = last := by apply Fin.ext; exact hilast
          have hnotmem : last ∉ Set.range f := by
            rintro ⟨j, hj⟩
            have h1 := congrArg Fin.val hj
            rw [hf_val] at h1
            have hjlt := j.isLt
            dsimp [last] at h1
            omega
          rw [hil, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hnotmem,
            Equiv.swap_apply_right,
            blockSwapPerm_apply_of_le (show 1 ≤ last.val by dsimp [last]; omega)]
          simp [prev, last]
        · have hi_lt : i.val < 1 + b := by omega
          have hmem : i = f ⟨i.val, hi_lt⟩ := by apply Fin.ext; rw [hf_val]
          rw [hmem, Equiv.Perm.viaFintypeEmbedding_apply_image]
          have hstep : blockSwapPerm 1 b ⟨i.val, hi_lt⟩ = ⟨i.val - 1, by omega⟩ := by
            apply Fin.ext
            exact blockSwapPerm_apply_of_le (i := (⟨i.val, hi_lt⟩ : Fin (1 + b)))
              (show 1 ≤ i.val by omega)
          rw [hstep]
          have hne1 : f ⟨i.val - 1, by omega⟩ ≠ prev := by
            intro h
            have h1 := congrArg Fin.val h
            rw [hf_val] at h1
            dsimp [prev] at h1
            omega
          have hne2 : f ⟨i.val - 1, by omega⟩ ≠ last := by
            intro h
            have h1 := congrArg Fin.val h
            rw [hf_val] at h1
            dsimp [last] at h1
            omega
          have hge1 : 1 ≤ (f ⟨i.val, hi_lt⟩).val := by rw [hf_val]; dsimp; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, blockSwapPerm_apply_of_le hge1,
            hf_val, hf_val]
    rw [hfac, map_mul, Equiv.Perm.sign_swap hne, Equiv.Perm.viaFintypeEmbedding_sign, ih,
      pow_succ']

/-- The sign of the block-swap permutation on `Fin (a + b)` is `(-1) ^ (a * b)`. -/
theorem sign_blockSwapPerm (a b : ℕ) :
    Equiv.Perm.sign (blockSwapPerm a b) = (-1 : ℤˣ) ^ (a * b) := by
  induction a with
  | zero =>
    have h1 : blockSwapPerm 0 b = 1 := by
      ext i
      exact blockSwapPerm_apply_of_le (Nat.zero_le _)
    simp [h1]
  | succ a ih =>
    let fL : Fin (1 + b) ↪ Fin (a + 1 + b) :=
      ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ by
        apply Fin.ext
        simpa using congrArg Fin.val h⟩
    let fR : Fin (a + b) ↪ Fin (a + 1 + b) :=
      ⟨fun i ↦ ⟨i.val + 1, by omega⟩, fun i j h ↦ by
        apply Fin.ext
        have := congrArg Fin.val h
        dsimp at this
        omega⟩
    have hfL_val : ∀ x : Fin (1 + b), (fL x).val = x.val := fun _ ↦ rfl
    have hfR_val : ∀ x : Fin (a + b), (fR x).val = x.val + 1 := fun _ ↦ rfl
    have hfac : blockSwapPerm (a + 1) b =
        (blockSwapPerm 1 b).viaFintypeEmbedding fL *
          (blockSwapPerm a b).viaFintypeEmbedding fR := by
      ext i
      have hilt := i.isLt
      change (blockSwapPerm (a + 1) b i).val =
        ((blockSwapPerm 1 b).viaFintypeEmbedding fL
          ((blockSwapPerm a b).viaFintypeEmbedding fR i)).val
      by_cases hi0 : i.val = 0
      · have hnotR : i ∉ Set.range fR := by
          rintro ⟨j, hj⟩
          have h1 := congrArg Fin.val hj
          rw [hfR_val] at h1
          omega
        rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hnotR]
        have hmemL : i = fL ⟨0, by omega⟩ := by apply Fin.ext; rw [hfL_val]; exact hi0
        rw [hmemL, Equiv.Perm.viaFintypeEmbedding_apply_image]
        have hlt_a1 : (fL ⟨0, by omega⟩).val < a + 1 := by rw [hfL_val]; dsimp; omega
        rw [blockSwapPerm_apply_of_lt hlt_a1, hfL_val, hfL_val]
        have h1 : (blockSwapPerm 1 b ⟨0, by omega⟩).val = b :=
          blockSwapPerm_apply_of_lt (i := (⟨0, by omega⟩ : Fin (1 + b)))
            (show (0 : ℕ) < 1 by omega)
        rw [h1]
        simp
      · have hmemR : i = fR ⟨i.val - 1, by omega⟩ := by
          apply Fin.ext; rw [hfR_val]; dsimp; omega
        rw [hmemR, Equiv.Perm.viaFintypeEmbedding_apply_image]
        by_cases hia : i.val < a + 1
        · have hstepR : (blockSwapPerm a b ⟨i.val - 1, by omega⟩).val = b + (i.val - 1) :=
            blockSwapPerm_apply_of_lt (i := (⟨i.val - 1, by omega⟩ : Fin (a + b)))
              (show i.val - 1 < a by omega)
          have hnotL : fR (blockSwapPerm a b ⟨i.val - 1, by omega⟩) ∉ Set.range fL := by
            rintro ⟨j, hj⟩
            have h1 := congrArg Fin.val hj
            rw [hfL_val, hfR_val, hstepR] at h1
            have hjlt := j.isLt
            omega
          rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ hnotL]
          have hlt_a1 : (fR ⟨i.val - 1, by omega⟩).val < a + 1 := by
            rw [hfR_val]; dsimp; omega
          rw [blockSwapPerm_apply_of_lt hlt_a1, hfR_val, hfR_val, hstepR]
          dsimp
          omega
        · have hstepR : (blockSwapPerm a b ⟨i.val - 1, by omega⟩).val = i.val - 1 - a :=
            blockSwapPerm_apply_of_le (i := (⟨i.val - 1, by omega⟩ : Fin (a + b)))
              (show a ≤ i.val - 1 by omega)
          have hltL : (fR (blockSwapPerm a b ⟨i.val - 1, by omega⟩)).val < 1 + b := by
            rw [hfR_val, hstepR]; omega
          have hmemL : fR (blockSwapPerm a b ⟨i.val - 1, by omega⟩) =
              fL ⟨(fR (blockSwapPerm a b ⟨i.val - 1, by omega⟩)).val, hltL⟩ := by
            apply Fin.ext; rw [hfL_val]
          rw [hmemL, Equiv.Perm.viaFintypeEmbedding_apply_image]
          have hge1 : 1 ≤ (⟨(fR (blockSwapPerm a b ⟨i.val - 1, by omega⟩)).val, hltL⟩ :
              Fin (1 + b)).val := by dsimp; rw [hfR_val]; omega
          have h1 : (blockSwapPerm 1 b
              ⟨(fR (blockSwapPerm a b ⟨i.val - 1, by omega⟩)).val, hltL⟩).val =
              i.val - 1 - a := by
            rw [blockSwapPerm_apply_of_le hge1]
            dsimp
            rw [hfR_val, hstepR]
            omega
          have hge_a1 : a + 1 ≤ (fR ⟨i.val - 1, by omega⟩).val := by
            rw [hfR_val]; dsimp; omega
          rw [blockSwapPerm_apply_of_le hge_a1, hfR_val, hfL_val, h1]
          dsimp
          omega
    rw [hfac, map_mul, Equiv.Perm.viaFintypeEmbedding_sign, Equiv.Perm.viaFintypeEmbedding_sign,
      sign_blockSwapPerm_one, ih, ← pow_add]
    congr 1
    ring

/-- The sign of `mtSwapPerm w r hr` is `(-1) ^ (r * (w - r))`. -/
theorem sign_mtSwapPerm {w r : ℕ} (hr : r ≤ w) :
    Equiv.Perm.sign (mtSwapPerm w r hr) = (-1 : ℤˣ) ^ (r * (w - r)) := by
  have heq : Equiv.Perm.sign (mtSwapPerm w r hr) = Equiv.Perm.sign (blockSwapPerm r (w - r)) := by
    refine Equiv.Perm.sign_eq_sign_of_equiv _ _ (finCongr (Nat.add_sub_of_le hr)).symm fun x ↦ ?_
    apply Fin.ext
    by_cases hx : x.val < r
    · have h1 : (mtSwapPerm w r hr x).val = w - r + x.val := mtSwapPerm_apply_of_lt hr hx
      have h2 : (blockSwapPerm r (w - r) ((finCongr (Nat.add_sub_of_le hr)).symm x)).val =
          w - r + x.val :=
        blockSwapPerm_apply_of_lt (show ((finCongr (Nat.add_sub_of_le hr)).symm x).val < r by
          simpa using hx)
      simpa using h1.trans h2.symm
    · have hle : r ≤ x.val := not_lt.mp hx
      have h1 : (mtSwapPerm w r hr x).val = x.val - r := mtSwapPerm_apply_of_le hr hle
      have h2 : (blockSwapPerm r (w - r) ((finCongr (Nat.add_sub_of_le hr)).symm x)).val =
          x.val - r :=
        blockSwapPerm_apply_of_le (show r ≤ ((finCongr (Nat.add_sub_of_le hr)).symm x).val by
          simpa using hle)
      simpa using h1.trans h2.symm
  rw [heq, sign_blockSwapPerm]

/-! ### Block-shift determinant reduction -/

/-- General block-shift determinant reduction over any commutative ring `R`.
If `M : Matrix (Fin N) (Fin N) R` has top-right `(N - w) × (N - w)` block lower triangular with
`-1` on its diagonal, and `V : Matrix (Fin (N - w)) (Fin w) R` eliminates the top-left
`(N - w) × w` block (`M₁₁ + M₁₂ * V = 0`), then
`M.det = (-1) ^ ((w + 1) * (N - w)) * (M₂₁ + M₂₂ * V).det`. -/
theorem det_blockShift_eq {R : Type*} [CommRing R] {N w : ℕ} (hw : w ≤ N)
    (M : Matrix (Fin N) (Fin N) R) (V : Matrix (Fin (N - w)) (Fin w) R)
    (hdiag : ∀ i : Fin (N - w), M ⟨i.val, by omega⟩ ⟨w + i.val, by omega⟩ = -1)
    (hupper : ∀ i k : Fin (N - w), i.val < k.val → M ⟨i.val, by omega⟩ ⟨w + k.val, by omega⟩ = 0)
    (helim : ∀ (i : Fin (N - w)) (q : Fin w),
      M ⟨i.val, by omega⟩ ⟨q.val, by omega⟩ +
        ∑ k : Fin (N - w), M ⟨i.val, by omega⟩ ⟨w + k.val, by omega⟩ * V k q = 0) :
    M.det = (-1 : R) ^ ((w + 1) * (N - w)) *
      (Matrix.of fun (p q : Fin w) ↦
        M ⟨N - w + p.val, by omega⟩ ⟨q.val, by omega⟩ +
          ∑ k : Fin (N - w),
            M ⟨N - w + p.val, by omega⟩ ⟨w + k.val, by omega⟩ * V k q).det := by
  have hsum : N - w + w = N := Nat.sub_add_cancel hw
  let eRow : Fin N ≃ Fin (N - w) ⊕ Fin w := (finCongr hsum).symm.trans finSumFinEquiv.symm
  let σ : Equiv.Perm (Fin N) :=
    (finCongr hsum).symm.trans ((blockSwapPerm (N - w) w).trans (finCongr hsum))
  have hσ_sign : Equiv.Perm.sign σ = (-1 : ℤˣ) ^ ((N - w) * w) := by
    have h1 : Equiv.Perm.sign σ = Equiv.Perm.sign (blockSwapPerm (N - w) w) := by
      refine Equiv.Perm.sign_eq_sign_of_equiv _ _ (finCongr hsum).symm fun x ↦ ?_
      simp [σ]
    rw [h1, sign_blockSwapPerm]
  let M12 : Matrix (Fin (N - w)) (Fin (N - w)) R :=
    Matrix.of fun i k ↦ M ⟨i.val, by omega⟩ ⟨w + k.val, by omega⟩
  let M11 : Matrix (Fin (N - w)) (Fin w) R :=
    Matrix.of fun i q ↦ M ⟨i.val, by omega⟩ ⟨q.val, by omega⟩
  let M22 : Matrix (Fin w) (Fin (N - w)) R :=
    Matrix.of fun p k ↦ M ⟨N - w + p.val, by omega⟩ ⟨w + k.val, by omega⟩
  let M21 : Matrix (Fin w) (Fin w) R :=
    Matrix.of fun p q ↦ M ⟨N - w + p.val, by omega⟩ ⟨q.val, by omega⟩
  have hreindex : (M.submatrix id σ).submatrix eRow.symm eRow.symm =
      Matrix.fromBlocks M12 M11 M22 M21 := by
    ext (i | p) (k | q)
    · have h1 : eRow.symm (Sum.inl i) = ⟨i.val, by omega⟩ := Fin.ext (by simp [eRow])
      have h2 : σ (eRow.symm (Sum.inl k)) = ⟨w + k.val, by omega⟩ := by
        apply Fin.ext
        dsimp [σ]
        simpa [eRow] using blockSwapPerm_apply_of_lt (a := N - w) (b := w)
          (i := (finCongr hsum).symm (eRow.symm (Sum.inl k))) (by simp [eRow])
      simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₁, M12, Matrix.of_apply]
      rw [h1, h2]
    · have h1 : eRow.symm (Sum.inl i) = ⟨i.val, by omega⟩ := Fin.ext (by simp [eRow])
      have h2 : σ (eRow.symm (Sum.inr q)) = ⟨q.val, by omega⟩ := by
        apply Fin.ext
        dsimp [σ]
        have hq := blockSwapPerm_apply_of_le (a := N - w) (b := w)
          (i := (finCongr hsum).symm (eRow.symm (Sum.inr q))) (by simp [eRow])
        simpa [eRow] using hq
      simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₁₂, M11, Matrix.of_apply]
      rw [h1, h2]
    · have h1 : eRow.symm (Sum.inr p) = ⟨N - w + p.val, by omega⟩ := Fin.ext (by simp [eRow])
      have h2 : σ (eRow.symm (Sum.inl k)) = ⟨w + k.val, by omega⟩ := by
        apply Fin.ext
        dsimp [σ]
        simpa [eRow] using blockSwapPerm_apply_of_lt (a := N - w) (b := w)
          (i := (finCongr hsum).symm (eRow.symm (Sum.inl k))) (by simp [eRow])
      simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₁, M22, Matrix.of_apply]
      rw [h1, h2]
    · have h1 : eRow.symm (Sum.inr p) = ⟨N - w + p.val, by omega⟩ := Fin.ext (by simp [eRow])
      have h2 : σ (eRow.symm (Sum.inr q)) = ⟨q.val, by omega⟩ := by
        apply Fin.ext
        dsimp [σ]
        have hq := blockSwapPerm_apply_of_le (a := N - w) (b := w)
          (i := (finCongr hsum).symm (eRow.symm (Sum.inr q))) (by simp [eRow])
        simpa [eRow] using hq
      simp only [Matrix.submatrix_apply, id_eq, Matrix.fromBlocks_apply₂₂, M21, Matrix.of_apply]
      rw [h1, h2]
  have hmul : Matrix.fromBlocks M12 M11 M22 M21 * Matrix.fromBlocks 1 V 0 1 =
      Matrix.fromBlocks M12 0 M22 (M21 + M22 * V) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    have hzero : M12 * V + M11 = 0 := by
      ext i q
      simpa [M12, M11, Matrix.mul_apply, add_comm] using helim i q
    rw [hzero]
    congr 1
    rw [add_comm]
  have hM12_tri : M12.BlockTriangular OrderDual.toDual := by
    intro i k hik
    exact hupper i k hik
  have hM12_det : M12.det = (-1 : R) ^ (N - w) := by
    rw [Matrix.det_of_isLowerTriangular M12 hM12_tri]
    simp [M12, hdiag]
  have hdet_blocks : (Matrix.fromBlocks M12 M11 M22 M21).det =
      (-1 : R) ^ (N - w) * (M21 + M22 * V).det := by
    have hU : (Matrix.fromBlocks (1 : Matrix (Fin (N - w)) (Fin (N - w)) R) V 0
        (1 : Matrix (Fin w) (Fin w) R)).det = 1 := by
      rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
    calc (Matrix.fromBlocks M12 M11 M22 M21).det
        = (Matrix.fromBlocks M12 M11 M22 M21 * Matrix.fromBlocks 1 V 0 1).det := by
            rw [Matrix.det_mul, hU, mul_one]
      _ = (Matrix.fromBlocks M12 0 M22 (M21 + M22 * V)).det := by rw [hmul]
      _ = M12.det * (M21 + M22 * V).det := Matrix.det_fromBlocks_zero₁₂ _ _ _
      _ = (-1 : R) ^ (N - w) * (M21 + M22 * V).det := by rw [hM12_det]
  have hdet_eq : ((σ.sign : ℤ) : R) * M.det = (-1 : R) ^ (N - w) * (M21 + M22 * V).det := by
    have h1 : (M.submatrix id σ).det = ((σ.sign : ℤ) : R) * M.det := by
      simpa using Matrix.det_permute' σ M
    have h2 : ((M.submatrix id σ).submatrix eRow.symm eRow.symm).det =
        (M.submatrix id σ).det := by
      simpa [Matrix.reindex_apply] using Matrix.det_reindex_self eRow (M.submatrix id σ)
    rw [← h1, ← h2, hreindex, hdet_blocks]
  have hsign_cast : ((σ.sign : ℤ) : R) = (-1 : R) ^ ((N - w) * w) := by
    rw [hσ_sign]
    simp
  rw [hsign_cast] at hdet_eq
  have hsq : (-1 : R) ^ ((N - w) * w) * (-1 : R) ^ ((N - w) * w) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    simp
  have hC_eq : M21 + M22 * V = Matrix.of fun (p q : Fin w) ↦
      M ⟨N - w + p.val, by omega⟩ ⟨q.val, by omega⟩ +
        ∑ k : Fin (N - w),
          M ⟨N - w + p.val, by omega⟩ ⟨w + k.val, by omega⟩ * V k q := by
    ext p q
    simp [M21, M22, Matrix.mul_apply]
  calc M.det
      = ((-1 : R) ^ ((N - w) * w) * (-1 : R) ^ ((N - w) * w)) * M.det := by rw [hsq, one_mul]
    _ = (-1 : R) ^ ((N - w) * w) * ((-1 : R) ^ ((N - w) * w) * M.det) := by ring
    _ = (-1 : R) ^ ((N - w) * w) * ((-1 : R) ^ (N - w) * (M21 + M22 * V).det) := by rw [hdet_eq]
    _ = ((-1 : R) ^ ((N - w) * w) * (-1 : R) ^ (N - w)) * (M21 + M22 * V).det := by ring
    _ = (-1 : R) ^ ((w + 1) * (N - w)) * (M21 + M22 * V).det := by
        rw [← pow_add]
        congr 2
        ring
    _ = _ := by rw [hC_eq]

/-! ### Diagonal-minus-companion determinant and Appendix B.1 -/

/-- Determinant of $\mathrm{diag}(d) - A$ for any diagonal vector `d : Fin w → R` and
companion matrix `mtMatrixA a` over any commutative ring `R`:
$$\det(\mathrm{diag}(d) - A) = \prod_{s=0}^{w-1} d_s
  - \sum_{i=0}^{w-1} a_i \prod_{s=0}^{w-2-i} d_s.$$ -/
theorem det_diagonal_sub_mtMatrixA {R : Type*} [CommRing R] {w : ℕ}
    (d a : Fin w → R) :
    (Matrix.diagonal d - mtMatrixA a).det =
      (∏ s : Fin w, d s) -
        ∑ i : Fin w,
          a i * ∏ s ∈ Finset.univ.filter (fun s : Fin w ↦ s.val + i.val + 1 < w), d s := by
  by_cases hw0 : w = 0
  · subst hw0; simp
  · have hw_pos : 0 < w := Nat.pos_of_ne_zero hw0
    let M : Matrix (Fin w) (Fin w) R := Matrix.diagonal d - mtMatrixA a
    let V : Matrix (Fin (w - 1)) (Fin 1) R :=
      Matrix.of fun k _ ↦ ∏ s ∈ Finset.univ.filter (fun s : Fin w ↦ s.val ≤ k.val), d s
    have hM_apply : ∀ i j : Fin w, M i j = Matrix.diagonal d i j - mtMatrixA a i j :=
      fun _ _ ↦ rfl
    have hdiag : ∀ i : Fin (w - 1), M ⟨i.val, by omega⟩ ⟨1 + i.val, by omega⟩ = -1 := by
      intro i
      have hne : (⟨i.val, by omega⟩ : Fin w) ≠ ⟨1 + i.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [hM_apply, Matrix.diagonal_apply_ne _ hne,
        mtMatrixA_apply_of_lt a (i := ⟨i.val, by omega⟩) (by dsimp; omega)]
      have heq : i.val + 1 = 1 + i.val := by omega
      simp [heq]
    have hupper : ∀ i k : Fin (w - 1), i.val < k.val →
        M ⟨i.val, by omega⟩ ⟨1 + k.val, by omega⟩ = 0 := by
      intro i k hik
      have hne : (⟨i.val, by omega⟩ : Fin w) ≠ ⟨1 + k.val, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne1 : i.val + 1 ≠ 1 + k.val := by omega
      rw [hM_apply, Matrix.diagonal_apply_ne _ hne,
        mtMatrixA_apply_of_lt a (i := ⟨i.val, by omega⟩) (by dsimp; omega)]
      simp [hne1]
    have helim : ∀ (i : Fin (w - 1)) (q : Fin 1),
        M ⟨i.val, by omega⟩ ⟨q.val, by omega⟩ +
          ∑ k : Fin (w - 1), M ⟨i.val, by omega⟩ ⟨1 + k.val, by omega⟩ * V k q = 0 := by
      intro i q
      have hq : q.val = 0 := by omega
      by_cases hi0 : i.val = 0
      · have hM00 : M ⟨i.val, by omega⟩ ⟨q.val, by omega⟩ = d ⟨0, hw_pos⟩ := by
          have heq : (⟨i.val, by omega⟩ : Fin w) = ⟨q.val, by omega⟩ := by
            apply Fin.ext; dsimp; omega
          have h0 : (⟨i.val, by omega⟩ : Fin w) = ⟨0, hw_pos⟩ := by apply Fin.ext; exact hi0
          rw [hM_apply, heq, Matrix.diagonal_apply_eq, ← heq,
            mtMatrixA_apply_of_lt a (i := ⟨i.val, by omega⟩) (by dsimp; omega), h0]
          simp
        have hsum : ∑ k : Fin (w - 1), M ⟨i.val, by omega⟩ ⟨1 + k.val, by omega⟩ * V k q =
            -V ⟨0, by omega⟩ q := by
          rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · have h1 := hdiag ⟨0, by omega⟩
            have hi' : (⟨i.val, by omega⟩ : Fin w) = ⟨0, hw_pos⟩ := by apply Fin.ext; exact hi0
            rw [hi']
            simpa using congrArg (· * V ⟨0, by omega⟩ q) h1
          · intro k _ hk
            have hkpos : 0 < k.val := by
              by_contra h0
              exact hk (by apply Fin.ext; dsimp; omega)
            have h0 := hupper ⟨0, by omega⟩ k hkpos
            have hi' : (⟨i.val, by omega⟩ : Fin w) = ⟨0, hw_pos⟩ := by apply Fin.ext; exact hi0
            rw [hi', h0, zero_mul]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hV0 : V ⟨0, by omega⟩ q = d ⟨0, hw_pos⟩ := by
          have hfilt : Finset.univ.filter (fun s : Fin w ↦ s.val ≤ 0) = {⟨0, hw_pos⟩} := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff]
            omega
          simp only [V, Matrix.of_apply, hfilt, Finset.prod_singleton]
        rw [hM00, hsum, hV0, add_neg_cancel]
      · have hMi0 : M ⟨i.val, by omega⟩ ⟨q.val, by omega⟩ = 0 := by
          have hne : (⟨i.val, by omega⟩ : Fin w) ≠ ⟨q.val, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          rw [hM_apply, Matrix.diagonal_apply_ne _ hne,
            mtMatrixA_apply_of_lt a (i := ⟨i.val, by omega⟩) (by dsimp; omega)]
          simp
        let kPrev : Fin (w - 1) := ⟨i.val - 1, by omega⟩
        have hne_pk : kPrev ≠ i := by
          intro h; have := congrArg Fin.val h; dsimp [kPrev] at this; omega
        have hsum : ∑ k : Fin (w - 1), M ⟨i.val, by omega⟩ ⟨1 + k.val, by omega⟩ * V k q =
            M ⟨i.val, by omega⟩ ⟨1 + kPrev.val, by omega⟩ * V kPrev q +
              M ⟨i.val, by omega⟩ ⟨1 + i.val, by omega⟩ * V i q := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kPrev)]
          congr 1
          rw [Finset.sum_eq_single i]
          · intro k hk hki
            have hkprev : k ≠ kPrev := (Finset.mem_erase.mp hk).1
            have hne_diag : (⟨i.val, by omega⟩ : Fin w) ≠ ⟨1 + k.val, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this
              exact hkprev (by apply Fin.ext; dsimp [kPrev]; omega)
            have hne_sup : i.val + 1 ≠ 1 + k.val := by
              intro h; exact hki (by apply Fin.ext; omega)
            rw [hM_apply, Matrix.diagonal_apply_ne _ hne_diag,
              mtMatrixA_apply_of_lt a (i := ⟨i.val, by omega⟩) (by dsimp; omega)]
            simp [hne_sup]
          · intro hmem
            exact absurd (Finset.mem_erase.mpr ⟨hne_pk.symm, Finset.mem_univ i⟩) hmem
        have hprev_entry : M ⟨i.val, by omega⟩ ⟨1 + kPrev.val, by omega⟩ = d ⟨i.val, by omega⟩ := by
          have heq : (⟨i.val, by omega⟩ : Fin w) = ⟨1 + kPrev.val, by omega⟩ := by
            apply Fin.ext; dsimp [kPrev]; omega
          rw [hM_apply, heq, Matrix.diagonal_apply_eq, ← heq,
            mtMatrixA_apply_of_lt a (i := ⟨i.val, by omega⟩) (by dsimp; omega)]
          simp
        have hVi : V i q = d ⟨i.val, by omega⟩ * V kPrev q := by
          have hfilt : Finset.univ.filter (fun s : Fin w ↦ s.val ≤ i.val) =
              insert ⟨i.val, by omega⟩
                (Finset.univ.filter (fun s : Fin w ↦ s.val ≤ kPrev.val)) := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, kPrev]
            omega
          have hnotmem : (⟨i.val, by omega⟩ : Fin w) ∉
              Finset.univ.filter (fun s : Fin w ↦ s.val ≤ kPrev.val) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, kPrev]
            omega
          simp only [V, Matrix.of_apply, hfilt, Finset.prod_insert hnotmem]
        rw [hMi0, zero_add, hsum, hprev_entry, hdiag i, hVi]
        ring
    have hred := det_blockShift_eq (N := w) (w := 1) (by omega) M V hdiag hupper helim
    have hsign1 : (-1 : R) ^ ((1 + 1) * (w - 1)) = 1 := by
      rw [show (1 + 1) * (w - 1) = 2 * (w - 1) by omega, pow_mul]
      simp
    rw [hsign1, one_mul, Matrix.det_fin_one] at hred
    rw [hred]
    simp only [Matrix.of_apply]
    have hlast_idx : (⟨w - 1 + (0 : Fin 1).val, by omega⟩ : Fin w) = ⟨w - 1, by omega⟩ := by
      apply Fin.ext; simp
    have hsum_split : M ⟨w - 1, by omega⟩ ⟨0, hw_pos⟩ +
        ∑ k : Fin (w - 1), M ⟨w - 1, by omega⟩ ⟨1 + k.val, by omega⟩ * V k 0 =
        (∏ s : Fin w, d s) -
          ∑ j : Fin w, a ⟨w - 1 - j.val, by omega⟩ *
            ∏ s ∈ Finset.univ.filter (fun s : Fin w ↦ s.val < j.val), d s := by
      have hlast_M : ∀ j : Fin w, M ⟨w - 1, by omega⟩ j =
          (if j.val = w - 1 then d ⟨w - 1, by omega⟩ else 0) - a ⟨w - 1 - j.val, by omega⟩ := by
        intro j
        have hlast_eq : (⟨w - 1, by omega⟩ : Fin w).val + 1 = w := by dsimp; omega
        rw [hM_apply, mtMatrixA_apply_last a hlast_eq j]
        by_cases hj : j.val = w - 1
        · have hjeq : (⟨w - 1, by omega⟩ : Fin w) = j := by apply Fin.ext; exact hj.symm
          simp [hj, hjeq]
        · have hjne : (⟨w - 1, by omega⟩ : Fin w) ≠ j := by
            intro h; exact hj (congrArg Fin.val h).symm
          simp [hj, Matrix.diagonal_apply_ne _ hjne]
      let f : Fin w → R := fun j ↦
        ∏ s ∈ Finset.univ.filter (fun s : Fin w ↦ s.val < j.val), d s
      have hf0 : f ⟨0, hw_pos⟩ = 1 := by
        have hfilt : Finset.univ.filter (fun s : Fin w ↦ s.val < 0) = ∅ := by ext s; simp
        simp only [f, hfilt, Finset.prod_empty]
      have hf_succ : ∀ k : Fin (w - 1), V k 0 = f ⟨1 + k.val, by omega⟩ := by
        intro k
        simp only [V, Matrix.of_apply, f]
        congr 1
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      have htotal : M ⟨w - 1, by omega⟩ ⟨0, hw_pos⟩ +
          ∑ k : Fin (w - 1), M ⟨w - 1, by omega⟩ ⟨1 + k.val, by omega⟩ * V k 0 =
          ∑ j : Fin w, M ⟨w - 1, by omega⟩ j * f j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hw_pos⟩ : Fin w)), hf0, mul_one]
        congr 1
        refine Finset.sum_bij (fun k _ ↦ (⟨1 + k.val, by omega⟩ : Fin w)) ?_ ?_ ?_ ?_
        · intro k _
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff]
          omega
        · intro k₁ _ k₂ _ h
          apply Fin.ext
          have := congrArg Fin.val h
          dsimp at this
          omega
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff] at hj
          refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext; dsimp; omega
        · intro k _
          rw [hf_succ k]
      rw [htotal]
      simp_rw [hlast_M, sub_mul, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single ⟨w - 1, by omega⟩]
        · simp only [↓reduceIte, f]
          have hfilt : insert (⟨w - 1, by omega⟩ : Fin w)
              (Finset.univ.filter (fun s : Fin w ↦ s.val < w - 1)) = Finset.univ := by
            ext s; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              iff_true, Fin.ext_iff]; omega
          have hnot : (⟨w - 1, by omega⟩ : Fin w) ∉
              Finset.univ.filter (fun s : Fin w ↦ s.val < w - 1) := by simp
          rw [← Finset.prod_insert hnot, hfilt]
        · intro j _ hj
          have hj' : j.val ≠ w - 1 := fun h ↦ hj (by apply Fin.ext; exact h)
          simp [hj']
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hreindex_sum : ∑ j : Fin w, a ⟨w - 1 - j.val, by omega⟩ *
          ∏ s ∈ Finset.univ.filter (fun s : Fin w ↦ s.val < j.val), d s =
        ∑ i : Fin w, a i *
          ∏ s ∈ Finset.univ.filter (fun s : Fin w ↦ s.val + i.val + 1 < w), d s := by
      refine Fintype.sum_equiv Fin.revPerm _ _ fun j ↦ ?_
      have hrev : (Fin.revPerm j).val = w - 1 - j.val := by
        simp [Fin.revPerm, Fin.val_rev]; omega
      have h1 : (⟨w - 1 - j.val, by omega⟩ : Fin w) = Fin.revPerm j := by
        apply Fin.ext; exact hrev.symm
      rw [h1]
      congr 2
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hrev]
      omega
    have h0_eq : (⟨(0 : Fin 1).val, by omega⟩ : Fin w) = ⟨0, hw_pos⟩ := by apply Fin.ext; rfl
    rw [hlast_idx, h0_eq, hsum_split, hreindex_sum]

/-- Characteristic polynomial of the Mersenne-Twister companion matrix $A$ over any commutative
ring `R`: $\phi_A(t) = t^w - \sum_{i=0}^{w-1} a_i t^{w-i-1}$ (Appendix B, `main.tex:433`). -/
theorem charpoly_mtMatrixA {R : Type*} [CommRing R] {w : ℕ} (a : Fin w → R) :
    (mtMatrixA a).charpoly =
      X ^ w - ∑ i : Fin w, C (a i) * X ^ (w - 1 - i.val) := by
  have hcm : (mtMatrixA a).charmatrix =
      Matrix.diagonal (fun _ : Fin w ↦ (X : R[X])) - mtMatrixA (fun i ↦ C (a i)) := by
    ext i j : 2
    by_cases hij : i = j
    · subst hij
      rw [Matrix.charmatrix_apply_eq, Matrix.sub_apply, Matrix.diagonal_apply_eq]
      congr 1
      by_cases hi : i.val + 1 < w
      · rw [mtMatrixA_apply_of_lt a hi, mtMatrixA_apply_of_lt _ hi]
        simp
      · have hlast : i.val + 1 = w := by omega
        rw [mtMatrixA_apply_last a hlast, mtMatrixA_apply_last _ hlast]
    · rw [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij,
        zero_sub]
      congr 1
      by_cases hi : i.val + 1 < w
      · rw [mtMatrixA_apply_of_lt a hi, mtMatrixA_apply_of_lt _ hi]
        split_ifs <;> simp
      · have hlast : i.val + 1 = w := by omega
        rw [mtMatrixA_apply_last a hlast, mtMatrixA_apply_last _ hlast]
  rw [Matrix.charpoly, hcm, det_diagonal_sub_mtMatrixA]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hcard : (Finset.univ.filter (fun s : Fin w ↦ s.val + i.val + 1 < w)).card =
      w - 1 - i.val := by
    have hbij : (Finset.univ.filter (fun s : Fin w ↦ s.val + i.val + 1 < w)).card =
        (Finset.range (w - 1 - i.val)).card := by
      refine Finset.card_bij (fun s _ ↦ s.val) ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        simp only [Finset.mem_range]
        omega
      · intro s₁ _ s₂ _ h; exact Fin.ext h
      · intro k hk
        simp only [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, by simp; omega, rfl⟩
    rw [hbij, Finset.card_range]
  rw [hcard]

/-- Explicit matrix description of $S$ in the case $w - r = 1$ (with $w \ge 2$), matching the
displayed matrix in Appendix B (`main.tex:435-444`). -/
theorem mtMatrixS_eq_of_sub_eq_one {R : Type*} [Semiring R] {w r : ℕ}
    (hw : 2 ≤ w) (hr : r + 1 = w) (a : Fin w → R) (i j : Fin w) :
    mtMatrixS r a i j =
      if i.val + 2 < w then
        if i.val + 2 = j.val then 1 else 0
      else if i.val + 2 = w then
        a ⟨w - 1 - j.val, by omega⟩
      else
        if j.val = 1 then 1 else 0 := by
  have hrw : r ≤ w := by omega
  rw [mtMatrixS_apply hrw]
  by_cases h1 : i.val + 2 < w
  · have hir : i.val < r := by omega
    have hperm : (mtSwapPerm w r hrw i).val = i.val + 1 := by
      rw [mtSwapPerm_apply_of_lt hrw hir]; omega
    have hlt : (mtSwapPerm w r hrw i).val + 1 < w := by omega
    rw [mtMatrixA_apply_of_lt a hlt, ite_eq_left h1, hperm]
  · by_cases h2 : i.val + 2 = w
    · have hir : i.val < r := by omega
      have hperm : (mtSwapPerm w r hrw i).val = w - 1 := by
        rw [mtSwapPerm_apply_of_lt hrw hir]; omega
      have hlast : (mtSwapPerm w r hrw i).val + 1 = w := by omega
      rw [mtMatrixA_apply_last a hlast, ite_eq_right h1, ite_eq_left h2]
    · have hri : r ≤ i.val := by omega
      have hperm : (mtSwapPerm w r hrw i).val = 0 := by
        rw [mtSwapPerm_apply_of_le hrw hri]; omega
      have hlt : (mtSwapPerm w r hrw i).val + 1 < w := by omega
      rw [mtMatrixA_apply_of_lt a hlt, ite_eq_right h1, ite_eq_right h2, hperm]
      simp [eq_comm]

/-! ### Shared block-shift feedback reduction for Appendices A and B -/

/-- Block-column elimination coefficients used to reduce both the twisted GFSR and
Mersenne-Twister characteristic matrices to $w \times w$ Schur complements. -/
noncomputable def mtElimPoly (R : Type*) [CommRing R] (n m b : ℕ) : R[X] :=
  if b ≤ n - 1 - m then X ^ b else X ^ b - X ^ (b - (n - m))

/-- Initial value `mtElimPoly R n m 0 = 1`. -/
theorem mtElimPoly_zero {R : Type*} [CommRing R] {n m : ℕ} :
    mtElimPoly R n m 0 = 1 := by
  simp [mtElimPoly]

/-- Recurrence satisfied by `mtElimPoly` across all block indices `b`. -/
theorem mtElimPoly_recurrence {R : Type*} [CommRing R] {n m : ℕ} (hm : m < n) (b : ℕ) :
    X * mtElimPoly R n m b - mtElimPoly R n m (b + 1) -
      (if b = n - 1 - m then (1 : R[X]) else 0) = 0 := by
  by_cases h1 : b < n - 1 - m
  · have hle1 : b ≤ n - 1 - m := le_of_lt h1
    have hle2 : b + 1 ≤ n - 1 - m := by omega
    have hne : b ≠ n - 1 - m := by omega
    simp [mtElimPoly, hle1, hle2, hne, pow_succ']
  · by_cases h2 : b = n - 1 - m
    · subst h2
      have hgt : ¬(n - 1 - m + 1 ≤ n - 1 - m) := by omega
      have hsub : n - 1 - m + 1 - (n - m) = 0 := by omega
      simp [mtElimPoly, hgt, hsub, pow_succ']
    · have hgt1 : ¬(b ≤ n - 1 - m) := by omega
      have hgt2 : ¬(b + 1 ≤ n - 1 - m) := by omega
      have hsub : b + 1 - (n - m) = (b - (n - m)) + 1 := by omega
      simp only [mtElimPoly, hgt1, hgt2, h2, ↓reduceIte, sub_zero, hsub]
      rw [pow_succ', pow_succ']
      ring

/-- Boundary evaluation of `mtElimPoly` at block index `n - 1`. -/
theorem mtElimPoly_last {R : Type*} [CommRing R] {n m : ℕ} (hm : m < n) :
    X * mtElimPoly R n m (n - 1) - (if m = 0 then (1 : R[X]) else 0) = X ^ n - X ^ m := by
  by_cases hm0 : m = 0
  · subst hm0
    have hpow : X * (X : R[X]) ^ (n - 1) = X ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    simp [mtElimPoly, hpow]
  · have hgt : ¬(n - 1 ≤ n - 1 - m) := by omega
    have hsub : n - 1 - (n - m) = m - 1 := by omega
    have hpow1 : X * (X : R[X]) ^ (n - 1) = X ^ n := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hpow2 : X * (X : R[X]) ^ (m - 1) = X ^ m := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    simp only [mtElimPoly, hgt, hm0, ↓reduceIte, hsub, sub_zero, mul_sub, hpow1, hpow2]

/-- Boundary evaluation of `mtElimPoly` at block index `n - 2`. -/
theorem mtElimPoly_penult {R : Type*} [CommRing R] {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m < n) :
    X * mtElimPoly R n m (n - 2) - (if n - 2 = n - 1 - m then (1 : R[X]) else 0) =
      X ^ (n - 1) - X ^ (m - 1) := by
  by_cases hm_eq : m = 1
  · subst hm_eq
    have hsub : n - 1 - 1 = n - 2 := by omega
    have hpow : X * (X : R[X]) ^ (n - 2) = X ^ (n - 1) := by
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    simp [mtElimPoly, hsub, hpow]
  · have hgt : ¬(n - 2 ≤ n - 1 - m) := by omega
    have hne : n - 2 ≠ n - 1 - m := by omega
    have hsub : n - 2 - (n - m) = m - 2 := by omega
    have hpow1 : X * (X : R[X]) ^ (n - 2) = X ^ (n - 1) := by
      rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]
    have hpow2 : X * (X : R[X]) ^ (m - 2) = X ^ (m - 1) := by
      rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]
    simp only [mtElimPoly, hgt, hne, ↓reduceIte, hsub, sub_zero, mul_sub, hpow1, hpow2]

/-- Shared Schur-complement reduction for any `N × N` matrix `B` with superdiagonal shift by `w`
in columns `w ≤ j` and single feedback identity block at block row `n - 1 - m` in the top-left
`(N - w) × w` submatrix. -/
theorem charpoly_blockShiftFeedback {R : Type*} [CommRing R] {N w n m : ℕ}
    (hw_pos : 0 < w) (hN_ge : w ≤ N) (hmn : m < n) (B : Matrix (Fin N) (Fin N) R)
    (hcol : ∀ {i j : Fin N}, w ≤ j.val → B i j = if i.val + w = j.val then 1 else 0)
    (htop : ∀ {i j : Fin N}, i.val < N - w → j.val < w →
      B i j = if i.val = (n - 1 - m) * w + j.val then 1 else 0) :
    B.charpoly = (-1 : R[X]) ^ ((w + 1) * (N - w)) *
      (Matrix.of fun (p q : Fin w) ↦
        B.charmatrix ⟨N - w + p.val, by omega⟩ ⟨q.val, by omega⟩ +
          ∑ k : Fin (N - w),
            B.charmatrix ⟨N - w + p.val, by omega⟩ ⟨w + k.val, by omega⟩ *
              (if k.val % w = q.val then mtElimPoly R n m (k.val / w + 1) else 0)).det := by
  have hw0 : w ≠ 0 := Nat.ne_of_gt hw_pos
  let V : Matrix (Fin (N - w)) (Fin w) R[X] :=
    Matrix.of fun k q ↦ if k.val % w = q.val then mtElimPoly R n m (k.val / w + 1) else 0
  have hdiag : ∀ i : Fin (N - w),
      B.charmatrix ⟨i.val, by omega⟩ ⟨w + i.val, by omega⟩ = -1 := by
    intro i
    have hne : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨w + i.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Matrix.charmatrix_apply_ne _ _ _ hne, hcol (by dsimp; omega)]
    simp [add_comm]
  have hupper : ∀ i k : Fin (N - w), i.val < k.val →
      B.charmatrix ⟨i.val, by omega⟩ ⟨w + k.val, by omega⟩ = 0 := by
    intro i k hik
    have hne : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨w + k.val, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [Matrix.charmatrix_apply_ne _ _ _ hne, hcol (by dsimp; omega)]
    have hne2 : i.val + w ≠ w + k.val := by omega
    simp [hne2]
  have helim : ∀ (i : Fin (N - w)) (q : Fin w),
      B.charmatrix ⟨i.val, by omega⟩ ⟨q.val, by omega⟩ +
        ∑ k : Fin (N - w), B.charmatrix ⟨i.val, by omega⟩ ⟨w + k.val, by omega⟩ * V k q = 0 := by
    intro i q
    have hrem_div : i.val = (i.val / w) * w + i.val % w := by
      rw [mul_comm]; exact (Nat.div_add_mod i.val w).symm
    have hM_iq : B.charmatrix ⟨i.val, by omega⟩ ⟨q.val, by omega⟩ =
        (if i.val = q.val then (X : R[X]) else 0) -
          (if i.val / w = n - 1 - m ∧ i.val % w = q.val then 1 else 0) := by
      have hB : B ⟨i.val, by omega⟩ ⟨q.val, by omega⟩ =
          if i.val / w = n - 1 - m ∧ i.val % w = q.val then 1 else 0 := by
        rw [htop i.isLt q.isLt]
        have hiff : i.val = (n - 1 - m) * w + q.val ↔
            i.val / w = n - 1 - m ∧ i.val % w = q.val := by
          constructor
          · intro h
            have hdiv : i.val / w = n - 1 - m := by
              rw [h, mul_comm (n - 1 - m) w, Nat.mul_add_div hw_pos,
                Nat.div_eq_of_lt q.isLt, add_zero]
            have hmod : i.val % w = q.val := by
              rw [h, mul_comm (n - 1 - m) w, Nat.mul_add_mod, Nat.mod_eq_of_lt q.isLt]
            exact ⟨hdiv, hmod⟩
          · rintro ⟨hd, hrm⟩
            rw [hrem_div, hd, hrm]
        simp [hiff]
      by_cases heq : i.val = q.val
      · have hfeq : (⟨i.val, by omega⟩ : Fin N) = ⟨q.val, by omega⟩ := Fin.ext heq
        have hcm_eq : B.charmatrix ⟨i.val, by omega⟩ ⟨q.val, by omega⟩ =
            X - C (B ⟨i.val, by omega⟩ ⟨q.val, by omega⟩) := by
          rw [hfeq, Matrix.charmatrix_apply_eq]
        rw [hcm_eq, hB, ite_eq_left heq]
        split_ifs <;> simp
      · have hfne : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨q.val, by omega⟩ := fun h ↦
          heq (congrArg Fin.val h)
        rw [Matrix.charmatrix_apply_ne _ _ _ hfne, hB, ite_eq_right heq, zero_sub]
        split_ifs <;> simp
    by_cases hiw : i.val < w
    · have hdiv0 : i.val / w = 0 := Nat.div_eq_of_lt hiw
      have hmod : i.val % w = i.val := Nat.mod_eq_of_lt hiw
      have hsum : ∑ k : Fin (N - w),
          B.charmatrix ⟨i.val, by omega⟩ ⟨w + k.val, by omega⟩ * V k q = -V i q := by
        rw [Finset.sum_eq_single i]
        · rw [hdiag i, neg_one_mul]
        · intro k _ hki
          have hne : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨w + k.val, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : i.val + w ≠ w + k.val := fun h ↦ hki (Fin.ext (by omega))
          rw [Matrix.charmatrix_apply_ne _ _ _ hne, hcol (by dsimp; omega)]
          simp [hne2]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hM_iq, hsum]
      simp only [V, Matrix.of_apply, hdiv0, hmod]
      by_cases hq : i.val = q.val
      · have hrec := mtElimPoly_recurrence (R := R) hmn 0
        rw [mtElimPoly_zero] at hrec
        simp only [hq, ↓reduceIte, and_true, zero_add]
        linear_combination hrec
      · simp [hq]
    · have hi_ge : w ≤ i.val := not_lt.mp hiw
      let kPrev : Fin (N - w) := ⟨i.val - w, by omega⟩
      have hne_pk : kPrev ≠ i := by
        intro h; have := congrArg Fin.val h; dsimp [kPrev] at this; omega
      have hsum : ∑ k : Fin (N - w),
          B.charmatrix ⟨i.val, by omega⟩ ⟨w + k.val, by omega⟩ * V k q =
          X * V kPrev q - V i q := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kPrev)]
        have h1 : B.charmatrix ⟨i.val, by omega⟩ ⟨w + kPrev.val, by omega⟩ = X := by
          have heq : (⟨i.val, by omega⟩ : Fin N) = ⟨w + kPrev.val, by omega⟩ := by
            apply Fin.ext; dsimp [kPrev]; omega
          rw [heq, Matrix.charmatrix_apply_eq, hcol (by dsimp [kPrev]; omega)]
          simp [hw0]
        rw [h1]
        have h2 : ∑ k ∈ Finset.univ.erase kPrev,
            B.charmatrix ⟨i.val, by omega⟩ ⟨w + k.val, by omega⟩ * V k q = -V i q := by
          rw [Finset.sum_eq_single i]
          · rw [hdiag i, neg_one_mul]
          · intro k hk hki
            have hkprev : k ≠ kPrev := (Finset.mem_erase.mp hk).1
            have hne : (⟨i.val, by omega⟩ : Fin N) ≠ ⟨w + k.val, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this
              exact hkprev (Fin.ext (by dsimp [kPrev]; omega))
            have hne2 : i.val + w ≠ w + k.val := fun h ↦ hki (Fin.ext (by omega))
            rw [Matrix.charmatrix_apply_ne _ _ _ hne, hcol (by dsimp; omega)]
            simp [hne2]
          · intro hmem
            exact absurd (Finset.mem_erase.mpr ⟨hne_pk.symm, Finset.mem_univ i⟩) hmem
        rw [h2, sub_eq_add_neg]
      have hkPrev_mod : kPrev.val % w = i.val % w := by
        dsimp [kPrev]
        have hsub : i.val - w + w = i.val := Nat.sub_add_cancel hi_ge
        conv_rhs => rw [← hsub]
        rw [Nat.add_mod_right]
      have hkPrev_div : kPrev.val / w + 1 = i.val / w := by
        dsimp [kPrev]
        have hsub : i.val - w + w = i.val := Nat.sub_add_cancel hi_ge
        conv_rhs => rw [← hsub]
        rw [Nat.add_div_right _ hw_pos]
      have hne_iq : i.val ≠ q.val := by omega
      rw [hM_iq, ite_eq_right hne_iq, zero_sub, hsum]
      simp only [V, Matrix.of_apply, hkPrev_mod, hkPrev_div]
      by_cases hmod : i.val % w = q.val
      · have hrec := mtElimPoly_recurrence (R := R) hmn (i.val / w)
        simp only [hmod, and_true, ↓reduceIte]
        linear_combination hrec
      · simp [hmod]
  exact det_blockShift_eq hN_ge B.charmatrix V hdiag hupper helim

end Papers.arxiv_2101_11350
