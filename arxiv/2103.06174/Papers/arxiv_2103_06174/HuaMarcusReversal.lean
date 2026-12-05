module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yan Xi, Fuzhen Zhang, "Some matrix
   inequalities of log-majorization type", arXiv:2103.06174, https://arxiv.org/abs/2103.06174,
   DOI: https://doi.org/10.4153/s0008439521000102. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06174.Defs

import PaperLib.Analysis.Matrix.ProductEigenvalues
import Papers.arxiv_2103_06174.MainResults

/-!
# Reversal Inequalities of Hua–Marcus–Zhang Type

This module formalizes the upper-bound reversal inequalities from Section 4 of Xi and Zhang
(`arXiv:2103.06174`, lines 737–796):

1. **Matrix algebraic identity** (`zhang_matrix_identity`):
   `1 + Aᴴ * A =`
   `(A + B)ᴴ * (1 + B * Bᴴ)⁻¹ * (A + B) + (1 - Aᴴ * B) * (1 + Bᴴ * B)⁻¹ * (1 - Aᴴ * B)ᴴ`.
2. **Subsequence singular-value upper bound** (`subsequence_singularValues_sub_upper_bound`,
   Theorem 4.2, `\label{thm5}`): upper bound on
   `∏ t : Fin k, singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) ^ 2` for arbitrary square matrices
   `A, B`.
3. **Determinant reversals** (`hua_det_reversal_refined` and `zhang_det_reversal`, Corollary 4.2,
   `\label{cor3.2}` / `\label{thm-Zhang-2}`): specializing `k = n` yields the refined and
   classical Zhang determinant reversal inequalities.
4. **Non-vacuity witness** (`hua_marcus_nonvacuity_witness`): concrete non-commuting `Fin 2`
   strict contractions satisfying all forward and reversal hypotheses jointly.

## Main declarations

* `Papers.«arxiv-2103.06174».zhang_matrix_identity`
* `Papers.«arxiv-2103.06174».subsequence_singularValues_sub_upper_bound`
* `Papers.«arxiv-2103.06174».hua_det_reversal_refined`
* `Papers.«arxiv-2103.06174».zhang_det_reversal`
* `Papers.«arxiv-2103.06174».hua_marcus_nonvacuity_witness`

## Source correspondence

* `main.tex` (Section 4, lines 737–796: Theorem `\label{thm5}`,
  Corollary `\label{cor3.2}`, and reversal `\label{thm-Zhang-2}`) of `arXiv:2103.06174`.

## Formalization notes

* None.
-/

public section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace Papers.arxiv_2103_06174

section ReversalHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma two_pow_sub_two_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ (2 : ℝ) ^ k - 2 := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_self_pow (by omega : k ≠ 0) 2
  linarith

private lemma one_sub_half_sq_ofReal :
    (1 : 𝕜) - ((1 / 2 : ℝ) : 𝕜) * ((1 / 2 : ℝ) : 𝕜) = ((3 / 4 : ℝ) : 𝕜) := by
  rw [← RCLike.ofReal_mul, ← RCLike.ofReal_one, ← RCLike.ofReal_sub]
  congr 1; norm_num

private lemma ofReal_three_fourths_pos : (0 : 𝕜) < ((3 / 4 : ℝ) : 𝕜) :=
  RCLike.ofReal_pos.mpr (by norm_num)

private lemma eigenvalues₀_eq_of_charpoly_prod {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n 𝕜} (hM : M.IsHermitian) {μ : Fin (Fintype.card n) → ℝ} (hanti : Antitone μ)
    (hchar : M.charpoly = ∏ i : Fin (Fintype.card n), (Polynomial.X - Polynomial.C (μ i : 𝕜))) :
    hM.eigenvalues₀ = μ := by
  have hroots : (M.charpoly.roots.map RCLike.re) = Multiset.map μ Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp [Function.comp_def]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  apply List.ofFn_injective
  rw [← hM.sort_roots_charpoly_eq_eigenvalues₀]
  simp only [hroots, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hanti.sortedGE_ofFn

private lemma re_det_eq_prod_eigenvalues₀ {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    RCLike.re M.det = ∏ j : Fin (Fintype.card n), hM.eigenvalues₀ j := by
  rw [hM.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod, RCLike.ofReal_re]
  exact (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
    fun i ↦ (hM.eigenvalues_apply_equivOfCardEq i).symm).symm

private lemma finCast_eq_finIdx {n : ℕ} (j : Fin n) :
    Fin.cast (Fintype.card_fin n).symm j = finIdx j :=
  Fin.ext rfl

private lemma eigenvalues₀_one_add {n : ℕ} {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian)
    (j : Fin n) :
    (IsHermitian.add isHermitian_one hM).eigenvalues₀ (finIdx j) =
      1 + hM.eigenvalues₀ (finIdx j) := by
  let μ : Fin (Fintype.card (Fin n)) → ℝ := fun r ↦ 1 + hM.eigenvalues₀ r
  have hanti : Antitone μ := fun r₁ r₂ hr ↦ by
    dsimp [μ]; linarith [hM.eigenvalues₀_antitone hr]
  let U : Matrix (Fin n) (Fin n) 𝕜 := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜)
  let D : Matrix (Fin n) (Fin n) 𝕜 :=
    diagonal fun i : Fin n ↦ ((1 + hM.eigenvalues i : ℝ) : 𝕜)
  have heq : 1 + M = U * D * Uᴴ := by
    have hspec : M = U * diagonal (fun i : Fin n ↦ (hM.eigenvalues i : 𝕜)) * Uᴴ := by
      have h0 := hM.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
    have hUU' : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
    calc
      1 + M = U * Uᴴ + U * diagonal (fun i : Fin n ↦ (hM.eigenvalues i : 𝕜)) * Uᴴ := by
        rw [hUU']; conv_lhs => rhs; rw [hspec]
      _ = U * (1 + diagonal (fun i : Fin n ↦ (hM.eigenvalues i : 𝕜))) * Uᴴ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
      _ = U * D * Uᴴ := by
        congr 2; ext i j; by_cases hij : i = j <;> simp [D, hij]
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hchar : (1 + M).charpoly =
      ∏ r : Fin (Fintype.card (Fin n)), (Polynomial.X - Polynomial.C (μ r : 𝕜)) := by
    rw [heq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    refine (Fintype.prod_equiv e _ _ fun r ↦ ?_).symm
    have heig : hM.eigenvalues (e r) = hM.eigenvalues₀ r :=
      hM.eigenvalues_apply_equivOfCardEq r
    change Polynomial.X - Polynomial.C (μ r : 𝕜) =
      Polynomial.X - Polynomial.C ((1 + hM.eigenvalues (e r) : ℝ) : 𝕜)
    rw [heig]
  exact congrFun
    (eigenvalues₀_eq_of_charpoly_prod (IsHermitian.add isHermitian_one hM) hanti hchar) (finIdx j)

private lemma eigenvalues₀_eq_mulEigenvalues₀_of_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    {X A B : Matrix n n 𝕜} (hX : X.IsHermitian) (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hchar : X.charpoly = (A * B).charpoly) :
    hX.eigenvalues₀ = hA.mulEigenvalues₀ hB :=
  ((isHermitian_sqrt_mul_mul_sqrt A hB.isHermitian).eigenvalues₀_eq_of_charpoly_eq
    hX (hchar.trans (hA.charpoly_mul_eq_sqrt_mul_mul_sqrt B)).symm).symm

private lemma charpoly_conjTranspose_mul_mul_eq_mul_self_mul {n : Type*} [Fintype n]
    [DecidableEq n] (X Y : Matrix n n 𝕜) :
    (Xᴴ * Y * X).charpoly = (Y * (X * Xᴴ)).charpoly := by
  calc
    (Xᴴ * Y * X).charpoly = ((Xᴴ * Y) * X).charpoly := by simp only [Matrix.mul_assoc]
    _ = (X * (Xᴴ * Y)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = ((X * Xᴴ) * Y).charpoly := by simp only [Matrix.mul_assoc]
    _ = (Y * (X * Xᴴ)).charpoly := Matrix.charpoly_mul_comm _ _

private def revCastLEEmb {n k : ℕ} (hk : k ≤ n) : Fin k ↪o Fin n where
  toFun t := Fin.rev (Fin.castLE hk t.rev)
  inj' _ _ h := Fin.rev_injective (Fin.castLE_injective hk (Fin.rev_injective h))
  map_rel_iff' {t₁ t₂} := by
    change (Fin.rev (Fin.castLE hk t₁.rev) ≤ Fin.rev (Fin.castLE hk t₂.rev)) ↔ t₁ ≤ t₂
    simp only [Fin.le_def, Fin.val_rev, Fin.val_castLE]
    have h1 : t₁.rev.1 < n := lt_of_lt_of_le t₁.rev.isLt hk
    have h2 : t₂.rev.1 < n := lt_of_lt_of_le t₂.rev.isLt hk
    omega

private lemma revCastLEEmb_apply {n k : ℕ} (hk : k ≤ n) (t : Fin k) :
    revCastLEEmb hk t = Fin.rev (Fin.castLE hk t.rev) :=
  rfl

private lemma card_rev_castLE_eq_finIdx {n k : ℕ} (hk : k ≤ n) (I : Fin k ↪o Fin n) (t : Fin k) :
    Fin.rev (Fin.castLE (by simpa using Fintype.card_le_of_injective I I.injective) t) =
      finIdx (Fin.rev (Fin.castLE hk t)) :=
  Fin.ext (by simp)

private lemma prod_mulEigenvalues₀_revCastLE_ge {n k : ℕ} (hk : k ≤ n)
    {X Y : Matrix (Fin n) (Fin n) 𝕜} (hX : X.PosDef) :
    (∏ t : Fin k,
      (hX.isHermitian.eigenvalues₀ (finIdx (Fin.castLE hk t)))⁻¹ *
        singularValue₀ Y (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2) ≤
    ∏ t : Fin k,
      (hX.inv.posSemidef.mulEigenvalues₀ (posSemidef_self_mul_conjTranspose Y))
        (finIdx (Fin.rev (Fin.castLE hk t))) := by
  have hY_psd : (Y * Yᴴ).PosSemidef := posSemidef_self_mul_conjTranspose Y
  have hlwz := hX.inv.posSemidef.le_prod_mulEigenvalues₀ hY_psd (revCastLEEmb hk)
  simp_rw [card_rev_castLE_eq_finIdx hk (revCastLEEmb hk), finCast_eq_finIdx] at hlwz
  have hrew_rhs :
      (∏ t : Fin k,
        (hX.inv.posSemidef.mulEigenvalues₀ hY_psd) (finIdx (revCastLEEmb hk t))) =
      ∏ t : Fin k,
        (hX.inv.posSemidef.mulEigenvalues₀ hY_psd) (finIdx (Fin.rev (Fin.castLE hk t))) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun t ↦ by
      dsimp [revCastLEEmb]; congr 2
  have hrew_lhs :
      (∏ t : Fin k,
        hX.inv.isHermitian.eigenvalues₀ (finIdx (revCastLEEmb hk t)) *
          hY_psd.isHermitian.eigenvalues₀ (finIdx (Fin.rev (Fin.castLE hk t)))) =
      ∏ t : Fin k,
        (hX.isHermitian.eigenvalues₀ (finIdx (Fin.castLE hk t)))⁻¹ *
          singularValue₀ Y (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2 := by
    rw [Finset.prod_mul_distrib]
    have hfirst :
        (∏ t : Fin k, hX.inv.isHermitian.eigenvalues₀ (finIdx (revCastLEEmb hk t))) =
        ∏ t : Fin k, (hX.isHermitian.eigenvalues₀ (finIdx (Fin.castLE hk t)))⁻¹ := by
      refine Fintype.prod_equiv Fin.revPerm _ _ fun t ↦ ?_
      have hidx : finIdx (revCastLEEmb hk t) = finIdx (Fin.rev (Fin.castLE hk (Fin.revPerm t))) :=
        Fin.ext (by simp [revCastLEEmb_apply])
      rw [hidx, hX.eigenvalues₀_inv]
      dsimp only
      congr 2; exact Fin.ext (by simp; omega)
    have hsecond :
        (∏ t : Fin k, hY_psd.isHermitian.eigenvalues₀ (finIdx (Fin.rev (Fin.castLE hk t)))) =
        ∏ t : Fin k, singularValue₀ Y (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2 := by
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have heq_sv : hY_psd.isHermitian.eigenvalues₀ =
          (isHermitian_conjTranspose_mul_self Y).eigenvalues₀ :=
        (Matrix.eigenvalues₀_conjTranspose_mul_self_eq Y).symm
      rw [heq_sv, ← singularValue₀_sq Y]
    rw [hfirst, hsecond, ← Finset.prod_mul_distrib]
  rw [← Finset.prod_mul_distrib] at hlwz
  calc
    (∏ t : Fin k,
        (hX.isHermitian.eigenvalues₀ (finIdx (Fin.castLE hk t)))⁻¹ *
          singularValue₀ Y (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2)
        = ∏ t : Fin k,
            hX.inv.isHermitian.eigenvalues₀ (finIdx (revCastLEEmb hk t)) *
              hY_psd.isHermitian.eigenvalues₀ (finIdx (Fin.rev (Fin.castLE hk t))) :=
          hrew_lhs.symm
    _ ≤ ∏ t : Fin k,
          (hX.inv.posSemidef.mulEigenvalues₀ hY_psd) (finIdx (revCastLEEmb hk t)) := hlwz
    _ = ∏ t : Fin k,
          (hX.inv.posSemidef.mulEigenvalues₀ hY_psd) (finIdx (Fin.rev (Fin.castLE hk t))) :=
          hrew_rhs

private lemma prod_rev_eq_prod {n : ℕ} (f : Fin n → ℝ) :
    (∏ t : Fin n, f (Fin.rev (Fin.castLE (le_refl n) t))) = ∏ j : Fin n, f j :=
  Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl

/-- **Reversal matrix identity** (`main.tex:751-757`): for arbitrary matrices `A` and `B`,
`1 + Aᴴ * A =`
`(A + B)ᴴ * (1 + B * Bᴴ)⁻¹ * (A + B) + (1 - Aᴴ * B) * (1 + Bᴴ * B)⁻¹ * (1 - Aᴴ * B)ᴴ`. -/
theorem zhang_matrix_identity {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n 𝕜) :
    1 + Aᴴ * A =
      (A + B)ᴴ * (1 + B * Bᴴ)⁻¹ * (A + B) +
        (1 - Aᴴ * B) * (1 + Bᴴ * B)⁻¹ * (1 - Aᴴ * B)ᴴ := by
  have h1_pd : (1 + Bᴴ * B).PosDef :=
    Matrix.PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self B)
  have h2_pd : (1 + B * Bᴴ).PosDef :=
    Matrix.PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose B)
  have h1_det : IsUnit (1 + Bᴴ * B).det := (Matrix.isUnit_iff_isUnit_det _).mp h1_pd.isUnit
  have h2_det : IsUnit (1 + B * Bᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp h2_pd.isUnit
  set Y₁ : Matrix n n 𝕜 := (1 + Bᴴ * B)⁻¹
  set Y₂ : Matrix n n 𝕜 := (1 + B * Bᴴ)⁻¹
  have hY₁_left : Y₁ * (1 + Bᴴ * B) = 1 := Matrix.nonsing_inv_mul _ h1_det
  have hY₁_right : (1 + Bᴴ * B) * Y₁ = 1 := Matrix.mul_nonsing_inv _ h1_det
  have hY₂_left : Y₂ * (1 + B * Bᴴ) = 1 := Matrix.nonsing_inv_mul _ h2_det
  have hY₂_right : (1 + B * Bᴴ) * Y₂ = 1 := Matrix.mul_nonsing_inv _ h2_det
  have h_comm₁ : (1 + B * Bᴴ) * B = B * (1 + Bᴴ * B) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have h_inter₁ : B * Y₁ = Y₂ * B := by
    calc
      B * Y₁ = (Y₂ * (1 + B * Bᴴ)) * (B * Y₁) := by rw [hY₂_left, Matrix.one_mul]
      _ = Y₂ * (((1 + B * Bᴴ) * B) * Y₁) := by simp only [Matrix.mul_assoc]
      _ = Y₂ * ((B * (1 + Bᴴ * B)) * Y₁) := by rw [h_comm₁]
      _ = Y₂ * (B * ((1 + Bᴴ * B) * Y₁)) := by simp only [Matrix.mul_assoc]
      _ = Y₂ * B := by rw [hY₁_right, Matrix.mul_one]
  have h_comm₂ : Bᴴ * (1 + B * Bᴴ) = (1 + Bᴴ * B) * Bᴴ := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have h_inter₂ : Bᴴ * Y₂ = Y₁ * Bᴴ := by
    calc
      Bᴴ * Y₂ = (Y₁ * (1 + Bᴴ * B)) * (Bᴴ * Y₂) := by rw [hY₁_left, Matrix.one_mul]
      _ = Y₁ * (((1 + Bᴴ * B) * Bᴴ) * Y₂) := by simp only [Matrix.mul_assoc]
      _ = Y₁ * ((Bᴴ * (1 + B * Bᴴ)) * Y₂) := by rw [← h_comm₂]
      _ = Y₁ * (Bᴴ * ((1 + B * Bᴴ) * Y₂)) := by simp only [Matrix.mul_assoc]
      _ = Y₁ * Bᴴ := by rw [hY₂_right, Matrix.mul_one]
  have hY₁_add : Y₁ + Bᴴ * Y₂ * B = 1 := by
    calc
      Y₁ + Bᴴ * Y₂ * B = Y₁ + Bᴴ * (Y₂ * B) := by simp only [Matrix.mul_assoc]
      _ = Y₁ + Bᴴ * (B * Y₁) := by rw [← h_inter₁]
      _ = Y₁ + (Bᴴ * B) * Y₁ := by simp only [Matrix.mul_assoc]
      _ = (1 + Bᴴ * B) * Y₁ := by rw [Matrix.add_mul, Matrix.one_mul]
      _ = 1 := hY₁_right
  have hY₂_add : Y₂ + B * Y₁ * Bᴴ = 1 := by
    calc
      Y₂ + B * Y₁ * Bᴴ = Y₂ + B * (Y₁ * Bᴴ) := by simp only [Matrix.mul_assoc]
      _ = Y₂ + B * (Bᴴ * Y₂) := by rw [← h_inter₂]
      _ = Y₂ + (B * Bᴴ) * Y₂ := by simp only [Matrix.mul_assoc]
      _ = (1 + B * Bᴴ) * Y₂ := by rw [Matrix.add_mul, Matrix.one_mul]
      _ = 1 := hY₂_right
  have hAB_sub : (1 - Aᴴ * B)ᴴ = 1 - Bᴴ * A := by simp [conjTranspose_sub, conjTranspose_mul]
  symm
  calc
    (A + B)ᴴ * Y₂ * (A + B) + (1 - Aᴴ * B) * Y₁ * (1 - Aᴴ * B)ᴴ
        = (Aᴴ + Bᴴ) * Y₂ * (A + B) + (1 - Aᴴ * B) * Y₁ * (1 - Bᴴ * A) := by
          rw [conjTranspose_add, hAB_sub]
    _ = (Aᴴ * Y₂ * A + Aᴴ * B * Y₁ * Bᴴ * A) +
          Aᴴ * (Y₂ * B - B * Y₁) + (Bᴴ * Y₂ - Y₁ * Bᴴ) * A +
          (Y₁ + Bᴴ * Y₂ * B) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
          abel
    _ = Aᴴ * (Y₂ + B * Y₁ * Bᴴ) * A + 1 := by
          conv_lhs =>
            arg 1
            rw [h_inter₁, sub_self, Matrix.mul_zero, h_inter₂, sub_self, Matrix.zero_mul,
              add_zero, add_zero]
          rw [hY₁_add]
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    _ = 1 + Aᴴ * A := by rw [hY₂_add, Matrix.mul_one, add_comm]

end ReversalHelpers

/-! ### 4. Theorem 4.2 and Corollary 4.2: Reversal Inequalities -/

section Reversal

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Theorem 4.2** (`\label{thm5}`, `\label{ReversalLast}`, `main.tex:739-747`): for arbitrary
matrices `A, B : Matrix (Fin n) (Fin n) 𝕜`, `1 ≤ k ≤ n`, and any strictly increasing index
subsequence `I : Fin k ↪o Fin n`,
`∏ t, σ_{I(t)}(1 - AᴴB)² ≤`
`∏ t, (1 + λ_{I(t)}(AᴴA))(1 + λ_t(BᴴB)) - ∏ t, σ_{n-1-t}(A + B)² -`
`(2^k - 2) ∏ t, σ_{I(t)}(1 - AᴴB) σ_{n-1-t}(A + B)`. -/
theorem subsequence_singularValues_sub_upper_bound {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (I : Fin k ↪o Fin n) (A B : Matrix (Fin n) (Fin n) 𝕜) :
    (∏ t : Fin k, singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) ^ 2) ≤
      ∏ t : Fin k,
          (1 + (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (I t))) *
            (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t))) -
        ∏ t : Fin k, singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2 -
        ((2 : ℝ) ^ k - 2) *
          ∏ t : Fin k,
            singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) *
              singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t))) := by
  have h1BB_pd : (1 + Bᴴ * B).PosDef :=
    Matrix.PosDef.one.add_posSemidef (posSemidef_conjTranspose_mul_self B)
  have h1BBt_pd : (1 + B * Bᴴ).PosDef :=
    Matrix.PosDef.one.add_posSemidef (posSemidef_self_mul_conjTranspose B)
  have hB_eig_pos : ∀ j : Fin n,
      0 < 1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx j) := fun j ↦ by
    linarith [Matrix.PosSemidef.eigenvalues₀_nonneg
      (posSemidef_conjTranspose_mul_self B) (finIdx j)]
  set P : Matrix (Fin n) (Fin n) 𝕜 := (A + B)ᴴ * (1 + B * Bᴴ)⁻¹ * (A + B)
  set Q : Matrix (Fin n) (Fin n) 𝕜 := (1 - Aᴴ * B) * (1 + Bᴴ * B)⁻¹ * (1 - Aᴴ * B)ᴴ
  have hP : P.PosSemidef := h1BBt_pd.inv.posSemidef.conjTranspose_mul_mul_same (A + B)
  have hQ : Q.PosSemidef := by
    have heq : Q = ((1 - Aᴴ * B)ᴴ)ᴴ * (1 + Bᴴ * B)⁻¹ * (1 - Aᴴ * B)ᴴ := by simp [Q]
    rw [heq]; exact h1BB_pd.inv.posSemidef.conjTranspose_mul_mul_same (1 - Aᴴ * B)ᴴ
  have hAB_add_psd : ((A + B) * (A + B)ᴴ).PosSemidef := posSemidef_self_mul_conjTranspose (A + B)
  have hP_eig : hP.isHermitian.eigenvalues₀ =
      h1BBt_pd.inv.posSemidef.mulEigenvalues₀ hAB_add_psd :=
    eigenvalues₀_eq_mulEigenvalues₀_of_charpoly hP.isHermitian h1BBt_pd.inv.posSemidef hAB_add_psd
      (charpoly_conjTranspose_mul_mul_eq_mul_self_mul (A + B) (1 + B * Bᴴ)⁻¹)
  have hP_prod_ge :
      (∏ t : Fin k,
        (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))⁻¹ *
          singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2) ≤
      ∏ t : Fin k, hP.isHermitian.eigenvalues₀ (finIdx (Fin.rev (Fin.castLE hk t))) := by
    have hbase := prod_mulEigenvalues₀_revCastLE_ge (Y := A + B) hk h1BBt_pd
    rw [← hP_eig] at hbase
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun t _ ↦ ?_)) hbase
    rw [eigenvalues₀_one_add (isHermitian_mul_conjTranspose_self B),
      Matrix.eigenvalues₀_conjTranspose_mul_self_eq B]
  have h1AB_psd : ((1 - Aᴴ * B)ᴴ * (1 - Aᴴ * B)).PosSemidef :=
    posSemidef_conjTranspose_mul_self (1 - Aᴴ * B)
  have hQ_eig : hQ.isHermitian.eigenvalues₀ =
      h1AB_psd.mulEigenvalues₀ h1BB_pd.inv.posSemidef := by
    refine eigenvalues₀_eq_mulEigenvalues₀_of_charpoly hQ.isHermitian h1AB_psd
      h1BB_pd.inv.posSemidef ?_
    calc
      (((1 - Aᴴ * B) * (1 + Bᴴ * B)⁻¹) * (1 - Aᴴ * B)ᴴ).charpoly
          = ((1 - Aᴴ * B)ᴴ * ((1 - Aᴴ * B) * (1 + Bᴴ * B)⁻¹)).charpoly :=
            Matrix.charpoly_mul_comm _ _
      _ = (((1 - Aᴴ * B)ᴴ * (1 - Aᴴ * B)) * (1 + Bᴴ * B)⁻¹).charpoly := by
            simp only [Matrix.mul_assoc]
  have hQ_prod_ge :
      (∏ t : Fin k,
        (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))⁻¹ *
          singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) ^ 2) ≤
      ∏ t : Fin k, hQ.isHermitian.eigenvalues₀ (finIdx (I t)) := by
    have hlwz := h1AB_psd.le_prod_mulEigenvalues₀ h1BB_pd.inv.posSemidef I
    simp_rw [card_rev_castLE_eq_finIdx hk I] at hlwz
    have hlwz' :
        (∏ t : Fin k, h1AB_psd.isHermitian.eigenvalues₀ (finIdx (I t))) *
            (∏ t : Fin k,
              h1BB_pd.inv.isHermitian.eigenvalues₀ (finIdx (Fin.rev (Fin.castLE hk t)))) ≤
          ∏ t : Fin k, hQ.isHermitian.eigenvalues₀ (finIdx (I t)) := by
      simpa only [hQ_eig] using hlwz
    rw [← Finset.prod_mul_distrib] at hlwz'
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun t _ ↦ ?_)) hlwz'
    have hrev_idx : (finIdx (Fin.castLE hk t).rev).rev = finIdx (Fin.castLE hk t) :=
      Fin.ext (by simp; omega)
    rw [← singularValue₀_sq (1 - Aᴴ * B), h1BB_pd.eigenvalues₀_inv]
    dsimp only
    rw [hrev_idx, eigenvalues₀_one_add (isHermitian_conjTranspose_mul_self B), mul_comm]
  have hthm31 := subsequence_eigenvalues_add_ge hk1 hk I hQ hP
  simp_rw [card_rev_castLE_eq_finIdx hk I, finCast_eq_finIdx] at hthm31
  have hQP_eig : ∀ t : Fin k,
      (hQ.add hP).isHermitian.eigenvalues₀ (finIdx (I t)) =
        1 + (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (I t)) := by
    intro t
    have hsum_eq : Q + P = 1 + Aᴴ * A := by rw [add_comm, ← zhang_matrix_identity A B]
    have hcongr : (hQ.add hP).isHermitian.eigenvalues₀ =
        (IsHermitian.add isHermitian_one (isHermitian_conjTranspose_mul_self A)).eigenvalues₀ := by
      congr 1
    rw [hcongr, eigenvalues₀_one_add (isHermitian_conjTranspose_mul_self A)]
  have hcross_ge :
      (∏ t : Fin k,
        (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))⁻¹ *
          (singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) *
            singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t))))) ≤
      ∏ t : Fin k, √(hQ.isHermitian.eigenvalues₀ (finIdx (I t)) *
        hP.isHermitian.eigenvalues₀ (finIdx (Fin.rev (Fin.castLE hk t)))) := by
    rw [← Real.sqrt_prod Finset.univ fun t _ ↦
      mul_nonneg (hQ.eigenvalues₀_nonneg _) (hP.eigenvalues₀_nonneg _)]
    have hmul_ge := mul_le_mul hQ_prod_ge hP_prod_ge
      (Finset.prod_nonneg fun t _ ↦ mul_nonneg (inv_nonneg.mpr (hB_eig_pos _).le) (sq_nonneg _))
      (Finset.prod_nonneg fun t _ ↦ hQ.eigenvalues₀_nonneg _)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hmul_ge
    calc
      (∏ t : Fin k,
          (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))⁻¹ *
            (singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) *
              singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t)))))
          = √(((∏ t : Fin k,
                (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀
                  (finIdx (Fin.castLE hk t)))⁻¹) *
              ∏ t : Fin k, singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) ^ 2) *
            ((∏ t : Fin k,
                (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀
                  (finIdx (Fin.castLE hk t)))⁻¹) *
              ∏ t : Fin k,
                singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2)) := by
            have hsq_in :
                ((∏ t : Fin k,
                    (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀
                      (finIdx (Fin.castLE hk t)))⁻¹) *
                  ∏ t : Fin k, singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) ^ 2) *
                ((∏ t : Fin k,
                    (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀
                      (finIdx (Fin.castLE hk t)))⁻¹) *
                  ∏ t : Fin k,
                    singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2) =
                ((∏ t : Fin k,
                    (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀
                      (finIdx (Fin.castLE hk t)))⁻¹) *
                  ((∏ t : Fin k, singularValue₀ (1 - Aᴴ * B) (finIdx (I t))) *
                    ∏ t : Fin k,
                      singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t))))) ^ 2 := by
              simp_rw [Finset.prod_pow]; ring
            rw [hsq_in, Real.sqrt_sq]
            · rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
            · exact mul_nonneg (Finset.prod_nonneg fun t _ ↦ inv_nonneg.mpr (hB_eig_pos _).le)
                (mul_nonneg (Finset.prod_nonneg fun t _ ↦ singularValue₀_nonneg _ _)
                  (Finset.prod_nonneg fun t _ ↦ singularValue₀_nonneg _ _))
      _ ≤ √((∏ t : Fin k, hQ.isHermitian.eigenvalues₀ (finIdx (I t))) *
            ∏ t : Fin k, hP.isHermitian.eigenvalues₀ (finIdx (Fin.rev (Fin.castLE hk t)))) :=
          Real.sqrt_le_sqrt hmul_ge
      _ = √(∏ t : Fin k, hQ.isHermitian.eigenvalues₀ (finIdx (I t)) *
            hP.isHermitian.eigenvalues₀ (finIdx (Fin.rev (Fin.castLE hk t)))) := by
          rw [Finset.prod_mul_distrib]
  have hcomb :
      (∏ t : Fin k,
          (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))⁻¹ *
            singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) ^ 2) +
        (∏ t : Fin k,
          (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))⁻¹ *
            singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2) +
        ((2 : ℝ) ^ k - 2) *
          ∏ t : Fin k,
            (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))⁻¹ *
              (singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) *
                singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t)))) ≤
      ∏ t : Fin k, (1 + (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (I t))) := by
    have h3 := mul_le_mul_of_nonneg_left hcross_ge (two_pow_sub_two_nonneg hk1)
    have hsum_eq :
        (∏ t : Fin k, (hQ.add hP).isHermitian.eigenvalues₀ (finIdx (I t))) =
        ∏ t : Fin k, (1 + (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (I t))) :=
      Finset.prod_congr rfl fun t _ ↦ hQP_eig t
    rw [← Real.sqrt_prod Finset.univ fun t _ ↦
      mul_nonneg (hQ.eigenvalues₀_nonneg _) (hP.eigenvalues₀_nonneg _)] at h3
    linarith [hthm31, hQ_prod_ge, hP_prod_ge, h3, hsum_eq]
  have hB_prod_pos :
      0 < ∏ t : Fin k,
        (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t))) :=
    Finset.prod_pos fun t _ ↦ hB_eig_pos (Fin.castLE hk t)
  have hmul := mul_le_mul_of_nonneg_left hcomb hB_prod_pos.le
  have hcancel1 :
      (∏ t : Fin k,
          (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))) *
        (∏ t : Fin k,
          (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))⁻¹ *
            singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) ^ 2) =
      ∏ t : Fin k, singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hne := (hB_eig_pos (Fin.castLE hk t)).ne'; field_simp [hne]
  have hcancel2 :
      (∏ t : Fin k,
          (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))) *
        (∏ t : Fin k,
          (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))⁻¹ *
            singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2) =
      ∏ t : Fin k, singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hne := (hB_eig_pos (Fin.castLE hk t)).ne'; field_simp [hne]
  have hcancel3 :
      (∏ t : Fin k,
          (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))) *
        (((2 : ℝ) ^ k - 2) *
          ∏ t : Fin k,
            (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))⁻¹ *
              (singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) *
                singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t))))) =
      ((2 : ℝ) ^ k - 2) *
        ∏ t : Fin k,
          (singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) *
            singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t)))) := by
    rw [← mul_assoc, mul_comm _ ((2 : ℝ) ^ k - 2), mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    have hne := (hB_eig_pos (Fin.castLE hk t)).ne'; field_simp [hne]
  have hrhs_mul :
      (∏ t : Fin k,
          (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))) *
        (∏ t : Fin k, (1 + (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (I t)))) =
      ∏ t : Fin k,
        (1 + (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (I t))) *
          (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ ↦ mul_comm _ _
  have h1 :
      (∏ t : Fin k,
          (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))) *
        ((∏ t : Fin k,
            (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))⁻¹ *
              singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) ^ 2) +
          (∏ t : Fin k,
            (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))⁻¹ *
              singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2) +
          ((2 : ℝ) ^ k - 2) *
            ∏ t : Fin k,
              (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀
                (finIdx (Fin.castLE hk t)))⁻¹ *
                (singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) *
                  singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t))))) =
      (∏ t : Fin k, singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) ^ 2) +
        (∏ t : Fin k, singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2) +
        ((2 : ℝ) ^ k - 2) *
          ∏ t : Fin k,
            (singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) *
              singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE hk t)))) := by
    rw [mul_add, mul_add, hcancel1, hcancel2, hcancel3]
  rw [h1, hrhs_mul] at hmul
  linarith

/-- **Corollary 4.2 (refined reversal)** (`\label{cor3.2}`, `main.tex:784-789`): setting `k = n` in
Theorem 4.2 gives for arbitrary `A, B : Matrix (Fin n) (Fin n) 𝕜` (`1 ≤ n`),
`|det(1 - Aᴴ B)|² ≤`
`det(1 + Aᴴ A) det(1 + Bᴴ B) - |det(A + B)|² - (2^n - 2) |det(1 - Aᴴ B)| |det(A + B)|`. -/
theorem hua_det_reversal_refined {n : ℕ} (hn : 1 ≤ n) (A B : Matrix (Fin n) (Fin n) 𝕜) :
    ‖(1 - Aᴴ * B).det‖ ^ 2 ≤
      RCLike.re (1 + Aᴴ * A).det * RCLike.re (1 + Bᴴ * B).det - ‖(A + B).det‖ ^ 2 -
        ((2 : ℝ) ^ n - 2) * ‖(1 - Aᴴ * B).det‖ * ‖(A + B).det‖ := by
  have hthm := subsequence_singularValues_sub_upper_bound
    hn (le_refl n) (RelEmbedding.refl (· ≤ ·)) A B
  simp only [RelEmbedding.refl_apply] at hthm
  have hlhs :
      (∏ t : Fin n, singularValue₀ (1 - Aᴴ * B) (finIdx t) ^ 2) = ‖(1 - Aᴴ * B).det‖ ^ 2 := by
    rw [← prod_singularValue₀_sq_eq_norm_det_sq, Finset.prod_pow]
    congr 1
    exact Fintype.prod_equiv (finCongr (Fintype.card_fin n)).symm _ _ fun j ↦ by
      congr 1
  have hdet_A :
      (∏ t : Fin n, (1 + (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx t))) =
      RCLike.re (1 + Aᴴ * A).det := by
    rw [re_det_eq_prod_eigenvalues₀
      (IsHermitian.add isHermitian_one (isHermitian_conjTranspose_mul_self A))]
    refine Fintype.prod_equiv (finCongr (Fintype.card_fin n)).symm _ _ fun r ↦ ?_
    have hidx : (finCongr (Fintype.card_fin n)).symm r = finIdx r := Fin.ext (by simp)
    rw [hidx, eigenvalues₀_one_add (isHermitian_conjTranspose_mul_self A)]
  have hdet_B :
      (∏ t : Fin n,
        (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀
          (finIdx (Fin.castLE (le_refl n) t)))) =
      RCLike.re (1 + Bᴴ * B).det := by
    rw [re_det_eq_prod_eigenvalues₀
      (IsHermitian.add isHermitian_one (isHermitian_conjTranspose_mul_self B))]
    refine Fintype.prod_equiv (finCongr (Fintype.card_fin n)).symm _ _ fun r ↦ ?_
    have hidx : (finCongr (Fintype.card_fin n)).symm r = finIdx (Fin.castLE (le_refl n) r) :=
      Fin.ext (by simp)
    rw [hidx, eigenvalues₀_one_add (isHermitian_conjTranspose_mul_self B)]
  have hterm1 :
      (∏ t : Fin n,
        (1 + (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx t)) *
          (1 + (isHermitian_conjTranspose_mul_self B).eigenvalues₀
            (finIdx (Fin.castLE (le_refl n) t)))) =
      RCLike.re (1 + Aᴴ * A).det * RCLike.re (1 + Bᴴ * B).det := by
    rw [Finset.prod_mul_distrib, hdet_A, hdet_B]
  have hterm2 :
      (∏ t : Fin n, singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE (le_refl n) t))) ^ 2) =
      ‖(A + B).det‖ ^ 2 := by
    rw [prod_rev_eq_prod fun j ↦ singularValue₀ (A + B) (finIdx j) ^ 2,
      ← prod_singularValue₀_sq_eq_norm_det_sq, Finset.prod_pow]
    congr 1
    exact Fintype.prod_equiv (finCongr (Fintype.card_fin n)).symm _ _ fun j ↦ by
      congr 1
  have hterm3 :
      ((2 : ℝ) ^ n - 2) *
        (∏ t : Fin n,
          singularValue₀ (1 - Aᴴ * B) (finIdx t) *
            singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE (le_refl n) t)))) =
      ((2 : ℝ) ^ n - 2) * ‖(1 - Aᴴ * B).det‖ * ‖(A + B).det‖ := by
    have hp1 : (∏ t : Fin n, singularValue₀ (1 - Aᴴ * B) (finIdx t)) = ‖(1 - Aᴴ * B).det‖ := by
      rw [← prod_singularValue₀_eq_norm_det]
      exact Fintype.prod_equiv (finCongr (Fintype.card_fin n)).symm _ _ fun j ↦ by
        congr 1
    have hp2 :
        (∏ t : Fin n, singularValue₀ (A + B) (finIdx (Fin.rev (Fin.castLE (le_refl n) t)))) =
        ‖(A + B).det‖ := by
      rw [prod_rev_eq_prod fun j ↦ singularValue₀ (A + B) (finIdx j),
        ← prod_singularValue₀_eq_norm_det]
      exact Fintype.prod_equiv (finCongr (Fintype.card_fin n)).symm _ _ fun j ↦ by
        congr 1
    rw [Finset.prod_mul_distrib, hp1, hp2, mul_assoc]
  rw [hlhs, hterm1, hterm2, hterm3] at hthm
  exact hthm

/-- **Zhang's determinant reversal inequality** (`\label{thm-Zhang-2}`, `\label{cor3.2}`,
`main.tex:623-625`, `791-794`): for arbitrary `A, B : Matrix (Fin n) (Fin n) 𝕜` (`1 ≤ n`),
`|det(1 - Aᴴ B)|² ≤ det(1 + Aᴴ A) det(1 + Bᴴ B) - |det(A + B)|²`. -/
theorem zhang_det_reversal {n : ℕ} (hn : 1 ≤ n) (A B : Matrix (Fin n) (Fin n) 𝕜) :
    ‖(1 - Aᴴ * B).det‖ ^ 2 ≤
      RCLike.re (1 + Aᴴ * A).det * RCLike.re (1 + Bᴴ * B).det - ‖(A + B).det‖ ^ 2 := by
  have href := hua_det_reversal_refined hn A B
  have hrem : 0 ≤ ((2 : ℝ) ^ n - 2) * ‖(1 - Aᴴ * B).det‖ * ‖(A + B).det‖ :=
    mul_nonneg (mul_nonneg (two_pow_sub_two_nonneg hn) (norm_nonneg _)) (norm_nonneg _)
  linarith

end Reversal

/-! ### 5. Non-Vacuity Witness on `Fin 2` -/

section Witness

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Concrete non-commuting `Fin 2` witness jointly satisfying all hypotheses of Theorems 4.1, 4.2
and Corollaries 4.1, 4.2: `A = !![1 / 2, 0; 0, 0]` and `B = !![0, 1 / 2; 0, 0]` satisfy
`A * B ≠ B * A`, `A ≠ B`, `IsStrictContractive A`, and `IsStrictContractive B`. -/
theorem hua_marcus_nonvacuity_witness :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of ![![((1 / 2 : ℝ) : 𝕜), 0], ![0, 0]]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 :=
      Matrix.of ![![0, ((1 / 2 : ℝ) : 𝕜)], ![0, 0]]
    A * B ≠ B * A ∧ A ≠ B ∧
      IsStrictContractive A ∧ IsStrictContractive B ∧
      IsContractive A ∧ IsContractive B ∧
      RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det + ‖(A - B).det‖ ^ 2 +
        ((2 : ℝ) ^ 2 - 2) * √(RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det) *
          ‖(A - B).det‖ ≤
        ‖(1 - Aᴴ * B).det‖ ^ 2 ∧
      ‖(1 - Aᴴ * B).det‖ ^ 2 ≤
        RCLike.re (1 + Aᴴ * A).det * RCLike.re (1 + Bᴴ * B).det - ‖(A + B).det‖ ^ 2 := by
  intro A B
  have hnoncomm : A * B ≠ B * A := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ RCLike.re (M 0 1)) h
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hne : A ≠ B := by
    intro h
    have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) 𝕜 ↦ M 0 0) h
    have h00 : ((1 / 2 : ℝ) : 𝕜) = 0 := by simp [A, B] at h'
    exact absurd (congrArg RCLike.re h00) (by norm_num)
  have heqA : 1 - Aᴴ * A = diagonal ![((3 / 4 : ℝ) : 𝕜), ((1 : ℝ) : 𝕜)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [A, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        diagonal_apply, RCLike.star_def, RCLike.conj_ofReal, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, one_ne_zero, zero_ne_one, ↓reduceIte, mul_zero, zero_mul, add_zero,
        sub_zero, sub_self, RCLike.ofReal_one, map_zero]
    exact one_sub_half_sq_ofReal
  have hA : IsStrictContractive A := by
    rw [isStrictContractive_def, heqA]
    refine PosDef.diagonal fun i ↦ ?_
    fin_cases i
    · exact ofReal_three_fourths_pos (𝕜 := 𝕜)
    · simp
  have heqB : 1 - Bᴴ * B = diagonal ![((1 : ℝ) : 𝕜), ((3 / 4 : ℝ) : 𝕜)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [B, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        diagonal_apply, RCLike.star_def, RCLike.conj_ofReal, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, one_ne_zero, zero_ne_one, ↓reduceIte, mul_zero, zero_mul, add_zero,
        sub_zero, sub_self, RCLike.ofReal_one, map_zero]
    exact one_sub_half_sq_ofReal
  have hB : IsStrictContractive B := by
    rw [isStrictContractive_def, heqB]
    refine PosDef.diagonal fun i ↦ ?_
    fin_cases i
    · simp
    · exact ofReal_three_fourths_pos (𝕜 := 𝕜)
  have hdetA : RCLike.re (1 - Aᴴ * A).det = 3 / 4 := by
    rw [heqA]
    simp [Matrix.det_diagonal, -map_div₀]
  have hdetB : RCLike.re (1 - Bᴴ * B).det = 3 / 4 := by
    rw [heqB]
    simp [Matrix.det_diagonal, -map_div₀]
  have hdetSub : (A - B).det = 0 := by
    simp [A, B, Matrix.det_fin_two]
  have hdetOneSub : (1 - Aᴴ * B).det = 1 := by
    simp [A, B, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  have hhua :
      RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det + ‖(A - B).det‖ ^ 2 +
        ((2 : ℝ) ^ 2 - 2) * √(RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det) *
          ‖(A - B).det‖ ≤
        ‖(1 - Aᴴ * B).det‖ ^ 2 := by
    rw [hdetA, hdetB, hdetSub, hdetOneSub]
    norm_num
  exact ⟨hnoncomm, hne, hA, hB, hA.isContractive, hB.isContractive,
    hhua,
    zhang_det_reversal (by norm_num) A B⟩

end Witness

end Papers.arxiv_2103_06174
