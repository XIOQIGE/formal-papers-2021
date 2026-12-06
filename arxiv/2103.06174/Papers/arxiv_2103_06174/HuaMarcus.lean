module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yan Xi, Fuzhen Zhang, "Some matrix
   inequalities of log-majorization type", arXiv:2103.06174 (v1), https://arxiv.org/abs/2103.06174,
   DOI: https://doi.org/10.4153/s0008439521000102. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06174.Defs

import PaperLib.Analysis.Matrix.CongruenceDiag
import PaperLib.Analysis.Matrix.ProductEigenvalues
import PaperLib.Analysis.Matrix.SchurTriangular
import Papers.arxiv_2103_06174.MainResults
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Hua–Marcus Inequalities for Contractive Matrices

This module formalizes the forward Hua–Marcus inequalities from Section 4 of Xi and Zhang
(`arXiv:2103.06174v1`):

1. **Contractive Schur-complement identity** (`hua_matrix_identity`):
   `(1 - Bᴴ * B) + (A - B)ᴴ * (1 - A * Aᴴ)⁻¹ * (A - B) =`
   `(1 - Bᴴ * A) * (1 - Aᴴ * A)⁻¹ * (1 - Aᴴ * B)`
   for strictly contractive `A`.
2. **Subsequence singular-value lower bound for strict contractions**
   (`subsequence_singularValues_sub_strictContraction_ge`, Theorem 4.3, Eq. (4.6)): lower bound on
   `∏ t : Fin k, singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) ^ 2` for `A, B ∈ \mathcal{SC}_{n × n}`.
3. **Hua's determinant inequalities and Marcus's eigenvalue/singular-value inequalities**:
   * `hua_det_inequality_refined` (Corollary 4.1), `hua_det_inequality` (Theorem 4.1, Eq. (4.1)),
     and `hua_det_inequality_weak` (Theorem 4.1, Eq. (4.2)).
   * `hua_det_inequality_fin_one_counterexample` (explicit `Fin 1` counterexample),
     `hua_det_inequality_fin_one_eq` (equality identity for all `1 × 1` matrices),
     `hua_det_inequality_eq_iff` (Hua's equality characterization for `n ≥ 2`), and
     `hua_det_inequality_eq_iff_of_one_le` (sharp `n = 1 ∨ A = B` characterization for `n ≥ 1`).
   * `eigenModulus₀` (with `eigenModulus₀_def`, `eigenModulus₀_apply`, `eigenModulus₀_nonneg`,
     `eigenModulus₀_antitone`), `marcus_singularValues_inequality`, and
     `marcus_eigenvalues_inequality` for contractive matrices `A, B ∈ \mathcal{C}_{n × n}`.

## Main declarations

* `Papers.arxiv_2103_06174.eigenModulus₀`, `Papers.arxiv_2103_06174.eigenModulus₀_def`,
  `Papers.arxiv_2103_06174.eigenModulus₀_apply`,
  `Papers.arxiv_2103_06174.eigenModulus₀_nonneg`,
  `Papers.arxiv_2103_06174.eigenModulus₀_antitone`
* `Papers.arxiv_2103_06174.hua_matrix_identity`
* `Papers.arxiv_2103_06174.subsequence_singularValues_sub_strictContraction_ge`
* `Papers.arxiv_2103_06174.hua_det_inequality_refined`
* `Papers.arxiv_2103_06174.hua_det_inequality`
* `Papers.arxiv_2103_06174.hua_det_inequality_weak`
* `Papers.arxiv_2103_06174.hua_det_inequality_fin_one_counterexample`
* `Papers.arxiv_2103_06174.hua_det_inequality_fin_one_eq`
* `Papers.arxiv_2103_06174.hua_det_inequality_eq_iff`
* `Papers.arxiv_2103_06174.hua_det_inequality_eq_iff_of_one_le`
* `Papers.arxiv_2103_06174.marcus_singularValues_inequality`
* `Papers.arxiv_2103_06174.marcus_eigenvalues_inequality`

## Source correspondence

* `main.tex` (Section 4, lines 590–735: Theorems 4.1–4.3 and Corollary 4.1) of
  `arXiv:2103.06174v1`.

## Formalization notes

* In Theorem 4.1 (`main.tex:616`), the equality criterion `"Equality in (4.1) holds if and only
  if A = B"` fails for `n = 1` (permitted by `"let n be a positive integer"`, `main.tex:139`),
  where equality holds identically for all `1 × 1` matrices (`hua_det_inequality_fin_one_eq`,
  witnessed by `hua_det_inequality_fin_one_counterexample`). The strict equivalence `A = B` holds
  for `n ≥ 2` (`hua_det_inequality_eq_iff`), and for `n ≥ 1` equality holds if and only if
  `n = 1 ∨ A = B` (`hua_det_inequality_eq_iff_of_one_le`).
-/

public section

open Matrix Filter
open scoped BigOperators ComplexOrder MatrixOrder Topology Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_06174

/-! ### Private Spectral & Product Helpers -/

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma two_pow_sub_two_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ (2 : ℝ) ^ k - 2 := by
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast Nat.le_self_pow (by omega : k ≠ 0) 2
  linarith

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

private lemma isHermitian_ofReal_re_det {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n 𝕜} (hM : M.IsHermitian) :
    ((RCLike.re M.det : ℝ) : 𝕜) = M.det :=
  RCLike.conj_eq_iff_re.mp (by rw [← RCLike.star_def, ← Matrix.det_conjTranspose, hM.eq])

private lemma posDef_re_det_pos {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n 𝕜} (hM : M.PosDef) : 0 < RCLike.re M.det := by
  have hnonneg : 0 ≤ RCLike.re M.det := by
    rw [re_det_eq_prod_eigenvalues₀ hM.isHermitian]
    exact Finset.prod_nonneg fun j _ ↦ hM.posSemidef.eigenvalues₀_nonneg j
  have hne : RCLike.re M.det ≠ 0 := by
    intro h0
    have hdet0 : M.det = 0 := by
      rw [← isHermitian_ofReal_re_det hM.isHermitian, h0, RCLike.ofReal_zero]
    exact ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit).ne_zero hdet0
  exact lt_of_le_of_ne hnonneg (Ne.symm hne)

private lemma eigenvalues₀_one_sub {n : ℕ} {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian)
    (j : Fin n) :
    (IsHermitian.sub isHermitian_one hM).eigenvalues₀ (finIdx j) =
      1 - hM.eigenvalues₀ (finIdx j.rev) := by
  let μ : Fin (Fintype.card (Fin n)) → ℝ := fun r ↦ 1 - hM.eigenvalues₀ r.rev
  have hanti : Antitone μ := fun r₁ r₂ hr ↦ by
    dsimp [μ]; linarith [hM.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hr)]
  let U : Matrix (Fin n) (Fin n) 𝕜 := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) 𝕜)
  let D : Matrix (Fin n) (Fin n) 𝕜 :=
    diagonal fun i : Fin n ↦ ((1 - hM.eigenvalues i : ℝ) : 𝕜)
  have heq : 1 - M = U * D * Uᴴ := by
    have hspec : M = U * diagonal (fun i : Fin n ↦ (hM.eigenvalues i : 𝕜)) * Uᴴ := by
      have h0 := hM.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at h0; exact h0
    have hUU' : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hM.eigenvectorUnitary
    calc
      1 - M = U * Uᴴ - U * diagonal (fun i : Fin n ↦ (hM.eigenvalues i : 𝕜)) * Uᴴ := by
        rw [hUU']; conv_lhs => rhs; rw [hspec]
      _ = U * (1 - diagonal (fun i : Fin n ↦ (hM.eigenvalues i : 𝕜))) * Uᴴ := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = U * D * Uᴴ := by
        congr 2; ext i j; by_cases hij : i = j <;> simp [D, hij]
  have hUU : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hchar : (1 - M).charpoly =
      ∏ r : Fin (Fintype.card (Fin n)), (Polynomial.X - Polynomial.C (μ r : 𝕜)) := by
    rw [heq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
    let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
    refine (Fintype.prod_equiv e _ _ fun r ↦ ?_).symm
    dsimp only [μ, e, Equiv.trans_apply]
    rw [Fin.revPerm_apply, hM.eigenvalues_apply_equivOfCardEq r.rev]
  have hrev : (finIdx j).rev = finIdx j.rev := Fin.ext (by simp)
  rw [← hrev]
  exact congrFun
    (eigenvalues₀_eq_of_charpoly_prod (IsHermitian.sub isHermitian_one hM) hanti hchar) (finIdx j)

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
    dsimp only [μ, e]
    rw [hM.eigenvalues_apply_equivOfCardEq r]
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
  inj' := Fin.rev_injective.comp ((Fin.castLE_injective hk).comp Fin.rev_injective)
  map_rel_iff' {t₁ t₂} := by
    change Fin.rev (Fin.castLE hk t₁.rev) ≤ Fin.rev (Fin.castLE hk t₂.rev) ↔ t₁ ≤ t₂
    simp only [Fin.le_def, Fin.val_rev, Fin.val_castLE]
    have h1 : t₁.rev.1 < n := lt_of_lt_of_le t₁.rev.isLt hk
    have h2 : t₂.rev.1 < n := lt_of_lt_of_le t₂.rev.isLt hk
    omega

@[simp]
private lemma revCastLEEmb_apply {n k : ℕ} (hk : k ≤ n) (t : Fin k) :
    revCastLEEmb hk t = Fin.rev (Fin.castLE hk t.rev) :=
  rfl

private lemma card_castLE_eq_finIdx {n k : ℕ} (hk : k ≤ n) (I : Fin k ↪o Fin n) (t : Fin k) :
    Fin.castLE (by simpa using Fintype.card_le_of_injective I I.injective) t =
      finIdx (Fin.castLE hk t) :=
  Fin.ext (by simp)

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
  simp_rw [card_rev_castLE_eq_finIdx hk (revCastLEEmb hk)] at hlwz
  rw [← Finset.prod_mul_distrib] at hlwz
  have hrew_rhs :
      (∏ t : Fin k,
        (hX.inv.posSemidef.mulEigenvalues₀ hY_psd) (finIdx (revCastLEEmb hk t))) =
      ∏ t : Fin k,
        (hX.inv.posSemidef.mulEigenvalues₀ hY_psd) (finIdx (Fin.rev (Fin.castLE hk t))) :=
    Fintype.prod_equiv Fin.revPerm _ _ fun t ↦ by simp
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
      have hidx : finIdx (revCastLEEmb hk t) = finIdx (Fin.rev (Fin.castLE hk t.rev)) := by
        simp only [revCastLEEmb_apply]
      have ht : (t : ℕ) < k := t.isLt
      have hrev : (finIdx (Fin.castLE hk t.rev).rev).rev =
          finIdx (Fin.castLE hk (Fin.revPerm t)) :=
        Fin.ext (by simp; omega)
      rw [hidx, hX.eigenvalues₀_inv]
      dsimp only
      rw [hrev]
    have hsecond :
        (∏ t : Fin k, hY_psd.isHermitian.eigenvalues₀ (finIdx (Fin.rev (Fin.castLE hk t)))) =
        ∏ t : Fin k, singularValue₀ Y (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2 := by
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have heq_sv : hY_psd.isHermitian.eigenvalues₀ =
          (isHermitian_conjTranspose_mul_self Y).eigenvalues₀ :=
        (Matrix.eigenvalues₀_conjTranspose_mul_self_eq Y).symm
      rw [heq_sv, ← singularValue₀_sq Y]
    rw [hfirst, hsecond, ← Finset.prod_mul_distrib]
  rwa [hrew_lhs, hrew_rhs] at hlwz

private lemma prod_rev_eq_prod {n : ℕ} (f : Fin n → ℝ) :
    (∏ t : Fin n, f (Fin.rev (Fin.castLE (le_refl n) t))) = ∏ j : Fin n, f j :=
  Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ rfl

/-- The `j`-th eigenvalue modulus `|λ_j(M)|` (`j : Fin n`) of a square complex matrix `M`,
sorted in nonincreasing order `|λ_0(M)| ≥ |λ_1(M)| ≥ ⋯ ≥ |λ_{n-1}(M)|` from the roots of
`M.charpoly`. -/
@[expose]
noncomputable def eigenModulus₀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : ℝ :=
  ((M.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).sort (· ≥ ·)).getD j.1 0

/-- Definitional expansion of `eigenModulus₀`. -/
theorem eigenModulus₀_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    eigenModulus₀ M =
      fun j : Fin n ↦ ((M.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).sort (· ≥ ·)).getD j.1 0 :=
  rfl

/-- Pointwise formula for `eigenModulus₀ M j`. -/
@[simp]
theorem eigenModulus₀_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    eigenModulus₀ M j = ((M.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).sort (· ≥ ·)).getD j.1 0 :=
  rfl

/-- Every eigenvalue modulus `eigenModulus₀ M j` is nonnegative. -/
theorem eigenModulus₀_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    0 ≤ eigenModulus₀ M j := by
  rw [eigenModulus₀_apply]
  set L : List ℝ := (M.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).sort (· ≥ ·)
  by_cases hj : j.1 < L.length
  · change 0 ≤ L[j.1]?.getD 0
    rw [List.getElem?_eq_getElem hj, Option.getD_some]
    have hmem : L[j.1] ∈ L := List.getElem_mem hj
    rw [Multiset.mem_sort] at hmem
    obtain ⟨z, _, hz⟩ := Multiset.mem_map.mp hmem
    exact hz ▸ norm_nonneg z
  · change 0 ≤ L[j.1]?.getD 0
    rw [List.getElem?_eq_none (not_lt.mp hj), Option.getD_none]

private lemma length_sort_roots_charpoly_norm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ((M.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).sort (· ≥ ·)).length = n := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular M
  have hroots := Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT
  simp [hroots]

/-- The eigenvalue moduli `eigenModulus₀ M` are sorted in nonincreasing order. -/
theorem eigenModulus₀_antitone {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Antitone (eigenModulus₀ M) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  have hlen : ((M.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).sort (· ≥ ·)).length = n :=
    length_sort_roots_charpoly_norm M
  have hi : i.1 < ((M.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).sort (· ≥ ·)).length :=
    hlen.symm ▸ i.isLt
  have hj : j.1 < ((M.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).sort (· ≥ ·)).length :=
    hlen.symm ▸ j.isLt
  have hpw : ((M.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).sort (· ≥ ·)).Pairwise (· ≥ ·) :=
    Multiset.pairwise_sort _ _
  simp only [eigenModulus₀_apply]
  change ((M.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).sort (· ≥ ·))[j.1]?.getD 0 ≤
    ((M.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).sort (· ≥ ·))[i.1]?.getD 0
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some, Option.getD_some]
  exact (List.pairwise_iff_getElem.mp hpw) i.1 j.1 hi hj hlt

private lemma exists_schur_sorted_diag {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (U : Matrix (Fin n) (Fin n) ℂ) (σ : Equiv.Perm (Fin n)),
      U ∈ unitaryGroup (Fin n) ℂ ∧
      (star U * M * U).IsUpperTriangular ∧
      eigenModulus₀ M = fun j : Fin n ↦ ‖(star U * M * U) (σ j) (σ j)‖ := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular M
  let d : Fin n → ℂ := fun i ↦ (star U * M * U) i i
  let g : Fin n → OrderDual ℝ := fun i ↦ OrderDual.toDual ‖d i‖
  let σ : Equiv.Perm (Fin n) := Tuple.sort g
  have hanti : Antitone (fun j : Fin n ↦ ‖d (σ j)‖) := fun i j hij ↦
    OrderDual.toDual_le_toDual.mp (Tuple.monotone_sort g hij)
  have hmap : M.charpoly.roots.map (fun z : ℂ ↦ ‖z‖) =
      Multiset.map (fun j : Fin n ↦ ‖d (σ j)‖) Finset.univ.val := by
    rw [Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT,
      Multiset.map_map]
    have huniv : Finset.univ.val = Multiset.map σ Finset.univ.val := by
      have hset : Finset.univ.map σ.toEmbedding = (Finset.univ : Finset (Fin n)) :=
        Finset.map_univ_equiv σ
      exact (congrArg Finset.val hset).symm
    conv_lhs => rw [huniv]
    rw [Multiset.map_map]; rfl
  refine ⟨U, σ, hU, hT, ?_⟩
  apply List.ofFn_injective
  have hlen := length_sort_roots_charpoly_norm M
  have hL : List.ofFn (eigenModulus₀ M) =
      (M.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).sort (· ≥ ·) := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, eigenModulus₀]
      change ((M.charpoly.roots.map (fun z : ℂ ↦ ‖z‖)).sort (· ≥ ·))[i]?.getD 0 = _
      rw [List.getElem?_eq_getElem hi2, Option.getD_some]
  rw [hL, hmap, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hanti.sortedGE_ofFn

private lemma prod_eigenModulus₀_eq_prod_singularValue₀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    (∏ j : Fin n, eigenModulus₀ M j) = ∏ j : Fin n, singularValue₀ M (finIdx j) := by
  obtain ⟨U, σ, hU, hT, heig⟩ := exists_schur_sorted_diag M
  rw [heig, Equiv.prod_comp σ (fun i ↦ ‖(star U * M * U) i i‖), ← norm_prod,
    ← Matrix.det_eq_prod_diag_of_mem_unitaryGroup_isUpperTriangular hU hT,
    ← prod_singularValue₀_eq_norm_det]
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := (Fin.castOrderIso (Fintype.card_fin n)).toEquiv
  exact (Fintype.prod_equiv e.symm (fun j ↦ singularValue₀ M (finIdx j))
    (fun r ↦ singularValue₀ M r) fun _ ↦ rfl).symm

private lemma prod_prefix_eigenModulus₀_le_prod_prefix_singularValue₀ {n m : ℕ} (hm : m ≤ n)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    (∏ i : Fin m, eigenModulus₀ M (Fin.castLE hm i)) ≤
      ∏ i : Fin m, singularValue₀ M (finIdx (Fin.castLE hm i)) := by
  classical
  obtain ⟨U, σ, hU, hT, heig⟩ := exists_schur_sorted_diag M
  rw [heig]
  let d : Fin n → ℂ := fun i ↦ (star U * M * U) i i
  let S_top : Finset (Fin n) := Finset.univ.image (fun i : Fin m ↦ σ (Fin.castLE hm i))
  have hS_card : S_top.card = m := by
    dsimp only [S_top]
    rw [Finset.card_image_of_injective Finset.univ fun _ _ h ↦
      Fin.castLE_injective hm (σ.injective h), Finset.card_fin]
  let I : Fin m ↪o Fin n := S_top.orderEmbOfFin hS_card
  have hI_bij :
      (∏ i : Fin m, ‖d (I i)‖) = ∏ i : Fin m, ‖d (σ (Fin.castLE hm i))‖ := by
    have hprod_S : (∏ x ∈ S_top, ‖d x‖) = ∏ i : Fin m, ‖d (σ (Fin.castLE hm i))‖ :=
      Finset.prod_image fun _ _ _ _ h ↦ Fin.castLE_injective hm (σ.injective h)
    rw [← hprod_S]
    refine Finset.prod_bij (fun i _ ↦ I i)
      (fun i _ ↦ Finset.orderEmbOfFin_mem S_top hS_card i)
      (fun _ _ _ _ h ↦ I.injective h)
      (fun x hx ↦ ?_)
      (fun _ _ ↦ rfl)
    let e : Fin m ≃o S_top := S_top.orderIsoOfFin hS_card
    refine ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
    change (e (e.symm ⟨x, hx⟩) : Fin n) = x
    simp
  rw [← hI_bij, ← norm_prod]
  let T : Matrix (Fin n) (Fin n) ℂ := star U * M * U
  have hsub_tri : (T.submatrix I I).IsUpperTriangular := fun _ _ hij ↦ hT (I.strictMono hij)
  have hC_diag : compoundMatrix m T I I = ∏ i : Fin m, d (I i) := by
    rw [compoundMatrix_apply, Matrix.det_of_isUpperTriangular hsub_tri]; rfl
  rw [← hC_diag]
  have hCU : compoundMatrix m U ∈ unitaryGroup (Fin m ↪o Fin n) ℂ :=
    compoundMatrix_mem_unitaryGroup m hU
  have hCT : compoundMatrix m T =
      star (compoundMatrix m U) * compoundMatrix m M * compoundMatrix m U := by
    simp only [T, compoundMatrix_mul, compoundMatrix_conjTranspose, star_eq_conjTranspose]
  have hCT_norm : ‖compoundMatrix m T‖ = ‖compoundMatrix m M‖ := by
    let CU : unitaryGroup (Fin m ↪o Fin n) ℂ := ⟨compoundMatrix m U, hCU⟩
    rw [hCT, show compoundMatrix m U = (CU : Matrix _ _ ℂ) from rfl,
      ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have hCM_norm :
      ‖compoundMatrix m M‖ = ∏ i : Fin m, singularValue₀ M (finIdx (Fin.castLE hm i)) := by
    refine sq_eq_sq₀ (norm_nonneg _)
      (Finset.prod_nonneg fun i _ ↦ singularValue₀_nonneg M _) |>.mp ?_
    rw [sq, ← CStarRing.norm_star_mul_self, star_eq_conjTranspose, compoundMatrix_conjTranspose,
      ← compoundMatrix_mul, (posSemidef_conjTranspose_mul_self M).l2_opNorm_compoundMatrix hm,
      ← Finset.prod_pow (s := Finset.univ)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [singularValue₀_sq]; rfl
  exact (Matrix.norm_apply_le_l2_opNorm (compoundMatrix m T) I I).trans
    (hCT_norm.trans hCM_norm).le

private lemma prod_rev_singularValue₀_le_prod_rev_eigenModulus₀ {n k : ℕ} (hk : k ≤ n)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    (∏ t : Fin k, singularValue₀ M (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2) ≤
      ∏ t : Fin k, eigenModulus₀ M (Fin.rev (Fin.castLE hk t)) ^ 2 := by
  suffices hbase :
      (∏ t : Fin k, singularValue₀ M (finIdx (Fin.rev (Fin.castLE hk t)))) ≤
        ∏ t : Fin k, eigenModulus₀ M (Fin.rev (Fin.castLE hk t)) by
    simpa only [Finset.prod_pow] using
      pow_le_pow_left₀ (Finset.prod_nonneg fun t _ ↦ singularValue₀_nonneg M _) hbase 2
  set s : Fin n → ℝ := fun j ↦ singularValue₀ M (finIdx j)
  set e : Fin n → ℝ := eigenModulus₀ M
  by_cases hk0 : k = 0
  · subst hk0; simp
  by_cases hkn : k = n
  · subst hkn
    rw [prod_rev_eq_prod s, prod_rev_eq_prod e]
    exact (prod_eigenModulus₀_eq_prod_singularValue₀ M).ge
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
  have hn_pos : 0 < n := lt_of_lt_of_le hk_pos hk
  by_cases hlast0 : s ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩ = 0
  · have hzero : (∏ t : Fin k, s (Fin.rev (Fin.castLE hk t))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk_pos⟩ : Fin k)) ?_
      have hidx : Fin.rev (Fin.castLE hk (⟨0, hk_pos⟩ : Fin k)) =
          ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩ := Fin.ext (by simp)
      rw [hidx, hlast0]
    rw [hzero]
    exact Finset.prod_nonneg fun t _ ↦ eigenModulus₀_nonneg M _
  have hlast_pos : 0 < s ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩ :=
    lt_of_le_of_ne (singularValue₀_nonneg M _) (Ne.symm hlast0)
  have hs_pos : ∀ j : Fin n, 0 < s j := fun j ↦
    hlast_pos.trans_le (singularValue₀_antitone M (Nat.le_sub_one_of_lt j.isLt))
  have hsplit : ∀ f : Fin n → ℝ,
      (∏ j : Fin n, f j) =
        (∏ i : Fin (n - k), f (Fin.castLE (Nat.sub_le n k) i)) *
          ∏ t : Fin k, f (Fin.rev (Fin.castLE hk t)) := by
    intro f
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ j.1 < n - k)]
    congr 1
    · refine (Finset.prod_bij (fun i _ ↦ Fin.castLE (Nat.sub_le n k) i)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
        (fun _ _ _ _ h ↦ Fin.castLE_injective _ h)
        (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)).symm
    · refine (Finset.prod_bij (fun t _ ↦ Fin.rev (Fin.castLE hk t))
        (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [Fin.val_rev, Fin.val_castLE]; omega⟩)
        (fun _ _ _ _ h ↦ Fin.castLE_injective hk (Fin.rev_injective h))
        (fun j hj ↦ ?_)
        (fun _ _ ↦ rfl)).symm
      have hjge : n - k ≤ j.1 := not_lt.mp (Finset.mem_filter.mp hj).2
      refine ⟨⟨n - 1 - j.1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      simp only [Fin.val_rev, Fin.val_castLE]; omega
  have hfull := prod_eigenModulus₀_eq_prod_singularValue₀ M
  rw [hsplit e, hsplit s] at hfull
  have hpref := prod_prefix_eigenModulus₀_le_prod_prefix_singularValue₀ (Nat.sub_le n k) M
  have hPs_pos : 0 < ∏ i : Fin (n - k), s (Fin.castLE (Nat.sub_le n k) i) :=
    Finset.prod_pos fun i _ ↦ hs_pos _
  have hSs_pos : 0 < ∏ t : Fin k, s (Fin.rev (Fin.castLE hk t)) :=
    Finset.prod_pos fun t _ ↦ hs_pos _
  have hPe_pos : 0 < ∏ i : Fin (n - k), e (Fin.castLE (Nat.sub_le n k) i) := by
    have hprod_pos :
        0 < (∏ i : Fin (n - k), e (Fin.castLE (Nat.sub_le n k) i)) *
          ∏ t : Fin k, e (Fin.rev (Fin.castLE hk t)) := by
      rw [hfull]; exact mul_pos hPs_pos hSs_pos
    exact pos_of_mul_pos_left hprod_pos
      (Finset.prod_nonneg fun t _ ↦ eigenModulus₀_nonneg M _)
  have hmul :
      (∏ i : Fin (n - k), e (Fin.castLE (Nat.sub_le n k) i)) *
          (∏ t : Fin k, s (Fin.rev (Fin.castLE hk t))) ≤
        (∏ i : Fin (n - k), e (Fin.castLE (Nat.sub_le n k) i)) *
          ∏ t : Fin k, e (Fin.rev (Fin.castLE hk t)) := by
    rw [hfull]
    exact mul_le_mul_of_nonneg_right hpref hSs_pos.le
  exact le_of_mul_le_mul_left hmul hPe_pos

end Helpers

/-! ### 1. Matrix Algebraic Identities -/

section Identities

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Contractive Schur-complement identity** (Eq. (4.8), `main.tex:689-690`): for a
strictly contractive matrix `A` and any matrix `B` of the same size,
`(1 - Bᴴ * B) + (A - B)ᴴ * (1 - A * Aᴴ)⁻¹ * (A - B) =`
`(1 - Bᴴ * A) * (1 - Aᴴ * A)⁻¹ * (1 - Aᴴ * B)`. -/
theorem hua_matrix_identity {A B : Matrix n n 𝕜} (hA : IsStrictContractive A) :
    (1 - Bᴴ * B) + (A - B)ᴴ * (1 - A * Aᴴ)⁻¹ * (A - B) =
      (1 - Bᴴ * A) * (1 - Aᴴ * A)⁻¹ * (1 - Aᴴ * B) := by
  have h1_det : IsUnit (1 - Aᴴ * A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit_one_sub_conjTranspose_mul_self
  have h2_det : IsUnit (1 - A * Aᴴ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit_one_sub_mul_conjTranspose_self
  set X₁ : Matrix n n 𝕜 := (1 - Aᴴ * A)⁻¹
  set X₂ : Matrix n n 𝕜 := (1 - A * Aᴴ)⁻¹
  have hX₁_left : X₁ * (1 - Aᴴ * A) = 1 := Matrix.nonsing_inv_mul _ h1_det
  have hX₁_right : (1 - Aᴴ * A) * X₁ = 1 := Matrix.mul_nonsing_inv _ h1_det
  have hX₂_left : X₂ * (1 - A * Aᴴ) = 1 := Matrix.nonsing_inv_mul _ h2_det
  have hX₂_right : (1 - A * Aᴴ) * X₂ = 1 := Matrix.mul_nonsing_inv _ h2_det
  have h_comm₁ : (1 - A * Aᴴ) * A = A * (1 - Aᴴ * A) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have h_inter₁ : A * X₁ = X₂ * A := by
    calc
      A * X₁ = (X₂ * (1 - A * Aᴴ)) * (A * X₁) := by rw [hX₂_left, Matrix.one_mul]
      _ = X₂ * (((1 - A * Aᴴ) * A) * X₁) := by simp only [Matrix.mul_assoc]
      _ = X₂ * ((A * (1 - Aᴴ * A)) * X₁) := by rw [h_comm₁]
      _ = X₂ * (A * ((1 - Aᴴ * A) * X₁)) := by simp only [Matrix.mul_assoc]
      _ = X₂ * A := by rw [hX₁_right, Matrix.mul_one]
  have h_comm₂ : Aᴴ * (1 - A * Aᴴ) = (1 - Aᴴ * A) * Aᴴ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  have h_inter₂ : Aᴴ * X₂ = X₁ * Aᴴ := by
    calc
      Aᴴ * X₂ = (X₁ * (1 - Aᴴ * A)) * (Aᴴ * X₂) := by rw [hX₁_left, Matrix.one_mul]
      _ = X₁ * (((1 - Aᴴ * A) * Aᴴ) * X₂) := by simp only [Matrix.mul_assoc]
      _ = X₁ * ((Aᴴ * (1 - A * Aᴴ)) * X₂) := by rw [← h_comm₂]
      _ = X₁ * (Aᴴ * ((1 - A * Aᴴ) * X₂)) := by simp only [Matrix.mul_assoc]
      _ = X₁ * Aᴴ := by rw [hX₂_right, Matrix.mul_one]
  have hX₁_sub : X₁ - Aᴴ * X₂ * A = 1 := by
    calc
      X₁ - Aᴴ * X₂ * A = X₁ - (Aᴴ * X₂) * A := rfl
      _ = X₁ - (X₁ * Aᴴ) * A := by rw [h_inter₂]
      _ = X₁ - X₁ * (Aᴴ * A) := by simp only [Matrix.mul_assoc]
      _ = X₁ * (1 - Aᴴ * A) := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = 1 := hX₁_left
  have hX₂_sub : X₂ - A * X₁ * Aᴴ = 1 := by
    calc
      X₂ - A * X₁ * Aᴴ = X₂ - (A * X₁) * Aᴴ := rfl
      _ = X₂ - (X₂ * A) * Aᴴ := by rw [h_inter₁]
      _ = X₂ - X₂ * (A * Aᴴ) := by simp only [Matrix.mul_assoc]
      _ = X₂ * (1 - A * Aᴴ) := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = 1 := hX₂_left
  have hAB : (A - B)ᴴ = Aᴴ - Bᴴ := conjTranspose_sub A B
  calc
    (1 - Bᴴ * B) + (A - B)ᴴ * X₂ * (A - B)
        = (1 - Bᴴ * B) + (Aᴴ - Bᴴ) * X₂ * (A - B) := by rw [hAB]
    _ = (1 + Aᴴ * X₂ * A) - Aᴴ * X₂ * B - Bᴴ * X₂ * A + (Bᴴ * X₂ * B - Bᴴ * B) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel_nf
    _ = X₁ - X₁ * Aᴴ * B - Bᴴ * A * X₁ + (Bᴴ * (1 + A * X₁ * Aᴴ) * B - Bᴴ * B) := by
        have h1 : 1 + Aᴴ * X₂ * A = X₁ := (eq_add_of_sub_eq hX₁_sub).symm
        have h2 : Aᴴ * X₂ * B = X₁ * Aᴴ * B := by rw [h_inter₂]
        have h3 : Bᴴ * X₂ * A = Bᴴ * A * X₁ := by
          rw [Matrix.mul_assoc, ← h_inter₁, ← Matrix.mul_assoc]
        have h4 : X₂ = 1 + A * X₁ * Aᴴ := eq_add_of_sub_eq hX₂_sub
        rw [h1, h2, h3, h4]
    _ = (1 - Bᴴ * A) * X₁ * (1 - Aᴴ * B) := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
          Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one]
        abel_nf
end Identities

/-! ### 2. Theorem 4.3: Subsequence Singular-Value Lower Bound for Strict Contractions -/

section Theorem43

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Theorem 4.3** (Eq. (4.6), `main.tex:662-671`): for strictly
contractive matrices `A, B : Matrix (Fin n) (Fin n) 𝕜`, `1 ≤ k ≤ n`, and any strictly increasing
index subsequence `I : Fin k ↪o Fin n`,
`∏ t, (1 - λ_t(AᴴA))(1 - λ_{n-1-I(t)}(BᴴB)) +`
`∏ t, (1 - λ_t(AᴴA)) σ_{n-1-t}(A - B)² / (1 - λ_{n-1-t}(AᴴA)) +`
`(2^k - 2) ∏ t, (1 - λ_t(AᴴA)) √(λ_{I(t)}(F) λ_{n-1-t}(H)) ≤ ∏ t, σ_{I(t)}(1 - AᴴB)²`,
where `F = 1 - Bᴴ * B` and `H = (A - B)ᴴ * (1 - A * Aᴴ)⁻¹ * (A - B)`. -/
theorem subsequence_singularValues_sub_strictContraction_ge {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (I : Fin k ↪o Fin n) {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsStrictContractive A) (hB : IsStrictContractive B) :
    let F : Matrix (Fin n) (Fin n) 𝕜 := 1 - Bᴴ * B
    let H : Matrix (Fin n) (Fin n) 𝕜 := (A - B)ᴴ * (1 - A * Aᴴ)⁻¹ * (A - B)
    have hF : F.PosSemidef := hB.posSemidef
    have hH : H.PosSemidef :=
      hA.one_sub_mul_conjTranspose_self_posDef.inv.posSemidef.conjTranspose_mul_mul_same (A - B)
    ∏ t : Fin k,
          (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
            (1 - (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (I t).rev)) +
        ∏ t : Fin k,
          ((1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
            singularValue₀ (A - B) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2 /
            (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀
              (finIdx (Fin.rev (Fin.castLE hk t))))) +
        ((2 : ℝ) ^ k - 2) *
          ∏ t : Fin k,
            (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
              √(hF.isHermitian.eigenvalues₀ (finIdx (I t)) *
                hH.isHermitian.eigenvalues₀ (finIdx (Fin.rev (Fin.castLE hk t)))) ≤
      ∏ t : Fin k, singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) ^ 2 := by
  intro F H hF hH
  have h1AA_pd : (1 - Aᴴ * A).PosDef := hA
  have h1AAt_pd : (1 - A * Aᴴ).PosDef := hA.one_sub_mul_conjTranspose_self_posDef
  have hA_eig_pos : ∀ j : Fin n,
      0 < 1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx j) := fun j ↦
    hA.one_sub_eigenvalues₀_pos (finIdx j)
  have hAB_psd : ((A - B) * (A - B)ᴴ).PosSemidef := posSemidef_self_mul_conjTranspose (A - B)
  have hH_eig : hH.isHermitian.eigenvalues₀ =
      h1AAt_pd.inv.posSemidef.mulEigenvalues₀ hAB_psd :=
    eigenvalues₀_eq_mulEigenvalues₀_of_charpoly hH.isHermitian h1AAt_pd.inv.posSemidef hAB_psd
      (charpoly_conjTranspose_mul_mul_eq_mul_self_mul (A - B) (1 - A * Aᴴ)⁻¹)
  have hH_prod_ge :
      (∏ t : Fin k,
        singularValue₀ (A - B) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2 /
          (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀
            (finIdx (Fin.rev (Fin.castLE hk t))))) ≤
      ∏ t : Fin k, hH.isHermitian.eigenvalues₀ (finIdx (Fin.rev (Fin.castLE hk t))) := by
    have hbase := prod_mulEigenvalues₀_revCastLE_ge (Y := A - B) hk h1AAt_pd
    rw [← hH_eig] at hbase
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun t _ ↦ ?_)) hbase
    rw [eigenvalues₀_one_sub (isHermitian_mul_conjTranspose_self A),
      Matrix.eigenvalues₀_conjTranspose_mul_self_eq A, mul_comm, div_eq_mul_inv]
  have h1AB_psd : ((1 - Aᴴ * B) * (1 - Aᴴ * B)ᴴ).PosSemidef :=
    posSemidef_self_mul_conjTranspose (1 - Aᴴ * B)
  have hFH_char : (F + H).charpoly =
      (((1 - Aᴴ * B) * (1 - Aᴴ * B)ᴴ) * (1 - Aᴴ * A)⁻¹).charpoly := by
    have hconj : 1 - Bᴴ * A = (1 - Aᴴ * B)ᴴ := by simp [conjTranspose_sub, conjTranspose_mul]
    rw [hua_matrix_identity (B := B) hA, hconj]
    exact (charpoly_conjTranspose_mul_mul_eq_mul_self_mul (1 - Aᴴ * B) (1 - Aᴴ * A)⁻¹).trans
      (Matrix.charpoly_mul_comm _ _)
  have hFH_eig : (hF.add hH).isHermitian.eigenvalues₀ =
      h1AB_psd.mulEigenvalues₀ h1AA_pd.inv.posSemidef :=
    eigenvalues₀_eq_mulEigenvalues₀_of_charpoly (hF.add hH).isHermitian
      h1AB_psd h1AA_pd.inv.posSemidef hFH_char
  have hFH_prod_le :
      (∏ t : Fin k,
        (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
          (hF.add hH).isHermitian.eigenvalues₀ (finIdx (I t))) ≤
      ∏ t : Fin k, singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) ^ 2 := by
    have hlwz := h1AB_psd.prod_mulEigenvalues₀_le h1AA_pd.inv.posSemidef I
    have hlwz' : (∏ t : Fin k, (hF.add hH).isHermitian.eigenvalues₀ (finIdx (I t))) ≤
        (∏ t : Fin k, h1AB_psd.isHermitian.eigenvalues₀ (finIdx (I t))) *
          ∏ t : Fin k, h1AA_pd.inv.isHermitian.eigenvalues₀ (finIdx (Fin.castLE hk t)) := by
      simpa only [hFH_eig] using hlwz
    have hmul := mul_le_mul_of_nonneg_left hlwz'
      (Finset.prod_nonneg (s := Finset.univ) fun t _ ↦ (hA_eig_pos (Fin.castLE hk t)).le)
    have hrhs_eq :
        (∏ t : Fin k,
          (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
            (h1AB_psd.isHermitian.eigenvalues₀ (finIdx (I t)) *
              h1AA_pd.inv.isHermitian.eigenvalues₀ (finIdx (Fin.castLE hk t)))) =
        ∏ t : Fin k, singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) ^ 2 := by
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have heq_sv : h1AB_psd.isHermitian.eigenvalues₀ (finIdx (I t)) =
          singularValue₀ (1 - Aᴴ * B) (finIdx (I t)) ^ 2 := by
        have h' : h1AB_psd.isHermitian.eigenvalues₀ =
            (isHermitian_conjTranspose_mul_self (1 - Aᴴ * B)).eigenvalues₀ :=
          (Matrix.eigenvalues₀_conjTranspose_mul_self_eq (1 - Aᴴ * B)).symm
        rw [h', ← singularValue₀_sq (1 - Aᴴ * B)]
      have hrev_idx : (finIdx (Fin.castLE hk t)).rev = finIdx (Fin.castLE hk t).rev :=
        Fin.ext (by simp)
      rw [heq_sv, Matrix.PosDef.eigenvalues₀_inv h1AA_pd]
      dsimp only
      rw [hrev_idx, eigenvalues₀_one_sub (isHermitian_conjTranspose_mul_self A), Fin.rev_rev]
      have hne := (hA_eig_pos (Fin.castLE hk t)).ne'
      field_simp [hne]
    simpa only [← Finset.prod_mul_distrib, hrhs_eq] using hmul
  have hthm31 := subsequence_eigenvalues_add_ge hk1 hk I hF hH
  simp_rw [card_rev_castLE_eq_finIdx hk I] at hthm31
  have hP_pos : 0 < ∏ t : Fin k,
      (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (Fin.castLE hk t))) :=
    Finset.prod_pos fun t _ ↦ hA_eig_pos (Fin.castLE hk t)
  have hstep3 := mul_le_mul_of_nonneg_left hthm31 hP_pos.le
  rw [mul_add, mul_add, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib] at hstep3
  have hterm1 :
      (∏ t : Fin k,
        (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
          hF.isHermitian.eigenvalues₀ (finIdx (I t))) =
      ∏ t : Fin k,
        (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
          (1 - (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (I t).rev)) :=
    Finset.prod_congr rfl fun t _ ↦ by
      rw [eigenvalues₀_one_sub (isHermitian_conjTranspose_mul_self B)]
  have hterm2 :
      (∏ t : Fin k,
        ((1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
          singularValue₀ (A - B) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2 /
          (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀
            (finIdx (Fin.rev (Fin.castLE hk t)))))) ≤
      ∏ t : Fin k,
        (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
          hH.isHermitian.eigenvalues₀ (finIdx (Fin.rev (Fin.castLE hk t))) := by
    have hmul := mul_le_mul_of_nonneg_left hH_prod_ge hP_pos.le
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib] at hmul
    refine le_trans (le_of_eq (Finset.prod_congr rfl fun t _ ↦ by ring)) hmul
  have hterm3 :
      (∏ t : Fin k,
        (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (Fin.castLE hk t)))) *
        (((2 : ℝ) ^ k - 2) *
          √(∏ t : Fin k, hF.isHermitian.eigenvalues₀ (finIdx (I t)) *
            hH.isHermitian.eigenvalues₀ (finIdx (Fin.rev (Fin.castLE hk t))))) =
      ((2 : ℝ) ^ k - 2) *
        ∏ t : Fin k,
          (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
            √(hF.isHermitian.eigenvalues₀ (finIdx (I t)) *
              hH.isHermitian.eigenvalues₀ (finIdx (Fin.rev (Fin.castLE hk t)))) := by
    rw [Real.sqrt_prod Finset.univ fun t _ ↦
        mul_nonneg (hF.eigenvalues₀_nonneg _) (hH.eigenvalues₀_nonneg _),
      Finset.prod_mul_distrib]
    ring
  rw [hterm1, hterm3] at hstep3
  linarith [hstep3, hterm2, hFH_prod_le]

end Theorem43

/-! ### 3. Corollary 4.1, Hua's Determinant Inequalities, and Marcus's Inequalities -/

section HuaAndMarcus

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Corollary 4.1** (`main.tex:727-734`): setting `k = n` in Theorem 4.3 gives
the refined Hua determinant inequality for `A, B ∈ \mathcal{SC}_{n × n}` (`1 ≤ n`). -/
theorem hua_det_inequality_refined {n : ℕ} (hn : 1 ≤ n) {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsStrictContractive A) (hB : IsStrictContractive B) :
    RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det + ‖(A - B).det‖ ^ 2 +
        ((2 : ℝ) ^ n - 2) * √(RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det) *
          ‖(A - B).det‖ ≤
      ‖(1 - Aᴴ * B).det‖ ^ 2 := by
  have hthm := subsequence_singularValues_sub_strictContraction_ge
    hn (le_refl n) (RelEmbedding.refl (· ≤ ·)) hA hB
  dsimp only at hthm
  set F : Matrix (Fin n) (Fin n) 𝕜 := 1 - Bᴴ * B
  set H : Matrix (Fin n) (Fin n) 𝕜 := (A - B)ᴴ * (1 - A * Aᴴ)⁻¹ * (A - B)
  have hF : F.PosSemidef := hB.posSemidef
  have h1AAt_pd : (1 - A * Aᴴ).PosDef := hA.one_sub_mul_conjTranspose_self_posDef
  have hH : H.PosSemidef := h1AAt_pd.inv.posSemidef.conjTranspose_mul_mul_same (A - B)
  change ∏ t : Fin n,
        (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx t)) *
          (1 - (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx t.rev)) +
      ∏ t : Fin n,
        ((1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx t)) *
          singularValue₀ (A - B) (finIdx t.rev) ^ 2 /
          (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx t.rev))) +
      ((2 : ℝ) ^ n - 2) *
        ∏ t : Fin n,
          (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx t)) *
            √(hF.isHermitian.eigenvalues₀ (finIdx t) *
              hH.isHermitian.eigenvalues₀ (finIdx t.rev)) ≤
    ∏ t : Fin n, singularValue₀ (1 - Aᴴ * B) (finIdx t) ^ 2 at hthm
  have h1AA_pos : 0 < RCLike.re (1 - Aᴴ * A).det := posDef_re_det_pos hA
  let fc : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  have hfc_idx : ∀ r : Fin (Fintype.card (Fin n)), finIdx (fc r) = r := fun r ↦
    Fin.ext (by simp [fc])
  have hdet_A : RCLike.re (1 - Aᴴ * A).det =
      ∏ t : Fin n, (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx t)) := by
    rw [re_det_eq_prod_eigenvalues₀ hA.isHermitian]
    refine Fintype.prod_equiv (fc.trans Fin.revPerm) _ _ fun r ↦ ?_
    conv_lhs => rw [← hfc_idx r]
    rw [eigenvalues₀_one_sub (isHermitian_conjTranspose_mul_self A)]
    rfl
  have hdet_B : RCLike.re (1 - Bᴴ * B).det =
      ∏ t : Fin n, (1 - (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx t.rev)) := by
    rw [re_det_eq_prod_eigenvalues₀ hF.isHermitian]
    refine Fintype.prod_equiv fc _ _ fun r ↦ ?_
    conv_lhs => rw [← hfc_idx r]
    rw [eigenvalues₀_one_sub (isHermitian_conjTranspose_mul_self B)]
  have hterm1 :
      (∏ t : Fin n,
        (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx t)) *
          (1 - (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx t.rev))) =
      RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det := by
    rw [Finset.prod_mul_distrib, hdet_A, hdet_B]
  have hterm2 :
      (∏ t : Fin n,
        ((1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx t)) *
          singularValue₀ (A - B) (finIdx t.rev) ^ 2 /
          (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx t.rev)))) =
      ‖(A - B).det‖ ^ 2 := by
    have hnum_den :
        (∏ t : Fin n, (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx t))) =
        ∏ t : Fin n, (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx t.rev)) :=
      (prod_rev_eq_prod fun j ↦
        1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx j)).symm
    have hden_ne :
        (∏ t : Fin n,
          (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx t.rev))) ≠ 0 :=
      (Finset.prod_pos fun t _ ↦ hA.one_sub_eigenvalues₀_pos _).ne'
    simp_rw [div_eq_mul_inv]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib, hnum_den]
    have hcancel :
        ((∏ t : Fin n, (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx t.rev))) *
          ∏ t : Fin n, singularValue₀ (A - B) (finIdx t.rev) ^ 2) *
          (∏ t : Fin n,
            (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx t.rev)))⁻¹ =
        ∏ t : Fin n, singularValue₀ (A - B) (finIdx t.rev) ^ 2 := by
      rw [mul_comm (∏ t : Fin n, (1 - _)), mul_assoc, mul_inv_cancel₀ hden_ne, mul_one]
    have hrev_sv :
        (∏ t : Fin n, singularValue₀ (A - B) (finIdx t.rev) ^ 2) =
        ∏ j : Fin n, singularValue₀ (A - B) (finIdx j) ^ 2 :=
      prod_rev_eq_prod fun j ↦ singularValue₀ (A - B) (finIdx j) ^ 2
    rw [hcancel, hrev_sv, ← prod_singularValue₀_sq_eq_norm_det_sq, ← Finset.prod_pow]
    exact Fintype.prod_equiv fc.symm (fun j ↦ singularValue₀ (A - B) (finIdx j) ^ 2)
      (fun j ↦ singularValue₀ (A - B) j ^ 2) fun j ↦ by congr 2
  have h1AAt_det : RCLike.re (1 - A * Aᴴ).det = RCLike.re (1 - Aᴴ * A).det := by
    rw [re_det_eq_prod_eigenvalues₀ h1AAt_pd.isHermitian,
      re_det_eq_prod_eigenvalues₀ hA.isHermitian]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hr : r = finIdx (Fin.cast (Fintype.card_fin n) r) := Fin.ext (by simp)
    rw [hr, eigenvalues₀_one_sub (isHermitian_mul_conjTranspose_self A),
      eigenvalues₀_one_sub (isHermitian_conjTranspose_mul_self A),
      Matrix.eigenvalues₀_conjTranspose_mul_self_eq A]
  have hH_det : RCLike.re H.det = ‖(A - B).det‖ ^ 2 / RCLike.re (1 - Aᴴ * A).det := by
    have hdet_mul : H.det = star (A - B).det * ((1 - A * Aᴴ).det)⁻¹ * (A - B).det := by
      simp only [H, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_nonsing_inv,
        Ring.inverse_eq_inv]
    have h1AAt_real : ((RCLike.re (1 - Aᴴ * A).det : ℝ) : 𝕜) = (1 - A * Aᴴ).det := by
      rw [← h1AAt_det]; exact isHermitian_ofReal_re_det h1AAt_pd.isHermitian
    rw [hdet_mul, ← h1AAt_real]
    have hstar_mul : star (A - B).det * (((RCLike.re (1 - Aᴴ * A).det : ℝ) : 𝕜))⁻¹ * (A - B).det =
        ((‖(A - B).det‖ ^ 2 / RCLike.re (1 - Aᴴ * A).det : ℝ) : 𝕜) := by
      have hcomm : star (A - B).det * (((RCLike.re (1 - Aᴴ * A).det : ℝ) : 𝕜))⁻¹ * (A - B).det =
          (star (A - B).det * (A - B).det) * (((RCLike.re (1 - Aᴴ * A).det : ℝ) : 𝕜))⁻¹ := by
        ring
      rw [hcomm, mul_comm (star _), RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow,
        ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, div_eq_mul_inv]
    rw [hstar_mul, RCLike.ofReal_re]
  have hterm3 :
      (∏ t : Fin n,
        (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx t)) *
          √(hF.isHermitian.eigenvalues₀ (finIdx t) *
            hH.isHermitian.eigenvalues₀ (finIdx t.rev))) =
      √(RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det) * ‖(A - B).det‖ := by
    have hF_det : (∏ t : Fin n, hF.isHermitian.eigenvalues₀ (finIdx t)) =
        RCLike.re (1 - Bᴴ * B).det := by
      rw [re_det_eq_prod_eigenvalues₀ hF.isHermitian]
      exact (Fintype.prod_equiv fc _ _ fun r ↦ by congr 1).symm
    have hH_det_prod :
        (∏ t : Fin n, hH.isHermitian.eigenvalues₀ (finIdx t.rev)) = RCLike.re H.det := by
      have hrev_H :
          (∏ t : Fin n, hH.isHermitian.eigenvalues₀ (finIdx t.rev)) =
          ∏ j : Fin n, hH.isHermitian.eigenvalues₀ (finIdx j) :=
        prod_rev_eq_prod fun j ↦ hH.isHermitian.eigenvalues₀ (finIdx j)
      rw [hrev_H, re_det_eq_prod_eigenvalues₀ hH.isHermitian]
      exact (Fintype.prod_equiv fc _ _ fun r ↦ by congr 1).symm
    rw [Finset.prod_mul_distrib, ← hdet_A,
      ← Real.sqrt_prod Finset.univ fun t _ ↦
        mul_nonneg (hF.eigenvalues₀_nonneg _) (hH.eigenvalues₀_nonneg _),
      Finset.prod_mul_distrib, hF_det, hH_det_prod, hH_det]
    have hb_nonneg : 0 ≤ RCLike.re (1 - Bᴴ * B).det := (posDef_re_det_pos hB).le
    have hinside :
        RCLike.re (1 - Aᴴ * A).det ^ 2 *
          (RCLike.re (1 - Bᴴ * B).det * (‖(A - B).det‖ ^ 2 / RCLike.re (1 - Aᴴ * A).det)) =
        (RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det) * ‖(A - B).det‖ ^ 2 := by
      field_simp [h1AA_pos.ne']
    have hprod_sq :
        RCLike.re (1 - Aᴴ * A).det *
          √(RCLike.re (1 - Bᴴ * B).det * (‖(A - B).det‖ ^ 2 / RCLike.re (1 - Aᴴ * A).det)) =
        √(RCLike.re (1 - Aᴴ * A).det ^ 2 *
          (RCLike.re (1 - Bᴴ * B).det * (‖(A - B).det‖ ^ 2 / RCLike.re (1 - Aᴴ * A).det))) := by
      conv_lhs => arg 1; rw [← Real.sqrt_sq h1AA_pos.le]
      rw [← Real.sqrt_mul (sq_nonneg _) _]
    rw [hprod_sq, hinside, Real.sqrt_mul (mul_nonneg h1AA_pos.le hb_nonneg),
      Real.sqrt_sq (norm_nonneg _)]
  have hrhs :
      (∏ t : Fin n, singularValue₀ (1 - Aᴴ * B) (finIdx t) ^ 2) = ‖(1 - Aᴴ * B).det‖ ^ 2 := by
    rw [← prod_singularValue₀_sq_eq_norm_det_sq, ← Finset.prod_pow]
    exact Fintype.prod_equiv fc.symm (fun j ↦ singularValue₀ (1 - Aᴴ * B) (finIdx j) ^ 2)
      (fun j ↦ singularValue₀ (1 - Aᴴ * B) j ^ 2) fun j ↦ by congr 2
  rw [hterm1, hterm2, hterm3, hrhs] at hthm
  linarith

/-- **Hua's determinant inequality** (Theorem 4.1, Eq. (4.1), `main.tex:607-611`): for strictly
contractive matrices `A, B : Matrix (Fin n) (Fin n) 𝕜` (`1 ≤ n`),
`det(1 - Aᴴ A) det(1 - Bᴴ B) + |det(A - B)|² ≤ |det(1 - Aᴴ B)|²`. -/
theorem hua_det_inequality {n : ℕ} (hn : 1 ≤ n) {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsStrictContractive A) (hB : IsStrictContractive B) :
    RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det + ‖(A - B).det‖ ^ 2 ≤
      ‖(1 - Aᴴ * B).det‖ ^ 2 := by
  have href := hua_det_inequality_refined hn hA hB
  have hrem :
      0 ≤ ((2 : ℝ) ^ n - 2) * √(RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det) *
        ‖(A - B).det‖ :=
    mul_nonneg (mul_nonneg (two_pow_sub_two_nonneg hn) (Real.sqrt_nonneg _)) (norm_nonneg _)
  linarith

/-- **Hua's determinant inequality (weak form)** (Theorem 4.1, Eq. (4.2), `main.tex:612-615`): for
strictly contractive matrices `A, B : Matrix (Fin n) (Fin n) 𝕜` (`1 ≤ n`),
`det(1 - Aᴴ A) det(1 - Bᴴ B) ≤ |det(1 - Aᴴ B)|²`. -/
theorem hua_det_inequality_weak {n : ℕ} (hn : 1 ≤ n) {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsStrictContractive A) (hB : IsStrictContractive B) :
    RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det ≤
      ‖(1 - Aᴴ * B).det‖ ^ 2 := by
  have h := hua_det_inequality hn hA hB
  nlinarith [sq_nonneg ‖(A - B).det‖]

/-- **Counterexample for `n = 1` in Hua's equality claim** (Theorem 4.1, `main.tex:616`):
for `A = 0` and `B = diag(1 / 2)` in `\mathcal{SC}_{1 × 1}`, `A ≠ B` yet equality holds in
`hua_det_inequality`. -/
theorem hua_det_inequality_fin_one_counterexample :
    let A : Matrix (Fin 1) (Fin 1) 𝕜 := 0
    let B : Matrix (Fin 1) (Fin 1) 𝕜 := diagonal ![((1 / 2 : ℝ) : 𝕜)]
    IsStrictContractive A ∧ IsStrictContractive B ∧ A ≠ B ∧
      RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det + ‖(A - B).det‖ ^ 2 =
        ‖(1 - Aᴴ * B).det‖ ^ 2 := by
  intro A B
  have hA : IsStrictContractive A := by
    rw [isStrictContractive_def]
    simp only [A, conjTranspose_zero, Matrix.mul_zero, sub_zero]
    exact Matrix.PosDef.one
  have hB_eq : 1 - Bᴴ * B = diagonal ![((3 / 4 : ℝ) : 𝕜)] := by
    ext i j; fin_cases i; fin_cases j
    simp only [B, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply_eq, RCLike.star_def]
    change (1 : 𝕜) - star (((1 / 2 : ℝ) : 𝕜)) * ((1 / 2 : ℝ) : 𝕜) = ((3 / 4 : ℝ) : 𝕜)
    rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, ← RCLike.ofReal_one,
      ← RCLike.ofReal_sub]
    congr 1; norm_num
  have hB : IsStrictContractive B := by
    rw [isStrictContractive_def, hB_eq]
    refine PosDef.diagonal fun i ↦ ?_
    fin_cases i; exact ofReal_three_fourths_pos (𝕜 := 𝕜)
  have hne : A ≠ B := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) 𝕜 ↦ RCLike.re (M 0 0)) h
    simp only [A, B, Matrix.zero_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      RCLike.ofReal_re] at h00
    norm_num at h00
  refine ⟨hA, hB, hne, ?_⟩
  have h1A : (1 - Aᴴ * A).det = 1 := by simp [A]
  have h1B : (1 - Bᴴ * B).det = ((3 / 4 : ℝ) : 𝕜) := by rw [hB_eq, Matrix.det_diagonal]; simp
  have hAB : (A - B).det = -((1 / 2 : ℝ) : 𝕜) := by rw [Matrix.det_unique]; simp [A, B]
  have h1AB : (1 - Aᴴ * B).det = 1 := by simp [A]
  rw [h1A, h1B, hAB, h1AB]
  simp only [RCLike.ofReal_re, norm_neg, RCLike.norm_ofReal, norm_one, one_pow]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

/-- **Hua's determinant equality identity at `n = 1`** (Theorem 4.1, `main.tex:616`): for any
`1 × 1` matrices `A, B : Matrix (Fin 1) (Fin 1) 𝕜`, equality holds identically in Eq. (4.1),
explaining why the strict equality characterization requires `2 ≤ n`. -/
theorem hua_det_inequality_fin_one_eq (A B : Matrix (Fin 1) (Fin 1) 𝕜) :
    RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det + ‖(A - B).det‖ ^ 2 =
      ‖(1 - Aᴴ * B).det‖ ^ 2 := by
  let a : 𝕜 := A 0 0
  let b : 𝕜 := B 0 0
  have h1A : (1 - Aᴴ * A).det = 1 - star a * a := by
    rw [Matrix.det_unique]
    simp [a, Matrix.mul_apply]
  have h1B : (1 - Bᴴ * B).det = 1 - star b * b := by
    rw [Matrix.det_unique]
    simp [b, Matrix.mul_apply]
  have hAB : (A - B).det = a - b := by
    rw [Matrix.det_unique]
    simp [a, b]
  have h1AB : (1 - Aᴴ * B).det = 1 - star a * b := by
    rw [Matrix.det_unique]
    simp [a, b, Matrix.mul_apply]
  rw [h1A, h1B, hAB, h1AB]
  have hrealA : ((RCLike.re (1 - star a * a) : ℝ) : 𝕜) = 1 - star a * a :=
    RCLike.conj_eq_iff_re.mp (by simp [RCLike.star_def, mul_comm])
  have hrealB : ((RCLike.re (1 - star b * b) : ℝ) : 𝕜) = 1 - star b * b :=
    RCLike.conj_eq_iff_re.mp (by simp [RCLike.star_def, mul_comm])
  have hnorm_sub : ((‖a - b‖ ^ 2 : ℝ) : 𝕜) = (a - b) * star (a - b) := by
    rw [RCLike.ofReal_pow, ← RCLike.mul_conj, ← RCLike.star_def]
  have hnorm_rhs : ((‖1 - star a * b‖ ^ 2 : ℝ) : 𝕜) =
      (1 - star a * b) * star (1 - star a * b) := by
    rw [RCLike.ofReal_pow, ← RCLike.mul_conj, ← RCLike.star_def]
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [RCLike.ofReal_add, RCLike.ofReal_mul, hrealA, hrealB, hnorm_sub, hnorm_rhs]
  simp only [star_sub, star_one, star_mul, star_star]
  ring

/-- **Hua's equality characterization for `n ≥ 2`** (Theorem 4.1, `main.tex:616`, repaired
from `n ≥ 1` to `n ≥ 2`): for `2 ≤ n` and `A, B ∈ \mathcal{SC}_{n × n}`,
`det(1 - Aᴴ A) det(1 - Bᴴ B) + |det(A - B)|² = |det(1 - Aᴴ B)|²` if and only if `A = B`. -/
theorem hua_det_inequality_eq_iff {n : ℕ} (hn : 2 ≤ n) {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsStrictContractive A) (hB : IsStrictContractive B) :
    RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det + ‖(A - B).det‖ ^ 2 =
        ‖(1 - Aᴴ * B).det‖ ^ 2 ↔
      A = B := by
  constructor
  · intro heq
    have h1AA_pos : 0 < RCLike.re (1 - Aᴴ * A).det := posDef_re_det_pos hA
    have h1BB_pos : 0 < RCLike.re (1 - Bᴴ * B).det := posDef_re_det_pos hB
    have href := hua_det_inequality_refined (by omega : 1 ≤ n) hA hB
    have h2n_pos : 0 < (2 : ℝ) ^ n - 2 := by
      have h2 : (2 : ℕ) ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h2
      linarith
    have hsqrt_pos : 0 < √(RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det) :=
      Real.sqrt_pos.mpr (mul_pos h1AA_pos h1BB_pos)
    have hdet_sub_zero : ‖(A - B).det‖ = 0 :=
      le_antisymm
        (nonpos_of_mul_nonpos_right (by linarith) (mul_pos h2n_pos hsqrt_pos)) (norm_nonneg _)
    have heq0 : RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det =
        ‖(1 - Aᴴ * B).det‖ ^ 2 := by
      rw [hdet_sub_zero] at heq; linarith
    set F : Matrix (Fin n) (Fin n) 𝕜 := 1 - Bᴴ * B
    set H : Matrix (Fin n) (Fin n) 𝕜 := (A - B)ᴴ * (1 - A * Aᴴ)⁻¹ * (A - B)
    have hH_psd : H.PosSemidef :=
      hA.one_sub_mul_conjTranspose_self_posDef.inv.posSemidef.conjTranspose_mul_mul_same (A - B)
    have hdet_iden :
        RCLike.re (1 - Aᴴ * A).det * RCLike.re (F + H).det = ‖(1 - Aᴴ * B).det‖ ^ 2 := by
      have hdet1 : (F + H).det =
          star (1 - Aᴴ * B).det * ((1 - Aᴴ * A).det)⁻¹ * (1 - Aᴴ * B).det := by
        have hconj : 1 - Bᴴ * A = (1 - Aᴴ * B)ᴴ := by simp [conjTranspose_sub, conjTranspose_mul]
        rw [hua_matrix_identity (B := B) hA, hconj]
        simp only [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_nonsing_inv,
          Ring.inverse_eq_inv]
      have h1AA_real : ((RCLike.re (1 - Aᴴ * A).det : ℝ) : 𝕜) = (1 - Aᴴ * A).det :=
        isHermitian_ofReal_re_det hA.isHermitian
      have hne : ((RCLike.re (1 - Aᴴ * A).det : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast h1AA_pos.ne'
      have hinv : ((1 - Aᴴ * A).det)⁻¹ = (((RCLike.re (1 - Aᴴ * A).det : ℝ) : 𝕜))⁻¹ :=
        congrArg Inv.inv h1AA_real.symm
      have hprod_det : ((RCLike.re (1 - Aᴴ * A).det : ℝ) : 𝕜) * (F + H).det =
          ((‖(1 - Aᴴ * B).det‖ ^ 2 : ℝ) : 𝕜) := by
        rw [hdet1, hinv]
        calc
          ((RCLike.re (1 - Aᴴ * A).det : ℝ) : 𝕜) *
              (star (1 - Aᴴ * B).det * (((RCLike.re (1 - Aᴴ * A).det : ℝ) : 𝕜))⁻¹ *
                (1 - Aᴴ * B).det)
              = (((RCLike.re (1 - Aᴴ * A).det : ℝ) : 𝕜) *
                  (((RCLike.re (1 - Aᴴ * A).det : ℝ) : 𝕜))⁻¹) *
                  (star (1 - Aᴴ * B).det * (1 - Aᴴ * B).det) := by ring
          _ = star (1 - Aᴴ * B).det * (1 - Aᴴ * B).det := by rw [mul_inv_cancel₀ hne, one_mul]
          _ = ((‖(1 - Aᴴ * B).det‖ ^ 2 : ℝ) : 𝕜) := by
                rw [mul_comm, RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
      simpa using congrArg RCLike.re hprod_det
    have hFH_det_eq : RCLike.re (F + H).det = RCLike.re F.det :=
      mul_left_cancel₀ h1AA_pos.ne' (by linarith)
    obtain ⟨P, d, hP, hPFP, hPHP⟩ :=
      hB.exists_simultaneous_conjTranspose_congruence_diag hH_psd.isHermitian
    have hd_nonneg : ∀ i : Fin n, 0 ≤ d i := fun i ↦
      RCLike.ofReal_nonneg.mp (posSemidef_diagonal_iff.mp
        (hPHP ▸ hH_psd.conjTranspose_mul_mul_same P) i)
    let c : ℝ := ‖P.det‖ ^ 2
    have hcongr_det (M : Matrix (Fin n) (Fin n) 𝕜) :
        RCLike.re (Pᴴ * M * P).det = c * RCLike.re M.det := by
      have hdet : (Pᴴ * M * P).det = ((c : ℝ) : 𝕜) * M.det := by
        rw [det_mul, det_mul, det_conjTranspose]
        have hstar : star P.det * P.det = ((c : ℝ) : 𝕜) := by
          rw [mul_comm, RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
        calc
          star P.det * M.det * P.det = (star P.det * P.det) * M.det := by ring
          _ = ((c : ℝ) : 𝕜) * M.det := by rw [hstar]
      rw [hdet]; simp
    have hF_c : c * RCLike.re F.det = 1 := by rw [← hcongr_det F, hPFP]; simp
    have hFH_c : c * RCLike.re (F + H).det = ∏ i : Fin n, (1 + d i) := by
      have hsum : Pᴴ * (F + H) * P = diagonal fun i : Fin n ↦ ((1 + d i : ℝ) : 𝕜) := by
        calc
          Pᴴ * (F + H) * P = Pᴴ * F * P + Pᴴ * H * P := by
            simp only [Matrix.mul_add, Matrix.add_mul]
          _ = 1 + diagonal (RCLike.ofReal ∘ d) := by rw [hPFP, hPHP]
          _ = diagonal fun i : Fin n ↦ ((1 + d i : ℝ) : 𝕜) := by
            ext i j; by_cases hij : i = j <;> simp [hij]
      rw [← hcongr_det (F + H), hsum, det_diagonal, ← RCLike.ofReal_prod, RCLike.ofReal_re]
    have hprod_one : ∏ i : Fin n, (1 + d i) = 1 := by rw [← hFH_c, hFH_det_eq, hF_c]
    have hd_zero : ∀ i : Fin n, d i = 0 := fun i₀ ↦ by
      have hsplit := Finset.mul_prod_erase Finset.univ (fun i : Fin n ↦ 1 + d i)
        (Finset.mem_univ i₀)
      have herase_ge : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, (1 + d i) := by
        refine Finset.induction_on (Finset.univ.erase i₀) (by simp) fun a s ha ih ↦ ?_
        rw [Finset.prod_insert ha]; nlinarith [hd_nonneg a]
      have hi0_nonneg : 0 ≤ 1 + d i₀ := by linarith [hd_nonneg i₀]
      nlinarith [hd_nonneg i₀]
    have hH_zero : H = 0 := by
      have hPHP0 : Pᴴ * H * P = 0 := by
        rw [hPHP]; ext i j; by_cases hij : i = j <;> simp [hij, hd_zero]
      have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
      have hPh_det : IsUnit Pᴴ.det := by rw [Matrix.det_conjTranspose]; exact hP_det.star
      have h1 := congr_arg (fun M ↦ (Pᴴ)⁻¹ * M * P⁻¹) hPHP0
      simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
      calc
        H = ((Pᴴ)⁻¹ * Pᴴ) * H * (P * P⁻¹) := by
          rw [Matrix.nonsing_inv_mul _ hPh_det, Matrix.mul_nonsing_inv _ hP_det,
            Matrix.one_mul, Matrix.mul_one]
        _ = (Pᴴ)⁻¹ * (Pᴴ * H * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 0 := h1
    have hsub_zero : A - B = 0 := by
      ext i j
      let e_j : Fin n → 𝕜 := Pi.single j 1
      let v : Fin n → 𝕜 := (A - B) *ᵥ e_j
      have hv_quad : star v ⬝ᵥ ((1 - A * Aᴴ)⁻¹ *ᵥ v) = 0 := by
        have hquad0 : star e_j ⬝ᵥ (H *ᵥ e_j) = 0 := by simp [hH_zero]
        have heq_quad : star e_j ⬝ᵥ (H *ᵥ e_j) = star v ⬝ᵥ ((1 - A * Aᴴ)⁻¹ *ᵥ v) := by
          dsimp only [H, v]
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
            Matrix.vecMul_conjTranspose, star_star]
        exact heq_quad.symm.trans hquad0
      have hv_eq0 : v = 0 := by
        by_contra hv_ne
        exact (hA.one_sub_mul_conjTranspose_self_posDef.inv.dotProduct_mulVec_pos hv_ne).ne'
          hv_quad
      simpa [v, e_j, Matrix.mulVec, dotProduct] using congr_fun hv_eq0 i
    exact sub_eq_zero.mp hsub_zero
  · rintro rfl
    have hne_n : NeZero n := ⟨by omega⟩
    rw [sub_self, Matrix.det_zero, norm_zero, ← isHermitian_ofReal_re_det hB.isHermitian,
      RCLike.norm_ofReal, RCLike.ofReal_re, abs_of_nonneg (posDef_re_det_pos hB).le]
    ring

/-- **Hua's equality characterization under `1 ≤ n`** (Theorem 4.1, `main.tex:616`): for `1 ≤ n`
and `A, B ∈ \mathcal{SC}_{n × n}`, equality in Eq. (4.1) holds if and only if `n = 1 ∨ A = B`. -/
theorem hua_det_inequality_eq_iff_of_one_le {n : ℕ} (hn : 1 ≤ n) {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsStrictContractive A) (hB : IsStrictContractive B) :
    RCLike.re (1 - Aᴴ * A).det * RCLike.re (1 - Bᴴ * B).det + ‖(A - B).det‖ ^ 2 =
        ‖(1 - Aᴴ * B).det‖ ^ 2 ↔
      n = 1 ∨ A = B := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hua_det_inequality_fin_one_eq A B⟩
  · constructor
    · intro heq
      exact Or.inr ((hua_det_inequality_eq_iff hn2 hA hB).mp heq)
    · rintro (h1 | rfl)
      · omega
      · exact (hua_det_inequality_eq_iff hn2 hA hB).mpr rfl

/-- **Marcus's singular-value inequality** (Eq. (4.5), `main.tex:645-647`): for
contractive matrices `A, B : Matrix (Fin n) (Fin n) 𝕜` and `k ≤ n`,
`∏ t : Fin k, (1 - λ_t(AᴴA))(1 - λ_t(BᴴB)) ≤ ∏ t : Fin k, σ_{n-1-t}(1 - AᴴB)²`. -/
theorem marcus_singularValues_inequality {n k : ℕ} (hk : k ≤ n)
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : IsContractive A) (hB : IsContractive B) :
    (∏ t : Fin k,
        (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
          (1 - (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))) ≤
      ∏ t : Fin k, singularValue₀ (1 - Aᴴ * B) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2 := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
  have hstrict :
      ∀ {X Y : Matrix (Fin n) (Fin n) 𝕜}, IsStrictContractive X → IsStrictContractive Y →
        (∏ t : Fin k,
            (1 - (isHermitian_conjTranspose_mul_self X).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
              (1 - (isHermitian_conjTranspose_mul_self Y).eigenvalues₀
                (finIdx (Fin.castLE hk t)))) ≤
          ∏ t : Fin k, singularValue₀ (1 - Xᴴ * Y) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2 := by
    intro X Y hX hY
    have hthm := subsequence_singularValues_sub_strictContraction_ge hk1 hk (revCastLEEmb hk) hX hY
    dsimp only at hthm
    set F : Matrix (Fin n) (Fin n) 𝕜 := 1 - Yᴴ * Y
    set H : Matrix (Fin n) (Fin n) 𝕜 := (X - Y)ᴴ * (1 - X * Xᴴ)⁻¹ * (X - Y)
    have hF : F.PosSemidef := hY.posSemidef
    have hH : H.PosSemidef :=
      hX.one_sub_mul_conjTranspose_self_posDef.inv.posSemidef.conjTranspose_mul_mul_same (X - Y)
    have hnonneg2 :
        0 ≤ ∏ t : Fin k,
          ((1 - (isHermitian_conjTranspose_mul_self X).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
            singularValue₀ (X - Y) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2 /
            (1 - (isHermitian_conjTranspose_mul_self X).eigenvalues₀
              (finIdx (Fin.rev (Fin.castLE hk t))))) :=
      Finset.prod_nonneg fun t _ ↦
        div_nonneg (mul_nonneg (hX.one_sub_eigenvalues₀_pos _).le (sq_nonneg _))
          (hX.one_sub_eigenvalues₀_pos _).le
    have hnonneg3 :
        0 ≤ ((2 : ℝ) ^ k - 2) *
          ∏ t : Fin k,
            (1 - (isHermitian_conjTranspose_mul_self X).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
              √(hF.isHermitian.eigenvalues₀ (finIdx (revCastLEEmb hk t)) *
                hH.isHermitian.eigenvalues₀ (finIdx (Fin.rev (Fin.castLE hk t)))) :=
      mul_nonneg (two_pow_sub_two_nonneg hk1) (Finset.prod_nonneg fun t _ ↦
        mul_nonneg (hX.one_sub_eigenvalues₀_pos _).le (Real.sqrt_nonneg _))
    have hterm1 :
        (∏ t : Fin k,
          (1 - (isHermitian_conjTranspose_mul_self X).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
            (1 - (isHermitian_conjTranspose_mul_self Y).eigenvalues₀
              (finIdx (revCastLEEmb hk t).rev))) =
        ∏ t : Fin k,
          (1 - (isHermitian_conjTranspose_mul_self X).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
            (1 - (isHermitian_conjTranspose_mul_self Y).eigenvalues₀
              (finIdx (Fin.castLE hk t))) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1
      refine Fintype.prod_equiv Fin.revPerm _ _ fun t ↦ ?_
      simp
    have hrhs :
        (∏ t : Fin k, singularValue₀ (1 - Xᴴ * Y) (finIdx (revCastLEEmb hk t)) ^ 2) =
        ∏ t : Fin k, singularValue₀ (1 - Xᴴ * Y) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2 := by
      refine Fintype.prod_equiv Fin.revPerm _ _ fun t ↦ ?_
      simp only [revCastLEEmb_apply, Fin.revPerm_apply]
    rw [hterm1, hrhs] at hthm
    linarith [hthm, hnonneg2, hnonneg3]
  let f : ℝ → Matrix (Fin n) (Fin n) 𝕜 := fun r ↦ (r : 𝕜) • A
  let g : ℝ → Matrix (Fin n) (Fin n) 𝕜 := fun r ↦ (r : 𝕜) • B
  have hf_cont : Continuous f := (RCLike.continuous_ofReal (K := 𝕜)).smul continuous_const
  have hg_cont : Continuous g := (RCLike.continuous_ofReal (K := 𝕜)).smul continuous_const
  have hgram_f : Continuous fun r : ℝ ↦
      (⟨(f r)ᴴ * f r, isHermitian_conjTranspose_mul_self (f r)⟩ :
        {M : Matrix (Fin n) (Fin n) 𝕜 // M.IsHermitian}) :=
    Continuous.subtype_mk (hf_cont.matrix_conjTranspose.mul hf_cont) _
  have hgram_g : Continuous fun r : ℝ ↦
      (⟨(g r)ᴴ * g r, isHermitian_conjTranspose_mul_self (g r)⟩ :
        {M : Matrix (Fin n) (Fin n) 𝕜 // M.IsHermitian}) :=
    Continuous.subtype_mk (hg_cont.matrix_conjTranspose.mul hg_cont) _
  have hgram_fg : Continuous fun r : ℝ ↦
      (⟨(1 - (f r)ᴴ * g r)ᴴ * (1 - (f r)ᴴ * g r),
        isHermitian_conjTranspose_mul_self (1 - (f r)ᴴ * g r)⟩ :
        {M : Matrix (Fin n) (Fin n) 𝕜 // M.IsHermitian}) := by
    have h1fg : Continuous fun r : ℝ ↦ 1 - (f r)ᴴ * g r :=
      continuous_const.sub (hf_cont.matrix_conjTranspose.mul hg_cont)
    exact Continuous.subtype_mk (h1fg.matrix_conjTranspose.mul h1fg) _
  have hprod_cont : ∀ (s : Finset (Fin k)) (φ : Fin k → ℝ → ℝ),
      (∀ t ∈ s, Continuous (φ t)) → Continuous fun r ↦ ∏ t ∈ s, φ t r := by
    intro s
    refine Finset.induction_on s (fun _ _ ↦ continuous_const) fun a s ha ih φ hφ ↦ ?_
    simp only [Finset.prod_insert ha]
    exact (hφ a (Finset.mem_insert_self a s)).mul
      (ih φ fun t ht ↦ hφ t (Finset.mem_insert_of_mem ht))
  have hlhs_cont : Continuous fun r : ℝ ↦
      ∏ t : Fin k,
        (1 - (isHermitian_conjTranspose_mul_self (f r)).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
          (1 - (isHermitian_conjTranspose_mul_self (g r)).eigenvalues₀
            (finIdx (Fin.castLE hk t))) :=
    hprod_cont Finset.univ _ fun t _ ↦
      (continuous_const.sub ((continuous_apply (finIdx (Fin.castLE hk t))).comp
        (Matrix.continuous_eigenvalues₀.comp hgram_f))).mul
        (continuous_const.sub ((continuous_apply (finIdx (Fin.castLE hk t))).comp
          (Matrix.continuous_eigenvalues₀.comp hgram_g)))
  have hrhs_cont : Continuous fun r : ℝ ↦
      ∏ t : Fin k, singularValue₀ (1 - (f r)ᴴ * g r) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2 := by
    refine hprod_cont Finset.univ _ fun t _ ↦ ?_
    simp_rw [singularValue₀_sq]
    exact (continuous_apply (finIdx (Fin.rev (Fin.castLE hk t)))).comp
      (Matrix.continuous_eigenvalues₀.comp hgram_fg)
  have hev : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      (∏ t : Fin k,
          (1 - (isHermitian_conjTranspose_mul_self (f r)).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
            (1 - (isHermitian_conjTranspose_mul_self (g r)).eigenvalues₀
              (finIdx (Fin.castLE hk t)))) ≤
        ∏ t : Fin k,
          singularValue₀ (1 - (f r)ᴴ * g r) (finIdx (Fin.rev (Fin.castLE hk t))) ^ 2 := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    have hrA : IsStrictContractive (f r) := by
      rw [isStrictContractive_iff_opNorm_lt_one]
      have hAnorm : ‖A‖ ≤ 1 := (isContractive_iff_opNorm_le_one A).mp hA
      have hnorm : ‖f r‖ = r * ‖A‖ := by
        dsimp [f]; rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hr.1]
      rw [hnorm]
      calc r * ‖A‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hAnorm hr.1.le
        _ < 1 := by linarith [hr.2]
    have hrB : IsStrictContractive (g r) := by
      rw [isStrictContractive_iff_opNorm_lt_one]
      have hBnorm : ‖B‖ ≤ 1 := (isContractive_iff_opNorm_le_one B).mp hB
      have hnorm : ‖g r‖ = r * ‖B‖ := by
        dsimp [g]; rw [norm_smul, RCLike.norm_ofReal, abs_of_pos hr.1]
      rw [hnorm]
      calc r * ‖B‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hBnorm hr.1.le
        _ < 1 := by linarith [hr.2]
    exact hstrict hrA hrB
  have hlim :=
    le_of_tendsto_of_tendsto hlhs_cont.continuousWithinAt hrhs_cont.continuousWithinAt hev
  have hf1 : f 1 = A := by simp [f]
  have hg1 : g 1 = B := by simp [g]
  simpa only [hf1, hg1] using hlim

/-- **Marcus's eigenvalue inequality** (Theorem 4.2, Eq. (4.4),
`main.tex:631-636`): for contractive complex matrices `A, B : Matrix (Fin n) (Fin n) ℂ` and
`k ≤ n`,
`∏ t : Fin k, (1 - λ_t(AᴴA))(1 - λ_t(BᴴB)) ≤ ∏ t : Fin k, |λ_{n-1-t}(1 - AᴴB)|²`. -/
theorem marcus_eigenvalues_inequality {n k : ℕ} (hk : k ≤ n)
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : IsContractive A) (hB : IsContractive B) :
    (∏ t : Fin k,
        (1 - (isHermitian_conjTranspose_mul_self A).eigenvalues₀ (finIdx (Fin.castLE hk t))) *
          (1 - (isHermitian_conjTranspose_mul_self B).eigenvalues₀ (finIdx (Fin.castLE hk t)))) ≤
      ∏ t : Fin k, eigenModulus₀ (1 - Aᴴ * B) (Fin.rev (Fin.castLE hk t)) ^ 2 :=
  (marcus_singularValues_inequality hk hA hB).trans
    (prod_rev_singularValue₀_le_prod_rev_eigenModulus₀ hk (1 - Aᴴ * B))

end HuaAndMarcus

end Papers.arxiv_2103_06174
