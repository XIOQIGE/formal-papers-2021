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

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.NumericalAnalysis.SaddlePoint.Spectral
public import Papers.arxiv_2110_00537.Defs
public import Papers.arxiv_2110_00537.SpectralBounds
public import Papers.arxiv_2110_00537.SplittingIAndII

/-!
# Real-Block Formulation, PRESB Preconditioning, and SNSS Splitting

Formalization of Section 1 of Axelsson, Pourbagher, and Salkuyeh
(`arXiv:2110.00537`):

1. **Real block equivalence & PRESB preconditioning**: equivalence between the
   complex system `(K + i ω M) u = f` and its two-by-two real block system `realFormMatrix`
   (`realFormMatrix_mulVec_elim_iff`), block LDU factorization of `presbMatrix`
   (`presbMatrix_factorization`), invertibility when `K + ω M` is positive definite
   (`posDef_add_smul_of_or`, `isUnit_presbMatrix`), two-solve action of `(presbMatrix K M ω)⁻¹`
   (`presbMatrix_inv_mulVec`), and sharp eigenvalue enclosure `[1/2, 1]` for
   `presbMatrix⁻¹ * realFormMatrix` when `K` and `M` are symmetric positive semidefinite with
   `K + ω M` positive definite (`presbMatrix_inv_mul_realFormMatrix_eigenvalue_mem_Icc`,
   `presbMatrix_inv_mul_realFormMatrix_eigenvalue_mem_Icc_of_or`).
2. **Indefinite complex system and SNSS**: invertibility of
   `systemMatrix` (`isUnit_systemMatrix`), SNSS half-step and full sweep (`snssHalfStep`,
   `snssSweep`), preconditioner invertibility (`isUnit_snssM`), splitting identity
   (`snss_splitting_eq`, `snss_isMatrixSplitting`), and stationary step equivalence
   (`snssSweep_eq_splittingStep`).

## Main declarations

- `Papers.arxiv_2110_00537.realFormMatrix_mulVec_elim_iff`,
  `Papers.arxiv_2110_00537.presbMatrix_factorization`,
  `Papers.arxiv_2110_00537.posDef_add_smul_of_or`,
  `Papers.arxiv_2110_00537.isUnit_presbMatrix`,
  `Papers.arxiv_2110_00537.presbMatrix_inv_mulVec`,
  `Papers.arxiv_2110_00537.presbMatrix_inv_mul_realFormMatrix_eigenvalue_mem_Icc`,
  `Papers.arxiv_2110_00537.presbMatrix_inv_mul_realFormMatrix_eigenvalue_mem_Icc_of_or`.
- `Papers.arxiv_2110_00537.isUnit_systemMatrix`,
  `Papers.arxiv_2110_00537.snssHalfStep`, `Papers.arxiv_2110_00537.snssHalfStep_def`,
  `Papers.arxiv_2110_00537.snssSweep`, `Papers.arxiv_2110_00537.snssSweep_def`,
  `Papers.arxiv_2110_00537.isUnit_snssM`, `Papers.arxiv_2110_00537.snss_splitting_eq`,
  `Papers.arxiv_2110_00537.snss_isMatrixSplitting`,
  `Papers.arxiv_2110_00537.snssSweep_eq_splittingStep`.

## Source correspondence

- `OA-MP-DKS.tex` (`arXiv:2110.00537`, Section `\label{sec01}`):
  - Eq. `\label{eq1}` and lines 134–160: `realFormMatrix_mulVec_elim_iff`,
    `presbMatrix_factorization`, `posDef_add_smul_of_or`, `isUnit_presbMatrix`,
    `presbMatrix_inv_mulVec`, `presbMatrix_inv_mul_realFormMatrix_eigenvalue_mem_Icc`,
    `presbMatrix_inv_mul_realFormMatrix_eigenvalue_mem_Icc_of_or`.
  - Eq. `\label{eq2}` and `\label{snss}` (lines 166–177): `isUnit_systemMatrix`,
    `snssHalfStep`, `snssSweep`, `isUnit_snssM`, `snss_splitting_eq`,
    `snss_isMatrixSplitting`, `snssSweep_eq_splittingStep`.

## Formalization Notes

None.
-/

public section

open Matrix Complex
open scoped ComplexOrder

namespace Papers.arxiv_2110_00537

section PresbSection

/-- Equivalence between the two-by-two real block system `realFormMatrix K M ω *ᵥ [u₁; u₂] =
[f₁; f₂]` and the complex system `(K + i ω M)(u₁ + i u₂) = f₁ + i f₂`. -/
theorem realFormMatrix_mulVec_elim_iff {n : Type*} [Fintype n]
    (K M : Matrix n n ℝ) (ω : ℝ) (u₁ u₂ f₁ f₂ : n → ℝ) :
    realFormMatrix K M ω *ᵥ Sum.elim u₁ u₂ = Sum.elim f₁ f₂ ↔
      (K.map Complex.ofReal + (Complex.I * (ω : ℂ)) • M.map Complex.ofReal) *ᵥ
          (fun j ↦ (u₁ j : ℂ) + Complex.I * (u₂ j : ℂ)) =
        (fun j ↦ (f₁ j : ℂ) + Complex.I * (f₂ j : ℂ)) := by
  have hre : ∀ i : n,
      (((K.map Complex.ofReal + (Complex.I * (ω : ℂ)) • M.map Complex.ofReal) *ᵥ
          (fun j ↦ (u₁ j : ℂ) + Complex.I * (u₂ j : ℂ))) i).re =
        (realFormMatrix K M ω *ᵥ Sum.elim u₁ u₂) (Sum.inl i) := by
    intro i
    simp only [realFormMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
      Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul, Complex.re_sum,
      Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have him : ∀ i : n,
      (((K.map Complex.ofReal + (Complex.I * (ω : ℂ)) • M.map Complex.ofReal) *ᵥ
          (fun j ↦ (u₁ j : ℂ) + Complex.I * (u₂ j : ℂ))) i).im =
        (realFormMatrix K M ω *ᵥ Sum.elim u₁ u₂) (Sum.inr i) := by
    intro i
    simp only [realFormMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
      Matrix.add_apply, Matrix.map_apply, smul_eq_mul, Complex.im_sum,
      Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  constructor
  · intro h
    funext i
    have hi1 := congr_fun h (Sum.inl i)
    have hi2 := congr_fun h (Sum.inr i)
    simp only [Sum.elim_inl] at hi1
    simp only [Sum.elim_inr] at hi2
    apply Complex.ext
    · rw [hre i, hi1]
      simp
    · rw [him i, hi2]
      simp
  · intro h
    funext s
    rcases s with i | i
    · have hi := congr_arg Complex.re (congr_fun h i)
      rw [hre i] at hi
      simpa using hi
    · have hi := congr_arg Complex.im (congr_fun h i)
      rw [him i] at hi
      simpa using hi

/-- Block LDU factorization of the PRESB preconditioning matrix `presbMatrix K M ω`. -/
theorem presbMatrix_factorization {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (K M : Matrix n n R) (ω : R) :
    presbMatrix K M ω =
      Matrix.fromBlocks 1 (-1) 0 1 *
        Matrix.fromBlocks (K + ω • M) 0 (ω • M) (K + ω • M) *
        Matrix.fromBlocks 1 1 0 1 := by
  rw [presbMatrix_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  congr 1
  · ext i j; simp
  · ext i j; simp
  · ext i j; simp
  · ext i j; simp [two_smul]; abel

/-- For `0 < ω`, if `K` and `M` are symmetric positive semidefinite and at least one is positive
definite, then `K + ω • M` is symmetric positive definite (`OA-MP-DKS.tex`, line 134). -/
theorem posDef_add_smul_of_or {n : Type*}
    {K M : Matrix n n ℝ} (hK : K.PosSemidef) (hM : M.PosSemidef)
    (hor : K.PosDef ∨ M.PosDef) {ω : ℝ} (hω : 0 < ω) :
    (K + ω • M).PosDef := by
  rcases hor with hKd | hMd
  · exact hKd.add_posSemidef (hM.smul hω.le)
  · rw [add_comm]
    exact (hMd.smul hω).add_posSemidef hK

/-- The PRESB preconditioning matrix `presbMatrix K M ω` is invertible whenever `K + ω • M` is
symmetric positive definite. -/
theorem isUnit_presbMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {K M : Matrix n n ℝ} {ω : ℝ} (hS : (K + ω • M).PosDef) :
    IsUnit (presbMatrix K M ω) := by
  rw [presbMatrix_factorization]
  have hL : IsUnit (Matrix.fromBlocks (1 : Matrix n n ℝ) (-1) 0 (1 : Matrix n n ℝ)) :=
    isUnit_iff_exists_inv.mpr ⟨Matrix.fromBlocks (1 : Matrix n n ℝ) 1 0 (1 : Matrix n n ℝ), by
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      simp⟩
  have hU : IsUnit (Matrix.fromBlocks (1 : Matrix n n ℝ) 1 0 (1 : Matrix n n ℝ)) :=
    isUnit_iff_exists_inv.mpr ⟨Matrix.fromBlocks (1 : Matrix n n ℝ) (-1) 0 (1 : Matrix n n ℝ), by
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      simp⟩
  have hdetS : IsUnit (K + ω • M).det := (K + ω • M).isUnit_iff_isUnit_det.mp hS.isUnit
  set S : Matrix n n ℝ := K + ω • M
  have hD : IsUnit (Matrix.fromBlocks S 0 (ω • M) S) :=
    isUnit_iff_exists_inv.mpr ⟨Matrix.fromBlocks S⁻¹ 0 (-(S⁻¹ * (ω • M) * S⁻¹)) S⁻¹, by
      rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
      have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdetS
      congr 1
      · simp [hSS]
      · simp
      · calc (ω • M) * S⁻¹ + S * -(S⁻¹ * (ω • M) * S⁻¹)
            = (ω • M) * S⁻¹ - (S * S⁻¹) * (ω • M) * S⁻¹ := by
                rw [Matrix.mul_neg, ← sub_eq_add_neg]
                simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hSS, Matrix.one_mul, sub_self]
      · simp [hSS]⟩
  exact (hL.mul hD).mul hU

/-- Each action of `(presbMatrix K M ω)⁻¹` requires two linear solves with the real symmetric
positive definite matrix `S = K + ω M` (`OA-MP-DKS.tex`, line 160). -/
theorem presbMatrix_inv_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {K M : Matrix n n ℝ} {ω : ℝ} (hS : (K + ω • M).PosDef)
    (r₁ r₂ : n → ℝ) :
    let S : Matrix n n ℝ := K + ω • M
    let y₁ : n → ℝ := S⁻¹ *ᵥ (r₁ + r₂)
    let y₂ : n → ℝ := S⁻¹ *ᵥ (r₂ - (ω • M) *ᵥ y₁)
    (presbMatrix K M ω)⁻¹ *ᵥ Sum.elim r₁ r₂ = Sum.elim (y₁ - y₂) y₂ := by
  intro S y₁ y₂
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (S.isUnit_iff_isUnit_det.mp hS.isUnit)
  have hy₁ : S *ᵥ y₁ = r₁ + r₂ := by
    rw [show y₁ = S⁻¹ *ᵥ (r₁ + r₂) from rfl, mulVec_mulVec, hSS, one_mulVec]
  have hy₂ : S *ᵥ y₂ = r₂ - (ω • M) *ᵥ y₁ := by
    rw [show y₂ = S⁻¹ *ᵥ (r₂ - (ω • M) *ᵥ y₁) from rfl, mulVec_mulVec, hSS, one_mulVec]
  have hmul : presbMatrix K M ω *ᵥ Sum.elim (y₁ - y₂) y₂ = Sum.elim r₁ r₂ := by
    have hS₁ : K *ᵥ y₁ + (ω • M) *ᵥ y₁ = r₁ + r₂ := by
      simpa [S, add_mulVec] using hy₁
    have hS₂ : K *ᵥ y₂ + (ω • M) *ᵥ y₂ = r₂ - (ω • M) *ᵥ y₁ := by
      simpa [S, add_mulVec] using hy₂
    have htop : K *ᵥ (y₁ - y₂) - (ω • M) *ᵥ y₂ = r₁ := by
      calc K *ᵥ (y₁ - y₂) - (ω • M) *ᵥ y₂
          = (K *ᵥ y₁ + (ω • M) *ᵥ y₁) - (K *ᵥ y₂ + (ω • M) *ᵥ y₂) - (ω • M) *ᵥ y₁ := by
              rw [mulVec_sub]
              abel
        _ = (r₁ + r₂) - (r₂ - (ω • M) *ᵥ y₁) - (ω • M) *ᵥ y₁ := by rw [hS₁, hS₂]
        _ = r₁ := by abel
    have hbot : (ω • M) *ᵥ (y₁ - y₂) + (K + (2 : ℝ) • (ω • M)) *ᵥ y₂ = r₂ := by
      calc (ω • M) *ᵥ (y₁ - y₂) + (K + (2 : ℝ) • (ω • M)) *ᵥ y₂
          = (ω • M) *ᵥ y₁ + (K *ᵥ y₂ + (ω • M) *ᵥ y₂) := by
              rw [mulVec_sub, add_mulVec,
                show ((2 : ℝ) • (ω • M)) *ᵥ y₂ = (ω • M) *ᵥ y₂ + (ω • M) *ᵥ y₂ by
                  rw [smul_mulVec, two_smul]]
              abel
        _ = (ω • M) *ᵥ y₁ + (r₂ - (ω • M) *ᵥ y₁) := by rw [hS₂]
        _ = r₂ := by abel
    funext s
    rcases s with i | i
    · have hi := congr_fun htop i
      simpa [presbMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, sub_eq_add_neg] using hi
    · have hi := congr_fun hbot i
      simpa [presbMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr] using hi
  have hB : IsUnit (presbMatrix K M ω) := isUnit_presbMatrix hS
  have hBB : (presbMatrix K M ω)⁻¹ * presbMatrix K M ω = 1 :=
    Matrix.nonsing_inv_mul _ ((presbMatrix K M ω).isUnit_iff_isUnit_det.mp hB)
  calc (presbMatrix K M ω)⁻¹ *ᵥ Sum.elim r₁ r₂
      = (presbMatrix K M ω)⁻¹ *ᵥ (presbMatrix K M ω *ᵥ Sum.elim (y₁ - y₂) y₂) := by
          rw [hmul]
    _ = Sum.elim (y₁ - y₂) y₂ := by rw [mulVec_mulVec, hBB, one_mulVec]

private lemma presb_sub_realForm_mulVec {n : Type*} [Fintype n]
    (K M : Matrix n n ℝ) (ω : ℝ) (v : (n ⊕ n) → ℂ) :
    let x : n → ℂ := v ∘ Sum.inl
    let y : n → ℂ := v ∘ Sum.inr
    let KC : Matrix n n ℂ := K.map Complex.ofReal
    let MC : Matrix n n ℂ := M.map Complex.ofReal
    ((presbMatrix K M ω).map Complex.ofReal *ᵥ v) ∘ Sum.inl =
      KC *ᵥ x - (ω : ℂ) • (MC *ᵥ y) ∧
    ((presbMatrix K M ω).map Complex.ofReal *ᵥ v) ∘ Sum.inr =
      (ω : ℂ) • (MC *ᵥ x) + KC *ᵥ y + ((2 * ω : ℝ) : ℂ) • (MC *ᵥ y) ∧
    ((realFormMatrix K M ω).map Complex.ofReal *ᵥ v) ∘ Sum.inl =
      KC *ᵥ x - (ω : ℂ) • (MC *ᵥ y) ∧
    ((realFormMatrix K M ω).map Complex.ofReal *ᵥ v) ∘ Sum.inr =
      (ω : ℂ) • (MC *ᵥ x) + KC *ᵥ y := by
  intro x y KC MC
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    simp only [Function.comp_apply, presbMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.map_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_neg,
      Complex.ofReal_mul, Pi.sub_apply, Pi.smul_apply, Finset.mul_sum, KC, MC, x, y]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · ext i
    simp only [Function.comp_apply, presbMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.map_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, Pi.add_apply, Pi.smul_apply, Finset.mul_sum, KC, MC, x, y]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    ring
  · ext i
    simp only [Function.comp_apply, realFormMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.map_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_neg,
      Complex.ofReal_mul, Pi.sub_apply, Pi.smul_apply, Finset.mul_sum, KC, MC, x, y]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · ext i
    simp only [Function.comp_apply, realFormMatrix_def, mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.map_apply, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Pi.add_apply, Pi.smul_apply,
      Finset.mul_sum, KC, MC, x, y]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

private lemma star_dotProduct_symm_mulVec {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (x y : n → ℂ) :
    star (star x ⬝ᵥ ((S.map Complex.ofReal) *ᵥ y)) =
      star y ⬝ᵥ ((S.map Complex.ofReal) *ᵥ x) := by
  simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul',
    Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : S i j = S j i := by simpa using hS.apply j i
  rw [hij]
  ring

/-- Every complex eigenvalue `μ` of the PRESB-preconditioned two-by-two real block matrix
`presbMatrix⁻¹ * realFormMatrix` is real and lies in `[1/2, 1]` when `K` and `M` are symmetric
positive semidefinite, `K + ω • M` is positive definite, and `0 < ω` (`OA-MP-DKS.tex`,
Section 1, line 160). -/
theorem presbMatrix_inv_mul_realFormMatrix_eigenvalue_mem_Icc
    {n : Type*} [Fintype n] [DecidableEq n]
    {K M : Matrix n n ℝ} {ω : ℝ} (hK : K.PosSemidef) (hM : M.PosSemidef)
    (hKM : (K + ω • M).PosDef) (hω : 0 < ω)
    {μ : ℂ} {v : (n ⊕ n) → ℂ} (hv : v ≠ 0)
    (heig : ((presbMatrix K M ω)⁻¹ * realFormMatrix K M ω).map Complex.ofReal *ᵥ v = μ • v) :
    μ.im = 0 ∧ (1 : ℝ) / 2 ≤ μ.re ∧ μ.re ≤ 1 := by
  by_cases hμ1 : μ = 1
  · subst hμ1
    norm_num
  · set B : Matrix (n ⊕ n) (n ⊕ n) ℝ := presbMatrix K M ω
    set A : Matrix (n ⊕ n) (n ⊕ n) ℝ := realFormMatrix K M ω
    have hB : IsUnit B := isUnit_presbMatrix hKM
    have hBC : IsUnit (B.map Complex.ofReal) := Matrix.isUnit_map_ofReal_iff.mpr hB
    have hmap_mul : ((B⁻¹ * A).map Complex.ofReal) =
        (B.map Complex.ofReal)⁻¹ * (A.map Complex.ofReal) := by
      have hmul : (B⁻¹ * A).map Complex.ofReal =
          (B⁻¹).map Complex.ofReal * A.map Complex.ofReal := by
        ext i j
        simp [Matrix.mul_apply]
      rw [hmul, Matrix.inv_map_ofReal hB]
    have hgen : (A.map Complex.ofReal) *ᵥ v = μ • ((B.map Complex.ofReal) *ᵥ v) := by
      have hmul := congr_arg ((B.map Complex.ofReal) *ᵥ ·) heig
      rw [hmap_mul, mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((B.map Complex.ofReal).isUnit_iff_isUnit_det.mp hBC),
        Matrix.one_mul, mulVec_smul] at hmul
      exact hmul
    let x : n → ℂ := v ∘ Sum.inl
    let y : n → ℂ := v ∘ Sum.inr
    let KC : Matrix n n ℂ := K.map Complex.ofReal
    let MC : Matrix n n ℂ := M.map Complex.ofReal
    obtain ⟨hB1, hB2, hA1, hA2⟩ := presb_sub_realForm_mulVec K M ω v
    have htop : KC *ᵥ x - (ω : ℂ) • (MC *ᵥ y) = μ • (KC *ᵥ x - (ω : ℂ) • (MC *ᵥ y)) := by
      have h1 := congr_arg (fun w : (n ⊕ n) → ℂ ↦ w ∘ Sum.inl) hgen
      change ((A.map Complex.ofReal) *ᵥ v) ∘ Sum.inl =
        μ • (((B.map Complex.ofReal) *ᵥ v) ∘ Sum.inl) at h1
      dsimp only [A, B] at h1
      rw [hA1, hB1] at h1
      exact h1
    have hbot : (ω : ℂ) • (MC *ᵥ x) + KC *ᵥ y =
        μ • ((ω : ℂ) • (MC *ᵥ x) + KC *ᵥ y + ((2 * ω : ℝ) : ℂ) • (MC *ᵥ y)) := by
      have h2 := congr_arg (fun w : (n ⊕ n) → ℂ ↦ w ∘ Sum.inr) hgen
      change ((A.map Complex.ofReal) *ᵥ v) ∘ Sum.inr =
        μ • (((B.map Complex.ofReal) *ᵥ v) ∘ Sum.inr) at h2
      dsimp only [A, B] at h2
      rw [hA2, hB2] at h2
      exact h2
    have h1μ : (1 : ℂ) - μ ≠ 0 := sub_ne_zero.mpr (Ne.symm hμ1)
    have htop0 : ((1 : ℂ) - μ) • (KC *ᵥ x - (ω : ℂ) • (MC *ᵥ y)) = 0 := by
      rw [sub_smul, one_smul]
      exact sub_eq_zero.mpr htop
    have hKxy : KC *ᵥ x = (ω : ℂ) • (MC *ᵥ y) := by
      have h0 := congr_arg ((((1 : ℂ) - μ)⁻¹) • ·) htop0
      rw [smul_smul, inv_mul_cancel₀ h1μ, one_smul, smul_zero] at h0
      exact sub_eq_zero.mp h0
    have hsymK : K.IsSymm := hK.isHermitian.isSymm
    have hsymM : M.IsSymm := hM.isHermitian.isSymm
    have hqKx : (Matrix.complexQuadForm K x : ℂ) = (ω : ℂ) * (star x ⬝ᵥ (MC *ᵥ y)) := by
      rw [← hsymK.star_dotProduct_map_ofReal_mulVec_eq_ofReal x]
      change star x ⬝ᵥ (KC *ᵥ x) = _
      rw [hKxy, dotProduct_smul, smul_eq_mul]
    have hqKx_conj : (Matrix.complexQuadForm K x : ℂ) = (ω : ℂ) * (star y ⬝ᵥ (MC *ᵥ x)) := by
      have hstar := congr_arg star hqKx
      rw [star_mul', star_dotProduct_symm_mulVec hsymM x y] at hstar
      simpa only [Complex.star_def, Complex.conj_ofReal] using hstar
    have hstar_yKx : star y ⬝ᵥ (KC *ᵥ x) = ((ω * Matrix.complexQuadForm M y : ℝ) : ℂ) := by
      rw [hKxy, dotProduct_smul, smul_eq_mul,
        hsymM.star_dotProduct_map_ofReal_mulVec_eq_ofReal y, Complex.ofReal_mul]
    have hstar_xKy : star x ⬝ᵥ (KC *ᵥ y) = ((ω * Matrix.complexQuadForm M y : ℝ) : ℂ) := by
      have hstar := congr_arg star hstar_yKx
      rw [star_dotProduct_symm_mulVec hsymK y x] at hstar
      simpa only [Complex.star_def, Complex.conj_ofReal] using hstar
    have hK_sub_nn : 0 ≤ Matrix.complexQuadForm K (x - y) :=
      hK.complexQuadForm_nonneg (x - y)
    have hK_sub_eq : (Matrix.complexQuadForm K (x - y) : ℂ) =
        ((Matrix.complexQuadForm K x + Matrix.complexQuadForm K y -
          2 * ω * Matrix.complexQuadForm M y : ℝ) : ℂ) := by
      rw [← hsymK.star_dotProduct_map_ofReal_mulVec_eq_ofReal (x - y)]
      change star (x - y) ⬝ᵥ (KC *ᵥ (x - y)) = _
      rw [star_sub, mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        hsymK.star_dotProduct_map_ofReal_mulVec_eq_ofReal x,
        hsymK.star_dotProduct_map_ofReal_mulVec_eq_ofReal y, hstar_xKy, hstar_yKx]
      push_cast
      ring
    have hba : 2 * ω * Matrix.complexQuadForm M y ≤
        Matrix.complexQuadForm K x + Matrix.complexQuadForm K y := by
      have hre := congr_arg Complex.re hK_sub_eq
      simp only [Complex.ofReal_re] at hre
      linarith
    have hbot_dot := congr_arg (star y ⬝ᵥ ·) hbot
    dsimp only [KC, MC] at hbot_dot hqKx_conj
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul,
      hsymK.star_dotProduct_map_ofReal_mulVec_eq_ofReal y,
      hsymM.star_dotProduct_map_ofReal_mulVec_eq_ofReal y] at hbot_dot
    rw [← hqKx_conj] at hbot_dot
    set a : ℝ := Matrix.complexQuadForm K x + Matrix.complexQuadForm K y
    set b : ℝ := 2 * ω * Matrix.complexQuadForm M y
    have hKM_quad_zero : ∀ w : n → ℂ,
        Matrix.complexQuadForm K w = 0 → Matrix.complexQuadForm M w = 0 → w = 0 := by
      intro w hKw hMw
      by_contra hw
      have hpos := hKM.complexQuadForm_pos hw
      have heq0 : Matrix.complexQuadForm (K + ω • M) w = 0 := by
        have hmap : (K + ω • M).map Complex.ofReal = KC + (ω : ℂ) • MC := by
          ext i j
          simp [KC, MC]
        rw [Matrix.complexQuadForm_def, hmap, Matrix.add_mulVec, dotProduct_add,
          Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
          hsymK.star_dotProduct_map_ofReal_mulVec_eq_ofReal w,
          hsymM.star_dotProduct_map_ofReal_mulVec_eq_ofReal w, hKw, hMw]
        simp
      linarith
    have ha_pos : 0 < a := by
      have ha_nn : 0 ≤ a := add_nonneg (hK.complexQuadForm_nonneg x) (hK.complexQuadForm_nonneg y)
      by_contra ha_le
      have ha0 : a = 0 := le_antisymm (not_lt.mp ha_le) ha_nn
      have hKx0 : Matrix.complexQuadForm K x = 0 := by
        have := hK.complexQuadForm_nonneg x
        have := hK.complexQuadForm_nonneg y
        linarith
      have hKy0 : Matrix.complexQuadForm K y = 0 := by
        have := hK.complexQuadForm_nonneg x
        have := hK.complexQuadForm_nonneg y
        linarith
      have hMy_nn : 0 ≤ Matrix.complexQuadForm M y := hM.complexQuadForm_nonneg y
      have hMy0 : Matrix.complexQuadForm M y = 0 := by nlinarith
      have hy0 : y = 0 := hKM_quad_zero y hKy0 hMy0
      have hbot_x : (ω : ℂ) • (MC *ᵥ x) = μ • ((ω : ℂ) • (MC *ᵥ x)) := by
        simpa [hy0, mulVec_zero] using hbot
      have hbot0 : ((1 : ℂ) - μ) • ((ω : ℂ) • (MC *ᵥ x)) = 0 := by
        rw [sub_smul, one_smul]
        exact sub_eq_zero.mpr hbot_x
      have hMCx : MC *ᵥ x = 0 := by
        have h0 := congr_arg ((((1 : ℂ) - μ)⁻¹ * (ω : ℂ)⁻¹) • ·) hbot0
        have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
        rw [smul_smul, smul_smul, show (1 - μ)⁻¹ * (ω : ℂ)⁻¹ * (1 - μ) * (ω : ℂ) = 1 by
          field_simp [h1μ, hωc], one_smul, smul_zero] at h0
        exact h0
      have hMx0 : Matrix.complexQuadForm M x = 0 := by
        have hstar0 : (Matrix.complexQuadForm M x : ℂ) = 0 := by
          rw [← hsymM.star_dotProduct_map_ofReal_mulVec_eq_ofReal x]
          change star x ⬝ᵥ (MC *ᵥ x) = 0
          rw [hMCx, dotProduct_zero]
        exact Complex.ofReal_eq_zero.mp hstar0
      have hx0 : x = 0 := hKM_quad_zero x hKx0 hMx0
      apply hv
      funext s
      rcases s with i | i
      · exact congr_fun hx0 i
      · exact congr_fun hy0 i
    have hb_nonneg : 0 ≤ b := mul_nonneg (by linarith) (hM.complexQuadForm_nonneg y)
    have hab_pos : 0 < a + b := by linarith
    have hμ_alg : μ * ((a + b : ℝ) : ℂ) = (a : ℂ) := by
      have hbot_cast : (a : ℂ) = μ * ((a + b : ℝ) : ℂ) := by
        dsimp only [a]
        rw [Complex.ofReal_add]
        nth_rw 1 [hbot_dot]
        dsimp only [b]
        push_cast
        ring
      exact hbot_cast.symm
    have hab_ne : ((a + b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hab_pos.ne'
    have hμ_eq : μ = ((a / (a + b) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div]
      exact eq_div_of_mul_eq hab_ne hμ_alg
    rw [hμ_eq]
    refine ⟨Complex.ofReal_im _, ?_, ?_⟩
    · simp only [Complex.ofReal_re]
      rw [div_le_div_iff₀ (by norm_num) hab_pos]
      linarith
    · simp only [Complex.ofReal_re]
      rw [div_le_one hab_pos]
      linarith

/-- Every complex eigenvalue `μ` of `presbMatrix⁻¹ * realFormMatrix` is real and lies in
`[1/2, 1]` when `K` and `M` are symmetric positive semidefinite with at least one positive
definite and `0 < ω` (`OA-MP-DKS.tex`, line 134 and line 160). -/
theorem presbMatrix_inv_mul_realFormMatrix_eigenvalue_mem_Icc_of_or
    {n : Type*} [Fintype n] [DecidableEq n]
    {K M : Matrix n n ℝ} {ω : ℝ} (hK : K.PosSemidef) (hM : M.PosSemidef)
    (hor : K.PosDef ∨ M.PosDef) (hω : 0 < ω)
    {μ : ℂ} {v : (n ⊕ n) → ℂ} (hv : v ≠ 0)
    (heig : ((presbMatrix K M ω)⁻¹ * realFormMatrix K M ω).map Complex.ofReal *ᵥ v = μ • v) :
    μ.im = 0 ∧ (1 : ℝ) / 2 ≤ μ.re ∧ μ.re ≤ 1 :=
  presbMatrix_inv_mul_realFormMatrix_eigenvalue_mem_Icc hK hM
    (posDef_add_smul_of_or hK hM hor hω) hω hv heig

end PresbSection

section SystemAndSnssSection

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma mul_inv_self_of_isUnit {A : Matrix n n ℂ} (hA : IsUnit A) :
    A * A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA)

private lemma inv_mul_self_of_isUnit {A : Matrix n n ℂ} (hA : IsUnit A) :
    A⁻¹ * A = 1 :=
  Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp hA)

private lemma isUnit_inv_of_isUnit {A : Matrix n n ℂ} (hA : IsUnit A) :
    IsUnit A⁻¹ :=
  isUnit_iff_exists_inv.mpr ⟨A, inv_mul_self_of_isUnit hA⟩

private lemma inv_smul_matrix {c : ℂ} (hc : c ≠ 0) (X : Matrix n n ℂ) :
    (c • X)⁻¹ = c⁻¹ • X⁻¹ := by
  by_cases hX : IsUnit X
  · refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, mul_inv_self_of_isUnit hX, one_smul]
  · have hnotX : ¬ IsUnit X.det := mt X.isUnit_iff_isUnit_det.mpr hX
    have hdet0 : X.det = 0 := by
      by_contra hne
      exact hnotX (Ne.isUnit hne)
    rw [Matrix.nonsing_inv_apply_not_isUnit X hnotX,
      Matrix.nonsing_inv_apply_not_isUnit (c • X)
        (by rw [Matrix.det_smul, hdet0, mul_zero]; exact not_isUnit_zero),
      smul_zero]

private lemma inv_mul_of_isUnit {A B : Matrix n n ℂ} (hA : IsUnit A) (hB : IsUnit B) :
    (A * B)⁻¹ = B⁻¹ * A⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  calc (A * B) * (B⁻¹ * A⁻¹)
      = A * (B * B⁻¹) * A⁻¹ := by simp only [Matrix.mul_assoc]
    _ = A * 1 * A⁻¹ := by rw [mul_inv_self_of_isUnit hB]
    _ = 1 := by rw [Matrix.mul_one, mul_inv_self_of_isUnit hA]

/-- The indefinite complex system matrix `systemMatrix W₁ W₂ T = (W₁ - W₂) + i T` is invertible
whenever `W₁`, `W₂`, and `T` are Hermitian positive definite. -/
theorem isUnit_systemMatrix {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) :
    IsUnit (systemMatrix W₁ W₂ T) := by
  let W_hat : Matrix n n ℂ := scaledMat W₁ hT - scaledMat W₂ hT
  have hW_hat : W_hat.IsHermitian :=
    (scaledMat_posDef hW₁ hT).isHermitian.sub (scaledMat_posDef hW₂ hT).isHermitian
  have hinner : IsUnit ((1 : ℂ) • (1 : Matrix n n ℂ) - Complex.I • W_hat) :=
    isUnit_real_smul_one_sub_I_smul hW_hat one_ne_zero
  have hI : IsUnit (Complex.I • (1 : Matrix n n ℂ)) :=
    isUnit_iff_exists_inv.mpr ⟨(-Complex.I) • 1, by
      rw [smul_mul_smul_comm]
      simp⟩
  have hfac : systemMatrix W₁ W₂ T =
      posDefSqrt hT * ((Complex.I • (1 : Matrix n n ℂ)) *
        ((1 : ℂ) • (1 : Matrix n n ℂ) - Complex.I • W_hat)) * posDefSqrt hT := by
    rw [systemMatrix_def, one_smul, smul_mul_assoc, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      smul_sub, Matrix.mul_smul, smul_mul_assoc, smul_smul, Complex.I_mul_I, neg_one_smul,
      sub_neg_eq_add, posDefSqrt_mul_self hT,
      show posDefSqrt hT * W_hat * posDefSqrt hT = W₁ - W₂ by
        simp only [W_hat, Matrix.mul_sub, Matrix.sub_mul,
          posDefSqrt_mul_scaledMat_mul_posDefSqrt W₁ hT,
          posDefSqrt_mul_scaledMat_mul_posDefSqrt W₂ hT],
      add_comm]
  rw [hfac]
  exact ((posDefSqrt_isUnit hT).mul (hI.mul hinner)).mul (posDefSqrt_isUnit hT)

/-- First half-step of the SNSS iteration:
`(α T + W₂)⁻¹ *ᵥ (((α + i) T + W₁) *ᵥ x - b)`. -/
noncomputable def snssHalfStep (W₁ W₂ T : Matrix n n ℂ) (α : ℝ) (b x : n → ℂ) : n → ℂ :=
  ((α : ℂ) • T + W₂)⁻¹ *ᵥ ((((α : ℂ) + Complex.I) • T + W₁) *ᵥ x - b)

/-- Definitional unfolding of `snssHalfStep`. -/
theorem snssHalfStep_def (W₁ W₂ T : Matrix n n ℂ) (α : ℝ) (b x : n → ℂ) :
    snssHalfStep W₁ W₂ T α b x =
      ((α : ℂ) • T + W₂)⁻¹ *ᵥ ((((α : ℂ) + Complex.I) • T + W₁) *ᵥ x - b) := by rfl

/-- Full step `x^{(k+1)}` of the SNSS iteration. -/
noncomputable def snssSweep (W₁ W₂ T : Matrix n n ℂ) (α β : ℝ) (b x : n → ℂ) : n → ℂ :=
  ((((β + 1 : ℝ) : ℂ) * Complex.I) • T + W₁)⁻¹ *ᵥ
    ((((β : ℂ) * Complex.I) • T + W₂) *ᵥ snssHalfStep W₁ W₂ T α b x + b)

/-- Definitional unfolding of `snssSweep`. -/
theorem snssSweep_def (W₁ W₂ T : Matrix n n ℂ) (α β : ℝ) (b x : n → ℂ) :
    snssSweep W₁ W₂ T α β b x =
      ((((β + 1 : ℝ) : ℂ) * Complex.I) • T + W₁)⁻¹ *ᵥ
        ((((β : ℂ) * Complex.I) • T + W₂) *ᵥ snssHalfStep W₁ W₂ T α b x + b) := by rfl

/-- `snssM` is invertible when `W₁`, `W₂`, and `T` are positive definite, `0 < α`, and
`0 < β`. -/
theorem isUnit_snssM {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsUnit (snssM W₁ W₂ T α β) := by
  have hc : (α : ℂ) - (β : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, Complex.ofReal_im, sub_self, sub_zero] at hre
    exact hα.ne' hre
  have hcinv : IsUnit (((α : ℂ) - (β : ℂ) * Complex.I)⁻¹ • (1 : Matrix n n ℂ)) :=
    isUnit_iff_exists_inv.mpr ⟨((α : ℂ) - (β : ℂ) * Complex.I) • 1, by
      rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, Matrix.one_mul]⟩
  have hαT : ((α : ℂ) • T).PosDef := by
    have heq : (α : ℂ) • T = α • T := by
      ext i j
      simp [Complex.real_smul]
    rw [heq]
    exact hT.smul hα
  have h1 : IsUnit ((α : ℂ) • T + W₂) := (hαT.add hW₂).isUnit
  have hβ1T : ((β + 1 : ℝ) • T).PosDef := hT.smul (by linarith)
  have h2eq : ((((β + 1 : ℝ) : ℂ) * Complex.I) • T + W₁) =
      W₁ + Complex.I • ((β + 1 : ℝ) • T) := by
    ext i j
    simp [Complex.real_smul]
    ring
  have h2 : IsUnit ((((β + 1 : ℝ) : ℂ) * Complex.I) • T + W₁) := by
    rw [h2eq]
    exact isUnit_add_I_smul hW₁.isHermitian hβ1T
  rw [snssM_def]
  have hprod :
      (((α : ℂ) - (β : ℂ) * Complex.I)⁻¹) •
          (((α : ℂ) • T + W₂) * T⁻¹ * ((((β + 1 : ℝ) : ℂ) * Complex.I) • T + W₁)) =
        ((((α : ℂ) - (β : ℂ) * Complex.I)⁻¹) • (1 : Matrix n n ℂ)) *
          (((α : ℂ) • T + W₂) * T⁻¹ * ((((β + 1 : ℝ) : ℂ) * Complex.I) • T + W₁)) := by
    rw [smul_mul_assoc, Matrix.one_mul]
  rw [hprod]
  exact hcinv.mul ((h1.mul (isUnit_inv_of_isUnit hT.isUnit)).mul h2)

/-- The SNSS preconditioner and remainder satisfy `snssM - snssN = systemMatrix` whenever `T` is
invertible and `α - i β ≠ 0` (`OA-MP-DKS.tex`, Section 1, line 177). -/
theorem snss_splitting_eq {W₁ W₂ T : Matrix n n ℂ} (hT : IsUnit T) {α β : ℝ}
    (hαβ : (α : ℂ) - (β : ℂ) * Complex.I ≠ 0) :
    snssM W₁ W₂ T α β - snssN W₁ W₂ T α β = systemMatrix W₁ W₂ T := by
  have hTT : T * T⁻¹ = 1 := mul_inv_self_of_isUnit hT
  have hTinvT : T⁻¹ * T = 1 := inv_mul_self_of_isUnit hT
  set c : ℂ := (α : ℂ) - (β : ℂ) * Complex.I
  rw [snssM_def, snssN_def, systemMatrix_def, ← smul_sub]
  have hM_exp : (((α : ℂ) • T + W₂) * T⁻¹ * ((((β + 1 : ℝ) : ℂ) * Complex.I) • T + W₁)) =
      ((α : ℂ) * (((β + 1 : ℝ) : ℂ) * Complex.I)) • T + (α : ℂ) • W₁ +
        (((β + 1 : ℝ) : ℂ) * Complex.I) • W₂ + W₂ * T⁻¹ * W₁ := by
    simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, Matrix.mul_smul,
      Matrix.one_mul, hTT, Matrix.mul_assoc W₂ T⁻¹ T, hTinvT, Matrix.mul_one]
    module
  have hN_exp : ((((β : ℂ) * Complex.I) • T + W₂) * T⁻¹ * (((α : ℂ) + Complex.I) • T + W₁)) =
      (((β : ℂ) * Complex.I) * ((α : ℂ) + Complex.I)) • T + ((β : ℂ) * Complex.I) • W₁ +
        ((α : ℂ) + Complex.I) • W₂ + W₂ * T⁻¹ * W₁ := by
    simp only [Matrix.add_mul, Matrix.mul_add, smul_mul_assoc, Matrix.mul_smul,
      Matrix.one_mul, hTT, Matrix.mul_assoc W₂ T⁻¹ T, hTinvT, Matrix.mul_one]
    module
  rw [hM_exp, hN_exp]
  have hdiff :
      (((α : ℂ) * (((β + 1 : ℝ) : ℂ) * Complex.I)) • T + (α : ℂ) • W₁ +
          (((β + 1 : ℝ) : ℂ) * Complex.I) • W₂ + W₂ * T⁻¹ * W₁) -
        ((((β : ℂ) * Complex.I) * ((α : ℂ) + Complex.I)) • T + ((β : ℂ) * Complex.I) • W₁ +
          ((α : ℂ) + Complex.I) • W₂ + W₂ * T⁻¹ * W₁) =
      c • ((W₁ - W₂) + Complex.I • T) := by
    have hcoeffT : (α : ℂ) * (((β + 1 : ℝ) : ℂ) * Complex.I) -
        ((β : ℂ) * Complex.I) * ((α : ℂ) + Complex.I) = c * Complex.I := by
      simp only [Complex.ofReal_add, Complex.ofReal_one, c]
      ring
    have hcoeffW₁ : (α : ℂ) - (β : ℂ) * Complex.I = c := rfl
    have hcoeffW₂ : (((β + 1 : ℝ) : ℂ) * Complex.I) - ((α : ℂ) + Complex.I) = -c := by
      simp only [Complex.ofReal_add, Complex.ofReal_one, c]
      ring
    calc (((α : ℂ) * (((β + 1 : ℝ) : ℂ) * Complex.I)) • T + (α : ℂ) • W₁ +
            (((β + 1 : ℝ) : ℂ) * Complex.I) • W₂ + W₂ * T⁻¹ * W₁) -
          ((((β : ℂ) * Complex.I) * ((α : ℂ) + Complex.I)) • T + ((β : ℂ) * Complex.I) • W₁ +
            ((α : ℂ) + Complex.I) • W₂ + W₂ * T⁻¹ * W₁)
        = ((α : ℂ) * (((β + 1 : ℝ) : ℂ) * Complex.I) -
              ((β : ℂ) * Complex.I) * ((α : ℂ) + Complex.I)) • T +
            ((α : ℂ) - (β : ℂ) * Complex.I) • W₁ +
            ((((β + 1 : ℝ) : ℂ) * Complex.I) - ((α : ℂ) + Complex.I)) • W₂ := by
              simp only [sub_smul]
              abel
      _ = (c * Complex.I) • T + c • W₁ + (-c) • W₂ := by
            rw [hcoeffT, hcoeffW₁, hcoeffW₂]
      _ = c • ((W₁ - W₂) + Complex.I • T) := by
            rw [smul_add, smul_sub, smul_smul, neg_smul]
            abel
  rw [hdiff, smul_smul, inv_mul_cancel₀ hαβ, one_smul]

/-- `(snssM, snssN)` is a nonsingular matrix splitting of `systemMatrix` for positive
parameters `0 < α, β`. -/
theorem snss_isMatrixSplitting {W₁ W₂ T : Matrix n n ℂ}
    (hW₁ : W₁.PosDef) (hW₂ : W₂.PosDef) (hT : T.PosDef) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (systemMatrix W₁ W₂ T).IsMatrixSplitting (snssM W₁ W₂ T α β) (snssN W₁ W₂ T α β) := by
  have hc : (α : ℂ) - (β : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.I_im, mul_one, Complex.ofReal_im, sub_self, sub_zero] at hre
    exact hα.ne' hre
  exact Matrix.isMatrixSplitting_iff.mpr
    ⟨isUnit_snssM hW₁ hW₂ hT hα hβ, (snss_splitting_eq hT.isUnit hc).symm⟩

/-- `snssSweep` coincides with `Matrix.splittingStep (snssM W₁ W₂ T α β) (snssN W₁ W₂ T α β)`
when `T`, `α T + W₂`, and `i (β + 1) T + W₁` are invertible and `α - i β ≠ 0`. -/
theorem snssSweep_eq_splittingStep {W₁ W₂ T : Matrix n n ℂ} {α β : ℝ}
    (hT : IsUnit T)
    (h1 : IsUnit ((α : ℂ) • T + W₂))
    (h2 : IsUnit ((((β + 1 : ℝ) : ℂ) * Complex.I) • T + W₁))
    (hαβ : (α : ℂ) - (β : ℂ) * Complex.I ≠ 0) (b x : n → ℂ) :
    snssSweep W₁ W₂ T α β b x =
      Matrix.splittingStep (snssM W₁ W₂ T α β) (snssN W₁ W₂ T α β) b x := by
  set c : ℂ := (α : ℂ) - (β : ℂ) * Complex.I
  set A₂ : Matrix n n ℂ := (α : ℂ) • T + W₂
  set A₁ : Matrix n n ℂ := (((β + 1 : ℝ) : ℂ) * Complex.I) • T + W₁
  set B₂ : Matrix n n ℂ := ((β : ℂ) * Complex.I) • T + W₂
  set B₁ : Matrix n n ℂ := ((α : ℂ) + Complex.I) • T + W₁
  have hM_inv : (snssM W₁ W₂ T α β)⁻¹ = c • (A₁⁻¹ * T * A₂⁻¹) := by
    have hTinv : IsUnit T⁻¹ := isUnit_inv_of_isUnit hT
    rw [snssM_def, inv_smul_matrix (inv_ne_zero hαβ), inv_inv,
      inv_mul_of_isUnit (h1.mul hTinv) h2, inv_mul_of_isUnit h1 hTinv,
      Matrix.nonsing_inv_nonsing_inv T (T.isUnit_iff_isUnit_det.mp hT), Matrix.mul_assoc]
  have hB₂_eq : B₂ = A₂ - c • T := by
    simp only [B₂, A₂, c]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hcomm : T * A₂⁻¹ * B₂ = B₂ * A₂⁻¹ * T := by
    calc T * A₂⁻¹ * B₂
        = T * A₂⁻¹ * (A₂ - c • T) := by rw [hB₂_eq]
      _ = T * (A₂⁻¹ * A₂) - c • (T * A₂⁻¹ * T) := by
            simp only [Matrix.mul_sub, mul_smul_comm, Matrix.mul_assoc]
      _ = (A₂ * A₂⁻¹) * T - c • (T * A₂⁻¹ * T) := by
            rw [inv_mul_self_of_isUnit h1, mul_inv_self_of_isUnit h1, Matrix.mul_one,
              Matrix.one_mul]
      _ = (A₂ - c • T) * A₂⁻¹ * T := by simp only [Matrix.sub_mul, smul_mul_assoc]
      _ = B₂ * A₂⁻¹ * T := by rw [← hB₂_eq]
  have hiter : Matrix.splittingIterMatrix (snssM W₁ W₂ T α β) (snssN W₁ W₂ T α β) =
      A₁⁻¹ * B₂ * A₂⁻¹ * B₁ := by
    rw [Matrix.splittingIterMatrix_def, hM_inv, snssN_def, smul_mul_smul_comm,
      mul_inv_cancel₀ hαβ, one_smul]
    calc A₁⁻¹ * T * A₂⁻¹ * (B₂ * T⁻¹ * B₁)
        = A₁⁻¹ * (T * A₂⁻¹ * B₂) * T⁻¹ * B₁ := by simp only [Matrix.mul_assoc]
      _ = A₁⁻¹ * (B₂ * A₂⁻¹ * T) * T⁻¹ * B₁ := by rw [hcomm]
      _ = A₁⁻¹ * B₂ * A₂⁻¹ * (T * T⁻¹) * B₁ := by simp only [Matrix.mul_assoc]
      _ = A₁⁻¹ * B₂ * A₂⁻¹ * B₁ := by rw [mul_inv_self_of_isUnit hT, Matrix.mul_one]
  have hb_diff : b - B₂ *ᵥ (A₂⁻¹ *ᵥ b) = c • ((T * A₂⁻¹) *ᵥ b) := by
    have hA₂B₂ : A₂ - B₂ = c • T := by
      rw [hB₂_eq, sub_sub_cancel]
    calc b - B₂ *ᵥ (A₂⁻¹ *ᵥ b)
        = (A₂ * A₂⁻¹) *ᵥ b - (B₂ * A₂⁻¹) *ᵥ b := by
            rw [mul_inv_self_of_isUnit h1, one_mulVec, mulVec_mulVec]
      _ = ((A₂ - B₂) * A₂⁻¹) *ᵥ b := by rw [← sub_mulVec, ← Matrix.sub_mul]
      _ = c • ((T * A₂⁻¹) *ᵥ b) := by rw [hA₂B₂, smul_mul_assoc, smul_mulVec]
  rw [snssSweep_def, snssHalfStep_def, Matrix.splittingStep_eq_splittingIterMatrix_mulVec_add,
    hiter, hM_inv]
  calc A₁⁻¹ *ᵥ (B₂ *ᵥ (A₂⁻¹ *ᵥ (B₁ *ᵥ x - b)) + b)
      = A₁⁻¹ *ᵥ (B₂ *ᵥ (A₂⁻¹ *ᵥ (B₁ *ᵥ x)) + (b - B₂ *ᵥ (A₂⁻¹ *ᵥ b))) := by
          rw [mulVec_sub, mulVec_sub]
          congr 1
          abel
    _ = (A₁⁻¹ * B₂ * A₂⁻¹ * B₁) *ᵥ x + (c • (A₁⁻¹ * T * A₂⁻¹)) *ᵥ b := by
          rw [hb_diff, mulVec_add, mulVec_smul, smul_mulVec]
          simp only [mulVec_mulVec, Matrix.mul_assoc]

end SystemAndSnssSection

end Papers.arxiv_2110_00537
