module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunhui He, "A novel multigrid method for
   elliptic distributed control problems", arXiv:2111.15088 (v1), https://arxiv.org/abs/2111.15088.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_15088.TwoGridConvergence

import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Universal Coarse-Grid Nonsingularity and Low-Frequency Two-Grid Spectral Bounds

This module formalizes under standard Lean axioms the universal coarse-grid invertibility and
unconditional low-frequency spectral-radius boundedness of the $12 \times 12$ LFA two-grid symbol
for the $Q_1$ elliptic distributed control saddle-point system preconditioned by stiffness-based
Braess–Sarazin relaxation (Yunhui He, *"A novel multigrid method for elliptic distributed control
problems"*, `arXiv:2111.15088v1`):

1. **Universal nonsingularity of the Galerkin coarse-grid symbol**:
   - Uniform positive upper and lower bounds on `galerkinMassAvg`, `galerkinStiffnessAvg`,
     `q1MassSymbol2D`, and `q1StiffnessSymbol2D` imply `isUnit_galerkinCoarseSymbol` for every
     `0 < β`, `0 < h`, and `θ : ℝ × ℝ`, together with a uniform entrywise bound on
     `(galerkinCoarseSymbol β h θ)⁻¹`.
2. **Uniform low-frequency two-grid spectral boundedness (`BddAbove`)**:
   - Using the similarity scaling `diag3 1 1 d⁻¹ * ... * diag3 1 1 d` on the BSR smoother and
     the zero-cancellation $p(\boldsymbol{\theta}^{(\delta)}) = O(d(\boldsymbol{\theta}))$ for
     nonzero harmonics $\delta \neq (0, 0)$, the product
     `twoGridCoarseCorrectionSymbol β h θ * stiffnessBSRFourHarmonicErrorSymbol α_B β h ω_B θ ^ ν`
     is uniformly bounded across `lowFreqDomain \ {(0, 0)}`, yielding
     `bddAbove_twoGridSymbol_punctured_lowFreqDomain` and `bddAbove_twoGridSymbol_lowFreqDomain`.
3. **Unconditional two-grid LFA lower bounds**:
   - Combining `bddAbove_twoGridSymbol_lowFreqDomain` with the exact corner evaluation at
     `(-π / 2, -π / 2)` yields `(1 / 3) ^ (ν₁ + ν₂) ≤ lfaTwoGridFactorOn ...` and
     `(1 / 3) ^ (ν₁ + ν₂) ≤ lfaTwoGridFactor (twoGridSymbol 1 β h (3 / 4) ν₁ ν₂)`.

## Main declarations

- `Papers.arxiv_2111_15088.isUnit_galerkinCoarseSymbol`,
  `Papers.arxiv_2111_15088.bddAbove_twoGridSymbol_punctured_lowFreqDomain`,
  `Papers.arxiv_2111_15088.bddAbove_twoGridSymbol_lowFreqDomain`,
  `Papers.arxiv_2111_15088.one_third_pow_le_lfaTwoGridFactorOn_punctured`,
  `Papers.arxiv_2111_15088.one_third_pow_le_lfaTwoGridFactor`.

## Source correspondence

- `mass_control.tex` (Section ,
   lines 256–270, and Subsection 4.1 lines 513–519):
  `isUnit_galerkinCoarseSymbol`, `bddAbove_twoGridSymbol_punctured_lowFreqDomain`,
  `bddAbove_twoGridSymbol_lowFreqDomain`, `one_third_pow_le_lfaTwoGridFactorOn_punctured`,
  `one_third_pow_le_lfaTwoGridFactor`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2111_15088

section TwoGridBounds

private lemma fin3_forall₂ {P : Fin 3 → Fin 3 → Prop}
    (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2)
    (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2)
    (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) : ∀ i j : Fin 3, P i j :=
  fun i j ↦ by fin_cases i <;> fin_cases j <;> assumption

private lemma one_fin3_eq (i j : Fin 3) :
    (1 : Matrix (Fin 3) (Fin 3) ℂ) i j = if i.1 = j.1 then 1 else 0 := by
  rw [Matrix.one_apply]; simp only [Fin.ext_iff]

private def saddleInvNumer (d₁ d₂ c b : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    if i.1 = 0 then (if j.1 = 0 then b ^ 2 else if j.1 = 1 then b * c else -d₂ * c)
    else if i.1 = 1 then (if j.1 = 0 then b * c else if j.1 = 1 then c ^ 2 else d₁ * b)
    else (if j.1 = 0 then -d₂ * c else if j.1 = 1 then d₁ * b else -d₁ * d₂)

private lemma mul_saddleInvNumer_raw (d₁ d₂ c b : ℂ) :
    saddleSymbolOfEntries d₁ d₂ c b * saddleInvNumer d₁ d₂ c b =
      (d₁ * b ^ 2 + d₂ * c ^ 2) • 1 ∧
    saddleInvNumer d₁ d₂ c b * saddleSymbolOfEntries d₁ d₂ c b =
      (d₁ * b ^ 2 + d₂ * c ^ 2) • 1 := by
  constructor
  · refine Matrix.ext (fin3_forall₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul, one_fin3_eq]
       simp only [saddleSymbolOfEntries_zero_zero, saddleSymbolOfEntries_zero_one,
         saddleSymbolOfEntries_zero_two, saddleSymbolOfEntries_one_zero,
         saddleSymbolOfEntries_one_one, saddleSymbolOfEntries_one_two,
         saddleSymbolOfEntries_two_zero, saddleSymbolOfEntries_two_one,
         saddleSymbolOfEntries_two_two]
       dsimp [saddleInvNumer]; ring)
  · refine Matrix.ext (fin3_forall₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul, one_fin3_eq]
       simp only [saddleSymbolOfEntries_zero_zero, saddleSymbolOfEntries_zero_one,
         saddleSymbolOfEntries_zero_two, saddleSymbolOfEntries_one_zero,
         saddleSymbolOfEntries_one_one, saddleSymbolOfEntries_one_two,
         saddleSymbolOfEntries_two_zero, saddleSymbolOfEntries_two_one,
         saddleSymbolOfEntries_two_two]
       dsimp [saddleInvNumer]; ring)

private lemma isUnit_and_inv_saddleSymbolOfEntries {d₁ d₂ c b : ℂ}
    (hΔ : d₁ * b ^ 2 + d₂ * c ^ 2 ≠ 0) :
    IsUnit (saddleSymbolOfEntries d₁ d₂ c b) ∧
      (saddleSymbolOfEntries d₁ d₂ c b)⁻¹ =
        (d₁ * b ^ 2 + d₂ * c ^ 2)⁻¹ • saddleInvNumer d₁ d₂ c b := by
  obtain ⟨hr0, hl0⟩ := mul_saddleInvNumer_raw d₁ d₂ c b
  have hr : saddleSymbolOfEntries d₁ d₂ c b *
      ((d₁ * b ^ 2 + d₂ * c ^ 2)⁻¹ • saddleInvNumer d₁ d₂ c b) = 1 := by
    rw [Matrix.mul_smul, hr0, smul_smul, inv_mul_cancel₀ hΔ, one_smul]
  have hl : ((d₁ * b ^ 2 + d₂ * c ^ 2)⁻¹ • saddleInvNumer d₁ d₂ c b) *
      saddleSymbolOfEntries d₁ d₂ c b = 1 := by
    rw [Matrix.smul_mul, hl0, smul_smul, inv_mul_cancel₀ hΔ, one_smul]
  exact ⟨⟨⟨_, _, hr, hl⟩, rfl⟩, Matrix.inv_eq_right_inv hr⟩

private lemma norm_saddleInvNumer_le (d₁ d₂ c b : ℂ) (i j : Fin 3) :
    ‖saddleInvNumer d₁ d₂ c b i j‖ ≤
      ‖b‖ ^ 2 + ‖b‖ * ‖c‖ + ‖d₂‖ * ‖c‖ + ‖c‖ ^ 2 + ‖d₁‖ * ‖b‖ + ‖d₁‖ * ‖d₂‖ := by
  have hb2 : 0 ≤ ‖b‖ ^ 2 := sq_nonneg _
  have hc2 : 0 ≤ ‖c‖ ^ 2 := sq_nonneg _
  have hbc : 0 ≤ ‖b‖ * ‖c‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hd2c : 0 ≤ ‖d₂‖ * ‖c‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hd1b : 0 ≤ ‖d₁‖ * ‖b‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hd12 : 0 ≤ ‖d₁‖ * ‖d₂‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  revert i j
  refine fin3_forall₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp [saddleInvNumer]; simp only [norm_pow, norm_mul, norm_neg]; linarith)

private lemma norm_saddleSymbolOfEntries_le (d₁ d₂ c b : ℂ) (i j : Fin 3) :
    ‖saddleSymbolOfEntries d₁ d₂ c b i j‖ ≤ ‖d₁‖ + ‖d₂‖ + ‖c‖ + ‖b‖ := by
  have hd1 := norm_nonneg d₁; have hd2 := norm_nonneg d₂
  have hc := norm_nonneg c; have hb := norm_nonneg b
  revert i j
  refine fin3_forall₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [saddleSymbolOfEntries_zero_zero, saddleSymbolOfEntries_zero_one,
      saddleSymbolOfEntries_zero_two, saddleSymbolOfEntries_one_zero,
      saddleSymbolOfEntries_one_one, saddleSymbolOfEntries_one_two,
      saddleSymbolOfEntries_two_zero, saddleSymbolOfEntries_two_one,
      saddleSymbolOfEntries_two_two, norm_neg, norm_zero] <;> linarith

private noncomputable def galerkinMassAvg (h : ℝ) (θ : ℝ × ℝ) : ℝ :=
  ∑ α : Fin 2 × Fin 2,
    bilinearProlongSymbol2D (harmonicFreq θ α) ^ 2 * q1MassSymbol2D h (harmonicFreq θ α)

private noncomputable def galerkinStiffnessAvg (θ : ℝ × ℝ) : ℝ :=
  ∑ α : Fin 2 × Fin 2,
    bilinearProlongSymbol2D (harmonicFreq θ α) ^ 2 * q1StiffnessSymbol2D (harmonicFreq θ α)

private lemma galerkinCoarseSymbol_eq_saddleSymbolOfEntries (β h : ℝ) (θ : ℝ × ℝ) :
    galerkinCoarseSymbol β h θ =
      saddleSymbolOfEntries (2 * (β : ℂ) * (galerkinMassAvg h θ : ℂ))
        (galerkinMassAvg h θ : ℂ) (galerkinMassAvg h θ : ℂ)
        (galerkinStiffnessAvg θ : ℂ) := by
  rw [galerkinCoarseSymbol_eq_sum]
  refine Matrix.ext (fin3_forall₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    simp [Matrix.sum_apply, saddleSymbol_def, galerkinMassAvg, galerkinStiffnessAvg,
      Finset.mul_sum, mul_assoc, mul_left_comm]

private lemma bilinearProlongSymbol2D_bounds (θ : ℝ × ℝ) :
    0 ≤ bilinearProlongSymbol2D θ ∧ bilinearProlongSymbol2D θ ≤ 1 := by
  rw [bilinearProlongSymbol2D_def, bilinearProlongSymbol1D_def, bilinearProlongSymbol1D_def]
  have h10 := Real.neg_one_le_cos θ.1; have h11 := Real.cos_le_one θ.1
  have h20 := Real.neg_one_le_cos θ.2; have h21 := Real.cos_le_one θ.2
  exact ⟨by nlinarith, by nlinarith⟩

private lemma sum_bilinearProlongSymbol2D_sq_bounds (θ : ℝ × ℝ) :
    1 / 4 ≤ ∑ α : Fin 2 × Fin 2, bilinearProlongSymbol2D (harmonicFreq θ α) ^ 2 ∧
      ∑ α : Fin 2 × Fin 2, bilinearProlongSymbol2D (harmonicFreq θ α) ^ 2 ≤ 1 := by
  rw [sum_bilinearProlongSymbol2D_sq]
  have hcs : ∀ x : ℝ, 1 / 2 ≤ Real.cos x ^ 4 + Real.sin x ^ 4 ∧
      Real.cos x ^ 4 + Real.sin x ^ 4 ≤ 1 := fun x ↦ by
    have h1 := Real.cos_sq_add_sin_sq x
    constructor <;> nlinarith [sq_nonneg (Real.cos x ^ 2 - Real.sin x ^ 2),
      mul_nonneg (sq_nonneg (Real.cos x)) (sq_nonneg (Real.sin x)),
      sq_nonneg (Real.cos x ^ 2 + Real.sin x ^ 2 - 1)]
  obtain ⟨h1lo, h1hi⟩ := hcs (θ.1 / 2); obtain ⟨h2lo, h2hi⟩ := hcs (θ.2 / 2)
  exact ⟨by nlinarith, by nlinarith⟩

private lemma q1MassSymbol2D_bounds (h : ℝ) (θ : ℝ × ℝ) :
    h ^ 2 / 9 ≤ q1MassSymbol2D h θ ∧ q1MassSymbol2D h θ ≤ h ^ 2 := by
  rw [q1MassSymbol2D_eq_factored]
  have hc1_lo := Real.neg_one_le_cos θ.1; have hc1_hi := Real.cos_le_one θ.1
  have hc2_lo := Real.neg_one_le_cos θ.2; have hc2_hi := Real.cos_le_one θ.2
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  exact ⟨by nlinarith [show 1 ≤ (2 + Real.cos θ.1) * (2 + Real.cos θ.2) by nlinarith],
    by nlinarith [show (2 + Real.cos θ.1) * (2 + Real.cos θ.2) ≤ 9 by nlinarith]⟩

private lemma q1StiffnessSymbol2D_bounds (θ : ℝ × ℝ) :
    0 ≤ q1StiffnessSymbol2D θ ∧ q1StiffnessSymbol2D θ ≤ 16 / 3 := by
  refine ⟨q1StiffnessSymbol2D_nonneg θ, ?_⟩
  rw [q1StiffnessSymbol2D_def]
  have hc1_lo := Real.neg_one_le_cos θ.1; have hc1_hi := Real.cos_le_one θ.1
  have hc2_lo := Real.neg_one_le_cos θ.2; have hc2_hi := Real.cos_le_one θ.2
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + Real.cos θ.1) (by linarith : 0 ≤ 1 + Real.cos θ.2),
    mul_nonneg (by linarith : 0 ≤ 1 - Real.cos θ.1) (by linarith : 0 ≤ 1 - Real.cos θ.2)]

private lemma fdLaplacianSymbol2D_le_eight_div_sq (h : ℝ) (θ : ℝ × ℝ) :
    fdLaplacianSymbol2D h θ ≤ 8 / h ^ 2 := by
  rw [fdLaplacianSymbol2D_def]
  exact div_le_div_of_nonneg_right
    (by linarith [Real.neg_one_le_cos θ.1, Real.neg_one_le_cos θ.2]) (sq_nonneg h)

private lemma galerkinMassAvg_bounds (h : ℝ) (θ : ℝ × ℝ) :
    h ^ 2 / 36 ≤ galerkinMassAvg h θ ∧ galerkinMassAvg h θ ≤ h ^ 2 := by
  obtain ⟨hsum_lo, hsum_hi⟩ := sum_bilinearProlongSymbol2D_sq_bounds θ
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  constructor
  · calc h ^ 2 / 36 = (1 / 4) * (h ^ 2 / 9) := by ring
      _ ≤ (∑ α : Fin 2 × Fin 2, bilinearProlongSymbol2D (harmonicFreq θ α) ^ 2) * (h ^ 2 / 9) :=
        mul_le_mul_of_nonneg_right hsum_lo (by positivity)
      _ = ∑ α : Fin 2 × Fin 2, bilinearProlongSymbol2D (harmonicFreq θ α) ^ 2 * (h ^ 2 / 9) :=
        Finset.sum_mul _ _ _
      _ ≤ galerkinMassAvg h θ := Finset.sum_le_sum fun α _ ↦
        mul_le_mul_of_nonneg_left (q1MassSymbol2D_bounds h (harmonicFreq θ α)).1 (sq_nonneg _)
  · calc galerkinMassAvg h θ
        ≤ ∑ α : Fin 2 × Fin 2, bilinearProlongSymbol2D (harmonicFreq θ α) ^ 2 * h ^ 2 :=
        Finset.sum_le_sum fun α _ ↦
          mul_le_mul_of_nonneg_left (q1MassSymbol2D_bounds h (harmonicFreq θ α)).2 (sq_nonneg _)
      _ = (∑ α : Fin 2 × Fin 2, bilinearProlongSymbol2D (harmonicFreq θ α) ^ 2) * h ^ 2 :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * h ^ 2 := mul_le_mul_of_nonneg_right hsum_hi hh2
      _ = h ^ 2 := one_mul _

private lemma galerkinStiffnessAvg_bounds (θ : ℝ × ℝ) :
    0 ≤ galerkinStiffnessAvg θ ∧ galerkinStiffnessAvg θ ≤ 16 / 3 := by
  obtain ⟨_, hsum_hi⟩ := sum_bilinearProlongSymbol2D_sq_bounds θ
  refine ⟨Finset.sum_nonneg fun α _ ↦
    mul_nonneg (sq_nonneg _) (q1StiffnessSymbol2D_nonneg _), ?_⟩
  calc galerkinStiffnessAvg θ
      ≤ ∑ α : Fin 2 × Fin 2, bilinearProlongSymbol2D (harmonicFreq θ α) ^ 2 * (16 / 3) :=
      Finset.sum_le_sum fun α _ ↦
        mul_le_mul_of_nonneg_left (q1StiffnessSymbol2D_bounds (harmonicFreq θ α)).2 (sq_nonneg _)
    _ = (∑ α : Fin 2 × Fin 2, bilinearProlongSymbol2D (harmonicFreq θ α) ^ 2) * (16 / 3) :=
      (Finset.sum_mul _ _ _).symm
    _ ≤ 16 / 3 := by linarith

/-- **Universal nonsingularity of `galerkinCoarseSymbol`**: for every `0 < β`, `0 < h`, and
frequency pair `θ : ℝ × ℝ`, the $3 \times 3$ Galerkin coarse-grid symbol
`galerkinCoarseSymbol β h θ` is invertible. -/
theorem isUnit_galerkinCoarseSymbol {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (θ : ℝ × ℝ) :
    IsUnit (galerkinCoarseSymbol β h θ) := by
  rw [galerkinCoarseSymbol_eq_saddleSymbolOfEntries]
  have ha_pos : 0 < galerkinMassAvg h θ :=
    lt_of_lt_of_le (by positivity) (galerkinMassAvg_bounds h θ).1
  have hΔ_real : 0 < 2 * β * galerkinMassAvg h θ * galerkinStiffnessAvg θ ^ 2 +
      galerkinMassAvg h θ * galerkinMassAvg h θ ^ 2 := by positivity
  exact (isUnit_and_inv_saddleSymbolOfEntries (by exact_mod_cast hΔ_real.ne')).1

private lemma exists_norm_galerkinCoarseSymbol_inv_le {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) :
    ∃ B_G : ℝ, 0 ≤ B_G ∧
      ∀ (θ : ℝ × ℝ) (i j : Fin 3), ‖(galerkinCoarseSymbol β h θ)⁻¹ i j‖ ≤ B_G := by
  let M_num : ℝ := (16 / 3) ^ 2 + (16 / 3) * h ^ 2 + h ^ 2 * h ^ 2 + (h ^ 2) ^ 2 +
      (2 * β * h ^ 2) * (16 / 3) + (2 * β * h ^ 2) * h ^ 2
  let δ : ℝ := (h ^ 2 / 36) ^ 3
  have hδ : 0 < δ := by positivity
  refine ⟨M_num / δ, by positivity, fun θ i j ↦ ?_⟩
  obtain ⟨ha_lo, ha_hi⟩ := galerkinMassAvg_bounds h θ
  obtain ⟨hb_lo, hb_hi⟩ := galerkinStiffnessAvg_bounds θ
  have ha_pos : 0 < galerkinMassAvg h θ := lt_of_lt_of_le (by positivity) ha_lo
  let Δ_r : ℝ := 2 * β * galerkinMassAvg h θ * galerkinStiffnessAvg θ ^ 2 +
    galerkinMassAvg h θ * galerkinMassAvg h θ ^ 2
  have hδ_le : δ ≤ Δ_r := by
    have hcube := pow_le_pow_left₀ (by positivity) ha_lo 3
    dsimp only [δ, Δ_r]
    linarith [show 0 ≤ 2 * β * galerkinMassAvg h θ * galerkinStiffnessAvg θ ^ 2 by positivity,
      show galerkinMassAvg h θ * galerkinMassAvg h θ ^ 2 = galerkinMassAvg h θ ^ 3 by ring]
  have hΔ_pos : 0 < Δ_r := lt_of_lt_of_le hδ hδ_le
  have hΔc : (2 * (β : ℂ) * (galerkinMassAvg h θ : ℂ)) * (galerkinStiffnessAvg θ : ℂ) ^ 2 +
      (galerkinMassAvg h θ : ℂ) * (galerkinMassAvg h θ : ℂ) ^ 2 = (Δ_r : ℂ) := by
    dsimp only [Δ_r]; push_cast; ring
  have hinv := (isUnit_and_inv_saddleSymbolOfEntries
    (by rw [hΔc]; exact Complex.ofReal_ne_zero.mpr hΔ_pos.ne')).2
  rw [galerkinCoarseSymbol_eq_saddleSymbolOfEntries, hinv, hΔc, Matrix.smul_apply, smul_eq_mul,
    norm_mul, norm_inv, Complex.norm_of_nonneg hΔ_pos.le]
  have hna : ‖(galerkinMassAvg h θ : ℂ)‖ ≤ h ^ 2 := by rwa [Complex.norm_of_nonneg ha_pos.le]
  have hnb : ‖(galerkinStiffnessAvg θ : ℂ)‖ ≤ 16 / 3 := by rwa [Complex.norm_of_nonneg hb_lo]
  have hnd1 : ‖2 * (β : ℂ) * (galerkinMassAvg h θ : ℂ)‖ ≤ 2 * β * h ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg hβ.le,
      Complex.norm_of_nonneg ha_pos.le]
    exact mul_le_mul_of_nonneg_left ha_hi (by positivity)
  have hnum_le : ‖saddleInvNumer (2 * (β : ℂ) * (galerkinMassAvg h θ : ℂ))
      (galerkinMassAvg h θ : ℂ) (galerkinMassAvg h θ : ℂ)
      (galerkinStiffnessAvg θ : ℂ) i j‖ ≤ M_num :=
    (norm_saddleInvNumer_le _ _ _ _ i j).trans (by dsimp only [M_num]; gcongr)
  calc Δ_r⁻¹ * ‖saddleInvNumer (2 * (β : ℂ) * (galerkinMassAvg h θ : ℂ))
        (galerkinMassAvg h θ : ℂ) (galerkinMassAvg h θ : ℂ)
        (galerkinStiffnessAvg θ : ℂ) i j‖
      ≤ δ⁻¹ * M_num := mul_le_mul (inv_anti₀ hδ hδ_le) hnum_le (norm_nonneg _) (by positivity)
    _ = M_num / δ := by ring

private lemma matrixSpectralRadius_mul_le_comm {ι : Type*} [Fintype ι] [Nonempty ι]
    (A B : Matrix ι ι ℂ) : matrixSpectralRadius (A * B) ≤ matrixSpectralRadius (B * A) := by
  classical
  rw [matrixSpectralRadius_le_iff]
  intro μ hμ
  by_cases hμ0 : μ = 0
  · rw [hμ0, norm_zero]; exact matrixSpectralRadius_nonneg (B * A)
  · obtain ⟨v, hv, hABv⟩ := Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
    have hBv_ne : B *ᵥ v ≠ 0 := fun h0 ↦ by
      rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero] at hABv
      exact hv ((smul_eq_zero.mp hABv.symm).resolve_left hμ0)
    have hBA : (B * A) *ᵥ (B *ᵥ v) = μ • (B *ᵥ v) := by
      have h1 : (B * A) *ᵥ (B *ᵥ v) = B *ᵥ ((A * B) *ᵥ v) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h1, hABv, Matrix.mulVec_smul]
    exact norm_le_matrixSpectralRadius_of_eigenvalue hBv_ne hBA

private lemma matrixSpectralRadius_mul_comm {ι : Type*} [Fintype ι] [Nonempty ι]
    (A B : Matrix ι ι ℂ) : matrixSpectralRadius (A * B) = matrixSpectralRadius (B * A) :=
  le_antisymm (matrixSpectralRadius_mul_le_comm A B) (matrixSpectralRadius_mul_le_comm B A)

private lemma matrixSpectralRadius_le_card_mul_of_norm_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (M : Matrix ι ι ℂ) {B : ℝ} (hB : 0 ≤ B) (hM : ∀ i j, ‖M i j‖ ≤ B) :
    matrixSpectralRadius M ≤ (Fintype.card ι : ℝ) * B := by
  obtain ⟨μ, ⟨v, hv, hMv⟩, hnorm⟩ := (isGreatest_eigenvalue_norm_matrixSpectralRadius M).1
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i ↦ ‖v i‖) Finset.univ_nonempty
  have hvi₀_pos : 0 < ‖v i₀‖ := by
    by_contra hle; push Not at hle
    apply hv; ext i; exact norm_le_zero_iff.mp ((hi₀ i (Finset.mem_univ i)).trans hle)
  have hrow : ‖μ‖ * ‖v i₀‖ ≤ ((Fintype.card ι : ℝ) * B) * ‖v i₀‖ := by
    calc ‖μ‖ * ‖v i₀‖ = ‖(μ • v) i₀‖ := by rw [Pi.smul_apply, smul_eq_mul, norm_mul]
      _ = ‖∑ j : ι, M i₀ j * v j‖ := by rw [← hMv]; rfl
      _ ≤ ∑ j : ι, ‖M i₀ j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : ι, B * ‖v i₀‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]
        exact mul_le_mul (hM i₀ j) (hi₀ j (Finset.mem_univ j)) (norm_nonneg _) hB
      _ = ((Fintype.card ι : ℝ) * B) * ‖v i₀‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  rw [← hnorm]; exact le_of_mul_le_mul_right hrow hvi₀_pos

private def diag3 (x y z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j : Fin 3 ↦
    match i.1, j.1 with
    | 0, 0 => x
    | 1, 1 => y
    | 2, 2 => z
    | _, _ => 0

private lemma diag3_00 (x y z : ℂ) : diag3 x y z 0 0 = x := rfl
private lemma diag3_01 (x y z : ℂ) : diag3 x y z 0 1 = 0 := rfl
private lemma diag3_02 (x y z : ℂ) : diag3 x y z 0 2 = 0 := rfl
private lemma diag3_10 (x y z : ℂ) : diag3 x y z 1 0 = 0 := rfl
private lemma diag3_11 (x y z : ℂ) : diag3 x y z 1 1 = y := rfl
private lemma diag3_12 (x y z : ℂ) : diag3 x y z 1 2 = 0 := rfl
private lemma diag3_20 (x y z : ℂ) : diag3 x y z 2 0 = 0 := rfl
private lemma diag3_21 (x y z : ℂ) : diag3 x y z 2 1 = 0 := rfl
private lemma diag3_22 (x y z : ℂ) : diag3 x y z 2 2 = z := rfl

private lemma diag3_one : diag3 1 1 1 = 1 := by
  refine Matrix.ext (fin3_forall₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    simp [diag3_00, diag3_01, diag3_02, diag3_10, diag3_11, diag3_12, diag3_20, diag3_21,
      diag3_22]

private lemma diag3_mul (x₁ y₁ z₁ x₂ y₂ z₂ : ℂ) :
    diag3 x₁ y₁ z₁ * diag3 x₂ y₂ z₂ = diag3 (x₁ * x₂) (y₁ * y₂) (z₁ * z₂) := by
  refine Matrix.ext (fin3_forall₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_three]
     simp only [diag3_00, diag3_01, diag3_02, diag3_10, diag3_11, diag3_12, diag3_20,
       diag3_21, diag3_22]
     ring)

private noncomputable def scaledPrecondSymbol (α_B β h : ℝ) (ϑ : ℝ × ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  saddleSymbolOfEntries (2 * (β : ℂ) * (α_B : ℂ)) (α_B : ℂ)
    (q1MassSymbol2D h ϑ) (q1StiffnessSymbol2D ϑ)

private noncomputable def scaledSaddleSymbol (β h : ℝ) (ϑ : ℝ × ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  saddleSymbolOfEntries
    (2 * (β : ℂ) * (q1MassSymbol2D h ϑ : ℂ) * (fdLaplacianSymbol2D h ϑ : ℂ))
    ((q1MassSymbol2D h ϑ : ℂ) * (fdLaplacianSymbol2D h ϑ : ℂ))
    (q1MassSymbol2D h ϑ) (q1StiffnessSymbol2D ϑ)

private noncomputable def stiffnessBSRScaledError (α_B β h ω_B : ℝ) (ϑ : ℝ × ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  1 - (ω_B : ℂ) • ((scaledPrecondSymbol α_B β h ϑ)⁻¹ * scaledSaddleSymbol β h ϑ)

private lemma isUnit_and_inv_scaledPrecondSymbol {α_B β h : ℝ} (hαB : α_B ≠ 0) (hβ : 0 < β)
    (hh : h ≠ 0) (ϑ : ℝ × ℝ) :
    let Φ : ℂ := 2 * (β : ℂ) * (q1StiffnessSymbol2D ϑ : ℂ) ^ 2 + (q1MassSymbol2D h ϑ : ℂ) ^ 2
    IsUnit (scaledPrecondSymbol α_B β h ϑ) ∧
      (scaledPrecondSymbol α_B β h ϑ)⁻¹ =
        ((α_B : ℂ) * Φ)⁻¹ •
          saddleInvNumer (2 * (β : ℂ) * (α_B : ℂ)) (α_B : ℂ)
            (q1MassSymbol2D h ϑ) (q1StiffnessSymbol2D ϑ) := by
  have ha_pos : 0 < q1MassSymbol2D h ϑ := q1MassSymbol2D_pos hh ϑ
  have hΦ_real : 0 < 2 * β * q1StiffnessSymbol2D ϑ ^ 2 + q1MassSymbol2D h ϑ ^ 2 := by positivity
  have hΦc : 2 * (β : ℂ) * (q1StiffnessSymbol2D ϑ : ℂ) ^ 2 +
      (q1MassSymbol2D h ϑ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hΦ_real.ne'
  have hΔ_eq : (2 * (β : ℂ) * (α_B : ℂ)) * (q1StiffnessSymbol2D ϑ : ℂ) ^ 2 +
      (α_B : ℂ) * (q1MassSymbol2D h ϑ : ℂ) ^ 2 =
      (α_B : ℂ) * (2 * (β : ℂ) * (q1StiffnessSymbol2D ϑ : ℂ) ^ 2 +
        (q1MassSymbol2D h ϑ : ℂ) ^ 2) := by ring
  have hΔ : (2 * (β : ℂ) * (α_B : ℂ)) * (q1StiffnessSymbol2D ϑ : ℂ) ^ 2 +
      (α_B : ℂ) * (q1MassSymbol2D h ϑ : ℂ) ^ 2 ≠ 0 := by
    rw [hΔ_eq]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hαB) hΦc
  obtain ⟨hu, hinv⟩ := isUnit_and_inv_saddleSymbolOfEntries hΔ
  exact ⟨hu, by rw [scaledPrecondSymbol, hinv, hΔ_eq]⟩

private lemma diag3_mul_saddleSymbolOfEntries_mul_diag3 {u v : ℂ} (huv : u * v = 1)
    (d₁ d₂ c b : ℂ) :
    diag3 u u 1 * saddleSymbolOfEntries d₁ d₂ c b * diag3 1 1 v =
      saddleSymbolOfEntries (u * d₁) (u * d₂) c b := by
  refine Matrix.ext (fin3_forall₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) <;>
    (rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three,
       Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three]
     simp only [diag3_00, diag3_01, diag3_02, diag3_10, diag3_11, diag3_12, diag3_20,
       diag3_21, diag3_22, saddleSymbolOfEntries_zero_zero, saddleSymbolOfEntries_zero_one,
       saddleSymbolOfEntries_zero_two, saddleSymbolOfEntries_one_zero,
       saddleSymbolOfEntries_one_one, saddleSymbolOfEntries_one_two,
       saddleSymbolOfEntries_two_zero, saddleSymbolOfEntries_two_one,
       saddleSymbolOfEntries_two_two]
     ring_nf)
  · rw [mul_assoc, mul_comm c _, ← mul_assoc, huv, one_mul]
  · rw [mul_assoc, mul_comm b _, ← mul_assoc, huv, one_mul]

private lemma stiffnessBSRErrorSymbol_eq_conj_scaled {α_B β h : ℝ} (hαB : α_B ≠ 0) (hβ : 0 < β)
    (hh : h ≠ 0) (ω_B : ℝ) {ϑ : ℝ × ℝ} (hd : fdLaplacianSymbol2D h ϑ ≠ 0) :
    stiffnessBSRErrorSymbol α_B β h ω_B ϑ =
      diag3 1 1 (fdLaplacianSymbol2D h ϑ : ℂ)⁻¹ *
        stiffnessBSRScaledError α_B β h ω_B ϑ *
        diag3 1 1 (fdLaplacianSymbol2D h ϑ : ℂ) := by
  let dc : ℂ := fdLaplacianSymbol2D h ϑ
  have hdc : dc ≠ 0 := Complex.ofReal_ne_zero.mpr hd
  have hK := isUnit_stiffnessBSRPrecondSymbol hαB hβ hh hd
  have hKsc := (isUnit_and_inv_scaledPrecondSymbol hαB hβ hh ϑ).1
  have hKsc_mul_inv : scaledPrecondSymbol α_B β h ϑ * (scaledPrecondSymbol α_B β h ϑ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hKsc)
  have hD_mul : diag3 1 1 dc * diag3 1 1 dc⁻¹ = 1 := by
    rw [diag3_mul, mul_one, mul_inv_cancel₀ hdc, diag3_one]
  have hD_inv_mul : diag3 1 1 dc⁻¹ * diag3 1 1 dc = 1 := by
    rw [diag3_mul, mul_one, inv_mul_cancel₀ hdc, diag3_one]
  have hKf : stiffnessBSRPrecondSymbol α_B β h ϑ =
      diag3 dc⁻¹ dc⁻¹ 1 * scaledPrecondSymbol α_B β h ϑ * diag3 1 1 dc := by
    rw [scaledPrecondSymbol, diag3_mul_saddleSymbolOfEntries_mul_diag3 (inv_mul_cancel₀ hdc),
      stiffnessBSRPrecondSymbol_def, fdLaplacianInvSymbol2D_def, Complex.ofReal_inv]
    congr 1 <;> [dsimp [dc]; dsimp [dc]] <;> ring
  have hL : saddleSymbol β h ϑ =
      diag3 dc⁻¹ dc⁻¹ 1 * scaledSaddleSymbol β h ϑ * diag3 1 1 dc := by
    rw [scaledSaddleSymbol, diag3_mul_saddleSymbolOfEntries_mul_diag3 (inv_mul_cancel₀ hdc),
      saddleSymbol_def]
    congr 1
    · change _ = dc⁻¹ * (2 * (β : ℂ) * (q1MassSymbol2D h ϑ : ℂ) * dc)
      rw [mul_comm (2 * (β : ℂ) * (q1MassSymbol2D h ϑ : ℂ)) dc, ← mul_assoc,
        inv_mul_cancel₀ hdc, one_mul]
    · change _ = dc⁻¹ * ((q1MassSymbol2D h ϑ : ℂ) * dc)
      rw [mul_comm (q1MassSymbol2D h ϑ : ℂ) dc, ← mul_assoc, inv_mul_cancel₀ hdc, one_mul]
  have hmul : stiffnessBSRPrecondSymbol α_B β h ϑ *
      (diag3 1 1 dc⁻¹ * ((scaledPrecondSymbol α_B β h ϑ)⁻¹ * scaledSaddleSymbol β h ϑ) *
        diag3 1 1 dc) = saddleSymbol β h ϑ :=
    calc stiffnessBSRPrecondSymbol α_B β h ϑ *
          (diag3 1 1 dc⁻¹ * ((scaledPrecondSymbol α_B β h ϑ)⁻¹ * scaledSaddleSymbol β h ϑ) *
            diag3 1 1 dc)
        = diag3 dc⁻¹ dc⁻¹ 1 * (scaledPrecondSymbol α_B β h ϑ *
            ((diag3 1 1 dc * diag3 1 1 dc⁻¹) * (scaledPrecondSymbol α_B β h ϑ)⁻¹) *
            scaledSaddleSymbol β h ϑ) * diag3 1 1 dc := by
          rw [hKf]; simp only [Matrix.mul_assoc]
      _ = diag3 dc⁻¹ dc⁻¹ 1 * scaledSaddleSymbol β h ϑ * diag3 1 1 dc := by
          rw [hD_mul, Matrix.one_mul, hKsc_mul_inv, Matrix.one_mul]
      _ = saddleSymbol β h ϑ := hL.symm
  have hKinvL : (stiffnessBSRPrecondSymbol α_B β h ϑ)⁻¹ * saddleSymbol β h ϑ =
      diag3 1 1 dc⁻¹ * ((scaledPrecondSymbol α_B β h ϑ)⁻¹ * scaledSaddleSymbol β h ϑ) *
        diag3 1 1 dc := by
    rw [← hmul, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hK), Matrix.one_mul]
  rw [stiffnessBSRErrorSymbol_def, hKinvL, stiffnessBSRScaledError, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, hD_inv_mul, Matrix.mul_smul, Matrix.smul_mul]

private lemma stiffnessBSRScaledError_col_two {α_B β h : ℝ} (hαB : α_B ≠ 0) (hβ : 0 < β)
    (hh : h ≠ 0) (ω_B : ℝ) (ϑ : ℝ × ℝ) :
    stiffnessBSRScaledError α_B β h ω_B ϑ 0 2 = 0 ∧
      stiffnessBSRScaledError α_B β h ω_B ϑ 1 2 = 0 := by
  have hKsc := (isUnit_and_inv_scaledPrecondSymbol hαB hβ hh ϑ).1
  have hinvK : (scaledPrecondSymbol α_B β h ϑ)⁻¹ * scaledPrecondSymbol α_B β h ϑ = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hKsc)
  have hcol : ∀ r : Fin 3,
      scaledSaddleSymbol β h ϑ r 2 = scaledPrecondSymbol α_B β h ϑ r 2 := fun r ↦ by
    fin_cases r <;> simp [scaledSaddleSymbol, scaledPrecondSymbol]
  have hprod : ∀ i : Fin 3,
      ((scaledPrecondSymbol α_B β h ϑ)⁻¹ * scaledSaddleSymbol β h ϑ) i 2 =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) i 2 := fun i ↦ by
    calc ((scaledPrecondSymbol α_B β h ϑ)⁻¹ * scaledSaddleSymbol β h ϑ) i 2
        = ∑ r : Fin 3, (scaledPrecondSymbol α_B β h ϑ)⁻¹ i r *
            scaledPrecondSymbol α_B β h ϑ r 2 := by
          rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun r _ ↦ by rw [hcol r]
      _ = ((scaledPrecondSymbol α_B β h ϑ)⁻¹ * scaledPrecondSymbol α_B β h ϑ) i 2 := by
          rw [Matrix.mul_apply]
      _ = (1 : Matrix (Fin 3) (Fin 3) ℂ) i 2 := by rw [hinvK]
  constructor
  · rw [stiffnessBSRScaledError, Matrix.sub_apply, Matrix.smul_apply, hprod 0, one_fin3_eq]
    dsimp; ring
  · rw [stiffnessBSRScaledError, Matrix.sub_apply, Matrix.smul_apply, hprod 1, one_fin3_eq]
    dsimp; ring

private lemma exists_norm_stiffnessBSRScaledError_le {α_B β h : ℝ} (hαB : α_B ≠ 0)
    (hβ : 0 < β) (hh : 0 < h) (ω_B : ℝ) :
    ∃ M_S : ℝ, 0 ≤ M_S ∧
      ∀ (ϑ : ℝ × ℝ) (i j : Fin 3), ‖stiffnessBSRScaledError α_B β h ω_B ϑ i j‖ ≤ M_S := by
  have hα_pos : 0 < |α_B| := abs_pos.mpr hαB
  let Φ₀ : ℝ := (h ^ 2 / 9) ^ 2
  have hΦ₀ : 0 < Φ₀ := by positivity
  let M_Knum : ℝ := (16 / 3) ^ 2 + (16 / 3) * h ^ 2 + |α_B| * h ^ 2 + (h ^ 2) ^ 2 +
    (2 * β * |α_B|) * (16 / 3) + (2 * β * |α_B|) * |α_B|
  let B_K : ℝ := M_Knum / (|α_B| * Φ₀)
  have hBK : 0 ≤ B_K := by positivity
  let M_Ls : ℝ := 2 * β * h ^ 2 * (8 / h ^ 2) + h ^ 2 * (8 / h ^ 2) + h ^ 2 + 16 / 3
  refine ⟨1 + |ω_B| * (3 * B_K * M_Ls), by positivity, fun ϑ i j ↦ ?_⟩
  obtain ⟨ha_lo, ha_hi⟩ := q1MassSymbol2D_bounds h ϑ
  obtain ⟨hb_lo, hb_hi⟩ := q1StiffnessSymbol2D_bounds ϑ
  have hd_lo := fdLaplacianSymbol2D_nonneg h ϑ
  have hd_hi := fdLaplacianSymbol2D_le_eight_div_sq h ϑ
  have ha_pos : 0 < q1MassSymbol2D h ϑ := lt_of_lt_of_le (by positivity) ha_lo
  have hna : ‖(q1MassSymbol2D h ϑ : ℂ)‖ ≤ h ^ 2 := by rwa [Complex.norm_of_nonneg ha_pos.le]
  have hnb : ‖(q1StiffnessSymbol2D ϑ : ℂ)‖ ≤ 16 / 3 := by rwa [Complex.norm_of_nonneg hb_lo]
  have hnd : ‖(fdLaplacianSymbol2D h ϑ : ℂ)‖ ≤ 8 / h ^ 2 := by rwa [Complex.norm_of_nonneg hd_lo]
  have hnα : ‖(α_B : ℂ)‖ = |α_B| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hnβ : ‖(β : ℂ)‖ = β := Complex.norm_of_nonneg hβ.le
  have hnd1K : ‖2 * (β : ℂ) * (α_B : ℂ)‖ = 2 * β * |α_B| := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, hnβ, hnα]
  let Φ_r : ℝ := 2 * β * q1StiffnessSymbol2D ϑ ^ 2 + q1MassSymbol2D h ϑ ^ 2
  have hΦ_le : Φ₀ ≤ Φ_r := by
    have hsq := pow_le_pow_left₀ (by positivity) ha_lo 2
    dsimp only [Φ₀, Φ_r]; linarith [show 0 ≤ 2 * β * q1StiffnessSymbol2D ϑ ^ 2 by positivity]
  have hΦ_pos : 0 < Φ_r := lt_of_lt_of_le hΦ₀ hΦ_le
  have hKinv_le : ∀ r : Fin 3, ‖(scaledPrecondSymbol α_B β h ϑ)⁻¹ i r‖ ≤ B_K := fun r ↦ by
    rw [(isUnit_and_inv_scaledPrecondSymbol hαB hβ hh.ne' ϑ).2, Matrix.smul_apply, smul_eq_mul,
      norm_mul, norm_inv, norm_mul, hnα]
    have hc : 2 * (β : ℂ) * (q1StiffnessSymbol2D ϑ : ℂ) ^ 2 +
        (q1MassSymbol2D h ϑ : ℂ) ^ 2 = (Φ_r : ℂ) := by dsimp only [Φ_r]; push_cast; ring
    rw [hc, Complex.norm_of_nonneg hΦ_pos.le]
    have hnum : ‖saddleInvNumer (2 * (β : ℂ) * (α_B : ℂ)) (α_B : ℂ)
        (q1MassSymbol2D h ϑ) (q1StiffnessSymbol2D ϑ) i r‖ ≤ M_Knum :=
      (norm_saddleInvNumer_le _ _ _ _ i r).trans
        (by dsimp only [M_Knum]; rw [hnd1K, hnα]; gcongr)
    calc (|α_B| * Φ_r)⁻¹ * ‖saddleInvNumer (2 * (β : ℂ) * (α_B : ℂ)) (α_B : ℂ)
          (q1MassSymbol2D h ϑ) (q1StiffnessSymbol2D ϑ) i r‖
        ≤ (|α_B| * Φ₀)⁻¹ * M_Knum :=
          mul_le_mul (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hΦ_le hα_pos.le))
            hnum (norm_nonneg _) (by positivity)
      _ = B_K := by dsimp only [B_K]; ring
  have hLs_le : ∀ r : Fin 3, ‖scaledSaddleSymbol β h ϑ r j‖ ≤ M_Ls := fun r ↦
    (norm_saddleSymbolOfEntries_le _ _ _ _ r j).trans
      (by dsimp only [M_Ls]; simp only [norm_mul, Complex.norm_ofNat, hnβ]; gcongr)
  have hprod_le : ‖((scaledPrecondSymbol α_B β h ϑ)⁻¹ * scaledSaddleSymbol β h ϑ) i j‖ ≤
      3 * B_K * M_Ls := by
    rw [Matrix.mul_apply]
    calc ‖∑ r : Fin 3, (scaledPrecondSymbol α_B β h ϑ)⁻¹ i r * scaledSaddleSymbol β h ϑ r j‖
        ≤ ∑ r : Fin 3, ‖(scaledPrecondSymbol α_B β h ϑ)⁻¹ i r * scaledSaddleSymbol β h ϑ r j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ : Fin 3, B_K * M_Ls := Finset.sum_le_sum fun r _ ↦ by
          rw [norm_mul]; exact mul_le_mul (hKinv_le r) (hLs_le r) (norm_nonneg _) hBK
      _ = 3 * B_K * M_Ls := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hone : ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) i j‖ ≤ 1 := by
    rw [Matrix.one_apply]; split_ifs <;> simp
  calc ‖stiffnessBSRScaledError α_B β h ω_B ϑ i j‖
      ≤ ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) i j‖ +
          ‖(ω_B : ℂ) * ((scaledPrecondSymbol α_B β h ϑ)⁻¹ *
            scaledSaddleSymbol β h ϑ) i j‖ := norm_sub_le _ _
    _ = ‖(1 : Matrix (Fin 3) (Fin 3) ℂ) i j‖ +
          |ω_B| * ‖((scaledPrecondSymbol α_B β h ϑ)⁻¹ *
            scaledSaddleSymbol β h ϑ) i j‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ 1 + |ω_B| * (3 * B_K * M_Ls) :=
        add_le_add hone (mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _))

private lemma pow_col_two_and_norm_le {M : Matrix (Fin 3) (Fin 3) ℂ} {M_S : ℝ} (hMS : 0 ≤ M_S)
    (h02 : M 0 2 = 0) (h12 : M 1 2 = 0) (hnorm : ∀ i j, ‖M i j‖ ≤ M_S) (ν : ℕ) :
    (M ^ ν) 0 2 = 0 ∧ (M ^ ν) 1 2 = 0 ∧
      ∀ i j : Fin 3, ‖(M ^ ν) i j‖ ≤ (1 + 3 * M_S) ^ ν := by
  induction ν with
  | zero =>
    refine ⟨by simp [Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 2)],
      by simp [Matrix.one_apply_ne (by decide : (1 : Fin 3) ≠ 2)], fun i j ↦ ?_⟩
    rw [pow_zero, pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ ν ih =>
    obtain ⟨ih02, ih12, ihnorm⟩ := ih
    rw [pow_succ]
    refine ⟨?_, ?_, fun i j ↦ ?_⟩
    · rw [Matrix.mul_apply, Fin.sum_univ_three, ih02, h02, h12]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_three, ih12, h02, h12]; ring
    · rw [Matrix.mul_apply, Fin.sum_univ_three, pow_succ]
      calc ‖(M ^ ν) i 0 * M 0 j + (M ^ ν) i 1 * M 1 j + (M ^ ν) i 2 * M 2 j‖
          ≤ ‖(M ^ ν) i 0 * M 0 j + (M ^ ν) i 1 * M 1 j‖ + ‖(M ^ ν) i 2 * M 2 j‖ := norm_add_le _ _
        _ ≤ ‖(M ^ ν) i 0 * M 0 j‖ + ‖(M ^ ν) i 1 * M 1 j‖ + ‖(M ^ ν) i 2 * M 2 j‖ := by
            linarith [norm_add_le ((M ^ ν) i 0 * M 0 j) ((M ^ ν) i 1 * M 1 j)]
        _ ≤ (1 + 3 * M_S) ^ ν * M_S + (1 + 3 * M_S) ^ ν * M_S + (1 + 3 * M_S) ^ ν * M_S := by
            simp only [norm_mul]
            gcongr <;> [exact ihnorm _ _; exact hnorm _ _; exact ihnorm _ _; exact hnorm _ _;
              exact ihnorm _ _; exact hnorm _ _]
        _ ≤ (1 + 3 * M_S) ^ ν * (1 + 3 * M_S) := by
            nlinarith [show 0 ≤ (1 + 3 * M_S) ^ ν by positivity]

private lemma conj_diag3_pow {d : ℂ} (hd : d ≠ 0) (A : Matrix (Fin 3) (Fin 3) ℂ) (ν : ℕ) :
    (diag3 1 1 d⁻¹ * A * diag3 1 1 d) ^ ν = diag3 1 1 d⁻¹ * (A ^ ν) * diag3 1 1 d := by
  induction ν with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.mul_one, diag3_mul, mul_one, inv_mul_cancel₀ hd, diag3_one]
  | succ ν ih =>
    rw [pow_succ, ih, pow_succ]
    have hmid : diag3 1 1 d * diag3 1 1 d⁻¹ = 1 := by
      rw [diag3_mul, mul_one, mul_inv_cancel₀ hd, diag3_one]
    calc (diag3 1 1 d⁻¹ * A ^ ν * diag3 1 1 d) * (diag3 1 1 d⁻¹ * A * diag3 1 1 d)
        = diag3 1 1 d⁻¹ * A ^ ν * (diag3 1 1 d * diag3 1 1 d⁻¹) * A * diag3 1 1 d := by
          simp only [Matrix.mul_assoc]
      _ = diag3 1 1 d⁻¹ * (A ^ ν * A) * diag3 1 1 d := by
          rw [hmid, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma diag3_mul_mat_mul_diag3_00 (x : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) (y : ℂ) :
    (diag3 1 1 x * A * diag3 1 1 y) 0 0 = A 0 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three]
  simp [diag3_00, diag3_01, diag3_02, diag3_10, diag3_20]

private lemma diag3_mul_mat_mul_diag3_01 (x : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) (y : ℂ) :
    (diag3 1 1 x * A * diag3 1 1 y) 0 1 = A 0 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three]
  simp [diag3_00, diag3_01, diag3_02, diag3_11, diag3_21]

private lemma diag3_mul_mat_mul_diag3_02 (x : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) (y : ℂ) :
    (diag3 1 1 x * A * diag3 1 1 y) 0 2 = A 0 2 * y := by
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three]
  simp [diag3_00, diag3_01, diag3_02, diag3_12, diag3_22]

private lemma diag3_mul_mat_mul_diag3_10 (x : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) (y : ℂ) :
    (diag3 1 1 x * A * diag3 1 1 y) 1 0 = A 1 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three]
  simp [diag3_00, diag3_10, diag3_11, diag3_12, diag3_20]

private lemma diag3_mul_mat_mul_diag3_11 (x : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) (y : ℂ) :
    (diag3 1 1 x * A * diag3 1 1 y) 1 1 = A 1 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three]
  simp [diag3_01, diag3_10, diag3_11, diag3_12, diag3_21]

private lemma diag3_mul_mat_mul_diag3_12 (x : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) (y : ℂ) :
    (diag3 1 1 x * A * diag3 1 1 y) 1 2 = A 1 2 * y := by
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three]
  simp [diag3_02, diag3_10, diag3_11, diag3_12, diag3_22]

private lemma diag3_mul_mat_mul_diag3_20 (x : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) (y : ℂ) :
    (diag3 1 1 x * A * diag3 1 1 y) 2 0 = x * A 2 0 := by
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three]
  simp [diag3_00, diag3_10, diag3_20, diag3_21, diag3_22]

private lemma diag3_mul_mat_mul_diag3_21 (x : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) (y : ℂ) :
    (diag3 1 1 x * A * diag3 1 1 y) 2 1 = x * A 2 1 := by
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three]
  simp [diag3_01, diag3_11, diag3_20, diag3_21, diag3_22]

private lemma diag3_mul_mat_mul_diag3_22 (x : ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) (y : ℂ) :
    (diag3 1 1 x * A * diag3 1 1 y) 2 2 = x * A 2 2 * y := by
  rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_three]
  simp [diag3_02, diag3_12, diag3_20, diag3_21, diag3_22]

private lemma norm_conj_diag3_le {d : ℝ} (hd : 0 < d) {A : Matrix (Fin 3) (Fin 3) ℂ} {B : ℝ}
    (hB : 0 ≤ B) (h02 : A 0 2 = 0) (h12 : A 1 2 = 0) (hA : ∀ i j, ‖A i j‖ ≤ B) (k j : Fin 3) :
    ‖(diag3 1 1 (d : ℂ)⁻¹ * A * diag3 1 1 (d : ℂ)) k j‖ ≤ (1 + d⁻¹) * B := by
  have hdc : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have hd_inv_nn : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
  have hleB : B ≤ (1 + d⁻¹) * B := by nlinarith
  have hle_dinvB : d⁻¹ * B ≤ (1 + d⁻¹) * B := by nlinarith
  revert k j
  refine fin3_forall₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [diag3_mul_mat_mul_diag3_00]; exact (hA 0 0).trans hleB
  · rw [diag3_mul_mat_mul_diag3_01]; exact (hA 0 1).trans hleB
  · rw [diag3_mul_mat_mul_diag3_02, h02, zero_mul, norm_zero]; positivity
  · rw [diag3_mul_mat_mul_diag3_10]; exact (hA 1 0).trans hleB
  · rw [diag3_mul_mat_mul_diag3_11]; exact (hA 1 1).trans hleB
  · rw [diag3_mul_mat_mul_diag3_12, h12, zero_mul, norm_zero]; positivity
  · rw [diag3_mul_mat_mul_diag3_20, norm_mul, norm_inv, Complex.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left (hA 2 0) hd_inv_nn).trans hle_dinvB
  · rw [diag3_mul_mat_mul_diag3_21, norm_mul, norm_inv, Complex.norm_of_nonneg hd.le]
    exact (mul_le_mul_of_nonneg_left (hA 2 1) hd_inv_nn).trans hle_dinvB
  · rw [diag3_mul_mat_mul_diag3_22]
    have hcancel : (d : ℂ)⁻¹ * A 2 2 * (d : ℂ) = A 2 2 := by
      rw [mul_assoc, mul_comm (A 2 2) (d : ℂ), ← mul_assoc, inv_mul_cancel₀ hdc, one_mul]
    rw [hcancel]; exact (hA 2 2).trans hleB

private lemma exists_norm_stiffnessBSRErrorSymbol_pow_le {α_B β h : ℝ} (hαB : α_B ≠ 0)
    (hβ : 0 < β) (hh : 0 < h) (ω_B : ℝ) (ν : ℕ) :
    ∃ B_ν : ℝ, 0 ≤ B_ν ∧ ∀ ϑ : ℝ × ℝ, 0 < fdLaplacianSymbol2D h ϑ →
      ∀ k j : Fin 3,
        ‖(stiffnessBSRErrorSymbol α_B β h ω_B ϑ ^ ν) k j‖ ≤
          (1 + (fdLaplacianSymbol2D h ϑ)⁻¹) * B_ν := by
  obtain ⟨M_S, hMS, hnormS⟩ := exists_norm_stiffnessBSRScaledError_le hαB hβ hh ω_B
  refine ⟨(1 + 3 * M_S) ^ ν, by positivity, fun ϑ hd k j ↦ ?_⟩
  obtain ⟨h02, h12⟩ := stiffnessBSRScaledError_col_two hαB hβ hh.ne' ω_B ϑ
  obtain ⟨hp02, hp12, hpnorm⟩ := pow_col_two_and_norm_le hMS h02 h12 (hnormS ϑ) ν
  rw [stiffnessBSRErrorSymbol_eq_conj_scaled hαB hβ hh.ne' ω_B hd.ne',
    conj_diag3_pow (Complex.ofReal_ne_zero.mpr hd.ne')]
  exact norm_conj_diag3_le hd (by positivity) hp02 hp12 hpnorm k j

private lemma norm_saddleSymbol_le {β h : ℝ} (hβ : 0 < β) (ϑ : ℝ × ℝ) (i j : Fin 3) :
    ‖saddleSymbol β h ϑ i j‖ ≤ 2 * β * h ^ 2 + h ^ 2 + h ^ 2 + 16 / 3 := by
  obtain ⟨ha_lo, ha_hi⟩ := q1MassSymbol2D_bounds h ϑ
  obtain ⟨hb_lo, hb_hi⟩ := q1StiffnessSymbol2D_bounds ϑ
  have ha_nn : 0 ≤ q1MassSymbol2D h ϑ := le_trans (by positivity) ha_lo
  have hna : ‖(q1MassSymbol2D h ϑ : ℂ)‖ ≤ h ^ 2 := by rwa [Complex.norm_of_nonneg ha_nn]
  have hnb : ‖(q1StiffnessSymbol2D ϑ : ℂ)‖ ≤ 16 / 3 := by rwa [Complex.norm_of_nonneg hb_lo]
  rw [saddleSymbol_def]
  refine (norm_saddleSymbolOfEntries_le _ _ _ _ i j).trans ?_
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_of_nonneg hβ.le]
  gcongr

private lemma bilinearProlongSymbol2D_harmonicFreq_le_fdLaplacian {h : ℝ} (hh : 0 < h)
    (θ : ℝ × ℝ) {δ : Fin 2 × Fin 2} (hδ : δ ≠ (0, 0)) :
    bilinearProlongSymbol2D (harmonicFreq θ δ) ≤ (h ^ 2 / 4) * fdLaplacianSymbol2D h θ := by
  have hrhs : (h ^ 2 / 4) * fdLaplacianSymbol2D h θ =
      (1 - Real.cos θ.1) / 2 + (1 - Real.cos θ.2) / 2 := by
    rw [fdLaplacianSymbol2D_def]; field_simp [hh.ne']; ring
  rw [hrhs, bilinearProlongSymbol2D_def, bilinearProlongSymbol1D_def, bilinearProlongSymbol1D_def]
  have hc1_lo := Real.neg_one_le_cos θ.1; have hc1_hi := Real.cos_le_one θ.1
  have hc2_lo := Real.neg_one_le_cos θ.2; have hc2_hi := Real.cos_le_one θ.2
  rcases δ with ⟨a, b⟩; fin_cases a <;> fin_cases b
  · exact absurd rfl hδ
  · simp only [harmonicFreq_def, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero,
      Real.cos_add_pi]; nlinarith
  · simp only [harmonicFreq_def, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, add_zero,
      Real.cos_add_pi]; nlinarith
  · simp only [harmonicFreq_def, Nat.cast_one, one_mul, Real.cos_add_pi]; nlinarith

private lemma fdLaplacianSymbol2D_inv_le_of_mem_highFreqDomain {h : ℝ} (hh : 0 < h)
    {ϑ : ℝ × ℝ} (hϑ : ϑ ∈ highFreqDomain) :
    (fdLaplacianSymbol2D h ϑ)⁻¹ ≤ h ^ 2 / 2 := by
  have himg : (Real.cos ϑ.1, Real.cos ϑ.2) ∈
      (fun p : ℝ × ℝ ↦ (Real.cos p.1, Real.cos p.2)) '' highFreqDomain := ⟨ϑ, hϑ, rfl⟩
  rw [cosPair_image_highFreqDomain] at himg
  obtain ⟨⟨_, hc1_hi⟩, ⟨_, hc2_hi⟩, hsign⟩ := himg
  have hnum : 2 ≤ 4 - 2 * Real.cos ϑ.1 - 2 * Real.cos ϑ.2 := by
    rcases hsign with h1 | h2 <;> linarith
  have hge : 2 / h ^ 2 ≤ fdLaplacianSymbol2D h ϑ := by
    rw [fdLaplacianSymbol2D_def]; exact div_le_div_of_nonneg_right hnum (sq_nonneg h)
  calc (fdLaplacianSymbol2D h ϑ)⁻¹ ≤ (2 / h ^ 2)⁻¹ := inv_anti₀ (by positivity) hge
    _ = h ^ 2 / 2 := inv_div _ _

private lemma twoGridCoarseCorrectionSymbol_entry_apply (β h : ℝ) (θ : ℝ × ℝ)
    (α γ : Fin 2 × Fin 2) (i k : Fin 3) :
    twoGridCoarseCorrectionSymbol β h θ (α, i) (γ, k) =
      (if α = γ ∧ i = k then 1 else 0) -
        ((bilinearProlongSymbol2D (harmonicFreq θ α) *
            bilinearProlongSymbol2D (harmonicFreq θ γ) : ℝ) : ℂ) *
          ((galerkinCoarseSymbol β h θ)⁻¹ * saddleSymbol β h (harmonicFreq θ γ)) i k := by
  have hRL : ∀ s : Fin 3,
      (controlRestrictSymbol θ * saddleFourHarmonicSymbol β h θ) s (γ, k) =
        (bilinearProlongSymbol2D (harmonicFreq θ γ) : ℂ) *
          saddleSymbol β h (harmonicFreq θ γ) s k := fun s ↦ by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single γ]
    · rw [Finset.sum_eq_single s]
      · simp [controlRestrictSymbol_apply, saddleFourHarmonicSymbol_def, fourHarmonicBlockDiag_def]
      · intro r _ hrs; simp [controlRestrictSymbol_apply, hrs.symm]
      · simp
    · intro δ _ hδγ
      exact Finset.sum_eq_zero fun r _ ↦ by
        simp [saddleFourHarmonicSymbol_def, fourHarmonicBlockDiag_def, hδγ]
    · simp
  have hinvRL : ∀ r : Fin 3,
      ((galerkinCoarseSymbol β h θ)⁻¹ *
        (controlRestrictSymbol θ * saddleFourHarmonicSymbol β h θ)) r (γ, k) =
        (bilinearProlongSymbol2D (harmonicFreq θ γ) : ℂ) *
          ((galerkinCoarseSymbol β h θ)⁻¹ * saddleSymbol β h (harmonicFreq θ γ)) r k := fun r ↦ by
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hRL s]; ring
  have hprod : (controlProlongSymbol θ * (galerkinCoarseSymbol β h θ)⁻¹ *
      controlRestrictSymbol θ * saddleFourHarmonicSymbol β h θ) (α, i) (γ, k) =
      ((bilinearProlongSymbol2D (harmonicFreq θ α) *
          bilinearProlongSymbol2D (harmonicFreq θ γ) : ℝ) : ℂ) *
        ((galerkinCoarseSymbol β h θ)⁻¹ * saddleSymbol β h (harmonicFreq θ γ)) i k := by
    have hassoc : controlProlongSymbol θ * (galerkinCoarseSymbol β h θ)⁻¹ *
        controlRestrictSymbol θ * saddleFourHarmonicSymbol β h θ =
        controlProlongSymbol θ * ((galerkinCoarseSymbol β h θ)⁻¹ *
          (controlRestrictSymbol θ * saddleFourHarmonicSymbol β h θ)) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hinvRL i, controlProlongSymbol_def, Matrix.of_apply]
      dsimp only; simp only [↓reduceIte]; push_cast; ring
    · intro r _ hri; simp [controlProlongSymbol_def, hri.symm]
    · simp
  rw [twoGridCoarseCorrectionSymbol_def, Matrix.sub_apply, hprod, Matrix.one_apply]
  simp only [Prod.mk.injEq]

private lemma twoGridCoarseCorrectionSymbol_zero_zero_block_eq_sum_erase {β h : ℝ} (hβ : 0 < β)
    (hh : 0 < h) (θ : ℝ × ℝ) (i k : Fin 3) :
    twoGridCoarseCorrectionSymbol β h θ ((0, 0), i) ((0, 0), k) =
      ∑ δ ∈ Finset.univ.erase (0, 0),
        ((bilinearProlongSymbol2D (harmonicFreq θ δ) ^ 2 : ℝ) : ℂ) *
          ((galerkinCoarseSymbol β h θ)⁻¹ * saddleSymbol β h (harmonicFreq θ δ)) i k := by
  have hGsum : (galerkinCoarseSymbol β h θ)⁻¹ *
      (∑ δ : Fin 2 × Fin 2,
        ((bilinearProlongSymbol2D (harmonicFreq θ δ) ^ 2 : ℝ) : ℂ) •
          saddleSymbol β h (harmonicFreq θ δ)) = 1 := by
    rw [← galerkinCoarseSymbol_eq_sum]
    exact Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_galerkinCoarseSymbol hβ hh θ))
  have hone : (1 : Matrix (Fin 3) (Fin 3) ℂ) i k =
      ∑ δ : Fin 2 × Fin 2,
        ((bilinearProlongSymbol2D (harmonicFreq θ δ) ^ 2 : ℝ) : ℂ) *
          ((galerkinCoarseSymbol β h θ)⁻¹ * saddleSymbol β h (harmonicFreq θ δ)) i k := by
    have h1 := congrFun (congrFun hGsum.symm i) k
    rw [Matrix.mul_sum] at h1
    simpa only [Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul] using h1
  have hif : (if ((0, 0) : Fin 2 × Fin 2) = (0, 0) ∧ i = k then (1 : ℂ) else 0) =
      (1 : Matrix (Fin 3) (Fin 3) ℂ) i k := by rw [Matrix.one_apply]; simp
  rw [twoGridCoarseCorrectionSymbol_entry_apply, hif, hone,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ ((0, 0) : Fin 2 × Fin 2)), sq]
  push_cast; ring

private lemma exists_norm_twoGridCoarseCorrection_mul_pow_le {α_B β h : ℝ} (hαB : α_B ≠ 0)
    (hβ : 0 < β) (hh : 0 < h) (ω_B : ℝ) (ν : ℕ) :
    ∃ M_B : ℝ, 0 ≤ M_B ∧ ∀ θ ∈ lowFreqDomain, θ ≠ (0, 0) →
      ∀ (α γ : Fin 2 × Fin 2) (i j : Fin 3),
        ‖(twoGridCoarseCorrectionSymbol β h θ *
            stiffnessBSRFourHarmonicErrorSymbol α_B β h ω_B θ ^ ν) (α, i) (γ, j)‖ ≤ M_B := by
  obtain ⟨B_G, hBG, hnormG⟩ := exists_norm_galerkinCoarseSymbol_inv_le hβ hh
  obtain ⟨B_ν, hBν, hnormS⟩ := exists_norm_stiffnessBSRErrorSymbol_pow_le hαB hβ hh ω_B ν
  let M_L : ℝ := 2 * β * h ^ 2 + h ^ 2 + h ^ 2 + 16 / 3
  let M_GL : ℝ := 3 * B_G * M_L
  have hGL : ∀ (θ ϑ : ℝ × ℝ) (i k : Fin 3),
      ‖((galerkinCoarseSymbol β h θ)⁻¹ * saddleSymbol β h ϑ) i k‖ ≤ M_GL := fun θ ϑ i k ↦ by
    rw [Matrix.mul_apply]
    calc ‖∑ r : Fin 3, (galerkinCoarseSymbol β h θ)⁻¹ i r * saddleSymbol β h ϑ r k‖
        ≤ ∑ r : Fin 3, ‖(galerkinCoarseSymbol β h θ)⁻¹ i r * saddleSymbol β h ϑ r k‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ : Fin 3, B_G * M_L := Finset.sum_le_sum fun r _ ↦ by
          rw [norm_mul]
          exact mul_le_mul (hnormG θ i r) (norm_saddleSymbol_le hβ ϑ r k) (norm_nonneg _) hBG
      _ = M_GL := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  let K_C0 : ℝ := 3 * (h ^ 2 / 4) * M_GL; let K_Chigh : ℝ := 1 + M_GL
  let M_low : ℝ := K_C0 * B_ν * (8 / h ^ 2 + 1)
  let M_high : ℝ := K_Chigh * ((1 + h ^ 2 / 2) * B_ν)
  refine ⟨3 * max M_low M_high, by positivity, fun θ hθ hne α γ i j ↦ ?_⟩
  have hblock : (twoGridCoarseCorrectionSymbol β h θ *
      stiffnessBSRFourHarmonicErrorSymbol α_B β h ω_B θ ^ ν) (α, i) (γ, j) =
      ∑ k : Fin 3, twoGridCoarseCorrectionSymbol β h θ (α, i) (γ, k) *
        (stiffnessBSRErrorSymbol α_B β h ω_B (harmonicFreq θ γ) ^ ν) k j := by
    rw [stiffnessBSRFourHarmonicErrorSymbol_def, fourHarmonicBlockDiag_pow, Matrix.mul_apply,
      Fintype.sum_prod_type, Finset.sum_eq_single γ]
    · simp [fourHarmonicBlockDiag_def]
    · intro δ _ hδγ; exact Finset.sum_eq_zero fun k _ ↦ by simp [fourHarmonicBlockDiag_def, hδγ]
    · simp
  rw [hblock]
  have hterm : ∀ k : Fin 3,
      ‖twoGridCoarseCorrectionSymbol β h θ (α, i) (γ, k) *
        (stiffnessBSRErrorSymbol α_B β h ω_B (harmonicFreq θ γ) ^ ν) k j‖ ≤
        max M_low M_high := fun k ↦ by
    rw [norm_mul]
    by_cases hγ : γ = (0, 0)
    · subst hγ; rw [harmonicFreq_zero]
      have hd_pos := fdLaplacianSymbol2D_pos_of_mem_lowFreqDomain_ne_zero hh.ne' hθ hne
      have hd_hi := fdLaplacianSymbol2D_le_eight_div_sq h θ
      have hC_le : ‖twoGridCoarseCorrectionSymbol β h θ (α, i) ((0, 0), k)‖ ≤
          K_C0 * fdLaplacianSymbol2D h θ := by
        by_cases hα : α = (0, 0)
        · subst hα
          rw [twoGridCoarseCorrectionSymbol_zero_zero_block_eq_sum_erase hβ hh θ i k]
          calc ‖∑ δ ∈ Finset.univ.erase (0, 0),
                ((bilinearProlongSymbol2D (harmonicFreq θ δ) ^ 2 : ℝ) : ℂ) *
                  ((galerkinCoarseSymbol β h θ)⁻¹ * saddleSymbol β h (harmonicFreq θ δ)) i k‖
              ≤ ∑ δ ∈ Finset.univ.erase (0, 0),
                  ‖((bilinearProlongSymbol2D (harmonicFreq θ δ) ^ 2 : ℝ) : ℂ) *
                    ((galerkinCoarseSymbol β h θ)⁻¹ * saddleSymbol β h (harmonicFreq θ δ)) i k‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _ ∈ Finset.univ.erase ((0, 0) : Fin 2 × Fin 2),
                  ((h ^ 2 / 4) * fdLaplacianSymbol2D h θ) * M_GL := by
                refine Finset.sum_le_sum fun δ hδ ↦ ?_
                obtain ⟨hp0, hp1⟩ := bilinearProlongSymbol2D_bounds (harmonicFreq θ δ)
                have hpsq : bilinearProlongSymbol2D (harmonicFreq θ δ) ^ 2 ≤
                    (h ^ 2 / 4) * fdLaplacianSymbol2D h θ :=
                  calc bilinearProlongSymbol2D (harmonicFreq θ δ) ^ 2
                      ≤ bilinearProlongSymbol2D (harmonicFreq θ δ) * 1 := by
                        rw [sq]; exact mul_le_mul_of_nonneg_left hp1 hp0
                    _ = bilinearProlongSymbol2D (harmonicFreq θ δ) := mul_one _
                    _ ≤ (h ^ 2 / 4) * fdLaplacianSymbol2D h θ :=
                        bilinearProlongSymbol2D_harmonicFreq_le_fdLaplacian hh θ
                          (Finset.mem_erase.mp hδ).1
                rw [norm_mul, Complex.norm_of_nonneg (sq_nonneg _)]
                exact mul_le_mul hpsq (hGL θ (harmonicFreq θ δ) i k) (norm_nonneg _) (by positivity)
            _ = K_C0 * fdLaplacianSymbol2D h θ := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
                  Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
                dsimp only [K_C0]; norm_num; ring
        · rw [twoGridCoarseCorrectionSymbol_entry_apply]
          simp only [hα, false_and, ↓reduceIte, zero_sub, norm_neg, norm_mul, harmonicFreq_zero]
          obtain ⟨hpα0, _⟩ := bilinearProlongSymbol2D_bounds (harmonicFreq θ α)
          obtain ⟨hp00, hp01⟩ := bilinearProlongSymbol2D_bounds θ
          rw [Complex.norm_of_nonneg (mul_nonneg hpα0 hp00)]
          have hpprod : bilinearProlongSymbol2D (harmonicFreq θ α) * bilinearProlongSymbol2D θ ≤
              (h ^ 2 / 4) * fdLaplacianSymbol2D h θ :=
            calc bilinearProlongSymbol2D (harmonicFreq θ α) * bilinearProlongSymbol2D θ
                ≤ bilinearProlongSymbol2D (harmonicFreq θ α) * 1 :=
                  mul_le_mul_of_nonneg_left hp01 hpα0
              _ = bilinearProlongSymbol2D (harmonicFreq θ α) := mul_one _
              _ ≤ (h ^ 2 / 4) * fdLaplacianSymbol2D h θ :=
                  bilinearProlongSymbol2D_harmonicFreq_le_fdLaplacian hh θ hα
          exact (mul_le_mul hpprod (hGL θ θ i k) (norm_nonneg _) (by positivity)).trans
            (by dsimp only [K_C0]
                linarith [show 0 ≤ (h ^ 2 / 4) * fdLaplacianSymbol2D h θ * M_GL by positivity])
      have hmul_le : (K_C0 * fdLaplacianSymbol2D h θ) *
          ((1 + (fdLaplacianSymbol2D h θ)⁻¹) * B_ν) ≤ M_low := by
        have hid : fdLaplacianSymbol2D h θ * (1 + (fdLaplacianSymbol2D h θ)⁻¹) =
            fdLaplacianSymbol2D h θ + 1 := by
          rw [mul_add, mul_one, mul_inv_cancel₀ hd_pos.ne']
        calc (K_C0 * fdLaplacianSymbol2D h θ) * ((1 + (fdLaplacianSymbol2D h θ)⁻¹) * B_ν)
            = K_C0 * B_ν * (fdLaplacianSymbol2D h θ * (1 + (fdLaplacianSymbol2D h θ)⁻¹)) := by ring
          _ = K_C0 * B_ν * (fdLaplacianSymbol2D h θ + 1) := by rw [hid]
          _ ≤ M_low := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact (mul_le_mul hC_le (hnormS θ hd_pos k j) (norm_nonneg _) (by positivity)).trans
        (hmul_le.trans (le_max_left _ _))
    · have hhigh := harmonicFreq_mem_highFreqDomain_of_ne_zero hθ hγ
      have hd_pos := fdLaplacianSymbol2D_pos_of_mem_highFreqDomain hh.ne' hhigh
      have hd_inv := fdLaplacianSymbol2D_inv_le_of_mem_highFreqDomain hh hhigh
      have hC_le : ‖twoGridCoarseCorrectionSymbol β h θ (α, i) (γ, k)‖ ≤ K_Chigh := by
        rw [twoGridCoarseCorrectionSymbol_entry_apply]
        refine (norm_sub_le _ _).trans ?_
        have h1 : ‖(if α = γ ∧ i = k then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
        obtain ⟨hpα0, hpα1⟩ := bilinearProlongSymbol2D_bounds (harmonicFreq θ α)
        obtain ⟨hpγ0, hpγ1⟩ := bilinearProlongSymbol2D_bounds (harmonicFreq θ γ)
        rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg hpα0 hpγ0)]
        have h2 := mul_le_mul (by nlinarith : bilinearProlongSymbol2D (harmonicFreq θ α) *
            bilinearProlongSymbol2D (harmonicFreq θ γ) ≤ 1)
          (hGL θ (harmonicFreq θ γ) i k) (norm_nonneg _) zero_le_one
        dsimp only [K_Chigh]; linarith
      have hS_le : ‖(stiffnessBSRErrorSymbol α_B β h ω_B (harmonicFreq θ γ) ^ ν) k j‖ ≤
          (1 + h ^ 2 / 2) * B_ν :=
        (hnormS (harmonicFreq θ γ) hd_pos k j).trans
          (mul_le_mul_of_nonneg_right (by linarith) hBν)
      exact (mul_le_mul hC_le hS_le (norm_nonneg _) (by positivity)).trans (le_max_right _ _)
  calc ‖∑ k : Fin 3, twoGridCoarseCorrectionSymbol β h θ (α, i) (γ, k) *
          (stiffnessBSRErrorSymbol α_B β h ω_B (harmonicFreq θ γ) ^ ν) k j‖
      ≤ ∑ k : Fin 3, ‖twoGridCoarseCorrectionSymbol β h θ (α, i) (γ, k) *
          (stiffnessBSRErrorSymbol α_B β h ω_B (harmonicFreq θ γ) ^ ν) k j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 3, max M_low M_high := Finset.sum_le_sum fun k _ ↦ hterm k
    _ = 3 * max M_low M_high := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

private lemma matrixSpectralRadius_twoGridSymbol_eq_coarse_mul_pow (α_B β h ω_B : ℝ)
    (ν₁ ν₂ : ℕ) (θ : ℝ × ℝ) :
    matrixSpectralRadius (twoGridSymbol α_B β h ω_B ν₁ ν₂ θ) =
      matrixSpectralRadius (twoGridCoarseCorrectionSymbol β h θ *
        stiffnessBSRFourHarmonicErrorSymbol α_B β h ω_B θ ^ (ν₁ + ν₂)) := by
  rw [twoGridSymbol_def, Matrix.mul_assoc, matrixSpectralRadius_mul_comm, Matrix.mul_assoc,
    ← pow_add]

/-- **Uniform spectral-radius boundedness of `twoGridSymbol` on `lowFreqDomain \ {(0, 0)}`**: for
every `α_B ≠ 0`, `0 < β`, `0 < h`, `ω_B : ℝ`, and `ν₁, ν₂ : ℕ`, the spectral radius of
`twoGridSymbol α_B β h ω_B ν₁ ν₂` is bounded above across `lowFreqDomain \ {(0, 0)}`. -/
theorem bddAbove_twoGridSymbol_punctured_lowFreqDomain {α_B β h : ℝ} (hαB : α_B ≠ 0) (hβ : 0 < β)
    (hh : 0 < h) (ω_B : ℝ) (ν₁ ν₂ : ℕ) :
    BddAbove ((fun θ ↦ matrixSpectralRadius
      (twoGridSymbol α_B β h ω_B ν₁ ν₂ θ)) '' (lowFreqDomain \ {(0, 0)})) := by
  obtain ⟨M_B, hMB, hbound⟩ :=
    exists_norm_twoGridCoarseCorrection_mul_pow_le hαB hβ hh ω_B (ν₁ + ν₂)
  refine ⟨12 * M_B, ?_⟩
  rintro _ ⟨θ, ⟨hθ, hne⟩, rfl⟩
  dsimp only
  rw [matrixSpectralRadius_twoGridSymbol_eq_coarse_mul_pow]
  have hcard : (Fintype.card ((Fin 2 × Fin 2) × Fin 3) : ℝ) = 12 := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; norm_num
  rw [← hcard]
  exact matrixSpectralRadius_le_card_mul_of_norm_le _ hMB
    (fun ⟨α, i⟩ ⟨γ, j⟩ ↦ hbound θ hθ hne α γ i j)

/-- **Uniform spectral-radius boundedness of `twoGridSymbol` on `lowFreqDomain`**: for every
`α_B ≠ 0`, `0 < β`, `0 < h`, `ω_B : ℝ`, and `ν₁, ν₂ : ℕ`, the spectral radius of
`twoGridSymbol α_B β h ω_B ν₁ ν₂` is bounded above across `lowFreqDomain`. -/
theorem bddAbove_twoGridSymbol_lowFreqDomain {α_B β h : ℝ} (hαB : α_B ≠ 0) (hβ : 0 < β)
    (hh : 0 < h) (ω_B : ℝ) (ν₁ ν₂ : ℕ) :
    BddAbove ((fun θ ↦ matrixSpectralRadius
      (twoGridSymbol α_B β h ω_B ν₁ ν₂ θ)) '' lowFreqDomain) := by
  obtain ⟨B_p, hBp⟩ := bddAbove_twoGridSymbol_punctured_lowFreqDomain hαB hβ hh ω_B ν₁ ν₂
  refine ⟨max (matrixSpectralRadius (twoGridSymbol α_B β h ω_B ν₁ ν₂ (0, 0))) B_p, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  by_cases h0 : θ = (0, 0)
  · subst h0; exact le_max_left _ _
  · exact (hBp ⟨θ, ⟨hθ, h0⟩, rfl⟩).trans (le_max_right _ _)

/-- **Unconditional lower bound `(1 / 3) ^ (ν₁ + ν₂)` on the punctured two-grid LFA factor** over
`lowFreqDomain \ {(0, 0)}` for `0 < β` and `0 < h`. -/
theorem one_third_pow_le_lfaTwoGridFactorOn_punctured {β h : ℝ} (hβ : 0 < β) (hh : 0 < h)
    (ν₁ ν₂ : ℕ) :
    (1 / 3 : ℝ) ^ (ν₁ + ν₂) ≤
      lfaTwoGridFactorOn (twoGridSymbol 1 β h (3 / 4) ν₁ ν₂) (lowFreqDomain \ {(0, 0)}) := by
  rw [lfaTwoGridFactorOn_def,
    ← matrixSpectralRadius_twoGridSymbol_neg_half_pi_pair hβ hh ν₁ ν₂]
  exact le_csSup
    (bddAbove_twoGridSymbol_punctured_lowFreqDomain one_ne_zero hβ hh (3 / 4) ν₁ ν₂)
    ⟨(-Real.pi / 2, -Real.pi / 2),
      ⟨neg_half_pi_pair_mem_lowFreqDomain, neg_half_pi_pair_ne_zero⟩, rfl⟩

/-- **Unconditional lower bound `(1 / 3) ^ (ν₁ + ν₂)` on `lfaTwoGridFactor`** over `lowFreqDomain`
for `0 < β` and `0 < h`, witnessed at the nonsingular corner `(-π / 2, -π / 2)`. -/
theorem one_third_pow_le_lfaTwoGridFactor {β h : ℝ} (hβ : 0 < β) (hh : 0 < h) (ν₁ ν₂ : ℕ) :
    (1 / 3 : ℝ) ^ (ν₁ + ν₂) ≤ lfaTwoGridFactor (twoGridSymbol 1 β h (3 / 4) ν₁ ν₂) := by
  rw [lfaTwoGridFactor_def, lfaTwoGridFactorOn_def,
    ← matrixSpectralRadius_twoGridSymbol_neg_half_pi_pair hβ hh ν₁ ν₂]
  exact le_csSup
    (bddAbove_twoGridSymbol_lowFreqDomain one_ne_zero hβ hh (3 / 4) ν₁ ν₂)
    ⟨(-Real.pi / 2, -Real.pi / 2), neg_half_pi_pair_mem_lowFreqDomain, rfl⟩

end TwoGridBounds

end Papers.arxiv_2111_15088
