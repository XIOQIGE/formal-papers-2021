module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizhum Rahman, Robert Marangell, Dietmar
   Oelz, "Classification and stability analysis of polarising and depolarising travelling wave
   solutions for a model of collective cell migration", arXiv:2103.00756v1,
   https://arxiv.org/abs/2103.00756, DOI: https://doi.org/10.1016/j.amc.2022.126954. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00756.AsymptoticJostPos
public import Papers.arxiv_2103_00756.HalfLineModesS2

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Negative-Half-Line Uniqueness, Interface Span, and Reflected Riesz Range for Wave S2

This module proves under standard Lean axioms negative-half-line mode uniqueness on $(-\infty, 0]$
and $(-\infty, 0)$, linear independence and Wronskian span characterization for the S2 interface
vectors at $z = 0^+$, and the one-dimensional range characterization of the reflected Riesz
projector for `asymptoticMatrixS2Plus` on `evansDomain (-s) κ`, supporting the depolarising S2
wave spectral analysis from Nizhum Rahman, Robert Marangell, and Dietmar Oelz, *Classification and
stability analysis of polarising and depolarising travelling wave solutions for a model of
collective cell migration* (`arXiv:2103.00756v1`), Appendix B.

## Main declarations

- **Negative-half-line S2 mode uniqueness on $(-\infty, 0]$ and $(-\infty, 0)$**:
  `exists_eq_negHalfLineSolS2_of_bdd`,
  `exists_eq_negHalfLineSolS2_of_memLp`,
  `exists_eq_negHalfLineSolS2_of_tendsto_zero_left_bdd`,
  `exists_eq_negHalfLineSolS2_of_tendsto_zero_left_memLp`.
- **Linear independence and Wronskian span characterization for S2 interface vectors**:
  `eq_zero_of_smul_evansVecMinusS2_eq_zero`,
  `det_evansColsS2_eq_zero_iff_mem_span`.
- **Reflected Riesz projector one-dimensional range for `asymptoticMatrixS2Plus`**:
  `asymptoticEigvecS2_ne_zero`,
  `rieszProjTwo_neg_asymptoticMatrixS2Plus_range`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2103.00756v1`):
- Appendix B (``, `lines 749–862`, ``,
  ``, ``, ``): negative-half-line mode
  uniqueness on $z < 0$, linear independence and Wronskian vanishing characterization of the
  propagated interface modes, and one-dimensional range of the reflected spectral projector onto
  the stable spatial eigenvector $v_3$ at $z \to +\infty$.

## Formalization Notes

None (see `HalfLineModesS2` for the `\eqref{equ_XY_2}` sign discrepancy).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2103_00756

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### 1. Negative-Half-Line Uniqueness on $(-\infty, 0]$ for Wave S2 -/

private theorem posBlock2x2_cayley_hamilton {s κ : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hκ : κ ≠ 0)
    (ζ : ℂ) :
    (posBlock2x2 s κ ζ - spatialEigPlus2 s κ ζ • 1) *
      (posBlock2x2 s κ ζ - spatialEigPlus3 s κ ζ • 1) = 0 := by
  have hs0c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have hs1c : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs1)
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hsq : (principalSqrt (spectralDisc s κ ζ)) ^ 2 = (s : ℂ) ^ 2 + 4 * (κ : ℂ) * ζ := by
    rw [sq_principalSqrt, spectralDisc_def]
  have h01 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 :=
    Matrix.one_apply_ne (by decide)
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
    Matrix.one_apply_ne (by decide)
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, h01, h10, posBlock2x2_def, spatialEigPlus2_def, spatialEigPlus3_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Matrix.zero_apply]
  · rw [show 1 - (s : ℂ) = -((s : ℂ) - 1) by ring]
    field_simp [hs0c, hs1c, hκc]
    linear_combination -(s : ℂ) ^ 2 * (1 - (s : ℂ)) ^ 2 * hsq
  · rw [show 1 - (s : ℂ) = -((s : ℂ) - 1) by ring]
    field_simp [hs1c, hκc]; ring
  · rw [show 1 - (s : ℂ) = -((s : ℂ) - 1) by ring]
    field_simp [hs0c, hs1c, hκc]; ring
  · rw [show 1 - (s : ℂ) = -((s : ℂ) - 1) by ring]
    field_simp [hs0c, hs1c, hκc]
    linear_combination -(s : ℂ) ^ 2 * (1 - (s : ℂ)) ^ 2 * hsq

private theorem exists_eq_negMode2VecS2_of_bdd {s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) {w : ℝ → Fin 2 → ℂ}
    (hw : ∀ z ≤ 0, HasDerivWithinAt w (posBlock2x2 s κ ζ *ᵥ w z) (Set.Iic 0) z)
    (hbdd : ∃ B : ℝ, ∀ z ≤ 0, ‖w z‖ ≤ B) :
    ∃ C₂ : ℂ, ∀ z ≤ 0,
      w z = C₂ • (Complex.exp (spatialEigPlus2 s κ ζ * (z : ℂ)) • negMode2VecS2 s κ ζ) := by
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s ≠ 1 := hs.ne'
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hζ; exact lt_irrefl 0 hζ
  set B_mat := posBlock2x2 s κ ζ
  set μ₂ := spatialEigPlus2 s κ ζ
  set μ₃ := spatialEigPlus3 s κ ζ
  have hμ3_neg : μ₃.re < 0 := re_spatialEigPlus3_neg_of_s2 hs hκ hζ
  let u : ℝ → Fin 2 → ℂ := fun z ↦
    Complex.exp (-μ₃ * (z : ℂ)) • ((B_mat - μ₂ • 1) *ᵥ w z)
  have hu_deriv : ∀ z ≤ 0, HasDerivWithinAt u 0 (Set.Iic 0) z := fun z hz ↦ by
    have hexp : HasDerivWithinAt (fun t : ℝ ↦ Complex.exp (-μ₃ * (t : ℂ)))
        (-μ₃ * Complex.exp (-μ₃ * (z : ℂ))) (Set.Iic 0) z :=
      (hasDerivAt_complex_exp_mul (-μ₃) z).hasDerivWithinAt
    let L : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
      ((B_mat - μ₂ • 1).mulVecLin).restrictScalars ℝ |>.toContinuousLinearMap
    have hLw : HasDerivWithinAt (fun t ↦ (B_mat - μ₂ • 1) *ᵥ w t)
        ((B_mat - μ₂ • 1) *ᵥ (B_mat *ᵥ w z)) (Set.Iic 0) z := by
      have hc := L.hasFDerivAt.comp_hasDerivWithinAt z (hw z hz)
      exact hc.congr (fun _ _ ↦ rfl) rfl
    refine (hexp.smul hLw).congr_deriv ?_
    have hch := posBlock2x2_cayley_hamilton hs0 hs1 hκ.ne' ζ
    have hBw : (B_mat - μ₂ • 1) *ᵥ (B_mat *ᵥ w z) = μ₃ • ((B_mat - μ₂ • 1) *ᵥ w z) := by
      have h0 : (B_mat - μ₂ • 1) *ᵥ ((B_mat - μ₃ • 1) *ᵥ w z) = 0 := by
        rw [Matrix.mulVec_mulVec, hch, Matrix.zero_mulVec]
      rw [show (B_mat - μ₃ • 1) *ᵥ w z = B_mat *ᵥ w z - μ₃ • w z by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]] at h0
      rwa [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at h0
    rw [hBw]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
  have hu_const : ∀ z ≤ 0, u z = u 0 := fun z hz ↦
    (convex_Iic 0).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hu_deriv t ht).differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hu_deriv t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Iic 0 t ht)]
        ext; simp)
      hz le_rfl
  obtain ⟨B_bound, hB_bound⟩ := hbdd
  have hu0_zero : u 0 = 0 := by
    have htend0 : Tendsto u atBot (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      let K_B : ℝ := ‖B_mat - μ₂ • 1‖ * max B_bound 0
      have hexp0 : Tendsto (fun z : ℝ ↦ K_B * Real.exp (-μ₃.re * z)) atBot (𝓝 0) := by
        have h1 : Tendsto (fun z : ℝ ↦ (-z) * (-μ₃.re)) atBot atTop :=
          tendsto_neg_atBot_atTop.atTop_mul_const (neg_pos.mpr hμ3_neg)
        have hlin : Tendsto (fun z : ℝ ↦ -μ₃.re * z) atBot atBot :=
          (tendsto_neg_atTop_atBot.comp h1).congr fun z ↦ by dsimp; ring
        simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul K_B
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp0
      filter_upwards [eventually_le_atBot (0 : ℝ)] with z hz
      rw [sub_zero]
      have h1 : ‖(B_mat - μ₂ • 1) *ᵥ w z‖ ≤ K_B :=
        (Matrix.linfty_opNorm_mulVec _ _).trans
          (mul_le_mul_of_nonneg_left ((hB_bound z hz).trans (le_max_left _ _)) (norm_nonneg _))
      calc ‖u z‖
          = Real.exp (-μ₃.re * z) * ‖(B_mat - μ₂ • 1) *ᵥ w z‖ := by
              dsimp [u]; rw [norm_smul, norm_exp_mul_ofReal, Complex.neg_re]
        _ ≤ Real.exp (-μ₃.re * z) * K_B :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = K_B * Real.exp (-μ₃.re * z) := mul_comm _ _
    have hconst_bot : Tendsto u atBot (𝓝 (u 0)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_le_atBot (0 : ℝ)] with z hz
        exact (hu_const z hz).symm)
    exact tendsto_nhds_unique hconst_bot htend0
  have hBw_μ2 : ∀ z ≤ 0, B_mat *ᵥ w z = μ₂ • w z := fun z hz ↦ by
    have huz : u z = 0 := (hu_const z hz).trans hu0_zero
    dsimp [u] at huz
    have hvec0 : (B_mat - μ₂ • 1) *ᵥ w z = 0 :=
      (smul_eq_zero.mp huz).resolve_left (Complex.exp_ne_zero _)
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hvec0
  let v : ℝ → Fin 2 → ℂ := fun z ↦ Complex.exp (-μ₂ * (z : ℂ)) • w z
  have hv_deriv : ∀ z ≤ 0, HasDerivWithinAt v 0 (Set.Iic 0) z := fun z hz ↦ by
    have hexp : HasDerivWithinAt (fun t : ℝ ↦ Complex.exp (-μ₂ * (t : ℂ)))
        (-μ₂ * Complex.exp (-μ₂ * (z : ℂ))) (Set.Iic 0) z :=
      (hasDerivAt_complex_exp_mul (-μ₂) z).hasDerivWithinAt
    refine (hexp.smul (hw z hz)).congr_deriv ?_
    rw [hBw_μ2 z hz]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
  have hv_const : ∀ z ≤ 0, v z = v 0 := fun z hz ↦
    (convex_Iic 0).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hv_deriv t ht).differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hv_deriv t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Iic 0 t ht)]
        ext; simp)
      hz le_rfl
  have hw0_eig : B_mat *ᵥ w 0 = μ₂ • w 0 := hBw_μ2 0 le_rfl
  set C₂ : ℂ := w 0 1 / (2 * ζ)
  have hw0_vec : w 0 = C₂ • negMode2VecS2 s κ ζ := by
    have hrow0 := congrFun hw0_eig 0
    have hvec0 := congrFun (posBlock2x2_mulVec_negMode2VecS2 hs0 hs1 hκ.ne' ζ) 0
    simp only [B_mat, posBlock2x2_def, negMode2VecS2_def, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Pi.smul_apply,
      smul_eq_mul, zero_mul, zero_add] at hrow0 hvec0
    have hμ2_ne : μ₂ ≠ 0 := fun h0 ↦ by
      have hre := re_spatialEigPlus2_pos_of_s2 hs hκ hζ
      dsimp [μ₂] at h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
    have h2ζ_ne : 2 * ζ ≠ 0 := mul_ne_zero two_ne_zero hζ_ne
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, negMode2VecS2_def, Matrix.cons_val_zero,
        smul_eq_mul]
      apply mul_left_cancel₀ hμ2_ne
      dsimp [μ₂] at hrow0 ⊢
      rw [← hrow0, mul_left_comm, ← hvec0]
      dsimp [C₂]
      field_simp [h2ζ_ne]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, negMode2VecS2_def, Matrix.cons_val_one,
        Matrix.cons_val_zero, smul_eq_mul]
      dsimp [C₂]
      exact (div_mul_cancel₀ (w 0 1) h2ζ_ne).symm
  refine ⟨C₂, fun z hz ↦ ?_⟩
  have hvz := hv_const z hz
  dsimp [v] at hvz
  rw [mul_zero, Complex.exp_zero, one_smul, hw0_vec] at hvz
  calc w z
      = Complex.exp (μ₂ * (z : ℂ)) • (Complex.exp (-μ₂ * (z : ℂ)) • w z) := by
          rw [smul_smul, ← Complex.exp_add, show μ₂ * (z : ℂ) + -μ₂ * (z : ℂ) = 0 by ring,
            Complex.exp_zero, one_smul]
    _ = Complex.exp (μ₂ * (z : ℂ)) • (C₂ • negMode2VecS2 s κ ζ) := by rw [hvz]
    _ = C₂ • (Complex.exp (μ₂ * (z : ℂ)) • negMode2VecS2 s κ ζ) := smul_comm _ _ _

/-- **Boundedness uniqueness on $(-\infty, 0]$ for S2**: for $1 < s, \kappa > 0,
\mathrm{Re}(\zeta) > 0$, every solution $y$ on $(-\infty, 0]$ of
$y' = \mathrm{constDensityMatrix}(\alpha, s, \kappa, \zeta, z) *ᵥ y$ that is bounded on
$(-\infty, 0]$ equals `negHalfLineSolS2 α s κ ζ C₁ C₂` for some constants $C_1, C_2 \in
\mathbb{C}$. -/
theorem exists_eq_negHalfLineSolS2_of_bdd {α s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) {y : ℝ → Fin 3 → ℂ}
    (hy : ∀ z ≤ 0, HasDerivWithinAt y (constDensityMatrix α s κ ζ z *ᵥ y z) (Set.Iic 0) z)
    (hbdd : ∃ B : ℝ, ∀ z ≤ 0, ‖y z‖ ≤ B) :
    ∃ C₁ C₂ : ℂ, ∀ z ≤ 0, y z = negHalfLineSolS2 α s κ ζ C₁ C₂ z := by
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s ≠ 1 := hs.ne'
  let w : ℝ → Fin 2 → ℂ := fun z ↦ ![y z 0, y z 1]
  have hw_deriv : ∀ z ≤ 0, HasDerivWithinAt w (posBlock2x2 s κ ζ *ᵥ w z) (Set.Iic 0) z := by
    intro z hz
    rw [hasDerivWithinAt_pi]
    have hyz := hasDerivWithinAt_pi.mp (hy z hz)
    intro j; fin_cases j
    · refine ((hyz 0).congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
      rw [constDensityMatrix_def, posBlock2x2_def]
      simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    · refine ((hyz 1).congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
      rw [constDensityMatrix_def, posBlock2x2_def]
      simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  obtain ⟨B, hB⟩ := hbdd
  have hw_bdd : ∃ B_w : ℝ, ∀ z ≤ 0, ‖w z‖ ≤ B_w := by
    refine ⟨max B 0, fun z hz ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (le_max_right B 0)]
    intro j; fin_cases j
    · exact (norm_le_pi_norm (y z) 0).trans ((hB z hz).trans (le_max_left B 0))
    · exact (norm_le_pi_norm (y z) 1).trans ((hB z hz).trans (le_max_left B 0))
  obtain ⟨C₂, hC₂⟩ := exists_eq_negMode2VecS2_of_bdd hs hκ hζ hw_deriv hw_bdd
  set C₁ : ℂ := y 0 2
  refine ⟨C₁, C₂, ?_⟩
  let D : ℝ → Fin 3 → ℂ := y - negHalfLineSolS2 α s κ ζ C₁ C₂
  have hD0_coord0 : ∀ z ≤ 0, D z 0 = 0 := fun z hz ↦ by
    have h := congrFun (hC₂ z hz) 0
    simp only [w, Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h
    change y z 0 - negHalfLineSolS2 α s κ ζ C₁ C₂ z 0 = 0
    rw [h, negHalfLineSolS2_def]
    simp only [Fin.isValue, Matrix.cons_val_zero]; ring
  have hD0_coord1 : ∀ z ≤ 0, D z 1 = 0 := fun z hz ↦ by
    have h := congrFun (hC₂ z hz) 1
    simp only [w, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
      negMode2VecS2_def, smul_eq_mul] at h
    change y z 1 - negHalfLineSolS2 α s κ ζ C₁ C₂ z 1 = 0
    rw [h, negHalfLineSolS2_def]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  let q : ℝ → ℂ := fun z ↦ Complex.exp (-spatialEigPlus1 s ζ * (z : ℂ)) * D z 2
  have hq0 : q 0 = 0 := by
    change Complex.exp (-spatialEigPlus1 s ζ * (0 : ℂ)) *
      (y 0 2 - negHalfLineSolS2 α s κ ζ C₁ C₂ 0 2) = 0
    rw [negHalfLineSolS2_zero]
    simp [C₁]
  have hq_deriv : ∀ z ≤ 0, HasDerivWithinAt q 0 (Set.Iic 0) z := fun z hz ↦ by
    have hD_d : HasDerivWithinAt D (constDensityMatrix α s κ ζ z *ᵥ D z) (Set.Iic 0) z := by
      simpa only [D, Pi.sub_apply, Matrix.mulVec_sub] using (hy z hz).sub
        (hasDerivAt_negHalfLineSolS2 hs0 hs1 hκ.ne' ζ C₁ C₂ z).hasDerivWithinAt
    have hD2 := (hasDerivWithinAt_pi.mp hD_d) 2
    have hD2_val : (constDensityMatrix α s κ ζ z *ᵥ D z) 2 = spatialEigPlus1 s ζ * D z 2 := by
      rw [constDensityMatrix_def, spatialEigPlus1_def]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hD0_coord0 z hz, hD0_coord1 z hz]
    rw [hD2_val] at hD2
    have hexp : HasDerivWithinAt (fun t : ℝ ↦ Complex.exp (-spatialEigPlus1 s ζ * (t : ℂ)))
        (-spatialEigPlus1 s ζ * Complex.exp (-spatialEigPlus1 s ζ * (z : ℂ))) (Set.Iic 0) z :=
      (hasDerivAt_complex_exp_mul (-spatialEigPlus1 s ζ) z).hasDerivWithinAt
    exact (hexp.mul hD2).congr_deriv (by ring)
  have hq_const : ∀ z ≤ 0, q z = 0 := fun z hz ↦ by
    have heq := (convex_Iic 0).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hq_deriv t ht).differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hq_deriv t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Iic 0 t ht)]
        ext; simp)
      hz le_rfl
    exact heq.trans hq0
  intro z hz
  have hD2_zero : D z 2 = 0 :=
    (mul_eq_zero.mp (hq_const z hz)).resolve_left (Complex.exp_ne_zero _)
  ext i
  have hDi : D z i = 0 := by
    fin_cases i
    · exact hD0_coord0 z hz
    · exact hD0_coord1 z hz
    · exact hD2_zero
  exact sub_eq_zero.mp hDi

private theorem bdd_of_memLp_negHalfLine {α s κ : ℝ} (hs : 1 < s) (ζ : ℂ)
    {y : ℝ → Fin 3 → ℂ}
    (hy : ∀ z ≤ 0, HasDerivWithinAt y (constDensityMatrix α s κ ζ z *ᵥ y z) (Set.Iic 0) z)
    (hLp : MemLp y 2 (volume.restrict (Set.Iio 0))) :
    ∃ B : ℝ, ∀ z ≤ 0, ‖y z‖ ≤ B := by
  have hs1_pos : 0 < s - 1 := by linarith
  let A_max : ℝ := ‖-(s : ℂ) ^ 3 / ((κ : ℂ) * ((s : ℂ) - 1) ^ 3)‖ +
    (‖(1 / (s : ℂ) - 1) * ζ‖ + ‖(s : ℂ) ^ 2 / ((κ : ℂ) * (1 - (s : ℂ)))‖) +
    ((|(α - 1) / (s - 1)| + 1) / |s - 1| + ‖(ζ + 1) / ((s : ℂ) - 1)‖) + 1
  have hA_pos : 0 < A_max := by positivity
  have hA_le : ∀ z ≤ 0, ‖constDensityMatrix α s κ ζ z‖ ≤ A_max := fun z hz ↦ by
    have hsum : ‖constDensityMatrix α s κ ζ z‖ ≤
        ∑ i : Fin 3, ∑ j : Fin 3, ‖constDensityMatrix α s κ ζ z i j‖ := by
      rw [Matrix.linfty_opNorm_def]
      have hsup :
          (Finset.univ.sup fun i : Fin 3 ↦ ∑ j : Fin 3, ‖constDensityMatrix α s κ ζ z i j‖₊) ≤
          ∑ i' : Fin 3, ∑ j : Fin 3, ‖constDensityMatrix α s κ ζ z i' j‖₊ :=
        Finset.sup_le fun i _ ↦ Finset.single_le_sum
          (f := fun i' : Fin 3 ↦ ∑ j : Fin 3, ‖constDensityMatrix α s κ ζ z i' j‖₊)
          (fun _ _ ↦ by positivity) (Finset.mem_univ i)
      exact_mod_cast hsup
    rw [Fin.sum_univ_three] at hsum
    simp only [Fin.sum_univ_three] at hsum
    have h00 : ‖constDensityMatrix α s κ ζ z 0 0‖ = 0 := by simp [constDensityMatrix_def]
    have h01 : ‖constDensityMatrix α s κ ζ z 0 1‖ =
        ‖-(s : ℂ) ^ 3 / ((κ : ℂ) * ((s : ℂ) - 1) ^ 3)‖ := by simp [constDensityMatrix_def]
    have h02 : ‖constDensityMatrix α s κ ζ z 0 2‖ = 0 := by simp [constDensityMatrix_def]
    have h10 : ‖constDensityMatrix α s κ ζ z 1 0‖ = ‖(1 / (s : ℂ) - 1) * ζ‖ := by
      simp [constDensityMatrix_def]
    have h11 : ‖constDensityMatrix α s κ ζ z 1 1‖ =
        ‖(s : ℂ) ^ 2 / ((κ : ℂ) * (1 - (s : ℂ)))‖ := by simp [constDensityMatrix_def]
    have h12 : ‖constDensityMatrix α s κ ζ z 1 2‖ = 0 := by simp [constDensityMatrix_def]
    have h20 : ‖constDensityMatrix α s κ ζ z 2 0‖ = 0 := by simp [constDensityMatrix_def]
    have h22 : ‖constDensityMatrix α s κ ζ z 2 2‖ = ‖(ζ + 1) / ((s : ℂ) - 1)‖ := by
      simp [constDensityMatrix_def]
    have h21 : ‖constDensityMatrix α s κ ζ z 2 1‖ ≤
        (|(α - 1) / (s - 1)| + 1) / |s - 1| := by
      rw [constDensityMatrix_def]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
        show (s : ℂ) - 1 = ((s - 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs]
      have hexp1 : Real.exp (z / (s - 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hz hs1_pos.le)
      have hnum : |(α - 1) / (s - 1) * Real.exp (z / (s - 1)) - 1| ≤
          |(α - 1) / (s - 1)| + 1 := by
        have htri : |(α - 1) / (s - 1) * Real.exp (z / (s - 1)) - 1| ≤
            |(α - 1) / (s - 1) * Real.exp (z / (s - 1))| + |(-1 : ℝ)| := by
          simpa [sub_eq_add_neg] using
            abs_add_le ((α - 1) / (s - 1) * Real.exp (z / (s - 1))) (-1)
        have hmul : |(α - 1) / (s - 1) * Real.exp (z / (s - 1))| ≤ |(α - 1) / (s - 1)| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (abs_nonneg _) hexp1
        linarith [show |(-1 : ℝ)| = 1 by norm_num]
      exact div_le_div_of_nonneg_right hnum (abs_nonneg _)
    dsimp [A_max]
    linarith
  have hy_cont : ContinuousOn y (Set.Iic 0) := fun z hz ↦ (hy z hz).continuousWithinAt
  have hsq_int : IntegrableOn (fun z : ℝ ↦ ‖y z‖ ^ 2) (Set.Iio 0) volume := by
    have h1 : MemLp (fun z : ℝ ↦ ‖y z‖ ^ (2 : ℝ)) 1 (volume.restrict (Set.Iio 0)) := by
      simpa using hLp.norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa [IntegrableOn] using memLp_one_iff_integrable.mp h1
  set I_tot : ℝ := ∫ z in Set.Iio (0 : ℝ), ‖y z‖ ^ 2
  have hI_nn : 0 ≤ I_tot := setIntegral_nonneg measurableSet_Iio fun _ _ ↦ sq_nonneg _
  have hgron : ∀ z ≤ 0, ∀ u ∈ Set.Ioo (z - 1) z, ‖y z‖ ≤ Real.exp A_max * ‖y u‖ := by
    intro z hz u ⟨hzu1, huz⟩
    have hy_sub_cont : ContinuousOn y (Set.Icc u z) :=
      hy_cont.mono fun t ht ↦ ht.2.trans hz
    have hy_deriv_right : ∀ t ∈ Set.Ico u z,
        HasDerivWithinAt y (constDensityMatrix α s κ ζ t *ᵥ y t) (Set.Ici t) t := by
      intro t ht
      have ht_neg : t < 0 := ht.2.trans_le hz
      exact ((hy t ht_neg.le).hasDerivAt (Iic_mem_nhds ht_neg)).hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Ico u z,
        ‖constDensityMatrix α s κ ζ t *ᵥ y t‖ ≤ A_max * ‖y t‖ + 0 := by
      intro t ht
      rw [add_zero]
      exact (Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right (hA_le t (ht.2.le.trans hz)) (norm_nonneg _))
    have hgb := norm_le_gronwallBound_of_norm_deriv_right_le (K := A_max)
      hy_sub_cont hy_deriv_right (le_refl ‖y u‖) hbound z ⟨huz.le, le_rfl⟩
    rw [gronwallBound_ε0, mul_comm] at hgb
    have hexp_le : Real.exp (A_max * (z - u)) ≤ Real.exp A_max :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact hgb.trans (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))
  refine ⟨Real.exp A_max * Real.sqrt I_tot, fun z hz ↦ ?_⟩
  have hsq_le : ∀ u ∈ Set.Ioo (z - 1) z, ‖y z‖ ^ 2 * Real.exp (-2 * A_max) ≤ ‖y u‖ ^ 2 := by
    intro u hu
    have hsq : ‖y z‖ ^ 2 ≤ (Real.exp A_max * ‖y u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hgron z hz u hu) 2
    have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-2 * A_max)).le
    have hcancel : (Real.exp A_max * ‖y u‖) ^ 2 * Real.exp (-2 * A_max) = ‖y u‖ ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_comm (Real.exp (2 * A_max)), mul_assoc,
        ← Real.exp_add, show 2 * A_max + -2 * A_max = 0 by ring, Real.exp_zero, mul_one]
    linarith
  have hsub : Set.Ioo (z - 1) z ⊆ Set.Iio 0 := fun u hu ↦ hu.2.trans_le hz
  have hint_sub : IntegrableOn (fun u : ℝ ↦ ‖y u‖ ^ 2) (Set.Ioo (z - 1) z) volume :=
    hsq_int.mono_set hsub
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ ‖y z‖ ^ 2 * Real.exp (-2 * A_max))
      (Set.Ioo (z - 1) z) volume := integrableOn_const (by simp)
  have hmono1 := setIntegral_mono_on hconst_int hint_sub measurableSet_Ioo hsq_le
  have hmono2 : ∫ u in Set.Ioo (z - 1) z, ‖y u‖ ^ 2 ≤ I_tot :=
    setIntegral_mono_set hsq_int (Filter.Eventually.of_forall fun u ↦ sq_nonneg ‖y u‖)
      hsub.eventuallySubset
  rw [show ∫ _ in Set.Ioo (z - 1) z, ‖y z‖ ^ 2 * Real.exp (-2 * A_max) =
      ‖y z‖ ^ 2 * Real.exp (-2 * A_max) by simp [sub_sub_cancel]] at hmono1
  have h1 : ‖y z‖ ^ 2 * Real.exp (-2 * A_max) ≤ I_tot := hmono1.trans hmono2
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * A_max)).le
  have hc : Real.exp (-2 * A_max) * Real.exp (2 * A_max) = 1 := by
    rw [← Real.exp_add, show -2 * A_max + 2 * A_max = 0 by ring, Real.exp_zero]
  have hsq_bound : ‖y z‖ ^ 2 ≤ (Real.exp A_max * Real.sqrt I_tot) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, Real.sq_sqrt hI_nn]
    calc ‖y z‖ ^ 2 = ‖y z‖ ^ 2 * (Real.exp (-2 * A_max) * Real.exp (2 * A_max)) := by
          rw [hc, mul_one]
      _ ≤ Real.exp (2 * A_max) * I_tot := by linarith
  by_contra! hlt
  linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)]

/-- **$L^2(-\infty, 0)$ uniqueness on $(-\infty, 0]$ for S2**: for $1 < s, \kappa > 0,
\mathrm{Re}(\zeta) > 0$, every solution $y \in L^2(-\infty, 0)$ of
$y' = \mathrm{constDensityMatrix}(\alpha, s, \kappa, \zeta, z) *ᵥ y$ on $(-\infty, 0]$ equals
`negHalfLineSolS2 α s κ ζ C₁ C₂` for some $C_1, C_2 \in \mathbb{C}$. -/
theorem exists_eq_negHalfLineSolS2_of_memLp {α s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) {y : ℝ → Fin 3 → ℂ}
    (hy : ∀ z ≤ 0, HasDerivWithinAt y (constDensityMatrix α s κ ζ z *ᵥ y z) (Set.Iic 0) z)
    (hLp : MemLp y 2 (volume.restrict (Set.Iio 0))) :
    ∃ C₁ C₂ : ℂ, ∀ z ≤ 0, y z = negHalfLineSolS2 α s κ ζ C₁ C₂ z :=
  exists_eq_negHalfLineSolS2_of_bdd hs hκ hζ hy (bdd_of_memLp_negHalfLine hs ζ hy hLp)

private theorem continuous_mulVec_three :
    Continuous (fun p : Matrix (Fin 3) (Fin 3) ℂ × (Fin 3 → ℂ) ↦ p.1 *ᵥ p.2) := by
  rw [continuous_pi_iff]
  intro i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have h_entry : ∀ j : Fin 3,
      Continuous (fun p : Matrix (Fin 3) (Fin 3) ℂ × (Fin 3 → ℂ) ↦ p.1 i j) := fun j ↦ by
    let t0 := (inferInstance : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℂ))
    have h1 : @Continuous (Matrix (Fin 3) (Fin 3) ℂ) ℂ t0 _ (fun M ↦ M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    have h1' : Continuous (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M i j) := by
      simpa [t0, Matrix.linftyOpTopologicalSpace_eq] using h1
    exact h1'.comp continuous_fst
  exact (((h_entry 0).mul ((continuous_apply 0).comp continuous_snd)).add
    ((h_entry 1).mul ((continuous_apply 1).comp continuous_snd))).add
    ((h_entry 2).mul ((continuous_apply 2).comp continuous_snd))

private theorem extend_halfLine_Iic {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ} (hA : Continuous A)
    {y : ℝ → Fin 3 → ℂ} {y_minus : Fin 3 → ℂ}
    (hy_deriv : ∀ z < 0, HasDerivAt y (A z *ᵥ y z) z)
    (hy_lim : Tendsto y (𝓝[<] 0) (𝓝 y_minus)) :
    ∀ z ≤ 0, HasDerivWithinAt (fun u ↦ if u < 0 then y u else y_minus)
      (A z *ᵥ (if z < 0 then y z else y_minus)) (Set.Iic 0) z := by
  set Y_neg : ℝ → Fin 3 → ℂ := fun u ↦ if u < 0 then y u else y_minus
  intro z hz
  rcases lt_or_eq_of_le hz with hlt | rfl
  · have hev : Y_neg =ᶠ[𝓝 z] y := by
      filter_upwards [Iio_mem_nhds hlt] with u (hu : u < 0); exact ite_eq_left hu
    rw [ite_eq_left hlt]
    exact ((hy_deriv z hlt).congr_of_eventuallyEq hev).hasDerivWithinAt
  · have hdiff_Iio : DifferentiableOn ℝ Y_neg (Set.Iio 0) := fun u (hu : u < 0) ↦ by
      have hev : Y_neg =ᶠ[𝓝 u] y := by
        filter_upwards [Iio_mem_nhds hu] with x (hx : x < 0); exact ite_eq_left hx
      exact ((hy_deriv u hu).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
    have hcont_0 : ContinuousWithinAt Y_neg (Set.Iio 0) 0 := by
      rw [ContinuousWithinAt, show Y_neg 0 = y_minus from ite_eq_right (lt_irrefl 0)]
      exact hy_lim.congr' (by
        filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0); exact (ite_eq_left hu).symm)
    have hderiv_lim : Tendsto (fun u ↦ deriv Y_neg u) (𝓝[<] 0)
        (𝓝 (A 0 *ᵥ (if (0 : ℝ) < 0 then y 0 else y_minus))) := by
      rw [ite_eq_right (lt_irrefl 0)]
      have hAy_lim : Tendsto (fun u ↦ A u *ᵥ y u) (𝓝[<] 0) (𝓝 (A 0 *ᵥ y_minus)) :=
        (continuous_mulVec_three.continuousAt.tendsto).comp
          ((hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hy_lim)
      refine hAy_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0)
      have hev : Y_neg =ᶠ[𝓝 u] y := by
        filter_upwards [Iio_mem_nhds hu] with x (hx : x < 0); exact ite_eq_left hx
      exact (((hy_deriv u hu).congr_of_eventuallyEq hev).deriv).symm
    exact hasDerivWithinAt_Iic_of_tendsto_deriv hdiff_Iio hcont_0 self_mem_nhdsWithin hderiv_lim

private theorem continuous_constDensityMatrix (α s κ : ℝ) (ζ : ℂ) :
    Continuous (constDensityMatrix α s κ ζ) := by
  let t0 := (inferInstance : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℂ))
  have hc : @Continuous ℝ (Matrix (Fin 3) (Fin 3) ℂ) _ t0 (constDensityMatrix α s κ ζ) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [constDensityMatrix_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] <;>
      first
      | exact continuous_const
      | exact (Complex.continuous_ofReal.comp
          ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const _))).sub
            continuous_const)).div_const _
  simpa [t0, Matrix.linftyOpTopologicalSpace_eq] using hc

/-- Open-half-line boundedness uniqueness on $(-\infty, 0)$ for S2: for $1 < s, \kappa > 0,
\mathrm{Re}(\zeta) > 0$, if $y$ solves
$y' = \mathrm{constDensityMatrix}(\alpha, s, \kappa, \zeta, z) *ᵥ y$ on $(-\infty, 0)$, admits a
left limit $y_-$ at $0^-$, and is bounded on $(-\infty, 0)$, then $y = \mathrm{negHalfLineSolS2}
(\alpha, s, \kappa, \zeta, C_1, C_2)$ on $(-\infty, 0)$ and $y_- = \mathrm{negHalfLineSolS2}
(\alpha, s, \kappa, \zeta, C_1, C_2, 0)$ for some $C_1, C_2 \in \mathbb{C}$. -/
theorem exists_eq_negHalfLineSolS2_of_tendsto_zero_left_bdd {α s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ)
    {ζ : ℂ} (hζ : 0 < ζ.re) {y : ℝ → Fin 3 → ℂ} {y_minus : Fin 3 → ℂ}
    (hy : ∀ z < 0, HasDerivAt y (constDensityMatrix α s κ ζ z *ᵥ y z) z)
    (hy_lim : Tendsto y (𝓝[<] 0) (𝓝 y_minus))
    (hbdd : ∃ B : ℝ, ∀ z < 0, ‖y z‖ ≤ B) :
    ∃ C₁ C₂ : ℂ,
      y_minus = negHalfLineSolS2 α s κ ζ C₁ C₂ 0 ∧
      ∀ z < 0, y z = negHalfLineSolS2 α s κ ζ C₁ C₂ z := by
  set Y_neg : ℝ → Fin 3 → ℂ := fun u ↦ if u < 0 then y u else y_minus
  have hY_deriv := extend_halfLine_Iic (continuous_constDensityMatrix α s κ ζ) hy hy_lim
  obtain ⟨B, hB⟩ := hbdd
  have hY_bdd : ∃ B_Y : ℝ, ∀ z ≤ 0, ‖Y_neg z‖ ≤ B_Y := by
    refine ⟨max B ‖y_minus‖, fun z hz ↦ ?_⟩
    dsimp [Y_neg]
    rcases lt_or_eq_of_le hz with hlt | rfl
    · rw [ite_eq_left hlt]; exact (hB z hlt).trans (le_max_left _ _)
    · rw [ite_eq_right (lt_irrefl 0)]; exact le_max_right _ _
  obtain ⟨C₁, C₂, hY_eq⟩ := exists_eq_negHalfLineSolS2_of_bdd hs hκ hζ hY_deriv hY_bdd
  refine ⟨C₁, C₂, ?_, fun z hz ↦ ?_⟩
  · simpa [Y_neg] using hY_eq 0 le_rfl
  · have h := hY_eq z hz.le
    simpa [Y_neg, ite_eq_left hz] using h

/-- Open-half-line $L^2(-\infty, 0)$ uniqueness on $(-\infty, 0)$ for S2: for $1 < s, \kappa > 0,
\mathrm{Re}(\zeta) > 0$, if $y \in L^2(-\infty, 0)$ solves
$y' = \mathrm{constDensityMatrix}(\alpha, s, \kappa, \zeta, z) *ᵥ y$ on $(-\infty, 0)$ and admits
a left limit $y_-$ at $0^-$, then $y = \mathrm{negHalfLineSolS2}(\alpha, s, \kappa, \zeta, C_1,
C_2)$ on $(-\infty, 0)$ and $y_- = \mathrm{negHalfLineSolS2}(\alpha, s, \kappa, \zeta, C_1, C_2,
0)$ for some $C_1, C_2 \in \mathbb{C}$. -/
theorem exists_eq_negHalfLineSolS2_of_tendsto_zero_left_memLp {α s κ : ℝ} (hs : 1 < s)
    (hκ : 0 < κ) {ζ : ℂ} (hζ : 0 < ζ.re) {y : ℝ → Fin 3 → ℂ} {y_minus : Fin 3 → ℂ}
    (hy : ∀ z < 0, HasDerivAt y (constDensityMatrix α s κ ζ z *ᵥ y z) z)
    (hy_lim : Tendsto y (𝓝[<] 0) (𝓝 y_minus))
    (hLp : MemLp y 2 (volume.restrict (Set.Iio 0))) :
    ∃ C₁ C₂ : ℂ,
      y_minus = negHalfLineSolS2 α s κ ζ C₁ C₂ 0 ∧
      ∀ z < 0, y z = negHalfLineSolS2 α s κ ζ C₁ C₂ z := by
  set Y_neg : ℝ → Fin 3 → ℂ := fun u ↦ if u < 0 then y u else y_minus
  have hY_deriv := extend_halfLine_Iic (continuous_constDensityMatrix α s κ ζ) hy hy_lim
  have hY_Lp : MemLp Y_neg 2 (volume.restrict (Set.Iio 0)) := by
    refine hLp.ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with u (hu : u < 0)
    exact (ite_eq_left hu).symm
  obtain ⟨C₁, C₂, hY_eq⟩ := exists_eq_negHalfLineSolS2_of_memLp hs hκ hζ hY_deriv hY_Lp
  refine ⟨C₁, C₂, ?_, fun z hz ↦ ?_⟩
  · simpa [Y_neg] using hY_eq 0 le_rfl
  · have h := hY_eq z hz.le
    simpa [Y_neg, ite_eq_left hz] using h

/-! ### 2. Linear Independence and Wronskian Span Characterization for S2 Interface Vectors -/

/-- When $\zeta \neq 0$, `evansVecXMinusS2 α s κ` and `evansVecYMinusS2 s κ ζ` are linearly
independent: $C_1 X^-(0) + C_2 Y^-(0, \zeta) = 0 \implies C_1 = 0 \wedge C_2 = 0$. -/
theorem eq_zero_of_smul_evansVecMinusS2_eq_zero {α s κ : ℝ} {ζ C₁ C₂ : ℂ} (hζ : ζ ≠ 0)
    (hsum : C₁ • evansVecXMinusS2 α s κ + C₂ • evansVecYMinusS2 s κ ζ = 0) :
    C₁ = 0 ∧ C₂ = 0 := by
  have h2 := congrFun hsum 2
  rw [evansVecXMinusS2_def, evansVecYMinusS2_def] at h2
  simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, smul_eq_mul, mul_one, mul_zero, add_zero, Pi.zero_apply] at h2
  have h1 := congrFun hsum 1
  rw [h2, zero_smul, zero_add, evansVecYMinusS2_def] at h1
  simp only [Fin.isValue, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul,
    Pi.zero_apply] at h1
  exact ⟨h2, (mul_eq_zero.mp h1).resolve_right (mul_ne_zero two_ne_zero hζ)⟩

/-- Linear-algebraic Wronskian span characterization for the S2 interface vectors: for
$\zeta \neq 0$ and any $v \in \mathbb{C}^3$, the $3 \times 3$ column determinant
$\det [v, X^-(0), Y^-(0, \zeta)]$ vanishes if and only if $v$ lies in the complex linear span of
`evansVecXMinusS2 α s κ` and `evansVecYMinusS2 s κ ζ`. -/
theorem det_evansColsS2_eq_zero_iff_mem_span {α s κ : ℝ} {ζ : ℂ} (hζ : ζ ≠ 0)
    (v : Fin 3 → ℂ) :
    Matrix.det (Matrix.of ![v, evansVecXMinusS2 α s κ, evansVecYMinusS2 s κ ζ])ᵀ = 0 ↔
      ∃ C₁ C₂ : ℂ, v = C₁ • evansVecXMinusS2 α s κ + C₂ • evansVecYMinusS2 s κ ζ := by
  set M := (Matrix.of ![v, evansVecXMinusS2 α s κ, evansVecYMinusS2 s κ ζ])ᵀ
  rw [← Matrix.exists_mulVec_eq_zero_iff (M := M)]
  constructor
  · rintro ⟨w, hw_ne, hw0⟩
    have hcomb : w 0 • v + w 1 • evansVecXMinusS2 α s κ + w 2 • evansVecYMinusS2 s κ ζ = 0 := by
      ext i
      have hi := congrFun hw0 i
      simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at hi
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination hi
    have hw0_ne : w 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add] at hcomb
      obtain ⟨hw1, hw2⟩ := eq_zero_of_smul_evansVecMinusS2_eq_zero hζ hcomb
      apply hw_ne
      ext j; fin_cases j <;> assumption
    refine ⟨-(w 1 / w 0), -(w 2 / w 0), ?_⟩
    ext i
    have hi := congrFun hcomb i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    field_simp [hw0_ne]
    linear_combination hi
  · rintro ⟨C₁, C₂, hv⟩
    refine ⟨![1, -C₁, -C₂], fun h0 ↦ one_ne_zero (congrFun h0 0), ?_⟩
    ext i
    have hi := congrFun hv i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
    linear_combination hi

/-! ### 3. Reflected Riesz Projector 1D Range for `asymptoticMatrixS2Plus` -/

/-- For all $s, \kappa \in \mathbb{R}$ and $\zeta \in \mathbb{C}$, `asymptoticEigvecS2 s κ ζ` is
nonzero because its middle entry equals $1$. -/
theorem asymptoticEigvecS2_ne_zero (s κ : ℝ) (ζ : ℂ) :
    asymptoticEigvecS2 s κ ζ ≠ 0 := by
  intro h0
  have h1 := congrFun h0 1
  rw [asymptoticEigvecS2_def, asymptoticEigvecS1_def] at h1
  by_cases hζ : ζ = 0 <;> simp [hζ] at h1

private theorem matrix_sub_smul_comm_three (M₀ : Matrix (Fin 3) (Fin 3) ℂ) (a b : ℂ) :
    (M₀ - a • 1) * (M₀ - b • 1) = (M₀ - b • 1) * (M₀ - a • 1) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  ring

private theorem cubic_neg_eq_zero_three {M₀ : Matrix (Fin 3) (Fin 3) ℂ} {μ₁ μ₂ μ₃ : ℂ}
    (hcubic : (M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1) = 0) :
    (-M₀ - (-μ₃) • 1) * (-M₀ - (-μ₁) • 1) * (-M₀ - (-μ₂) • 1) = 0 := by
  have h1 : -M₀ - (-μ₃) • 1 = -(M₀ - μ₃ • 1) := by rw [neg_smul, sub_neg_eq_add]; abel
  have h2 : -M₀ - (-μ₁) • 1 = -(M₀ - μ₁ • 1) := by rw [neg_smul, sub_neg_eq_add]; abel
  have h3 : -M₀ - (-μ₂) • 1 = -(M₀ - μ₂ • 1) := by rw [neg_smul, sub_neg_eq_add]; abel
  rw [h1, h2, h3]
  calc (-(M₀ - μ₃ • 1) * -(M₀ - μ₁ • 1)) * -(M₀ - μ₂ • 1)
      = -((M₀ - μ₃ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₂ • 1)) := by
          rw [neg_mul_neg, mul_neg]
    _ = -((M₀ - μ₂ • 1) * (M₀ - μ₁ • 1) * (M₀ - μ₃ • 1)) := by
          congr 1
          rw [mul_assoc, matrix_sub_smul_comm_three M₀ μ₁ μ₂, ← mul_assoc,
            matrix_sub_smul_comm_three M₀ μ₃ μ₂, mul_assoc,
            matrix_sub_smul_comm_three M₀ μ₃ μ₁, ← mul_assoc]
    _ = 0 := by rw [hcubic, neg_zero]

private lemma spatialEigMinus3_ne_zero_of_s2_all {s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ) (ζ : ℂ) :
    spatialEigMinus3 s κ ζ ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  rw [Complex.zero_re] at hre
  have hneg : (spatialEigMinus3 s κ ζ).re < 0 := by
    rw [re_spatialEigMinus3]
    exact div_neg_of_neg_of_pos (by linarith [principalSqrt_re_nonneg (spectralDisc s κ ζ)])
      (by positivity)
  exact hneg.ne hre

private lemma spatialEigMinus3_denom3_ne_zero_of_s2 {s κ : ℝ} (hs : 1 < s) {ζ : ℂ}
    (hζ : ζ ∈ evansDomain (-s) κ) :
    ζ + 1 - (s : ℂ) * spatialEigMinus3 s κ ζ ≠ 0 := by
  intro h0
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h1 : (ζ + 1) / (s : ℂ) = spatialEigMinus3 s κ ζ := by
    rw [div_eq_iff hsc]
    linear_combination h0
  have hre := congrArg Complex.re h1
  rw [show ((ζ + 1) / (s : ℂ)).re = -((spatialEigMinus1 (-s) ζ).re) by
    rw [re_spatialEigMinus1, Complex.div_ofReal_re, Complex.add_re, Complex.one_re]; ring] at hre
  have heq : (spatialEigMinus1 (-s) ζ).re = (spatialEigMinus2 (-s) κ ζ).re := by
    rw [spatialEigMinus2_neg, Complex.neg_re]; linarith
  rw [mem_evansDomain_iff, max_lt_iff] at hζ
  linarith [hζ.1]

/-- For $1 < s$, $\kappa > 0$, and $\zeta \in \mathrm{evansDomain}\ (-s)\ \kappa$, the range of
the reflected spectral projector `rieszProjTwo (-asymptoticMatrixS2Plus s κ ζ) (-spatialEigMinus1 s
ζ) (-spatialEigMinus3 s κ ζ) (-spatialEigMinus2 s κ ζ)` is spanned by
`asymptoticEigvecS2 s κ ζ`. -/
theorem rieszProjTwo_neg_asymptoticMatrixS2Plus_range {s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ)
    {ζ : ℂ} (hζ : ζ ∈ evansDomain (-s) κ) (w : Fin 3 → ℂ) :
    ∃ c : ℂ,
      rieszProjTwo (-asymptoticMatrixS2Plus s κ ζ) (-spatialEigMinus1 s ζ)
          (-spatialEigMinus3 s κ ζ) (-spatialEigMinus2 s κ ζ) *ᵥ w =
        c • asymptoticEigvecS2 s κ ζ := by
  have hs0 : s ≠ 0 := by linarith
  have hcubic := cubic_neg_eq_zero_three (cubic_asymptoticMatrixMinus_eq_zero hκ.ne' hs0 ζ)
  rw [asymptoticMatrixS2Plus_eq]
  set P := rieszProjTwo (-asymptoticMatrixMinus s κ ζ) (-spatialEigMinus1 s ζ)
    (-spatialEigMinus3 s κ ζ) (-spatialEigMinus2 s κ ζ)
  set y : Fin 3 → ℂ := P *ᵥ w
  have hy : asymptoticMatrixMinus s κ ζ *ᵥ y = spatialEigMinus3 s κ ζ • y := by
    have hL := (mul_rieszProjTwo_eq_smul hcubic).1
    have hneg : (-asymptoticMatrixMinus s κ ζ) *ᵥ y = (-spatialEigMinus3 s κ ζ) • y := by
      dsimp [y]
      rw [Matrix.mulVec_mulVec, hL, Matrix.smul_mulVec]
    rw [Matrix.neg_mulVec, neg_smul] at hneg
    exact neg_inj.mp hneg
  have hμ3_ne := spatialEigMinus3_ne_zero_of_s2_all hs hκ ζ
  have hden_ne := spatialEigMinus3_denom3_ne_zero_of_s2 hs hζ
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have hy0 := congrFun hy 0
  have hy2 := congrFun hy 2
  rw [asymptoticMatrixMinus_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hy0 hy2
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, zero_add,
    Pi.smul_apply, smul_eq_mul] at hy0 hy2
  refine ⟨y 1, ?_⟩
  rw [asymptoticEigvecS2_eq_nonsingular hs hκ ζ]
  ext i
  fin_cases i
  · change y 0 = y 1 * (-1 / ((κ : ℂ) * spatialEigMinus3 s κ ζ))
    have h0' : -1 / (κ : ℂ) * y 1 = spatialEigMinus3 s κ ζ * y 0 := hy0
    have hy0'' : y 0 = -(y 1 / ((κ : ℂ) * spatialEigMinus3 s κ ζ)) := by
      field_simp [hκc, hμ3_ne] at h0' ⊢
      linear_combination -h0'
    rw [hy0'']; ring
  · simp
  · change y 2 = y 1 * (1 / (ζ + 1 - (s : ℂ) * spatialEigMinus3 s κ ζ))
    have h2' : -1 / (s : ℂ) * y 1 + (ζ + 1) / (s : ℂ) * y 2 =
        spatialEigMinus3 s κ ζ * y 2 := hy2
    field_simp [hsc, hden_ne] at h2' ⊢
    linear_combination h2'

end Papers.arxiv_2103_00756

end
