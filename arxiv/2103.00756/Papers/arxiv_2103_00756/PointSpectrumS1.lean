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

public import Papers.arxiv_2103_00756.EvansFunctionS1

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Positive-Half-Line Uniqueness and Two-Way Point-Spectrum Characterization for Wave S1

This module proves under standard Lean axioms positive-half-line mode uniqueness on $[0, \infty)$
and the two-way ($L^2(\mathbb{R})$ and globally bounded) point-spectrum characterization of the
Evans function `evansFunctionS1` for $\mathrm{Re}(\zeta) > 0$, from Nizhum Rahman,
Robert Marangell, and Dietmar Oelz, *Classification and stability analysis of polarising and
depolarising travelling wave solutions for a model of collective cell migration*
(`arXiv:2103.00756v1`), Section 5.3.

## Main declarations

- **Positive-half-line S1 uniqueness on $[0, \infty)$**:
  `exists_eq_posHalfLineSolS1_of_bdd`,
  `exists_eq_posHalfLineSolS1_of_memLp`.
- **Two-way point-spectrum characterization ($\mathrm{Re}(\zeta) > 0$)**:
  `eq_zero_of_smul_evansVecPlusS1_eq_zero`,
  `evansFunctionS1_eq_zero_iff_mem_span`,
  `IsSmoothHalfLineEigenmodeS1`,
  `isSmoothHalfLineEigenmodeS1_def`,
  `gluedEigenmodeS1`,
  `evansFunctionS1_eq_zero_iff_exists_memLp_eigenmode`,
  `evansFunctionS1_eq_zero_iff_exists_bdd_eigenmode`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2103.00756v1`):
- Section 5.3 (``, `lines 475–618`, ``):
  positive-half-line mode uniqueness on $z > 0$ (`\eqref{eqevan1}`–`\eqref{eqevan3}`) and two-way
  equivalence between Evans-function zeros $D_{\mathrm{S1}}(\alpha, \kappa, \zeta) = 0$ and
  nontrivial $L^2(\mathbb{R})$ / bounded eigenmodes satisfying the interface jump condition
  `\eqref{eq12}`.

## Formalization Notes

None in Section 5.3.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2103_00756

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-! ### 1. Positive-Half-Line Uniqueness on $[0, \infty)$ for Wave S1 -/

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

/-- Every solution of the upper-left $2 \times 2$ block ODE $w' = B_{\mathrm{pos}}(\zeta) *ᵥ w$ on
$[0, \infty)$ that is bounded on $[0, \infty)$ for $s < 0, \kappa > 0, \mathrm{Re}(\zeta) > 0$
equals $C_3 e^{\mu_3^+(\zeta) z} \mathrm{posMode2VecS1}(s, \kappa, \zeta)$ for some $C_3 \in
\mathbb{C}$. -/
private theorem exists_eq_posMode2VecS1_of_bdd {s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) {w : ℝ → Fin 2 → ℂ}
    (hw : ∀ z ≥ 0, HasDerivWithinAt w (posBlock2x2 s κ ζ *ᵥ w z) (Set.Ici 0) z)
    (hbdd : ∃ B : ℝ, ∀ z ≥ 0, ‖w z‖ ≤ B) :
    ∃ C₃ : ℂ, ∀ z ≥ 0,
      w z = C₃ • (Complex.exp (spatialEigPlus3 s κ ζ * (z : ℂ)) • posMode2VecS1 s κ ζ) := by
  have hs0 : s ≠ 0 := hs.ne
  have hs1 : s ≠ 1 := by linarith
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hζ; exact lt_irrefl 0 hζ
  set B_mat := posBlock2x2 s κ ζ
  set μ₂ := spatialEigPlus2 s κ ζ
  set μ₃ := spatialEigPlus3 s κ ζ
  have hμ2_pos : 0 < μ₂.re := re_spatialEigPlus2_pos_of_s1 hs hκ ζ
  let u : ℝ → Fin 2 → ℂ := fun z ↦
    Complex.exp (-μ₂ * (z : ℂ)) • ((B_mat - μ₃ • 1) *ᵥ w z)
  have hu_deriv : ∀ z ≥ 0, HasDerivWithinAt u 0 (Set.Ici 0) z := fun z hz ↦ by
    have hexp : HasDerivWithinAt (fun t : ℝ ↦ Complex.exp (-μ₂ * (t : ℂ)))
        (-μ₂ * Complex.exp (-μ₂ * (z : ℂ))) (Set.Ici 0) z :=
      (hasDerivAt_complex_exp_mul (-μ₂) z).hasDerivWithinAt
    let L : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
      ((B_mat - μ₃ • 1).mulVecLin).restrictScalars ℝ |>.toContinuousLinearMap
    have hLw : HasDerivWithinAt (fun t ↦ (B_mat - μ₃ • 1) *ᵥ w t)
        ((B_mat - μ₃ • 1) *ᵥ (B_mat *ᵥ w z)) (Set.Ici 0) z := by
      have hc := L.hasFDerivAt.comp_hasDerivWithinAt z (hw z hz)
      exact (hc.congr (fun _ _ ↦ rfl) rfl)
    refine (hexp.smul hLw).congr_deriv ?_
    have hch := posBlock2x2_cayley_hamilton hs0 hs1 hκ.ne' ζ
    have hcomm : (B_mat - μ₃ • 1) * (B_mat - μ₂ • 1) = 0 := by
      calc (B_mat - μ₃ • 1) * (B_mat - μ₂ • 1)
          = (B_mat - μ₂ • 1) * (B_mat - μ₃ • 1) := by
              simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
              ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
                smul_eq_mul]; ring
        _ = 0 := hch
    have hBw : (B_mat - μ₃ • 1) *ᵥ (B_mat *ᵥ w z) = μ₂ • ((B_mat - μ₃ • 1) *ᵥ w z) := by
      have h0 : (B_mat - μ₃ • 1) *ᵥ ((B_mat - μ₂ • 1) *ᵥ w z) = 0 := by
        rw [Matrix.mulVec_mulVec, hcomm, Matrix.zero_mulVec]
      rw [show (B_mat - μ₂ • 1) *ᵥ w z = B_mat *ᵥ w z - μ₂ • w z by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]] at h0
      rwa [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at h0
    rw [hBw]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
  have hu_const : ∀ z ≥ 0, u z = u 0 := fun z hz ↦
    (convex_Ici 0).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hu_deriv t ht).differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hu_deriv t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 t ht)]
        ext; simp)
      hz le_rfl
  obtain ⟨B_bound, hB_bound⟩ := hbdd
  have hu0_zero : u 0 = 0 := by
    have htend0 : Tendsto u atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      let K_B : ℝ := ‖B_mat - μ₃ • 1‖ * max B_bound 0
      have hexp0 : Tendsto (fun z : ℝ ↦ K_B * Real.exp (-μ₂.re * z)) atTop (𝓝 0) := by
        have hlin : Tendsto (fun z : ℝ ↦ z * (-μ₂.re)) atTop atBot :=
          tendsto_id.atTop_mul_const_of_neg (neg_lt_zero.mpr hμ2_pos)
        simpa [mul_comm] using (Real.tendsto_exp_atBot.comp hlin).const_mul K_B
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp0
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
      rw [sub_zero]
      dsimp [u]
      rw [norm_smul, norm_exp_mul_ofReal, Complex.neg_re]
      have h1 : ‖(B_mat - μ₃ • 1) *ᵥ w z‖ ≤ K_B :=
        (Matrix.linfty_opNorm_mulVec _ _).trans
          (mul_le_mul_of_nonneg_left ((hB_bound z hz).trans (le_max_left _ _)) (norm_nonneg _))
      simpa [mul_comm] using mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have hconst_top : Tendsto u atTop (𝓝 (u 0)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
        exact (hu_const z hz).symm)
    exact tendsto_nhds_unique hconst_top htend0
  have hBw_μ3 : ∀ z ≥ 0, B_mat *ᵥ w z = μ₃ • w z := fun z hz ↦ by
    have huz : u z = 0 := (hu_const z hz).trans hu0_zero
    dsimp [u] at huz
    have hvec0 : (B_mat - μ₃ • 1) *ᵥ w z = 0 :=
      (smul_eq_zero.mp huz).resolve_left (Complex.exp_ne_zero _)
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hvec0
  let v : ℝ → Fin 2 → ℂ := fun z ↦ Complex.exp (-μ₃ * (z : ℂ)) • w z
  have hv_deriv : ∀ z ≥ 0, HasDerivWithinAt v 0 (Set.Ici 0) z := fun z hz ↦ by
    have hexp : HasDerivWithinAt (fun t : ℝ ↦ Complex.exp (-μ₃ * (t : ℂ)))
        (-μ₃ * Complex.exp (-μ₃ * (z : ℂ))) (Set.Ici 0) z :=
      (hasDerivAt_complex_exp_mul (-μ₃) z).hasDerivWithinAt
    refine (hexp.smul (hw z hz)).congr_deriv ?_
    rw [hBw_μ3 z hz]
    ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
  have hv_const : ∀ z ≥ 0, v z = v 0 := fun z hz ↦
    (convex_Ici 0).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hv_deriv t ht).differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hv_deriv t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 t ht)]
        ext; simp)
      hz le_rfl
  have hw0_eig : B_mat *ᵥ w 0 = μ₃ • w 0 := hBw_μ3 0 le_rfl
  set C₃ : ℂ := w 0 1 / (2 * ζ)
  have hw0_vec : w 0 = C₃ • posMode2VecS1 s κ ζ := by
    have hrow0 := congrFun hw0_eig 0
    have hvec0 := congrFun (posBlock2x2_mulVec_posMode2VecS1 hs0 hs1 hκ.ne' ζ) 0
    simp only [B_mat, posBlock2x2_def, posMode2VecS1_def, Matrix.mulVec, dotProduct,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Pi.smul_apply,
      smul_eq_mul, zero_mul, zero_add] at hrow0 hvec0
    have hμ3_ne : μ₃ ≠ 0 := fun h0 ↦ by
      have hre := re_spatialEigPlus3_neg_of_s1 hs hκ hζ
      dsimp [μ₃] at h0; rw [h0, Complex.zero_re] at hre; exact lt_irrefl 0 hre
    have h2ζ_ne : 2 * ζ ≠ 0 := mul_ne_zero two_ne_zero hζ_ne
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, posMode2VecS1_def, Matrix.cons_val_zero,
        smul_eq_mul]
      apply mul_left_cancel₀ hμ3_ne
      dsimp [μ₃] at hrow0 ⊢
      rw [← hrow0, mul_left_comm, ← hvec0]
      dsimp [C₃]
      field_simp [h2ζ_ne]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, posMode2VecS1_def, Matrix.cons_val_one,
        Matrix.cons_val_zero, smul_eq_mul]
      dsimp [C₃]
      exact (div_mul_cancel₀ (w 0 1) h2ζ_ne).symm
  refine ⟨C₃, fun z hz ↦ ?_⟩
  have hvz := hv_const z hz
  dsimp [v] at hvz
  rw [mul_zero, Complex.exp_zero, one_smul, hw0_vec] at hvz
  calc w z
      = Complex.exp (μ₃ * (z : ℂ)) • (Complex.exp (-μ₃ * (z : ℂ)) • w z) := by
          rw [smul_smul, ← Complex.exp_add, show μ₃ * (z : ℂ) + -μ₃ * (z : ℂ) = 0 by ring,
            Complex.exp_zero, one_smul]
    _ = Complex.exp (μ₃ * (z : ℂ)) • (C₃ • posMode2VecS1 s κ ζ) := by rw [hvz]
    _ = C₃ • (Complex.exp (μ₃ * (z : ℂ)) • posMode2VecS1 s κ ζ) := smul_comm _ _ _

/-- **Boundedness uniqueness on $[0, \infty)$ for S1**: for $s < 0, \kappa > 0,
\mathrm{Re}(\zeta) > 0$, every solution $Y$ on $[0, \infty)$ of $Y' = A_{\mathrm{pos}}(z, \zeta)
*ᵥ Y$ that is bounded on $[0, \infty)$ equals `posHalfLineSolS1 α s κ ζ C₁ C₃` for some constants
$C_1, C_3 \in \mathbb{C}$. -/
theorem exists_eq_posHalfLineSolS1_of_bdd {α s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) {Y : ℝ → Fin 3 → ℂ}
    (hY : ∀ z ≥ 0, HasDerivWithinAt Y (constDensityMatrix α s κ ζ z *ᵥ Y z) (Set.Ici 0) z)
    (hbdd : ∃ B : ℝ, ∀ z ≥ 0, ‖Y z‖ ≤ B) :
    ∃ C₁ C₃ : ℂ, ∀ z ≥ 0, Y z = posHalfLineSolS1 α s κ ζ C₁ C₃ z := by
  have hs0 : s ≠ 0 := hs.ne
  have hs1 : s ≠ 1 := by linarith
  let w : ℝ → Fin 2 → ℂ := fun z ↦ ![Y z 0, Y z 1]
  have hw_deriv : ∀ z ≥ 0, HasDerivWithinAt w (posBlock2x2 s κ ζ *ᵥ w z) (Set.Ici 0) z := by
    intro z hz
    rw [hasDerivWithinAt_pi]
    have hYz := hasDerivWithinAt_pi.mp (hY z hz)
    intro j; fin_cases j
    · refine ((hYz 0).congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
      rw [constDensityMatrix_def, posBlock2x2_def]
      simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
    · refine ((hYz 1).congr (fun _ _ ↦ rfl) rfl).congr_deriv ?_
      rw [constDensityMatrix_def, posBlock2x2_def]
      simp [w, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]
  obtain ⟨B, hB⟩ := hbdd
  have hw_bdd : ∃ B_w : ℝ, ∀ z ≥ 0, ‖w z‖ ≤ B_w := by
    refine ⟨max B 0, fun z hz ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (le_max_right B 0)]
    intro j; fin_cases j
    · exact (norm_le_pi_norm (Y z) 0).trans ((hB z hz).trans (le_max_left B 0))
    · exact (norm_le_pi_norm (Y z) 1).trans ((hB z hz).trans (le_max_left B 0))
  obtain ⟨C₃, hC₃⟩ := exists_eq_posMode2VecS1_of_bdd hs hκ hζ hw_deriv hw_bdd
  set C₁ : ℂ := Y 0 2
  refine ⟨C₁, C₃, ?_⟩
  let D : ℝ → Fin 3 → ℂ := Y - posHalfLineSolS1 α s κ ζ C₁ C₃
  have hD0_coord0 : ∀ z ≥ 0, D z 0 = 0 := fun z hz ↦ by
    have h := congrFun (hC₃ z hz) 0
    simp only [w, Fin.isValue, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h
    change Y z 0 - posHalfLineSolS1 α s κ ζ C₁ C₃ z 0 = 0
    rw [h, posHalfLineSolS1_def]
    simp only [Fin.isValue, Matrix.cons_val_zero]; ring
  have hD0_coord1 : ∀ z ≥ 0, D z 1 = 0 := fun z hz ↦ by
    have h := congrFun (hC₃ z hz) 1
    simp only [w, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply,
      posMode2VecS1_def, smul_eq_mul] at h
    change Y z 1 - posHalfLineSolS1 α s κ ζ C₁ C₃ z 1 = 0
    rw [h, posHalfLineSolS1_def]
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  let q : ℝ → ℂ := fun z ↦ Complex.exp (-spatialEigPlus1 s ζ * (z : ℂ)) * D z 2
  have hq0 : q 0 = 0 := by
    change Complex.exp (-spatialEigPlus1 s ζ * (0 : ℂ)) *
      (Y 0 2 - posHalfLineSolS1 α s κ ζ C₁ C₃ 0 2) = 0
    rw [posHalfLineSolS1_zero]
    simp [C₁]
  have hq_deriv : ∀ z ≥ 0, HasDerivWithinAt q 0 (Set.Ici 0) z := fun z hz ↦ by
    have hD_d : HasDerivWithinAt D (constDensityMatrix α s κ ζ z *ᵥ D z) (Set.Ici 0) z := by
      simpa only [D, Pi.sub_apply, Matrix.mulVec_sub] using (hY z hz).sub
        (hasDerivAt_posHalfLineSolS1 hs0 hs1 hκ.ne' ζ C₁ C₃ z).hasDerivWithinAt
    have hD2 := (hasDerivWithinAt_pi.mp hD_d) 2
    have hD2_val : (constDensityMatrix α s κ ζ z *ᵥ D z) 2 = spatialEigPlus1 s ζ * D z 2 := by
      rw [constDensityMatrix_def, spatialEigPlus1_def]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hD0_coord0 z hz, hD0_coord1 z hz]
    rw [hD2_val] at hD2
    have hexp : HasDerivWithinAt (fun t : ℝ ↦ Complex.exp (-spatialEigPlus1 s ζ * (t : ℂ)))
        (-spatialEigPlus1 s ζ * Complex.exp (-spatialEigPlus1 s ζ * (z : ℂ))) (Set.Ici 0) z :=
      (hasDerivAt_complex_exp_mul (-spatialEigPlus1 s ζ) z).hasDerivWithinAt
    exact (hexp.mul hD2).congr_deriv (by ring)
  have hq_const : ∀ z ≥ 0, q z = 0 := fun z hz ↦ by
    have heq := (convex_Ici 0).is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hq_deriv t ht).differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hq_deriv t ht).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 t ht)]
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

private theorem bdd_of_memLp_posHalfLine {α s κ : ℝ} (hs : s < 0) (ζ : ℂ)
    {Y : ℝ → Fin 3 → ℂ}
    (hY : ∀ z ≥ 0, HasDerivWithinAt Y (constDensityMatrix α s κ ζ z *ᵥ Y z) (Set.Ici 0) z)
    (hLp : MemLp Y 2 (volume.restrict (Set.Ioi 0))) :
    ∃ B : ℝ, ∀ z ≥ 0, ‖Y z‖ ≤ B := by
  have hs1_neg : s - 1 < 0 := by linarith
  let A_max : ℝ := ‖-(s : ℂ) ^ 3 / ((κ : ℂ) * ((s : ℂ) - 1) ^ 3)‖ +
    (‖(1 / (s : ℂ) - 1) * ζ‖ + ‖(s : ℂ) ^ 2 / ((κ : ℂ) * (1 - (s : ℂ)))‖) +
    ((|(α - 1) / (s - 1)| + 1) / |s - 1| + ‖(ζ + 1) / ((s : ℂ) - 1)‖) + 1
  have hA_pos : 0 < A_max := by positivity
  have hA_le : ∀ z ≥ 0, ‖constDensityMatrix α s κ ζ z‖ ≤ A_max := fun z hz ↦ by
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
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonneg_of_nonpos hz hs1_neg.le)
      have hnum : |(α - 1) / (s - 1) * Real.exp (z / (s - 1)) - 1| ≤ |(α - 1) / (s - 1)| + 1 := by
        have htri : |(α - 1) / (s - 1) * Real.exp (z / (s - 1)) - 1| ≤
            |(α - 1) / (s - 1) * Real.exp (z / (s - 1))| + |(-1 : ℝ)| := by
          simpa [sub_eq_add_neg] using abs_add_le ((α - 1) / (s - 1) * Real.exp (z / (s - 1))) (-1)
        have hmul : |(α - 1) / (s - 1) * Real.exp (z / (s - 1))| ≤ |(α - 1) / (s - 1)| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (abs_nonneg _) hexp1
        linarith [show |(-1 : ℝ)| = 1 by norm_num]
      exact div_le_div_of_nonneg_right hnum (abs_nonneg _)
    dsimp [A_max]
    linarith
  have hY_cont : ContinuousOn Y (Set.Ici 0) := fun z hz ↦ (hY z hz).continuousWithinAt
  have hsq_int : IntegrableOn (fun z : ℝ ↦ ‖Y z‖ ^ 2) (Set.Ioi 0) volume := by
    have h1 : MemLp (fun z : ℝ ↦ ‖Y z‖ ^ (2 : ℝ)) 1 (volume.restrict (Set.Ioi 0)) := by
      simpa using hLp.norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa [IntegrableOn] using memLp_one_iff_integrable.mp h1
  set I_tot : ℝ := ∫ z in Set.Ioi (0 : ℝ), ‖Y z‖ ^ 2
  have hI_nn : 0 ≤ I_tot := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _
  have hgron : ∀ z ≥ 0, ∀ u ∈ Set.Ioo z (z + 1), ‖Y z‖ ≤ Real.exp A_max * ‖Y u‖ := by
    intro z hz u ⟨hzu, huz1⟩
    set G : ℝ → Fin 3 → ℂ := fun t ↦ Y (u - t)
    have hG_cont : ContinuousOn G (Set.Icc 0 (u - z)) :=
      hY_cont.comp (continuous_const.sub continuous_id).continuousOn fun t ht ↦
        show 0 ≤ u - t by linarith [ht.1, ht.2]
    have hG_deriv : ∀ t ∈ Set.Ico (0 : ℝ) (u - z),
        HasDerivWithinAt G (-(constDensityMatrix α s κ ζ (u - t) *ᵥ G t)) (Set.Ici t) t := by
      intro t ht
      have hut_pos : 0 < u - t := by linarith [ht.2, hz]
      have hYt := (hY (u - t) hut_pos.le).hasDerivAt (Ici_mem_nhds hut_pos)
      have hsub : HasDerivAt (fun x : ℝ ↦ u - x) (-1) t := by
        convert (hasDerivAt_const t u).sub (hasDerivAt_id' t) using 1; ring
      have hscomp := (HasDerivAt.scomp t hYt hsub).hasDerivWithinAt (s := Set.Ici t)
      exact (hscomp.congr (fun _ _ ↦ rfl) rfl).congr_deriv (by simp [G])
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) (u - z),
        ‖-(constDensityMatrix α s κ ζ (u - t) *ᵥ G t)‖ ≤ A_max * ‖G t‖ + 0 := by
      intro t ht
      have hut_nn : 0 ≤ u - t := by linarith [ht.2, hz]
      rw [norm_neg, add_zero]
      exact (Matrix.linfty_opNorm_mulVec _ _).trans
        (mul_le_mul_of_nonneg_right (hA_le (u - t) hut_nn) (norm_nonneg _))
    have hgb := norm_le_gronwallBound_of_norm_deriv_right_le (K := A_max)
      hG_cont hG_deriv (le_refl ‖G 0‖) hbound (u - z) ⟨sub_nonneg.mpr hzu.le, le_rfl⟩
    rw [gronwallBound_ε0, sub_zero, show G (u - z) = Y z by simp [G], show G 0 = Y u by simp [G]]
      at hgb
    have hexp_le : Real.exp (A_max * (u - z)) ≤ Real.exp A_max :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [mul_comm] at hgb
    exact hgb.trans (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _))
  refine ⟨Real.exp A_max * Real.sqrt I_tot, fun z hz ↦ ?_⟩
  have hsq_le : ∀ u ∈ Set.Ioo z (z + 1), ‖Y z‖ ^ 2 * Real.exp (-2 * A_max) ≤ ‖Y u‖ ^ 2 := by
    intro u hu
    have hsq : ‖Y z‖ ^ 2 ≤ (Real.exp A_max * ‖Y u‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hgron z hz u hu) 2
    have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-2 * A_max)).le
    have hcancel : (Real.exp A_max * ‖Y u‖) ^ 2 * Real.exp (-2 * A_max) = ‖Y u‖ ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_comm (Real.exp (2 * A_max)), mul_assoc,
        ← Real.exp_add, show 2 * A_max + -2 * A_max = 0 by ring, Real.exp_zero, mul_one]
    linarith
  have hsub : Set.Ioo z (z + 1) ⊆ Set.Ioi 0 := fun u hu ↦ hz.trans_lt hu.1
  have hint_sub : IntegrableOn (fun u : ℝ ↦ ‖Y u‖ ^ 2) (Set.Ioo z (z + 1)) volume :=
    hsq_int.mono_set hsub
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ ‖Y z‖ ^ 2 * Real.exp (-2 * A_max))
      (Set.Ioo z (z + 1)) volume := integrableOn_const (by simp)
  have hmono1 := setIntegral_mono_on hconst_int hint_sub measurableSet_Ioo hsq_le
  have hmono2 : ∫ u in Set.Ioo z (z + 1), ‖Y u‖ ^ 2 ≤ I_tot :=
    setIntegral_mono_set hsq_int
      (Eventually.of_forall fun u ↦ sq_nonneg ‖Y u‖) hsub.eventuallySubset
  rw [show ∫ _ in Set.Ioo z (z + 1), ‖Y z‖ ^ 2 * Real.exp (-2 * A_max) =
      ‖Y z‖ ^ 2 * Real.exp (-2 * A_max) by simp] at hmono1
  have h1 : ‖Y z‖ ^ 2 * Real.exp (-2 * A_max) ≤ I_tot := hmono1.trans hmono2
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * A_max)).le
  have hc : Real.exp (-2 * A_max) * Real.exp (2 * A_max) = 1 := by
    rw [← Real.exp_add, show -2 * A_max + 2 * A_max = 0 by ring, Real.exp_zero]
  have hsq_bound : ‖Y z‖ ^ 2 ≤ (Real.exp A_max * Real.sqrt I_tot) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, Real.sq_sqrt hI_nn]
    calc ‖Y z‖ ^ 2 = ‖Y z‖ ^ 2 * (Real.exp (-2 * A_max) * Real.exp (2 * A_max)) := by
          rw [hc, mul_one]
      _ ≤ Real.exp (2 * A_max) * I_tot := by linarith
  by_contra! hlt
  linarith [pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 2 ≠ 0)]

/-- **$L^2(0, \infty)$ uniqueness on $[0, \infty)$ for S1**: for $s < 0, \kappa > 0,
\mathrm{Re}(\zeta) > 0$, every solution $Y \in L^2(0, \infty)$ of $Y' = A_{\mathrm{pos}}(z, \zeta)
*ᵥ Y$ on $[0, \infty)$ equals `posHalfLineSolS1 α s κ ζ C₁ C₃` for some $C_1, C_3 \in \mathbb{C}$.
-/
theorem exists_eq_posHalfLineSolS1_of_memLp {α s κ : ℝ} (hs : s < 0) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) {Y : ℝ → Fin 3 → ℂ}
    (hY : ∀ z ≥ 0, HasDerivWithinAt Y (constDensityMatrix α s κ ζ z *ᵥ Y z) (Set.Ici 0) z)
    (hLp : MemLp Y 2 (volume.restrict (Set.Ioi 0))) :
    ∃ C₁ C₃ : ℂ, ∀ z ≥ 0, Y z = posHalfLineSolS1 α s κ ζ C₁ C₃ z :=
  exists_eq_posHalfLineSolS1_of_bdd hs hκ hζ hY (bdd_of_memLp_posHalfLine hs ζ hY hLp)

/-! ### 2. Two-Way Point-Spectrum Characterization for Wave S1 -/

/-- When $\zeta \neq 0$, `evansVecXPlusS1 α s κ` and `evansVecYPlusS1 s κ ζ` are linearly
independent: $c_1 X^+(0) + c_3 Y^+(0, \zeta) = 0 \implies c_1 = 0 \wedge c_3 = 0$. -/
theorem eq_zero_of_smul_evansVecPlusS1_eq_zero {α s κ : ℝ} {ζ c₁ c₃ : ℂ} (hζ : ζ ≠ 0)
    (hsum : c₁ • evansVecXPlusS1 α s κ + c₃ • evansVecYPlusS1 s κ ζ = 0) :
    c₁ = 0 ∧ c₃ = 0 := by
  have h2 := congrFun hsum 2
  rw [evansVecXPlusS1_def, evansVecYPlusS1_def] at h2
  simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, smul_eq_mul, mul_one, mul_zero, add_zero, Pi.zero_apply] at h2
  have h1 := congrFun hsum 1
  rw [h2, zero_smul, zero_add, evansVecYPlusS1_def] at h1
  simp only [Fin.isValue, Pi.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul,
    Pi.zero_apply] at h1
  exact ⟨h2, (mul_eq_zero.mp h1).resolve_right (mul_ne_zero two_ne_zero hζ)⟩

/-- Linear-algebraic span characterization of `evansFunctionS1`: for $\zeta \neq 0$,
`evansFunctionS1 α κ ζ = 0` holds if and only if `evansVecXMinusS1 α κ ζ` is a complex linear
combination of `evansVecXPlusS1 α s₁ κ` and `evansVecYPlusS1 s₁ κ ζ`. -/
theorem evansFunctionS1_eq_zero_iff_mem_span {α κ : ℝ} {ζ : ℂ} (hζ : ζ ≠ 0) :
    evansFunctionS1 α κ ζ = 0 ↔
      ∃ C₁ C₃ : ℂ,
        evansVecXMinusS1 α κ ζ =
          C₃ • evansVecYPlusS1 (speedS1 α κ) κ ζ + C₁ • evansVecXPlusS1 α (speedS1 α κ) κ := by
  set M := (Matrix.of
    ![evansVecXMinusS1 α κ ζ,
      evansVecXPlusS1 α (speedS1 α κ) κ,
      evansVecYPlusS1 (speedS1 α κ) κ ζ])ᵀ
  rw [evansFunctionS1_def, ← Matrix.exists_mulVec_eq_zero_iff (M := M)]
  constructor
  · rintro ⟨w, hw_ne, hw0⟩
    have hcomb : w 0 • evansVecXMinusS1 α κ ζ +
        w 1 • evansVecXPlusS1 α (speedS1 α κ) κ +
        w 2 • evansVecYPlusS1 (speedS1 α κ) κ ζ = 0 := by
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
      obtain ⟨hw1, hw2⟩ := eq_zero_of_smul_evansVecPlusS1_eq_zero hζ hcomb
      apply hw_ne
      ext j; fin_cases j <;> assumption
    refine ⟨-(w 1 / w 0), -(w 2 / w 0), ?_⟩
    ext i
    have hi := congrFun hcomb i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    field_simp [hw0_ne]
    linear_combination hi
  · rintro ⟨C₁, C₃, hX⟩
    refine ⟨![1, -C₁, -C₃], fun h0 ↦ one_ne_zero (congrFun h0 0), ?_⟩
    ext i
    have hi := congrFun hX i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply]
    linear_combination hi

/-- Genuine open-half-line + distributional jump eigenmode predicate for the linearised S1 system
at spectral parameter $\zeta \in \mathbb{C}$ (`\eqref{final_A}` and `\eqref{eq12}`):
1. On $(-\infty, 0)$, $y'(z) = A_{\mathrm{S1},-}(z, \zeta) *ᵥ y(z)$;
2. On $(0, +\infty)$, $y'(z) = A_{\mathrm{pos}}(z, \zeta) *ᵥ y(z)$;
3. The one-sided limits $y^-$ at $0^-$ and $y^+$ at $0^+$ exist and satisfy $y^-_2 = y^+_2$
   (continuity of $\delta a$ across $z = 0$) and the distributional jump condition
   $y^+ - y^- = \mathrm{jumpVector}(s_1, \kappa, R_1(0), A_1'(0), y^+_2)$. -/
def IsSmoothHalfLineEigenmodeS1 (α κ : ℝ) (ζ : ℂ) (y : ℝ → Fin 3 → ℂ) : Prop :=
  (∀ z < 0, HasDerivAt y (evansGeneratorS1Neg α κ ζ z *ᵥ y z) z) ∧
  (∀ z > 0, HasDerivAt y (constDensityMatrix α (speedS1 α κ) κ ζ z *ᵥ y z) z) ∧
  ∃ y_minus y_plus : Fin 3 → ℂ,
    Tendsto y (𝓝[<] 0) (𝓝 y_minus) ∧
    Tendsto y (𝓝[>] 0) (𝓝 y_plus) ∧
    y_minus 2 = y_plus 2 ∧
    y_plus - y_minus =
      jumpVector (speedS1 α κ) κ (densityS1 α κ 0) (deriv (polarityS1 α κ) 0) (y_plus 2)

/-- Definitional unfolding of `IsSmoothHalfLineEigenmodeS1`. -/
theorem isSmoothHalfLineEigenmodeS1_def (α κ : ℝ) (ζ : ℂ) (y : ℝ → Fin 3 → ℂ) :
    IsSmoothHalfLineEigenmodeS1 α κ ζ y ↔
      (∀ z < 0, HasDerivAt y (evansGeneratorS1Neg α κ ζ z *ᵥ y z) z) ∧
      (∀ z > 0, HasDerivAt y (constDensityMatrix α (speedS1 α κ) κ ζ z *ᵥ y z) z) ∧
      ∃ y_minus y_plus : Fin 3 → ℂ,
        Tendsto y (𝓝[<] 0) (𝓝 y_minus) ∧
        Tendsto y (𝓝[>] 0) (𝓝 y_plus) ∧
        y_minus 2 = y_plus 2 ∧
        y_plus - y_minus =
          jumpVector (speedS1 α κ) κ (densityS1 α κ 0) (deriv (polarityS1 α κ) 0) (y_plus 2) :=
  Iff.rfl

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

private theorem extend_halfLine_Ici {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ} (hA : Continuous A)
    {y : ℝ → Fin 3 → ℂ} {y_plus : Fin 3 → ℂ}
    (hy_deriv : ∀ z > 0, HasDerivAt y (A z *ᵥ y z) z)
    (hy_lim : Tendsto y (𝓝[>] 0) (𝓝 y_plus)) :
    ∀ z ≥ 0, HasDerivWithinAt (fun u ↦ if 0 < u then y u else y_plus)
      (A z *ᵥ (if 0 < z then y z else y_plus)) (Set.Ici 0) z := by
  set Y_pos : ℝ → Fin 3 → ℂ := fun u ↦ if 0 < u then y u else y_plus
  intro z hz
  rcases lt_or_eq_of_le hz with hgt | rfl
  · have hev : Y_pos =ᶠ[𝓝 z] y := by
      filter_upwards [Ioi_mem_nhds hgt] with u (hu : 0 < u); exact ite_eq_left hu
    rw [ite_eq_left hgt]
    exact ((hy_deriv z hgt).congr_of_eventuallyEq hev).hasDerivWithinAt
  · have hdiff_Ioi : DifferentiableOn ℝ Y_pos (Set.Ioi 0) := fun u (hu : 0 < u) ↦ by
      have hev : Y_pos =ᶠ[𝓝 u] y := by
        filter_upwards [Ioi_mem_nhds hu] with x (hx : 0 < x); exact ite_eq_left hx
      exact ((hy_deriv u hu).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
    have hcont_0 : ContinuousWithinAt Y_pos (Set.Ioi 0) 0 := by
      rw [ContinuousWithinAt, show Y_pos 0 = y_plus from ite_eq_right (lt_irrefl 0)]
      exact hy_lim.congr' (by
        filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u); exact (ite_eq_left hu).symm)
    have hderiv_lim : Tendsto (fun u ↦ deriv Y_pos u) (𝓝[>] 0)
        (𝓝 (A 0 *ᵥ (if 0 < (0 : ℝ) then y 0 else y_plus))) := by
      rw [ite_eq_right (lt_irrefl 0)]
      have hAy_lim : Tendsto (fun u ↦ A u *ᵥ y u) (𝓝[>] 0) (𝓝 (A 0 *ᵥ y_plus)) :=
        (continuous_mulVec_three.continuousAt.tendsto).comp
          ((hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hy_lim)
      refine hAy_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
      have hev : Y_pos =ᶠ[𝓝 u] y := by
        filter_upwards [Ioi_mem_nhds hu] with x (hx : 0 < x); exact ite_eq_left hx
      exact (((hy_deriv u hu).congr_of_eventuallyEq hev).deriv).symm
    exact hasDerivWithinAt_Ici_of_tendsto_deriv hdiff_Ioi hcont_0 self_mem_nhdsWithin hderiv_lim

private theorem continuous_constDensityMatrix (α s κ : ℝ) (ζ : ℂ) :
    Continuous (constDensityMatrix α s κ ζ) := by
  let t0 := (inferInstance : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℂ))
  have hc : @Continuous ℝ (Matrix (Fin 3) (Fin 3) ℂ) _ t0 (constDensityMatrix α s κ ζ) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [constDensityMatrix_def, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact (Complex.continuous_ofReal.comp
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const _))).sub
          continuous_const)).div_const _
    · exact continuous_const
  simpa [t0, Matrix.linftyOpTopologicalSpace_eq] using hc

/-- Glued eigenmode constructed from `evansModeNegS1` on $(-\infty, 0)$ and `posHalfLineSolS1` on
$[0, \infty)$. -/
noncomputable def gluedEigenmodeS1 (α κ : ℝ) (ζ c_neg C₁ C₃ : ℂ) (z : ℝ) : Fin 3 → ℂ :=
  if z < 0 then c_neg • evansModeNegS1 α κ ζ z
  else posHalfLineSolS1 α (speedS1 α κ) κ ζ C₁ C₃ z

/-- Definitional unfolding of `gluedEigenmodeS1`. -/
theorem gluedEigenmodeS1_def (α κ : ℝ) (ζ c_neg C₁ C₃ : ℂ) (z : ℝ) :
    gluedEigenmodeS1 α κ ζ c_neg C₁ C₃ z =
      if z < 0 then c_neg • evansModeNegS1 α κ ζ z
      else posHalfLineSolS1 α (speedS1 α κ) κ ζ C₁ C₃ z := by rfl

private theorem isSmoothHalfLineEigenmodeS1_glued {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) {ζ c_neg C₁ C₃ : ℂ}
    (hmatch : c_neg • evansVecXMinusS1 α κ ζ =
      C₃ • evansVecYPlusS1 (speedS1 α κ) κ ζ + C₁ • evansVecXPlusS1 α (speedS1 α κ) κ) :
    IsSmoothHalfLineEigenmodeS1 α κ ζ (gluedEigenmodeS1 α κ ζ c_neg C₁ C₃) := by
  set s := speedS1 α κ
  have hs : s < 0 := speedS1_neg hα₀ hα₁ hκ
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, c_neg • evansVecXMinusS1 α κ ζ,
    posHalfLineSolS1 α s κ ζ C₁ C₃ 0, ?_, ?_, ?_, ?_⟩
  · have hev : gluedEigenmodeS1 α κ ζ c_neg C₁ C₃ =ᶠ[𝓝 z]
        fun u ↦ c_neg • evansModeNegS1 α κ ζ u := by
      filter_upwards [Iio_mem_nhds hz] with u (hu : u < 0); exact ite_eq_left hu
    have hd := (hasDerivAt_evansModeNegS1 α κ ζ z).const_smul c_neg
    rw [← Matrix.mulVec_smul, ← show gluedEigenmodeS1 α κ ζ c_neg C₁ C₃ z =
      c_neg • evansModeNegS1 α κ ζ z from ite_eq_left hz] at hd
    exact hd.congr_of_eventuallyEq hev
  · have hev : gluedEigenmodeS1 α κ ζ c_neg C₁ C₃ =ᶠ[𝓝 z]
        posHalfLineSolS1 α s κ ζ C₁ C₃ := by
      filter_upwards [Ioi_mem_nhds hz] with u (hu : 0 < u); exact ite_eq_right (not_lt.mpr hu.le)
    have hd := hasDerivAt_posHalfLineSolS1 (α := α) hs.ne (by linarith) hκ.ne' ζ C₁ C₃ z
    rw [← show gluedEigenmodeS1 α κ ζ c_neg C₁ C₃ z =
      posHalfLineSolS1 α s κ ζ C₁ C₃ z from ite_eq_right (not_lt.mpr hz.le)] at hd
    exact hd.congr_of_eventuallyEq hev
  · have hc : Tendsto (fun u ↦ c_neg • evansModeNegS1 α κ ζ u) (𝓝[<] 0)
        (𝓝 (c_neg • evansVecXMinusS1 α κ ζ)) := by
      rw [evansVecXMinusS1_def]
      exact ((hasDerivAt_evansModeNegS1 α κ ζ 0).continuousAt.tendsto.const_smul c_neg).mono_left
        nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0); exact (ite_eq_left hu).symm
  · have hc : Tendsto (posHalfLineSolS1 α s κ ζ C₁ C₃) (𝓝[>] 0)
        (𝓝 (posHalfLineSolS1 α s κ ζ C₁ C₃ 0)) :=
      (hasDerivAt_posHalfLineSolS1 (α := α) hs.ne (by linarith) hκ.ne' ζ C₁ C₃ 0
        |>.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    exact (ite_eq_right (not_lt.mpr hu.le)).symm
  · have h2 := congrFun hmatch 2
    rw [evansVecXPlusS1_def, evansVecYPlusS1_def] at h2
    simp only [Fin.isValue, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, smul_eq_mul, mul_zero, zero_add, mul_one] at h2
    rw [Pi.smul_apply, smul_eq_mul, h2, posHalfLineSolS1_zero]
    simp
  · have hp2 : posHalfLineSolS1 α s κ ζ C₁ C₃ 0 2 = C₁ := by
      rw [posHalfLineSolS1_zero]; simp
    rw [hp2, densityS1_zero, deriv_polarityS1_zero hα₀ hα₁ hκ, hmatch]
    have hjump := posHalfLineSolS1_sub_jumpVector_eq hα₁ hs hκ ζ C₁ C₃
    ext i
    have hi := congrFun hjump i
    dsimp only [Pi.sub_apply] at hi ⊢
    linear_combination hi

/-- **Two-way $L^2(\mathbb{R})$ point-spectrum characterization of `evansFunctionS1`** (`main.tex`
Section 5.3, lines 475–595): for $\alpha \in (0, 1)$, $\kappa > 0$, and $\mathrm{Re}(\zeta) > 0$,
`evansFunctionS1 α κ ζ = 0` holds if and only if there exists a nontrivial square-integrable
eigenmode $y \in L^2(\mathbb{R}, \mathbb{C}^3)$ satisfying `IsSmoothHalfLineEigenmodeS1 α κ ζ y`
that does not vanish identically on $(-\infty, 0) \cup (0, \infty)$. -/
theorem evansFunctionS1_eq_zero_iff_exists_memLp_eigenmode {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    evansFunctionS1 α κ ζ = 0 ↔
      ∃ y : ℝ → Fin 3 → ℂ,
        IsSmoothHalfLineEigenmodeS1 α κ ζ y ∧
        MemLp y 2 volume ∧
        ∃ z ≠ 0, y z ≠ 0 := by
  set s := speedS1 α κ
  have hs : s < 0 := speedS1_neg hα₀ hα₁ hκ
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hζ; exact lt_irrefl 0 hζ
  have hζ_dom : ζ ∈ evansDomain s κ :=
    halfPlane_subset_evansDomain hs hκ ((branchPoint_neg hs.ne hκ).trans hζ)
  constructor
  · intro hD0
    obtain ⟨C₁, C₃, hspan⟩ := (evansFunctionS1_eq_zero_iff_mem_span hζ_ne).mp hD0
    let y := gluedEigenmodeS1 α κ ζ 1 C₁ C₃
    have hmatch : (1 : ℂ) • evansVecXMinusS1 α κ ζ =
        C₃ • evansVecYPlusS1 s κ ζ + C₁ • evansVecXPlusS1 α s κ := by
      simpa using hspan
    refine ⟨y, isSmoothHalfLineEigenmodeS1_glued hα₀ hα₁ hκ hmatch, ?_, ?_⟩
    · have hLp_neg : MemLp (fun z ↦ (1 : ℂ) • evansModeNegS1 α κ ζ z) 2
          (volume.restrict (Set.Iio 0)) := by
        simpa [one_smul] using memLp_two_evansModeNegS1 hα₀ hα₁ hκ hζ_dom
      have hLp_pos : MemLp (posHalfLineSolS1 α s κ ζ C₁ C₃) 2 (volume.restrict (Set.Iio 0)ᶜ) := by
        rw [Set.compl_Iio, ← restrict_Ioi_eq_restrict_Ici]
        exact memLp_two_posHalfLineSolS1 hs hκ hζ C₁ C₃
      have hpiece : Set.piecewise (Set.Iio 0) (fun z ↦ (1 : ℂ) • evansModeNegS1 α κ ζ z)
          (posHalfLineSolS1 α s κ ζ C₁ C₃) = y := by
        ext z i
        by_cases hz : z < 0
        · simp [Set.piecewise, hz, y, gluedEigenmodeS1]
        · simp [Set.piecewise, hz, y, gluedEigenmodeS1, s]
      rw [← hpiece]
      exact MemLp.piecewise measurableSet_Iio.nullMeasurableSet hLp_neg hLp_pos
    · have htend := tendsto_exp_neg_smul_evansModeNegS1_atBot hα₀ hα₁ hκ hζ_dom
      have hv_ne : asymptoticEigvecS1 s κ ζ ≠ 0 := fun h0 ↦ by
        have h1 := congrFun h0 1
        rw [asymptoticEigvecS1_eq_nonsingular hs hκ ζ] at h1
        exact one_ne_zero h1
      obtain ⟨z, hz_neg, hz_ne⟩ := ((eventually_lt_atBot (0 : ℝ)).and
        (htend.eventually_ne hv_ne)).exists
      refine ⟨z, hz_neg.ne, ?_⟩
      have hyz : y z = evansModeNegS1 α κ ζ z := by
        simp [y, gluedEigenmodeS1, ite_eq_left hz_neg]
      rw [hyz]
      intro h0; rw [h0, smul_zero] at hz_ne; exact hz_ne rfl
  · rintro ⟨y, ⟨hy_neg, hy_pos, y_minus, y_plus, hlim_neg, hlim_pos, _, hjump⟩, hLp,
      z₀, hz₀_ne, hyz₀_ne⟩
    have hYneg_d := extend_halfLine_Iic (continuous_evansGeneratorS1Neg α κ ζ) hy_neg hlim_neg
    have hYpos_d := extend_halfLine_Ici (continuous_constDensityMatrix α s κ ζ) hy_pos hlim_pos
    have hLp_neg : MemLp (fun z ↦ if z < 0 then y z else y_minus) 2
        (volume.restrict (Set.Iio 0)) := by
      refine (hLp.restrict (Set.Iio 0)).ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with z (hz : z < 0)
      exact (ite_eq_left hz).symm
    have hLp_pos : MemLp (fun z ↦ if 0 < z then y z else y_plus) 2
        (volume.restrict (Set.Ioi 0)) := by
      refine (hLp.restrict (Set.Ioi 0)).ae_eq ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      exact (ite_eq_left hz).symm
    obtain ⟨C_R, hCR, htail⟩ := exists_ball_tail_bound_evansGeneratorS1Neg hα₀ hα₁ hκ ζ
    have hv_ne : asymptoticEigvecS1 s κ ζ ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 1
      rw [asymptoticEigvecS1_eq_nonsingular hs hκ ζ] at h1
      exact one_ne_zero h1
    have hP_span : ∀ w : Fin 3 → ℂ, ∃ c : ℂ,
        rieszProjTwo (asymptoticMatrixMinus s κ ζ) (spatialEigMinus1 s ζ)
          (spatialEigMinus2 s κ ζ) (spatialEigMinus3 s κ ζ) *ᵥ w =
          c • asymptoticEigvecS1 s κ ζ := fun w ↦ by
      rw [asymptoticEigvecS1_eq_asymptoticEigenvectorMinus hs hκ ζ]
      exact rieszProjTwo_asymptoticMatrixMinus_range hs hκ hζ_dom w
    obtain ⟨c_neg, hc_neg⟩ := exists_eq_smul_jostModeNeg_of_memLp
      (continuous_evansGeneratorS1Neg α κ ζ)
      (cubic_asymptoticMatrixMinus_eq_zero hκ.ne' hs.ne ζ)
      (max_lt (re_spatialEigMinus1_neg_of_s1 hs hζ) (re_spatialEigMinus3_neg_of_s1 hs hκ hζ))
      (re_spatialEigMinus2_pos_of_s1 hs hκ ζ)
      (asymptoticMatrixMinus_mulVec_asymptoticEigvecS1 hs hκ hζ_dom)
      hv_ne hP_span hCR (div_pos (neg_pos.mpr hs) hκ)
      (htail ζ (Metric.mem_ball_self zero_lt_one))
      hYneg_d hLp_neg
    obtain ⟨C₁, C₃, hC_pos⟩ := exists_eq_posHalfLineSolS1_of_memLp hs hκ hζ hYpos_d hLp_pos
    have hy_minus_eq : y_minus = c_neg • evansVecXMinusS1 α κ ζ := by
      have h0 := hc_neg 0 le_rfl
      rw [ite_eq_right (lt_irrefl 0), ← evansModeNegS1_def, ← evansVecXMinusS1_def] at h0
      exact h0
    have hy_plus_eq : y_plus = posHalfLineSolS1 α s κ ζ C₁ C₃ 0 := by
      have h0 := hC_pos 0 le_rfl
      rwa [ite_eq_right (lt_irrefl 0)] at h0
    have hy_plus2 : y_plus 2 = C₁ := by rw [hy_plus_eq, posHalfLineSolS1_zero]; simp
    have hrel : c_neg • evansVecXMinusS1 α κ ζ =
        C₃ • evansVecYPlusS1 s κ ζ + C₁ • evansVecXPlusS1 α s κ := by
      have hj := posHalfLineSolS1_sub_jumpVector_eq hα₁ hs hκ ζ C₁ C₃
      rw [hy_plus2, hy_plus_eq, hy_minus_eq, densityS1_zero,
        deriv_polarityS1_zero hα₀ hα₁ hκ] at hjump
      ext i
      have hi1 := congrFun hjump i
      have hi2 := congrFun hj i
      dsimp only [Pi.sub_apply] at hi1 hi2
      linear_combination hi2 - hi1
    have hcoeff_ne : ¬(c_neg = 0 ∧ C₁ = 0 ∧ C₃ = 0) := by
      rintro ⟨rfl, rfl, rfl⟩
      rcases lt_or_gt_of_ne hz₀_ne with hz_lt | hz_gt
      · apply hyz₀_ne
        have hz0_eq := hc_neg z₀ hz_lt.le
        rwa [ite_eq_left hz_lt, zero_smul] at hz0_eq
      · apply hyz₀_ne
        have hz0_eq := hC_pos z₀ hz_gt.le
        rw [ite_eq_left hz_gt, posHalfLineSolS1_def] at hz0_eq
        rw [hz0_eq]; ext i; fin_cases i <;> simp
    have hc_neg_ne : c_neg ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at hrel
      obtain ⟨hC1_0, hC3_0⟩ := eq_zero_of_smul_evansVecPlusS1_eq_zero hζ_ne
        (by rw [add_comm]; exact hrel.symm)
      exact hcoeff_ne ⟨hc0, hC1_0, hC3_0⟩
    rw [evansFunctionS1_eq_zero_iff_mem_span hζ_ne]
    refine ⟨C₁ / c_neg, C₃ / c_neg, ?_⟩
    ext i
    have hi := congrFun hrel i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    field_simp [hc_neg_ne]
    linear_combination hi

/-- **Two-way bounded-eigenmode point-spectrum characterization of `evansFunctionS1`**: for
$\alpha \in (0, 1)$, $\kappa > 0$, and $\mathrm{Re}(\zeta) > 0$, `evansFunctionS1 α κ ζ = 0` holds
if and only if there exists a nontrivial globally bounded eigenmode satisfying
`IsSmoothHalfLineEigenmodeS1 α κ ζ y`. -/
theorem evansFunctionS1_eq_zero_iff_exists_bdd_eigenmode {α κ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hκ : 0 < κ) {ζ : ℂ} (hζ : 0 < ζ.re) :
    evansFunctionS1 α κ ζ = 0 ↔
      ∃ y : ℝ → Fin 3 → ℂ,
        IsSmoothHalfLineEigenmodeS1 α κ ζ y ∧
        (∃ B : ℝ, ∀ z ≠ 0, ‖y z‖ ≤ B) ∧
        ∃ z ≠ 0, y z ≠ 0 := by
  set s := speedS1 α κ
  have hs : s < 0 := speedS1_neg hα₀ hα₁ hκ
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hζ; exact lt_irrefl 0 hζ
  have hζ_dom : ζ ∈ evansDomain s κ :=
    halfPlane_subset_evansDomain hs hκ ((branchPoint_neg hs.ne hκ).trans hζ)
  constructor
  · intro hD0
    obtain ⟨C₁, C₃, hspan⟩ := (evansFunctionS1_eq_zero_iff_mem_span hζ_ne).mp hD0
    let y := gluedEigenmodeS1 α κ ζ 1 C₁ C₃
    have hmatch : (1 : ℂ) • evansVecXMinusS1 α κ ζ =
        C₃ • evansVecYPlusS1 s κ ζ + C₁ • evansVecXPlusS1 α s κ := by simpa using hspan
    obtain ⟨M_neg, hM_neg_nn, hdec_neg⟩ := exists_exp_decay_evansModeNegS1 hα₀ hα₁ hκ hζ_dom
    obtain ⟨c_pos, hc_pos, M_pos, hM_pos_nn, hdec_pos⟩ :=
      exists_exp_decay_posHalfLineSolS1 (α := α) hs hκ hζ C₁ C₃
    have hμ2_pos : 0 < (spatialEigMinus2 s κ ζ).re := re_spatialEigMinus2_pos_of_s1 hs hκ ζ
    refine ⟨y, isSmoothHalfLineEigenmodeS1_glued hα₀ hα₁ hκ hmatch, ⟨max M_neg M_pos, ?_⟩, ?_⟩
    · intro z hz_ne
      rcases lt_or_gt_of_ne hz_ne with hz_lt | hz_gt
      · simp only [y, gluedEigenmodeS1, ite_eq_left hz_lt, one_smul]
        have hexp1 : Real.exp ((spatialEigMinus2 s κ ζ).re * z) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hμ2_pos.le hz_lt.le)
        exact ((hdec_neg z hz_lt.le).trans
          ((mul_le_mul_of_nonneg_left hexp1 hM_neg_nn).trans_eq (mul_one _))).trans
          (le_max_left _ _)
      · simp only [y, gluedEigenmodeS1, ite_eq_right (not_lt.mpr hz_gt.le)]
        have hexp1 : Real.exp (-c_pos * z) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hz_gt.le)
        exact ((hdec_pos z hz_gt.le).trans
          ((mul_le_mul_of_nonneg_left hexp1 hM_pos_nn).trans_eq (mul_one _))).trans
          (le_max_right _ _)
    · have htend := tendsto_exp_neg_smul_evansModeNegS1_atBot hα₀ hα₁ hκ hζ_dom
      have hv_ne : asymptoticEigvecS1 s κ ζ ≠ 0 := fun h0 ↦ by
        have h1 := congrFun h0 1
        rw [asymptoticEigvecS1_eq_nonsingular hs hκ ζ] at h1
        exact one_ne_zero h1
      obtain ⟨z, hz_neg, hz_ne⟩ := ((eventually_lt_atBot (0 : ℝ)).and
        (htend.eventually_ne hv_ne)).exists
      refine ⟨z, hz_neg.ne, ?_⟩
      simp only [y, gluedEigenmodeS1, ite_eq_left hz_neg, one_smul]
      intro h0; rw [h0, smul_zero] at hz_ne; exact hz_ne rfl
  · rintro ⟨y, ⟨hy_neg, hy_pos, y_minus, y_plus, hlim_neg, hlim_pos, _, hjump⟩, ⟨B, hB⟩,
      z₀, hz₀_ne, hyz₀_ne⟩
    have hYneg_d := extend_halfLine_Iic (continuous_evansGeneratorS1Neg α κ ζ) hy_neg hlim_neg
    have hYpos_d := extend_halfLine_Ici (continuous_constDensityMatrix α s κ ζ) hy_pos hlim_pos
    have hYneg_bdd : ∃ B_neg : ℝ, ∀ z ≤ 0, ‖if z < 0 then y z else y_minus‖ ≤ B_neg := by
      refine ⟨max B ‖y_minus‖, fun z hz ↦ ?_⟩
      rcases lt_or_eq_of_le hz with hlt | rfl
      · rw [ite_eq_left hlt]; exact (hB z hlt.ne).trans (le_max_left _ _)
      · rw [ite_eq_right (lt_irrefl 0)]; exact le_max_right _ _
    have hYpos_bdd : ∃ B_pos : ℝ, ∀ z ≥ 0, ‖if 0 < z then y z else y_plus‖ ≤ B_pos := by
      refine ⟨max B ‖y_plus‖, fun z hz ↦ ?_⟩
      rcases lt_or_eq_of_le hz with hgt | rfl
      · rw [ite_eq_left hgt]; exact (hB z hgt.ne').trans (le_max_left _ _)
      · rw [ite_eq_right (lt_irrefl 0)]; exact le_max_right _ _
    obtain ⟨C_R, hCR, htail⟩ := exists_ball_tail_bound_evansGeneratorS1Neg hα₀ hα₁ hκ ζ
    have hv_ne : asymptoticEigvecS1 s κ ζ ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 1
      rw [asymptoticEigvecS1_eq_nonsingular hs hκ ζ] at h1
      exact one_ne_zero h1
    have hP_span : ∀ w : Fin 3 → ℂ, ∃ c : ℂ,
        rieszProjTwo (asymptoticMatrixMinus s κ ζ) (spatialEigMinus1 s ζ)
          (spatialEigMinus2 s κ ζ) (spatialEigMinus3 s κ ζ) *ᵥ w =
          c • asymptoticEigvecS1 s κ ζ := fun w ↦ by
      rw [asymptoticEigvecS1_eq_asymptoticEigenvectorMinus hs hκ ζ]
      exact rieszProjTwo_asymptoticMatrixMinus_range hs hκ hζ_dom w
    obtain ⟨c_neg, hc_neg⟩ := exists_eq_smul_jostModeNeg_of_bdd
      (continuous_evansGeneratorS1Neg α κ ζ)
      (cubic_asymptoticMatrixMinus_eq_zero hκ.ne' hs.ne ζ)
      (max_lt (re_spatialEigMinus1_neg_of_s1 hs hζ) (re_spatialEigMinus3_neg_of_s1 hs hκ hζ))
      (re_spatialEigMinus2_pos_of_s1 hs hκ ζ)
      (asymptoticMatrixMinus_mulVec_asymptoticEigvecS1 hs hκ hζ_dom)
      hv_ne hP_span hCR (div_pos (neg_pos.mpr hs) hκ)
      (htail ζ (Metric.mem_ball_self zero_lt_one))
      hYneg_d hYneg_bdd
    obtain ⟨C₁, C₃, hC_pos⟩ := exists_eq_posHalfLineSolS1_of_bdd hs hκ hζ hYpos_d hYpos_bdd
    have hy_minus_eq : y_minus = c_neg • evansVecXMinusS1 α κ ζ := by
      have h0 := hc_neg 0 le_rfl
      rw [ite_eq_right (lt_irrefl 0), ← evansModeNegS1_def, ← evansVecXMinusS1_def] at h0
      exact h0
    have hy_plus_eq : y_plus = posHalfLineSolS1 α s κ ζ C₁ C₃ 0 := by
      have h0 := hC_pos 0 le_rfl
      rwa [ite_eq_right (lt_irrefl 0)] at h0
    have hy_plus2 : y_plus 2 = C₁ := by rw [hy_plus_eq, posHalfLineSolS1_zero]; simp
    have hrel : c_neg • evansVecXMinusS1 α κ ζ =
        C₃ • evansVecYPlusS1 s κ ζ + C₁ • evansVecXPlusS1 α s κ := by
      have hj := posHalfLineSolS1_sub_jumpVector_eq hα₁ hs hκ ζ C₁ C₃
      rw [hy_plus2, hy_plus_eq, hy_minus_eq, densityS1_zero,
        deriv_polarityS1_zero hα₀ hα₁ hκ] at hjump
      ext i
      have hi1 := congrFun hjump i
      have hi2 := congrFun hj i
      dsimp only [Pi.sub_apply] at hi1 hi2
      linear_combination hi2 - hi1
    have hcoeff_ne : ¬(c_neg = 0 ∧ C₁ = 0 ∧ C₃ = 0) := by
      rintro ⟨rfl, rfl, rfl⟩
      rcases lt_or_gt_of_ne hz₀_ne with hz_lt | hz_gt
      · apply hyz₀_ne
        have hz0_eq := hc_neg z₀ hz_lt.le
        rwa [ite_eq_left hz_lt, zero_smul] at hz0_eq
      · apply hyz₀_ne
        have hz0_eq := hC_pos z₀ hz_gt.le
        rw [ite_eq_left hz_gt, posHalfLineSolS1_def] at hz0_eq
        rw [hz0_eq]; ext i; fin_cases i <;> simp
    have hc_neg_ne : c_neg ≠ 0 := by
      intro hc0
      rw [hc0, zero_smul] at hrel
      obtain ⟨hC1_0, hC3_0⟩ := eq_zero_of_smul_evansVecPlusS1_eq_zero hζ_ne
        (by rw [add_comm]; exact hrel.symm)
      exact hcoeff_ne ⟨hc0, hC1_0, hC3_0⟩
    rw [evansFunctionS1_eq_zero_iff_mem_span hζ_ne]
    refine ⟨C₁ / c_neg, C₃ / c_neg, ?_⟩
    ext i
    have hi := congrFun hrel i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    field_simp [hc_neg_ne]
    linear_combination hi

end Papers.arxiv_2103_00756

end
