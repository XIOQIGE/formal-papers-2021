module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dylan Matthew Copeland, Siu Wun Cheung,
   Kevin Huynh, Youngsoo Choi, "Reduced order models for Lagrangian hydrodynamics",
   arXiv:2104.11404, https://arxiv.org/abs/2104.11404, DOI:
   https://doi.org/10.1016/j.cma.2021.114259. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11404.SemidiscreteErrorSetup
public import Papers.arxiv_2104_11404.TruncationErrorTaylor

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact

/-!
# Section 5.3 Truncation Error: A Priori Error Bound for RK2-Average ROM-HR

Part 2 of Section 5.3 (`\label{thm:fully-discrete-errbound}`) of Copeland, Cheung, Huynh, and Choi,
*Reduced order models for Lagrangian hydrodynamics* (`arXiv:2104.11404`, `pap_rev.tex`,
lines 1955–2003, 2326–2638):
1. Jacobian Lipschitz condition (`\eqref{eq:LipRHS-2}`): `ForceJacLipCondition`.
2. First- and second-order bounds (`\eqref{eq:derror-3}`): `rkErrorCoeff2Const`,
   `fullNorm_rkErrorCoeff1_le`, `fullNorm_rkErrorCoeff2_le`, `discTruncError_step_norm_le`.
3. Third-order cubic polynomial bound (`\eqref{eq:rkCoeff-3}`–`\eqref{eq:derror-3b}`):
   `rkErrorCoeff3PolyCoeffs`, `rkErrorCoeff3_cubic_poly_bound`.
4. Discrete Grönwall induction (`\eqref{eq:derror-3c}`–`\eqref{eq:derror-4b}`):
   `discrete_gronwall_rk2_step`.
5. Theorem 5.3 (`\eqref{eq:derror}`): `maxTimeStep`, `IsROMRK2AvgRollout`,
   `fully_discrete_truncation_error_bound_uniform`, `fully_discrete_truncation_error_bound`.
6. Joint non-vacuity witness on `Fin 2`: `exists_fully_discrete_truncation_error_witness_fin_two`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_11404

local notation:max "FullState " N_V:arg N_E:arg => (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)
local notation:max "RedState " n_v:arg n_e:arg n_x:arg =>
  (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)

/-! ### 1. Jacobian Lipschitz Condition (`\eqref{eq:LipRHS-2}`) -/

section JacobianLipschitz

variable {N_V N_E n_v n_e n_x : ℕ}
  (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
  (F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ)
  (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
  (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
  (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ) (K₃ K₄ : ℝ)

/-- Jacobian Lipschitz continuity condition (`\eqref{eq:LipRHS-2}`) for the directional derivatives
$J_w \mathsf{F}^{\mathfrak{1}}(w)\tilde{\mathsf{F}}(w)$ and
$J_w \mathsf{F}^{tv}(w)\tilde{\mathsf{F}}(w)$ with constants $K_3, K_4 > 0$. -/
def ForceJacLipCondition : Prop :=
  0 < K₃ ∧ 0 < K₄ ∧ ∀ w w' : FullState N_V N_E,
    Matrix.qNorm 1 (forceOneFDeriv F w (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w) -
        forceOneFDeriv F w' (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w')) ≤
      K₃ * fullNorm M_V M_E (w - w') ∧
    Matrix.qNorm 1 (forceTvFDeriv F w (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w) -
        forceTvFDeriv F w' (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w')) ≤
      K₄ * fullNorm M_V M_E (w - w')

/-- Definitional unfolding of `ForceJacLipCondition`. -/
theorem forceJacLipCondition_def :
    ForceJacLipCondition M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ K₃ K₄ =
      (0 < K₃ ∧ 0 < K₄ ∧ ∀ w w' : FullState N_V N_E,
        Matrix.qNorm 1 (forceOneFDeriv F w (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w) -
            forceOneFDeriv F w' (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w')) ≤
          K₃ * fullNorm M_V M_E (w - w') ∧
        Matrix.qNorm 1 (forceTvFDeriv F w (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w) -
            forceTvFDeriv F w' (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w')) ≤
          K₄ * fullNorm M_V M_E (w - w')) := by rfl

/-- Equivalence unfolding of `ForceJacLipCondition`. -/
theorem forceJacLipCondition_iff :
    ForceJacLipCondition M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ K₃ K₄ ↔
      (0 < K₃ ∧ 0 < K₄ ∧ ∀ w w' : FullState N_V N_E,
        Matrix.qNorm 1 (forceOneFDeriv F w (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w) -
            forceOneFDeriv F w' (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w')) ≤
          K₃ * fullNorm M_V M_E (w - w') ∧
        Matrix.qNorm 1 (forceTvFDeriv F w (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w) -
            forceTvFDeriv F w' (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w')) ≤
          K₄ * fullNorm M_V M_E (w - w')) := by rfl

/-- Matrix-Jacobian characterization of `ForceJacLipCondition` in flattened state coordinates. -/
theorem forceJacLipCondition_iff_jacMat :
    ForceJacLipCondition M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ K₃ K₄ ↔
      (0 < K₃ ∧ 0 < K₄ ∧ ∀ w w' : FullState N_V N_E,
        Matrix.qNorm 1 (forceOneJacMat F w *ᵥ
              stateFlattenEquiv N_V N_E (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w) -
            forceOneJacMat F w' *ᵥ
              stateFlattenEquiv N_V N_E (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w')) ≤
          K₃ * fullNorm M_V M_E (w - w') ∧
        Matrix.qNorm 1 (forceTvJacMat F w *ᵥ
              stateFlattenEquiv N_V N_E (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w) -
            forceTvJacMat F w' *ᵥ
              stateFlattenEquiv N_V N_E (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w')) ≤
          K₄ * fullNorm M_V M_E (w - w')) := by
  simp only [forceJacLipCondition_iff, forceOneJacMat_mulVec_stateFlattenEquiv,
    forceTvJacMat_mulVec_stateFlattenEquiv]

end JacobianLipschitz

/-! ### 2. First- and Second-Order Error Coefficient Bounds (`\eqref{eq:derror-3}`) -/

section FirstSecondOrderBounds

variable {N_V N_E n_v n_e n_x : ℕ}

section Coeff2Const
variable (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
  (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ)

/-- Second-order error coefficient constant $C_3$ (`pap_rev.tex`, lines 2353–2357, including the
missing $\|M_{\mathcal{V}}^{-1/2}\|_2^2$ mass-norm factor on the position branch). -/
noncomputable def rkErrorCoeff2Const (K₁ K₃ K₄ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * max (‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * ‖P₁‖ * K₃)
    (max (‖Matrix.posSemidefRpow (-1 / 2) M_E‖ * ‖P₂‖ * K₄)
      (‖Matrix.posSemidefRpow (-1 / 2) M_V‖ ^ 2 * ‖P₁‖ * K₁))

/-- Definitional unfolding of `rkErrorCoeff2Const`. -/
theorem rkErrorCoeff2Const_def (K₁ K₃ K₄ : ℝ) :
    rkErrorCoeff2Const M_V M_E P₁ P₂ K₁ K₃ K₄ =
      (1 / 2 : ℝ) * max (‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * ‖P₁‖ * K₃)
        (max (‖Matrix.posSemidefRpow (-1 / 2) M_E‖ * ‖P₂‖ * K₄)
          (‖Matrix.posSemidefRpow (-1 / 2) M_V‖ ^ 2 * ‖P₁‖ * K₁)) := by rfl

/-- Nonnegativity of `rkErrorCoeff2Const` whenever `0 ≤ K₁`. -/
theorem rkErrorCoeff2Const_nonneg {K₁ : ℝ} (hK₁ : 0 ≤ K₁) (K₃ K₄ : ℝ) :
    0 ≤ rkErrorCoeff2Const M_V M_E P₁ P₂ K₁ K₃ K₄ := by
  rw [rkErrorCoeff2Const_def]
  have h3 : 0 ≤ ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ ^ 2 * ‖P₁‖ * K₁ := by positivity
  exact mul_nonneg (by positivity) (h3.trans ((le_max_right _ _).trans (le_max_right _ _)))

end Coeff2Const

private theorem qNorm_galerkinProj_proj_le {N r : ℕ} {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosDef)
    {Φ : Matrix (Fin N) (Fin r) ℝ} (hΦ : Function.Injective Φ.mulVec)
    (P : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) :
    Matrix.qNorm M (Φ *ᵥ ((galReducedMass M Φ)⁻¹ *ᵥ (Φᵀ *ᵥ (P *ᵥ y)))) ≤
      ‖Matrix.posSemidefRpow (-1 / 2) M‖ * ‖P‖ * Matrix.qNorm 1 y := by
  rw [galReducedMass_def]
  exact ((qNorm_galerkinForce_le hM hΦ (P *ᵥ y)).trans
    (mul_le_mul_of_nonneg_left (qNorm_one_mulVec_le_l2OpNorm P y) (norm_nonneg _))).trans_eq
    (by ring)

section CoeffBounds
variable {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
  (hMV : M_V.PosDef) (hME : M_E.PosDef)
  {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
  {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
  {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
  (hΦv : Function.Injective Φ_v.mulVec) (hΦe : Function.Injective Φ_e.mulVec)
  (hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x)
  (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ)
  {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂)
include hMV hME hΦv hΦe hΦx hLip

/-- Weighted norm bound on the first-order error coefficient $a^{(1)}$
(`pap_rev.tex`, lines 2328–2346). -/
theorem fullNorm_rkErrorCoeff1_le (wCont wDisc : FullState N_V N_E) :
    fullNorm M_V M_E (rkErrorCoeff1 M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wCont wDisc) ≤
      Real.sqrt 3 * aprioriErrorConst M_V M_E P₁ P₂ K₁ K₂ *
        fullNorm M_V M_E (wCont - wDisc) := by
  set C₁ := aprioriErrorConst M_V M_E P₁ P₂ K₁ K₂
  set E := fullNorm M_V M_E (wCont - wDisc); have hE : 0 ≤ E := fullNorm_nonneg M_V M_E _
  have hL := ((forceLipCondition_iff M_V M_E F K₁ K₂).mp hLip).2.2 wCont wDisc
  have hv : Matrix.qNorm M_V
      (rkErrorCoeff1 M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wCont wDisc).1 ≤ C₁ * E := by
    dsimp only [C₁]; rw [rkErrorCoeff1_def, Matrix.qNorm_neg, aprioriErrorConst_def]
    exact ((qNorm_galerkinProj_proj_le hMV hΦv P₁ _).trans
      (mul_le_mul_of_nonneg_left hL.1 (by positivity))).trans <|
      Eq.trans_le (by ring) (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)
  have he : Matrix.qNorm M_E
      (rkErrorCoeff1 M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wCont wDisc).2.1 ≤ C₁ * E := by
    dsimp only [C₁]; rw [rkErrorCoeff1_def, aprioriErrorConst_def]
    exact ((qNorm_galerkinProj_proj_le hME hΦe P₂ _).trans
      (mul_le_mul_of_nonneg_left hL.2 (by positivity))).trans <|
      Eq.trans_le (by ring)
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hE)
  have hx : Matrix.qNorm 1
      (rkErrorCoeff1 M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wCont wDisc).2.2 ≤ C₁ * E := by
    dsimp only [C₁]; rw [rkErrorCoeff1_def, aprioriErrorConst_def]
    exact (((qNorm_one_mulVec_le_l2OpNorm (Φ_x * Φ_xᵀ) _).trans
      (mul_le_of_le_one_left (Matrix.qNorm_nonneg _ _) (l2_opNorm_qOrthProj_one_le_one hΦx))).trans
      ((qNorm_one_le_rpow_neg_half_mul_qNorm hMV _).trans (mul_le_mul_of_nonneg_left
        (qNorm_fst_le_fullNorm hMV.posSemidef hME.posSemidef (wCont - wDisc))
        (norm_nonneg _)))).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hE)
  simpa only [mul_assoc] using fullNorm_le_sqrt_three_mul hMV.posSemidef hME.posSemidef hv he hx

/-- Weighted norm bound on the second-order error coefficient $a^{(2)}$
(`pap_rev.tex`, lines 2347–2357). -/
theorem fullNorm_rkErrorCoeff2_le {K₃ K₄ : ℝ}
    (hJacLip : ForceJacLipCondition M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ K₃ K₄)
    (wCont wDisc : FullState N_V N_E) :
    fullNorm M_V M_E (rkErrorCoeff2 M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wCont wDisc) ≤
      Real.sqrt 3 * rkErrorCoeff2Const M_V M_E P₁ P₂ K₁ K₃ K₄ *
        fullNorm M_V M_E (wCont - wDisc) := by
  set C₃ := rkErrorCoeff2Const M_V M_E P₁ P₂ K₁ K₃ K₄
  set E := fullNorm M_V M_E (wCont - wDisc); have hE : 0 ≤ E := fullNorm_nonneg M_V M_E _
  have hL := ((forceLipCondition_iff M_V M_E F K₁ K₂).mp hLip).2.2 wCont wDisc
  have hJL := ((forceJacLipCondition_iff M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ K₃ K₄).mp hJacLip).2.2
    wCont wDisc
  have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by positivity)
  have hnhalf : |-(1 / 2 : ℝ)| = 1 / 2 := by rw [abs_neg, hhalf]
  have hv : Matrix.qNorm M_V
      (rkErrorCoeff2 M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wCont wDisc).1 ≤ C₃ * E := by
    rw [rkErrorCoeff2_def, Matrix.qNorm_smul, hnhalf]
    exact (mul_le_mul_of_nonneg_left ((qNorm_galerkinProj_proj_le hMV hΦv P₁ _).trans
      (mul_le_mul_of_nonneg_left hJL.1 (by positivity))) (by positivity)).trans <|
      Eq.trans_le (by ring) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)) hE)
  have he : Matrix.qNorm M_E
      (rkErrorCoeff2 M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wCont wDisc).2.1 ≤ C₃ * E := by
    rw [rkErrorCoeff2_def, Matrix.qNorm_smul, hhalf]
    exact (mul_le_mul_of_nonneg_left ((qNorm_galerkinProj_proj_le hME hΦe P₂ _).trans
      (mul_le_mul_of_nonneg_left hJL.2 (by positivity))) (by positivity)).trans <|
      Eq.trans_le (by ring) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)) hE)
  have hx : Matrix.qNorm 1
      (rkErrorCoeff2 M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wCont wDisc).2.2 ≤ C₃ * E := by
    rw [rkErrorCoeff2_def, Matrix.qNorm_smul, hnhalf]
    set u := Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ
      (P₁ *ᵥ (forceOne F wCont.1 wCont.2.1 wCont.2.2 - forceOne F wDisc.1 wDisc.2.1 wDisc.2.2))))
    have hu : Matrix.qNorm 1 u ≤ ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ ^ 2 * ‖P₁‖ * K₁ * E :=
      ((qNorm_one_le_rpow_neg_half_mul_qNorm hMV u).trans
        (mul_le_mul_of_nonneg_left ((qNorm_galerkinProj_proj_le hMV hΦv P₁ _).trans
          (mul_le_mul_of_nonneg_left hL.1 (by positivity))) (norm_nonneg _))).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left (((qNorm_one_mulVec_le_l2OpNorm (Φ_x * Φ_xᵀ) u).trans
      (mul_le_of_le_one_left (Matrix.qNorm_nonneg _ _) (l2_opNorm_qOrthProj_one_le_one hΦx))).trans
      hu) (by positivity)).trans <|
      Eq.trans_le (by ring) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)) hE)
  simpa only [mul_assoc] using fullNorm_le_sqrt_three_mul hMV.posSemidef hME.posSemidef hv he hx

/-- One-step weighted norm recurrence for the discrete truncation error (`\eqref{eq:derror-3}`). -/
theorem discTruncError_step_norm_le (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    {K₃ K₄ : ℝ} (hJacLip : ForceJacLipCondition M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ K₃ K₄)
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ}
    {tf t_n dt : ℝ} (htf : 0 ≤ tf) (hdt : 0 ≤ dt)
    (hsub : Set.Icc t_n (t_n + dt) ⊆ Set.Icc 0 tf)
    (hsol : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat (Set.Icc 0 tf))
    (hF : ContDiff ℝ 2 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2))
    (wHatDisc : RedState n_v n_e n_x) :
    let wHatNext := romRK2AvgStep M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHatDisc
    let C₁ := aprioriErrorConst M_V M_E P₁ P₂ K₁ K₂
    let C₃ := rkErrorCoeff2Const M_V M_E P₁ P₂ K₁ K₃ K₄
    fullNorm M_V M_E (discTruncError Φ_v Φ_e Φ_x vHat eHat xHat wHatNext (t_n + dt)) ≤
      (1 + (Real.sqrt 3 * C₁) * dt + (Real.sqrt 3 * C₃) * dt ^ 2) *
        fullNorm M_V M_E (discTruncError Φ_v Φ_e Φ_x vHat eHat xHat wHatDisc t_n) +
      dt ^ 3 * fullNorm M_V M_E (rkErrorCoeff3 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
        vHat eHat xHat wHatDisc t_n dt) := by
  dsimp only
  set wCont := liftedState vOS eOS xOS Φ_v Φ_e Φ_x (vHat t_n, eHat t_n, xHat t_n)
  set wDisc := liftedState vOS eOS xOS Φ_v Φ_e Φ_x wHatDisc
  set e₀ := discTruncError Φ_v Φ_e Φ_x vHat eHat xHat wHatDisc t_n
  set a₁ := rkErrorCoeff1 M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wCont wDisc
  set a₂ := rkErrorCoeff2 M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wCont wDisc
  set a₃ := rkErrorCoeff3 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat wHatDisc t_n dt
  have hdec := discTruncError_step_decomposition M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
    htf hdt hsub hsol hF wHatDisc
  dsimp only at hdec; rw [hdec]
  have hV := hMV.posSemidef; have hE := hME.posSemidef
  have h1 := fullNorm_add_le hV hE (e₀ + dt • a₁ + dt ^ 2 • a₂) (dt ^ 3 • a₃)
  have h2 := fullNorm_add_le hV hE (e₀ + dt • a₁) (dt ^ 2 • a₂)
  have h3 := fullNorm_add_le hV hE e₀ (dt • a₁)
  simp only [fullNorm_smul, abs_of_nonneg hdt, abs_of_nonneg (pow_nonneg hdt 2),
    abs_of_nonneg (pow_nonneg hdt 3)] at h1 h2 h3
  have hdiff : wCont - wDisc = e₀ :=
    (discTruncError_eq_sub_lifted Φ_v Φ_e Φ_x vHat eHat xHat vOS eOS xOS wHatDisc t_n).symm
  have ha1 := fullNorm_rkErrorCoeff1_le hMV hME hΦv hΦe hΦx P₁ P₂ hLip wCont wDisc
  have ha2 := fullNorm_rkErrorCoeff2_le hMV hME hΦv hΦe hΦx P₁ P₂ hLip hJacLip wCont wDisc
  rw [hdiff] at ha1 ha2
  linarith [mul_le_mul_of_nonneg_left ha1 hdt, mul_le_mul_of_nonneg_left ha2 (pow_nonneg hdt 2)]
end CoeffBounds

end FirstSecondOrderBounds

/-! ### 3. Third-Order Coefficient Bounds (`\eqref{eq:rkCoeff-3}`–`\eqref{eq:derror-3b}`) -/

section ThirdOrderBounds

variable {N_V N_E n_v n_e n_x : ℕ}

private theorem qNorm_one_liftedRedOp_le {N r : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    {Φ : Matrix (Fin N) (Fin r) ℝ} (hΦ : Matrix.IsQOrthonormal (1 : Matrix (Fin N) (Fin N) ℝ) Φ)
    (P : Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) :
    Matrix.qNorm 1 (Φ *ᵥ ((galReducedMass M Φ)⁻¹ *ᵥ (Φᵀ *ᵥ (P *ᵥ y)))) ≤
      ‖(galReducedMass M Φ)⁻¹‖ * ‖P‖ * Matrix.qNorm 1 y := by
  rw [qNorm_one_mulVec_eq hΦ]
  exact ((qNorm_one_mulVec_le_l2OpNorm _ _).trans <| mul_le_mul_of_nonneg_left
    ((qNorm_one_transpose_mulVec_le hΦ _).trans (qNorm_one_mulVec_le_l2OpNorm P y))
    (norm_nonneg _)).trans_eq (by ring)

section StageBounds
variable (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
  (F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ)
  {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
  {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
  (hΦv : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_v)
  (hΦe : Matrix.IsQOrthonormal (1 : Matrix (Fin N_E) (Fin N_E) ℝ) Φ_e)
  (hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x)
  (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ)
include hΦv hΦe hΦx

private theorem qNorm_one_rk2CorrPair_le (Fmat : Matrix (Fin N_V) (Fin N_E) ℝ)
    (rhs : Fin N_V → ℝ) :
    let u := Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ rhs)))
    fullNorm 1 1 (0,
        Φ_e *ᵥ (-(1 / 4 : ℝ) • ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ (Fmatᵀ *ᵥ u))))),
        Φ_x *ᵥ (-(1 / 4 : ℝ) • (Φ_xᵀ *ᵥ u))) ≤
      (1 / 4 : ℝ) * (‖(galReducedMass M_E Φ_e)⁻¹‖ * ‖P₂‖ * ‖Fmat‖ + 1) *
        ‖(galReducedMass M_V Φ_v)⁻¹‖ * ‖P₁‖ * Matrix.qNorm 1 rhs := by
  dsimp only
  set u := Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ rhs)))
  have hadd := fullNorm_le_add (Matrix.PosDef.one (n := Fin N_V) (R := ℝ)).posSemidef
    (Matrix.PosDef.one (n := Fin N_E) (R := ℝ)).posSemidef (0,
      Φ_e *ᵥ (-(1 / 4 : ℝ) • ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ (Fmatᵀ *ᵥ u))))),
      Φ_x *ᵥ (-(1 / 4 : ℝ) • (Φ_xᵀ *ᵥ u)))
  have hq4 : |-(1 / 4 : ℝ)| = 1 / 4 := by rw [abs_neg, abs_of_nonneg (by positivity)]
  have he : Matrix.qNorm 1
      (Φ_e *ᵥ (-(1 / 4 : ℝ) • ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ (Fmatᵀ *ᵥ u)))))) ≤
      (1 / 4 : ℝ) * (‖(galReducedMass M_E Φ_e)⁻¹‖ * ‖P₂‖ * ‖Fmat‖) * Matrix.qNorm 1 u := by
    rw [Matrix.mulVec_smul, Matrix.qNorm_smul, hq4]
    have hFt : Matrix.qNorm 1 (Fmatᵀ *ᵥ u) ≤ ‖Fmat‖ * Matrix.qNorm 1 u := by
      simpa only [Matrix.l2_opNorm_transpose] using qNorm_one_mulVec_le_l2OpNorm Fmatᵀ u
    exact (mul_le_mul_of_nonneg_left ((qNorm_one_liftedRedOp_le M_E hΦe P₂ (Fmatᵀ *ᵥ u)).trans
      (mul_le_mul_of_nonneg_left hFt (by positivity))) (by positivity)).trans_eq (by ring)
  have hx : Matrix.qNorm 1 (Φ_x *ᵥ (-(1 / 4 : ℝ) • (Φ_xᵀ *ᵥ u))) ≤
      (1 / 4 : ℝ) * Matrix.qNorm 1 u := by
    rw [Matrix.mulVec_smul, Matrix.qNorm_smul, hq4, Matrix.mulVec_mulVec]
    exact mul_le_mul_of_nonneg_left ((qNorm_one_mulVec_le_l2OpNorm (Φ_x * Φ_xᵀ) u).trans
      (mul_le_of_le_one_left (Matrix.qNorm_nonneg 1 u) (l2_opNorm_qOrthProj_one_le_one hΦx)))
      (by positivity)
  have h0 : Matrix.qNorm (1 : Matrix (Fin N_V) (Fin N_V) ℝ) 0 = 0 := Matrix.qNorm_zero 1
  exact (show fullNorm 1 1 _ ≤ (1 / 4 : ℝ) * (‖(galReducedMass M_E Φ_e)⁻¹‖ * ‖P₂‖ * ‖Fmat‖ + 1) *
    Matrix.qNorm 1 u by rw [h0] at hadd; linarith).trans <|
    (mul_le_mul_of_nonneg_left (qNorm_one_liftedRedOp_le M_V hΦv P₁ rhs)
      (by positivity)).trans_eq (by ring)

/-- Euclidean norm bound on the lifted first-stage RK2 corrector $R_w^{(2)}$
(`\eqref{eq:res-def-d2}`, using $\sqrt{N_{\mathcal{E}}}$ since
$\mathsf{F}^{\mathfrak{1}} = \mathbf{F}\mathbf{1}_{N_{\mathcal{E}}}$). -/
theorem fullNorm_one_rk2Stage1CorrLifted_le (wL : FullState N_V N_E) :
    fullNorm 1 1 (rk2Stage1CorrLifted M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wL) ≤
      (1 / 4 : ℝ) * (‖(galReducedMass M_E Φ_e)⁻¹‖ * ‖P₂‖ * ‖F wL.1 wL.2.1 wL.2.2‖ + 1) *
        ‖(galReducedMass M_V Φ_v)⁻¹‖ * ‖P₁‖ * ‖F wL.1 wL.2.1 wL.2.2‖ * Real.sqrt N_E := by
  have hF1 : Matrix.qNorm 1 (forceOne F wL.1 wL.2.1 wL.2.2) ≤
      ‖F wL.1 wL.2.1 wL.2.2‖ * Real.sqrt N_E := by
    rw [forceOne_def]
    exact (qNorm_one_mulVec_le_l2OpNorm (F wL.1 wL.2.1 wL.2.2) (allOnesVec N_E)).trans_eq
      (by rw [allOnesVec_def, qNorm_one_allOnesVec])
  rw [rk2Stage1CorrLifted_def, rk2Stage1CorrE_def, rk2Stage1CorrX_def]
  exact (qNorm_one_rk2CorrPair_le M_V M_E hΦv hΦe hΦx P₁ P₂ (F wL.1 wL.2.1 wL.2.2)
    (forceOne F wL.1 wL.2.1 wL.2.2)).trans <|
    (mul_le_mul_of_nonneg_left hF1 (by positivity)).trans_eq (by ring)

/-- Euclidean norm bound on the RK2 half-step direction
$\tilde{\mathsf{F}}(\tilde{w}) + 2\Delta t R_w^{(2)}$ (`\eqref{eq:res-def-d3}`). -/
theorem fullNorm_one_rk2Stage1_dir_le {dt : ℝ} (hdt : 0 ≤ dt) (wL : FullState N_V N_E) :
    fullNorm 1 1 (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wL +
        (2 * dt) • rk2Stage1CorrLifted M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wL) ≤
      fullNorm 1 1 (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wL) +
        (1 / 2 : ℝ) * (‖(galReducedMass M_E Φ_e)⁻¹‖ * ‖P₂‖ * ‖F wL.1 wL.2.1 wL.2.2‖ + 1) *
          ‖(galReducedMass M_V Φ_v)⁻¹‖ * ‖P₁‖ * ‖F wL.1 wL.2.1 wL.2.2‖ * Real.sqrt N_E * dt := by
  have htri := fullNorm_add_le (Matrix.PosDef.one (n := Fin N_V) (R := ℝ)).posSemidef
    (Matrix.PosDef.one (n := Fin N_E) (R := ℝ)).posSemidef
    (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wL)
    ((2 * dt) • rk2Stage1CorrLifted M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wL)
  rw [fullNorm_smul, abs_of_nonneg (by positivity)] at htri
  linarith [mul_le_mul_of_nonneg_left
    (fullNorm_one_rk2Stage1CorrLifted_le M_V M_E F hΦv hΦe hΦx P₁ P₂ wL)
    (by positivity : 0 ≤ 2 * dt)]

/-- Euclidean norm bound on the lifted second-stage RK2 corrector
$(0, \Phi_e R_e^{(3)}, \Phi_x R_x^{(3)})$ (`\eqref{eq:res-e}`). -/
theorem fullNorm_one_rk2Stage2Corr_le (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    {dt : ℝ} (hdt : 0 < dt) (wHat : RedState n_v n_e n_x)
    (hF : ContDiff ℝ 2 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2))
    {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hbound :
      let wL := liftedState vOS eOS xOS Φ_v Φ_e Φ_x wHat
      let wLH := liftedState vOS eOS xOS Φ_v Φ_e Φ_x
        (romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat)
      ∀ i j : Fin (2 * N_V + N_E), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Matrix.qNorm (1 : Matrix (Fin N_V) (Fin N_V) ℝ) (secondPartial (forceOneFlat F)
          ((1 - s) • stateFlattenEquiv N_V N_E wL + s • stateFlattenEquiv N_V N_E wLH) i j) ≤ M₂) :
    let wL := liftedState vOS eOS xOS Φ_v Φ_e Φ_x wHat
    let wLH := liftedState vOS eOS xOS Φ_v Φ_e Φ_x
      (romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat)
    let dir := liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wL +
      (2 * dt) • rk2Stage1CorrLifted M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wL
    fullNorm 1 1 (0,
        Φ_e *ᵥ rk2Stage2CorrE M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat,
        Φ_x *ᵥ rk2Stage2CorrX M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat) ≤
      (1 / 4 : ℝ) * (‖(galReducedMass M_E Φ_e)⁻¹‖ * ‖P₂‖ * ‖F wLH.1 wLH.2.1 wLH.2.2‖ + 1) *
        ‖(galReducedMass M_V Φ_v)⁻¹‖ * ‖P₁‖ * (‖forceOneJacMat F wL‖ * fullNorm 1 1 dir +
          (1 / 4 : ℝ) * ((2 * N_V + N_E : ℕ) : ℝ) * M₂ * dt * fullNorm 1 1 dir ^ 2) := by
  dsimp only
  set wL := liftedState vOS eOS xOS Φ_v Φ_e Φ_x wHat
  set wLH := liftedState vOS eOS xOS Φ_v Φ_e Φ_x
    (romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat)
  set dir := liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wL +
    (2 * dt) • rk2Stage1CorrLifted M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wL
  obtain ⟨hRe, hRx⟩ := rk2Stage2Corr_taylor_rewrite M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
    hdt.ne' wHat hF
  rw [hRe, hRx]
  set rhs := forceOneFDeriv F wL (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wL) +
    (2 * dt) • (forceOneFDeriv F wL (rk2Stage1CorrLifted M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wL) +
      taylorRem4ForceOne F dt wL wLH)
  have hrhs_le : Matrix.qNorm 1 rhs ≤ ‖forceOneJacMat F wL‖ * fullNorm 1 1 dir +
      (1 / 4 : ℝ) * ((2 * N_V + N_E : ℕ) : ℝ) * M₂ * dt * fullNorm 1 1 dir ^ 2 := by
    rw [show rhs = forceOneFDeriv F wL dir + (2 * dt) • taylorRem4ForceOne F dt wL wLH by
      simp only [rhs, dir, map_add, map_smul, smul_add]; abel]
    have htri := Matrix.qNorm_add_le (Matrix.PosDef.one (n := Fin N_V) (R := ℝ)).posSemidef
      (forceOneFDeriv F wL dir) ((2 * dt) • taylorRem4ForceOne F dt wL wLH)
    rw [Matrix.qNorm_smul, abs_of_nonneg (by positivity)] at htri
    have hR4 := qNorm_one_taylorRem4ForceOne_le M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      dt wHat hF hM₂ hbound
    dsimp only at hR4
    linarith [qNorm_one_forceOneFDeriv_le F wL dir,
      mul_le_mul_of_nonneg_left hR4 (by positivity : 0 ≤ 2 * dt)]
  exact (qNorm_one_rk2CorrPair_le M_V M_E hΦv hΦe hΦx P₁ P₂ (F wLH.1 wLH.2.1 wLH.2.2) rhs).trans
    (mul_le_mul_of_nonneg_left hrhs_le (by positivity))

end StageBounds

private theorem fullNorm_galerkinForce_pair_le
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    (hΦv : Function.Injective Φ_v.mulVec) (hΦe : Function.Injective Φ_e.mulVec)
    (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ)
    (y₁ : Fin N_V → ℝ) (y₂ : Fin N_E → ℝ) :
    fullNorm M_V M_E
        (Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ y₁))),
          -(Φ_e *ᵥ ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ y₂)))), 0) ≤
      max ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
        max ‖P₁‖ ‖P₂‖ * (Matrix.qNorm 1 y₁ + Matrix.qNorm 1 y₂) := by
  set C₄n := max ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ ‖Matrix.posSemidefRpow (-1 / 2) M_E‖
  set C₅ := max ‖P₁‖ ‖P₂‖
  have h1 := fullNorm_le_add hMV.posSemidef hME.posSemidef
    (Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ y₁))),
      -(Φ_e *ᵥ ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ y₂)))), 0)
  rw [Matrix.qNorm_neg, Matrix.qNorm_zero, add_zero] at h1
  have hv : Matrix.qNorm M_V (Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ y₁)))) ≤
      C₄n * C₅ * Matrix.qNorm 1 y₁ :=
    (qNorm_galerkinProj_proj_le hMV hΦv P₁ y₁).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (by positivity))
      (Matrix.qNorm_nonneg 1 y₁)
  have he : Matrix.qNorm M_E (Φ_e *ᵥ ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ y₂)))) ≤
      C₄n * C₅ * Matrix.qNorm 1 y₂ :=
    (qNorm_galerkinProj_proj_le hME hΦe P₂ y₂).trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))
      (Matrix.qNorm_nonneg 1 y₂)
  linarith

section PolyCoeffs
variable (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
  (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
  (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ)

/-- Explicit nonnegative cubic polynomial coefficients $(A_0, A_1, A_2, A_3)$ bounding
$\|a^{(3)}\|_{M_{\mathcal{V}}, M_{\mathcal{E}}} \le A_0 + A_1 \Delta t + A_2 (\Delta t)^2 +
A_3 (\Delta t)^3$ (`\eqref{eq:rkCoeff-3}`–`\eqref{eq:derror-3b}`). -/
noncomputable def rkErrorCoeff3PolyCoeffs
    (M₃ M₀F M₀Ftilde M₁F1 M₁Ftv M₂F1 M₂Ftv : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  let C₄p := Real.sqrt (max ‖M_V‖ (max ‖M_E‖ 1)); let C₅ := max ‖P₁‖ ‖P₂‖
  let C₄n := max ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ ‖Matrix.posSemidefRpow (-1 / 2) M_E‖
  let Ke := ‖(galReducedMass M_E Φ_e)⁻¹‖ * ‖P₂‖ * M₀F + 1
  let Kv := ‖(galReducedMass M_V Φ_v)⁻¹‖ * ‖P₁‖
  let B₂ := (1 / 4 : ℝ) * Ke * Kv * M₀F * Real.sqrt N_E; let N : ℝ := ((2 * N_V + N_E : ℕ) : ℝ)
  ((1 / 6 : ℝ) * M₃ + C₄n * C₅ * (M₁F1 + M₁Ftv) * B₂ +
      (1 / 4 : ℝ) * C₄p * Ke * Kv * M₁F1 * M₀Ftilde +
      (1 / 8 : ℝ) * C₄n * C₅ * N * (M₂F1 + M₂Ftv) * M₀Ftilde ^ 2,
    (1 / 2 : ℝ) * C₄p * Ke * Kv * M₁F1 * B₂ +
      (1 / 2 : ℝ) * C₄n * C₅ * N * (M₂F1 + M₂Ftv) * M₀Ftilde * B₂ +
      (1 / 16 : ℝ) * C₄p * Ke * Kv * N * M₂F1 * M₀Ftilde ^ 2,
    (1 / 2 : ℝ) * C₄n * C₅ * N * (M₂F1 + M₂Ftv) * B₂ ^ 2 +
      (1 / 4 : ℝ) * C₄p * Ke * Kv * N * M₂F1 * M₀Ftilde * B₂,
    (1 / 4 : ℝ) * C₄p * Ke * Kv * N * M₂F1 * B₂ ^ 2)

/-- Definitional unfolding of `rkErrorCoeff3PolyCoeffs`. -/
theorem rkErrorCoeff3PolyCoeffs_def (M₃ M₀F M₀Ftilde M₁F1 M₁Ftv M₂F1 M₂Ftv : ℝ) :
    rkErrorCoeff3PolyCoeffs M_V M_E Φ_v Φ_e P₁ P₂ M₃ M₀F M₀Ftilde M₁F1 M₁Ftv M₂F1 M₂Ftv =
      let C₄p := Real.sqrt (max ‖M_V‖ (max ‖M_E‖ 1)); let C₅ := max ‖P₁‖ ‖P₂‖
      let C₄n := max ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ ‖Matrix.posSemidefRpow (-1 / 2) M_E‖
      let Ke := ‖(galReducedMass M_E Φ_e)⁻¹‖ * ‖P₂‖ * M₀F + 1
      let Kv := ‖(galReducedMass M_V Φ_v)⁻¹‖ * ‖P₁‖
      let B₂ := (1 / 4 : ℝ) * Ke * Kv * M₀F * Real.sqrt N_E; let N : ℝ := ((2 * N_V + N_E : ℕ) : ℝ)
      ((1 / 6 : ℝ) * M₃ + C₄n * C₅ * (M₁F1 + M₁Ftv) * B₂ +
          (1 / 4 : ℝ) * C₄p * Ke * Kv * M₁F1 * M₀Ftilde +
          (1 / 8 : ℝ) * C₄n * C₅ * N * (M₂F1 + M₂Ftv) * M₀Ftilde ^ 2,
        (1 / 2 : ℝ) * C₄p * Ke * Kv * M₁F1 * B₂ +
          (1 / 2 : ℝ) * C₄n * C₅ * N * (M₂F1 + M₂Ftv) * M₀Ftilde * B₂ +
          (1 / 16 : ℝ) * C₄p * Ke * Kv * N * M₂F1 * M₀Ftilde ^ 2,
        (1 / 2 : ℝ) * C₄n * C₅ * N * (M₂F1 + M₂Ftv) * B₂ ^ 2 +
          (1 / 4 : ℝ) * C₄p * Ke * Kv * N * M₂F1 * M₀Ftilde * B₂,
        (1 / 4 : ℝ) * C₄p * Ke * Kv * N * M₂F1 * B₂ ^ 2) := by rfl

/-- Nonnegativity of all four coefficients in `rkErrorCoeff3PolyCoeffs`. -/
theorem rkErrorCoeff3PolyCoeffs_nonneg {M₃ M₀F M₀Ftilde M₁F1 M₁Ftv M₂F1 M₂Ftv : ℝ}
    (hM₃ : 0 ≤ M₃) (hM₀F : 0 ≤ M₀F) (hM₀Ft : 0 ≤ M₀Ftilde)
    (hM₁F1 : 0 ≤ M₁F1) (hM₁Ftv : 0 ≤ M₁Ftv) (hM₂F1 : 0 ≤ M₂F1) (hM₂Ftv : 0 ≤ M₂Ftv) :
    let A := rkErrorCoeff3PolyCoeffs M_V M_E Φ_v Φ_e P₁ P₂ M₃ M₀F M₀Ftilde M₁F1 M₁Ftv M₂F1 M₂Ftv
    0 ≤ A.1 ∧ 0 ≤ A.2.1 ∧ 0 ≤ A.2.2.1 ∧ 0 ≤ A.2.2.2 := by
  rw [rkErrorCoeff3PolyCoeffs_def]; dsimp only
  have hC4n : 0 ≤ max ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ :=
    (norm_nonneg _).trans (le_max_left _ _)
  have hC5 : 0 ≤ max ‖P₁‖ ‖P₂‖ := (norm_nonneg _).trans (le_max_left _ _)
  exact ⟨by positivity, by positivity, by positivity, by positivity⟩

end PolyCoeffs

/-- Explicit cubic polynomial upper bound on $\|a^{(3)}\|_{M_{\mathcal{V}}, M_{\mathcal{E}}}$ for
$0 < \Delta t_n \le \Delta t$ (`\eqref{eq:rkCoeff-3}`–`\eqref{eq:derror-3b}`). -/
theorem rkErrorCoeff3_cubic_poly_bound
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    (hΦv : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_v)
    (hΦe : Matrix.IsQOrthonormal (1 : Matrix (Fin N_E) (Fin N_E) ℝ) Φ_e)
    (hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x)
    (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ)
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ}
    {tf t_n dt Δt : ℝ} (htf : 0 ≤ tf) (hdt : 0 < dt) (hdt_le : dt ≤ Δt)
    (hsub : Set.Icc t_n (t_n + dt) ⊆ Set.Icc 0 tf)
    (hsol : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat (Set.Icc 0 tf))
    (hF : ContDiff ℝ 2 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2))
    (wHatDisc : RedState n_v n_e n_x)
    {M₃ M₀F M₀Ftilde M₁F1 M₁Ftv M₂F1 M₂Ftv : ℝ}
    (hM₃ : 0 ≤ M₃) (hM₀F : 0 ≤ M₀F)
    (hM₁F1 : 0 ≤ M₁F1) (hM₁Ftv : 0 ≤ M₁Ftv) (hM₂F1 : 0 ≤ M₂F1) (hM₂Ftv : 0 ≤ M₂Ftv)
    (hbM₃ : ∀ s ∈ Set.Icc t_n (t_n + dt), fullNorm M_V M_E (iteratedDerivWithin 3
      (fun τ ↦ liftedState vOS eOS xOS Φ_v Φ_e Φ_x (vHat τ, eHat τ, xHat τ))
        (Set.Icc 0 tf) s) ≤ M₃)
    (hbF :
      let wD := liftedState vOS eOS xOS Φ_v Φ_e Φ_x wHatDisc
      let wDH := liftedState vOS eOS xOS Φ_v Φ_e Φ_x
        (romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHatDisc)
      ‖F wD.1 wD.2.1 wD.2.2‖ ≤ M₀F ∧ ‖F wDH.1 wDH.2.1 wDH.2.2‖ ≤ M₀F)
    (hbFt : fullNorm 1 1 (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂
      (liftedState vOS eOS xOS Φ_v Φ_e Φ_x wHatDisc)) ≤ M₀Ftilde)
    (hbJ :
      let wD := liftedState vOS eOS xOS Φ_v Φ_e Φ_x wHatDisc
      ‖forceOneJacMat F wD‖ ≤ M₁F1 ∧ ‖forceTvJacMat F wD‖ ≤ M₁Ftv)
    (hbH1 :
      let wD := liftedState vOS eOS xOS Φ_v Φ_e Φ_x wHatDisc
      let wDH := liftedState vOS eOS xOS Φ_v Φ_e Φ_x
        (romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHatDisc)
      ∀ i j : Fin (2 * N_V + N_E), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Matrix.qNorm (1 : Matrix (Fin N_V) (Fin N_V) ℝ) (secondPartial (forceOneFlat F)
          ((1 - s) • stateFlattenEquiv N_V N_E wD +
            s • stateFlattenEquiv N_V N_E wDH) i j) ≤ M₂F1)
    (hbHtv :
      let wD := liftedState vOS eOS xOS Φ_v Φ_e Φ_x wHatDisc
      let wDH := liftedState vOS eOS xOS Φ_v Φ_e Φ_x
        (romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHatDisc)
      ∀ i j : Fin (2 * N_V + N_E), ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Matrix.qNorm (1 : Matrix (Fin N_E) (Fin N_E) ℝ) (secondPartial (forceTvFlat F)
          ((1 - s) • stateFlattenEquiv N_V N_E wD +
            s • stateFlattenEquiv N_V N_E wDH) i j) ≤ M₂Ftv) :
    let A := rkErrorCoeff3PolyCoeffs M_V M_E Φ_v Φ_e P₁ P₂ M₃ M₀F M₀Ftilde M₁F1 M₁Ftv M₂F1 M₂Ftv
    fullNorm M_V M_E (rkErrorCoeff3 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
        vHat eHat xHat wHatDisc t_n dt) ≤
      A.1 + A.2.1 * Δt + A.2.2.1 * Δt ^ 2 + A.2.2.2 * Δt ^ 3 := by
  dsimp only
  set wD := liftedState vOS eOS xOS Φ_v Φ_e Φ_x wHatDisc
  set wDH := liftedState vOS eOS xOS Φ_v Φ_e Φ_x
    (romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHatDisc)
  set R₁ := taylorRem1 vHat eHat xHat t_n dt
  set R₂ := rk2Stage1CorrLifted M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wD
  set R₃e := rk2Stage2CorrE M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHatDisc
  set R₃x := rk2Stage2CorrX M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHatDisc
  set R₄1 := taylorRem4ForceOne F dt wD wDH; set R₄tv := taylorRem4ForceTv F dt wD wDH
  set dir := liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wD + (2 * dt) • R₂
  set C₄p := Real.sqrt (max ‖M_V‖ (max ‖M_E‖ 1)); set C₅ := max ‖P₁‖ ‖P₂‖
  set C₄n := max ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ ‖Matrix.posSemidefRpow (-1 / 2) M_E‖
  set Ke := ‖(galReducedMass M_E Φ_e)⁻¹‖ * ‖P₂‖ * M₀F + 1
  set Kv := ‖(galReducedMass M_V Φ_v)⁻¹‖ * ‖P₁‖
  set B₂ := (1 / 4 : ℝ) * Ke * Kv * M₀F * Real.sqrt N_E; set N : ℝ := ((2 * N_V + N_E : ℕ) : ℝ)
  have hC4n : 0 ≤ C₄n := (norm_nonneg _).trans (le_max_left _ _)
  have hC5 : 0 ≤ C₅ := (norm_nonneg _).trans (le_max_left _ _)
  have hΔt : 0 ≤ Δt := hdt.le.trans hdt_le; have hdir_nn := fullNorm_nonneg 1 1 dir
  set T₁ : FullState N_V N_E := (Φ_v *ᵥ R₁.1, Φ_e *ᵥ R₁.2.1, Φ_x *ᵥ R₁.2.2)
  set T₂ : FullState N_V N_E :=
    (Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ forceOneFDeriv F wD R₂))),
      -(Φ_e *ᵥ ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ forceTvFDeriv F wD R₂)))), 0)
  set T₃ : FullState N_V N_E := (0, -(Φ_e *ᵥ R₃e), -(Φ_x *ᵥ R₃x))
  set T₄ : FullState N_V N_E :=
    (Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ R₄1))),
      -(Φ_e *ᵥ ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ R₄tv)))), 0)
  have hsplit : rkErrorCoeff3 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat wHatDisc t_n dt = T₁ + T₂ + T₃ + T₄ := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [rkErrorCoeff3_def, T₁, T₂, T₃, T₄, Prod.fst_add, Matrix.mulVec_add]; abel
    · simp only [rkErrorCoeff3_def, T₁, T₂, T₃, T₄, Prod.snd_add, Prod.fst_add,
        Matrix.mulVec_sub, Matrix.mulVec_add]; abel
    · simp only [rkErrorCoeff3_def, T₁, T₂, T₃, T₄, Prod.snd_add, Matrix.mulVec_sub]; abel
  have htri : fullNorm M_V M_E (T₁ + T₂ + T₃ + T₄) ≤
      fullNorm M_V M_E T₁ + fullNorm M_V M_E T₂ + fullNorm M_V M_E T₃ + fullNorm M_V M_E T₄ := by
    linarith [fullNorm_add_le hMV.posSemidef hME.posSemidef (T₁ + T₂ + T₃) T₄,
      fullNorm_add_le hMV.posSemidef hME.posSemidef (T₁ + T₂) T₃,
      fullNorm_add_le hMV.posSemidef hME.posSemidef T₁ T₂]
  have hT1 : fullNorm M_V M_E T₁ ≤ (1 / 6 : ℝ) * M₃ :=
    fullNorm_lifted_taylorRem1_le hsol hF htf hdt.le hM₃ hsub hMV hME hbM₃
  have hR2_le : fullNorm 1 1 R₂ ≤ B₂ := by
    have hKe : ‖(galReducedMass M_E Φ_e)⁻¹‖ * ‖P₂‖ * ‖F wD.1 wD.2.1 wD.2.2‖ + 1 ≤ Ke := by
      linarith [mul_le_mul_of_nonneg_left hbF.1
        (by positivity : 0 ≤ ‖(galReducedMass M_E Φ_e)⁻¹‖ * ‖P₂‖)]
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul hKe hbF.1 (norm_nonneg _) (by positivity))
        (by positivity : 0 ≤ (1 / 4 : ℝ) * Kv)) (Real.sqrt_nonneg N_E)
    exact (fullNorm_one_rk2Stage1CorrLifted_le M_V M_E F hΦv hΦe hΦx P₁ P₂ wD).trans <| by
      dsimp only [B₂, Kv] at hmul ⊢; exact Eq.trans_le (by ring) (hmul.trans_eq (by ring))
  have hdir_le : fullNorm 1 1 dir ≤ M₀Ftilde + 2 * B₂ * Δt := by
    have h := fullNorm_add_le (Matrix.PosDef.one (n := Fin N_V) (R := ℝ)).posSemidef
      (Matrix.PosDef.one (n := Fin N_E) (R := ℝ)).posSemidef
      (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wD) ((2 * dt) • R₂)
    rw [fullNorm_smul, abs_of_nonneg (by positivity)] at h
    linarith [mul_le_mul (show 2 * dt ≤ 2 * Δt by linarith) hR2_le (fullNorm_nonneg 1 1 R₂)
      (by positivity)]
  have hdir_sq := pow_le_pow_left₀ hdir_nn hdir_le 2
  have hT2 : fullNorm M_V M_E T₂ ≤ C₄n * C₅ * (M₁F1 + M₁Ftv) * B₂ :=
    (fullNorm_galerkinForce_pair_le hMV hME hΦv.mulVec_injective hΦe.mulVec_injective
      P₁ P₂ (forceOneFDeriv F wD R₂) (forceTvFDeriv F wD R₂)).trans <|
      (mul_le_mul_of_nonneg_left (add_le_add
        ((qNorm_one_forceOneFDeriv_le F wD R₂).trans
          (mul_le_mul hbJ.1 hR2_le (fullNorm_nonneg 1 1 R₂) hM₁F1))
        ((qNorm_one_forceTvFDeriv_le F wD R₂).trans
          (mul_le_mul hbJ.2 hR2_le (fullNorm_nonneg 1 1 R₂) hM₁Ftv)))
        (by positivity)).trans_eq (by ring)
  have hT3 : fullNorm M_V M_E T₃ ≤ (1 / 4 : ℝ) * C₄p * Ke * Kv *
      (M₁F1 * (M₀Ftilde + 2 * B₂ * Δt) +
        (1 / 4 : ℝ) * N * M₂F1 * Δt * (M₀Ftilde + 2 * B₂ * Δt) ^ 2) := by
    have hneg : fullNorm 1 1 T₃ = fullNorm 1 1 (0, Φ_e *ᵥ R₃e, Φ_x *ᵥ R₃x) := by
      rw [show T₃ = -(0, Φ_e *ᵥ R₃e, Φ_x *ᵥ R₃x) from
        Prod.ext (by simp [T₃]) (Prod.ext (by simp [T₃]) (by simp [T₃])), fullNorm_neg]
    have hR3 := fullNorm_one_rk2Stage2Corr_le M_V M_E F hΦv hΦe hΦx P₁ P₂ vOS eOS xOS
      hdt wHatDisc hF hM₂F1 hbH1
    dsimp only at hR3
    have hKeH : ‖(galReducedMass M_E Φ_e)⁻¹‖ * ‖P₂‖ * ‖F wDH.1 wDH.2.1 wDH.2.2‖ + 1 ≤ Ke := by
      linarith [mul_le_mul_of_nonneg_left hbF.2
        (by positivity : 0 ≤ ‖(galReducedMass M_E Φ_e)⁻¹‖ * ‖P₂‖)]
    have hfac : (1 / 4 : ℝ) *
        (‖(galReducedMass M_E Φ_e)⁻¹‖ * ‖P₂‖ * ‖F wDH.1 wDH.2.1 wDH.2.2‖ + 1) *
        ‖(galReducedMass M_V Φ_v)⁻¹‖ * ‖P₁‖ ≤ (1 / 4 : ℝ) * Ke * Kv := by
      linarith [mul_le_mul_of_nonneg_right hKeH (by positivity : 0 ≤ (1 / 4 : ℝ) * Kv)]
    have hbr := add_le_add (mul_le_mul hbJ.1 hdir_le hdir_nn hM₁F1)
      (mul_le_mul (mul_le_mul_of_nonneg_left hdt_le (by positivity : 0 ≤ (1 / 4 : ℝ) * N * M₂F1))
        hdir_sq (sq_nonneg _) (by positivity))
    exact ((fullNorm_le_euclidean_mul M_V M_E T₃).trans_eq (by rw [hneg])).trans <|
      (mul_le_mul_of_nonneg_left (hR3.trans (mul_le_mul hfac hbr (by positivity) (by positivity)))
        (by positivity)).trans_eq (by ring)
  have hT4 : fullNorm M_V M_E T₄ ≤
      (1 / 8 : ℝ) * C₄n * C₅ * N * (M₂F1 + M₂Ftv) * (M₀Ftilde + 2 * B₂ * Δt) ^ 2 := by
    have h41 := qNorm_one_taylorRem4ForceOne_le M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      dt wHatDisc hF hM₂F1 hbH1
    have h4tv := qNorm_one_taylorRem4ForceTv_le M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      dt wHatDisc hF hM₂Ftv hbHtv
    dsimp only at h41 h4tv
    have hsum : Matrix.qNorm 1 R₄1 + Matrix.qNorm 1 R₄tv ≤
        (1 / 8 : ℝ) * N * (M₂F1 + M₂Ftv) * (M₀Ftilde + 2 * B₂ * Δt) ^ 2 :=
      (show Matrix.qNorm 1 R₄1 + Matrix.qNorm 1 R₄tv ≤
        (1 / 8 : ℝ) * N * (M₂F1 + M₂Ftv) * fullNorm 1 1 dir ^ 2 by linarith).trans
        (mul_le_mul_of_nonneg_left hdir_sq (by positivity))
    exact (fullNorm_galerkinForce_pair_le hMV hME hΦv.mulVec_injective hΦe.mulVec_injective
      P₁ P₂ R₄1 R₄tv).trans <| (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  rw [hsplit, rkErrorCoeff3PolyCoeffs_def]; dsimp only
  exact (show fullNorm M_V M_E (T₁ + T₂ + T₃ + T₄) ≤
    (1 / 6 : ℝ) * M₃ + C₄n * C₅ * (M₁F1 + M₁Ftv) * B₂ +
      (1 / 4 : ℝ) * C₄p * Ke * Kv * (M₁F1 * (M₀Ftilde + 2 * B₂ * Δt) +
        (1 / 4 : ℝ) * N * M₂F1 * Δt * (M₀Ftilde + 2 * B₂ * Δt) ^ 2) +
      (1 / 8 : ℝ) * C₄n * C₅ * N * (M₂F1 + M₂Ftv) * (M₀Ftilde + 2 * B₂ * Δt) ^ 2 by
    linarith).trans_eq (by ring)

end ThirdOrderBounds

/-! ### 4. Discrete Grönwall Induction (`\eqref{eq:derror-3c}`–`\eqref{eq:derror-4b}`) -/

section DiscreteGronwall

/-- Discrete Grönwall inequality for second-order Runge–Kutta error recurrences
$E_{j+1} \le (1 + \alpha_1 \Delta t_j + \alpha_2 (\Delta t_j)^2) E_j + (\Delta t_j)^3 B$
(`pap_rev.tex`, `\eqref{eq:derror-3c}`–`\eqref{eq:derror-4b}`). -/
theorem discrete_gronwall_rk2_step {N_t : ℕ} {tGrid E : ℕ → ℝ} {Δt α₁ α₂ B : ℝ}
    (ht0 : tGrid 0 = 0)
    (hstep : ∀ j < N_t, 0 ≤ tGrid (j + 1) - tGrid j ∧ tGrid (j + 1) - tGrid j ≤ Δt)
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hB : 0 ≤ B) (hE0 : 0 ≤ E 0)
    (hrec : ∀ j < N_t,
      E (j + 1) ≤ (1 + α₁ * (tGrid (j + 1) - tGrid j) +
        α₂ * (tGrid (j + 1) - tGrid j) ^ 2) * E j +
        (tGrid (j + 1) - tGrid j) ^ 3 * B) :
    ∀ n ≤ N_t, E n ≤
      Real.exp ((α₁ + α₂ * Δt) * tGrid n) * (E 0 + tGrid n * B * Δt ^ 2) := by
  have ht_nn : ∀ n ≤ N_t, 0 ≤ tGrid n := fun n ↦ by
    induction n with
    | zero => intro _; rw [ht0]
    | succ k ih => intro hn; have hk := Nat.lt_of_succ_le hn; linarith [ih hk.le, (hstep k hk).1]
  intro n hn
  induction n with
  | zero => simp [ht0]
  | succ k ih =>
    have hk : k < N_t := Nat.lt_of_succ_le hn
    set dt := tGrid (k + 1) - tGrid k; set lam := α₁ + α₂ * Δt
    have hdt0 : 0 ≤ dt := (hstep k hk).1; have hdtΔ : dt ≤ Δt := (hstep k hk).2
    have hΔ : 0 ≤ Δt := hdt0.trans hdtΔ; have hlam : 0 ≤ lam := by positivity
    have htk : 0 ≤ tGrid k := ht_nn k hk.le; have htk1 : 0 ≤ tGrid (k + 1) := ht_nn (k + 1) hn
    have htk_eq : tGrid (k + 1) = tGrid k + dt := by simp [dt]
    have hfac : 1 + α₁ * dt + α₂ * dt ^ 2 ≤ Real.exp (lam * dt) :=
      (show 1 + α₁ * dt + α₂ * dt ^ 2 ≤ lam * dt + 1 by
        have hsq : dt ^ 2 ≤ Δt * dt := by rw [sq]; exact mul_le_mul_of_nonneg_right hdtΔ hdt0
        simp only [lam]; linarith [mul_le_mul_of_nonneg_left hsq hα₂]).trans
        (Real.add_one_le_exp (lam * dt))
    have h1 : (1 + α₁ * dt + α₂ * dt ^ 2) * E k ≤
        Real.exp (lam * tGrid (k + 1)) * (E 0 + tGrid k * B * Δt ^ 2) :=
      ((mul_le_mul_of_nonneg_left (ih hk.le) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hfac (mul_nonneg (Real.exp_pos _).le (by positivity)))).trans_eq
        (by rw [← mul_assoc, ← Real.exp_add, htk_eq]; congr 2; ring)
    have h2 : dt ^ 3 * B ≤ Real.exp (lam * tGrid (k + 1)) * (dt * B * Δt ^ 2) :=
      ((Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdt0 hdtΔ 2)
        (by positivity : 0 ≤ dt * B))) : dt ^ 3 * B ≤ dt * B * Δt ^ 2).trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_exp (mul_nonneg hlam htk1)))
    exact ((hrec k hk).trans (add_le_add h1 h2)).trans_eq (by rw [htk_eq]; ring)

end DiscreteGronwall

/-! ### 5. Headline Theorem 5.3 (`\label{thm:fully-discrete-errbound}`, `\eqref{eq:derror}`) -/

section TheoremFiveThree

/-- Maximum timestep size $\Delta t = \max_{0 \le j \le N_t - 1}(t_{j+1} - t_j)$ over a temporal
partition (`\eqref{eq:derror}`), equal to `0` when `N_t = 0`. -/
def maxTimeStep (tGrid : ℕ → ℝ) (N_t : ℕ) : ℝ :=
  if h : N_t = 0 then 0
  else (Finset.range N_t).sup' (Finset.nonempty_range_iff.mpr h) fun j ↦ tGrid (j + 1) - tGrid j

/-- Definitional unfolding of `maxTimeStep`. -/
theorem maxTimeStep_def (tGrid : ℕ → ℝ) (N_t : ℕ) :
    maxTimeStep tGrid N_t =
      if h : N_t = 0 then 0
      else (Finset.range N_t).sup' (Finset.nonempty_range_iff.mpr h) fun j ↦
        tGrid (j + 1) - tGrid j := by rfl

/-- At `N_t = 0`, `maxTimeStep` vanishes. -/
@[simp, grind =]
theorem maxTimeStep_zero (tGrid : ℕ → ℝ) : maxTimeStep tGrid 0 = 0 := by simp [maxTimeStep_def]

/-- Every step increment `tGrid (j + 1) - tGrid j` (`j < N_t`) is bounded by `maxTimeStep`. -/
theorem le_maxTimeStep {tGrid : ℕ → ℝ} {N_t j : ℕ} (hj : j < N_t) :
    tGrid (j + 1) - tGrid j ≤ maxTimeStep tGrid N_t := by
  have hne : N_t ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le j) hj)
  rw [maxTimeStep_def]; simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun k ↦ tGrid (k + 1) - tGrid k) (Finset.mem_range.mpr hj)

/-- Nonnegativity of `maxTimeStep` on nondecreasing partitions. -/
theorem maxTimeStep_nonneg {tGrid : ℕ → ℝ} {N_t : ℕ}
    (hstep : ∀ j < N_t, 0 ≤ tGrid (j + 1) - tGrid j) : 0 ≤ maxTimeStep tGrid N_t := by
  by_cases h : N_t = 0
  · simp [h]
  · exact (hstep 0 (Nat.pos_of_ne_zero h)).trans (le_maxTimeStep (Nat.pos_of_ne_zero h))

/-- Upper bound `maxTimeStep tGrid N_t ≤ Δt` from step-wise upper bounds. -/
theorem maxTimeStep_le {tGrid : ℕ → ℝ} {N_t : ℕ} {Δt : ℝ} (hΔt : 0 ≤ Δt)
    (hstep : ∀ j < N_t, tGrid (j + 1) - tGrid j ≤ Δt) : maxTimeStep tGrid N_t ≤ Δt := by
  by_cases h : N_t = 0
  · simpa [h] using hΔt
  · rw [maxTimeStep_def]; simp only [h, ↓reduceDIte, Finset.sup'_le_iff]
    exact fun j hj ↦ hstep j (Finset.mem_range.mp hj)

variable {N_V N_E n_v n_e n_x : ℕ}

section Rollout
variable (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
  (F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ)
  (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
  (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
  (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
  (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ)
  (tGrid : ℕ → ℝ) (N_t : ℕ)

/-- Predicate stating that `wHatDisc` evolves by the RK2-average ROM-HR scheme
`\eqref{eq:RK2-avg-rom-hr}` over the `N_t` steps of `tGrid`. -/
def IsROMRK2AvgRollout (wHatDisc : ℕ → RedState n_v n_e n_x) : Prop :=
  ∀ j < N_t, wHatDisc (j + 1) =
    romRK2AvgStep M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      (tGrid (j + 1) - tGrid j) (wHatDisc j)

/-- Definitional unfolding of `IsROMRK2AvgRollout`. -/
theorem isROMRK2AvgRollout_def (wHatDisc : ℕ → RedState n_v n_e n_x) :
    IsROMRK2AvgRollout M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ tGrid N_t wHatDisc =
      (∀ j < N_t, wHatDisc (j + 1) =
        romRK2AvgStep M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
          (tGrid (j + 1) - tGrid j) (wHatDisc j)) := by rfl

/-- Equivalence unfolding of `IsROMRK2AvgRollout`. -/
theorem isROMRK2AvgRollout_iff (wHatDisc : ℕ → RedState n_v n_e n_x) :
    IsROMRK2AvgRollout M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ tGrid N_t wHatDisc ↔
      (∀ j < N_t, wHatDisc (j + 1) =
        romRK2AvgStep M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
          (tGrid (j + 1) - tGrid j) (wHatDisc j)) := by rfl

/-- The canonical rollout `romRK2AvgRollout` satisfies `IsROMRK2AvgRollout`. -/
theorem isROMRK2AvgRollout_romRK2AvgRollout (wHat₀ : RedState n_v n_e n_x) :
    IsROMRK2AvgRollout M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ tGrid N_t
      (romRK2AvgRollout M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
        (fun j ↦ tGrid (j + 1) - tGrid j) wHat₀) := fun _ _ ↦ romRK2AvgRollout_succ ..

end Rollout

private theorem tGrid_mono_of_step {N_t : ℕ} {tGrid : ℕ → ℝ}
    (hstep : ∀ j < N_t, 0 ≤ tGrid (j + 1) - tGrid j) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N_t) :
    tGrid a ≤ tGrid b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hk := Nat.lt_of_succ_le hb; linarith [ih (Nat.lt_succ_iff.mp hlt) hk.le, hstep k hk]

private theorem exists_nonneg_finset_bound {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a ∈ s, f a ≤ M := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, le_rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert a s _ ih =>
    obtain ⟨M, hM, hs⟩ := ih
    exact ⟨max (f a) M, hM.trans (le_max_right _ _), fun b hb ↦
      (Finset.mem_insert.mp hb).elim (fun h ↦ h ▸ le_max_left _ _)
        fun h ↦ (hs b h).trans (le_max_right _ _)⟩

private theorem exists_secondPartial_seg_bound {N m : ℕ} {g : (Fin N → ℝ) → Fin m → ℝ}
    (hg : ContDiff ℝ 2 g) (u v : Fin N → ℝ) (i k : Fin N) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Matrix.qNorm (1 : Matrix (Fin m) (Fin m) ℝ)
        (secondPartial g ((1 - s) • u + s • v) i k) ≤ M := by
  obtain ⟨s₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) <|
    ((continuous_qNorm_fin 1).comp ((continuous_secondPartial hg i k).comp (by fun_prop)) :
      Continuous fun s : ℝ ↦ Matrix.qNorm (1 : Matrix (Fin m) (Fin m) ℝ)
        (secondPartial g ((1 - s) • u + s • v) i k)).continuousOn
  exact ⟨_, Matrix.qNorm_nonneg 1 _, fun s hs ↦ hmax hs⟩

section MainBounds
variable {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
  (hMV : M_V.PosDef) (hME : M_E.PosDef)
  {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
  (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
  {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
  {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
  (hΦv : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_v)
  (hΦe : Matrix.IsQOrthonormal (1 : Matrix (Fin N_E) (Fin N_E) ℝ) Φ_e)
  (hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x)
  (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ)
  {K₁ K₂ K₃ K₄ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂)
  (hJacLip : ForceJacLipCondition M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ K₃ K₄)
  {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ}
include hMV hME hΦv hΦe hΦx hLip hJacLip

/-- Grid-uniform Theorem 5.3 (`\label{thm:fully-discrete-errbound}`, `\eqref{eq:derror}`): given
uniform domain bounds `M₃, M₀F, M₀Ftilde, M₁F1, M₁Ftv, M₂F1, M₂Ftv` and a step-size cap
`dtMax ≥ 0`, there exists a single constant `C > 0` independent of `N_t`, `tGrid`, and `wHatDisc`
establishing uniform second-order $O((\Delta t)^2)$ convergence. -/
theorem fully_discrete_truncation_error_bound_uniform {tf : ℝ} (htf : 0 ≤ tf)
    (hsol : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat (Set.Icc 0 tf))
    (hF : ContDiff ℝ 2 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2))
    {M₃ M₀F M₀Ftilde M₁F1 M₁Ftv M₂F1 M₂Ftv dtMax : ℝ}
    (hM₃ : 0 ≤ M₃) (hM₀F : 0 ≤ M₀F) (hM₀Ft : 0 ≤ M₀Ftilde)
    (hM₁F1 : 0 ≤ M₁F1) (hM₁Ftv : 0 ≤ M₁Ftv) (hM₂F1 : 0 ≤ M₂F1) (hM₂Ftv : 0 ≤ M₂Ftv)
    (hdtMax : 0 ≤ dtMax)
    (hbM₃ : ∀ s ∈ Set.Icc 0 tf, fullNorm M_V M_E (iteratedDerivWithin 3
      (fun τ ↦ liftedState vOS eOS xOS Φ_v Φ_e Φ_x (vHat τ, eHat τ, xHat τ))
        (Set.Icc 0 tf) s) ≤ M₃) :
    ∃ C > 0, ∀ (N_t : ℕ) (tGrid : ℕ → ℝ) (wHatDisc : ℕ → RedState n_v n_e n_x),
      tGrid 0 = 0 →
      (∀ j < N_t, 0 ≤ tGrid (j + 1) - tGrid j) →
      tGrid N_t ≤ tf →
      maxTimeStep tGrid N_t ≤ dtMax →
      IsROMRK2AvgRollout M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ tGrid N_t wHatDisc →
      (∀ j < N_t,
        let wD := liftedState vOS eOS xOS Φ_v Φ_e Φ_x (wHatDisc j)
        let wDH := liftedState vOS eOS xOS Φ_v Φ_e Φ_x
          (romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
            (tGrid (j + 1) - tGrid j) (wHatDisc j))
        ‖F wD.1 wD.2.1 wD.2.2‖ ≤ M₀F ∧ ‖F wDH.1 wDH.2.1 wDH.2.2‖ ≤ M₀F ∧
        fullNorm 1 1 (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ wD) ≤ M₀Ftilde ∧
        ‖forceOneJacMat F wD‖ ≤ M₁F1 ∧ ‖forceTvJacMat F wD‖ ≤ M₁Ftv ∧
        (∀ i k : Fin (2 * N_V + N_E), ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Matrix.qNorm (1 : Matrix (Fin N_V) (Fin N_V) ℝ) (secondPartial (forceOneFlat F)
            ((1 - s) • stateFlattenEquiv N_V N_E wD +
              s • stateFlattenEquiv N_V N_E wDH) i k) ≤ M₂F1) ∧
        (∀ i k : Fin (2 * N_V + N_E), ∀ s ∈ Set.Icc (0 : ℝ) 1,
          Matrix.qNorm (1 : Matrix (Fin N_E) (Fin N_E) ℝ) (secondPartial (forceTvFlat F)
            ((1 - s) • stateFlattenEquiv N_V N_E wD +
              s • stateFlattenEquiv N_V N_E wDH) i k) ≤ M₂Ftv)) →
      ∀ n ≤ N_t,
        fullNorm M_V M_E (discTruncError Φ_v Φ_e Φ_x vHat eHat xHat (wHatDisc n) (tGrid n)) ≤
          Real.exp (C * tGrid n) *
            (fullNorm M_V M_E (discTruncError Φ_v Φ_e Φ_x vHat eHat xHat (wHatDisc 0) 0) +
              C * maxTimeStep tGrid N_t ^ 2) := by
  set α₁ := Real.sqrt 3 * aprioriErrorConst M_V M_E P₁ P₂ K₁ K₂
  set α₂ := Real.sqrt 3 * rkErrorCoeff2Const M_V M_E P₁ P₂ K₁ K₃ K₄
  set A := rkErrorCoeff3PolyCoeffs M_V M_E Φ_v Φ_e P₁ P₂ M₃ M₀F M₀Ftilde M₁F1 M₁Ftv M₂F1 M₂Ftv
  set B := A.1 + A.2.1 * dtMax + A.2.2.1 * dtMax ^ 2 + A.2.2.2 * dtMax ^ 3
  set C := max (max (α₁ + α₂ * dtMax) (tf * B)) 1
  have hK₁ : 0 ≤ K₁ := ((forceLipCondition_iff M_V M_E F K₁ K₂).mp hLip).1.le
  have hα₁ : 0 ≤ α₁ := mul_nonneg (Real.sqrt_nonneg 3) (aprioriErrorConst_nonneg ..)
  have hα₂ : 0 ≤ α₂ :=
    mul_nonneg (Real.sqrt_nonneg 3) (rkErrorCoeff2Const_nonneg M_V M_E P₁ P₂ hK₁ K₃ K₄)
  obtain ⟨hA0, hA1, hA2, hA3⟩ := rkErrorCoeff3PolyCoeffs_nonneg M_V M_E Φ_v Φ_e P₁ P₂
    hM₃ hM₀F hM₀Ft hM₁F1 hM₁Ftv hM₂F1 hM₂Ftv
  have hB : 0 ≤ B := by positivity
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun N_t tGrid wHatDisc ht0 hstep htN hdtLe hroll hdom n hn ↦ ?_⟩
  set Δt := maxTimeStep tGrid N_t
  set E : ℕ → ℝ := fun k ↦
    fullNorm M_V M_E (discTruncError Φ_v Φ_e Φ_x vHat eHat xHat (wHatDisc k) (tGrid k))
  have hrec : ∀ j < N_t, E (j + 1) ≤
      (1 + α₁ * (tGrid (j + 1) - tGrid j) + α₂ * (tGrid (j + 1) - tGrid j) ^ 2) * E j +
        (tGrid (j + 1) - tGrid j) ^ 3 * B := by
    intro j hj
    set dt := tGrid (j + 1) - tGrid j; have hdt0 : 0 ≤ dt := hstep j hj
    have htj_eq : tGrid j + dt = tGrid (j + 1) := by simp [dt]
    have hsub : Set.Icc (tGrid j) (tGrid j + dt) ⊆ Set.Icc 0 tf := fun s hs ↦
      ⟨(ht0 ▸ tGrid_mono_of_step hstep (Nat.zero_le j) hj.le).trans hs.1,
        hs.2.trans (htj_eq ▸ (tGrid_mono_of_step hstep hj le_rfl).trans htN)⟩
    have hstep_b := discTruncError_step_norm_le hMV hME
      hΦv.mulVec_injective hΦe.mulVec_injective hΦx P₁ P₂ hLip vOS eOS xOS hJacLip
      htf hdt0 hsub hsol hF (wHatDisc j)
    dsimp only at hstep_b
    rw [htj_eq, ← ((isROMRK2AvgRollout_iff ..).mp hroll j hj)] at hstep_b
    rcases eq_or_lt_of_le hdt0 with hzero | hpos
    · have hzero' : dt = 0 := hzero.symm
      simpa only [E, dt, hzero', zero_pow (by norm_num : 3 ≠ 0), zero_mul, add_zero] using hstep_b
    · obtain ⟨hF1, hF2, hFt, hJ1, hJtv, hH1, hHtv⟩ := hdom j hj
      have hpoly := rkErrorCoeff3_cubic_poly_bound hMV hME vOS eOS xOS hΦv hΦe hΦx P₁ P₂
        htf hpos ((le_maxTimeStep hj).trans hdtLe) hsub hsol hF (wHatDisc j)
        hM₃ hM₀F hM₁F1 hM₁Ftv hM₂F1 hM₂Ftv (fun s hs ↦ hbM₃ s (hsub hs))
        ⟨hF1, hF2⟩ hFt ⟨hJ1, hJtv⟩ hH1 hHtv
      dsimp only at hpoly
      linarith [mul_le_mul_of_nonneg_left hpoly (pow_nonneg hdt0 3)]
  have hgron := discrete_gronwall_rk2_step ht0
    (fun j hj ↦ ⟨hstep j hj, le_maxTimeStep hj⟩) hα₁ hα₂ hB (fullNorm_nonneg M_V M_E _) hrec n hn
  have htn0 : 0 ≤ tGrid n := ht0 ▸ tGrid_mono_of_step hstep (Nat.zero_le n) hn
  have htn_le : tGrid n ≤ tf := (tGrid_mono_of_step hstep hn le_rfl).trans htN
  have hexp : Real.exp ((α₁ + α₂ * Δt) * tGrid n) ≤ Real.exp (C * tGrid n) :=
    Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right
      ((show α₁ + α₂ * Δt ≤ α₁ + α₂ * dtMax by linarith [mul_le_mul_of_nonneg_left hdtLe hα₂]).trans
        ((le_max_left _ _).trans (le_max_left _ _))) htn0
  have hlin : E 0 + tGrid n * B * Δt ^ 2 ≤
      fullNorm M_V M_E (discTruncError Φ_v Φ_e Φ_x vHat eHat xHat (wHatDisc 0) 0) + C * Δt ^ 2 := by
    have hE0 : E 0 =
        fullNorm M_V M_E (discTruncError Φ_v Φ_e Φ_x vHat eHat xHat (wHatDisc 0) 0) := by
      simp [E, ht0]
    have htB : tGrid n * B ≤ C :=
      (mul_le_mul_of_nonneg_right htn_le hB).trans ((le_max_right _ _).trans (le_max_left _ _))
    linarith [mul_le_mul_of_nonneg_right htB (sq_nonneg Δt)]
  exact hgron.trans (mul_le_mul hexp hlin
    (add_nonneg (fullNorm_nonneg M_V M_E _) (by positivity)) (Real.exp_pos _).le)

/-- Theorem 5.3 (`\label{thm:fully-discrete-errbound}`, `\eqref{eq:derror}`): a priori discrete
truncation error bound between a continuous-in-time ROM-HR trajectory and an RK2-average ROM-HR
discrete trajectory on any partition of `[0, tf]`. -/
theorem fully_discrete_truncation_error_bound {tf : ℝ} (htf : 0 < tf)
    (hsol : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat (Set.Icc 0 tf))
    (hF : ContDiff ℝ 2 (fun w : FullState N_V N_E ↦ F w.1 w.2.1 w.2.2))
    {N_t : ℕ} {tGrid : ℕ → ℝ} {wHatDisc : ℕ → RedState n_v n_e n_x}
    (ht0 : tGrid 0 = 0) (hstep : ∀ j < N_t, 0 ≤ tGrid (j + 1) - tGrid j) (htN : tGrid N_t ≤ tf)
    (hroll : IsROMRK2AvgRollout M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ tGrid N_t wHatDisc) :
    ∃ C > 0, ∀ n ≤ N_t,
      fullNorm M_V M_E (discTruncError Φ_v Φ_e Φ_x vHat eHat xHat (wHatDisc n) (tGrid n)) ≤
        Real.exp (C * tGrid n) *
          (fullNorm M_V M_E (discTruncError Φ_v Φ_e Φ_x vHat eHat xHat (wHatDisc 0) 0) +
            C * maxTimeStep tGrid N_t ^ 2) := by
  obtain ⟨t₀, _, hmax3⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr htf.le) <|
    (continuous_fullNorm M_V M_E).comp_continuousOn
      (hsol.continuousOn_iteratedDerivWithin_three_liftedState hF htf)
  let wD : ℕ → FullState N_V N_E := fun j ↦ liftedState vOS eOS xOS Φ_v Φ_e Φ_x (wHatDisc j)
  let wDH : ℕ → FullState N_V N_E := fun j ↦ liftedState vOS eOS xOS Φ_v Φ_e Φ_x
    (romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ (tGrid (j + 1) - tGrid j) (wHatDisc j))
  obtain ⟨M₀F, hM₀F, hbM₀F⟩ := exists_nonneg_finset_bound (Finset.range N_t) fun j ↦
    max ‖F (wD j).1 (wD j).2.1 (wD j).2.2‖ ‖F (wDH j).1 (wDH j).2.1 (wDH j).2.2‖
  obtain ⟨M₀Ft, hM₀Ft, hbM₀Ft⟩ := exists_nonneg_finset_bound (Finset.range N_t) fun j ↦
    fullNorm 1 1 (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ (wD j))
  obtain ⟨M₁F1, hM₁F1, hbM₁F1⟩ := exists_nonneg_finset_bound (Finset.range N_t)
    (fun j ↦ ‖forceOneJacMat F (wD j)‖)
  obtain ⟨M₁Ftv, hM₁Ftv, hbM₁Ftv⟩ := exists_nonneg_finset_bound (Finset.range N_t)
    (fun j ↦ ‖forceTvJacMat F (wD j)‖)
  let idxSet : Finset (ℕ × Fin (2 * N_V + N_E) × Fin (2 * N_V + N_E)) :=
    Finset.range N_t ×ˢ (Finset.univ ×ˢ Finset.univ)
  obtain ⟨M₂F1, hM₂F1, hbM₂F1⟩ := exists_nonneg_finset_bound idxSet fun p ↦
    (exists_secondPartial_seg_bound (contDiff_forceOneFlat hF)
      (stateFlattenEquiv N_V N_E (wD p.1)) (stateFlattenEquiv N_V N_E (wDH p.1)) p.2.1 p.2.2).choose
  obtain ⟨M₂Ftv, hM₂Ftv, hbM₂Ftv⟩ := exists_nonneg_finset_bound idxSet fun p ↦
    (exists_secondPartial_seg_bound (contDiff_forceTvFlat hF)
      (stateFlattenEquiv N_V N_E (wD p.1)) (stateFlattenEquiv N_V N_E (wDH p.1)) p.2.1 p.2.2).choose
  obtain ⟨C, hC, hbound⟩ := fully_discrete_truncation_error_bound_uniform hMV hME vOS eOS xOS
    hΦv hΦe hΦx P₁ P₂ hLip hJacLip htf.le hsol hF (fullNorm_nonneg M_V M_E _)
    hM₀F hM₀Ft hM₁F1 hM₁Ftv hM₂F1 hM₂Ftv (maxTimeStep_nonneg hstep) (fun s hs ↦ hmax3 hs)
  refine ⟨C, hC, hbound N_t tGrid wHatDisc ht0 hstep htN le_rfl hroll fun j hj ↦ ?_⟩
  have hmem : j ∈ Finset.range N_t := Finset.mem_range.mpr hj
  have hidx : ∀ i k, (j, i, k) ∈ idxSet := fun i k ↦
    Finset.mem_product.mpr ⟨hmem, Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ k⟩⟩
  refine ⟨(le_max_left _ _).trans (hbM₀F j hmem), (le_max_right _ _).trans (hbM₀F j hmem),
    hbM₀Ft j hmem, hbM₁F1 j hmem, hbM₁Ftv j hmem, fun i k s hs ↦ ?_, fun i k s hs ↦ ?_⟩
  · exact ((exists_secondPartial_seg_bound (contDiff_forceOneFlat hF)
      (stateFlattenEquiv N_V N_E (wD j)) (stateFlattenEquiv N_V N_E (wDH j)) i k).choose_spec.2
      s hs).trans (hbM₂F1 (j, i, k) (hidx i k))
  · exact ((exists_secondPartial_seg_bound (contDiff_forceTvFlat hF)
      (stateFlattenEquiv N_V N_E (wD j)) (stateFlattenEquiv N_V N_E (wDH j)) i k).choose_spec.2
      s hs).trans (hbM₂Ftv (j, i, k) (hidx i k))

end MainBounds

end TheoremFiveThree

/-! ### 6. Joint Non-Vacuity Witness on `Fin 2` -/

/-- Concrete joint non-vacuity witness for Theorem 5.3 on `Fin 2` with non-identity SPD mass
matrices, nonzero `C^2` force matrix, orthonormal bases, nontrivial oblique DEIM projectors,
`ForceLipCondition`, `ForceJacLipCondition`, `IsSemidiscreteROMHRSol` on `[0, 1]`, and a
nontrivial `N_t = 2` RK2-average trajectory with strictly positive initial truncation error. -/
theorem exists_fully_discrete_truncation_error_witness_fin_two :
    ∃ (M_V M_E : Matrix (Fin 2) (Fin 2) ℝ)
      (F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (vOS eOS xOS : Fin 2 → ℝ)
      (Φ_v Φ_e Φ_x U₁ U₂ Z₁ Z₂ : Matrix (Fin 2) (Fin 1) ℝ)
      (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ)
      (vHat eHat xHat : ℝ → Fin 1 → ℝ)
      (K₁ K₂ K₃ K₄ : ℝ) (tGrid : ℕ → ℝ) (wHatDisc : ℕ → RedState 1 1 1),
      M_V.PosDef ∧ M_V ≠ 1 ∧ M_E.PosDef ∧ M_E ≠ 1 ∧
      F (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ≠ 0 ∧
      ContDiff ℝ 2 (fun w : FullState 2 2 ↦ F w.1 w.2.1 w.2.2) ∧
      Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Φ_v ∧
      Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Φ_e ∧
      Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Φ_x ∧
      P₁ = deimObliqProj U₁ Z₁ ∧ P₁ ≠ 0 ∧ P₁ ≠ 1 ∧
      P₂ = deimObliqProj U₂ Z₂ ∧ P₂ ≠ 0 ∧ P₂ ≠ 1 ∧
      ForceLipCondition M_V M_E F K₁ K₂ ∧
      ForceJacLipCondition M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ K₃ K₄ ∧
      IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
        vHat eHat xHat (Set.Icc 0 1) ∧
      tGrid 0 = 0 ∧ (∀ j < 2, 0 ≤ tGrid (j + 1) - tGrid j) ∧ tGrid 2 ≤ 1 ∧
      maxTimeStep tGrid 2 = 1 / 2 ∧
      IsROMRK2AvgRollout M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ tGrid 2 wHatDisc ∧
      wHatDisc 0 ≠ wHatDisc 1 ∧ wHatDisc 1 ≠ wHatDisc 2 ∧
      0 < fullNorm M_V M_E (discTruncError Φ_v Φ_e Φ_x vHat eHat xHat (wHatDisc 0) 0) := by
  let M_V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  let M_E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 5]
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ _ _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 0
  let vOS : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let eOS : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0; let xOS : Fin 2 → ℝ := fun _ ↦ 0
  let Φ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let U₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let U₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  let Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.deimSelectionMatrix (fun _ : Fin 1 ↦ (0 : Fin 2))
  let P₁ := deimObliqProj U₁ Z; let P₂ := deimObliqProj U₂ Z
  let vHat : ℝ → Fin 1 → ℝ := fun t _ ↦ -t; let tGrid : ℕ → ℝ := fun n ↦ (n : ℝ) / 2
  let eHat : ℝ → Fin 1 → ℝ := fun t _ ↦ t / 2 - t ^ 2 / 4
  let xHat : ℝ → Fin 1 → ℝ := fun t _ ↦ t - t ^ 2 / 2
  let wHat₀ : RedState 1 1 1 := (fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0)
  let wHatDisc : ℕ → RedState 1 1 1 :=
    romRK2AvgRollout M_V M_E F vOS eOS xOS Φ Φ Φ P₁ P₂ (fun j ↦ tGrid (j + 1) - tGrid j) wHat₀
  have hMV : M_V.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hME : M_E.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hΦ : Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Φ := by
    rw [Matrix.isQOrthonormal_def]; ext i j; fin_cases i; fin_cases j; simp [Φ, Matrix.mul_apply]
  have hdeim : ∀ U : Matrix (Fin 2) (Fin 1) ℝ, U 0 0 = 1 → deimObliqProj U Z = U * Zᵀ := by
    intro U hU
    have hZ : Zᵀ * U = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [Z, Matrix.transpose_deimSelectionMatrix_mul, hU]
    have h1p : (1 : Matrix (Fin 1) (Fin 1) ℝ).pinv = 1 := by
      rw [Matrix.pinv_eq_of_mulVec_injective fun _ _ h ↦ by simpa only [Matrix.one_mulVec] using h]
      simp
    rw [deimObliqProj_def, hZ, h1p, Matrix.mul_one]
  have hP1 : P₁ = Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0 := by
    rw [show P₁ = U₁ * Zᵀ from hdeim U₁ rfl]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₁, Z, Matrix.mul_apply]
  have hP2 : P₂ = Matrix.of fun i j ↦ if j = 0 then (if i = 0 then (1 : ℝ) else -1) else 0 := by
    rw [show P₂ = U₂ * Zᵀ from hdeim U₂ (by simp [U₂])]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₂, Z, Matrix.mul_apply]
  have hMV_inv : (galReducedMass M_V Φ)⁻¹ = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i; fin_cases j; simp [galReducedMass_def, M_V, Φ, Matrix.mul_apply]
  have hME_inv : (galReducedMass M_E Φ)⁻¹ = Matrix.of fun _ _ ↦ (1 / 4 : ℝ) :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i; fin_cases j; simp [galReducedMass_def, M_E, Φ, Matrix.mul_apply]
  let tv : FullState 2 2 → Fin 2 → ℝ := fun w j ↦ if j = 0 then 2 * w.1 0 else 0
  have hF1_eq : (fun w : FullState 2 2 ↦ forceOne F w.1 w.2.1 w.2.2) =
      fun _ i ↦ if i = 0 then (2 : ℝ) else 0 := by
    ext w i; fin_cases i <;> simp [F, forceOne_apply, Matrix.mulVec, dotProduct]
  have hFtv_eq : (fun w : FullState 2 2 ↦ forceTv F w.1 w.2.1 w.2.2) = tv := by
    ext w j; fin_cases j <;> simp [F, tv, forceTv_apply, Matrix.mulVec, dotProduct]
  have hLip : ForceLipCondition M_V M_E F 1 2 := by
    rw [forceLipCondition_iff]; refine ⟨by norm_num, by norm_num, fun w w' ↦ ⟨?_, ?_⟩⟩
    · rw [congrFun hF1_eq w, congrFun hF1_eq w', sub_self, Matrix.qNorm_zero, one_mul]
      exact fullNorm_nonneg M_V M_E _
    · have h1 := (Matrix.PosDef.one (n := Fin 2) (R := ℝ)).posSemidef
      refine (sq_le_sq₀ (Matrix.qNorm_nonneg 1 _)
        (mul_nonneg (by norm_num) (fullNorm_nonneg M_V M_E _))).mp ?_
      rw [Matrix.qNorm_sq h1, mul_pow, fullNorm_sq hMV.posSemidef hME.posSemidef, fullNormSq_eq_sum,
        Matrix.qNormSq_one, congrFun hFtv_eq w, congrFun hFtv_eq w', Prod.fst_sub]
      rw [show (tv w - tv w') ⬝ᵥ (tv w - tv w') = 4 * (w.1 0 - w'.1 0) ^ 2 by
        simp [tv, dotProduct, Fin.sum_univ_two]; ring]
      rw [show Matrix.qNormSq M_V (w.1 - w'.1) =
          2 * (w.1 0 - w'.1 0) ^ 2 + 3 * (w.1 1 - w'.1 1) ^ 2 by
        simp [M_V, Matrix.qNormSq_def, Matrix.qInner_def, dotProduct, Matrix.mulVec,
          Fin.sum_univ_two]; ring]
      nlinarith [Matrix.qNormSq_nonneg hME.posSemidef (w - w').2.1,
        Matrix.qNormSq_nonneg h1 (w - w').2.2, sq_nonneg (w.1 0 - w'.1 0),
        sq_nonneg (w.1 1 - w'.1 1)]
  have hJacLip : ForceJacLipCondition M_V M_E F Φ Φ Φ P₁ P₂ 1 1 := by
    rw [forceJacLipCondition_iff]; refine ⟨by norm_num, by norm_num, fun w w' ↦ ⟨?_, ?_⟩⟩
    · have hfd : ∀ u : FullState 2 2, forceOneFDeriv F u = 0 := fun u ↦ by
        rw [forceOneFDeriv_def, hF1_eq]; exact fderiv_const_apply _
      simp [hfd, fullNorm_nonneg]
    · let Ltv : FullState 2 2 →L[ℝ] (Fin 2 → ℝ) := LinearMap.toContinuousLinearMap
        { toFun := tv
          map_add' := fun a b ↦ by ext j; fin_cases j <;> simp [tv]; ring
          map_smul' := fun c a ↦ by ext j; fin_cases j <;> simp [tv]; ring }
      have hfd : ∀ u : FullState 2 2, forceTvFDeriv F u = Ltv := fun u ↦ by
        rw [forceTvFDeriv_def, hFtv_eq]; exact Ltv.hasFDerivAt.fderiv
      rw [show forceTvFDeriv F w (liftedROMForce M_V M_E F Φ Φ Φ P₁ P₂ w) -
          forceTvFDeriv F w' (liftedROMForce M_V M_E F Φ Φ Φ P₁ P₂ w') = 0 by
        rw [hfd w, hfd w']; ext j
        change tv (liftedROMForce M_V M_E F Φ Φ Φ P₁ P₂ w) j -
          tv (liftedROMForce M_V M_E F Φ Φ Φ P₁ P₂ w') j = 0
        simp only [tv, liftedROMForce_def, congrFun hF1_eq w, congrFun hF1_eq w', sub_self],
        Matrix.qNorm_zero, one_mul]
      exact fullNorm_nonneg M_V M_E _
  have hsol : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ Φ Φ P₁ P₂
      vHat eHat xHat (Set.Icc 0 1) := by
    rw [isSemidiscreteROMHRSol_iff]; intro t _
    refine ⟨?_, ?_, ?_⟩
    · rw [show -((galReducedMass M_V Φ)⁻¹ *ᵥ (Φᵀ *ᵥ (P₁ *ᵥ forceOne F (liftedField vOS Φ (vHat t))
          (liftedField eOS Φ (eHat t)) (liftedField xOS Φ (xHat t))))) = fun _ ↦ (-1 : ℝ) by
        ext i; fin_cases i
        simp [hMV_inv, hP1, Φ, F, forceOne_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply],
        hasDerivAt_pi]
      intro i; fin_cases i; exact (hasDerivAt_id' t).neg
    · rw [show (galReducedMass M_E Φ)⁻¹ *ᵥ (Φᵀ *ᵥ (P₂ *ᵥ forceTv F (liftedField vOS Φ (vHat t))
          (liftedField eOS Φ (eHat t)) (liftedField xOS Φ (xHat t)))) = fun _ ↦ (1 / 2 - t / 2) by
        ext i; fin_cases i
        simp [hME_inv, hP2, Φ, F, vOS, vHat, liftedField_def, forceTv_apply, Matrix.mulVec,
          dotProduct]; ring, hasDerivAt_pi]
      intro i; fin_cases i
      convert ((hasDerivAt_id' t).div_const 2).fun_sub ((hasDerivAt_pow 2 t).div_const 4) using 1
      norm_num; ring
    · rw [show Φᵀ *ᵥ liftedField vOS Φ (vHat t) = fun _ ↦ (1 - t : ℝ) by
        ext i; fin_cases i; simp [Φ, vOS, vHat, liftedField_def, Matrix.mulVec, dotProduct]; ring,
        hasDerivAt_pi]
      intro i; fin_cases i
      convert (hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).div_const 2) using 1; norm_num
  have hdt_eq : ∀ j : ℕ, tGrid (j + 1) - tGrid j = 1 / 2 := fun j ↦ by
    simp only [tGrid, Nat.cast_add, Nat.cast_one]; ring
  have hw_ne : ∀ j : ℕ, wHatDisc j ≠ wHatDisc (j + 1) := fun j h ↦ by
    have h0 := congrFun (congrArg Prod.fst h) 0
    have h1 : (wHatDisc (j + 1)).1 0 = (wHatDisc j).1 0 - 1 / 2 := by
      rw [show wHatDisc (j + 1) = romRK2AvgStep M_V M_E F vOS eOS xOS Φ Φ Φ P₁ P₂
        (tGrid (j + 1) - tGrid j) (wHatDisc j) from romRK2AvgRollout_succ .., romRK2AvgStep_def]
      dsimp only; rw [hdt_eq]
      simp [hMV_inv, hP1, Φ, F, forceOne_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    linarith
  refine ⟨M_V, M_E, F, vOS, eOS, xOS, Φ, Φ, Φ, U₁, U₂, Z, Z, P₁, P₂, vHat, eHat, xHat,
    1, 2, 1, 1, tGrid, wHatDisc,
    hMV, fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num [M_V] at h0,
    hME, fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num [M_E] at h0,
    fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num [F] at h0,
    contDiff_const, hΦ, hΦ, hΦ, rfl,
    fun h ↦ by have h0 := congrFun (congrFun (hP1.symm.trans h) 0) 0; norm_num at h0,
    fun h ↦ by have h0 := congrFun (congrFun (hP1.symm.trans h) 1) 0; norm_num at h0, rfl,
    fun h ↦ by have h0 := congrFun (congrFun (hP2.symm.trans h) 0) 0; norm_num at h0,
    fun h ↦ by have h0 := congrFun (congrFun (hP2.symm.trans h) 1) 0; norm_num at h0,
    hLip, hJacLip, hsol, by simp [tGrid], fun j _ ↦ by rw [hdt_eq]; norm_num, by norm_num [tGrid],
    le_antisymm (maxTimeStep_le (by norm_num) fun j _ ↦ (hdt_eq j).le)
      ((hdt_eq 0).symm.le.trans (le_maxTimeStep (by norm_num : 0 < 2))),
    isROMRK2AvgRollout_romRK2AvgRollout M_V M_E F vOS eOS xOS Φ Φ Φ P₁ P₂ tGrid 2 wHat₀,
    hw_ne 0, hw_ne 1, lt_of_le_of_ne (fullNorm_nonneg M_V M_E _) (Ne.symm fun h0 ↦ by
      have hfst := congrFun (congrArg Prod.fst ((fullNorm_eq_zero_iff hMV hME).mp h0)) 0
      simp [discTruncError_def, wHatDisc, wHat₀, vHat, Φ, Matrix.mulVec, dotProduct] at hfst)⟩

end Papers.arxiv_2104_11404
