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

public import PaperLib.NumericalAnalysis.ModelReduction.Deim
public import Papers.arxiv_2104_11404.LagrangianFOM
public import Papers.arxiv_2104_11404.WeightedNormsAndProjection

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Projection-Based Reduced Order Model, Hyper-Reduction, RK2-Average, and SNS

Formalization of Sections 3.1–3.4 and 3.6, `\eqref{eq:rom-hr-re}`, `\eqref{eq:combinedApproxForce}`,
and `\eqref{eq:consistency-velocity-1}`–`\eqref{eq:consistency-velocity}` of Copeland, Cheung,
Huynh, and Choi, *Reduced order models for Lagrangian hydrodynamics* (`arXiv:2104.11404`,
compiled `pap_rev.tex`, lines 553–902, 982–1002, 1577–1591, 1980–1995, 2170–2210).

## Main declarations and source correspondence

- **Sec. 3.1 (`\eqref{eq:subspces}`–`\eqref{eq:rom-sol}`)**: `reducedSubspace`,
  `mem_reducedSubspace_iff`, `finrank_reducedSubspace_of_injective`,
  `finrank_reducedSubspace_of_isQOrthonormal`, `liftedField`, `liftedState` (with `_zero`, `_sub`,
  `hasDerivAt_*`, `continuous_*`, `transpose_mulVec_liftedField`), `IsOverdeterminedROMSol`.
- **Sec. 3.2 (`\eqref{eq:rom-denseRHS}`–`\eqref{eq:rmass}`)**:
  `galReducedMass_eq_one_of_isQOrthonormal`, `IsDenseRHSGalerkinROMSol`, `IsGalerkinROMSol`,
  `isOverdeterminedROMSol_imp_galerkinROMSol`,
  `isDenseRHSGalerkinROMSol_iff_galerkinROMSol_of_isQOrthonormal`,
  `isGalerkinROMSol_iff_of_isQOrthonormal`.
- **Sec. 3.3 (`\eqref{eq:DEIM_approx}`–`\eqref{eq:combinedROMForce}`), `\eqref{eq:rom-hr-re}`,
  `\eqref{eq:combinedApproxForce}`**: `hyperReducedCoords` (with `_deimSelectionMatrix`,
  `mulVec_hyperReducedCoords_eq_deimObliqProj`, `_minimizes_ls`), `combinedROMForce`,
  `liftedROMForce`, `liftedROMForce_eq_mulVec_combinedROMForce`, `IsSemidiscreteROMHRSol` (with
  `_iff_reducedMass_mulDeriv`, `_iff_combined`, `_one_iff_galerkin`, `.hasDerivAt_liftedState`,
  `.lifted_mass_deriv`).
- **Sec. 3.4 (`\eqref{eq:RK2-avg-rom-hr}`, `\eqref{eq:discretesolrepresentation}`),
  `\eqref{eq:consistency-velocity-1}`–`\eqref{eq:consistency-velocity}`**: `romRK2AvgStage1`,
  `romRK2AvgStep`, `romRK2AvgRollout`, `lifted_romRK2AvgStage1_velocity`,
  `lifted_romRK2AvgStep_velocity`, `lifted_romRK2Avg_avgVelocity_eq`,
  `lifted_romRK2Avg_avgVelocity_sub_half`, `lifted_romRK2Avg_avgVelocity_eq_half_add`.
- **Sec. 3.6 (`\eqref{eq:rom-hr-sns}`) & non-vacuity**: `sns_reducedMass_eq`,
  `IsSemidiscreteROMSNSSol`, `isSemidiscreteROMHRSol_sns_iff`,
  `exists_isSemidiscreteROMHRSol_fin_two`.

## Formalization notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2104_11404

private theorem mulVec_inv_mulVec_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (y : Fin n → ℝ) : M *ᵥ (M⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
    Matrix.one_mulVec]

private theorem inv_mulVec_mulVec_of_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (y : Fin n → ℝ) : M⁻¹ *ᵥ (M *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
    Matrix.one_mulVec]

private theorem hasDerivAt_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {u : ℝ → Fin n → ℝ} {du : Fin n → ℝ} {t : ℝ} (h : HasDerivAt u du t) :
    HasDerivAt (fun τ ↦ A *ᵥ u τ) (A *ᵥ du) t := by
  rw [hasDerivAt_pi]; intro i; simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pi.mp h j).const_mul (A i j)

/-! ### 1. Solution Representation and Overdetermined ROM System -/

section SolutionRepresentation

/-- Trial subspace spanned by the columns of a reduced basis matrix `Φ`. -/
def reducedSubspace {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) : Submodule ℝ (Fin N → ℝ) :=
  Submodule.span ℝ (Set.range Φ.col)
/-- Definitional unfolding of `reducedSubspace`. -/
theorem reducedSubspace_def {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) :
    reducedSubspace Φ = Submodule.span ℝ (Set.range Φ.col) := by rfl

/-- Membership characterization `u ∈ reducedSubspace Φ ↔ ∃ a, Φ *ᵥ a = u`. -/
theorem mem_reducedSubspace_iff {N r : ℕ} (Φ : Matrix (Fin N) (Fin r) ℝ) (u : Fin N → ℝ) :
    u ∈ reducedSubspace Φ ↔ ∃ a : Fin r → ℝ, Φ *ᵥ a = u := by
  rw [reducedSubspace_def]
  refine ⟨fun hu ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · have hle : Submodule.span ℝ (Set.range Φ.col) ≤ LinearMap.range Φ.mulVecLin :=
      Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸
        ⟨Pi.single j (1 : ℝ), by ext i; simp [Matrix.mulVec_single]⟩
    exact hle hu
  · rw [← ha, show Φ *ᵥ a = ∑ j : Fin r, a j • Φ.col j by
      ext i; simp [Matrix.mulVec, dotProduct, mul_comm]]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- When `Φ.mulVec` is injective, `reducedSubspace Φ` has dimension `r`. -/
theorem finrank_reducedSubspace_of_injective {N r : ℕ} {Φ : Matrix (Fin N) (Fin r) ℝ}
    (hΦ : Function.Injective Φ.mulVec) : Module.finrank ℝ (reducedSubspace Φ) = r := by
  rw [reducedSubspace_def, finrank_span_eq_card (Matrix.mulVec_injective_iff.mp hΦ),
    Fintype.card_fin]

/-- When `Φ` has `Q`-orthonormal columns, `reducedSubspace Φ` has dimension `r`. -/
theorem finrank_reducedSubspace_of_isQOrthonormal {N r : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    {Φ : Matrix (Fin N) (Fin r) ℝ} (hΦ : Matrix.IsQOrthonormal Q Φ) :
    Module.finrank ℝ (reducedSubspace Φ) = r :=
  finrank_reducedSubspace_of_injective hΦ.mulVec_injective

section LiftedField
variable {N r : ℕ} (uOS : Fin N → ℝ) (Φ : Matrix (Fin N) (Fin r) ℝ)

/-- Affine trial-space lifting `uOS + Φ *ᵥ uHat` mapping reduced coordinates to full fields. -/
def liftedField (uHat : Fin r → ℝ) : Fin N → ℝ := uOS + Φ *ᵥ uHat
/-- Definitional unfolding of `liftedField`. -/
theorem liftedField_def (uHat : Fin r → ℝ) : liftedField uOS Φ uHat = uOS + Φ *ᵥ uHat := by rfl
@[simp, grind =]
theorem liftedField_zero : liftedField uOS Φ 0 = uOS := by simp [liftedField_def]

/-- Difference of two lifted fields with the same offset cancels the offset vector. -/
theorem liftedField_sub (a b : Fin r → ℝ) :
    liftedField uOS Φ a - liftedField uOS Φ b = Φ *ᵥ (a - b) := by
  rw [liftedField_def, liftedField_def, add_sub_add_left_eq_sub, Matrix.mulVec_sub]

/-- Projection of a lifted field expands as `Φ_xᵀ *ᵥ uOS + (Φ_xᵀ * Φ) *ᵥ uHat`. -/
theorem transpose_mulVec_liftedField {r' : ℕ} (Φ_x : Matrix (Fin N) (Fin r') ℝ)
    (uHat : Fin r → ℝ) :
    Φ_xᵀ *ᵥ liftedField uOS Φ uHat = Φ_xᵀ *ᵥ uOS + (Φ_xᵀ * Φ) *ᵥ uHat := by
  rw [liftedField_def, Matrix.mulVec_add, Matrix.mulVec_mulVec]

/-- Time derivative of a lifted field `τ ↦ uOS + Φ *ᵥ uHat τ` is `Φ *ᵥ duHat`. -/
theorem hasDerivAt_liftedField {uHat : ℝ → Fin r → ℝ} {duHat : Fin r → ℝ} {t : ℝ}
    (h : HasDerivAt uHat duHat t) :
    HasDerivAt (fun τ ↦ liftedField uOS Φ (uHat τ)) (Φ *ᵥ duHat) t := by
  simpa only [liftedField_def, zero_add] using
    (hasDerivAt_const t uOS).fun_add (hasDerivAt_mulVec Φ h)

/-- Continuity of `liftedField uOS Φ`. -/
theorem continuous_liftedField : Continuous (liftedField uOS Φ) := by
  refine continuous_pi fun i ↦ ?_
  simp only [liftedField_def, Pi.add_apply, Matrix.mulVec, dotProduct]; fun_prop
end LiftedField

section SharedROM
variable {N_V N_E n_v n_e n_x : ℕ}
  (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
  (F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ)
  (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
  (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
  (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)

/-- Lifted full-order hydrodynamic state from reduced coordinates `(vHat, eHat, xHat)`. -/
def liftedState (wHat : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ) :=
  (liftedField vOS Φ_v wHat.1, liftedField eOS Φ_e wHat.2.1, liftedField xOS Φ_x wHat.2.2)
/-- Definitional unfolding of `liftedState`. -/
theorem liftedState_def (wHat : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    liftedState vOS eOS xOS Φ_v Φ_e Φ_x wHat =
      (liftedField vOS Φ_v wHat.1, liftedField eOS Φ_e wHat.2.1,
        liftedField xOS Φ_x wHat.2.2) := by rfl
@[simp, grind =]
theorem liftedState_zero : liftedState vOS eOS xOS Φ_v Φ_e Φ_x 0 = (vOS, eOS, xOS) := by
  simp [liftedState_def]

/-- Componentwise difference of two lifted hydrodynamic states cancels the offset vectors. -/
theorem liftedState_sub (w₁ w₂ : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    liftedState vOS eOS xOS Φ_v Φ_e Φ_x w₁ - liftedState vOS eOS xOS Φ_v Φ_e Φ_x w₂ =
      (Φ_v *ᵥ (w₁.1 - w₂.1), Φ_e *ᵥ (w₁.2.1 - w₂.2.1), Φ_x *ᵥ (w₁.2.2 - w₂.2.2)) := by
  ext <;> simp [liftedState_def, liftedField_sub]

/-- Time derivative of a lifted hydrodynamic state trajectory. -/
theorem hasDerivAt_liftedState
    {wHat : ℝ → (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)}
    {dwHat : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)} {t : ℝ}
    (h : HasDerivAt wHat dwHat t) :
    HasDerivAt (fun τ ↦ liftedState vOS eOS xOS Φ_v Φ_e Φ_x (wHat τ))
      (Φ_v *ᵥ dwHat.1, Φ_e *ᵥ dwHat.2.1, Φ_x *ᵥ dwHat.2.2) t := by
  have hf := h.hasFDerivAt
  exact (hasDerivAt_liftedField vOS Φ_v (by simpa using hf.fst.hasDerivAt)).prodMk
    ((hasDerivAt_liftedField eOS Φ_e (by simpa using hf.snd.fst.hasDerivAt)).prodMk
      (hasDerivAt_liftedField xOS Φ_x (by simpa using hf.snd.snd.hasDerivAt)))

/-- Continuity of `liftedState`. -/
theorem continuous_liftedState : Continuous (liftedState vOS eOS xOS Φ_v Φ_e Φ_x) :=
  ((continuous_liftedField vOS Φ_v).comp continuous_fst).prodMk
    (((continuous_liftedField eOS Φ_e).comp (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_liftedField xOS Φ_x).comp (continuous_snd.comp continuous_snd)))

section UnprojectedAndGalerkin
variable (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ) (xHat : ℝ → Fin n_x → ℝ) (s : Set ℝ)

/-- Overdetermined semidiscrete ROM system obtained by substituting lifted fields into the FOM:
$M_{\mathcal{V}} \Phi_v \hat{v}' = -\mathsf{F}^{\mathfrak{1}}$,
$M_{\mathcal{E}} \Phi_e \hat{e}' = \mathsf{F}^{tv}$, and $\Phi_x \hat{x}' = \tilde{v}$. -/
def IsOverdeterminedROMSol : Prop :=
  ∀ t ∈ s,
    let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
    let xL := liftedField xOS Φ_x (xHat t)
    (∃ dv : Fin n_v → ℝ, HasDerivAt vHat dv t ∧ M_V *ᵥ (Φ_v *ᵥ dv) = -forceOne F vL eL xL) ∧
    (∃ de : Fin n_e → ℝ, HasDerivAt eHat de t ∧ M_E *ᵥ (Φ_e *ᵥ de) = forceTv F vL eL xL) ∧
    (∃ dx : Fin n_x → ℝ, HasDerivAt xHat dx t ∧ Φ_x *ᵥ dx = vL)
/-- Definitional unfolding of `IsOverdeterminedROMSol`. -/
theorem isOverdeterminedROMSol_def :
    IsOverdeterminedROMSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s =
      ∀ t ∈ s,
        let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
        let xL := liftedField xOS Φ_x (xHat t)
        (∃ dv : Fin n_v → ℝ, HasDerivAt vHat dv t ∧ M_V *ᵥ (Φ_v *ᵥ dv) = -forceOne F vL eL xL) ∧
        (∃ de : Fin n_e → ℝ, HasDerivAt eHat de t ∧ M_E *ᵥ (Φ_e *ᵥ de) = forceTv F vL eL xL) ∧
        (∃ dx : Fin n_x → ℝ, HasDerivAt xHat dx t ∧ Φ_x *ᵥ dx = vL) := by rfl
theorem isOverdeterminedROMSol_iff :
    IsOverdeterminedROMSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s ↔
      ∀ t ∈ s,
        let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
        let xL := liftedField xOS Φ_x (xHat t)
        (∃ dv : Fin n_v → ℝ, HasDerivAt vHat dv t ∧ M_V *ᵥ (Φ_v *ᵥ dv) = -forceOne F vL eL xL) ∧
        (∃ de : Fin n_e → ℝ, HasDerivAt eHat de t ∧ M_E *ᵥ (Φ_e *ᵥ de) = forceTv F vL eL xL) ∧
        (∃ dx : Fin n_x → ℝ, HasDerivAt xHat dx t ∧ Φ_x *ᵥ dx = vL) := by rfl

/-! ### 2. Galerkin Projection and Reduced Mass Matrices -/

/-- When `Φ` is `M`-orthonormal (`Φᵀ * M * Φ = 1`), the reduced mass matrix equals the identity. -/
theorem galReducedMass_eq_one_of_isQOrthonormal {N r : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    {Φ : Matrix (Fin N) (Fin r) ℝ} (hΦ : Matrix.IsQOrthonormal M Φ) :
    galReducedMass M Φ = 1 := by
  rw [galReducedMass_def]; exact (Matrix.isQOrthonormal_def M Φ).mp hΦ

/-- Dense-RHS Galerkin ROM obtained by inverting full-order mass matrices before projecting. -/
def IsDenseRHSGalerkinROMSol : Prop :=
  ∀ t ∈ s,
    let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
    let xL := liftedField xOS Φ_x (xHat t)
    HasDerivAt vHat (-(Φ_vᵀ *ᵥ (M_V⁻¹ *ᵥ forceOne F vL eL xL))) t ∧
    HasDerivAt eHat (Φ_eᵀ *ᵥ (M_E⁻¹ *ᵥ forceTv F vL eL xL)) t ∧
    HasDerivAt xHat (Φ_xᵀ *ᵥ vL) t
/-- Definitional unfolding of `IsDenseRHSGalerkinROMSol`. -/
theorem isDenseRHSGalerkinROMSol_def :
    IsDenseRHSGalerkinROMSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s =
      ∀ t ∈ s,
        let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
        let xL := liftedField xOS Φ_x (xHat t)
        HasDerivAt vHat (-(Φ_vᵀ *ᵥ (M_V⁻¹ *ᵥ forceOne F vL eL xL))) t ∧
        HasDerivAt eHat (Φ_eᵀ *ᵥ (M_E⁻¹ *ᵥ forceTv F vL eL xL)) t ∧
        HasDerivAt xHat (Φ_xᵀ *ᵥ vL) t := by rfl
theorem isDenseRHSGalerkinROMSol_iff :
    IsDenseRHSGalerkinROMSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s ↔
      ∀ t ∈ s,
        let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
        let xL := liftedField xOS Φ_x (xHat t)
        HasDerivAt vHat (-(Φ_vᵀ *ᵥ (M_V⁻¹ *ᵥ forceOne F vL eL xL))) t ∧
        HasDerivAt eHat (Φ_eᵀ *ᵥ (M_E⁻¹ *ᵥ forceTv F vL eL xL)) t ∧
        HasDerivAt xHat (Φ_xᵀ *ᵥ vL) t := by rfl

/-- Direct Galerkin ROM with reduced mass matrices $\widehat{M}_{\mathcal{V}}$ and
$\widehat{M}_{\mathcal{E}}$: $\widehat{M}_{\mathcal{V}} \hat{v}' = -\Phi_v^T
\mathsf{F}^{\mathfrak{1}}$, $\widehat{M}_{\mathcal{E}} \hat{e}' = \Phi_e^T \mathsf{F}^{tv}$,
and $\hat{x}' = \Phi_x^T \tilde{v}$. -/
def IsGalerkinROMSol : Prop :=
  ∀ t ∈ s,
    let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
    let xL := liftedField xOS Φ_x (xHat t)
    (∃ dv : Fin n_v → ℝ, HasDerivAt vHat dv t ∧
      galReducedMass M_V Φ_v *ᵥ dv = -(Φ_vᵀ *ᵥ forceOne F vL eL xL)) ∧
    (∃ de : Fin n_e → ℝ, HasDerivAt eHat de t ∧
      galReducedMass M_E Φ_e *ᵥ de = Φ_eᵀ *ᵥ forceTv F vL eL xL) ∧
    HasDerivAt xHat (Φ_xᵀ *ᵥ vL) t
/-- Definitional unfolding of `IsGalerkinROMSol`. -/
theorem isGalerkinROMSol_def :
    IsGalerkinROMSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s =
      ∀ t ∈ s,
        let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
        let xL := liftedField xOS Φ_x (xHat t)
        (∃ dv : Fin n_v → ℝ, HasDerivAt vHat dv t ∧
          galReducedMass M_V Φ_v *ᵥ dv = -(Φ_vᵀ *ᵥ forceOne F vL eL xL)) ∧
        (∃ de : Fin n_e → ℝ, HasDerivAt eHat de t ∧
          galReducedMass M_E Φ_e *ᵥ de = Φ_eᵀ *ᵥ forceTv F vL eL xL) ∧
        HasDerivAt xHat (Φ_xᵀ *ᵥ vL) t := by rfl
theorem isGalerkinROMSol_iff :
    IsGalerkinROMSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s ↔
      ∀ t ∈ s,
        let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
        let xL := liftedField xOS Φ_x (xHat t)
        (∃ dv : Fin n_v → ℝ, HasDerivAt vHat dv t ∧
          galReducedMass M_V Φ_v *ᵥ dv = -(Φ_vᵀ *ᵥ forceOne F vL eL xL)) ∧
        (∃ de : Fin n_e → ℝ, HasDerivAt eHat de t ∧
          galReducedMass M_E Φ_e *ᵥ de = Φ_eᵀ *ᵥ forceTv F vL eL xL) ∧
        HasDerivAt xHat (Φ_xᵀ *ᵥ vL) t := by rfl

/-- Every overdetermined ROM solution solves `IsGalerkinROMSol` when `Φ_x` is orthonormal. -/
theorem isOverdeterminedROMSol_imp_galerkinROMSol
    (hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x)
    (h : IsOverdeterminedROMSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s) :
    IsGalerkinROMSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s := by
  rw [isOverdeterminedROMSol_iff] at h; rw [isGalerkinROMSol_iff]; intro t ht
  obtain ⟨⟨dv, hdv, hMdv⟩, ⟨de, hde, hMde⟩, ⟨dx, hdx, hΦdx⟩⟩ := h t ht
  refine ⟨⟨dv, hdv, ?_⟩, ⟨de, hde, ?_⟩, ?_⟩
  · simpa only [galReducedMass_def, Matrix.mulVec_mulVec, Matrix.mulVec_neg, Matrix.mul_assoc]
      using congrArg (Φ_vᵀ *ᵥ ·) hMdv
  · simpa only [galReducedMass_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      using congrArg (Φ_eᵀ *ᵥ ·) hMde
  · have h1 := congrArg (Φ_xᵀ *ᵥ ·) hΦdx
    have hxt : Φ_xᵀ * Φ_x = 1 := by
      simpa only [Matrix.mul_one] using (Matrix.isQOrthonormal_def 1 Φ_x).mp hΦx
    rw [Matrix.mulVec_mulVec, hxt, Matrix.one_mulVec] at h1; exact h1 ▸ hdx

/-- For `M_V = 1, M_E = 1` and orthonormal `Φ_v, Φ_e`, dense-RHS and direct Galerkin ROM agree. -/
theorem isDenseRHSGalerkinROMSol_iff_galerkinROMSol_of_isQOrthonormal
    (hΦv : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_v)
    (hΦe : Matrix.IsQOrthonormal (1 : Matrix (Fin N_E) (Fin N_E) ℝ) Φ_e) :
    IsDenseRHSGalerkinROMSol 1 1 F vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s ↔
      IsGalerkinROMSol 1 1 F vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s := by
  have h1V : (1 : Matrix (Fin N_V) (Fin N_V) ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  have h1E : (1 : Matrix (Fin N_E) (Fin N_E) ℝ)⁻¹ = 1 := Matrix.inv_eq_left_inv (Matrix.one_mul 1)
  rw [isDenseRHSGalerkinROMSol_iff, isGalerkinROMSol_iff]
  refine forall₂_congr fun t _ ↦ ?_
  simp only [galReducedMass_eq_one_of_isQOrthonormal hΦv,
    galReducedMass_eq_one_of_isQOrthonormal hΦe, h1V, h1E, Matrix.one_mulVec, exists_eq_right]

/-- For `M_V`-orthonormal `Φ_v` and `M_E`-orthonormal `Φ_e`, `IsGalerkinROMSol` reduces to unit
reduced mass matrices. -/
theorem isGalerkinROMSol_iff_of_isQOrthonormal
    (hΦv : Matrix.IsQOrthonormal M_V Φ_v) (hΦe : Matrix.IsQOrthonormal M_E Φ_e) :
    IsGalerkinROMSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s ↔
      ∀ t ∈ s,
        let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
        let xL := liftedField xOS Φ_x (xHat t)
        HasDerivAt vHat (-(Φ_vᵀ *ᵥ forceOne F vL eL xL)) t ∧
        HasDerivAt eHat (Φ_eᵀ *ᵥ forceTv F vL eL xL) t ∧ HasDerivAt xHat (Φ_xᵀ *ᵥ vL) t := by
  rw [isGalerkinROMSol_iff]
  refine forall₂_congr fun t _ ↦ ?_
  simp only [galReducedMass_eq_one_of_isQOrthonormal hΦv,
    galReducedMass_eq_one_of_isQOrthonormal hΦe, Matrix.one_mulVec, exists_eq_right]
end UnprojectedAndGalerkin

/-! ### 3. Hyper-Reduction and Semidiscrete ROM-HR System -/

/-- Hyper-reduced nonlinear coordinates `(Zᵀ * Φ_F)† *ᵥ (Zᵀ *ᵥ f)`. -/
noncomputable def hyperReducedCoords {N m s' : ℕ}
    (Φ_F : Matrix (Fin N) (Fin m) ℝ) (Z : Matrix (Fin N) (Fin s') ℝ) (f : Fin N → ℝ) : Fin m → ℝ :=
  (Zᵀ * Φ_F).pinv *ᵥ (Zᵀ *ᵥ f)
/-- Definitional unfolding of `hyperReducedCoords`. -/
theorem hyperReducedCoords_def {N m s' : ℕ}
    (Φ_F : Matrix (Fin N) (Fin m) ℝ) (Z : Matrix (Fin N) (Fin s') ℝ) (f : Fin N → ℝ) :
    hyperReducedCoords Φ_F Z f = (Zᵀ * Φ_F).pinv *ᵥ (Zᵀ *ᵥ f) := by rfl

/-- Evaluating `hyperReducedCoords` with a DEIM selection matrix uses only sampled rows/entries. -/
theorem hyperReducedCoords_deimSelectionMatrix {N m s' : ℕ}
    (Φ_F : Matrix (Fin N) (Fin m) ℝ) (p : Fin s' → Fin N) (f : Fin N → ℝ) :
    hyperReducedCoords Φ_F (Matrix.deimSelectionMatrix p) f =
      (Φ_F.submatrix p id).pinv *ᵥ (f ∘ p) := by
  rw [hyperReducedCoords_def, Matrix.transpose_deimSelectionMatrix_mul,
    Matrix.transpose_deimSelectionMatrix_mulVec]

/-- Reconstructing `Φ_F *ᵥ hyperReducedCoords Φ_F Z f` applies `deimObliqProj Φ_F Z` to `f`. -/
theorem mulVec_hyperReducedCoords_eq_deimObliqProj {N m s' : ℕ}
    (Φ_F : Matrix (Fin N) (Fin m) ℝ) (Z : Matrix (Fin N) (Fin s') ℝ) (f : Fin N → ℝ) :
    Φ_F *ᵥ hyperReducedCoords Φ_F Z f = deimObliqProj Φ_F Z *ᵥ f := by
  rw [hyperReducedCoords_def, deimObliqProj_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

/-- When `(Zᵀ * Φ_F).mulVec` is injective, `hyperReducedCoords Φ_F Z f` is the unique minimizer of
the sampled squared Euclidean residual `‖Zᵀ (f - Φ_F a)‖₂²`. -/
theorem hyperReducedCoords_minimizes_ls {N m s' : ℕ}
    {Φ_F : Matrix (Fin N) (Fin m) ℝ} {Z : Matrix (Fin N) (Fin s') ℝ}
    (hZΦ : Function.Injective (Zᵀ * Φ_F).mulVec) (f : Fin N → ℝ) (a : Fin m → ℝ) :
    Matrix.qNormSq 1 (Zᵀ *ᵥ (f - Φ_F *ᵥ hyperReducedCoords Φ_F Z f)) ≤
      Matrix.qNormSq 1 (Zᵀ *ᵥ (f - Φ_F *ᵥ a)) ∧
    (Matrix.qNormSq 1 (Zᵀ *ᵥ (f - Φ_F *ᵥ a)) =
      Matrix.qNormSq 1 (Zᵀ *ᵥ (f - Φ_F *ᵥ hyperReducedCoords Φ_F Z f)) ↔
        a = hyperReducedCoords Φ_F Z f) := by
  set A : Matrix (Fin s') (Fin m) ℝ := Zᵀ * Φ_F; set y : Fin s' → ℝ := Zᵀ *ᵥ f
  set aStar : Fin m → ℝ := hyperReducedCoords Φ_F Z f
  have h1 : (1 : Matrix (Fin s') (Fin s') ℝ).PosDef := Matrix.PosDef.one
  have hproj_eq : A *ᵥ aStar = galOrthProj 1 A *ᵥ y := by
    rw [galOrthProj_def, galReducedMass_def, Matrix.mul_one, Matrix.mul_one,
      show aStar = A.pinv *ᵥ y from hyperReducedCoords_def Φ_F Z f,
      Matrix.pinv_eq_of_mulVec_injective hZΦ, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
  have hsub : ∀ c : Fin m → ℝ, Zᵀ *ᵥ (f - Φ_F *ᵥ c) = y - A *ᵥ c := fun c ↦ by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
  rw [hsub aStar, hsub a, hproj_eq]
  have hpyth := qNormSq_pythagorean_galOrthProj h1 hZΦ y a
  have hnn := Matrix.qNormSq_nonneg h1.posSemidef (galOrthProj 1 A *ᵥ y - A *ᵥ a)
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun h ↦ h ▸ by rw [hproj_eq]⟩⟩
  have hvec : galOrthProj 1 A *ᵥ y = A *ᵥ a :=
    sub_eq_zero.mp ((Matrix.qNormSq_eq_zero_iff h1).mp (by linarith))
  exact hZΦ (hvec.symm.trans hproj_eq.symm)

section HyperReducedROM
variable (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ)

/-- Combined reduced-order hyper-reduced vector field $\hat{\mathsf{F}}(\hat{w})$. -/
noncomputable def combinedROMForce (wHat : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ) :=
  let vL := liftedField vOS Φ_v wHat.1; let eL := liftedField eOS Φ_e wHat.2.1
  let xL := liftedField xOS Φ_x wHat.2.2
  (-((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ forceOne F vL eL xL))),
    (galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ forceTv F vL eL xL)), Φ_xᵀ *ᵥ vL)
/-- Definitional unfolding of `combinedROMForce`. -/
theorem combinedROMForce_def :
    combinedROMForce M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ = fun wHat ↦
      let vL := liftedField vOS Φ_v wHat.1; let eL := liftedField eOS Φ_e wHat.2.1
      let xL := liftedField xOS Φ_x wHat.2.2
      (-((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ forceOne F vL eL xL))),
        (galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ forceTv F vL eL xL)), Φ_xᵀ *ᵥ vL) := by rfl
@[simp, grind =]
theorem combinedROMForce_apply (wHat : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    combinedROMForce M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ wHat =
      let vL := liftedField vOS Φ_v wHat.1; let eL := liftedField eOS Φ_e wHat.2.1
      let xL := liftedField xOS Φ_x wHat.2.2
      (-((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ (F vL eL xL *ᵥ allOnesVec N_E)))),
        (galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ ((F vL eL xL)ᵀ *ᵥ vL))),
        Φ_xᵀ *ᵥ vL) := by rfl

/-- Lifted full-order hyper-reduced vector field $\tilde{\mathsf{F}}(\tilde{w})$. -/
noncomputable def liftedROMForce (w : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ) :=
  (-(Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ forceOne F w.1 w.2.1 w.2.2)))),
    Φ_e *ᵥ ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ forceTv F w.1 w.2.1 w.2.2))),
    (Φ_x * Φ_xᵀ) *ᵥ w.1)
/-- Definitional unfolding of `liftedROMForce`. -/
theorem liftedROMForce_def :
    liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ = fun w ↦
      (-(Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ forceOne F w.1 w.2.1 w.2.2)))),
        Φ_e *ᵥ ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ forceTv F w.1 w.2.1 w.2.2))),
        (Φ_x * Φ_xᵀ) *ᵥ w.1) := by rfl
@[simp, grind =]
theorem liftedROMForce_apply (w : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)) :
    liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ w =
      (-(Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ
          (Φ_vᵀ *ᵥ (P₁ *ᵥ (F w.1 w.2.1 w.2.2 *ᵥ allOnesVec N_E))))),
        Φ_e *ᵥ ((galReducedMass M_E Φ_e)⁻¹ *ᵥ
          (Φ_eᵀ *ᵥ (P₂ *ᵥ ((F w.1 w.2.1 w.2.2)ᵀ *ᵥ w.1)))),
        (Φ_x * Φ_xᵀ) *ᵥ w.1) := by rfl

/-- Basis-lifted `combinedROMForce` equals `liftedROMForce` evaluated at `liftedState`. -/
theorem liftedROMForce_eq_mulVec_combinedROMForce
    (wHat : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    (Φ_v *ᵥ (combinedROMForce M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ wHat).1,
      Φ_e *ᵥ (combinedROMForce M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ wHat).2.1,
      Φ_x *ᵥ (combinedROMForce M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ wHat).2.2) =
      liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂ (liftedState vOS eOS xOS Φ_v Φ_e Φ_x wHat) := by
  simp only [combinedROMForce_def, liftedROMForce_def, liftedState_def, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec]

section ROMHRTraj
variable (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ) (xHat : ℝ → Fin n_x → ℝ) (s : Set ℝ)

/-- Semidiscrete hyper-reduced ROM ODE system on `s ⊆ ℝ`. -/
def IsSemidiscreteROMHRSol : Prop :=
  ∀ t ∈ s,
    let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
    let xL := liftedField xOS Φ_x (xHat t)
    HasDerivAt vHat (-((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ forceOne F vL eL xL)))) t ∧
    HasDerivAt eHat ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ forceTv F vL eL xL))) t ∧
    HasDerivAt xHat (Φ_xᵀ *ᵥ vL) t
/-- Definitional unfolding of `IsSemidiscreteROMHRSol`. -/
theorem isSemidiscreteROMHRSol_def :
    IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat s =
      ∀ t ∈ s,
        let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
        let xL := liftedField xOS Φ_x (xHat t)
        HasDerivAt vHat
          (-((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ forceOne F vL eL xL)))) t ∧
        HasDerivAt eHat ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ forceTv F vL eL xL))) t ∧
        HasDerivAt xHat (Φ_xᵀ *ᵥ vL) t := by rfl
theorem isSemidiscreteROMHRSol_iff :
    IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat s ↔
      ∀ t ∈ s,
        let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
        let xL := liftedField xOS Φ_x (xHat t)
        HasDerivAt vHat
          (-((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ forceOne F vL eL xL)))) t ∧
        HasDerivAt eHat ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ forceTv F vL eL xL))) t ∧
        HasDerivAt xHat (Φ_xᵀ *ᵥ vL) t := by rfl

/-- Equivalence between `IsSemidiscreteROMHRSol` and its reduced-mass-matrix formulation for
positive-definite `M_V, M_E` and injective `Φ_v.mulVec, Φ_e.mulVec`. -/
theorem isSemidiscreteROMHRSol_iff_reducedMass_mulDeriv
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    (hΦv : Function.Injective Φ_v.mulVec) (hΦe : Function.Injective Φ_e.mulVec) :
    IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat s ↔
      ∀ t ∈ s,
        let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
        let xL := liftedField xOS Φ_x (xHat t)
        (∃ dv : Fin n_v → ℝ, HasDerivAt vHat dv t ∧
          galReducedMass M_V Φ_v *ᵥ dv = -(Φ_vᵀ *ᵥ (P₁ *ᵥ forceOne F vL eL xL))) ∧
        (∃ de : Fin n_e → ℝ, HasDerivAt eHat de t ∧
          galReducedMass M_E Φ_e *ᵥ de = Φ_eᵀ *ᵥ (P₂ *ᵥ forceTv F vL eL xL)) ∧
        HasDerivAt xHat (Φ_xᵀ *ᵥ vL) t := by
  have hMVH := posDef_galReducedMass hMV hΦv; have hMEH := posDef_galReducedMass hME hΦe
  rw [isSemidiscreteROMHRSol_iff]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨hv, he, hx⟩ := h t ht
    exact ⟨⟨_, hv, by rw [Matrix.mulVec_neg, mulVec_inv_mulVec_of_posDef hMVH]⟩,
      ⟨_, he, by rw [mulVec_inv_mulVec_of_posDef hMEH]⟩, hx⟩
  · obtain ⟨⟨dv, hdv, hMdv⟩, ⟨de, hde, hMde⟩, hx⟩ := h t ht
    have hdv' := congrArg ((galReducedMass M_V Φ_v)⁻¹ *ᵥ ·) hMdv
    have hde' := congrArg ((galReducedMass M_E Φ_e)⁻¹ *ᵥ ·) hMde
    rw [inv_mulVec_mulVec_of_posDef hMVH, Matrix.mulVec_neg] at hdv'
    rw [inv_mulVec_mulVec_of_posDef hMEH] at hde'
    exact ⟨hdv' ▸ hdv, hde' ▸ hde, hx⟩

/-- Equivalence between `IsSemidiscreteROMHRSol` and $d\hat{w}/dt = \hat{\mathsf{F}}(\hat{w})$. -/
theorem isSemidiscreteROMHRSol_iff_combined :
    IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat s ↔
      ∀ t ∈ s, HasDerivAt (fun τ ↦ (vHat τ, eHat τ, xHat τ))
        (combinedROMForce M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ (vHat t, eHat t, xHat t)) t := by
  rw [isSemidiscreteROMHRSol_iff]
  refine ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨hv, he, hx⟩ := h t ht; simpa only [combinedROMForce_def] using hv.prodMk (he.prodMk hx)
  · have htup := (h t ht).hasFDerivAt
    exact ⟨by convert htup.fst.hasDerivAt; simp,
      by convert htup.snd.fst.hasDerivAt; simp, by convert htup.snd.snd.hasDerivAt; simp⟩

/-- For `P₁ = 1, P₂ = 1`, `IsSemidiscreteROMHRSol` is equivalent to `IsGalerkinROMSol` when
`M_V, M_E` are positive definite and `Φ_v.mulVec, Φ_e.mulVec` are injective. -/
theorem isSemidiscreteROMHRSol_one_iff_galerkin
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    (hΦv : Function.Injective Φ_v.mulVec) (hΦe : Function.Injective Φ_e.mulVec) :
    IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x 1 1 vHat eHat xHat s ↔
      IsGalerkinROMSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s := by
  rw [isSemidiscreteROMHRSol_iff_reducedMass_mulDeriv M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x 1 1
    vHat eHat xHat s hMV hME hΦv hΦe, isGalerkinROMSol_iff]
  simp only [Matrix.one_mulVec]

section ROMHRMethods
variable {M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat s}

/-- Every `IsSemidiscreteROMHRSol` lifts to a trajectory satisfying
$d\tilde{w}/dt = \tilde{\mathsf{F}}(\tilde{w})$. -/
theorem IsSemidiscreteROMHRSol.hasDerivAt_liftedState
    (h : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt (fun τ ↦ liftedState vOS eOS xOS Φ_v Φ_e Φ_x (vHat τ, eHat τ, xHat τ))
      (liftedROMForce M_V M_E F Φ_v Φ_e Φ_x P₁ P₂
        (liftedState vOS eOS xOS Φ_v Φ_e Φ_x (vHat t, eHat t, xHat t))) t := by
  rw [← liftedROMForce_eq_mulVec_combinedROMForce]
  exact _root_.Papers.arxiv_2104_11404.hasDerivAt_liftedState vOS eOS xOS Φ_v Φ_e Φ_x
    ((isSemidiscreteROMHRSol_iff_combined M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat s).mp h t ht)

/-- Lifted mass-weighted time derivatives $(M_{\mathcal{V}} \tilde{v})'$,
$(M_{\mathcal{E}} \tilde{e})'$, and $\tilde{x}'$ along any `IsSemidiscreteROMHRSol`. -/
theorem IsSemidiscreteROMHRSol.lifted_mass_deriv
    (h : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat s)
    {t : ℝ} (ht : t ∈ s) :
    let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
    let xL := liftedField xOS Φ_x (xHat t)
    HasDerivAt (fun τ ↦ M_V *ᵥ liftedField vOS Φ_v (vHat τ))
      (-(M_V *ᵥ (Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ
        (Φ_vᵀ *ᵥ (P₁ *ᵥ forceOne F vL eL xL)))))) t ∧
    HasDerivAt (fun τ ↦ M_E *ᵥ liftedField eOS Φ_e (eHat τ))
      (M_E *ᵥ (Φ_e *ᵥ ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ forceTv F vL eL xL))))) t ∧
    HasDerivAt (fun τ ↦ liftedField xOS Φ_x (xHat τ)) ((Φ_x * Φ_xᵀ) *ᵥ vL) t := by
  rw [isSemidiscreteROMHRSol_iff] at h; obtain ⟨hv, he, hx⟩ := h t ht
  exact ⟨by simpa only [Matrix.mulVec_neg] using
      hasDerivAt_mulVec M_V (hasDerivAt_liftedField vOS Φ_v hv),
    hasDerivAt_mulVec M_E (hasDerivAt_liftedField eOS Φ_e he),
    by simpa only [Matrix.mulVec_mulVec] using hasDerivAt_liftedField xOS Φ_x hx⟩
end ROMHRMethods
end ROMHRTraj

/-! ### 4. RK2-Average ROM-HR Time Integrator and Velocity Consistency -/

/-- First stage of the RK2-average ROM-HR integrator computing $\hat{w}_{n+1/2}$. -/
noncomputable def romRK2AvgStage1 (dt : ℝ)
    (wHat : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ) :=
  let vL := liftedField vOS Φ_v wHat.1; let eL := liftedField eOS Φ_e wHat.2.1
  let xL := liftedField xOS Φ_x wHat.2.2
  let vHat₁ := wHat.1 - (dt / 2) •
    ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ forceOne F vL eL xL)))
  let vL₁ := liftedField vOS Φ_v vHat₁
  (vHat₁, wHat.2.1 + (dt / 2) •
    ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ ((F vL eL xL)ᵀ *ᵥ vL₁)))),
    wHat.2.2 + (dt / 2) • (Φ_xᵀ *ᵥ vL₁))
/-- Definitional unfolding of `romRK2AvgStage1`. -/
theorem romRK2AvgStage1_def :
    romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ = fun dt wHat ↦
      let vL := liftedField vOS Φ_v wHat.1; let eL := liftedField eOS Φ_e wHat.2.1
      let xL := liftedField xOS Φ_x wHat.2.2
      let vHat₁ := wHat.1 - (dt / 2) •
        ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ forceOne F vL eL xL)))
      let vL₁ := liftedField vOS Φ_v vHat₁
      (vHat₁, wHat.2.1 + (dt / 2) •
        ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ ((F vL eL xL)ᵀ *ᵥ vL₁)))),
        wHat.2.2 + (dt / 2) • (Φ_xᵀ *ᵥ vL₁)) := by rfl
@[simp, grind =]
theorem romRK2AvgStage1_apply (dt : ℝ) (wHat : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat =
      let vL := liftedField vOS Φ_v wHat.1; let eL := liftedField eOS Φ_e wHat.2.1
      let xL := liftedField xOS Φ_x wHat.2.2
      let vHat₁ := wHat.1 - (dt / 2) •
        ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ (F vL eL xL *ᵥ allOnesVec N_E))))
      let vL₁ := liftedField vOS Φ_v vHat₁
      (vHat₁, wHat.2.1 + (dt / 2) •
        ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ ((F vL eL xL)ᵀ *ᵥ vL₁)))),
        wHat.2.2 + (dt / 2) • (Φ_xᵀ *ᵥ vL₁)) := by rfl
@[grind =]
theorem romRK2AvgStage1_zero_step (wHat : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ 0 wHat = wHat := by
  simp [romRK2AvgStage1_apply]

/-- Full RK2-average ROM-HR step advancing $\hat{w}_n \mapsto \hat{w}_{n+1}$. -/
noncomputable def romRK2AvgStep (dt : ℝ)
    (wHat : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ) :=
  let wHatH := romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat
  let vLH := liftedField vOS Φ_v wHatH.1; let eLH := liftedField eOS Φ_e wHatH.2.1
  let xLH := liftedField xOS Φ_x wHatH.2.2
  let vHatN := wHat.1 - dt •
    ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ forceOne F vLH eLH xLH)))
  let vLAvg := (1 / 2 : ℝ) • (liftedField vOS Φ_v wHat.1 + liftedField vOS Φ_v vHatN)
  (vHatN, wHat.2.1 + dt •
    ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ ((F vLH eLH xLH)ᵀ *ᵥ vLAvg)))),
    wHat.2.2 + dt • (Φ_xᵀ *ᵥ vLAvg))
/-- Definitional unfolding of `romRK2AvgStep`. -/
theorem romRK2AvgStep_def :
    romRK2AvgStep M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ = fun dt wHat ↦
      let wHatH := romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat
      let vLH := liftedField vOS Φ_v wHatH.1; let eLH := liftedField eOS Φ_e wHatH.2.1
      let xLH := liftedField xOS Φ_x wHatH.2.2
      let vHatN := wHat.1 - dt •
        ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ forceOne F vLH eLH xLH)))
      let vLAvg := (1 / 2 : ℝ) • (liftedField vOS Φ_v wHat.1 + liftedField vOS Φ_v vHatN)
      (vHatN, wHat.2.1 + dt •
        ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ ((F vLH eLH xLH)ᵀ *ᵥ vLAvg)))),
        wHat.2.2 + dt • (Φ_xᵀ *ᵥ vLAvg)) := by rfl
@[simp, grind =]
theorem romRK2AvgStep_apply (dt : ℝ) (wHat : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    romRK2AvgStep M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat =
      let wHatH := romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat
      let vLH := liftedField vOS Φ_v wHatH.1; let eLH := liftedField eOS Φ_e wHatH.2.1
      let xLH := liftedField xOS Φ_x wHatH.2.2
      let vHatN := wHat.1 - dt •
        ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (P₁ *ᵥ (F vLH eLH xLH *ᵥ allOnesVec N_E))))
      let vLAvg := (1 / 2 : ℝ) • (liftedField vOS Φ_v wHat.1 + liftedField vOS Φ_v vHatN)
      (vHatN, wHat.2.1 + dt •
        ((galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (P₂ *ᵥ ((F vLH eLH xLH)ᵀ *ᵥ vLAvg)))),
        wHat.2.2 + dt • (Φ_xᵀ *ᵥ vLAvg)) := by rfl
@[grind =]
theorem romRK2AvgStep_zero_step (wHat : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    romRK2AvgStep M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ 0 wHat = wHat := by
  simp [romRK2AvgStep_apply]

/-- Variable-timestep ROM-HR rollout generated by repeated `romRK2AvgStep` updates. -/
noncomputable def romRK2AvgRollout (dts : ℕ → ℝ)
    (wHat₀ : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    ℕ → (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)
  | 0 => wHat₀
  | n + 1 => romRK2AvgStep M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ (dts n)
      (romRK2AvgRollout dts wHat₀ n)
@[simp, grind =]
theorem romRK2AvgRollout_zero (dts : ℕ → ℝ)
    (wHat₀ : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    romRK2AvgRollout M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dts wHat₀ 0 = wHat₀ := by rfl
@[simp, grind =]
theorem romRK2AvgRollout_succ (dts : ℕ → ℝ)
    (wHat₀ : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) (n : ℕ) :
    romRK2AvgRollout M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dts wHat₀ (n + 1) =
      romRK2AvgStep M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ (dts n)
        (romRK2AvgRollout M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dts wHat₀ n) := by rfl

/-- Lifted first-stage velocity update
$\tilde{v}_{n+1/2} = \tilde{v}_n - \frac{\Delta t}{2} \Phi_v \widehat{M}_{\mathcal{V}}^{-1}
\Phi_v^T P_1 \mathsf{F}^{\mathfrak{1}}(\tilde{w}_n)$. -/
theorem lifted_romRK2AvgStage1_velocity (dt : ℝ)
    (wHat : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    let wL := liftedState vOS eOS xOS Φ_v Φ_e Φ_x wHat
    liftedField vOS Φ_v (romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat).1 =
      wL.1 - (dt / 2) • (Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ
        (Φ_vᵀ *ᵥ (P₁ *ᵥ forceOne F wL.1 wL.2.1 wL.2.2)))) := by
  simp only [romRK2AvgStage1_def, liftedState_def, liftedField_def, Matrix.mulVec_sub,
    Matrix.mulVec_smul, add_sub_assoc]

/-- Lifted full-step velocity update
$\tilde{v}_{n+1} = \tilde{v}_n - \Delta t \, \Phi_v \widehat{M}_{\mathcal{V}}^{-1}
\Phi_v^T P_1 \mathsf{F}^{\mathfrak{1}}(\tilde{w}_{n+1/2})$. -/
theorem lifted_romRK2AvgStep_velocity (dt : ℝ)
    (wHat : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    let wLH := liftedState vOS eOS xOS Φ_v Φ_e Φ_x
      (romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat)
    liftedField vOS Φ_v (romRK2AvgStep M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat).1 =
      liftedField vOS Φ_v wHat.1 - dt • (Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ
        (Φ_vᵀ *ᵥ (P₁ *ᵥ forceOne F wLH.1 wLH.2.1 wLH.2.2)))) := by
  simp only [romRK2AvgStep_def, liftedState_def, liftedField_def, Matrix.mulVec_sub,
    Matrix.mulVec_smul, add_sub_assoc]

/-- Lifted averaged velocity identity
$\frac{1}{2}(\tilde{v}_n + \tilde{v}_{n+1}) = \tilde{v}_n - \frac{\Delta t}{2}
\Phi_v \widehat{M}_{\mathcal{V}}^{-1} \Phi_v^T P_1 \mathsf{F}^{\mathfrak{1}}(\tilde{w}_{n+1/2})$. -/
theorem lifted_romRK2Avg_avgVelocity_eq (dt : ℝ)
    (wHat : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    let wLH := liftedState vOS eOS xOS Φ_v Φ_e Φ_x
      (romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat)
    (1 / 2 : ℝ) • (liftedField vOS Φ_v wHat.1 +
        liftedField vOS Φ_v (romRK2AvgStep M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat).1) =
      liftedField vOS Φ_v wHat.1 - (dt / 2) • (Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ
        (Φ_vᵀ *ᵥ (P₁ *ᵥ forceOne F wLH.1 wLH.2.1 wLH.2.2)))) := by
  dsimp only; rw [lifted_romRK2AvgStep_velocity]; ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- Difference $\bar{\tilde{v}}_{n+1/2} - \tilde{v}_{n+1/2}$ in terms of force increments. -/
theorem lifted_romRK2Avg_avgVelocity_sub_half (dt : ℝ)
    (wHat : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    let wL := liftedState vOS eOS xOS Φ_v Φ_e Φ_x wHat
    let wLH := liftedState vOS eOS xOS Φ_v Φ_e Φ_x
      (romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat)
    (1 / 2 : ℝ) • (liftedField vOS Φ_v wHat.1 +
        liftedField vOS Φ_v (romRK2AvgStep M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat).1) -
      liftedField vOS Φ_v (romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat).1 =
      (dt / 2) • (Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ
        (P₁ *ᵥ (forceOne F wL.1 wL.2.1 wL.2.2 - forceOne F wLH.1 wLH.2.1 wLH.2.2))))) := by
  dsimp only; rw [lifted_romRK2Avg_avgVelocity_eq, lifted_romRK2AvgStage1_velocity]
  simp only [liftedState_def, Matrix.mulVec_sub, smul_sub]; abel

/-- Additive velocity consistency $\bar{\tilde{v}}_{n+1/2} = \tilde{v}_{n+1/2} + \cdots$. -/
theorem lifted_romRK2Avg_avgVelocity_eq_half_add (dt : ℝ)
    (wHat : (Fin n_v → ℝ) × (Fin n_e → ℝ) × (Fin n_x → ℝ)) :
    let wL := liftedState vOS eOS xOS Φ_v Φ_e Φ_x wHat
    let wLH := liftedState vOS eOS xOS Φ_v Φ_e Φ_x
      (romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat)
    (1 / 2 : ℝ) • (liftedField vOS Φ_v wHat.1 +
        liftedField vOS Φ_v (romRK2AvgStep M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat).1) =
      liftedField vOS Φ_v (romRK2AvgStage1 M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ dt wHat).1 +
      (dt / 2) • (Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ
        (P₁ *ᵥ (forceOne F wL.1 wL.2.1 wL.2.2 - forceOne F wLH.1 wLH.2.1 wLH.2.2))))) :=
  eq_add_of_sub_eq' (lifted_romRK2Avg_avgVelocity_sub_half M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
    dt wHat)
end HyperReducedROM

/-! ### 5. Solution Nonlinear Subspace (SNS) Simplification -/

/-- Associativity identity `galReducedMass M Φ = Φᵀ * (M * Φ)` underlying SNS cancellation. -/
theorem sns_reducedMass_eq {N r : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (Φ : Matrix (Fin N) (Fin r) ℝ) : galReducedMass M Φ = Φᵀ * (M * Φ) := by
  rw [galReducedMass_def, Matrix.mul_assoc]

section SNSSystem
variable {s₁ s₂ : ℕ} (Φ_F1 : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_Ftv : Matrix (Fin N_E) (Fin n_e) ℝ)
  (Z₁ : Matrix (Fin N_V) (Fin s₁) ℝ) (Z₂ : Matrix (Fin N_E) (Fin s₂) ℝ)
  (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ) (xHat : ℝ → Fin n_x → ℝ) (s : Set ℝ)

/-- Semidiscrete ROM-HR system under the solution nonlinear subspace (SNS) simplification. -/
def IsSemidiscreteROMSNSSol : Prop :=
  ∀ t ∈ s,
    let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
    let xL := liftedField xOS Φ_x (xHat t)
    HasDerivAt vHat (-hyperReducedCoords Φ_F1 Z₁ (forceOne F vL eL xL)) t ∧
    HasDerivAt eHat (hyperReducedCoords Φ_Ftv Z₂ (forceTv F vL eL xL)) t ∧
    HasDerivAt xHat (Φ_xᵀ *ᵥ vL) t
/-- Definitional unfolding of `IsSemidiscreteROMSNSSol`. -/
theorem isSemidiscreteROMSNSSol_def :
    IsSemidiscreteROMSNSSol F vOS eOS xOS Φ_v Φ_e Φ_x Φ_F1 Φ_Ftv Z₁ Z₂ vHat eHat xHat s =
      ∀ t ∈ s,
        let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
        let xL := liftedField xOS Φ_x (xHat t)
        HasDerivAt vHat (-hyperReducedCoords Φ_F1 Z₁ (forceOne F vL eL xL)) t ∧
        HasDerivAt eHat (hyperReducedCoords Φ_Ftv Z₂ (forceTv F vL eL xL)) t ∧
        HasDerivAt xHat (Φ_xᵀ *ᵥ vL) t := by rfl
theorem isSemidiscreteROMSNSSol_iff :
    IsSemidiscreteROMSNSSol F vOS eOS xOS Φ_v Φ_e Φ_x Φ_F1 Φ_Ftv Z₁ Z₂ vHat eHat xHat s ↔
      ∀ t ∈ s,
        let vL := liftedField vOS Φ_v (vHat t); let eL := liftedField eOS Φ_e (eHat t)
        let xL := liftedField xOS Φ_x (xHat t)
        HasDerivAt vHat (-hyperReducedCoords Φ_F1 Z₁ (forceOne F vL eL xL)) t ∧
        HasDerivAt eHat (hyperReducedCoords Φ_Ftv Z₂ (forceTv F vL eL xL)) t ∧
        HasDerivAt xHat (Φ_xᵀ *ᵥ vL) t := by rfl

private theorem sns_cancel_mulVec {N r k : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    {Φ : Matrix (Fin N) (Fin r) ℝ} (hM : M.PosDef) (hΦ : Function.Injective Φ.mulVec)
    (Z : Matrix (Fin N) (Fin k) ℝ) (f : Fin N → ℝ) :
    (galReducedMass M Φ)⁻¹ *ᵥ (Φᵀ *ᵥ (deimObliqProj (M * Φ) Z *ᵥ f)) =
      hyperReducedCoords (M * Φ) Z f := by
  rw [← mulVec_hyperReducedCoords_eq_deimObliqProj, Matrix.mulVec_mulVec _ Φᵀ (M * Φ),
    ← sns_reducedMass_eq, inv_mulVec_mulVec_of_posDef (posDef_galReducedMass hM hΦ)]

/-- Exact equivalence between `IsSemidiscreteROMHRSol` and `IsSemidiscreteROMSNSSol` under the
SNS relations `Φ_F1 = M_V * Φ_v`, `Φ_Ftv = M_E * Φ_e` and DEIM oblique projectors. -/
theorem isSemidiscreteROMHRSol_sns_iff
    {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hF1 : Φ_F1 = M_V * Φ_v) (hFtv : Φ_Ftv = M_E * Φ_e)
    (hP1 : P₁ = deimObliqProj Φ_F1 Z₁) (hP2 : P₂ = deimObliqProj Φ_Ftv Z₂)
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    (hΦv : Function.Injective Φ_v.mulVec) (hΦe : Function.Injective Φ_e.mulVec) :
    IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat s ↔
      IsSemidiscreteROMSNSSol F vOS eOS xOS Φ_v Φ_e Φ_x Φ_F1 Φ_Ftv Z₁ Z₂ vHat eHat xHat s := by
  subst hF1 hFtv hP1 hP2; rw [isSemidiscreteROMHRSol_iff, isSemidiscreteROMSNSSol_iff]
  refine forall₂_congr fun t _ ↦ ?_
  simp only [sns_cancel_mulVec hMV hΦv, sns_cancel_mulVec hME hΦe]
end SNSSystem
end SharedROM
end SolutionRepresentation

/-! ### 6. Concrete Non-Vacuity Witness -/

/-- Concrete non-vacuity witness with `N_V = N_E = 2`, `n_v = n_e = n_x = 1`, non-identity SPD
mass matrices, orthonormal bases, nontrivial oblique DEIM projectors, and a time-varying solution
of `IsSemidiscreteROMHRSol` on `[0, 1]`. -/
theorem exists_isSemidiscreteROMHRSol_fin_two :
    ∃ (M_V M_E : Matrix (Fin 2) (Fin 2) ℝ)
      (F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (vOS eOS xOS : Fin 2 → ℝ)
      (Φ_v Φ_e Φ_x U₁ U₂ Z₁ Z₂ : Matrix (Fin 2) (Fin 1) ℝ)
      (P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ) (vHat eHat xHat : ℝ → Fin 1 → ℝ),
      M_V.PosDef ∧ M_V ≠ 1 ∧ M_E.PosDef ∧ M_E ≠ 1 ∧
      Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Φ_v ∧
      Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Φ_e ∧
      Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Φ_x ∧
      P₁ = deimObliqProj U₁ Z₁ ∧ P₁ ≠ 0 ∧ P₁ ≠ 1 ∧
      P₂ = deimObliqProj U₂ Z₂ ∧ P₂ ≠ 0 ∧ P₂ ≠ 1 ∧
      IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat (Set.Icc 0 1) ∧
      vHat 0 ≠ vHat 1 ∧ eHat 0 ≠ eHat 1 ∧ xHat 0 ≠ xHat 1 := by
  let M_V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  let M_E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 5]
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun _ _ _ ↦ Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 0
  let vOS : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let eOS : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  let xOS : Fin 2 → ℝ := fun _ ↦ 0
  let Φ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let U₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let U₂ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  let Z : Matrix (Fin 2) (Fin 1) ℝ := Matrix.deimSelectionMatrix (fun _ : Fin 1 ↦ (0 : Fin 2))
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := deimObliqProj U₁ Z
  let P₂ : Matrix (Fin 2) (Fin 2) ℝ := deimObliqProj U₂ Z
  let vHat : ℝ → Fin 1 → ℝ := fun t _ ↦ -t
  let eHat : ℝ → Fin 1 → ℝ := fun t _ ↦ t / 2 - t ^ 2 / 4
  let xHat : ℝ → Fin 1 → ℝ := fun t _ ↦ t - t ^ 2 / 2
  have hΦ : Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Φ := by
    rw [Matrix.isQOrthonormal_def]; ext i j; fin_cases i; fin_cases j; simp [Φ, Matrix.mul_apply]
  have h1pinv : (1 : Matrix (Fin 1) (Fin 1) ℝ).pinv = 1 := by
    have hi : Function.Injective (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec := fun a b h ↦ by
      simpa only [Matrix.one_mulVec] using h
    rw [Matrix.pinv_eq_of_mulVec_injective hi]; simp
  have hP1 : P₁ = Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0 := by
    have hZ : Zᵀ * U₁ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [Z, U₁, Matrix.transpose_deimSelectionMatrix_mul]
    change deimObliqProj U₁ Z = _; rw [deimObliqProj_def, hZ, h1pinv, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₁, Z, Matrix.mul_apply]
  have hP2 : P₂ = Matrix.of fun i j ↦ if j = 0 then (if i = 0 then (1 : ℝ) else -1) else 0 := by
    have hZ : Zᵀ * U₂ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j; simp [Z, U₂, Matrix.transpose_deimSelectionMatrix_mul]
    change deimObliqProj U₂ Z = _; rw [deimObliqProj_def, hZ, h1pinv, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [U₂, Z, Matrix.mul_apply]
  have hMV_inv : (galReducedMass M_V Φ)⁻¹ = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i; fin_cases j; simp [galReducedMass_def, M_V, Φ, Matrix.mul_apply]
  have hME_inv : (galReducedMass M_E Φ)⁻¹ = Matrix.of fun _ _ ↦ (1 / 4 : ℝ) :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i; fin_cases j; simp [galReducedMass_def, M_E, Φ, Matrix.mul_apply]
  refine ⟨M_V, M_E, F, vOS, eOS, xOS, Φ, Φ, Φ, U₁, U₂, Z, Z, P₁, P₂, vHat, eHat, xHat,
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
    fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num [M_V] at h0,
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
    fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num [M_E] at h0,
    hΦ, hΦ, hΦ, rfl,
    fun h ↦ by have h0 := congrFun (congrFun (hP1.symm.trans h) 0) 0; norm_num at h0,
    fun h ↦ by have h0 := congrFun (congrFun (hP1.symm.trans h) 1) 0; norm_num at h0, rfl,
    fun h ↦ by have h0 := congrFun (congrFun (hP2.symm.trans h) 0) 0; norm_num at h0,
    fun h ↦ by have h0 := congrFun (congrFun (hP2.symm.trans h) 1) 0; norm_num at h0, ?_,
    fun h ↦ by have h0 := congrFun h 0; norm_num [vHat] at h0,
    fun h ↦ by have h0 := congrFun h 0; norm_num [eHat] at h0,
    fun h ↦ by have h0 := congrFun h 0; norm_num [xHat] at h0⟩
  rw [isSemidiscreteROMHRSol_iff]; intro t _
  have hv_rhs : -((galReducedMass M_V Φ)⁻¹ *ᵥ (Φᵀ *ᵥ (P₁ *ᵥ
      forceOne F (liftedField vOS Φ (vHat t)) (liftedField eOS Φ (eHat t))
        (liftedField xOS Φ (xHat t))))) = fun _ ↦ (-1 : ℝ) := by
    ext i; fin_cases i
    simp [hMV_inv, hP1, Φ, F, forceOne_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have he_rhs : (galReducedMass M_E Φ)⁻¹ *ᵥ (Φᵀ *ᵥ (P₂ *ᵥ
      forceTv F (liftedField vOS Φ (vHat t)) (liftedField eOS Φ (eHat t))
        (liftedField xOS Φ (xHat t)))) = fun _ ↦ (1 / 2 - t / 2 : ℝ) := by
    ext i; fin_cases i
    simp [hME_inv, hP2, Φ, F, vOS, vHat, liftedField_def, forceTv_apply, Matrix.mulVec,
      dotProduct]; ring
  have hx_rhs : Φᵀ *ᵥ liftedField vOS Φ (vHat t) = fun _ ↦ (1 - t : ℝ) := by
    ext i; fin_cases i; simp [Φ, vOS, vHat, liftedField_def, Matrix.mulVec, dotProduct]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hv_rhs, hasDerivAt_pi]; intro i; fin_cases i; exact (hasDerivAt_id' t).neg
  · rw [he_rhs, hasDerivAt_pi]; intro i; fin_cases i
    have hd := ((hasDerivAt_id' t).div_const 2).fun_sub ((hasDerivAt_pow 2 t).div_const 4)
    convert hd using 1; norm_num; ring
  · rw [hx_rhs, hasDerivAt_pi]; intro i; fin_cases i
    have hd := (hasDerivAt_id' t).fun_sub ((hasDerivAt_pow 2 t).div_const 2)
    convert hd using 1; norm_num

end Papers.arxiv_2104_11404
