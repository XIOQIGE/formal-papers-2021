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

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semidiscrete A-Posteriori Error Bound

Formalization of Section 5.2 (`\label{thm:aposteriori-semi}`, `\eqref{eq:aposteriori-semi}`,
`\eqref{eq:res-def-b}`–`\eqref{eq:error-eq-int5b}`) of Dylan Matthew Copeland, Siu Wun Cheung,
Kevin Huynh, and Youngsoo Choi, *Reduced order models for Lagrangian hydrodynamics*
(`arXiv:2104.11404`, compiled `pap_rev.tex`, lines 1820–1954), proved under standard Lean axioms.

## Main declarations and source correspondence

- **A-posteriori residual splitting (`\eqref{eq:res-def-b}`)**: `aposterioriVelRes1`,
  `aposterioriVelRes2`, `aposterioriEneRes1`, `aposterioriEneRes2`, `aposterioriPosRes1`,
  `aposterioriPosRes2` (with `_def` lemmas), and `aposteriori_semidiscrete_error_ode`.
- **Integral and Grönwall estimates (`\eqref{eq:error-eq-int2b}`–`\eqref{eq:error-eq-int5b}`)**:
  `aposteriori_semidiscrete_error_component_le`, `aposteriori_semidiscrete_error_gronwall_step`,
  `aposteriori_semidiscrete_error_bound_shifted`, `aposteriori_semidiscrete_error_bound_explicit`.
- **Main a-posteriori estimate (`\label{thm:aposteriori-semi}`, `\eqref{eq:aposteriori-semi}`)**:
  `aposteriori_semidiscrete_error_bound_repaired`,
  `aposteriori_semidiscrete_error_bound_of_vel_in_posSubspace`,
  `aposteriori_semidiscrete_error_bound_counterexample`.

## Formalization notes

- In `\eqref{eq:aposteriori-semi}` (`pap_rev.tex`, lines 1829–1841) and its concluding steps
  `\eqref{eq:error-eq-int4b}`–`\eqref{eq:error-eq-int5b}`, the integrated position projection
  residual $\int_0^t \|(I_{\mathcal{V}} - \Phi_x \Phi_x^T)\tilde{v}(s)\|_2\,ds$ from
  `\eqref{eq:error-eq-int3b}` was omitted, and applying Grönwall's inequality to
  `\eqref{eq:error-eq-int4b}` yields the exponential rate $\sqrt{3} C_2$ rather than $C_2$ in
  `\eqref{eq:error-eq-int5b}`. `aposteriori_semidiscrete_error_bound_counterexample` exhibits a
  concrete system satisfying all standing and local hypotheses for which the unamended inequality
  fails, `aposteriori_semidiscrete_error_bound_repaired` proves the amended estimate, and
  `aposteriori_semidiscrete_error_bound_of_vel_in_posSubspace` recovers the exact unamended
  inequality when $\tilde{v}(t) \in \mathrm{Range}(\Phi_x)$.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_11404

/-! ### 1. Local Derivative and Continuity Helpers -/

section Helpers

private theorem hasDerivAt_mulVec_local {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {u : ℝ → Fin n → ℝ} {du : Fin n → ℝ} {t : ℝ} (h : HasDerivAt u du t) :
    HasDerivAt (fun τ ↦ A *ᵥ u τ) (A *ᵥ du) t :=
  A.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

private theorem hasDerivAt_pi_local {n : ℕ} {f : ℝ → Fin n → ℝ} {df : Fin n → ℝ} {t : ℝ}
    (h : ∀ i, HasDerivAt (fun τ ↦ f τ i) (df i) t) : HasDerivAt f df t := by
  simpa using (hasFDerivAt_pi.mpr fun i ↦ (h i).hasFDerivAt).hasDerivAt

private theorem continuous_mulVec_local {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Continuous A.mulVec :=
  A.mulVecLin.continuous_of_finiteDimensional

end Helpers

/-! ### 2. A-Posteriori Residual Splitting and Error ODE -/

section APosteriori

variable {N_V N_E n_v n_e n_x : ℕ}

section PostResiduals

variable
  (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
  (F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ)
  (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
  (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
  (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
  (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ)
  (v : ℝ → Fin N_V → ℝ) (e : ℝ → Fin N_E → ℝ) (x : ℝ → Fin N_V → ℝ)
  (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ) (xHat : ℝ → Fin n_x → ℝ)

/-- First a-posteriori velocity residual `R_v^{(1)}(t)` (`\eqref{eq:res-def-b}`). -/
noncomputable def aposterioriVelRes1 (t : ℝ) : Fin N_V → ℝ :=
  -((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
    forceOne F (liftedField vOS Φ_v (vHat t)) (liftedField eOS Φ_e (eHat t))
      (liftedField xOS Φ_x (xHat t)))

/-- Definitional unfolding of `aposterioriVelRes1`. -/
theorem aposterioriVelRes1_def (t : ℝ) :
    aposterioriVelRes1 M_V F vOS eOS xOS Φ_v Φ_e Φ_x P₁ vHat eHat xHat t =
      -((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
        forceOne F (liftedField vOS Φ_v (vHat t)) (liftedField eOS Φ_e (eHat t))
          (liftedField xOS Φ_x (xHat t))) := by rfl

/-- Second a-posteriori velocity residual `R_v^{(2)}(t)` (`\eqref{eq:res-def-b}`). -/
def aposterioriVelRes2 (t : ℝ) : Fin N_V → ℝ :=
  -(forceOne F (v t) (e t) (x t) -
    forceOne F (liftedField vOS Φ_v (vHat t)) (liftedField eOS Φ_e (eHat t))
      (liftedField xOS Φ_x (xHat t)))

/-- Definitional unfolding of `aposterioriVelRes2`. -/
theorem aposterioriVelRes2_def (t : ℝ) :
    aposterioriVelRes2 F vOS eOS xOS Φ_v Φ_e Φ_x v e x vHat eHat xHat t =
      -(forceOne F (v t) (e t) (x t) -
        forceOne F (liftedField vOS Φ_v (vHat t)) (liftedField eOS Φ_e (eHat t))
          (liftedField xOS Φ_x (xHat t))) := by rfl

/-- First a-posteriori energy residual `R_e^{(1)}(t)` (`\eqref{eq:res-def-b}`). -/
noncomputable def aposterioriEneRes1 (t : ℝ) : Fin N_E → ℝ :=
  (1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
    forceTv F (liftedField vOS Φ_v (vHat t)) (liftedField eOS Φ_e (eHat t))
      (liftedField xOS Φ_x (xHat t))

/-- Definitional unfolding of `aposterioriEneRes1`. -/
theorem aposterioriEneRes1_def (t : ℝ) :
    aposterioriEneRes1 M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₂ vHat eHat xHat t =
      (1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
        forceTv F (liftedField vOS Φ_v (vHat t)) (liftedField eOS Φ_e (eHat t))
          (liftedField xOS Φ_x (xHat t)) := by rfl

/-- Second a-posteriori energy residual `R_e^{(2)}(t)` (`\eqref{eq:res-def-b}`). -/
def aposterioriEneRes2 (t : ℝ) : Fin N_E → ℝ :=
  forceTv F (v t) (e t) (x t) -
    forceTv F (liftedField vOS Φ_v (vHat t)) (liftedField eOS Φ_e (eHat t))
      (liftedField xOS Φ_x (xHat t))

/-- Definitional unfolding of `aposterioriEneRes2`. -/
theorem aposterioriEneRes2_def (t : ℝ) :
    aposterioriEneRes2 F vOS eOS xOS Φ_v Φ_e Φ_x v e x vHat eHat xHat t =
      forceTv F (v t) (e t) (x t) -
        forceTv F (liftedField vOS Φ_v (vHat t)) (liftedField eOS Φ_e (eHat t))
          (liftedField xOS Φ_x (xHat t)) := by rfl

/-- First a-posteriori position residual `R_x^{(1)}(t)` (`\eqref{eq:res-def-b}`). -/
def aposterioriPosRes1 (t : ℝ) : Fin N_V → ℝ :=
  (1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat t)

/-- Definitional unfolding of `aposterioriPosRes1`. -/
theorem aposterioriPosRes1_def (t : ℝ) :
    aposterioriPosRes1 vOS Φ_v Φ_x vHat t =
      (1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat t) := by rfl

/-- Second a-posteriori position residual `R_x^{(2)}(t) = v(t) - \tilde{v}(t)`
(`\eqref{eq:res-def-b}`). -/
def aposterioriPosRes2 (t : ℝ) : Fin N_V → ℝ :=
  v t - liftedField vOS Φ_v (vHat t)

/-- Definitional unfolding of `aposterioriPosRes2`. -/
theorem aposterioriPosRes2_def (t : ℝ) :
    aposterioriPosRes2 vOS Φ_v v vHat t = v t - liftedField vOS Φ_v (vHat t) := by rfl

end PostResiduals

/-- Error ODE (`\eqref{eq:error-eq}`) for the a-posteriori residual splitting
(`\eqref{eq:res-def-b}`) along any FOM and ROM-HR solutions on `s ⊆ ℝ`. -/
theorem aposteriori_semidiscrete_error_ode
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {vOS : Fin N_V → ℝ} {eOS : Fin N_E → ℝ} {xOS : Fin N_V → ℝ}
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ}
    {s : Set ℝ}
    (hFOM : IsSemidiscreteFOMSol M_V M_E F v e x s)
    (hROM : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt
        (fun τ ↦ M_V *ᵥ (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat τ).1)
        (aposterioriVelRes1 M_V F vOS eOS xOS Φ_v Φ_e Φ_x P₁ vHat eHat xHat t +
          aposterioriVelRes2 F vOS eOS xOS Φ_v Φ_e Φ_x v e x vHat eHat xHat t) t ∧
      HasDerivAt
        (fun τ ↦ M_E *ᵥ (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat τ).2.1)
        (aposterioriEneRes1 M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₂ vHat eHat xHat t +
          aposterioriEneRes2 F vOS eOS xOS Φ_v Φ_e Φ_x v e x vHat eHat xHat t) t ∧
      HasDerivAt
        (fun τ ↦ (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat τ).2.2)
        (aposterioriPosRes1 vOS Φ_v Φ_x vHat t + aposterioriPosRes2 vOS Φ_v v vHat t) t := by
  rw [isSemidiscreteFOMSol_iff] at hFOM
  obtain ⟨hvF, heF, hxF⟩ := hFOM t ht
  obtain ⟨hvR, heR, hxR⟩ := hROM.lifted_mass_deriv ht
  have hvM := hasDerivAt_mulVec_local M_V hvF
  have heM := hasDerivAt_mulVec_local M_E heF
  rw [Matrix.mulVec_neg, mulVec_inv_mulVec_posDef hMV] at hvM
  rw [mulVec_inv_mulVec_posDef hME] at heM
  refine ⟨?_, ?_, ?_⟩
  · rw [show (fun τ ↦ M_V *ᵥ
        (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat τ).1) =
        fun τ ↦ M_V *ᵥ v τ - M_V *ᵥ liftedField vOS Φ_v (vHat τ) from
      funext fun τ ↦ by simp [contApproxError_fst, Matrix.mulVec_sub]]
    convert hvM.fun_sub hvR using 1
    simp only [aposterioriVelRes1_def, aposterioriVelRes2_def, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    abel
  · rw [show (fun τ ↦ M_E *ᵥ
        (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat τ).2.1) =
        fun τ ↦ M_E *ᵥ e τ - M_E *ᵥ liftedField eOS Φ_e (eHat τ) from
      funext fun τ ↦ by simp [contApproxError_snd_fst, Matrix.mulVec_sub]]
    convert heM.fun_sub heR using 1
    simp only [aposterioriEneRes1_def, aposterioriEneRes2_def, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    abel
  · rw [show (fun τ ↦
        (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat τ).2.2) =
        fun τ ↦ x τ - liftedField xOS Φ_x (xHat τ) from
      funext fun τ ↦ by simp [contApproxError_snd_snd]]
    convert hxF.fun_sub hxR using 1
    simp only [aposterioriPosRes1_def, aposterioriPosRes2_def, Matrix.sub_mulVec,
      Matrix.one_mulVec]
    abel

/-! ### 3. Componentwise Integral Bounds and Grönwall Estimates -/

/-- Componentwise integral inequalities (`\eqref{eq:error-eq-int3b}`) for the a-posteriori
approximation error on `[t₀, tf]`, retaining the position projection residual
`\int_{t_0}^t \|(I - \Phi_x \Phi_x^T)\tilde{v}(s)\|_2\,ds`. -/
theorem aposteriori_semidiscrete_error_component_le
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂)
    {vOS : Fin N_V → ℝ} {eOS : Fin N_E → ℝ} {xOS : Fin N_V → ℝ}
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ}
    {t₀ tf : ℝ}
    (hFOM : IsSemidiscreteFOMSol M_V M_E F v e x (Set.Icc t₀ tf))
    (hROM : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat (Set.Icc t₀ tf))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    let ε := contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat
    Matrix.qNorm M_V (ε t).1 ≤
      Matrix.qNorm M_V (ε t₀).1 +
        ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
          ((∫ s in t₀..t, Matrix.qNorm 1
            ((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
              forceOne F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                (liftedField xOS Φ_x (xHat s)))) +
            K₁ * (∫ s in t₀..t, fullNorm M_V M_E (ε s))) ∧
    Matrix.qNorm M_E (ε t).2.1 ≤
      Matrix.qNorm M_E (ε t₀).2.1 +
        ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
          ((∫ s in t₀..t, Matrix.qNorm 1
            ((1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
              forceTv F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                (liftedField xOS Φ_x (xHat s)))) +
            K₂ * (∫ s in t₀..t, fullNorm M_V M_E (ε s))) ∧
    Matrix.qNorm 1 (ε t).2.2 ≤
      Matrix.qNorm 1 (ε t₀).2.2 +
        (∫ s in t₀..t, Matrix.qNorm 1 ((1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s))) +
        ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * (∫ s in t₀..t, fullNorm M_V M_E (ε s)) := by
  have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ tf := Set.Icc_subset_Icc_right ht.2
  have hu : Set.uIcc t₀ t = Set.Icc t₀ t := Set.uIcc_of_le ht.1
  have hLip' := (forceLipCondition_iff M_V M_E F K₁ K₂).mp hLip
  obtain ⟨hvC, heC, hxC, hvLC, heLC, hxLC⟩ := continuousOn_fom_rom_states hFOM hROM
  have hwC := hvC.prodMk (heC.prodMk hxC)
  have hwLC := hvLC.prodMk (heLC.prodMk hxLC)
  have hfnC := continuousOn_fullNorm_contApproxError hFOM hROM
  have hf1C := hLip.continuous_forceOne.comp_continuousOn hwC
  have hf1LC := hLip.continuous_forceOne.comp_continuousOn hwLC
  have hf2C := hLip.continuous_forceTv.comp_continuousOn hwC
  have hf2LC := hLip.continuous_forceTv.comp_continuousOn hwLC
  have hr1C : ContinuousOn (fun s ↦ Matrix.qNorm 1
      ((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
        forceOne F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
          (liftedField xOS Φ_x (xHat s)))) (Set.Icc t₀ tf) :=
    (continuous_qNorm_fin 1).comp_continuousOn
      ((continuous_mulVec_local _).comp_continuousOn hf1LC)
  have hr2C : ContinuousOn (fun s ↦ Matrix.qNorm 1
      ((1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
        forceTv F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
          (liftedField xOS Φ_x (xHat s)))) (Set.Icc t₀ tf) :=
    (continuous_qNorm_fin 1).comp_continuousOn
      ((continuous_mulVec_local _).comp_continuousOn hf2LC)
  have hvrC : ContinuousOn (fun s ↦
      aposterioriVelRes1 M_V F vOS eOS xOS Φ_v Φ_e Φ_x P₁ vHat eHat xHat s +
      aposterioriVelRes2 F vOS eOS xOS Φ_v Φ_e Φ_x v e x vHat eHat xHat s) (Set.Icc t₀ tf) := by
    have h1 : ContinuousOn (fun s ↦ -((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
        forceOne F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
          (liftedField xOS Φ_x (xHat s)))) (Set.Icc t₀ tf) :=
      ((continuous_mulVec_local _).comp_continuousOn hf1LC).neg
    rw [show (fun s ↦ aposterioriVelRes1 M_V F vOS eOS xOS Φ_v Φ_e Φ_x P₁ vHat eHat xHat s +
        aposterioriVelRes2 F vOS eOS xOS Φ_v Φ_e Φ_x v e x vHat eHat xHat s) = _ from
      funext fun s ↦ by rw [aposterioriVelRes1_def, aposterioriVelRes2_def]]
    exact h1.add (hf1C.sub hf1LC).neg
  have herC : ContinuousOn (fun s ↦
      aposterioriEneRes1 M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₂ vHat eHat xHat s +
      aposterioriEneRes2 F vOS eOS xOS Φ_v Φ_e Φ_x v e x vHat eHat xHat s) (Set.Icc t₀ tf) := by
    have h1 : ContinuousOn (fun s ↦ (1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
        forceTv F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
          (liftedField xOS Φ_x (xHat s))) (Set.Icc t₀ tf) :=
      (continuous_mulVec_local _).comp_continuousOn hf2LC
    rw [show (fun s ↦ aposterioriEneRes1 M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₂ vHat eHat xHat s +
        aposterioriEneRes2 F vOS eOS xOS Φ_v Φ_e Φ_x v e x vHat eHat xHat s) = _ from
      funext fun s ↦ by rw [aposterioriEneRes1_def, aposterioriEneRes2_def]]
    exact h1.add (hf2C.sub hf2LC)
  have hxr1C : ContinuousOn (fun s ↦ Matrix.qNorm 1
      ((1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s))) (Set.Icc t₀ tf) :=
    (continuous_qNorm_fin 1).comp_continuousOn
      ((continuous_mulVec_local (1 - Φ_x * Φ_xᵀ)).comp_continuousOn hvLC)
  have hxr2C : ContinuousOn (aposterioriPosRes2 vOS Φ_v v vHat) (Set.Icc t₀ tf) := by
    rw [show aposterioriPosRes2 vOS Φ_v v vHat = _ from
      funext fun s ↦ aposterioriPosRes2_def vOS Φ_v v vHat s]
    exact hvC.sub hvLC
  have hxrC : ContinuousOn (fun s ↦ aposterioriPosRes1 vOS Φ_v Φ_x vHat s +
      aposterioriPosRes2 vOS Φ_v v vHat s) (Set.Icc t₀ tf) := by
    have h1 : ContinuousOn (fun s ↦ (1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s))
        (Set.Icc t₀ tf) :=
      (continuous_mulVec_local (1 - Φ_x * Φ_xᵀ)).comp_continuousOn hvLC
    rw [show (fun s ↦ aposterioriPosRes1 vOS Φ_v Φ_x vHat s +
        aposterioriPosRes2 vOS Φ_v v vHat s) = _ from
      funext fun s ↦ by rw [aposterioriPosRes1_def]]
    exact h1.add hxr2C
  have hvInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ (aposteriori_semidiscrete_error_ode hMV hME hFOM hROM (hsub (hu ▸ hs))).1)
    (hvrC.mono (hu ▸ hsub)).intervalIntegrable
  have heInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ (aposteriori_semidiscrete_error_ode hMV hME hFOM hROM (hsub (hu ▸ hs))).2.1)
    (herC.mono (hu ▸ hsub)).intervalIntegrable
  have hxInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ (aposteriori_semidiscrete_error_ode hMV hME hFOM hROM (hsub (hu ▸ hs))).2.2)
    (hxrC.mono (hu ▸ hsub)).intervalIntegrable
  have hvEq : M_V *ᵥ (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t).1 =
      M_V *ᵥ (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t₀).1 -
        M_V *ᵥ 0 + (∫ s in t₀..t,
          (aposterioriVelRes1 M_V F vOS eOS xOS Φ_v Φ_e Φ_x P₁ vHat eHat xHat s +
            aposterioriVelRes2 F vOS eOS xOS Φ_v Φ_e Φ_x v e x vHat eHat xHat s)) := by
    rw [Matrix.mulVec_zero, sub_zero, hvInt]; abel
  have heEq : M_E *ᵥ (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t).2.1 =
      M_E *ᵥ (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t₀).2.1 -
        M_E *ᵥ 0 + (∫ s in t₀..t,
          (aposterioriEneRes1 M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₂ vHat eHat xHat s +
            aposterioriEneRes2 F vOS eOS xOS Φ_v Φ_e Φ_x v e x vHat eHat xHat s)) := by
    rw [Matrix.mulVec_zero, sub_zero, heInt]; abel
  have hvComp := qNorm_inv_add_sub_integral_le hMV ht.1 (hvrC.mono (hu ▸ hsub)) hvEq
  have heComp := qNorm_inv_add_sub_integral_le hME ht.1 (herC.mono (hu ▸ hsub)) heEq
  rw [Matrix.qNorm_zero, zero_add] at hvComp heComp
  have hvPt : ∀ s, Matrix.qNorm 1 ((choleskyOuterLower hMV)⁻¹ *ᵥ
      (aposterioriVelRes1 M_V F vOS eOS xOS Φ_v Φ_e Φ_x P₁ vHat eHat xHat s +
        aposterioriVelRes2 F vOS eOS xOS Φ_v Φ_e Φ_x v e x vHat eHat xHat s)) ≤
      ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
        (Matrix.qNorm 1 ((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
          forceOne F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
            (liftedField xOS Φ_x (xHat s))) +
          K₁ * fullNorm M_V M_E
            (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s)) := by
    intro s
    have h1pos := (Matrix.PosDef.one (n := Fin N_V) (R := ℝ)).posSemidef
    rw [Matrix.mulVec_add]
    have htri := Matrix.qNorm_add_le h1pos ((choleskyOuterLower hMV)⁻¹ *ᵥ
      aposterioriVelRes1 M_V F vOS eOS xOS Φ_v Φ_e Φ_x P₁ vHat eHat xHat s)
      ((choleskyOuterLower hMV)⁻¹ *ᵥ
        aposterioriVelRes2 F vOS eOS xOS Φ_v Φ_e Φ_x v e x vHat eHat xHat s)
    have hR1 : Matrix.qNorm 1 ((choleskyOuterLower hMV)⁻¹ *ᵥ
        aposterioriVelRes1 M_V F vOS eOS xOS Φ_v Φ_e Φ_x P₁ vHat eHat xHat s) ≤
        ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
          Matrix.qNorm 1 ((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
            forceOne F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
              (liftedField xOS Φ_x (xHat s))) := by
      rw [aposterioriVelRes1_def, Matrix.mulVec_neg, Matrix.qNorm_neg]
      exact qNorm_one_inv_choleskyOuterLower_le hMV _
    have hR2 : Matrix.qNorm 1 ((choleskyOuterLower hMV)⁻¹ *ᵥ
        aposterioriVelRes2 F vOS eOS xOS Φ_v Φ_e Φ_x v e x vHat eHat xHat s) ≤
        ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
          (K₁ * fullNorm M_V M_E
            (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s)) := by
      rw [aposterioriVelRes2_def, Matrix.mulVec_neg, Matrix.qNorm_neg]
      refine (qNorm_one_inv_choleskyOuterLower_le hMV _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      simpa only [contApproxError_eq_sub_liftedState, liftedState_def] using
        (hLip'.2.2 (v s, e s, x s) (liftedField vOS Φ_v (vHat s),
          liftedField eOS Φ_e (eHat s), liftedField xOS Φ_x (xHat s))).1
    linarith
  have hePt : ∀ s, Matrix.qNorm 1 ((choleskyOuterLower hME)⁻¹ *ᵥ
      (aposterioriEneRes1 M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₂ vHat eHat xHat s +
        aposterioriEneRes2 F vOS eOS xOS Φ_v Φ_e Φ_x v e x vHat eHat xHat s)) ≤
      ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
        (Matrix.qNorm 1 ((1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
          forceTv F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
            (liftedField xOS Φ_x (xHat s))) +
          K₂ * fullNorm M_V M_E
            (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s)) := by
    intro s
    have h1pos := (Matrix.PosDef.one (n := Fin N_E) (R := ℝ)).posSemidef
    rw [Matrix.mulVec_add]
    have htri := Matrix.qNorm_add_le h1pos ((choleskyOuterLower hME)⁻¹ *ᵥ
      aposterioriEneRes1 M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₂ vHat eHat xHat s)
      ((choleskyOuterLower hME)⁻¹ *ᵥ
        aposterioriEneRes2 F vOS eOS xOS Φ_v Φ_e Φ_x v e x vHat eHat xHat s)
    have hR1 : Matrix.qNorm 1 ((choleskyOuterLower hME)⁻¹ *ᵥ
        aposterioriEneRes1 M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₂ vHat eHat xHat s) ≤
        ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
          Matrix.qNorm 1 ((1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
            forceTv F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
              (liftedField xOS Φ_x (xHat s))) := by
      rw [aposterioriEneRes1_def]
      exact qNorm_one_inv_choleskyOuterLower_le hME _
    have hR2 : Matrix.qNorm 1 ((choleskyOuterLower hME)⁻¹ *ᵥ
        aposterioriEneRes2 F vOS eOS xOS Φ_v Φ_e Φ_x v e x vHat eHat xHat s) ≤
        ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
          (K₂ * fullNorm M_V M_E
            (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s)) := by
      rw [aposterioriEneRes2_def]
      refine (qNorm_one_inv_choleskyOuterLower_le hME _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      simpa only [contApproxError_eq_sub_liftedState, liftedState_def] using
        (hLip'.2.2 (v s, e s, x s) (liftedField vOS Φ_v (vHat s),
          liftedField eOS Φ_e (eHat s), liftedField xOS Φ_x (xHat s))).2
    linarith
  have hxPt : ∀ s, Matrix.qNorm 1 (aposterioriPosRes1 vOS Φ_v Φ_x vHat s +
      aposterioriPosRes2 vOS Φ_v v vHat s) ≤
      Matrix.qNorm 1 ((1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s)) +
        ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
          fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s) := by
    intro s
    have h1pos := (Matrix.PosDef.one (n := Fin N_V) (R := ℝ)).posSemidef
    have htri := Matrix.qNorm_add_le h1pos (aposterioriPosRes1 vOS Φ_v Φ_x vHat s)
      (aposterioriPosRes2 vOS Φ_v v vHat s)
    have h2 : Matrix.qNorm 1 (aposterioriPosRes2 vOS Φ_v v vHat s) ≤
        ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
          fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s) := by
      rw [aposterioriPosRes2_def]
      have hfst : Matrix.qNorm M_V (v s - liftedField vOS Φ_v (vHat s)) ≤
          fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s) := by
        simpa only [contApproxError_fst] using
          qNorm_fst_le_fullNorm hMV.posSemidef hME.posSemidef
            (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s)
      calc Matrix.qNorm 1 (v s - liftedField vOS Φ_v (vHat s))
          ≤ ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
              Matrix.qNorm M_V (v s - liftedField vOS Φ_v (vHat s)) :=
            qNorm_one_le_rpow_neg_half_mul_qNorm hMV _
        _ ≤ ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
              fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s) :=
            mul_le_mul_of_nonneg_left hfst (norm_nonneg _)
    exact htri.trans (add_le_add (by rw [aposterioriPosRes1_def]) h2)
  have hvIntLe := intervalIntegral_mono_mul_add ht.1
    ((continuous_qNorm_fin 1).comp_continuousOn
      ((continuous_mulVec_local (choleskyOuterLower hMV)⁻¹).comp_continuousOn
        (hvrC.mono (hu ▸ hsub))))
    (hr1C.mono (hu ▸ hsub)) (hfnC.mono (hu ▸ hsub)) fun s _ ↦ hvPt s
  have heIntLe := intervalIntegral_mono_mul_add ht.1
    ((continuous_qNorm_fin 1).comp_continuousOn
      ((continuous_mulVec_local (choleskyOuterLower hME)⁻¹).comp_continuousOn
        (herC.mono (hu ▸ hsub))))
    (hr2C.mono (hu ▸ hsub)) (hfnC.mono (hu ▸ hsub)) fun s _ ↦ hePt s
  have hxEq : (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t).2.2 =
      (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t₀).2.2 +
        (∫ s in t₀..t, (aposterioriPosRes1 vOS Φ_v Φ_x vHat s +
          aposterioriPosRes2 vOS Φ_v v vHat s)) := by
    rw [hxInt]; abel
  have hxComp : Matrix.qNorm 1
      (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t).2.2 ≤
      Matrix.qNorm 1 (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t₀).2.2 +
        (∫ s in t₀..t, Matrix.qNorm 1 ((1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s))) +
        ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * (∫ s in t₀..t, fullNorm M_V M_E
          (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s)) := by
    have h1pos := (Matrix.PosDef.one (n := Fin N_V) (R := ℝ)).posSemidef
    rw [hxEq]
    have htri := Matrix.qNorm_add_le h1pos
      (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t₀).2.2
      (∫ s in t₀..t, (aposterioriPosRes1 vOS Φ_v Φ_x vHat s +
        aposterioriPosRes2 vOS Φ_v v vHat s))
    have hint1 := qNorm_one_intervalIntegral_le ht.1 (hxrC.mono (hu ▸ hsub)).intervalIntegrable
    have hint2 : (∫ s in t₀..t, Matrix.qNorm 1 (aposterioriPosRes1 vOS Φ_v Φ_x vHat s +
        aposterioriPosRes2 vOS Φ_v v vHat s)) ≤
        (∫ s in t₀..t, Matrix.qNorm 1 ((1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s))) +
        ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * (∫ s in t₀..t, fullNorm M_V M_E
          (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s)) := by
      simpa only [Function.comp_apply, one_mul] using intervalIntegral_mono_mul_add (w := 1) ht.1
        ((continuous_qNorm_fin 1).comp_continuousOn (hxrC.mono (hu ▸ hsub)))
        (hxr1C.mono (hu ▸ hsub)) (hfnC.mono (hu ▸ hsub)) fun s _ ↦ by
          simpa only [Function.comp_apply, one_mul] using hxPt s
    linarith
  exact ⟨hvComp.trans (add_le_add le_rfl hvIntLe), heComp.trans (add_le_add le_rfl heIntLe), hxComp⟩

/-- Grönwall-ready integral inequality (`\eqref{eq:error-eq-int4b}` repaired with the position
projection residual) on `[t₀, tf]`. -/
theorem aposteriori_semidiscrete_error_gronwall_step
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂)
    {vOS : Fin N_V → ℝ} {eOS : Fin N_E → ℝ} {xOS : Fin N_V → ℝ}
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ}
    {t₀ tf : ℝ}
    (hFOM : IsSemidiscreteFOMSol M_V M_E F v e x (Set.Icc t₀ tf))
    (hROM : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat (Set.Icc t₀ tf))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t) ≤
      Real.sqrt 3 *
        (fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t₀) +
          ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
            (∫ s in t₀..t, Matrix.qNorm 1
              ((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
                forceOne F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                  (liftedField xOS Φ_x (xHat s)))) +
          ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
            (∫ s in t₀..t, Matrix.qNorm 1
              ((1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
                forceTv F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                  (liftedField xOS Φ_x (xHat s)))) +
          (∫ s in t₀..t, Matrix.qNorm 1 ((1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s))) +
          aposterioriErrorConst M_V M_E K₁ K₂ *
            (∫ s in t₀..t, fullNorm M_V M_E
              (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s))) := by
  have hI1nn : 0 ≤ ∫ s in t₀..t, Matrix.qNorm 1
      ((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
        forceOne F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
          (liftedField xOS Φ_x (xHat s))) :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ Matrix.qNorm_nonneg 1 _
  have hI2nn : 0 ≤ ∫ s in t₀..t, Matrix.qNorm 1
      ((1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
        forceTv F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
          (liftedField xOS Φ_x (xHat s))) :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ Matrix.qNorm_nonneg 1 _
  have hI3nn : 0 ≤ ∫ s in t₀..t,
      Matrix.qNorm 1 ((1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s)) :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ Matrix.qNorm_nonneg 1 _
  have hIεnn : 0 ≤ ∫ s in t₀..t,
      fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s) :=
    intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ fullNorm_nonneg M_V M_E _
  have hwV := norm_nonneg (Matrix.posSemidefRpow (-1 / 2) M_V)
  have hwE := norm_nonneg (Matrix.posSemidefRpow (-1 / 2) M_E)
  obtain ⟨hvC', heC', hxC'⟩ :=
    aposteriori_semidiscrete_error_component_le hMV hME hLip hFOM hROM ht
  let ε := contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat
  let I₁ := ∫ s in t₀..t, Matrix.qNorm 1
    ((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
      forceOne F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
        (liftedField xOS Φ_x (xHat s)))
  let I₂ := ∫ s in t₀..t, Matrix.qNorm 1
    ((1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
      forceTv F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
        (liftedField xOS Φ_x (xHat s)))
  let I₃ := ∫ s in t₀..t, Matrix.qNorm 1 ((1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s))
  let Iε := ∫ s in t₀..t, fullNorm M_V M_E (ε s)
  let C₂ := aposterioriErrorConst M_V M_E K₁ K₂
  let B := fullNorm M_V M_E (ε t₀) +
    ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * I₁ +
    ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ * I₂ + I₃ + C₂ * Iε
  have hvB : Matrix.qNorm M_V (ε t).1 ≤ B := by
    have h0 := qNorm_fst_le_fullNorm hMV.posSemidef hME.posSemidef (ε t₀)
    have hmul : ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * (K₁ * Iε) ≤ C₂ * Iε := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by rw [show C₂ = _ from aposterioriErrorConst_def M_V M_E K₁ K₂]; exact le_max_left _ _)
        hIεnn
    have hI : ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * (I₁ + K₁ * Iε) ≤
        ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * I₁ + C₂ * Iε := by
      rw [mul_add]; exact add_le_add_right hmul _
    exact hvC'.trans (by dsimp only [B]; linarith [mul_nonneg hwE hI2nn])
  have heB : Matrix.qNorm M_E (ε t).2.1 ≤ B := by
    have h0 := qNorm_snd_fst_le_fullNorm hMV.posSemidef hME.posSemidef (ε t₀)
    have hmul : ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ * (K₂ * Iε) ≤ C₂ * Iε := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (by rw [show C₂ = _ from aposterioriErrorConst_def M_V M_E K₁ K₂]
            exact (le_max_left _ _).trans (le_max_right _ _))
        hIεnn
    have hI : ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ * (I₂ + K₂ * Iε) ≤
        ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ * I₂ + C₂ * Iε := by
      rw [mul_add]; exact add_le_add_right hmul _
    exact heC'.trans (by dsimp only [B]; linarith [mul_nonneg hwV hI1nn])
  have hxB : Matrix.qNorm 1 (ε t).2.2 ≤ B := by
    have h0 := qNorm_one_snd_snd_le_fullNorm hMV.posSemidef hME.posSemidef (ε t₀)
    have hI : ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * Iε ≤ C₂ * Iε :=
      mul_le_mul_of_nonneg_right
        (by rw [show C₂ = _ from aposterioriErrorConst_def M_V M_E K₁ K₂]
            exact (le_max_right _ _).trans (le_max_right _ _))
        hIεnn
    exact hxC'.trans (by dsimp only [B]; linarith [mul_nonneg hwV hI1nn, mul_nonneg hwE hI2nn])
  dsimp only [B, ε, I₁, I₂, I₃, Iε, C₂] at hvB heB hxB
  exact fullNorm_le_sqrt_three_mul hMV.posSemidef hME.posSemidef hvB heB hxB

/-- Shifted-interval repaired explicit a-posteriori semidiscrete error bound on `[t₀, tf]`. -/
theorem aposteriori_semidiscrete_error_bound_shifted
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂)
    {vOS : Fin N_V → ℝ} {eOS : Fin N_E → ℝ} {xOS : Fin N_V → ℝ}
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ}
    {t₀ tf : ℝ}
    (hFOM : IsSemidiscreteFOMSol M_V M_E F v e x (Set.Icc t₀ tf))
    (hROM : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat (Set.Icc t₀ tf))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    let ε := contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat
    fullNorm M_V M_E (ε t) ≤
      Real.sqrt 3 *
        Real.exp (Real.sqrt 3 * aposterioriErrorConst M_V M_E K₁ K₂ * (t - t₀)) *
        (fullNorm M_V M_E (ε t₀) +
          ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
            (∫ s in t₀..t, Matrix.qNorm 1
              ((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
                forceOne F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                  (liftedField xOS Φ_x (xHat s)))) +
          ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
            (∫ s in t₀..t, Matrix.qNorm 1
              ((1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
                forceTv F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                  (liftedField xOS Φ_x (xHat s)))) +
          (∫ s in t₀..t,
            Matrix.qNorm 1 ((1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s)))) := by
  obtain ⟨_, _, _, hvLC, heLC, hxLC⟩ := continuousOn_fom_rom_states hFOM hROM
  have hwLC := hvLC.prodMk (heLC.prodMk hxLC)
  have hfnC := continuousOn_fullNorm_contApproxError hFOM hROM
  have hr1C : ContinuousOn (fun s ↦ Matrix.qNorm 1
      ((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
        forceOne F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
          (liftedField xOS Φ_x (xHat s)))) (Set.Icc t₀ tf) :=
    (continuous_qNorm_fin 1).comp_continuousOn
      ((continuous_mulVec_local _).comp_continuousOn
        (hLip.continuous_forceOne.comp_continuousOn hwLC))
  have hr2C : ContinuousOn (fun s ↦ Matrix.qNorm 1
      ((1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
        forceTv F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
          (liftedField xOS Φ_x (xHat s)))) (Set.Icc t₀ tf) :=
    (continuous_qNorm_fin 1).comp_continuousOn
      ((continuous_mulVec_local _).comp_continuousOn
        (hLip.continuous_forceTv.comp_continuousOn hwLC))
  have hr3C : ContinuousOn (fun s ↦ Matrix.qNorm 1
      ((1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s))) (Set.Icc t₀ tf) :=
    (continuous_qNorm_fin 1).comp_continuousOn
      ((continuous_mulVec_local (1 - Φ_x * Φ_xᵀ)).comp_continuousOn hvLC)
  refine sqrt3_gronwall_bound_of_step
    (B := fun τ ↦
      fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t₀) +
        ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
          (∫ s in t₀..τ, Matrix.qNorm 1
            ((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
              forceOne F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                (liftedField xOS Φ_x (xHat s)))) +
        ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
          (∫ s in t₀..τ, Matrix.qNorm 1
            ((1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
              forceTv F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                (liftedField xOS Φ_x (xHat s)))) +
        (∫ s in t₀..τ,
          Matrix.qNorm 1 ((1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s))))
    ht.1 (hfnC.mono (Set.Icc_subset_Icc_right ht.2))
    (aposterioriErrorConst_nonneg M_V M_E K₁ K₂) ?_ ?_
  · intro τ hτ
    exact add_le_add (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (integral_mono_Icc_nonneg hτ.1 hτ.2
        (fun _ ↦ Matrix.qNorm_nonneg 1 _) (hr1C.mono (Set.Icc_subset_Icc_right ht.2)))
        (norm_nonneg _)))
      (mul_le_mul_of_nonneg_left (integral_mono_Icc_nonneg hτ.1 hτ.2
        (fun _ ↦ Matrix.qNorm_nonneg 1 _) (hr2C.mono (Set.Icc_subset_Icc_right ht.2)))
        (norm_nonneg _)))
      (integral_mono_Icc_nonneg hτ.1 hτ.2 (fun _ ↦ Matrix.qNorm_nonneg 1 _)
        (hr3C.mono (Set.Icc_subset_Icc_right ht.2)))
  · intro τ hτ
    exact aposteriori_semidiscrete_error_gronwall_step hMV hME hLip hFOM hROM
      ⟨hτ.1, hτ.2.trans ht.2⟩

/-- Repaired explicit a-posteriori semidiscrete error bound (`\eqref{eq:error-eq-int5b}` amended
with `\sqrt{3}` in the exponential rate and the position projection residual) on `[0, tf]`. -/
theorem aposteriori_semidiscrete_error_bound_explicit
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂)
    {vOS : Fin N_V → ℝ} {eOS : Fin N_E → ℝ} {xOS : Fin N_V → ℝ}
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ}
    {tf : ℝ}
    (hFOM : IsSemidiscreteFOMSol M_V M_E F v e x (Set.Icc 0 tf))
    (hROM : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat (Set.Icc 0 tf))
    {t : ℝ} (ht : t ∈ Set.Icc 0 tf) :
    let ε := contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat
    fullNorm M_V M_E (ε t) ≤
      Real.sqrt 3 *
        Real.exp (Real.sqrt 3 * aposterioriErrorConst M_V M_E K₁ K₂ * t) *
        (fullNorm M_V M_E (ε 0) +
          ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
            (∫ s in (0 : ℝ)..t, Matrix.qNorm 1
              ((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
                forceOne F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                  (liftedField xOS Φ_x (xHat s)))) +
          ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
            (∫ s in (0 : ℝ)..t, Matrix.qNorm 1
              ((1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
                forceTv F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                  (liftedField xOS Φ_x (xHat s)))) +
          (∫ s in (0 : ℝ)..t,
            Matrix.qNorm 1 ((1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s)))) := by
  simpa only [sub_zero] using
    aposteriori_semidiscrete_error_bound_shifted hMV hME hLip hFOM hROM ht

/-! ### 4. Main A-Posteriori Bound, Unamended Special Case, and Counterexample -/

/-- Repaired a-posteriori semidiscrete approximation error bound (`\label{thm:aposteriori-semi}`,
`\eqref{eq:aposteriori-semi}`) on `[0, tf]`, including the position subspace projection residual
`\int_0^t \|(I - \Phi_x \Phi_x^T)\tilde{v}(s)\|_2\,ds`, with generic constant `C > 0` depending
only on `M_V, M_E, K₁, K₂`. -/
theorem aposteriori_semidiscrete_error_bound_repaired
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂)
    {vOS : Fin N_V → ℝ} {eOS : Fin N_E → ℝ} {xOS : Fin N_V → ℝ}
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ}
    {tf : ℝ}
    (hFOM : IsSemidiscreteFOMSol M_V M_E F v e x (Set.Icc 0 tf))
    (hROM : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat (Set.Icc 0 tf)) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 tf,
      fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t) ≤
        C * Real.exp (C * t) *
          (fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat 0) +
            (∫ s in (0 : ℝ)..t, Matrix.qNorm 1
              ((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
                forceOne F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                  (liftedField xOS Φ_x (xHat s)))) +
            (∫ s in (0 : ℝ)..t, Matrix.qNorm 1
              ((1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
                forceTv F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                  (liftedField xOS Φ_x (xHat s)))) +
            (∫ s in (0 : ℝ)..t,
              Matrix.qNorm 1 ((1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s)))) := by
  let wV := ‖Matrix.posSemidefRpow (-1 / 2) M_V‖
  let wE := ‖Matrix.posSemidefRpow (-1 / 2) M_E‖
  let C₂ := aposterioriErrorConst M_V M_E K₁ K₂
  refine ⟨max (Real.sqrt 3 * max 1 (max wV (max wE 1))) (max (Real.sqrt 3 * C₂) 1),
    lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _)), fun t ht ↦ ?_⟩
  have hex := aposteriori_semidiscrete_error_bound_explicit hMV hME hLip hFOM hROM ht
  have hex' : fullNorm M_V M_E
      (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t) ≤
      Real.sqrt 3 * Real.exp (Real.sqrt 3 * C₂ * t) *
        (fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat 0) +
          wV * (∫ s in (0 : ℝ)..t, Matrix.qNorm 1
            ((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
              forceOne F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                (liftedField xOS Φ_x (xHat s)))) +
          wE * (∫ s in (0 : ℝ)..t, Matrix.qNorm 1
            ((1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
              forceTv F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                (liftedField xOS Φ_x (xHat s)))) +
          1 * (∫ s in (0 : ℝ)..t,
            Matrix.qNorm 1 ((1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s)))) := by
    simpa only [one_mul] using hex
  have hwrap := (existential_const_of_explicit_three ht.1
    (fullNorm_nonneg M_V M_E _)
    (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦
      Matrix.qNorm_nonneg (1 : Matrix (Fin N_V) (Fin N_V) ℝ) _)
    (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦
      Matrix.qNorm_nonneg (1 : Matrix (Fin N_E) (Fin N_E) ℝ) _)
    (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦
      Matrix.qNorm_nonneg (1 : Matrix (Fin N_V) (Fin N_V) ℝ) _)
    (norm_nonneg _) (norm_nonneg _) zero_le_one hex').2
  simpa only [← add_assoc] using hwrap

/-- Exact unamended `\eqref{eq:aposteriori-semi}` holds when the lifted ROM velocity remains in
the position trial subspace `reducedSubspace Φ_x` on `[0, tf]`. -/
theorem aposteriori_semidiscrete_error_bound_of_vel_in_posSubspace
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂)
    {vOS : Fin N_V → ℝ} {eOS : Fin N_E → ℝ} {xOS : Fin N_V → ℝ}
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    (hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x)
    {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ}
    {tf : ℝ}
    (hFOM : IsSemidiscreteFOMSol M_V M_E F v e x (Set.Icc 0 tf))
    (hROM : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat (Set.Icc 0 tf))
    (hVelSub : ∀ t ∈ Set.Icc 0 tf, liftedField vOS Φ_v (vHat t) ∈ reducedSubspace Φ_x) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 tf,
      fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t) ≤
        C * Real.exp (C * t) *
          (fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat 0) +
            (∫ s in (0 : ℝ)..t, Matrix.qNorm 1
              ((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
                forceOne F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                  (liftedField xOS Φ_x (xHat s)))) +
            (∫ s in (0 : ℝ)..t, Matrix.qNorm 1
              ((1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
                forceTv F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                  (liftedField xOS Φ_x (xHat s))))) := by
  obtain ⟨C, hC, hBound⟩ :=
    aposteriori_semidiscrete_error_bound_repaired hMV hME hLip hFOM hROM
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hxt : Φ_xᵀ * Φ_x = 1 := by
    simpa only [Matrix.mul_one] using (Matrix.isQOrthonormal_def 1 Φ_x).mp hΦx
  have hzero : ∫ s in (0 : ℝ)..t,
      Matrix.qNorm 1 ((1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s)) = 0 := by
    have hcongr : ∫ s in (0 : ℝ)..t,
        Matrix.qNorm 1 ((1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s)) =
        ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs
      obtain ⟨a, ha⟩ := (mem_reducedSubspace_iff Φ_x _).mp (hVelSub s ⟨hs.1, hs.2.trans ht.2⟩)
      have hv0 : (1 - Φ_x * Φ_xᵀ) *ᵥ liftedField vOS Φ_v (vHat s) = 0 := by
        rw [← ha, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc, hxt, Matrix.mul_one, sub_self]
      rw [hv0, Matrix.qNorm_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  have hb := hBound t ht
  simpa only [hzero, add_zero] using hb

/-- Counterexample to unamended `\eqref{eq:aposteriori-semi}`: on non-identity SPD mass matrices
`M_V, M_E`, Euclidean-orthonormal bases `Φ_v, Φ_e, Φ_x`, DEIM oblique projectors `P₁, P₂`,
Lipschitz force `F` (`K₁ = K₂ = 1`), and exact FOM and ROM-HR solutions on `[0, 1]` with
`ε(0) = 0` and `F = 0`, the velocity `ṽ(t) = (1, 0)^T` lies outside
`Range(Φ_x) = Span{(0, 1)^T}`, so `ε_x(t) = (t, 0)^T` grows linearly while the unamended
right-hand side vanishes identically. -/
theorem aposteriori_semidiscrete_error_bound_counterexample :
    ∃ (M_V : Matrix (Fin 2) (Fin 2) ℝ) (M_E : Matrix (Fin 1) (Fin 1) ℝ)
      (F : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ)
      (vOS : Fin 2 → ℝ) (eOS : Fin 1 → ℝ) (xOS : Fin 2 → ℝ)
      (Φ_v : Matrix (Fin 2) (Fin 1) ℝ) (Φ_e : Matrix (Fin 1) (Fin 1) ℝ)
      (Φ_x : Matrix (Fin 2) (Fin 1) ℝ)
      (U₁ : Matrix (Fin 2) (Fin 1) ℝ) (U₂ : Matrix (Fin 1) (Fin 1) ℝ)
      (Z₁ : Matrix (Fin 2) (Fin 1) ℝ) (Z₂ : Matrix (Fin 1) (Fin 1) ℝ)
      (P₁ : Matrix (Fin 2) (Fin 2) ℝ) (P₂ : Matrix (Fin 1) (Fin 1) ℝ)
      (v : ℝ → Fin 2 → ℝ) (e : ℝ → Fin 1 → ℝ) (x : ℝ → Fin 2 → ℝ)
      (vHat : ℝ → Fin 1 → ℝ) (eHat : ℝ → Fin 1 → ℝ) (xHat : ℝ → Fin 1 → ℝ),
      M_V.PosDef ∧ M_V ≠ 1 ∧ M_E.PosDef ∧ M_E ≠ 1 ∧
      Matrix.IsQOrthonormal 1 Φ_v ∧ Matrix.IsQOrthonormal 1 Φ_e ∧ Matrix.IsQOrthonormal 1 Φ_x ∧
      P₁ = deimObliqProj U₁ Z₁ ∧ P₂ = deimObliqProj U₂ Z₂ ∧
      ForceLipCondition M_V M_E F 1 1 ∧
      IsSemidiscreteFOMSol M_V M_E F v e x (Set.Icc 0 1) ∧
      IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
        vHat eHat xHat (Set.Icc 0 1) ∧
      ∀ C : ℝ, 0 < C → ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1,
        fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t) ≤
          C * Real.exp (C * t) *
            (fullNorm M_V M_E
              (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat 0) +
              (∫ s in (0 : ℝ)..t, Matrix.qNorm 1
                ((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ * P₁) *ᵥ
                  forceOne F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                    (liftedField xOS Φ_x (xHat s)))) +
              (∫ s in (0 : ℝ)..t, Matrix.qNorm 1
                ((1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ * P₂) *ᵥ
                  forceTv F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
                    (liftedField xOS Φ_x (xHat s))))) := by
  let M_V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 3]
  let M_E : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![4]
  let F : (Fin 2 → ℝ) → (Fin 1 → ℝ) → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 1) ℝ := 0
  let vOS : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let eOS : Fin 1 → ℝ := 0
  let xOS : Fin 2 → ℝ := 0
  let Φ_v : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let Φ_e : Matrix (Fin 1) (Fin 1) ℝ := 1
  let Φ_x : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let Z₁ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.deimSelectionMatrix (fun _ : Fin 1 ↦ (0 : Fin 2))
  let Z₂ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.deimSelectionMatrix (fun _ : Fin 1 ↦ (0 : Fin 1))
  let P₁ : Matrix (Fin 2) (Fin 2) ℝ := deimObliqProj Φ_v Z₁
  let P₂ : Matrix (Fin 1) (Fin 1) ℝ := deimObliqProj Φ_e Z₂
  let v : ℝ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else 0
  let e : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
  let x : ℝ → Fin 2 → ℝ := fun t i ↦ if i = 0 then t else 0
  let vHat : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
  let eHat : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
  let xHat : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
  have hΦv : Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Φ_v := by
    rw [Matrix.isQOrthonormal_def]; ext i j; fin_cases i; fin_cases j; simp [Φ_v, Matrix.mul_apply]
  have hΦe : Matrix.IsQOrthonormal (1 : Matrix (Fin 1) (Fin 1) ℝ) Φ_e := by
    rw [Matrix.isQOrthonormal_def]; simp [Φ_e]
  have hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin 2) (Fin 2) ℝ) Φ_x := by
    rw [Matrix.isQOrthonormal_def]; ext i j; fin_cases i; fin_cases j; simp [Φ_x, Matrix.mul_apply]
  have hF1 : ∀ a b c, forceOne F a b c = 0 := fun _ _ _ ↦ by
    ext i; simp [F, forceOne_apply]
  have hF2 : ∀ a b c, forceTv F a b c = 0 := fun _ _ _ ↦ by
    ext i; simp [F, forceTv_apply]
  refine ⟨M_V, M_E, F, vOS, eOS, xOS, Φ_v, Φ_e, Φ_x, Φ_v, Φ_e, Z₁, Z₂, P₁, P₂,
    v, e, x, vHat, eHat, xHat,
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num,
    fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num [M_V] at h0,
    Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i; norm_num,
    fun h ↦ by have h0 := congrFun (congrFun h 0) 0; norm_num [M_E] at h0,
    hΦv, hΦe, hΦx, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · refine (forceLipCondition_iff M_V M_E F 1 1).mpr ⟨zero_lt_one, zero_lt_one, fun w w' ↦ ?_⟩
    simp only [hF1, hF2, sub_self, Matrix.qNorm_zero, one_mul]
    exact ⟨fullNorm_nonneg M_V M_E _, fullNorm_nonneg M_V M_E _⟩
  · rw [isSemidiscreteFOMSol_iff]; intro t _
    simp only [hF1, hF2, Matrix.mulVec_zero, neg_zero]
    refine ⟨?_, ?_, ?_⟩
    · exact hasDerivAt_const t _
    · exact hasDerivAt_const t _
    · refine hasDerivAt_pi_local fun i ↦ ?_; fin_cases i
      · simpa [x, v] using hasDerivAt_id' t
      · simpa [x, v] using hasDerivAt_const t (0 : ℝ)
  · rw [isSemidiscreteROMHRSol_iff]; intro t _
    simp only [hF1, hF2, Matrix.mulVec_zero, neg_zero]
    have hx_rhs : Φ_xᵀ *ᵥ liftedField vOS Φ_v (vHat t) = 0 := by
      ext i; fin_cases i; simp [Φ_x, vOS, vHat, liftedField_def, Matrix.mulVec, dotProduct]
    rw [hx_rhs]
    exact ⟨hasDerivAt_const t _, hasDerivAt_const t _, hasDerivAt_const t _⟩
  · intro C _ hAll
    have h1 := hAll 1 ⟨zero_le_one, le_rfl⟩
    have hε0 : contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat 0 = 0 := by
      ext <;> simp [contApproxError_def, liftedField_def, Matrix.mulVec, dotProduct,
        v, e, x, vOS, eOS, xOS, vHat, eHat, xHat]
    have hε1 : fullNorm M_V M_E
        (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat 1) = 1 := by
      rw [fullNorm_def, fullNormSq_eq_sum]
      have hv1 : (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat 1).1 = 0 := by
        ext i; fin_cases i <;>
          simp [contApproxError_fst, liftedField_def, Matrix.mulVec, dotProduct, v, vOS, vHat]
      have he1 : (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat 1).2.1 = 0 := by
        ext i; fin_cases i;
          simp [contApproxError_snd_fst, liftedField_def, Matrix.mulVec, dotProduct, e, eOS, eHat]
      have hx1 : Matrix.qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ)
          (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat 1).2.2 = 1 := by
        rw [Matrix.qNormSq_one, dotProduct, Fin.sum_univ_two]
        simp [contApproxError_snd_snd, liftedField_def, Matrix.mulVec, dotProduct, x, xOS, xHat]
      rw [hv1, he1, Matrix.qNormSq_zero, Matrix.qNormSq_zero, hx1]
      norm_num
    simp only [hε0, fullNorm_zero, hF1, hF2, Matrix.mulVec_zero, Matrix.qNorm_zero,
      intervalIntegral.integral_zero, add_zero, mul_zero, hε1] at h1
    linarith

end APosteriori

end Papers.arxiv_2104_11404
