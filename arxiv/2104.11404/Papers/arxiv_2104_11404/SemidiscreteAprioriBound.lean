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

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Semidiscrete A-Priori Approximation Error Bound

Formalization of Section 5.1 (`\label{thm:apriori-semi}`, `\eqref{eq:apriori-semi}`,
`\eqref{eq:res-def-a}`–`\eqref{eq:error-eq-int6a}`) of Dylan Matthew Copeland, Siu Wun Cheung,
Kevin Huynh, and Youngsoo Choi, *Reduced order models for Lagrangian hydrodynamics*
(`arXiv:2104.11404`, compiled `pap_rev.tex`, lines 1527–1815), proved under standard Lean axioms.

## Main declarations and source correspondence

- **A-priori residual splitting (`\eqref{eq:res-def-a}`)**: `aprioriVelRes1`, `aprioriVelRes2`,
  `aprioriEneRes1`, `aprioriEneRes2`, `aprioriPosRes1`, `aprioriPosRes2` (with `_def` lemmas).
- **Error ODE and integral decomposition (`\eqref{eq:error-eq}`, `\eqref{eq:error-eq-int2a}`)**:
  `apriori_semidiscrete_error_ode`, `apriori_semidiscrete_error_int_decomp`.
- **Componentwise and Grönwall-step bounds (`\eqref{eq:error-eq-int4a}`,
  `\eqref{eq:error-eq-int5a}`)**: `apriori_semidiscrete_error_component_le`,
  `apriori_semidiscrete_error_gronwall_step`.
- **A-priori error bounds (`\eqref{eq:error-eq-int6a}`, `\label{thm:apriori-semi}`,
  `\eqref{eq:apriori-semi}`)**: `apriori_semidiscrete_error_bound_shifted`,
  `apriori_semidiscrete_error_bound_explicit`, `apriori_semidiscrete_error_bound`.

## Formalization notes

- In intermediate step `\eqref{eq:error-eq-int6a}` of the proof of `\label{thm:apriori-semi}`
  (`pap_rev.tex`, lines 1802–1812), Grönwall's inequality applied to `\eqref{eq:error-eq-int5a}`
  yields the factor $\sqrt{3}\exp(\sqrt{3} C_1 t)$ rather than $\sqrt{3}\exp(C_1 t)$; the
  theorem statement `\eqref{eq:apriori-semi}` itself holds verbatim with $C$ absorbing $\sqrt{3}$.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_11404

/-! ### Private Local Derivative and Continuity Helpers -/

private theorem hasDerivAt_mulVec_local {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {u : ℝ → Fin n → ℝ} {du : Fin n → ℝ} {t : ℝ} (h : HasDerivAt u du t) :
    HasDerivAt (fun τ ↦ A *ᵥ u τ) (A *ᵥ du) t :=
  A.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t h

private theorem continuous_mulVec_local {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Continuous A.mulVec :=
  A.mulVecLin.continuous_of_finiteDimensional

/-! ### Section 5.1: A-Priori Estimate (`\label{thm:apriori-semi}`) -/

section APriori

variable {N_V N_E n_v n_e n_x : ℕ}

section Residuals
variable
  (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
  (F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ)
  (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
  (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
  (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
  (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ)
  (v : ℝ → Fin N_V → ℝ) (e : ℝ → Fin N_E → ℝ) (x : ℝ → Fin N_V → ℝ)
  (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ) (xHat : ℝ → Fin n_x → ℝ)

/-- First a-priori velocity residual `R_v^{(1)}(t)` (`\eqref{eq:res-def-a}`). -/
noncomputable def aprioriVelRes1 (t : ℝ) : Fin N_V → ℝ :=
  -((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ) *ᵥ forceOne F (v t) (e t) (x t))

/-- Definitional unfolding of `aprioriVelRes1`. -/
theorem aprioriVelRes1_def (t : ℝ) :
    aprioriVelRes1 M_V F Φ_v v e x t =
      -((1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ) *ᵥ
        forceOne F (v t) (e t) (x t)) := by rfl

/-- Second a-priori velocity residual `R_v^{(2)}(t)` (`\eqref{eq:res-def-a}`). -/
noncomputable def aprioriVelRes2 (t : ℝ) : Fin N_V → ℝ :=
  -(M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ) *ᵥ (forceOne F (v t) (e t) (x t) -
    P₁ *ᵥ forceOne F (liftedField vOS Φ_v (vHat t)) (liftedField eOS Φ_e (eHat t))
      (liftedField xOS Φ_x (xHat t)))

/-- Definitional unfolding of `aprioriVelRes2`. -/
theorem aprioriVelRes2_def (t : ℝ) :
    aprioriVelRes2 M_V F vOS eOS xOS Φ_v Φ_e Φ_x P₁ v e x vHat eHat xHat t =
      -(M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ) *ᵥ (forceOne F (v t) (e t) (x t) -
        P₁ *ᵥ forceOne F (liftedField vOS Φ_v (vHat t)) (liftedField eOS Φ_e (eHat t))
          (liftedField xOS Φ_x (xHat t))) := by rfl

/-- First a-priori energy residual `R_e^{(1)}(t)` (`\eqref{eq:res-def-a}`). -/
noncomputable def aprioriEneRes1 (t : ℝ) : Fin N_E → ℝ :=
  (1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ) *ᵥ forceTv F (v t) (e t) (x t)

/-- Definitional unfolding of `aprioriEneRes1`. -/
theorem aprioriEneRes1_def (t : ℝ) :
    aprioriEneRes1 M_E F Φ_e v e x t =
      (1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ) *ᵥ
        forceTv F (v t) (e t) (x t) := by rfl

/-- Second a-priori energy residual `R_e^{(2)}(t)` (`\eqref{eq:res-def-a}`). -/
noncomputable def aprioriEneRes2 (t : ℝ) : Fin N_E → ℝ :=
  (M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ) *ᵥ (forceTv F (v t) (e t) (x t) -
    P₂ *ᵥ forceTv F (liftedField vOS Φ_v (vHat t)) (liftedField eOS Φ_e (eHat t))
      (liftedField xOS Φ_x (xHat t)))

/-- Definitional unfolding of `aprioriEneRes2`. -/
theorem aprioriEneRes2_def (t : ℝ) :
    aprioriEneRes2 M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₂ v e x vHat eHat xHat t =
      (M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ) *ᵥ (forceTv F (v t) (e t) (x t) -
        P₂ *ᵥ forceTv F (liftedField vOS Φ_v (vHat t)) (liftedField eOS Φ_e (eHat t))
          (liftedField xOS Φ_x (xHat t))) := by rfl

/-- First a-priori position residual `R_x^{(1)}(t)` (`\eqref{eq:res-def-a}`). -/
def aprioriPosRes1 (t : ℝ) : Fin N_V → ℝ := (1 - Φ_x * Φ_xᵀ) *ᵥ v t

/-- Definitional unfolding of `aprioriPosRes1`. -/
theorem aprioriPosRes1_def (t : ℝ) :
    aprioriPosRes1 Φ_x v t = (1 - Φ_x * Φ_xᵀ) *ᵥ v t := by rfl

/-- Second a-priori position residual `R_x^{(2)}(t)` (`\eqref{eq:res-def-a}`). -/
def aprioriPosRes2 (t : ℝ) : Fin N_V → ℝ :=
  (Φ_x * Φ_xᵀ) *ᵥ (v t - liftedField vOS Φ_v (vHat t))

/-- Definitional unfolding of `aprioriPosRes2`. -/
theorem aprioriPosRes2_def (t : ℝ) :
    aprioriPosRes2 vOS Φ_v Φ_x v vHat t =
      (Φ_x * Φ_xᵀ) *ᵥ (v t - liftedField vOS Φ_v (vHat t)) := by rfl

end Residuals

private theorem continuousOn_aprioriRes2
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂)
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
    (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ) (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ)
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ} {s : Set ℝ}
    (hFOM : IsSemidiscreteFOMSol M_V M_E F v e x s)
    (hROM : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat s) :
    ContinuousOn (aprioriVelRes2 M_V F vOS eOS xOS Φ_v Φ_e Φ_x P₁ v e x vHat eHat xHat) s ∧
      ContinuousOn (aprioriEneRes2 M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₂ v e x vHat eHat xHat) s ∧
      ContinuousOn (aprioriPosRes2 vOS Φ_v Φ_x v vHat) s := by
  obtain ⟨hv, he, hx, hvL, heL, hxL⟩ := continuousOn_fom_rom_states hFOM hROM
  have hw := hv.prodMk (he.prodMk hx)
  have hwL := hvL.prodMk (heL.prodMk hxL)
  refine ⟨?_, ?_, ?_⟩
  · have h := (continuous_mulVec_local (-(M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ)))
      |>.comp_continuousOn ((hLip.continuous_forceOne.comp_continuousOn hw).sub
        ((continuous_mulVec_local P₁).comp_continuousOn
          (hLip.continuous_forceOne.comp_continuousOn hwL)))
    rwa [show aprioriVelRes2 M_V F vOS eOS xOS Φ_v Φ_e Φ_x P₁ v e x vHat eHat xHat = _ from
      funext fun t ↦ aprioriVelRes2_def M_V F vOS eOS xOS Φ_v Φ_e Φ_x P₁ v e x vHat eHat xHat t]
  · have h := (continuous_mulVec_local (M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ))
      |>.comp_continuousOn ((hLip.continuous_forceTv.comp_continuousOn hw).sub
        ((continuous_mulVec_local P₂).comp_continuousOn
          (hLip.continuous_forceTv.comp_continuousOn hwL)))
    rwa [show aprioriEneRes2 M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₂ v e x vHat eHat xHat = _ from
      funext fun t ↦ aprioriEneRes2_def M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₂ v e x vHat eHat xHat t]
  · have h := (continuous_mulVec_local (Φ_x * Φ_xᵀ)).comp_continuousOn (hv.sub hvL)
    rwa [show aprioriPosRes2 vOS Φ_v Φ_x v vHat = _ from
      funext fun t ↦ aprioriPosRes2_def vOS Φ_v Φ_x v vHat t]

/-- Error ODE (`\eqref{eq:error-eq}`) for the a-priori residual splitting (`\eqref{eq:res-def-a}`)
along any FOM and ROM-HR solutions on `s ⊆ ℝ`. -/
theorem apriori_semidiscrete_error_ode
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {vOS : Fin N_V → ℝ} {eOS : Fin N_E → ℝ} {xOS : Fin N_V → ℝ}
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ} {s : Set ℝ}
    (hFOM : IsSemidiscreteFOMSol M_V M_E F v e x s)
    (hROM : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat s)
    {t : ℝ} (ht : t ∈ s) :
    HasDerivAt
        (fun τ ↦ M_V *ᵥ (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat τ).1)
        (aprioriVelRes1 M_V F Φ_v v e x t +
          aprioriVelRes2 M_V F vOS eOS xOS Φ_v Φ_e Φ_x P₁ v e x vHat eHat xHat t) t ∧
      HasDerivAt
        (fun τ ↦ M_E *ᵥ (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat τ).2.1)
        (aprioriEneRes1 M_E F Φ_e v e x t +
          aprioriEneRes2 M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₂ v e x vHat eHat xHat t) t ∧
      HasDerivAt
        (fun τ ↦ (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat τ).2.2)
        (aprioriPosRes1 Φ_x v t + aprioriPosRes2 vOS Φ_v Φ_x v vHat t) t := by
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
      funext fun τ ↦ by rw [contApproxError_fst, Matrix.mulVec_sub]]
    convert hvM.fun_sub hvR using 1
    simp only [aprioriVelRes1_def, aprioriVelRes2_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.neg_mulVec, Matrix.neg_mul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    abel
  · rw [show (fun τ ↦ M_E *ᵥ
        (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat τ).2.1) =
        fun τ ↦ M_E *ᵥ e τ - M_E *ᵥ liftedField eOS Φ_e (eHat τ) from
      funext fun τ ↦ by rw [contApproxError_snd_fst, Matrix.mulVec_sub]]
    convert heM.fun_sub heR using 1
    simp only [aprioriEneRes1_def, aprioriEneRes2_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    abel
  · rw [show (fun τ ↦
        (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat τ).2.2) =
        fun τ ↦ x τ - liftedField xOS Φ_x (xHat τ) from
      funext fun τ ↦ contApproxError_snd_snd _ _ _ _ _ _ _ _ _ _ _ _ τ]
    convert hxF.fun_sub hxR using 1
    simp only [aprioriPosRes1_def, aprioriPosRes2_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub]
    abel

/-- Integral error decomposition (`\eqref{eq:error-eq-int2a}`) on any closed interval `[t₀, tf]`. -/
theorem apriori_semidiscrete_error_int_decomp
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂)
    {vOS : Fin N_V → ℝ} {eOS : Fin N_E → ℝ} {xOS : Fin N_V → ℝ}
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ} {t₀ tf : ℝ}
    (hFOM : IsSemidiscreteFOMSol M_V M_E F v e x (Set.Icc t₀ tf))
    (hROM : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat (Set.Icc t₀ tf))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    M_V *ᵥ (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t).1 =
      M_V *ᵥ velProjError M_V vOS Φ_v (v t) -
        M_V *ᵥ velInitMismatch M_V vOS Φ_v (v t₀) (vHat t₀) +
        (∫ s in t₀..t,
          aprioriVelRes2 M_V F vOS eOS xOS Φ_v Φ_e Φ_x P₁ v e x vHat eHat xHat s) ∧
    M_E *ᵥ (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t).2.1 =
      M_E *ᵥ eneProjError M_E eOS Φ_e (e t) -
        M_E *ᵥ eneInitMismatch M_E eOS Φ_e (e t₀) (eHat t₀) +
        (∫ s in t₀..t,
          aprioriEneRes2 M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₂ v e x vHat eHat xHat s) ∧
    (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t).2.2 =
      posProjError xOS Φ_x (x t) - posInitMismatch xOS Φ_x (x t₀) (xHat t₀) +
        (∫ s in t₀..t, aprioriPosRes2 vOS Φ_v Φ_x v vHat s) := by
  have hsub : Set.Icc t₀ t ⊆ Set.Icc t₀ tf := Set.Icc_subset_Icc_right ht.2
  have hu : Set.uIcc t₀ t = Set.Icc t₀ t := Set.uIcc_of_le ht.1
  obtain ⟨hvC, heC, hxC, _, _, _⟩ := continuousOn_fom_rom_states hFOM hROM
  have hwC := hvC.prodMk (heC.prodMk hxC)
  have hf1C : ContinuousOn (fun s ↦ forceOne F (v s) (e s) (x s)) (Set.Icc t₀ tf) :=
    hLip.continuous_forceOne.comp_continuousOn hwC
  have hf1NegC : ContinuousOn (fun s ↦ -(forceOne F (v s) (e s) (x s))) (Set.Icc t₀ tf) :=
    hf1C.neg
  have hf2C : ContinuousOn (fun s ↦ forceTv F (v s) (e s) (x s)) (Set.Icc t₀ tf) :=
    hLip.continuous_forceTv.comp_continuousOn hwC
  obtain ⟨hvr2C, her2C, hxr2C⟩ :=
    continuousOn_aprioriRes2 hLip vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ hFOM hROM
  have hvr1C : ContinuousOn (aprioriVelRes1 M_V F Φ_v v e x) (Set.Icc t₀ tf) := by
    rw [show aprioriVelRes1 M_V F Φ_v v e x = fun s ↦
        -(1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ) *ᵥ
          forceOne F (v s) (e s) (x s) from
      funext fun s ↦ by rw [aprioriVelRes1_def, Matrix.neg_mulVec]]
    exact (continuous_mulVec_local _).comp_continuousOn hf1C
  have her1C : ContinuousOn (aprioriEneRes1 M_E F Φ_e v e x) (Set.Icc t₀ tf) := by
    rw [show aprioriEneRes1 M_E F Φ_e v e x = fun s ↦
        (1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ) *ᵥ
          forceTv F (v s) (e s) (x s) from
      funext fun s ↦ aprioriEneRes1_def M_E F Φ_e v e x s]
    exact (continuous_mulVec_local _).comp_continuousOn hf2C
  have hxr1C : ContinuousOn (aprioriPosRes1 Φ_x v) (Set.Icc t₀ tf) := by
    rw [show aprioriPosRes1 Φ_x v = fun s ↦ (1 - Φ_x * Φ_xᵀ) *ᵥ v s from
      funext fun s ↦ aprioriPosRes1_def Φ_x v s]
    exact (continuous_mulVec_local _).comp_continuousOn hvC
  have hvInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ (apriori_semidiscrete_error_ode hMV hME hFOM hROM (hsub (hu ▸ hs))).1)
    ((hvr1C.add hvr2C).mono (hu ▸ hsub)).intervalIntegrable
  have heInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ (apriori_semidiscrete_error_ode hMV hME hFOM hROM (hsub (hu ▸ hs))).2.1)
    ((her1C.add her2C).mono (hu ▸ hsub)).intervalIntegrable
  have hxInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ (apriori_semidiscrete_error_ode hMV hME hFOM hROM (hsub (hu ▸ hs))).2.2)
    ((hxr1C.add hxr2C).mono (hu ▸ hsub)).intervalIntegrable
  rw [isSemidiscreteFOMSol_iff] at hFOM
  have hvFomInt : ∫ s in t₀..t, -(forceOne F (v s) (e s) (x s)) = M_V *ᵥ v t - M_V *ᵥ v t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ M_V *ᵥ v s) (f' := fun s ↦ -(forceOne F (v s) (e s) (x s)))
      (fun s hs ↦ by
        have hd := hasDerivAt_mulVec_local M_V (hFOM s (hsub (hu ▸ hs))).1
        rwa [Matrix.mulVec_neg, mulVec_inv_mulVec_posDef hMV] at hd)
      (hf1NegC.mono (hu ▸ hsub)).intervalIntegrable
  have heFomInt : ∫ s in t₀..t, forceTv F (v s) (e s) (x s) = M_E *ᵥ e t - M_E *ᵥ e t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s ↦ M_E *ᵥ e s) (f' := fun s ↦ forceTv F (v s) (e s) (x s))
      (fun s hs ↦ by
        have hd := hasDerivAt_mulVec_local M_E (hFOM s (hsub (hu ▸ hs))).2.1
        rwa [mulVec_inv_mulVec_posDef hME] at hd)
      (hf2C.mono (hu ▸ hsub)).intervalIntegrable
  have hxFomInt : ∫ s in t₀..t, v s = x t - x t₀ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := x) (f' := v)
      (fun s hs ↦ (hFOM s (hsub (hu ▸ hs))).2.2) (hvC.mono (hu ▸ hsub)).intervalIntegrable
  have hvr1Int : ∫ s in t₀..t, aprioriVelRes1 M_V F Φ_v v e x s =
      (1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ) *ᵥ (M_V *ᵥ v t - M_V *ᵥ v t₀) := by
    simp_rw [aprioriVelRes1_def, ← Matrix.mulVec_neg]
    rw [← mulVec_intervalIntegral _ (hf1NegC.mono (hu ▸ hsub)).intervalIntegrable, hvFomInt]
  have her1Int : ∫ s in t₀..t, aprioriEneRes1 M_E F Φ_e v e x s =
      (1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ) *ᵥ (M_E *ᵥ e t - M_E *ᵥ e t₀) := by
    simp_rw [aprioriEneRes1_def]
    rw [← mulVec_intervalIntegral _ (hf2C.mono (hu ▸ hsub)).intervalIntegrable, heFomInt]
  have hxr1Int : ∫ s in t₀..t, aprioriPosRes1 Φ_x v s = (1 - Φ_x * Φ_xᵀ) *ᵥ (x t - x t₀) := by
    simp_rw [aprioriPosRes1_def]
    rw [← mulVec_intervalIntegral _ (hvC.mono (hu ▸ hsub)).intervalIntegrable, hxFomInt]
  rw [intervalIntegral.integral_add (hvr1C.mono (hu ▸ hsub)).intervalIntegrable
      (hvr2C.mono (hu ▸ hsub)).intervalIntegrable, hvr1Int] at hvInt
  rw [intervalIntegral.integral_add (her1C.mono (hu ▸ hsub)).intervalIntegrable
      (her2C.mono (hu ▸ hsub)).intervalIntegrable, her1Int] at heInt
  rw [intervalIntegral.integral_add (hxr1C.mono (hu ▸ hsub)).intervalIntegrable
      (hxr2C.mono (hu ▸ hsub)).intervalIntegrable, hxr1Int] at hxInt
  refine ⟨?_, ?_, ?_⟩
  · have hcomm : M_V *ᵥ (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t).1 =
        (M_V *ᵥ (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t₀).1 +
          (1 - M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ) *ᵥ
            (M_V *ᵥ (v t - vOS) - M_V *ᵥ (v t₀ - vOS))) +
          (∫ s in t₀..t,
            aprioriVelRes2 M_V F vOS eOS xOS Φ_v Φ_e Φ_x P₁ v e x vHat eHat xHat s) := by
      have hd : M_V *ᵥ v t - M_V *ᵥ v t₀ = M_V *ᵥ (v t - vOS) - M_V *ᵥ (v t₀ - vOS) := by
        simp only [Matrix.mulVec_sub]; abel
      rw [← hd, eq_add_of_sub_eq hvInt.symm]
      abel
    rw [hcomm]
    simp only [contApproxError_fst, liftedField_def, velProjError_def, galOrthProj_def,
      velInitMismatch_def, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    abel
  · have hcomm : M_E *ᵥ (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t).2.1 =
        (M_E *ᵥ (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t₀).2.1 +
          (1 - M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ) *ᵥ
            (M_E *ᵥ (e t - eOS) - M_E *ᵥ (e t₀ - eOS))) +
          (∫ s in t₀..t,
            aprioriEneRes2 M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₂ v e x vHat eHat xHat s) := by
      have hd : M_E *ᵥ e t - M_E *ᵥ e t₀ = M_E *ᵥ (e t - eOS) - M_E *ᵥ (e t₀ - eOS) := by
        simp only [Matrix.mulVec_sub]; abel
      rw [← hd, eq_add_of_sub_eq heInt.symm]
      abel
    rw [hcomm]
    simp only [contApproxError_snd_fst, liftedField_def, eneProjError_def, galOrthProj_def,
      eneInitMismatch_def, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    abel
  · have hcomm : (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t).2.2 =
        ((contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t₀).2.2 +
          (1 - Φ_x * Φ_xᵀ) *ᵥ ((x t - xOS) - (x t₀ - xOS))) +
          (∫ s in t₀..t, aprioriPosRes2 vOS Φ_v Φ_x v vHat s) := by
      have hd : x t - x t₀ = (x t - xOS) - (x t₀ - xOS) := by abel
      rw [← hd, eq_add_of_sub_eq hxInt.symm]
      abel
    rw [hcomm]
    simp only [contApproxError_snd_snd, liftedField_def, posProjError_def, posInitMismatch_def,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    abel

/-- Componentwise integral inequalities (`\eqref{eq:error-eq-int4a}`) for the a-priori
approximation error on `[t₀, tf]`. -/
theorem apriori_semidiscrete_error_component_le
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂)
    {vOS : Fin N_V → ℝ} {eOS : Fin N_E → ℝ} {xOS : Fin N_V → ℝ}
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    (hΦv : Function.Injective Φ_v.mulVec) (hΦe : Function.Injective Φ_e.mulVec)
    (hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x)
    {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ} {t₀ tf : ℝ}
    (hFOM : IsSemidiscreteFOMSol M_V M_E F v e x (Set.Icc t₀ tf))
    (hROM : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat (Set.Icc t₀ tf))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    let ε := contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat
    Matrix.qNorm M_V (ε t).1 ≤
      Matrix.qNorm M_V (velInitMismatch M_V vOS Φ_v (v t₀) (vHat t₀)) +
        Matrix.qNorm M_V (velProjError M_V vOS Φ_v (v t)) +
        ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
          ((∫ s in t₀..t, Matrix.qNorm 1 ((1 - P₁) *ᵥ forceOne F (v s) (e s) (x s))) +
            ‖P₁‖ * K₁ * (∫ s in t₀..t, fullNorm M_V M_E (ε s))) ∧
    Matrix.qNorm M_E (ε t).2.1 ≤
      Matrix.qNorm M_E (eneInitMismatch M_E eOS Φ_e (e t₀) (eHat t₀)) +
        Matrix.qNorm M_E (eneProjError M_E eOS Φ_e (e t)) +
        ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
          ((∫ s in t₀..t, Matrix.qNorm 1 ((1 - P₂) *ᵥ forceTv F (v s) (e s) (x s))) +
            ‖P₂‖ * K₂ * (∫ s in t₀..t, fullNorm M_V M_E (ε s))) ∧
    Matrix.qNorm 1 (ε t).2.2 ≤
      Matrix.qNorm 1 (posInitMismatch xOS Φ_x (x t₀) (xHat t₀)) +
        Matrix.qNorm 1 (posProjError xOS Φ_x (x t)) +
        ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * (∫ s in t₀..t, fullNorm M_V M_E (ε s)) := by
  have hsub : Set.uIcc t₀ t ⊆ Set.Icc t₀ tf :=
    (Set.uIcc_of_le ht.1).symm ▸ Set.Icc_subset_Icc_right ht.2
  obtain ⟨hvC, heC, hxC, _, _, _⟩ := continuousOn_fom_rom_states hFOM hROM
  have hwC := hvC.prodMk (heC.prodMk hxC)
  have hfnC := continuousOn_fullNorm_contApproxError hFOM hROM
  have hr1C : ContinuousOn (fun s ↦ Matrix.qNorm 1 ((1 - P₁) *ᵥ forceOne F (v s) (e s) (x s)))
      (Set.Icc t₀ tf) := (continuous_qNorm_fin 1).comp_continuousOn
    ((continuous_mulVec_local (1 - P₁)).comp_continuousOn
      (hLip.continuous_forceOne.comp_continuousOn hwC))
  have hr2C : ContinuousOn (fun s ↦ Matrix.qNorm 1 ((1 - P₂) *ᵥ forceTv F (v s) (e s) (x s)))
      (Set.Icc t₀ tf) := (continuous_qNorm_fin 1).comp_continuousOn
    ((continuous_mulVec_local (1 - P₂)).comp_continuousOn
      (hLip.continuous_forceTv.comp_continuousOn hwC))
  obtain ⟨hvr2C, her2C, hxr2C⟩ :=
    continuousOn_aprioriRes2 hLip vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ hFOM hROM
  obtain ⟨hvDec, heDec, hxDec⟩ :=
    apriori_semidiscrete_error_int_decomp hMV hME hLip hFOM hROM ht
  have hvComp := qNorm_inv_add_sub_integral_le hMV ht.1 (hvr2C.mono hsub) hvDec
  have heComp := qNorm_inv_add_sub_integral_le hME ht.1 (her2C.mono hsub) heDec
  have hxComp : Matrix.qNorm 1
      (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t).2.2 ≤
      Matrix.qNorm 1 (posInitMismatch xOS Φ_x (x t₀) (xHat t₀)) +
        Matrix.qNorm 1 (posProjError xOS Φ_x (x t)) +
        (∫ s in t₀..t, Matrix.qNorm 1 (aprioriPosRes2 vOS Φ_v Φ_x v vHat s)) := by
    have h1 := (Matrix.PosDef.one (n := Fin N_V) (R := ℝ)).posSemidef
    rw [hxDec]
    have htri1 := Matrix.qNorm_add_le h1 (posProjError xOS Φ_x (x t) -
      posInitMismatch xOS Φ_x (x t₀) (xHat t₀))
      (∫ s in t₀..t, aprioriPosRes2 vOS Φ_v Φ_x v vHat s)
    have htri2 := Matrix.qNorm_sub_le h1 (posProjError xOS Φ_x (x t))
      (posInitMismatch xOS Φ_x (x t₀) (xHat t₀))
    have hint := qNorm_one_intervalIntegral_le ht.1 (hxr2C.mono hsub).intervalIntegrable
    linarith
  have hvPt : ∀ s, Matrix.qNorm 1 ((choleskyOuterLower hMV)⁻¹ *ᵥ
      aprioriVelRes2 M_V F vOS eOS xOS Φ_v Φ_e Φ_x P₁ v e x vHat eHat xHat s) ≤
      ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
        (Matrix.qNorm 1 ((1 - P₁) *ᵥ forceOne F (v s) (e s) (x s)) +
          ‖P₁‖ * K₁ * fullNorm M_V M_E
            (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s)) := by
    intro s
    set y := forceOne F (v s) (e s) (x s) - P₁ *ᵥ forceOne F (liftedField vOS Φ_v (vHat s))
      (liftedField eOS Φ_e (eHat s)) (liftedField xOS Φ_x (xHat s))
    have h1 : Matrix.qNorm 1 ((choleskyOuterLower hMV)⁻¹ *ᵥ
        aprioriVelRes2 M_V F vOS eOS xOS Φ_v Φ_e Φ_x P₁ v e x vHat eHat xHat s) ≤
        ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * Matrix.qNorm 1 y := by
      have hfac : (choleskyOuterLower hMV)⁻¹ *ᵥ
          ((M_V * Φ_v * (galReducedMass M_V Φ_v)⁻¹ * Φ_vᵀ) *ᵥ y) =
          choleskyGalerkinProj hMV Φ_v *ᵥ ((choleskyOuterLower hMV)⁻¹ *ᵥ y) := by
        rw [← choleskyOuterLower_inv_mulVec_galerkinForce hMV Φ_v y]
        simp only [galReducedMass_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [aprioriVelRes2_def, Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.qNorm_neg, hfac]
      exact (qNorm_one_mulVec_le_l2OpNorm _ _).trans ((mul_le_mul_of_nonneg_right
        (l2_opNorm_choleskyGalerkinProj_le_one hMV hΦv) (Matrix.qNorm_nonneg 1 _)).trans
        (by rw [one_mul]; exact qNorm_one_inv_choleskyOuterLower_le hMV y))
    have hy : Matrix.qNorm 1 y ≤ Matrix.qNorm 1 ((1 - P₁) *ᵥ forceOne F (v s) (e s) (x s)) +
        ‖P₁‖ * K₁ * fullNorm M_V M_E
          (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s) := by
      have hy_sp : y = (1 - P₁) *ᵥ forceOne F (v s) (e s) (x s) +
          P₁ *ᵥ (forceOne F (v s) (e s) (x s) - forceOne F (liftedField vOS Φ_v (vHat s))
            (liftedField eOS Φ_e (eHat s)) (liftedField xOS Φ_x (xHat s))) := by
        simp only [y, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]; abel
      have htri := hy_sp ▸ Matrix.qNorm_add_le
        (Matrix.PosDef.one (n := Fin N_V) (R := ℝ)).posSemidef _ _
      have hP : Matrix.qNorm 1 (P₁ *ᵥ (forceOne F (v s) (e s) (x s) -
          forceOne F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
            (liftedField xOS Φ_x (xHat s)))) ≤ ‖P₁‖ * K₁ * fullNorm M_V M_E
            (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s) := by
        rw [mul_assoc]
        have hL := ((forceLipCondition_iff M_V M_E F K₁ K₂).mp hLip).2.2 (v s, e s, x s)
          (liftedField vOS Φ_v (vHat s), liftedField eOS Φ_e (eHat s),
            liftedField xOS Φ_x (xHat s))
        exact (qNorm_one_mulVec_le_l2OpNorm P₁ _).trans (mul_le_mul_of_nonneg_left (by
          simpa only [contApproxError_eq_sub_liftedState, liftedState_def] using hL.1)
          (norm_nonneg P₁))
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have hePt : ∀ s, Matrix.qNorm 1 ((choleskyOuterLower hME)⁻¹ *ᵥ
      aprioriEneRes2 M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₂ v e x vHat eHat xHat s) ≤
      ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
        (Matrix.qNorm 1 ((1 - P₂) *ᵥ forceTv F (v s) (e s) (x s)) +
          ‖P₂‖ * K₂ * fullNorm M_V M_E
            (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s)) := by
    intro s
    set y := forceTv F (v s) (e s) (x s) - P₂ *ᵥ forceTv F (liftedField vOS Φ_v (vHat s))
      (liftedField eOS Φ_e (eHat s)) (liftedField xOS Φ_x (xHat s))
    have h1 : Matrix.qNorm 1 ((choleskyOuterLower hME)⁻¹ *ᵥ
        aprioriEneRes2 M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₂ v e x vHat eHat xHat s) ≤
        ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ * Matrix.qNorm 1 y := by
      have hfac : (choleskyOuterLower hME)⁻¹ *ᵥ
          ((M_E * Φ_e * (galReducedMass M_E Φ_e)⁻¹ * Φ_eᵀ) *ᵥ y) =
          choleskyGalerkinProj hME Φ_e *ᵥ ((choleskyOuterLower hME)⁻¹ *ᵥ y) := by
        rw [← choleskyOuterLower_inv_mulVec_galerkinForce hME Φ_e y]
        simp only [galReducedMass_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [aprioriEneRes2_def, hfac]
      exact (qNorm_one_mulVec_le_l2OpNorm _ _).trans ((mul_le_mul_of_nonneg_right
        (l2_opNorm_choleskyGalerkinProj_le_one hME hΦe) (Matrix.qNorm_nonneg 1 _)).trans
        (by rw [one_mul]; exact qNorm_one_inv_choleskyOuterLower_le hME y))
    have hy : Matrix.qNorm 1 y ≤ Matrix.qNorm 1 ((1 - P₂) *ᵥ forceTv F (v s) (e s) (x s)) +
        ‖P₂‖ * K₂ * fullNorm M_V M_E
          (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s) := by
      have hy_sp : y = (1 - P₂) *ᵥ forceTv F (v s) (e s) (x s) +
          P₂ *ᵥ (forceTv F (v s) (e s) (x s) - forceTv F (liftedField vOS Φ_v (vHat s))
            (liftedField eOS Φ_e (eHat s)) (liftedField xOS Φ_x (xHat s))) := by
        simp only [y, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]; abel
      have htri := hy_sp ▸ Matrix.qNorm_add_le
        (Matrix.PosDef.one (n := Fin N_E) (R := ℝ)).posSemidef _ _
      have hP : Matrix.qNorm 1 (P₂ *ᵥ (forceTv F (v s) (e s) (x s) -
          forceTv F (liftedField vOS Φ_v (vHat s)) (liftedField eOS Φ_e (eHat s))
            (liftedField xOS Φ_x (xHat s)))) ≤ ‖P₂‖ * K₂ * fullNorm M_V M_E
            (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s) := by
        rw [mul_assoc]
        have hL := ((forceLipCondition_iff M_V M_E F K₁ K₂).mp hLip).2.2 (v s, e s, x s)
          (liftedField vOS Φ_v (vHat s), liftedField eOS Φ_e (eHat s),
            liftedField xOS Φ_x (xHat s))
        exact (qNorm_one_mulVec_le_l2OpNorm P₂ _).trans (mul_le_mul_of_nonneg_left (by
          simpa only [contApproxError_eq_sub_liftedState, liftedState_def] using hL.2)
          (norm_nonneg P₂))
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have hvIntLe := intervalIntegral_mono_mul_add ht.1
    ((continuous_qNorm_fin 1).comp_continuousOn
      ((continuous_mulVec_local (choleskyOuterLower hMV)⁻¹).comp_continuousOn (hvr2C.mono hsub)))
    (hr1C.mono hsub) (hfnC.mono hsub) fun s _ ↦ hvPt s
  have heIntLe := intervalIntegral_mono_mul_add ht.1
    ((continuous_qNorm_fin 1).comp_continuousOn
      ((continuous_mulVec_local (choleskyOuterLower hME)⁻¹).comp_continuousOn (her2C.mono hsub)))
    (hr2C.mono hsub) (hfnC.mono hsub) fun s _ ↦ hePt s
  have hxIntLe : ∫ s in t₀..t, Matrix.qNorm 1 (aprioriPosRes2 vOS Φ_v Φ_x v vHat s) ≤
      ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
        (∫ s in t₀..t, fullNorm M_V M_E
          (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s)) := by
    refine (intervalIntegral.integral_mono_on ht.1
      ((continuous_qNorm_fin 1).comp_continuousOn (hxr2C.mono hsub)).intervalIntegrable
      (continuousOn_const.mul (hfnC.mono hsub)).intervalIntegrable fun s _ ↦ ?_).trans_eq
      (intervalIntegral.integral_const_mul _ _)
    dsimp only [Function.comp_apply, Pi.mul_apply]
    rw [aprioriPosRes2_def]
    have hfst : Matrix.qNorm M_V (v s - liftedField vOS Φ_v (vHat s)) ≤
        fullNorm M_V M_E
          (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s) := by
      simpa only [contApproxError_fst] using
        qNorm_fst_le_fullNorm hMV.posSemidef hME.posSemidef
          (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s)
    exact (qNorm_one_mulVec_le_l2OpNorm _ _).trans ((mul_le_mul_of_nonneg_right
      (l2_opNorm_qOrthProj_one_le_one hΦx) (Matrix.qNorm_nonneg 1 _)).trans (by
        rw [one_mul]
        exact (qNorm_one_le_rpow_neg_half_mul_qNorm hMV _).trans
          (mul_le_mul_of_nonneg_left hfst (norm_nonneg _))))
  exact ⟨hvComp.trans (add_le_add_right hvIntLe _),
    heComp.trans (add_le_add_right heIntLe
      (M_E.qNorm (eneInitMismatch M_E eOS Φ_e (e t₀) (eHat t₀)) +
        M_E.qNorm (eneProjError M_E eOS Φ_e (e t)))),
    hxComp.trans (add_le_add_right hxIntLe _)⟩

/-- Grönwall-ready integral inequality (`\eqref{eq:error-eq-int5a}`) on `[t₀, tf]`. -/
theorem apriori_semidiscrete_error_gronwall_step
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂)
    {vOS : Fin N_V → ℝ} {eOS : Fin N_E → ℝ} {xOS : Fin N_V → ℝ}
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    (hΦv : Function.Injective Φ_v.mulVec) (hΦe : Function.Injective Φ_e.mulVec)
    (hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x)
    {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ} {t₀ tf : ℝ}
    (hFOM : IsSemidiscreteFOMSol M_V M_E F v e x (Set.Icc t₀ tf))
    (hROM : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat (Set.Icc t₀ tf))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t) ≤
      Real.sqrt 3 *
        (fullNorm M_V M_E
            (initMismatch M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v t₀) (e t₀) (x t₀)
              (vHat t₀) (eHat t₀) (xHat t₀)) +
          sSup ((fun s ↦ fullNorm M_V M_E
            (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v s) (e s) (x s))) '' Set.Icc t₀ t) +
          ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
            (∫ s in t₀..t, Matrix.qNorm 1 ((1 - P₁) *ᵥ forceOne F (v s) (e s) (x s))) +
          ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
            (∫ s in t₀..t, Matrix.qNorm 1 ((1 - P₂) *ᵥ forceTv F (v s) (e s) (x s))) +
          aprioriErrorConst M_V M_E P₁ P₂ K₁ K₂ *
            (∫ s in t₀..t, fullNorm M_V M_E
              (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s))) := by
  obtain ⟨hvC, heC, hxC, _, _, _⟩ := continuousOn_fom_rom_states hFOM hROM
  have hθC : ContinuousOn
      (fun s ↦ fullNorm M_V M_E (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v s) (e s) (x s)))
      (Set.Icc t₀ t) :=
    (continuousOn_fullNorm_projError vOS eOS xOS Φ_v Φ_e Φ_x hvC heC hxC).mono
      (Set.Icc_subset_Icc_right ht.2)
  have hθLe : fullNorm M_V M_E (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v t) (e t) (x t)) ≤
      sSup ((fun s ↦ fullNorm M_V M_E
        (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v s) (e s) (x s))) '' Set.Icc t₀ t) :=
    le_csSup (isCompact_Icc.image_of_continuousOn hθC).bddAbove ⟨t, ⟨ht.1, le_rfl⟩, rfl⟩
  obtain ⟨hv, he, hx⟩ :=
    apriori_semidiscrete_error_component_le hMV hME hLip hΦv hΦe hΦx hFOM hROM ht
  set a := initMismatch M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v t₀) (e t₀) (x t₀)
    (vHat t₀) (eHat t₀) (xHat t₀)
  set b := projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v t) (e t) (x t)
  have hv' : Matrix.qNorm M_V
      (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t).1 ≤
      Matrix.qNorm M_V a.1 + Matrix.qNorm M_V b.1 +
        ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
          (∫ s in t₀..t, Matrix.qNorm 1 ((1 - P₁) *ᵥ forceOne F (v s) (e s) (x s))) +
        (‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * ‖P₁‖ * K₁) *
          (∫ s in t₀..t, fullNorm M_V M_E
            (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s)) := by
    simp only [a, b, initMismatch_fst, projError_fst]
    linarith [show ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
      ((∫ s in t₀..t, Matrix.qNorm 1 ((1 - P₁) *ᵥ forceOne F (v s) (e s) (x s))) +
        ‖P₁‖ * K₁ * (∫ s in t₀..t, fullNorm M_V M_E
          (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s))) =
      ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
        (∫ s in t₀..t, Matrix.qNorm 1 ((1 - P₁) *ᵥ forceOne F (v s) (e s) (x s))) +
        (‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * ‖P₁‖ * K₁) *
          (∫ s in t₀..t, fullNorm M_V M_E
            (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s)) by ring]
  have he' : Matrix.qNorm M_E
      (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t).2.1 ≤
      Matrix.qNorm M_E a.2.1 + Matrix.qNorm M_E b.2.1 +
        ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
          (∫ s in t₀..t, Matrix.qNorm 1 ((1 - P₂) *ᵥ forceTv F (v s) (e s) (x s))) +
        (‖Matrix.posSemidefRpow (-1 / 2) M_E‖ * ‖P₂‖ * K₂) *
          (∫ s in t₀..t, fullNorm M_V M_E
            (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s)) := by
    simp only [a, b, initMismatch_snd_fst, projError_snd_fst]
    linarith [show ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
      ((∫ s in t₀..t, Matrix.qNorm 1 ((1 - P₂) *ᵥ forceTv F (v s) (e s) (x s))) +
        ‖P₂‖ * K₂ * (∫ s in t₀..t, fullNorm M_V M_E
          (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s))) =
      ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
        (∫ s in t₀..t, Matrix.qNorm 1 ((1 - P₂) *ᵥ forceTv F (v s) (e s) (x s))) +
        (‖Matrix.posSemidefRpow (-1 / 2) M_E‖ * ‖P₂‖ * K₂) *
          (∫ s in t₀..t, fullNorm M_V M_E
            (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s)) by ring]
  have hx' : Matrix.qNorm (1 : Matrix (Fin N_V) (Fin N_V) ℝ)
      (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t).2.2 ≤
      Matrix.qNorm (1 : Matrix (Fin N_V) (Fin N_V) ℝ) a.2.2 +
        Matrix.qNorm (1 : Matrix (Fin N_V) (Fin N_V) ℝ) b.2.2 + 0 +
        ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
          (∫ s in t₀..t, fullNorm M_V M_E
            (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s)) := by
    simp only [a, b, initMismatch_snd_snd, projError_snd_snd]
    linarith
  have hS := fullNorm_le_sqrt_three_of_comp_bounds hMV hME
    (mul_nonneg (norm_nonneg _)
      (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦
        Matrix.qNorm_nonneg (1 : Matrix (Fin N_V) (Fin N_V) ℝ) _))
    (mul_nonneg (norm_nonneg _)
      (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦
        Matrix.qNorm_nonneg (1 : Matrix (Fin N_E) (Fin N_E) ℝ) _))
    le_rfl (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ fullNorm_nonneg M_V M_E _)
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hv' he' hx'
  rw [← aprioriErrorConst_def] at hS
  calc fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t)
      ≤ Real.sqrt 3 * (fullNorm M_V M_E a + fullNorm M_V M_E b +
        ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
          (∫ s in t₀..t, Matrix.qNorm 1 ((1 - P₁) *ᵥ forceOne F (v s) (e s) (x s))) +
        ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
          (∫ s in t₀..t, Matrix.qNorm 1 ((1 - P₂) *ᵥ forceTv F (v s) (e s) (x s))) + 0 +
        aprioriErrorConst M_V M_E P₁ P₂ K₁ K₂ * (∫ s in t₀..t, fullNorm M_V M_E
          (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat s))) := hS
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg 3)

/-- Shifted-interval explicit a-priori semidiscrete error bound on `[t₀, tf]`. -/
theorem apriori_semidiscrete_error_bound_shifted
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂)
    {vOS : Fin N_V → ℝ} {eOS : Fin N_E → ℝ} {xOS : Fin N_V → ℝ}
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    (hΦv : Function.Injective Φ_v.mulVec) (hΦe : Function.Injective Φ_e.mulVec)
    (hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x)
    {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ} {t₀ tf : ℝ}
    (hFOM : IsSemidiscreteFOMSol M_V M_E F v e x (Set.Icc t₀ tf))
    (hROM : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat (Set.Icc t₀ tf))
    {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    let ε := contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat
    fullNorm M_V M_E (ε t) ≤
      Real.sqrt 3 *
        Real.exp (Real.sqrt 3 * aprioriErrorConst M_V M_E P₁ P₂ K₁ K₂ * (t - t₀)) *
        (fullNorm M_V M_E
            (initMismatch M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v t₀) (e t₀) (x t₀)
              (vHat t₀) (eHat t₀) (xHat t₀)) +
          sSup ((fun s ↦ fullNorm M_V M_E
            (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v s) (e s) (x s))) '' Set.Icc t₀ t) +
          ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
            (∫ s in t₀..t, Matrix.qNorm 1 ((1 - P₁) *ᵥ forceOne F (v s) (e s) (x s))) +
          ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
            (∫ s in t₀..t, Matrix.qNorm 1 ((1 - P₂) *ᵥ forceTv F (v s) (e s) (x s)))) := by
  obtain ⟨hvC, heC, hxC, _, _, _⟩ := continuousOn_fom_rom_states hFOM hROM
  have hwC := hvC.prodMk (heC.prodMk hxC)
  have hfnC := continuousOn_fullNorm_contApproxError hFOM hROM
  have hr1C : ContinuousOn (fun s ↦ Matrix.qNorm 1 ((1 - P₁) *ᵥ forceOne F (v s) (e s) (x s)))
      (Set.Icc t₀ tf) := (continuous_qNorm_fin 1).comp_continuousOn
    ((continuous_mulVec_local (1 - P₁)).comp_continuousOn
      (hLip.continuous_forceOne.comp_continuousOn hwC))
  have hr2C : ContinuousOn (fun s ↦ Matrix.qNorm 1 ((1 - P₂) *ᵥ forceTv F (v s) (e s) (x s)))
      (Set.Icc t₀ tf) := (continuous_qNorm_fin 1).comp_continuousOn
    ((continuous_mulVec_local (1 - P₂)).comp_continuousOn
      (hLip.continuous_forceTv.comp_continuousOn hwC))
  have hθC := continuousOn_fullNorm_projError (M_V := M_V) (M_E := M_E)
    vOS eOS xOS Φ_v Φ_e Φ_x hvC heC hxC
  have hBddT : BddAbove ((fun s ↦ fullNorm M_V M_E
      (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v s) (e s) (x s))) '' Set.Icc t₀ t) :=
    (isCompact_Icc.image_of_continuousOn (hθC.mono (Set.Icc_subset_Icc_right ht.2))).bddAbove
  let B : ℝ → ℝ := fun τ ↦
    fullNorm M_V M_E
      (initMismatch M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v t₀) (e t₀) (x t₀)
        (vHat t₀) (eHat t₀) (xHat t₀)) +
    sSup ((fun s ↦ fullNorm M_V M_E
      (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v s) (e s) (x s))) '' Set.Icc t₀ τ) +
    ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
      (∫ s in t₀..τ, Matrix.qNorm 1 ((1 - P₁) *ᵥ forceOne F (v s) (e s) (x s))) +
    ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
      (∫ s in t₀..τ, Matrix.qNorm 1 ((1 - P₂) *ᵥ forceTv F (v s) (e s) (x s)))
  have hB_mono : ∀ τ ∈ Set.Icc t₀ t, B τ ≤ B t := fun τ hτ ↦ by
    have hsup : sSup ((fun s ↦ fullNorm M_V M_E
        (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v s) (e s) (x s))) '' Set.Icc t₀ τ) ≤
        sSup ((fun s ↦ fullNorm M_V M_E
          (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v s) (e s) (x s))) '' Set.Icc t₀ t) :=
      csSup_le_csSup hBddT ⟨_, ⟨τ, ⟨hτ.1, le_rfl⟩, rfl⟩⟩
        (Set.image_mono (Set.Icc_subset_Icc_right hτ.2))
    have h1 := mul_le_mul_of_nonneg_left (integral_mono_Icc_nonneg hτ.1 hτ.2
      (fun _ ↦ Matrix.qNorm_nonneg 1 _) (hr1C.mono (Set.Icc_subset_Icc_right ht.2)))
      (norm_nonneg (Matrix.posSemidefRpow (-1 / 2) M_V))
    have h2 := mul_le_mul_of_nonneg_left (integral_mono_Icc_nonneg hτ.1 hτ.2
      (fun _ ↦ Matrix.qNorm_nonneg 1 _) (hr2C.mono (Set.Icc_subset_Icc_right ht.2)))
      (norm_nonneg (Matrix.posSemidefRpow (-1 / 2) M_E))
    exact add_le_add (add_le_add (add_le_add_right hsup _) h1) h2
  exact sqrt3_gronwall_bound_of_step (B := B) ht.1 (hfnC.mono (Set.Icc_subset_Icc_right ht.2))
    (aprioriErrorConst_nonneg M_V M_E P₁ P₂ K₁ K₂) hB_mono
    fun τ hτ ↦ apriori_semidiscrete_error_gronwall_step hMV hME hLip hΦv hΦe hΦx hFOM hROM
      ⟨hτ.1, hτ.2.trans ht.2⟩

/-- Explicit a-priori semidiscrete error bound (`\eqref{eq:error-eq-int6a}` corrected with
`\sqrt{3}` in the exponential rate) on `[0, tf]`. -/
theorem apriori_semidiscrete_error_bound_explicit
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂)
    {vOS : Fin N_V → ℝ} {eOS : Fin N_E → ℝ} {xOS : Fin N_V → ℝ}
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    (hΦv : Function.Injective Φ_v.mulVec) (hΦe : Function.Injective Φ_e.mulVec)
    (hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x)
    {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ} {tf : ℝ}
    (hFOM : IsSemidiscreteFOMSol M_V M_E F v e x (Set.Icc 0 tf))
    (hROM : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat (Set.Icc 0 tf))
    {t : ℝ} (ht : t ∈ Set.Icc 0 tf) :
    let ε := contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat
    fullNorm M_V M_E (ε t) ≤
      Real.sqrt 3 *
        Real.exp (Real.sqrt 3 * aprioriErrorConst M_V M_E P₁ P₂ K₁ K₂ * t) *
        (fullNorm M_V M_E
            (initMismatch M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v 0) (e 0) (x 0)
              (vHat 0) (eHat 0) (xHat 0)) +
          sSup ((fun s ↦ fullNorm M_V M_E
            (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v s) (e s) (x s))) '' Set.Icc 0 t) +
          ‖Matrix.posSemidefRpow (-1 / 2) M_V‖ *
            (∫ s in (0 : ℝ)..t, Matrix.qNorm 1 ((1 - P₁) *ᵥ forceOne F (v s) (e s) (x s))) +
          ‖Matrix.posSemidefRpow (-1 / 2) M_E‖ *
            (∫ s in (0 : ℝ)..t, Matrix.qNorm 1 ((1 - P₂) *ᵥ forceTv F (v s) (e s) (x s)))) := by
  simpa only [sub_zero] using
    apriori_semidiscrete_error_bound_shifted hMV hME hLip hΦv hΦe hΦx hFOM hROM ht

/-- **Theorem 5.1 (`\label{thm:apriori-semi}`, `\eqref{eq:apriori-semi}`)**: A-priori semidiscrete
approximation error bound on `[0, tf]`, with generic constant `C > 0` depending only on
`M_V, M_E, P₁, P₂, K₁, K₂` (independent of `t`, `tf`, and the solutions). -/
theorem apriori_semidiscrete_error_bound
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂)
    {vOS : Fin N_V → ℝ} {eOS : Fin N_E → ℝ} {xOS : Fin N_V → ℝ}
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    (hΦv : Function.Injective Φ_v.mulVec) (hΦe : Function.Injective Φ_e.mulVec)
    (hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x)
    {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ} {tf : ℝ}
    (hFOM : IsSemidiscreteFOMSol M_V M_E F v e x (Set.Icc 0 tf))
    (hROM : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂
      vHat eHat xHat (Set.Icc 0 tf)) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 tf,
      let ε := contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat
      fullNorm M_V M_E (ε t) ≤
        C * Real.exp (C * t) *
          (fullNorm M_V M_E
              (initMismatch M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v 0) (e 0) (x 0)
                (vHat 0) (eHat 0) (xHat 0)) +
            sSup ((fun s ↦ fullNorm M_V M_E
              (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v s) (e s) (x s))) '' Set.Icc 0 t) +
            (∫ s in (0 : ℝ)..t,
              (Matrix.qNorm 1 ((1 - P₁) *ᵥ forceOne F (v s) (e s) (x s)) +
                Matrix.qNorm 1 ((1 - P₂) *ᵥ forceTv F (v s) (e s) (x s))))) := by
  let wV := ‖Matrix.posSemidefRpow (-1 / 2) M_V‖
  let wE := ‖Matrix.posSemidefRpow (-1 / 2) M_E‖
  let C₁ := aprioriErrorConst M_V M_E P₁ P₂ K₁ K₂
  refine ⟨max (Real.sqrt 3 * max 1 (max wV (max wE 0))) (max (Real.sqrt 3 * C₁) 1),
    lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _)), fun t ht ↦ ?_⟩
  obtain ⟨hvC, heC, hxC, _, _, _⟩ := continuousOn_fom_rom_states hFOM hROM
  have hwC := hvC.prodMk (heC.prodMk hxC)
  have hsub : Set.uIcc 0 t ⊆ Set.Icc 0 tf :=
    (Set.uIcc_of_le ht.1).symm ▸ Set.Icc_subset_Icc_right ht.2
  have hadd : ∫ s in (0 : ℝ)..t,
      (Matrix.qNorm 1 ((1 - P₁) *ᵥ forceOne F (v s) (e s) (x s)) +
        Matrix.qNorm 1 ((1 - P₂) *ᵥ forceTv F (v s) (e s) (x s))) =
      (∫ s in (0 : ℝ)..t, Matrix.qNorm 1 ((1 - P₁) *ᵥ forceOne F (v s) (e s) (x s))) +
        (∫ s in (0 : ℝ)..t, Matrix.qNorm 1 ((1 - P₂) *ᵥ forceTv F (v s) (e s) (x s))) :=
    intervalIntegral.integral_add
      (((continuous_qNorm_fin 1).comp_continuousOn
        ((continuous_mulVec_local (1 - P₁)).comp_continuousOn
          (hLip.continuous_forceOne.comp_continuousOn hwC))).mono hsub).intervalIntegrable
      (((continuous_qNorm_fin 1).comp_continuousOn
        ((continuous_mulVec_local (1 - P₂)).comp_continuousOn
          (hLip.continuous_forceTv.comp_continuousOn hwC))).mono hsub).intervalIntegrable
  have hθC : ContinuousOn
      (fun s ↦ fullNorm M_V M_E (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v s) (e s) (x s)))
      (Set.Icc 0 t) :=
    (continuousOn_fullNorm_projError vOS eOS xOS Φ_v Φ_e Φ_x hvC heC hxC).mono
      (Set.Icc_subset_Icc_right ht.2)
  have hSθ_nn : 0 ≤ sSup ((fun s ↦ fullNorm M_V M_E
      (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v s) (e s) (x s))) '' Set.Icc 0 t) :=
    (fullNorm_nonneg M_V M_E _).trans
      (le_csSup (isCompact_Icc.image_of_continuousOn hθC).bddAbove ⟨0, ⟨le_rfl, ht.1⟩, rfl⟩)
  have hex := apriori_semidiscrete_error_bound_explicit hMV hME hLip hΦv hΦe hΦx hFOM hROM ht
  have hex' : fullNorm M_V M_E
      (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t) ≤
      Real.sqrt 3 * Real.exp (Real.sqrt 3 * C₁ * t) *
        ((fullNorm M_V M_E (initMismatch M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v 0) (e 0) (x 0)
            (vHat 0) (eHat 0) (xHat 0)) +
          sSup ((fun s ↦ fullNorm M_V M_E
            (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v s) (e s) (x s))) '' Set.Icc 0 t)) +
          wV * (∫ s in (0 : ℝ)..t, Matrix.qNorm 1 ((1 - P₁) *ᵥ forceOne F (v s) (e s) (x s))) +
          wE * (∫ s in (0 : ℝ)..t, Matrix.qNorm 1 ((1 - P₂) *ᵥ forceTv F (v s) (e s) (x s))) +
          0 * 0) := by
    simpa only [zero_mul, add_zero] using hex
  simpa only [add_zero, hadd, ← add_assoc] using (existential_const_of_explicit_three ht.1
    (add_nonneg (fullNorm_nonneg M_V M_E _) hSθ_nn)
    (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ Matrix.qNorm_nonneg 1 _)
    (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ Matrix.qNorm_nonneg 1 _)
    le_rfl (norm_nonneg _) (norm_nonneg _) le_rfl hex').2

end APriori

end Papers.arxiv_2104_11404
