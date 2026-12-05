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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_11404.ReducedOrderModel

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Section 5 Error-Analysis Setup: Approximation Error, Lipschitz Conditions, and Projections

Shared definitions and integral/Grönwall utilities for Section 5 (`\label{sec:errorbound}`) of
Dylan Matthew Copeland, Siu Wun Cheung, Kevin Huynh, and Youngsoo Choi, *Reduced order models
for Lagrangian hydrodynamics* (`arXiv:2104.11404`, compiled `pap_rev.tex`, lines 1451–1560),
proved under standard Lean axioms.

## Main declarations and source correspondence

- **Continuous approximation error (`\eqref{eq:rom-cerror}`)**: `contApproxError`,
  `contApproxError_def`, `contApproxError_eq_sub_liftedState`.
- **Global force Lipschitz condition (`\eqref{eq:LipRHS-1}`)**: `ForceLipCondition`,
  `forceLipCondition_def`, `forceLipCondition_iff`, `ForceLipCondition.continuous_forceOne`,
  `ForceLipCondition.continuous_forceTv`.
- **Initial mismatch and projection errors (`\eqref{eq:def-diff}`)**: `velInitMismatch`,
  `eneInitMismatch`, `posInitMismatch`, `initMismatch`, `velProjError`, `eneProjError`,
  `posProjError`, `projError`, `velInitMismatch_eq_neg_galOrthProj`,
  `eneInitMismatch_eq_neg_galOrthProj`, `posInitMismatch_eq_neg_orthProj`,
  `initMismatch_fullNorm_le_contApproxError`.
- **Grönwall growth constants (`\eqref{eq:error-eq-int5a}`, `\eqref{eq:error-eq-int4b}`)**:
  `aprioriErrorConst`, `aposterioriErrorConst`.

## Formalization notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2104_11404

/-! ### 1. Integral, Continuity, and Grönwall Utilities -/

section Helpers

private theorem continuous_mulVec_fin {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Continuous A.mulVec :=
  A.mulVecLin.continuous_of_finiteDimensional

/-- Continuity of the weighted seminorm `Matrix.qNorm Q` on `Fin n → ℝ`. -/
theorem continuous_qNorm_fin {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (Matrix.qNorm Q) := by
  have hsq : Continuous (fun x : Fin n → ℝ ↦ Matrix.qNormSq Q x) := by
    simp only [Matrix.qNormSq_def, Matrix.qInner_def, dotProduct, Matrix.mulVec]; fun_prop
  rw [show Matrix.qNorm Q = fun x ↦ Real.sqrt (Matrix.qNormSq Q x) from
    funext fun x ↦ Matrix.qNorm_def Q x]
  exact hsq.sqrt

private theorem norm_le_qNorm_one_fin {n : ℕ} (u : Fin n → ℝ) : ‖u‖ ≤ Matrix.qNorm 1 u := by
  rw [pi_norm_le_iff_of_nonneg (Matrix.qNorm_nonneg 1 u)]
  intro i
  have h1 := (Matrix.PosDef.one (n := Fin n) (R := ℝ)).posSemidef
  refine (sq_le_sq₀ (norm_nonneg (u i)) (Matrix.qNorm_nonneg 1 u)).mp ?_
  rw [Matrix.qNorm_sq h1, Matrix.qNormSq_one, dotProduct, Real.norm_eq_abs, sq_abs, sq]
  exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i)

/-- Matrix-vector multiplication commutes with the Bochner interval integral. -/
theorem mulVec_intervalIntegral {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {f : ℝ → Fin n → ℝ} {a b : ℝ} (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    A *ᵥ (∫ s in a..b, f s) = ∫ s in a..b, A *ᵥ f s :=
  (A.mulVecLin.toContinuousLinearMap.intervalIntegral_comp_comm hf).symm

/-- Triangle inequality for the Euclidean norm `Matrix.qNorm 1` of an interval integral. -/
theorem qNorm_one_intervalIntegral_le {n : ℕ} {f : ℝ → Fin n → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f MeasureTheory.volume a b) :
    Matrix.qNorm (1 : Matrix (Fin n) (Fin n) ℝ) (∫ s in a..b, f s) ≤
      ∫ s in a..b, Matrix.qNorm (1 : Matrix (Fin n) (Fin n) ℝ) (f s) := by
  let e : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have he : ∀ v : Fin n → ℝ, e v = WithLp.toLp 2 v := fun _ ↦ rfl
  have hint := intervalIntegral.norm_integral_le_integral_norm
    (μ := MeasureTheory.volume) (f := fun s ↦ e (f s)) hab
  rw [qNorm_one_eq_norm_toLp, ← he, ← e.intervalIntegral_comp_comm hf]
  simpa only [he, ← qNorm_one_eq_norm_toLp] using hint

/-- A curve having a derivative at every point of `s` is continuous on `s`. -/
theorem continuousOn_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {s : Set ℝ} (h : ∀ t ∈ s, HasDerivAt f (f' t) t) : ContinuousOn f s :=
  fun t ht ↦ (h t ht).continuousAt.continuousWithinAt

/-- Left-inverse identity `M *ᵥ (M⁻¹ *ᵥ y) = y` for positive-definite `M`. -/
theorem mulVec_inv_mulVec_posDef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) (y : Fin n → ℝ) : M *ᵥ (M⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM.det_pos.ne'),
    Matrix.one_mulVec]

/-- Mass-weighted integral triangle bound using the Cholesky factor `L` with `L * Lᵀ = M`. -/
theorem qNorm_inv_add_sub_integral_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {ε a b : Fin n → ℝ} {R : ℝ → Fin n → ℝ} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hR : ContinuousOn R (Set.uIcc t₀ t)) (heq : M *ᵥ ε = M *ᵥ a - M *ᵥ b + ∫ s in t₀..t, R s) :
    Matrix.qNorm M ε ≤ Matrix.qNorm M b + Matrix.qNorm M a +
      ∫ s in t₀..t, Matrix.qNorm 1 ((choleskyOuterLower hM)⁻¹ *ᵥ R s) := by
  have hMinv : M⁻¹.PosSemidef := hM.inv.posSemidef
  rw [(qNorm_inv_mulVec_eq hM ε).symm, heq]
  have htri1 := Matrix.qNorm_add_le hMinv (M *ᵥ a - M *ᵥ b) (∫ s in t₀..t, R s)
  have htri2 := Matrix.qNorm_sub_le hMinv (M *ᵥ a) (M *ᵥ b)
  rw [qNorm_inv_mulVec_eq hM a, qNorm_inv_mulVec_eq hM b] at htri2
  have hint : Matrix.qNorm M⁻¹ (∫ s in t₀..t, R s) ≤
      ∫ s in t₀..t, Matrix.qNorm 1 ((choleskyOuterLower hM)⁻¹ *ᵥ R s) := by
    rw [qNorm_inv_eq_euclidean_inv_choleskyOuterLower hM,
      mulVec_intervalIntegral (choleskyOuterLower hM)⁻¹ hR.intervalIntegrable]
    exact qNorm_one_intervalIntegral_le ht
      ((continuous_mulVec_fin (choleskyOuterLower hM)⁻¹).comp_continuousOn hR).intervalIntegrable
  linarith

/-- Pointwise bound `g s ≤ w * (r s + K * ε s)` integrates to the split interval bound. -/
theorem intervalIntegral_mono_mul_add {g r ε : ℝ → ℝ} {w K t₀ t : ℝ} (ht : t₀ ≤ t)
    (hgC : ContinuousOn g (Set.uIcc t₀ t)) (hrC : ContinuousOn r (Set.uIcc t₀ t))
    (hεC : ContinuousOn ε (Set.uIcc t₀ t))
    (hpt : ∀ s ∈ Set.uIcc t₀ t, g s ≤ w * (r s + K * ε s)) :
    ∫ s in t₀..t, g s ≤ w * ((∫ s in t₀..t, r s) + K * ∫ s in t₀..t, ε s) := by
  have hrhsC : ContinuousOn (fun s ↦ w * (r s + K * ε s)) (Set.uIcc t₀ t) :=
    continuousOn_const.mul (hrC.add (continuousOn_const.mul hεC))
  have hKε : IntervalIntegrable (fun s ↦ K * ε s) MeasureTheory.volume t₀ t :=
    (continuousOn_const.mul hεC).intervalIntegrable
  refine (intervalIntegral.integral_mono_on ht hgC.intervalIntegrable hrhsC.intervalIntegrable
    fun s hs ↦ hpt s (Set.uIcc_of_le ht ▸ hs)).trans_eq ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add hrC.intervalIntegrable hKε,
    intervalIntegral.integral_const_mul]

/-- Combines componentwise bounds into a `\sqrt{3}` product-norm bound with max growth constant. -/
theorem fullNorm_le_sqrt_three_of_comp_bounds {N_V N_E : ℕ}
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    {ε a b : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)}
    {w₁ I₁ w₂ I₂ I₃ c₁ c₂ c₃ Iε : ℝ}
    (hw₁I₁ : 0 ≤ w₁ * I₁) (hw₂I₂ : 0 ≤ w₂ * I₂) (hI₃ : 0 ≤ I₃) (hIε : 0 ≤ Iε)
    (hc₁ : c₁ ≤ max c₁ (max c₂ c₃)) (hc₂ : c₂ ≤ max c₁ (max c₂ c₃))
    (hc₃ : c₃ ≤ max c₁ (max c₂ c₃))
    (hv : Matrix.qNorm M_V ε.1 ≤
      Matrix.qNorm M_V a.1 + Matrix.qNorm M_V b.1 + w₁ * I₁ + c₁ * Iε)
    (he : Matrix.qNorm M_E ε.2.1 ≤
      Matrix.qNorm M_E a.2.1 + Matrix.qNorm M_E b.2.1 + w₂ * I₂ + c₂ * Iε)
    (hx : Matrix.qNorm 1 ε.2.2 ≤
      Matrix.qNorm 1 a.2.2 + Matrix.qNorm 1 b.2.2 + I₃ + c₃ * Iε) :
    fullNorm M_V M_E ε ≤ Real.sqrt 3 *
      (fullNorm M_V M_E a + fullNorm M_V M_E b + w₁ * I₁ + w₂ * I₂ + I₃ +
        max c₁ (max c₂ c₃) * Iε) := by
  have ha₁ := qNorm_fst_le_fullNorm hMV.posSemidef hME.posSemidef a
  have ha₂ := qNorm_snd_fst_le_fullNorm hMV.posSemidef hME.posSemidef a
  have ha₃ := qNorm_one_snd_snd_le_fullNorm hMV.posSemidef hME.posSemidef a
  have hb₁ := qNorm_fst_le_fullNorm hMV.posSemidef hME.posSemidef b
  have hb₂ := qNorm_snd_fst_le_fullNorm hMV.posSemidef hME.posSemidef b
  have hb₃ := qNorm_one_snd_snd_le_fullNorm hMV.posSemidef hME.posSemidef b
  have hm₁ := mul_le_mul_of_nonneg_right hc₁ hIε
  have hm₂ := mul_le_mul_of_nonneg_right hc₂ hIε
  have hm₃ := mul_le_mul_of_nonneg_right hc₃ hIε
  exact fullNorm_le_sqrt_three_mul hMV.posSemidef hME.posSemidef
    (by linarith) (by linarith) (by linarith)

/-- Monotonicity of the interval integral of a nonnegative continuous function on `[t₀, t]`. -/
theorem integral_mono_Icc_nonneg {f : ℝ → ℝ} {t₀ τ t : ℝ}
    (hτ0 : t₀ ≤ τ) (hτt : τ ≤ t) (hf_nn : ∀ s, 0 ≤ f s) (hfC : ContinuousOn f (Set.Icc t₀ t)) :
    ∫ s in t₀..τ, f s ≤ ∫ s in t₀..t, f s := by
  have hi1 : IntervalIntegrable f MeasureTheory.volume t₀ τ :=
    (hfC.mono (Set.uIcc_of_le hτ0 ▸ Set.Icc_subset_Icc_right hτt)).intervalIntegrable
  have hi2 : IntervalIntegrable f MeasureTheory.volume τ t :=
    (hfC.mono (Set.uIcc_of_le hτt ▸ Set.Icc_subset_Icc_left hτ0)).intervalIntegrable
  have hsum := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hnn : 0 ≤ ∫ s in τ..t, f s :=
    intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) hτt fun s _ ↦ hf_nn s
  linarith

/-- Absorbs explicit `\sqrt{3}` and weight constants into a single positive generic constant `C`. -/
theorem existential_const_of_explicit_three
    {w₁ w₂ w₃ C_star t lhs T₀ T₁ T₂ T₃ : ℝ}
    (ht : 0 ≤ t) (hT₀ : 0 ≤ T₀) (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hT₃ : 0 ≤ T₃)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃)
    (hex : lhs ≤ Real.sqrt 3 * Real.exp (Real.sqrt 3 * C_star * t) *
      (T₀ + w₁ * T₁ + w₂ * T₂ + w₃ * T₃)) :
    let C := max (Real.sqrt 3 * max 1 (max w₁ (max w₂ w₃))) (max (Real.sqrt 3 * C_star) 1)
    0 < C ∧ lhs ≤ C * Real.exp (C * t) * (T₀ + (T₁ + T₂ + T₃)) := by
  dsimp only
  set C := max (Real.sqrt 3 * max 1 (max w₁ (max w₂ w₃))) (max (Real.sqrt 3 * C_star) 1)
  refine ⟨lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hsqrt_le : Real.sqrt 3 ≤ C :=
    (le_mul_of_one_le_right hs3 (le_max_left _ _)).trans (le_max_left _ _)
  have hw₁_le : Real.sqrt 3 * w₁ ≤ C :=
    (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) hs3).trans
      (le_max_left _ _)
  have hw₂_le : Real.sqrt 3 * w₂ ≤ C :=
    (mul_le_mul_of_nonneg_left (((le_max_left _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)) hs3).trans (le_max_left _ _)
  have hw₃_le : Real.sqrt 3 * w₃ ≤ C :=
    (mul_le_mul_of_nonneg_left (((le_max_right _ _).trans (le_max_right _ _)).trans
      (le_max_right _ _)) hs3).trans (le_max_left _ _)
  have hexp : Real.exp (Real.sqrt 3 * C_star * t) ≤ Real.exp (C * t) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) ht)
  have hS_nn : 0 ≤ Real.sqrt 3 * (T₀ + w₁ * T₁ + w₂ * T₂ + w₃ * T₃) :=
    mul_nonneg hs3 (add_nonneg (add_nonneg (add_nonneg hT₀ (mul_nonneg hw₁ hT₁))
      (mul_nonneg hw₂ hT₂)) (mul_nonneg hw₃ hT₃))
  have hlin : Real.sqrt 3 * (T₀ + w₁ * T₁ + w₂ * T₂ + w₃ * T₃) ≤ C * (T₀ + (T₁ + T₂ + T₃)) := by
    have h0 := mul_le_mul_of_nonneg_right hsqrt_le hT₀
    have h1 := mul_le_mul_of_nonneg_right hw₁_le hT₁
    have h2 := mul_le_mul_of_nonneg_right hw₂_le hT₂
    have h3 := mul_le_mul_of_nonneg_right hw₃_le hT₃
    calc Real.sqrt 3 * (T₀ + w₁ * T₁ + w₂ * T₂ + w₃ * T₃)
        = Real.sqrt 3 * T₀ + Real.sqrt 3 * w₁ * T₁ + Real.sqrt 3 * w₂ * T₂ +
            Real.sqrt 3 * w₃ * T₃ := by ring
      _ ≤ C * T₀ + C * T₁ + C * T₂ + C * T₃ := by linarith
      _ = C * (T₀ + (T₁ + T₂ + T₃)) := by ring
  have hex' : lhs ≤ Real.exp (Real.sqrt 3 * C_star * t) *
      (Real.sqrt 3 * (T₀ + w₁ * T₁ + w₂ * T₂ + w₃ * T₃)) := by
    calc lhs ≤ Real.sqrt 3 * Real.exp (Real.sqrt 3 * C_star * t) *
          (T₀ + w₁ * T₁ + w₂ * T₂ + w₃ * T₃) := hex
      _ = Real.exp (Real.sqrt 3 * C_star * t) *
            (Real.sqrt 3 * (T₀ + w₁ * T₁ + w₂ * T₂ + w₃ * T₃)) := by ring
  calc lhs ≤ Real.exp (Real.sqrt 3 * C_star * t) *
        (Real.sqrt 3 * (T₀ + w₁ * T₁ + w₂ * T₂ + w₃ * T₃)) := hex'
    _ ≤ Real.exp (C * t) * (C * (T₀ + (T₁ + T₂ + T₃))) :=
        mul_le_mul hexp hlin hS_nn (Real.exp_pos _).le
    _ = C * Real.exp (C * t) * (T₀ + (T₁ + T₂ + T₃)) := by ring

/-- Applies Grönwall's inequality to a `\sqrt{3}`-scaled integral inequality with monotone
forcing. -/
theorem sqrt3_gronwall_bound_of_step {N_V N_E : ℕ}
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    {ε : ℝ → (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ)}
    {B : ℝ → ℝ} {C_star t₀ t : ℝ} (ht : t₀ ≤ t)
    (hεC : ContinuousOn (fun s ↦ fullNorm M_V M_E (ε s)) (Set.Icc t₀ t))
    (hC_nn : 0 ≤ C_star) (hB_mono : ∀ τ ∈ Set.Icc t₀ t, B τ ≤ B t)
    (hStep : ∀ τ ∈ Set.Icc t₀ t, fullNorm M_V M_E (ε τ) ≤
      Real.sqrt 3 * (B τ + C_star * ∫ s in t₀..τ, fullNorm M_V M_E (ε s))) :
    fullNorm M_V M_E (ε t) ≤ Real.sqrt 3 * Real.exp (Real.sqrt 3 * C_star * (t - t₀)) * B t := by
  have hGron : ∀ τ ∈ Set.Icc t₀ t, fullNorm M_V M_E (ε τ) ≤
      Real.sqrt 3 * B t + (Real.sqrt 3 * C_star) * ∫ s in t₀..τ, fullNorm M_V M_E (ε s) := by
    intro τ hτ
    calc fullNorm M_V M_E (ε τ)
        ≤ Real.sqrt 3 * (B τ + C_star * ∫ s in t₀..τ, fullNorm M_V M_E (ε s)) := hStep τ hτ
      _ ≤ Real.sqrt 3 * (B t + C_star * ∫ s in t₀..τ, fullNorm M_V M_E (ε s)) :=
          mul_le_mul_of_nonneg_left (by linarith [hB_mono τ hτ]) (Real.sqrt_nonneg 3)
      _ = Real.sqrt 3 * B t + (Real.sqrt 3 * C_star) * ∫ s in t₀..τ, fullNorm M_V M_E (ε s) := by
          ring
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hεC
    (mul_nonneg (Real.sqrt_nonneg 3) hC_nn) hGron t ⟨ht, le_rfl⟩
  calc fullNorm M_V M_E (ε t) ≤ Real.sqrt 3 * B t * Real.exp (Real.sqrt 3 * C_star * (t - t₀)) :=
      hgr
    _ = Real.sqrt 3 * Real.exp (Real.sqrt 3 * C_star * (t - t₀)) * B t := by ring

/-- Continuity of the FOM and lifted ROM state trajectories on `s`. -/
theorem continuousOn_fom_rom_states {N_V N_E n_v n_e n_x : ℕ}
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {vOS : Fin N_V → ℝ} {eOS : Fin N_E → ℝ} {xOS : Fin N_V → ℝ}
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ} {s : Set ℝ}
    (hFOM : IsSemidiscreteFOMSol M_V M_E F v e x s)
    (hROM : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat s) :
    ContinuousOn v s ∧ ContinuousOn e s ∧ ContinuousOn x s ∧
      ContinuousOn (fun t ↦ liftedField vOS Φ_v (vHat t)) s ∧
      ContinuousOn (fun t ↦ liftedField eOS Φ_e (eHat t)) s ∧
      ContinuousOn (fun t ↦ liftedField xOS Φ_x (xHat t)) s := by
  rw [isSemidiscreteFOMSol_iff] at hFOM; rw [isSemidiscreteROMHRSol_iff] at hROM
  exact ⟨continuousOn_of_hasDerivAt fun t ht ↦ (hFOM t ht).1,
    continuousOn_of_hasDerivAt fun t ht ↦ (hFOM t ht).2.1,
    continuousOn_of_hasDerivAt fun t ht ↦ (hFOM t ht).2.2,
    (continuous_liftedField vOS Φ_v).comp_continuousOn
      (continuousOn_of_hasDerivAt fun t ht ↦ (hROM t ht).1),
    (continuous_liftedField eOS Φ_e).comp_continuousOn
      (continuousOn_of_hasDerivAt fun t ht ↦ (hROM t ht).2.1),
    (continuous_liftedField xOS Φ_x).comp_continuousOn
      (continuousOn_of_hasDerivAt fun t ht ↦ (hROM t ht).2.2)⟩

end Helpers

/-! ### 2. Core Approximation Error, Lipschitz, and Projection Definitions -/

section CoreDefs

variable {N_V N_E n_v n_e n_x : ℕ}

/-- Continuous-in-time approximation error `(\varepsilon_v(t), \varepsilon_e(t), \varepsilon_x(t))`
between a semidiscrete FOM trajectory `(v, e, x)` and a lifted ROM trajectory. -/
def contApproxError (v : ℝ → Fin N_V → ℝ) (e : ℝ → Fin N_E → ℝ) (x : ℝ → Fin N_V → ℝ)
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
    (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ) (xHat : ℝ → Fin n_x → ℝ) (t : ℝ) :
    (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ) :=
  (v t - liftedField vOS Φ_v (vHat t), e t - liftedField eOS Φ_e (eHat t),
    x t - liftedField xOS Φ_x (xHat t))

/-- Definitional unfolding of `contApproxError`. -/
theorem contApproxError_def (v : ℝ → Fin N_V → ℝ) (e : ℝ → Fin N_E → ℝ) (x : ℝ → Fin N_V → ℝ)
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
    (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ) (xHat : ℝ → Fin n_x → ℝ) (t : ℝ) :
    contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t =
      (v t - liftedField vOS Φ_v (vHat t), e t - liftedField eOS Φ_e (eHat t),
        x t - liftedField xOS Φ_x (xHat t)) := by rfl

/-- Velocity component of `contApproxError`. -/
@[simp, grind =]
theorem contApproxError_fst (v : ℝ → Fin N_V → ℝ) (e : ℝ → Fin N_E → ℝ) (x : ℝ → Fin N_V → ℝ)
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
    (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ) (xHat : ℝ → Fin n_x → ℝ) (t : ℝ) :
    (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t).1 =
      v t - liftedField vOS Φ_v (vHat t) := by rfl

/-- Energy component of `contApproxError`. -/
@[simp, grind =]
theorem contApproxError_snd_fst (v : ℝ → Fin N_V → ℝ) (e : ℝ → Fin N_E → ℝ)
    (x : ℝ → Fin N_V → ℝ) (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
    (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ) (xHat : ℝ → Fin n_x → ℝ) (t : ℝ) :
    (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t).2.1 =
      e t - liftedField eOS Φ_e (eHat t) := by rfl

/-- Position component of `contApproxError`. -/
@[simp, grind =]
theorem contApproxError_snd_snd (v : ℝ → Fin N_V → ℝ) (e : ℝ → Fin N_E → ℝ)
    (x : ℝ → Fin N_V → ℝ) (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
    (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ) (xHat : ℝ → Fin n_x → ℝ) (t : ℝ) :
    (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t).2.2 =
      x t - liftedField xOS Φ_x (xHat t) := by rfl

/-- `contApproxError` equals the product difference `(v t, e t, x t) - liftedState ...`. -/
theorem contApproxError_eq_sub_liftedState
    (v : ℝ → Fin N_V → ℝ) (e : ℝ → Fin N_E → ℝ) (x : ℝ → Fin N_V → ℝ)
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
    (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ) (xHat : ℝ → Fin n_x → ℝ) (t : ℝ) :
    contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t =
      (v t, e t, x t) - liftedState vOS eOS xOS Φ_v Φ_e Φ_x (vHat t, eHat t, xHat t) := by
  ext <;> simp [contApproxError_def, liftedState_def]

/-- Continuity of `t ↦ fullNorm M_V M_E (contApproxError ... t)` along FOM and ROM solutions. -/
theorem continuousOn_fullNorm_contApproxError
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {vOS : Fin N_V → ℝ} {eOS : Fin N_E → ℝ} {xOS : Fin N_V → ℝ}
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    {P₁ : Matrix (Fin N_V) (Fin N_V) ℝ} {P₂ : Matrix (Fin N_E) (Fin N_E) ℝ}
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ}
    {vHat : ℝ → Fin n_v → ℝ} {eHat : ℝ → Fin n_e → ℝ} {xHat : ℝ → Fin n_x → ℝ} {s : Set ℝ}
    (hFOM : IsSemidiscreteFOMSol M_V M_E F v e x s)
    (hROM : IsSemidiscreteROMHRSol M_V M_E F vOS eOS xOS Φ_v Φ_e Φ_x P₁ P₂ vHat eHat xHat s) :
    ContinuousOn
      (fun t ↦ fullNorm M_V M_E
        (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t)) s := by
  obtain ⟨hvC, heC, hxC, hvLC, heLC, hxLC⟩ := continuousOn_fom_rom_states hFOM hROM
  exact (continuous_fullNorm M_V M_E).comp_continuousOn
    ((hvC.sub hvLC).prodMk ((heC.sub heLC).prodMk (hxC.sub hxLC)))

/-- Global force-vector Lipschitz condition (`\eqref{eq:LipRHS-1}`) with positive constants
`K₁, K₂ > 0` with respect to the Euclidean force norm and the weighted product norm `fullNorm`. -/
def ForceLipCondition (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ)
    (K₁ K₂ : ℝ) : Prop :=
  0 < K₁ ∧ 0 < K₂ ∧
    ∀ w w' : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ),
      Matrix.qNorm 1 (forceOne F w.1 w.2.1 w.2.2 - forceOne F w'.1 w'.2.1 w'.2.2) ≤
        K₁ * fullNorm M_V M_E (w - w') ∧
      Matrix.qNorm 1 (forceTv F w.1 w.2.1 w.2.2 - forceTv F w'.1 w'.2.1 w'.2.2) ≤
        K₂ * fullNorm M_V M_E (w - w')

/-- Definitional unfolding of `ForceLipCondition`. -/
theorem forceLipCondition_def (M_V : Matrix (Fin N_V) (Fin N_V) ℝ)
    (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ)
    (K₁ K₂ : ℝ) :
    ForceLipCondition M_V M_E F K₁ K₂ = (0 < K₁ ∧ 0 < K₂ ∧
      ∀ w w' : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ),
        Matrix.qNorm 1 (forceOne F w.1 w.2.1 w.2.2 - forceOne F w'.1 w'.2.1 w'.2.2) ≤
          K₁ * fullNorm M_V M_E (w - w') ∧
        Matrix.qNorm 1 (forceTv F w.1 w.2.1 w.2.2 - forceTv F w'.1 w'.2.1 w'.2.2) ≤
          K₂ * fullNorm M_V M_E (w - w')) := by rfl

/-- Equivalence unfolding of `ForceLipCondition`. -/
theorem forceLipCondition_iff (M_V : Matrix (Fin N_V) (Fin N_V) ℝ)
    (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ)
    (K₁ K₂ : ℝ) :
    ForceLipCondition M_V M_E F K₁ K₂ ↔ (0 < K₁ ∧ 0 < K₂ ∧
      ∀ w w' : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ),
        Matrix.qNorm 1 (forceOne F w.1 w.2.1 w.2.2 - forceOne F w'.1 w'.2.1 w'.2.2) ≤
          K₁ * fullNorm M_V M_E (w - w') ∧
        Matrix.qNorm 1 (forceTv F w.1 w.2.1 w.2.2 - forceTv F w'.1 w'.2.1 w'.2.2) ≤
          K₂ * fullNorm M_V M_E (w - w')) := by rfl

private theorem continuous_of_lip_fullNorm {m : ℕ}
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    {g : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ) → Fin m → ℝ} {K : ℝ} (hK : 0 < K)
    (hg : ∀ w w', Matrix.qNorm 1 (g w - g w') ≤ K * fullNorm M_V M_E (w - w')) :
    Continuous g := by
  rw [continuous_iff_continuousAt]; intro w₀; rw [Metric.continuousAt_iff]; intro ε hε
  have hcont : ContinuousAt (fun w ↦ fullNorm M_V M_E (w - w₀)) w₀ :=
    (continuous_fullNorm M_V M_E).continuousAt.comp (continuousAt_id.sub continuousAt_const)
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (ε / K) (div_pos hε hK)
  refine ⟨δ, hδ, fun {w} hw ↦ ?_⟩
  have hfn : fullNorm M_V M_E (w - w₀) < ε / K := by
    simpa [sub_self, fullNorm_zero, Real.dist_eq,
      abs_of_nonneg (fullNorm_nonneg M_V M_E _)] using hball hw
  calc dist (g w) (g w₀) = ‖g w - g w₀‖ := dist_eq_norm _ _
    _ ≤ Matrix.qNorm 1 (g w - g w₀) := norm_le_qNorm_one_fin _
    _ ≤ K * fullNorm M_V M_E (w - w₀) := hg w w₀
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hfn hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Under `ForceLipCondition`, `forceOne F` is continuous on the product state space. -/
theorem ForceLipCondition.continuous_forceOne
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂) :
    Continuous (fun w : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ) ↦
      forceOne F w.1 w.2.1 w.2.2) :=
  continuous_of_lip_fullNorm hLip.1 fun w w' ↦ (hLip.2.2 w w').1

/-- Under `ForceLipCondition`, `forceTv F` is continuous on the product state space. -/
theorem ForceLipCondition.continuous_forceTv
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    {F : (Fin N_V → ℝ) → (Fin N_E → ℝ) → (Fin N_V → ℝ) → Matrix (Fin N_V) (Fin N_E) ℝ}
    {K₁ K₂ : ℝ} (hLip : ForceLipCondition M_V M_E F K₁ K₂) :
    Continuous (fun w : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ) ↦
      forceTv F w.1 w.2.1 w.2.2) :=
  continuous_of_lip_fullNorm hLip.2.1 fun w w' ↦ (hLip.2.2 w w').2

/-- Velocity initial generalized-coordinate mismatch `\zeta_v` (`\eqref{eq:def-diff}`). -/
noncomputable def velInitMismatch (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (vOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (v₀ : Fin N_V → ℝ) (vHat₀ : Fin n_v → ℝ) :
    Fin N_V → ℝ :=
  Φ_v *ᵥ (vHat₀ - (galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (M_V *ᵥ (v₀ - vOS))))
/-- Definitional unfolding of `velInitMismatch`. -/
theorem velInitMismatch_def (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (vOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (v₀ : Fin N_V → ℝ) (vHat₀ : Fin n_v → ℝ) :
    velInitMismatch M_V vOS Φ_v v₀ vHat₀ =
      Φ_v *ᵥ (vHat₀ - (galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (M_V *ᵥ (v₀ - vOS)))) := by rfl

/-- Energy initial generalized-coordinate mismatch `\zeta_e` (`\eqref{eq:def-diff}`). -/
noncomputable def eneInitMismatch (M_E : Matrix (Fin N_E) (Fin N_E) ℝ) (eOS : Fin N_E → ℝ)
    (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ) (e₀ : Fin N_E → ℝ) (eHat₀ : Fin n_e → ℝ) :
    Fin N_E → ℝ :=
  Φ_e *ᵥ (eHat₀ - (galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (M_E *ᵥ (e₀ - eOS))))
/-- Definitional unfolding of `eneInitMismatch`. -/
theorem eneInitMismatch_def (M_E : Matrix (Fin N_E) (Fin N_E) ℝ) (eOS : Fin N_E → ℝ)
    (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ) (e₀ : Fin N_E → ℝ) (eHat₀ : Fin n_e → ℝ) :
    eneInitMismatch M_E eOS Φ_e e₀ eHat₀ =
      Φ_e *ᵥ (eHat₀ - (galReducedMass M_E Φ_e)⁻¹ *ᵥ (Φ_eᵀ *ᵥ (M_E *ᵥ (e₀ - eOS)))) := by rfl

/-- Position initial generalized-coordinate mismatch `\zeta_x` (`\eqref{eq:def-diff}`). -/
def posInitMismatch (xOS : Fin N_V → ℝ) (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
    (x₀ : Fin N_V → ℝ) (xHat₀ : Fin n_x → ℝ) : Fin N_V → ℝ :=
  Φ_x *ᵥ (xHat₀ - Φ_xᵀ *ᵥ (x₀ - xOS))
/-- Definitional unfolding of `posInitMismatch`. -/
theorem posInitMismatch_def (xOS : Fin N_V → ℝ) (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
    (x₀ : Fin N_V → ℝ) (xHat₀ : Fin n_x → ℝ) :
    posInitMismatch xOS Φ_x x₀ xHat₀ = Φ_x *ᵥ (xHat₀ - Φ_xᵀ *ᵥ (x₀ - xOS)) := by rfl

/-- Bundled initial generalized-coordinate mismatch `(\zeta_v, \zeta_e, \zeta_x)`
(`\eqref{eq:def-diff}`). -/
noncomputable def initMismatch (M_V : Matrix (Fin N_V) (Fin N_V) ℝ)
    (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ) (v₀ : Fin N_V → ℝ) (e₀ : Fin N_E → ℝ)
    (x₀ : Fin N_V → ℝ) (vHat₀ : Fin n_v → ℝ) (eHat₀ : Fin n_e → ℝ) (xHat₀ : Fin n_x → ℝ) :
    (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ) :=
  (velInitMismatch M_V vOS Φ_v v₀ vHat₀, eneInitMismatch M_E eOS Φ_e e₀ eHat₀,
    posInitMismatch xOS Φ_x x₀ xHat₀)

/-- Definitional unfolding of `initMismatch`. -/
theorem initMismatch_def (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ) (v₀ : Fin N_V → ℝ) (e₀ : Fin N_E → ℝ)
    (x₀ : Fin N_V → ℝ) (vHat₀ : Fin n_v → ℝ) (eHat₀ : Fin n_e → ℝ) (xHat₀ : Fin n_x → ℝ) :
    initMismatch M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x v₀ e₀ x₀ vHat₀ eHat₀ xHat₀ =
      (velInitMismatch M_V vOS Φ_v v₀ vHat₀, eneInitMismatch M_E eOS Φ_e e₀ eHat₀,
        posInitMismatch xOS Φ_x x₀ xHat₀) := by rfl

/-- Velocity component of `initMismatch`. -/
@[simp, grind =]
theorem initMismatch_fst (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ) (v₀ : Fin N_V → ℝ) (e₀ : Fin N_E → ℝ)
    (x₀ : Fin N_V → ℝ) (vHat₀ : Fin n_v → ℝ) (eHat₀ : Fin n_e → ℝ) (xHat₀ : Fin n_x → ℝ) :
    (initMismatch M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x v₀ e₀ x₀ vHat₀ eHat₀ xHat₀).1 =
      velInitMismatch M_V vOS Φ_v v₀ vHat₀ := by rfl

/-- Energy component of `initMismatch`. -/
@[simp, grind =]
theorem initMismatch_snd_fst (M_V : Matrix (Fin N_V) (Fin N_V) ℝ)
    (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ) (v₀ : Fin N_V → ℝ) (e₀ : Fin N_E → ℝ)
    (x₀ : Fin N_V → ℝ) (vHat₀ : Fin n_v → ℝ) (eHat₀ : Fin n_e → ℝ) (xHat₀ : Fin n_x → ℝ) :
    (initMismatch M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x v₀ e₀ x₀ vHat₀ eHat₀ xHat₀).2.1 =
      eneInitMismatch M_E eOS Φ_e e₀ eHat₀ := by rfl

/-- Position component of `initMismatch`. -/
@[simp, grind =]
theorem initMismatch_snd_snd (M_V : Matrix (Fin N_V) (Fin N_V) ℝ)
    (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ) (v₀ : Fin N_V → ℝ) (e₀ : Fin N_E → ℝ)
    (x₀ : Fin N_V → ℝ) (vHat₀ : Fin n_v → ℝ) (eHat₀ : Fin n_e → ℝ) (xHat₀ : Fin n_x → ℝ) :
    (initMismatch M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x v₀ e₀ x₀ vHat₀ eHat₀ xHat₀).2.2 =
      posInitMismatch xOS Φ_x x₀ xHat₀ := by rfl

/-- Velocity projection error `\theta_v(t) = (I - P_v)(v(t) - v_{OS})` (`\eqref{eq:def-diff}`). -/
noncomputable def velProjError (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (vOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (v_t : Fin N_V → ℝ) : Fin N_V → ℝ :=
  (1 - galOrthProj M_V Φ_v) *ᵥ (v_t - vOS)
/-- Definitional unfolding of `velProjError`. -/
theorem velProjError_def (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (vOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (v_t : Fin N_V → ℝ) :
    velProjError M_V vOS Φ_v v_t = (1 - galOrthProj M_V Φ_v) *ᵥ (v_t - vOS) := by rfl

/-- Energy projection error `\theta_e(t) = (I - P_e)(e(t) - e_{OS})` (`\eqref{eq:def-diff}`). -/
noncomputable def eneProjError (M_E : Matrix (Fin N_E) (Fin N_E) ℝ) (eOS : Fin N_E → ℝ)
    (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ) (e_t : Fin N_E → ℝ) : Fin N_E → ℝ :=
  (1 - galOrthProj M_E Φ_e) *ᵥ (e_t - eOS)
/-- Definitional unfolding of `eneProjError`. -/
theorem eneProjError_def (M_E : Matrix (Fin N_E) (Fin N_E) ℝ) (eOS : Fin N_E → ℝ)
    (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ) (e_t : Fin N_E → ℝ) :
    eneProjError M_E eOS Φ_e e_t = (1 - galOrthProj M_E Φ_e) *ᵥ (e_t - eOS) := by rfl

/-- Position projection error `\theta_x(t) = (I - \Phi_x \Phi_x^T)(x(t) - x_{OS})`
(`\eqref{eq:def-diff}`). -/
def posProjError (xOS : Fin N_V → ℝ) (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ) (x_t : Fin N_V → ℝ) :
    Fin N_V → ℝ :=
  (1 - Φ_x * Φ_xᵀ) *ᵥ (x_t - xOS)
/-- Definitional unfolding of `posProjError`. -/
theorem posProjError_def (xOS : Fin N_V → ℝ) (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
    (x_t : Fin N_V → ℝ) :
    posProjError xOS Φ_x x_t = (1 - Φ_x * Φ_xᵀ) *ᵥ (x_t - xOS) := by rfl

/-- Bundled projection error `(\theta_v(t), \theta_e(t), \theta_x(t))` (`\eqref{eq:def-diff}`). -/
noncomputable def projError (M_V : Matrix (Fin N_V) (Fin N_V) ℝ)
    (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ) (v_t : Fin N_V → ℝ) (e_t : Fin N_E → ℝ)
    (x_t : Fin N_V → ℝ) : (Fin N_V → ℝ) × (Fin N_E → ℝ) × (Fin N_V → ℝ) :=
  (velProjError M_V vOS Φ_v v_t, eneProjError M_E eOS Φ_e e_t, posProjError xOS Φ_x x_t)

/-- Definitional unfolding of `projError`. -/
theorem projError_def (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ) (v_t : Fin N_V → ℝ) (e_t : Fin N_E → ℝ)
    (x_t : Fin N_V → ℝ) :
    projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x v_t e_t x_t =
      (velProjError M_V vOS Φ_v v_t, eneProjError M_E eOS Φ_e e_t,
        posProjError xOS Φ_x x_t) := by rfl

/-- Velocity component of `projError`. -/
@[simp, grind =]
theorem projError_fst (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ) (v_t : Fin N_V → ℝ) (e_t : Fin N_E → ℝ)
    (x_t : Fin N_V → ℝ) :
    (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x v_t e_t x_t).1 =
      velProjError M_V vOS Φ_v v_t := by rfl

/-- Energy component of `projError`. -/
@[simp, grind =]
theorem projError_snd_fst (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ) (v_t : Fin N_V → ℝ) (e_t : Fin N_E → ℝ)
    (x_t : Fin N_V → ℝ) :
    (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x v_t e_t x_t).2.1 =
      eneProjError M_E eOS Φ_e e_t := by rfl

/-- Position component of `projError`. -/
@[simp, grind =]
theorem projError_snd_snd (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ) (v_t : Fin N_V → ℝ) (e_t : Fin N_E → ℝ)
    (x_t : Fin N_V → ℝ) :
    (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x v_t e_t x_t).2.2 =
      posProjError xOS Φ_x x_t := by rfl

/-- Continuity of `t ↦ fullNorm M_V M_E (projError ... (v t) (e t) (x t))` on `s`. -/
theorem continuousOn_fullNorm_projError
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    (Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ) (Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ)
    (Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ)
    {v : ℝ → Fin N_V → ℝ} {e : ℝ → Fin N_E → ℝ} {x : ℝ → Fin N_V → ℝ} {s : Set ℝ}
    (hvC : ContinuousOn v s) (heC : ContinuousOn e s) (hxC : ContinuousOn x s) :
    ContinuousOn
      (fun t ↦ fullNorm M_V M_E
        (projError M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v t) (e t) (x t))) s :=
  (continuous_fullNorm M_V M_E).comp_continuousOn
    (((continuous_mulVec_fin (1 - galOrthProj M_V Φ_v)).comp_continuousOn
      (hvC.sub continuousOn_const)).prodMk
      (((continuous_mulVec_fin (1 - galOrthProj M_E Φ_e)).comp_continuousOn
        (heC.sub continuousOn_const)).prodMk
        ((continuous_mulVec_fin (1 - Φ_x * Φ_xᵀ)).comp_continuousOn
          (hxC.sub continuousOn_const))))

/-- Weighted Galerkin projection identity `\zeta_v = -P_v (v_0 - \tilde{v}_0)`. -/
theorem velInitMismatch_eq_neg_galOrthProj {M_V : Matrix (Fin N_V) (Fin N_V) ℝ}
    (hMV : M_V.PosDef) (vOS : Fin N_V → ℝ) {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ}
    (hΦv : Function.Injective Φ_v.mulVec) (v₀ : Fin N_V → ℝ) (vHat₀ : Fin n_v → ℝ) :
    velInitMismatch M_V vOS Φ_v v₀ vHat₀ =
      -(galOrthProj M_V Φ_v *ᵥ (v₀ - liftedField vOS Φ_v vHat₀)) := by
  have h1 : galOrthProj M_V Φ_v *ᵥ (Φ_v *ᵥ vHat₀) = Φ_v *ᵥ vHat₀ := by
    rw [Matrix.mulVec_mulVec, galOrthProj_mul_left hMV hΦv]
  have h2 : galOrthProj M_V Φ_v *ᵥ (v₀ - vOS) =
      Φ_v *ᵥ ((galReducedMass M_V Φ_v)⁻¹ *ᵥ (Φ_vᵀ *ᵥ (M_V *ᵥ (v₀ - vOS)))) := by
    simp only [galOrthProj_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hsub : v₀ - liftedField vOS Φ_v vHat₀ = (v₀ - vOS) - Φ_v *ᵥ vHat₀ := by
    rw [liftedField_def, sub_add_eq_sub_sub]
  rw [velInitMismatch_def, hsub, Matrix.mulVec_sub (galOrthProj M_V Φ_v), h1, h2,
    Matrix.mulVec_sub, neg_sub]

/-- Weighted Galerkin projection identity `\zeta_e = -P_e (e_0 - \tilde{e}_0)`. -/
theorem eneInitMismatch_eq_neg_galOrthProj {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hME : M_E.PosDef) (eOS : Fin N_E → ℝ) {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    (hΦe : Function.Injective Φ_e.mulVec) (e₀ : Fin N_E → ℝ) (eHat₀ : Fin n_e → ℝ) :
    eneInitMismatch M_E eOS Φ_e e₀ eHat₀ =
      -(galOrthProj M_E Φ_e *ᵥ (e₀ - liftedField eOS Φ_e eHat₀)) :=
  velInitMismatch_eq_neg_galOrthProj hME eOS hΦe e₀ eHat₀

/-- Euclidean projection identity `\zeta_x = -(\Phi_x \Phi_x^T)(x_0 - \tilde{x}_0)`. -/
theorem posInitMismatch_eq_neg_orthProj (xOS : Fin N_V → ℝ)
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    (hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x)
    (x₀ : Fin N_V → ℝ) (xHat₀ : Fin n_x → ℝ) :
    posInitMismatch xOS Φ_x x₀ xHat₀ =
      -((Φ_x * Φ_xᵀ) *ᵥ (x₀ - liftedField xOS Φ_x xHat₀)) := by
  have hxt : Φ_xᵀ * Φ_x = 1 := by
    simpa only [Matrix.mul_one] using (Matrix.isQOrthonormal_def 1 Φ_x).mp hΦx
  have h1 : (Φ_x * Φ_xᵀ) *ᵥ (Φ_x *ᵥ xHat₀) = Φ_x *ᵥ xHat₀ := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hxt, Matrix.mul_one]
  have hsub : x₀ - liftedField xOS Φ_x xHat₀ = (x₀ - xOS) - Φ_x *ᵥ xHat₀ := by
    rw [liftedField_def, sub_add_eq_sub_sub]
  rw [posInitMismatch_def, hsub, Matrix.mulVec_sub (Φ_x * Φ_xᵀ), h1, Matrix.mulVec_sub,
    Matrix.mulVec_mulVec, neg_sub]

/-- The weighted norm of the initial projection mismatch `\zeta` is bounded above by the weighted
norm of the initial approximation error `\varepsilon(t_0)`. -/
theorem initMismatch_fullNorm_le_contApproxError
    {M_V : Matrix (Fin N_V) (Fin N_V) ℝ} {M_E : Matrix (Fin N_E) (Fin N_E) ℝ}
    (hMV : M_V.PosDef) (hME : M_E.PosDef)
    (vOS : Fin N_V → ℝ) (eOS : Fin N_E → ℝ) (xOS : Fin N_V → ℝ)
    {Φ_v : Matrix (Fin N_V) (Fin n_v) ℝ} {Φ_e : Matrix (Fin N_E) (Fin n_e) ℝ}
    {Φ_x : Matrix (Fin N_V) (Fin n_x) ℝ}
    (hΦv : Function.Injective Φ_v.mulVec) (hΦe : Function.Injective Φ_e.mulVec)
    (hΦx : Matrix.IsQOrthonormal (1 : Matrix (Fin N_V) (Fin N_V) ℝ) Φ_x)
    (v : ℝ → Fin N_V → ℝ) (e : ℝ → Fin N_E → ℝ) (x : ℝ → Fin N_V → ℝ)
    (vHat : ℝ → Fin n_v → ℝ) (eHat : ℝ → Fin n_e → ℝ) (xHat : ℝ → Fin n_x → ℝ) (t₀ : ℝ) :
    fullNorm M_V M_E (initMismatch M_V M_E vOS eOS xOS Φ_v Φ_e Φ_x (v t₀) (e t₀) (x t₀)
        (vHat t₀) (eHat t₀) (xHat t₀)) ≤
      fullNorm M_V M_E (contApproxError v e x vOS eOS xOS Φ_v Φ_e Φ_x vHat eHat xHat t₀) := by
  have h1 := (Matrix.PosDef.one (n := Fin N_V) (R := ℝ)).posSemidef
  have hv : Matrix.qNorm M_V (velInitMismatch M_V vOS Φ_v (v t₀) (vHat t₀)) ≤
      Matrix.qNorm M_V (v t₀ - liftedField vOS Φ_v (vHat t₀)) := by
    rw [velInitMismatch_eq_neg_galOrthProj hMV vOS hΦv, Matrix.qNorm_neg]
    exact (Matrix.qNorm_mulVec_le_qOpNorm hMV _ _).trans
      (mul_le_of_le_one_left (Matrix.qNorm_nonneg M_V _) (qOpNorm_galOrthProj_le_one hMV hΦv))
  have he : Matrix.qNorm M_E (eneInitMismatch M_E eOS Φ_e (e t₀) (eHat t₀)) ≤
      Matrix.qNorm M_E (e t₀ - liftedField eOS Φ_e (eHat t₀)) := by
    rw [eneInitMismatch_eq_neg_galOrthProj hME eOS hΦe, Matrix.qNorm_neg]
    exact (Matrix.qNorm_mulVec_le_qOpNorm hME _ _).trans
      (mul_le_of_le_one_left (Matrix.qNorm_nonneg M_E _) (qOpNorm_galOrthProj_le_one hME hΦe))
  have hx : Matrix.qNorm 1 (posInitMismatch xOS Φ_x (x t₀) (xHat t₀)) ≤
      Matrix.qNorm 1 (x t₀ - liftedField xOS Φ_x (xHat t₀)) := by
    rw [posInitMismatch_eq_neg_orthProj xOS hΦx, Matrix.qNorm_neg]
    exact (qNorm_one_mulVec_le_l2OpNorm (Φ_x * Φ_xᵀ) _).trans
      (mul_le_of_le_one_left (Matrix.qNorm_nonneg 1 _) (l2_opNorm_qOrthProj_one_le_one hΦx))
  refine (sq_le_sq₀ (fullNorm_nonneg M_V M_E _) (fullNorm_nonneg M_V M_E _)).mp ?_
  rw [fullNorm_sq hMV.posSemidef hME.posSemidef, fullNorm_sq hMV.posSemidef hME.posSemidef,
    fullNormSq_eq_sum, fullNormSq_eq_sum]
  simp only [initMismatch_fst, initMismatch_snd_fst, initMismatch_snd_snd,
    contApproxError_fst, contApproxError_snd_fst, contApproxError_snd_snd,
    ← Matrix.qNorm_sq hMV.posSemidef, ← Matrix.qNorm_sq hME.posSemidef, ← Matrix.qNorm_sq h1]
  have hv2 := pow_le_pow_left₀ (Matrix.qNorm_nonneg M_V _) hv 2
  have he2 := pow_le_pow_left₀ (Matrix.qNorm_nonneg M_E _) he 2
  have hx2 := pow_le_pow_left₀ (Matrix.qNorm_nonneg 1 _) hx 2
  linarith

/-- Grönwall growth constant `C_1` from `\eqref{eq:error-eq-int5a}`. -/
noncomputable def aprioriErrorConst (M_V : Matrix (Fin N_V) (Fin N_V) ℝ)
    (M_E : Matrix (Fin N_E) (Fin N_E) ℝ) (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ)
    (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ) (K₁ K₂ : ℝ) : ℝ :=
  max (‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * ‖P₁‖ * K₁)
    (max (‖Matrix.posSemidefRpow (-1 / 2) M_E‖ * ‖P₂‖ * K₂) ‖Matrix.posSemidefRpow (-1 / 2) M_V‖)

/-- Definitional unfolding of `aprioriErrorConst`. -/
theorem aprioriErrorConst_def (M_V : Matrix (Fin N_V) (Fin N_V) ℝ)
    (M_E : Matrix (Fin N_E) (Fin N_E) ℝ) (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ)
    (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ) (K₁ K₂ : ℝ) :
    aprioriErrorConst M_V M_E P₁ P₂ K₁ K₂ =
      max (‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * ‖P₁‖ * K₁)
        (max (‖Matrix.posSemidefRpow (-1 / 2) M_E‖ * ‖P₂‖ * K₂)
          ‖Matrix.posSemidefRpow (-1 / 2) M_V‖) := by rfl

/-- Nonnegativity of `aprioriErrorConst`. -/
theorem aprioriErrorConst_nonneg (M_V : Matrix (Fin N_V) (Fin N_V) ℝ)
    (M_E : Matrix (Fin N_E) (Fin N_E) ℝ) (P₁ : Matrix (Fin N_V) (Fin N_V) ℝ)
    (P₂ : Matrix (Fin N_E) (Fin N_E) ℝ) (K₁ K₂ : ℝ) :
    0 ≤ aprioriErrorConst M_V M_E P₁ P₂ K₁ K₂ :=
  (norm_nonneg _).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Grönwall growth constant `C_2` from `\eqref{eq:error-eq-int4b}` (`pap_rev.tex`, line 1929). -/
noncomputable def aposterioriErrorConst
    (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (K₁ K₂ : ℝ) : ℝ :=
  max (‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * K₁)
    (max (‖Matrix.posSemidefRpow (-1 / 2) M_E‖ * K₂) ‖Matrix.posSemidefRpow (-1 / 2) M_V‖)

/-- Definitional unfolding of `aposterioriErrorConst`. -/
theorem aposterioriErrorConst_def
    (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (K₁ K₂ : ℝ) :
    aposterioriErrorConst M_V M_E K₁ K₂ =
      max (‖Matrix.posSemidefRpow (-1 / 2) M_V‖ * K₁)
        (max (‖Matrix.posSemidefRpow (-1 / 2) M_E‖ * K₂)
          ‖Matrix.posSemidefRpow (-1 / 2) M_V‖) := by rfl

/-- Nonnegativity of `aposterioriErrorConst`. -/
theorem aposterioriErrorConst_nonneg
    (M_V : Matrix (Fin N_V) (Fin N_V) ℝ) (M_E : Matrix (Fin N_E) (Fin N_E) ℝ)
    (K₁ K₂ : ℝ) : 0 ≤ aposterioriErrorConst M_V M_E K₁ K₂ :=
  (norm_nonneg _).trans ((le_max_right _ _).trans (le_max_right _ _))

end CoreDefs

end Papers.arxiv_2104_11404
