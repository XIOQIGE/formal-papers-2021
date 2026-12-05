module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Yu. Mehdiyeva, Y. T. Mehraliyev, E. I.
   Azizbayov, "Nonlinear inverse problem for identifying a coefficient of the lowest term in
   hyperbolic equation with nonlocal conditions", arXiv:2110.15578,
   https://arxiv.org/abs/2110.15578. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2110_15578.OperatorContraction

import PaperLib.Analysis.Fourier.SamarskiiIonkinSystem.BesselDecay
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2110_15578.Equivalence
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Operator A Priori Estimates and Contraction Mapping for `arXiv:2110.15578`

This module derives the componentwise and total a priori norm estimates `(27)–(32)`, self-mapping
estimate `(35)` on closed balls $K_R \subset E_T^3$ for $A(T) + 1 \le R \le A(T) + 2$, bilinear
and Lipschitz estimates `(36)`, and Banach fixed-point existence and uniqueness for the coupled
modal operator `phiOp` (`(20), (22)`) under `B(T) * (A(T) + 2)^2 < 1` for Mehdiyeva, Mehraliyev,
and Azizbayov (`arXiv:2110.15578v1`), verified under standard Lean axioms.

## Source correspondence

- Componentwise bounds `(27)–(32)`: `norm_phiZeroMode_le`, `norm_phiOddModes_le`,
  `norm_phiEvenModes_le`, `norm_phiTwo_le`, `norm_phiOne_le`, and `norm_phiOp_le`.
- Self-mapping `(35)`, Lipschitz bound `(36)`, and contraction fixed-point theorem for Theorem 2
  (`lines 697–714`): `phiOp_mapsTo_closedBall`, `norm_phiOp_sub_le_bilinear`, `norm_phiOp_sub_le`,
  `contractingWith_phiOp_restrict`, `modalOperatorSolution_unique_on_ball`, and
  `modalOperatorSolution_existsUnique_on_ball`.
-/

public section

namespace Papers.arxiv_2110_15578

open MeasureTheory Set
open scoped ENNReal NNReal

/-! ### 1. Auxiliary $\ell^2$ and Cauchy–Schwarz Sequence Helpers -/

private lemma lp_real_norm_eq_sqrt (v : lp (fun _ : ℕ ↦ ℝ) 2) (hv : ∀ k, 0 ≤ v k) :
    ‖v‖ = Real.sqrt (∑' k : ℕ, v k ^ 2) := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat,
    ← Real.sqrt_eq_rpow]
  congr 1; exact tsum_congr fun k ↦ by rw [Real.norm_of_nonneg (hv k), Real.rpow_two]

private lemma sqrt_tsum_add_sq_le {u v : ℕ → ℝ} (hu_nn : ∀ k, 0 ≤ u k)
    (hv_nn : ∀ k, 0 ≤ v k) (hu : Summable (fun k ↦ u k ^ 2))
    (hv : Summable (fun k ↦ v k ^ 2)) {C₁ C₂ : ℝ}
    (hC₁ : Real.sqrt (∑' k, u k ^ 2) ≤ C₁) (hC₂ : Real.sqrt (∑' k, v k ^ 2) ≤ C₂) :
    Summable (fun k ↦ (u k + v k) ^ 2) ∧ Real.sqrt (∑' k, (u k + v k) ^ 2) ≤ C₁ + C₂ := by
  have hs : Summable (fun k ↦ (u k + v k) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ by nlinarith [sq_nonneg (u k - v k)]) ((hu.add hv).mul_left 2)
  refine ⟨hs, ?_⟩
  let lu : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨u, memℓp_gen (by simpa [Real.norm_of_nonneg (hu_nn _)] using hu)⟩
  let lv : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨v, memℓp_gen (by simpa [Real.norm_of_nonneg (hv_nn _)] using hv)⟩
  have htri : ‖lu + lv‖ ≤ ‖lu‖ + ‖lv‖ := norm_add_le lu lv
  rw [lp_real_norm_eq_sqrt lu hu_nn, lp_real_norm_eq_sqrt lv hv_nn,
    lp_real_norm_eq_sqrt (lu + lv) (fun k ↦ add_nonneg (hu_nn k) (hv_nn k))] at htri
  exact htri.trans (add_le_add hC₁ hC₂)

private lemma modeSeq2_norm_le_comb3 {T : ℝ} (w u₁ u₂ u₃ : ModeSeq2 T) {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hpt : ∀ k : ℕ, ‖w k‖ ≤ c₁ * ‖u₁ k‖ + c₂ * ‖u₂ k‖ + c₃ * ‖u₃ k‖) :
    ‖w‖ ≤ c₁ * ‖u₁‖ + c₂ * ‖u₂‖ + c₃ * ‖u₃‖ := by
  let v : lp (fun _ : ℕ ↦ ℝ) 2 :=
    c₁ • lp.toNorm u₁ + c₂ • lp.toNorm u₂ + c₃ • lp.toNorm u₃
  have hw_le : ‖w‖ ≤ ‖v‖ := lp.norm_mono (by norm_num) fun k ↦ by
    have hvk : (v : ℕ → ℝ) k = c₁ * ‖u₁ k‖ + c₂ * ‖u₂ k‖ + c₃ * ‖u₃ k‖ := rfl
    have hnn : 0 ≤ c₁ * ‖u₁ k‖ + c₂ * ‖u₂ k‖ + c₃ * ‖u₃ k‖ := by positivity
    change ‖w k‖ ≤ ‖(v : ℕ → ℝ) k‖
    rw [hvk, Real.norm_of_nonneg hnn]
    exact hpt k
  have htri : ‖v‖ ≤ c₁ * ‖u₁‖ + c₂ * ‖u₂‖ + c₃ * ‖u₃‖ := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂,
        lp.norm_toNorm, lp.norm_toNorm]
    · rw [norm_smul, Real.norm_of_nonneg hc₃, lp.norm_toNorm]
  exact hw_le.trans htri

/-! ### 2. Componentwise and Total Operator Norm Bounds `(27)–(32)` -/

/-- Zero-mode operator norm estimate `(27)`: $\|\Phi_{1,0}(z)\|_{C[0, T]} \le A_1(T) +
B_1(T) \|a\| \|u\|$. -/
theorem norm_phiZeroMode_le {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (z : ET3Space T) :
    ‖phiZeroMode φ ψ hT hc1 hf z‖ ≤
      constA1 T δ₁ δ₂ φ ψ f + constB1 T δ₁ δ₂ * ‖ET3Space.a z‖ * ‖ET3Space.u z‖ := by
  obtain ⟨hδ₁, hδ₂, _⟩ := condC1_iff.mp hc1
  have h1 : 0 < 1 + δ₁ := by positivity
  have h2 : 0 < 1 + δ₂ := by positivity
  have h12 : 0 < (1 + δ₁) * (1 + δ₂) := by positivity
  have hφ_mem : MemLp φ 2 (volume.restrict (Set.Icc 0 1)) :=
    (condC2_iff.mp hφ).1.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Icc Subset.rfl 2
  have hψ_mem : MemLp ψ 2 (volume.restrict (Set.Icc 0 1)) :=
    (condC3_iff.mp hψ).1.continuousOn.memLp_restrict_of_subset_isCompact isCompact_Icc
      measurableSet_Icc Subset.rfl 2
  have hφ0 : |Fourier.samarskiiIonkinCoeff β φ 0| / (1 + δ₁) ≤
      2 / (1 + δ₁) * l2NormUnit φ := by
    have hb := abs_samarskiiIonkinCoeff_zero_le (β := β) hφ_mem
    calc |Fourier.samarskiiIonkinCoeff β φ 0| / (1 + δ₁)
        ≤ (2 * l2NormUnit φ) / (1 + δ₁) := div_le_div_of_nonneg_right hb h1.le
      _ = 2 / (1 + δ₁) * l2NormUnit φ := by ring
  have hψ0_bd : |Fourier.samarskiiIonkinCoeff β ψ 0| ≤ 2 * l2NormUnit ψ :=
    abs_samarskiiIonkinCoeff_zero_le (β := β) hψ_mem
  have hf_cont_c : ContinuousOn (fun τ ↦ Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) 0)
      (Set.Icc 0 T) := continuousOn_coeff_rect β (condC4_iff.mp hf).1 0
  have hu_cont_c : ContinuousOn (fun τ ↦ ET3Space.evalA z τ *
      Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval (ET3Space.u z) β x τ) 0)
      (Set.Icc 0 T) :=
    (ET3Space.continuousOn_evalA z).mul
      (continuousOn_coeff_rect β (B2Space3.continuousOn_eval (ET3Space.u z) β) 0)
  have h1i : IntervalIntegrable (fun τ ↦ |ET3Space.evalA z τ *
      Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval (ET3Space.u z) β x τ) 0|)
      volume 0 T :=
    (hu_cont_c.abs.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
  have h2i : IntervalIntegrable
      (fun τ ↦ |Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) 0|) volume 0 T :=
    (hf_cont_c.abs.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
  have hF_abs : ∫ τ in (0 : ℝ)..T,
      |modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 τ| ≤
      2 * Real.sqrt T * l2NormRect T (Function.uncurry f) +
        T * ‖ET3Space.a z‖ * ‖ET3Space.u z‖ := by
    have hsplit : ∫ τ in (0 : ℝ)..T,
        |modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 τ| ≤
        (∫ τ in (0 : ℝ)..T, |ET3Space.evalA z τ *
          Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval (ET3Space.u z) β x τ) 0|) +
        ∫ τ in (0 : ℝ)..T, |Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) 0| := by
      rw [← intervalIntegral.integral_add h1i h2i]
      refine intervalIntegral.integral_mono_on hT.le
        (((continuousOn_modalForcing_eval hf z 0).abs.mono
          (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable)
        (h1i.add h2i) fun τ _ ↦ ?_
      rw [modalForcing_def]; exact abs_add_le _ _
    have hu_int : ∫ τ in (0 : ℝ)..T, |ET3Space.evalA z τ *
        Fourier.samarskiiIonkinCoeff β (fun x ↦ B2Space3.eval (ET3Space.u z) β x τ) 0| ≤
        T * ‖ET3Space.a z‖ * ‖ET3Space.u z‖ := by
      have h0u : ‖B2Space3.zeroMode (ET3Space.u z)‖ ≤ ‖ET3Space.u z‖ := by
        rw [B2Space3.norm_eq]; linarith [norm_nonneg (B2Space3.oddModes (ET3Space.u z)),
          norm_nonneg (B2Space3.evenModes (ET3Space.u z))]
      have hmono := intervalIntegral.integral_mono_on hT.le h1i
        (intervalIntegrable_const (c := ‖ET3Space.a z‖ * ‖ET3Space.u z‖)) fun τ hτ ↦ by
          rw [abs_mul, ET3Space.evalA_of_mem_Icc z hτ, ← Real.norm_eq_abs]
          exact mul_le_mul (ContinuousMap.norm_coe_le_norm (ET3Space.a z) ⟨τ, hτ⟩)
            ((abs_coeff_eval_zero_le hβ (ET3Space.u z) hτ).trans h0u) (abs_nonneg _)
            (norm_nonneg _)
      simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_assoc] using hmono
    have hf_int : ∫ τ in (0 : ℝ)..T, |Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) 0| ≤
        2 * Real.sqrt T * l2NormRect T (Function.uncurry f) := by
      have hsq := (integral_abs_le_sqrt_mul_sqrt_sq hT hf_cont_c).trans
        (mul_le_mul_of_nonneg_left (sqrt_integral_coeff_zero_sq_le_of_condC4 hT hf)
          (Real.sqrt_nonneg T))
      linarith
    linarith
  have hnn : 0 ≤ constA1 T δ₁ δ₂ φ ψ f + constB1 T δ₁ δ₂ * ‖ET3Space.a z‖ * ‖ET3Space.u z‖ := by
    rw [constA1_def, constB1_def]
    have hl1 := l2NormUnit_nonneg φ; have hl2 := l2NormUnit_nonneg ψ
    have hl3 := l2NormRect_nonneg T (Function.uncurry f)
    positivity
  refine (ContinuousMap.norm_le _ hnn).mpr fun s ↦ ?_
  rw [Real.norm_eq_abs, phiZeroMode_apply, zeroModalRHS_def]
  have hpt_ψ : |((s.1 - δ₁ * (T - s.1)) / ((1 + δ₁) * (1 + δ₂))) *
      Fourier.samarskiiIonkinCoeff β ψ 0| ≤ 2 * T / (1 + δ₂) * l2NormUnit ψ := by
    have hnum : |s.1 - δ₁ * (T - s.1)| ≤ (1 + δ₁) * T := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg s.2.1, abs_mul, abs_of_nonneg hδ₁, abs_of_nonneg (sub_nonneg.mpr s.2.2)]
      nlinarith [s.2.1, s.2.2]
    rw [abs_mul, abs_div, abs_of_pos h12]
    calc (|s.1 - δ₁ * (T - s.1)| / ((1 + δ₁) * (1 + δ₂))) *
          |Fourier.samarskiiIonkinCoeff β ψ 0|
        ≤ ((1 + δ₁) * T / ((1 + δ₁) * (1 + δ₂))) * (2 * l2NormUnit ψ) :=
          mul_le_mul (div_le_div_of_nonneg_right hnum h12.le) hψ0_bd
            (abs_nonneg _) (by positivity)
      _ = 2 * T / (1 + δ₂) * l2NormUnit ψ := by field_simp [h1.ne', h2.ne']
  have hG_cont : Continuous (fun τ ↦ greenZero δ₁ δ₂ T s.1 τ) :=
    (continuous_greenZero hδ₁ hδ₂ T).comp (continuous_const.prodMk continuous_id)
  have hGg_int : IntervalIntegrable (fun τ ↦ greenZero δ₁ δ₂ T s.1 τ *
      modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 τ) volume 0 T :=
    ((hG_cont.continuousOn.mul (continuousOn_modalForcing_eval hf z 0)).mono
      (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
  have hF_int_abs : IntervalIntegrable (fun τ ↦
      ((1 + 3 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T / ((1 + δ₁) * (1 + δ₂))) *
        |modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 τ|)
      volume 0 T :=
    (((continuousOn_modalForcing_eval hf z 0).abs.mono
      (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable).const_mul _
  have hG_int_bd : |∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T s.1 τ *
      modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 τ| ≤
      ((1 + 3 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T / ((1 + δ₁) * (1 + δ₂))) *
        (2 * Real.sqrt T * l2NormRect T (Function.uncurry f) +
          T * ‖ET3Space.a z‖ * ‖ET3Space.u z‖) := by
    have h1 := (intervalIntegral.abs_integral_le_integral_abs hT.le).trans
      (intervalIntegral.integral_mono_on hT.le hGg_int.norm hF_int_abs fun τ hτ ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (abs_greenZero_le_corrected hδ₁ hδ₂ s.2 hτ)
          (abs_nonneg _))
    rw [intervalIntegral.integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hF_abs (by positivity))
  have htri : |Fourier.samarskiiIonkinCoeff β φ 0 / (1 + δ₁) +
      (s.1 - δ₁ * (T - s.1)) / ((1 + δ₁) * (1 + δ₂)) * Fourier.samarskiiIonkinCoeff β ψ 0 +
      ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T s.1 τ *
        modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 τ| ≤
      |Fourier.samarskiiIonkinCoeff β φ 0| / (1 + δ₁) +
        |((s.1 - δ₁ * (T - s.1)) / ((1 + δ₁) * (1 + δ₂))) *
          Fourier.samarskiiIonkinCoeff β ψ 0| +
        |∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T s.1 τ *
          modalForcing β f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) 0 τ| := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
    rw [abs_div, abs_of_pos h1]
  rw [constA1_def, constB1_def]
  calc _ ≤ 2 / (1 + δ₁) * l2NormUnit φ + 2 * T / (1 + δ₂) * l2NormUnit ψ +
          ((1 + 3 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T / ((1 + δ₁) * (1 + δ₂))) *
            (2 * Real.sqrt T * l2NormRect T (Function.uncurry f) +
              T * ‖ET3Space.a z‖ * ‖ET3Space.u z‖) := by linarith
    _ = _ := by ring

private lemma norm_phiOddModes_sharp_le {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (z : ET3Space T) :
    ‖phiOddModes hT hc1 hβ hφ hψ hf z‖ ≤
      2 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₂) *
          l2NormUnit (iteratedDerivWithin 3 φ (Set.Icc 0 1)) +
        2 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₁) *
          l2NormUnit (iteratedDerivWithin 2 ψ (Set.Icc 0 1)) +
        (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * 2 * Real.sqrt (2 * T) *
          l2NormRect T (fun p ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1) +
        (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * T * ‖ET3Space.a z‖ * ‖ET3Space.u z‖ := by
  let r := rhoBound δ₁ δ₂
  let s := 1 + 2 * r * (δ₁ + δ₂ + δ₁ * δ₂)
  obtain ⟨hδ₁, hδ₂, _⟩ := condC1_iff.mp hc1
  have hr_nn : 0 ≤ r := (rhoBound_pos hc1).le
  have hs_nn : 0 ≤ s := by positivity
  let a₁ : ℕ → ℝ := fun k ↦ r * (1 + δ₂) *
    |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 * Fourier.samarskiiIonkinCoeff β φ (2 * k + 1)|
  let a₂ : ℕ → ℝ := fun k ↦ r * (1 + δ₁) *
    |Fourier.samarskiiIonkinFreq (k + 1) ^ 2 * Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1)|
  let a₃ : ℕ → ℝ := fun k ↦ s * Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
    (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
      Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2)
  let a₄ : ℕ → ℝ := fun k ↦ s * T *
    (‖ET3Space.a z‖ * ‖B2Space3.oddModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1))
  have hpt : ∀ k : ℕ, ‖phiOddModes hT hc1 hβ hφ hψ hf z k‖ ≤ a₁ k + a₂ k + a₃ k + a₄ k :=
    fun k ↦ by
      have := Fourier.samarskiiIonkinFreq_succ_pos k
      have hnn : 0 ≤ a₁ k + a₂ k + a₃ k + a₄ k := by dsimp only [a₁, a₂, a₃, a₄]; positivity
      refine (ContinuousMap.norm_le _ hnn).mpr fun pt ↦ ?_
      rw [Real.norm_eq_abs, phiOddModes_apply, abs_mul,
        abs_of_nonneg (pow_nonneg (Fourier.samarskiiIonkinFreq_succ_pos k).le 3)]
      exact oddModalRHS_pt_bound hT hc1 hβ hf z k pt.1
  have hφe := condC2_modal_estimates hβ hφ
  have hψe := condC3_modal_estimates hβ hψ
  have hfe := condC4_odd_modal_l2_bound hT hf
  have hs₁ : Summable (fun k ↦ a₁ k ^ 2) := by
    simpa only [a₁, mul_pow, sq_abs] using hφe.1.1.mul_left _
  have hs₂ : Summable (fun k ↦ a₂ k ^ 2) := by
    simpa only [a₂, mul_pow, sq_abs] using hψe.1.1.mul_left _
  have hs₃ : Summable (fun k ↦ a₃ k ^ 2) := by
    have heq : (fun k ↦ a₃ k ^ 2) = fun k ↦ (s * Real.sqrt T) ^ 2 * ∫ τ in (0 : ℝ)..T,
        (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
          Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2 :=
      funext fun k ↦ by
        dsimp only [a₃]
        rw [mul_pow, Real.sq_sqrt (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)]
    rw [heq]; exact hfe.1.mul_left _
  have hdiv : Summable (fun k ↦ (‖B2Space3.oddModes (ET3Space.u z) k‖ /
      Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) := by
    have ho := (lp.memℓp (B2Space3.oddModes (ET3Space.u z))).summable
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at ho
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) ho
    have hlam1 : (1 : ℝ) ≤ Fourier.samarskiiIonkinFreq (k + 1) := by
      rw [Fourier.samarskiiIonkinFreq_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) k, Real.two_le_pi]
    exact pow_le_pow_left₀ (by positivity) (div_le_self (norm_nonneg _) hlam1) 2
  have hs₄ : Summable (fun k ↦ a₄ k ^ 2) := by
    have heq : (fun k ↦ a₄ k ^ 2) = fun k ↦ (s * T * ‖ET3Space.a z‖) ^ 2 *
        (‖B2Space3.oddModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 :=
      funext fun k ↦ by dsimp only [a₄]; ring
    rw [heq]; exact hdiv.mul_left _
  have ht₁ : Real.sqrt (∑' k, a₁ k ^ 2) ≤ 2 * Real.sqrt 2 * r * (1 + δ₂) *
      l2NormUnit (iteratedDerivWithin 3 φ (Set.Icc 0 1)) := by
    have heq : ∑' k, a₁ k ^ 2 = (r * (1 + δ₂)) ^ 2 * ∑' k,
        (Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
          Fourier.samarskiiIonkinCoeff β φ (2 * k + 1)) ^ 2 := by
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by dsimp only [a₁]; rw [mul_pow, sq_abs]
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    exact (mul_le_mul_of_nonneg_left hφe.2.1 (by positivity)).trans_eq (by ring)
  have ht₂ : Real.sqrt (∑' k, a₂ k ^ 2) ≤ 2 * Real.sqrt 2 * r * (1 + δ₁) *
      l2NormUnit (iteratedDerivWithin 2 ψ (Set.Icc 0 1)) := by
    have heq : ∑' k, a₂ k ^ 2 = (r * (1 + δ₁)) ^ 2 * ∑' k,
        (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
          Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1)) ^ 2 := by
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by dsimp only [a₂]; rw [mul_pow, sq_abs]
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    exact (mul_le_mul_of_nonneg_left hψe.2.1 (by positivity)).trans_eq (by ring)
  have ht₃ : Real.sqrt (∑' k, a₃ k ^ 2) ≤ s * 2 * Real.sqrt (2 * T) *
      l2NormRect T (fun p ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1) := by
    have heq : ∑' k, a₃ k ^ 2 = (s * Real.sqrt T) ^ 2 * ∑' k, ∫ τ in (0 : ℝ)..T,
        (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
          Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2 := by
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by
        dsimp only [a₃]
        rw [mul_pow, Real.sq_sqrt (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)]
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    calc s * Real.sqrt T * Real.sqrt (∑' k, ∫ τ in (0 : ℝ)..T,
          (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2)
        ≤ s * Real.sqrt T * (2 * Real.sqrt 2 * l2NormRect T
            (fun p ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1)) :=
          mul_le_mul_of_nonneg_left hfe.2 (by positivity)
      _ = s * 2 * (Real.sqrt 2 * Real.sqrt T) *
            l2NormRect T (fun p ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1) := by
          ring
      _ = _ := by rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have ht₄ : Real.sqrt (∑' k, a₄ k ^ 2) ≤ s * T * ‖ET3Space.a z‖ * ‖ET3Space.u z‖ := by
    have heq : ∑' k, a₄ k ^ 2 = (s * T * ‖ET3Space.a z‖) ^ 2 * ∑' k,
        (‖B2Space3.oddModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 := by
      rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by dsimp only [a₄]; ring
    have hu_odd : ‖B2Space3.oddModes (ET3Space.u z)‖ ≤ ‖ET3Space.u z‖ := by
      rw [B2Space3.norm_eq]; linarith [norm_nonneg (B2Space3.zeroMode (ET3Space.u z)),
        norm_nonneg (B2Space3.evenModes (ET3Space.u z))]
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    exact (mul_le_mul_of_nonneg_left
      ((norm_modeSeq2_div_freq_le _).trans hu_odd) (by positivity)).trans_eq (by ring)
  exact modeSeq2_norm_le_of_add4 (phiOddModes hT hc1 hβ hφ hψ hf z) hs₁ hs₂ hs₃ hs₄
    ht₁ ht₂ ht₃ ht₄ hpt (fun _ ↦ by dsimp only [a₁]; positivity)
    (fun _ ↦ by dsimp only [a₂]; positivity) (fun _ ↦ by dsimp only [a₃]; positivity)
    (fun k ↦ have := Fourier.samarskiiIonkinFreq_succ_pos k; by dsimp only [a₄]; positivity)

/-- Odd-mode operator norm estimate `(28)`: $\|\Phi_{1,\mathrm{odd}}(z)\|_{\ell^2} \le A_2(T) +
B_2(T) \|a\| \|u\|$. -/
theorem norm_phiOddModes_le {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (z : ET3Space T) :
    ‖phiOddModes hT hc1 hβ hφ hψ hf z‖ ≤
      constA2 T δ₁ δ₂ φ ψ f + constB2 T δ₁ δ₂ * ‖ET3Space.a z‖ * ‖ET3Space.u z‖ := by
  obtain ⟨hδ₁, hδ₂, _⟩ := condC1_iff.mp hc1
  have hr : 0 ≤ rhoBound δ₁ δ₂ := (rhoBound_pos hc1).le
  have hl1 := l2NormUnit_nonneg (iteratedDerivWithin 3 φ (Set.Icc 0 1))
  have hl2 := l2NormUnit_nonneg (iteratedDerivWithin 2 ψ (Set.Icc 0 1))
  have hl3 := l2NormRect_nonneg T
    (fun p ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1)
  have h1 := norm_phiOddModes_sharp_le hT hc1 hβ hφ hψ hf z
  rw [constA2_def, constB2_def]
  have hp1 : 0 ≤ Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₂) *
      l2NormUnit (iteratedDerivWithin 3 φ (Set.Icc 0 1)) := by positivity
  have hp2 : 0 ≤ Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₁) *
      l2NormUnit (iteratedDerivWithin 2 ψ (Set.Icc 0 1)) := by positivity
  have hp3 : 0 ≤ (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * Real.sqrt (2 * T) *
      l2NormRect T (fun p ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1) := by
    positivity
  have hp4 : 0 ≤ (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * T * ‖ET3Space.a z‖ *
      ‖ET3Space.u z‖ := by positivity
  linarith

/-- Even-mode operator norm estimate `(29)`: $\|\Phi_{1,\mathrm{even}}(z)\|_{\ell^2} \le A_3(T) +
B_3(T) \|a\| \|u\|$. -/
theorem norm_phiEvenModes_le {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (z : ET3Space T) :
    ‖phiEvenModes hT hc1 hβ hφ hψ hf z‖ ≤
      constA3 T δ₁ δ₂ β φ ψ f + constB3 T δ₁ δ₂ β * ‖ET3Space.a z‖ * ‖ET3Space.u z‖ := by
  let r := rhoBound δ₁ δ₂
  let p := Fourier.samarskiiIonkinP β
  let q := Fourier.samarskiiIonkinQ β
  let p2 := |2 * p|
  let s := 1 + 2 * r * (δ₁ + δ₂ + δ₁ * δ₂)
  obtain ⟨hδ₁, hδ₂, _⟩ := condC1_iff.mp hc1
  have hr_nn : 0 ≤ r := (rhoBound_pos hc1).le
  have hr1 : 0 ≤ rhoOne δ₁ δ₂ T := rhoOne_nonneg hT.le hδ₁ hδ₂
  have hr2 : 0 ≤ rhoTwo δ₁ δ₂ T := rhoTwo_nonneg hT.le hδ₁ hδ₂
  have hs_nn : 0 ≤ s := by positivity
  have hp2_nn : 0 ≤ p2 := abs_nonneg _
  let a₁ : ℕ → ℝ := fun k ↦ r * (1 + δ₂) *
      |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 * Fourier.samarskiiIonkinCoeff β φ (2 * k + 2)| +
    p2 * rhoOne δ₁ δ₂ T *
      |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 * Fourier.samarskiiIonkinCoeff β φ (2 * k + 1)|
  let a₂ : ℕ → ℝ := fun k ↦ r * (1 + δ₁) *
      |Fourier.samarskiiIonkinFreq (k + 1) ^ 2 * Fourier.samarskiiIonkinCoeff β ψ (2 * k + 2)| +
    p2 * rhoTwo δ₁ δ₂ T *
      |Fourier.samarskiiIonkinFreq (k + 1) ^ 2 * Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1)|
  let a₃ : ℕ → ℝ := fun k ↦ s * Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
      (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
        Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 2)) ^ 2) +
    p2 * s ^ 2 * T * Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
      (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
        Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2)
  let a₄ : ℕ → ℝ := fun k ↦ s * T * ‖ET3Space.a z‖ *
    (‖B2Space3.evenModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1) +
      p2 * s * T * (‖B2Space3.oddModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1)))
  have hpt : ∀ k : ℕ, ‖phiEvenModes hT hc1 hβ hφ hψ hf z k‖ ≤ a₁ k + a₂ k + a₃ k + a₄ k :=
    fun k ↦ by
      have := Fourier.samarskiiIonkinFreq_succ_pos k
      have hnn : 0 ≤ a₁ k + a₂ k + a₃ k + a₄ k := by dsimp only [a₁, a₂, a₃, a₄, p2, s]; positivity
      refine (ContinuousMap.norm_le _ hnn).mpr fun pt ↦ ?_
      rw [Real.norm_eq_abs, phiEvenModes_apply, abs_mul,
        abs_of_nonneg (pow_nonneg (Fourier.samarskiiIonkinFreq_succ_pos k).le 3)]
      exact evenModalRHS_pt_bound hT hc1 hβ hf z k pt.2
  have hφe := condC2_modal_estimates hβ hφ
  have hψe := condC3_modal_estimates hβ hψ
  have hfo := condC4_odd_modal_l2_bound hT hf
  have hfe := condC4_even_modal_l2_bound hT hβ hf
  have h2rt2_le_8 : 2 * Real.sqrt 2 ≤ 8 := by
    have hsq : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have h1_le_2rt2 : 1 ≤ 2 * Real.sqrt 2 := by
    have hsq : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hm₁ := sqrt_tsum_add_sq_le
    (u := fun k ↦ r * (1 + δ₂) *
      |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 * Fourier.samarskiiIonkinCoeff β φ (2 * k + 2)|)
    (v := fun k ↦ p2 * rhoOne δ₁ δ₂ T *
      |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 * Fourier.samarskiiIonkinCoeff β φ (2 * k + 1)|)
    (C₁ := 8 * r * (1 + δ₂) * l2NormUnit (fun x ↦
      iteratedDerivWithin 3 φ (Set.Icc 0 1) x * (1 - q - p * x) -
        3 * p * iteratedDerivWithin 2 φ (Set.Icc 0 1) x))
    (C₂ := p2 * (8 * rhoOne δ₁ δ₂ T * l2NormUnit (iteratedDerivWithin 3 φ (Set.Icc 0 1))))
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (by
      have heq : (fun k ↦ (r * (1 + δ₂) * |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
          Fourier.samarskiiIonkinCoeff β φ (2 * k + 2)|) ^ 2) = fun k ↦ (r * (1 + δ₂)) ^ 2 *
          (Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
            Fourier.samarskiiIonkinCoeff β φ (2 * (k + 1))) ^ 2 :=
        funext fun k ↦ by rw [show 2 * (k + 1) = 2 * k + 2 by omega, mul_pow, sq_abs]
      rw [heq]; exact hφe.1.2.mul_left _)
    (by simpa only [mul_pow, sq_abs] using hφe.1.1.mul_left _)
    (by
      have heq : ∑' k, (r * (1 + δ₂) * |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
          Fourier.samarskiiIonkinCoeff β φ (2 * k + 2)|) ^ 2 = (r * (1 + δ₂)) ^ 2 * ∑' k,
          (Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
            Fourier.samarskiiIonkinCoeff β φ (2 * (k + 1))) ^ 2 := by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, mul_pow, sq_abs]
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      exact (mul_le_mul_of_nonneg_left hφe.2.2 (by positivity)).trans (by
        calc r * (1 + δ₂) * (2 * Real.sqrt 2 * l2NormUnit _)
            = (2 * Real.sqrt 2) * (r * (1 + δ₂) * l2NormUnit _) := by ring
          _ ≤ 8 * (r * (1 + δ₂) * l2NormUnit _) :=
              mul_le_mul_of_nonneg_right h2rt2_le_8
                (mul_nonneg (mul_nonneg hr_nn (by positivity)) (l2NormUnit_nonneg _))
          _ = 8 * r * (1 + δ₂) * l2NormUnit _ := by ring))
    (by
      have heq : ∑' k, (p2 * rhoOne δ₁ δ₂ T * |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
          Fourier.samarskiiIonkinCoeff β φ (2 * k + 1)|) ^ 2 = (p2 * rhoOne δ₁ δ₂ T) ^ 2 *
          ∑' k, (Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
            Fourier.samarskiiIonkinCoeff β φ (2 * k + 1)) ^ 2 := by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [mul_pow, sq_abs]
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      exact (mul_le_mul_of_nonneg_left hφe.2.1 (by positivity)).trans (by
        calc p2 * rhoOne δ₁ δ₂ T * (2 * Real.sqrt 2 * l2NormUnit _)
            = (2 * Real.sqrt 2) * (p2 * rhoOne δ₁ δ₂ T * l2NormUnit _) := by ring
          _ ≤ 8 * (p2 * rhoOne δ₁ δ₂ T * l2NormUnit _) :=
              mul_le_mul_of_nonneg_right h2rt2_le_8
                (mul_nonneg (mul_nonneg hp2_nn hr1) (l2NormUnit_nonneg _))
          _ = p2 * (8 * rhoOne δ₁ δ₂ T * l2NormUnit _) := by ring))
  have hm₂ := sqrt_tsum_add_sq_le
    (u := fun k ↦ r * (1 + δ₁) *
      |Fourier.samarskiiIonkinFreq (k + 1) ^ 2 * Fourier.samarskiiIonkinCoeff β ψ (2 * k + 2)|)
    (v := fun k ↦ p2 * rhoTwo δ₁ δ₂ T *
      |Fourier.samarskiiIonkinFreq (k + 1) ^ 2 * Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1)|)
    (C₁ := 8 * r * (1 + δ₁) * l2NormUnit (fun x ↦
      iteratedDerivWithin 2 ψ (Set.Icc 0 1) x * (1 - q - p * x) -
        2 * p * derivWithin ψ (Set.Icc 0 1) x))
    (C₂ := p2 * (8 * rhoTwo δ₁ δ₂ T * l2NormUnit (iteratedDerivWithin 2 ψ (Set.Icc 0 1))))
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (by
      have heq : (fun k ↦ (r * (1 + δ₁) * |Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
          Fourier.samarskiiIonkinCoeff β ψ (2 * k + 2)|) ^ 2) = fun k ↦ (r * (1 + δ₁)) ^ 2 *
          (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            Fourier.samarskiiIonkinCoeff β ψ (2 * (k + 1))) ^ 2 :=
        funext fun k ↦ by rw [show 2 * (k + 1) = 2 * k + 2 by omega, mul_pow, sq_abs]
      rw [heq]; exact hψe.1.2.mul_left _)
    (by simpa only [mul_pow, sq_abs] using hψe.1.1.mul_left _)
    (by
      have heq : ∑' k, (r * (1 + δ₁) * |Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
          Fourier.samarskiiIonkinCoeff β ψ (2 * k + 2)|) ^ 2 = (r * (1 + δ₁)) ^ 2 * ∑' k,
          (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            Fourier.samarskiiIonkinCoeff β ψ (2 * (k + 1))) ^ 2 := by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega, mul_pow, sq_abs]
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      exact (mul_le_mul_of_nonneg_left hψe.2.2 (by positivity)).trans (by
        calc r * (1 + δ₁) * (2 * Real.sqrt 2 * l2NormUnit _)
            = (2 * Real.sqrt 2) * (r * (1 + δ₁) * l2NormUnit _) := by ring
          _ ≤ 8 * (r * (1 + δ₁) * l2NormUnit _) :=
              mul_le_mul_of_nonneg_right h2rt2_le_8
                (mul_nonneg (mul_nonneg hr_nn (by positivity)) (l2NormUnit_nonneg _))
          _ = 8 * r * (1 + δ₁) * l2NormUnit _ := by ring))
    (by
      have heq : ∑' k, (p2 * rhoTwo δ₁ δ₂ T * |Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
          Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1)|) ^ 2 = (p2 * rhoTwo δ₁ δ₂ T) ^ 2 *
          ∑' k, (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            Fourier.samarskiiIonkinCoeff β ψ (2 * k + 1)) ^ 2 := by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by rw [mul_pow, sq_abs]
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      exact (mul_le_mul_of_nonneg_left hψe.2.1 (by positivity)).trans (by
        calc p2 * rhoTwo δ₁ δ₂ T * (2 * Real.sqrt 2 * l2NormUnit _)
            = (2 * Real.sqrt 2) * (p2 * rhoTwo δ₁ δ₂ T * l2NormUnit _) := by ring
          _ ≤ 8 * (p2 * rhoTwo δ₁ δ₂ T * l2NormUnit _) :=
              mul_le_mul_of_nonneg_right h2rt2_le_8
                (mul_nonneg (mul_nonneg hp2_nn hr2) (l2NormUnit_nonneg _))
          _ = p2 * (8 * rhoTwo δ₁ δ₂ T * l2NormUnit _) := by ring))
  have hm₃ := sqrt_tsum_add_sq_le
    (u := fun k ↦ s * Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
      (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
        Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 2)) ^ 2))
    (v := fun k ↦ p2 * s ^ 2 * T * Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
      (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
        Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2))
    (C₁ := 8 * s * Real.sqrt T * l2NormRect T (fun p' ↦
      iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1 * (1 - q - p * p'.1) -
        2 * p * derivWithin (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1))
    (C₂ := p2 * (8 * s ^ 2 * T * Real.sqrt T *
      l2NormRect T (fun p' ↦ iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1)))
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (by
      have heq : (fun k ↦ (s * Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
          (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 2)) ^ 2)) ^ 2) =
          fun k ↦ (s * Real.sqrt T) ^ 2 * ∫ τ in (0 : ℝ)..T,
            (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
              Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 2)) ^ 2 :=
        funext fun k ↦ by
          rw [mul_pow, Real.sq_sqrt (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)]
      rw [heq]; exact hfe.1.mul_left _)
    (by
      have heq : (fun k ↦ (p2 * s ^ 2 * T * Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
          (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2)) ^ 2) =
          fun k ↦ (p2 * s ^ 2 * T * Real.sqrt T) ^ 2 * ∫ τ in (0 : ℝ)..T,
            (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
              Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2 :=
        funext fun k ↦ by
          rw [mul_pow, Real.sq_sqrt (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)]
      rw [heq]; exact hfo.1.mul_left _)
    (by
      have heq : ∑' k, (s * Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
          (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 2)) ^ 2)) ^ 2 =
          (s * Real.sqrt T) ^ 2 * ∑' k, ∫ τ in (0 : ℝ)..T,
            (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
              Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 2)) ^ 2 := by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by
          rw [mul_pow, Real.sq_sqrt (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)]
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      exact (mul_le_mul_of_nonneg_left hfe.2 (by positivity)).trans (by
        calc s * Real.sqrt T * (2 * Real.sqrt 2 * l2NormRect T _)
            = (2 * Real.sqrt 2) * (s * Real.sqrt T * l2NormRect T _) := by ring
          _ ≤ 8 * (s * Real.sqrt T * l2NormRect T _) :=
              mul_le_mul_of_nonneg_right h2rt2_le_8
                (mul_nonneg (mul_nonneg hs_nn (Real.sqrt_nonneg _)) (l2NormRect_nonneg T _))
          _ = 8 * s * Real.sqrt T * l2NormRect T _ := by ring))
    (by
      have heq : ∑' k, (p2 * s ^ 2 * T * Real.sqrt T * Real.sqrt (∫ τ in (0 : ℝ)..T,
          (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2)) ^ 2 =
          (p2 * s ^ 2 * T * Real.sqrt T) ^ 2 * ∑' k, ∫ τ in (0 : ℝ)..T,
            (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
              Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2 := by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by
          rw [mul_pow, Real.sq_sqrt (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)]
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      exact (mul_le_mul_of_nonneg_left hfo.2 (by positivity)).trans (by
        calc p2 * s ^ 2 * T * Real.sqrt T * (2 * Real.sqrt 2 * l2NormRect T _)
            = (2 * Real.sqrt 2) * (p2 * s ^ 2 * T * Real.sqrt T * l2NormRect T _) := by ring
          _ ≤ 8 * (p2 * s ^ 2 * T * Real.sqrt T * l2NormRect T _) :=
              mul_le_mul_of_nonneg_right h2rt2_le_8
                (mul_nonneg (by positivity) (l2NormRect_nonneg T _))
          _ = p2 * (8 * s ^ 2 * T * Real.sqrt T * l2NormRect T _) := by ring))
  have hdiv_sq : ∀ w : ModeSeq2 T,
      Summable (fun k ↦ (‖w k‖ / Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) := fun w ↦ by
    have ho := (lp.memℓp w).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at ho
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) ho
    have hlam1 : (1 : ℝ) ≤ Fourier.samarskiiIonkinFreq (k + 1) := by
      rw [Fourier.samarskiiIonkinFreq_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) k, Real.two_le_pi]
    exact pow_le_pow_left₀ (by positivity) (div_le_self (norm_nonneg _) hlam1) 2
  have hm₄ := sqrt_tsum_add_sq_le
    (u := fun k ↦ s * T * ‖ET3Space.a z‖ *
      (‖B2Space3.evenModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1)))
    (v := fun k ↦ s * T * ‖ET3Space.a z‖ * (p2 * s * T *
      (‖B2Space3.oddModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1))))
    (C₁ := 2 * Real.sqrt 2 * s * T * ‖ET3Space.a z‖ * ‖ET3Space.u z‖)
    (C₂ := p2 * (2 * Real.sqrt 2 * s ^ 2 * T ^ 2) * ‖ET3Space.a z‖ * ‖ET3Space.u z‖)
    (fun k ↦ have := Fourier.samarskiiIonkinFreq_succ_pos k; by positivity)
    (fun k ↦ have := Fourier.samarskiiIonkinFreq_succ_pos k; by positivity)
    (by
      have heq : (fun k ↦ (s * T * ‖ET3Space.a z‖ * (‖B2Space3.evenModes (ET3Space.u z) k‖ /
          Fourier.samarskiiIonkinFreq (k + 1))) ^ 2) =
          fun k ↦ (s * T * ‖ET3Space.a z‖) ^ 2 * (‖B2Space3.evenModes (ET3Space.u z) k‖ /
            Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 := funext fun k ↦ by ring
      rw [heq]; exact (hdiv_sq _).mul_left _)
    (by
      have heq : (fun k ↦ (s * T * ‖ET3Space.a z‖ * (p2 * s * T *
          (‖B2Space3.oddModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1)))) ^ 2) =
          fun k ↦ (s * T * ‖ET3Space.a z‖ * (p2 * s * T)) ^ 2 *
            (‖B2Space3.oddModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 :=
        funext fun k ↦ by ring
      rw [heq]; exact (hdiv_sq _).mul_left _)
    (by
      have hu_even : ‖B2Space3.evenModes (ET3Space.u z)‖ ≤ ‖ET3Space.u z‖ := by
        rw [B2Space3.norm_eq]; linarith [norm_nonneg (B2Space3.zeroMode (ET3Space.u z)),
          norm_nonneg (B2Space3.oddModes (ET3Space.u z))]
      have heq : ∑' k, (s * T * ‖ET3Space.a z‖ * (‖B2Space3.evenModes (ET3Space.u z) k‖ /
          Fourier.samarskiiIonkinFreq (k + 1))) ^ 2 = (s * T * ‖ET3Space.a z‖) ^ 2 * ∑' k,
          (‖B2Space3.evenModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 := by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      exact (mul_le_mul_of_nonneg_left ((norm_modeSeq2_div_freq_le _).trans hu_even)
        (by positivity)).trans (by
          calc s * T * ‖ET3Space.a z‖ * ‖ET3Space.u z‖
              = 1 * (s * T * ‖ET3Space.a z‖ * ‖ET3Space.u z‖) := by ring
            _ ≤ (2 * Real.sqrt 2) * (s * T * ‖ET3Space.a z‖ * ‖ET3Space.u z‖) :=
                mul_le_mul_of_nonneg_right h1_le_2rt2 (by positivity)
            _ = 2 * Real.sqrt 2 * s * T * ‖ET3Space.a z‖ * ‖ET3Space.u z‖ := by ring))
    (by
      have hu_odd : ‖B2Space3.oddModes (ET3Space.u z)‖ ≤ ‖ET3Space.u z‖ := by
        rw [B2Space3.norm_eq]; linarith [norm_nonneg (B2Space3.zeroMode (ET3Space.u z)),
          norm_nonneg (B2Space3.evenModes (ET3Space.u z))]
      have heq : ∑' k, (s * T * ‖ET3Space.a z‖ * (p2 * s * T *
          (‖B2Space3.oddModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1)))) ^ 2 =
          (s * T * ‖ET3Space.a z‖ * (p2 * s * T)) ^ 2 * ∑' k,
            (‖B2Space3.oddModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 := by
        rw [← tsum_mul_left]; exact tsum_congr fun k ↦ by ring
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      exact (mul_le_mul_of_nonneg_left ((norm_modeSeq2_div_freq_le _).trans hu_odd)
        (by positivity)).trans (by
          calc s * T * ‖ET3Space.a z‖ * (p2 * s * T) * ‖ET3Space.u z‖
              = 1 * (p2 * (s ^ 2 * T ^ 2) * ‖ET3Space.a z‖ * ‖ET3Space.u z‖) := by ring
            _ ≤ (2 * Real.sqrt 2) * (p2 * (s ^ 2 * T ^ 2) * ‖ET3Space.a z‖ * ‖ET3Space.u z‖) :=
                mul_le_mul_of_nonneg_right h1_le_2rt2 (by positivity)
            _ = p2 * (2 * Real.sqrt 2 * s ^ 2 * T ^ 2) * ‖ET3Space.a z‖ * ‖ET3Space.u z‖ := by
                ring))
  have ha₄_eq : (fun k ↦ a₄ k ^ 2) = fun k ↦ (s * T * ‖ET3Space.a z‖ *
      (‖B2Space3.evenModes (ET3Space.u z) k‖ / Fourier.samarskiiIonkinFreq (k + 1)) +
      s * T * ‖ET3Space.a z‖ * (p2 * s * T * (‖B2Space3.oddModes (ET3Space.u z) k‖ /
        Fourier.samarskiiIonkinFreq (k + 1)))) ^ 2 := funext fun k ↦ by dsimp only [a₄]; ring
  have hm₄_tsum : Real.sqrt (∑' k, a₄ k ^ 2) ≤
      (2 * Real.sqrt 2 * s * T + p2 * (2 * Real.sqrt 2 * s ^ 2 * T ^ 2)) *
        ‖ET3Space.a z‖ * ‖ET3Space.u z‖ := by
    rw [ha₄_eq]; exact hm₄.2.trans_eq (by ring)
  have hraw := modeSeq2_norm_le_of_add4 (phiEvenModes hT hc1 hβ hφ hψ hf z)
    hm₁.1 hm₂.1 hm₃.1 (ha₄_eq ▸ hm₄.1) hm₁.2 hm₂.2 hm₃.2 hm₄_tsum hpt
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    (fun k ↦ have := Fourier.samarskiiIonkinFreq_succ_pos k; by dsimp only [a₄]; positivity)
  rw [constA3_def, constB3_def]
  exact hraw.trans_eq (by dsimp only [r, p, q, p2, s]; ring)

/-- Coefficient-recovery operator norm estimate `(30)`: $\|\Phi_2(z)\|_{C[0, T]} \le A_4(T) +
B_4(T) \|a\| \|u\|$. -/
theorem norm_phiTwo_le {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h) (z : ET3Space T) :
    ‖phiTwo hT hc1 hβ hφ hψ hf hh z‖ ≤
      constA4 T δ₁ δ₂ φ ψ h f + constB4 T δ₁ δ₂ h * ‖ET3Space.a z‖ * ‖ET3Space.u z‖ := by
  let w := phiOddModes hT hc1 hβ hφ hψ hf z
  obtain ⟨hhC2, hhne⟩ := condC5_iff.mp hh
  have hh2_cont : ContinuousOn (iteratedDerivWithin 2 h (Set.Icc 0 T)) (Set.Icc 0 T) :=
    hhC2.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hT)
  have hf_half_cont : ContinuousOn (fun t ↦ f (1 / 2) t) (Set.Icc 0 T) := by
    have hfc := (condC4_iff.mp hf).1; rw [rectDomain_def] at hfc
    exact hfc.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦
      ⟨⟨by norm_num, by norm_num⟩, ht⟩
  have hhinv_cont : ContinuousOn (fun t ↦ (h t)⁻¹) (Set.Icc 0 T) := hhC2.continuousOn.inv₀ hhne
  have htsum_pt : ∀ s : Set.Icc (0 : ℝ) T,
      |∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
        oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k s.1| ≤
      Real.sqrt (∑' k : ℕ, 1 / Fourier.samarskiiIonkinFreq (k + 1) ^ 2) * ‖w‖ := fun s ↦ by
    have hbd : ∀ k : ℕ, ‖(-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
        oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k s.1‖ ≤
        ‖w k‖ / Fourier.samarskiiIonkinFreq (k + 1) := fun k ↦ by
      have hlam_pos := Fourier.samarskiiIonkinFreq_succ_pos k
      have hwt : |w k s| ≤ ‖w k‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm (w k) s
      rw [phiOddModes_apply] at hwt
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_of_pos hlam_pos]
      have hid : Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
          |oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β)
            (ET3Space.evalA z) k s.1| =
          |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
            oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β)
              (ET3Space.evalA z) k s.1| / Fourier.samarskiiIonkinFreq (k + 1) := by
        rw [abs_mul, abs_pow, abs_of_pos hlam_pos]; field_simp [hlam_pos.ne']
      rw [hid]; exact div_le_div_of_nonneg_right hwt hlam_pos.le
    have hs_abs : Summable (fun k : ℕ ↦
        ‖(-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
          oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β)
            (ET3Space.evalA z) k s.1‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd (ModeSeq2.summable_norm_div_freq w)
    exact (norm_tsum_le_tsum_norm hs_abs).trans
      ((Summable.tsum_le_tsum hbd hs_abs (ModeSeq2.summable_norm_div_freq w)).trans
        (ModeSeq2.tsum_norm_div_freq_le w))
  have hnn : 0 ≤ constA4 T δ₁ δ₂ φ ψ h f + constB4 T δ₁ δ₂ h * ‖ET3Space.a z‖ * ‖ET3Space.u z‖ := by
    have hr : 0 ≤ rhoBound δ₁ δ₂ := (rhoBound_pos hc1).le
    have hδ₁ : 0 ≤ δ₁ := (condC1_iff.mp hc1).1; have hδ₂ : 0 ≤ δ₂ := (condC1_iff.mp hc1).2.1
    have hs1 := supNormIcc_nonneg T (fun t ↦ (h t)⁻¹)
    have hs2 := supNormIcc_nonneg T (fun t ↦ iteratedDerivWithin 2 h (Set.Icc 0 T) t - f (1 / 2) t)
    have hl1 := l2NormUnit_nonneg (iteratedDerivWithin 3 φ (Set.Icc 0 1))
    have hl2 := l2NormUnit_nonneg (iteratedDerivWithin 2 ψ (Set.Icc 0 1))
    have hl3 := l2NormRect_nonneg T
      (fun p ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1)
    rw [constA4_def, constB4_def]; positivity
  refine (ContinuousMap.norm_le _ hnn).mpr fun s ↦ ?_
  rw [Real.norm_eq_abs, phiTwo_apply, coeffRecoveryRHS_def, abs_mul]
  have hinv_le : |(h s.1)⁻¹| ≤ supNormIcc T (fun t ↦ (h t)⁻¹) := abs_le_supNormIcc hhinv_cont s.2
  have hhf_le : |iteratedDerivWithin 2 h (Set.Icc 0 T) s.1 - f (1 / 2) s.1| ≤
      supNormIcc T (fun t ↦ iteratedDerivWithin 2 h (Set.Icc 0 T) t - f (1 / 2) t) :=
    abs_le_supNormIcc (hh2_cont.sub hf_half_cont) s.2
  have hbracket : |iteratedDerivWithin 2 h (Set.Icc 0 T) s.1 - f (1 / 2) s.1 + (1 / 2) * ∑' k,
      (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
        oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k s.1| ≤
      supNormIcc T (fun t ↦ iteratedDerivWithin 2 h (Set.Icc 0 T) t - f (1 / 2) t) +
        (1 / 2) * Real.sqrt (∑' k : ℕ, 1 / Fourier.samarskiiIonkinFreq (k + 1) ^ 2) *
          (2 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₂) *
              l2NormUnit (iteratedDerivWithin 3 φ (Set.Icc 0 1)) +
            2 * Real.sqrt 2 * rhoBound δ₁ δ₂ * (1 + δ₁) *
              l2NormUnit (iteratedDerivWithin 2 ψ (Set.Icc 0 1)) +
            (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * 2 * Real.sqrt (2 * T) *
              l2NormRect T (fun p ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1) +
            (1 + 2 * rhoBound δ₁ δ₂ * (δ₁ + δ₂ + δ₁ * δ₂)) * T *
              ‖ET3Space.a z‖ * ‖ET3Space.u z‖) := by
    refine (abs_add_le _ _).trans (add_le_add hhf_le ?_)
    rw [abs_mul, (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2) : |(1 / 2 : ℝ)| = 1 / 2)]
    calc (1 / 2) * |∑' k, _|
        ≤ (1 / 2) * (Real.sqrt (∑' k, 1 / Fourier.samarskiiIonkinFreq (k + 1) ^ 2) * ‖w‖) :=
          mul_le_mul_of_nonneg_left (htsum_pt s) (by norm_num)
      _ ≤ (1 / 2) * (Real.sqrt (∑' k, 1 / Fourier.samarskiiIonkinFreq (k + 1) ^ 2) * _) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (norm_phiOddModes_sharp_le hT hc1 hβ hφ hψ hf z) (Real.sqrt_nonneg _)) (by norm_num)
      _ = _ := by ring
  rw [constA4_def, constB4_def]
  calc |(h s.1)⁻¹| * |_ + _|
      ≤ supNormIcc T (fun t ↦ (h t)⁻¹) * _ :=
        mul_le_mul hinv_le hbracket (abs_nonneg _) (supNormIcc_nonneg T _)
    _ = _ := by ring

/-- First operator component bound `(31)`: $\|\Phi_1(z)\|_{B_{2,T}^3} \le A_5(T) +
B_5(T) \|a\| \|u\|$. -/
theorem norm_phiOne_le {T δ₁ δ₂ β : ℝ} {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (z : ET3Space T) :
    ‖phiOne hT hc1 hβ hφ hψ hf z‖ ≤
      constA5 T δ₁ δ₂ β φ ψ f + constB5 T δ₁ δ₂ β * ‖ET3Space.a z‖ * ‖ET3Space.u z‖ := by
  rw [phiOne_def, B2Space3.norm_eq, B2Space3.zeroMode_mk', B2Space3.oddModes_mk',
    B2Space3.evenModes_mk', constA5_def, constB5_def]
  linarith [norm_phiZeroMode_le hT hc1 hβ hφ hψ hf z,
    norm_phiOddModes_le hT hc1 hβ hφ hψ hf z,
    norm_phiEvenModes_le hT hc1 hβ hφ hψ hf z]

/-- Total operator a priori norm bound `(32)`: $\|\Phi(z)\|_{E_T^3} \le A(T) +
B(T) \|a\| \|u\|$. -/
theorem norm_phiOp_le {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h) (z : ET3Space T) :
    ‖phiOp hT hc1 hβ hφ hψ hf hh z‖ ≤
      constA T δ₁ δ₂ β φ ψ h f + constB T δ₁ δ₂ β h * ‖ET3Space.a z‖ * ‖ET3Space.u z‖ := by
  rw [phiOp_def, ET3Space.norm_eq, ET3Space.u_mk', ET3Space.a_mk', constA_def, constB_def]
  linarith [norm_phiOne_le hT hc1 hβ hφ hψ hf z, norm_phiTwo_le hT hc1 hβ hφ hψ hf hh z]

/-! ### 3. Self-Mapping `(35)`, Lipschitz Contraction `(36)`, and Fixed Point Theorem -/

/-- Self-mapping `(35)`: under `B(T) * (A(T) + 2)^2 < 1` and `A(T) + 1 ≤ R ≤ A(T) + 2`,
`phiOp` maps the closed ball `Metric.closedBall 0 R` into itself. -/
theorem phiOp_mapsTo_closedBall {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h)
    (hsmall : constB T δ₁ δ₂ β h * (constA T δ₁ δ₂ β φ ψ h f + 2) ^ 2 < 1)
    {R : ℝ} (hR_lb : constA T δ₁ δ₂ β φ ψ h f + 1 ≤ R)
    (hR_ub : R ≤ constA T δ₁ δ₂ β φ ψ h f + 2) :
    Set.MapsTo (phiOp hT hc1 hβ hφ hψ hf hh)
      (Metric.closedBall (0 : ET3Space T) R) (Metric.closedBall (0 : ET3Space T) R) := by
  intro z hz
  rw [ET3Space.mem_closedBall_zero_iff] at hz ⊢
  have hu_le : ‖ET3Space.u z‖ ≤ constA T δ₁ δ₂ β φ ψ h f + 2 := by
    have : ‖ET3Space.u z‖ ≤ ‖z‖ := by rw [ET3Space.norm_eq]; linarith [norm_nonneg (ET3Space.a z)]
    linarith
  have ha_le : ‖ET3Space.a z‖ ≤ constA T δ₁ δ₂ β φ ψ h f + 2 := by
    have : ‖ET3Space.a z‖ ≤ ‖z‖ := by rw [ET3Space.norm_eq]; linarith [norm_nonneg (ET3Space.u z)]
    linarith
  have hprod : ‖ET3Space.a z‖ * ‖ET3Space.u z‖ ≤ (constA T δ₁ δ₂ β φ ψ h f + 2) ^ 2 := by
    simpa only [sq] using mul_le_mul ha_le hu_le (norm_nonneg _)
      (by linarith [constA_nonneg hT.le hc1 β φ ψ h f])
  have hB : 0 ≤ constB T δ₁ δ₂ β h := constB_nonneg hT.le hc1 β h
  have hprod' : constB T δ₁ δ₂ β h * ‖ET3Space.a z‖ * ‖ET3Space.u z‖ ≤
      constB T δ₁ δ₂ β h * (constA T δ₁ δ₂ β φ ψ h f + 2) ^ 2 := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hprod hB
  have hbound := norm_phiOp_le hT hc1 hβ hφ hψ hf hh z
  linarith

/-- Bilinear operator difference bound for `‖phiOp z₁ - phiOp z₂‖`. -/
theorem norm_phiOp_sub_le_bilinear {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h) (z₁ z₂ : ET3Space T) :
    ‖phiOp hT hc1 hβ hφ hψ hf hh z₁ - phiOp hT hc1 hβ hφ hψ hf hh z₂‖ ≤
      constB T δ₁ δ₂ β h *
        (‖ET3Space.a z₁‖ * ‖ET3Space.u (z₁ - z₂)‖ +
          ‖ET3Space.a (z₁ - z₂)‖ * ‖ET3Space.u z₂‖) := by
  let r := rhoBound δ₁ δ₂
  let s := 1 + 2 * r * (δ₁ + δ₂ + δ₁ * δ₂)
  let p := Fourier.samarskiiIonkinP β
  let D : ℝ := ‖ET3Space.a z₁‖ * ‖ET3Space.u (z₁ - z₂)‖ +
    ‖ET3Space.a (z₁ - z₂)‖ * ‖ET3Space.u z₂‖
  obtain ⟨hδ₁, hδ₂, _⟩ := condC1_iff.mp hc1
  have hr_nn : 0 ≤ r := (rhoBound_pos hc1).le
  have hs_nn : 0 ≤ s := by positivity
  have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
  have hu0_diff : ‖B2Space3.zeroMode (ET3Space.u (z₁ - z₂))‖ ≤ ‖ET3Space.u (z₁ - z₂)‖ := by
    rw [B2Space3.norm_eq]; linarith [norm_nonneg (B2Space3.oddModes (ET3Space.u (z₁ - z₂))),
      norm_nonneg (B2Space3.evenModes (ET3Space.u (z₁ - z₂)))]
  have hu0_z2 : ‖B2Space3.zeroMode (ET3Space.u z₂)‖ ≤ ‖ET3Space.u z₂‖ := by
    rw [B2Space3.norm_eq]; linarith [norm_nonneg (B2Space3.oddModes (ET3Space.u z₂)),
      norm_nonneg (B2Space3.evenModes (ET3Space.u z₂))]
  have huO_diff : ‖B2Space3.oddModes (ET3Space.u (z₁ - z₂))‖ ≤ ‖ET3Space.u (z₁ - z₂)‖ := by
    rw [B2Space3.norm_eq]; linarith [norm_nonneg (B2Space3.zeroMode (ET3Space.u (z₁ - z₂))),
      norm_nonneg (B2Space3.evenModes (ET3Space.u (z₁ - z₂)))]
  have huO_z2 : ‖B2Space3.oddModes (ET3Space.u z₂)‖ ≤ ‖ET3Space.u z₂‖ := by
    rw [B2Space3.norm_eq]; linarith [norm_nonneg (B2Space3.zeroMode (ET3Space.u z₂)),
      norm_nonneg (B2Space3.evenModes (ET3Space.u z₂))]
  have huE_diff : ‖B2Space3.evenModes (ET3Space.u (z₁ - z₂))‖ ≤ ‖ET3Space.u (z₁ - z₂)‖ := by
    rw [B2Space3.norm_eq]; linarith [norm_nonneg (B2Space3.zeroMode (ET3Space.u (z₁ - z₂))),
      norm_nonneg (B2Space3.oddModes (ET3Space.u (z₁ - z₂)))]
  have huE_z2 : ‖B2Space3.evenModes (ET3Space.u z₂)‖ ≤ ‖ET3Space.u z₂‖ := by
    rw [B2Space3.norm_eq]; linarith [norm_nonneg (B2Space3.zeroMode (ET3Space.u z₂)),
      norm_nonneg (B2Space3.oddModes (ET3Space.u z₂))]
  have h1_le_2rt2 : 1 ≤ 2 * Real.sqrt 2 := by
    have hsq : 1 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hlam1 : ∀ k : ℕ, (1 : ℝ) ≤ Fourier.samarskiiIonkinFreq (k + 1) := fun k ↦ by
    rw [Fourier.samarskiiIonkinFreq_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) k, Real.two_le_pi]
  have hdiff_zero : ‖phiZeroMode φ ψ hT hc1 hf z₁ - phiZeroMode φ ψ hT hc1 hf z₂‖ ≤
      constB1 T δ₁ δ₂ * D := by
    refine (ContinuousMap.norm_le _ (mul_nonneg (by rw [constB1_def]; positivity) hD_nn)).mpr
      fun pt ↦ ?_
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, phiZeroMode_apply, phiZeroMode_apply,
      zeroModalRHS_def, zeroModalRHS_def]
    have hG_c : Continuous (fun τ ↦ greenZero δ₁ δ₂ T pt.1 τ) :=
      (continuous_greenZero hδ₁ hδ₂ T).comp (continuous_const.prodMk continuous_id)
    have hI1 : IntervalIntegrable (fun τ ↦ greenZero δ₁ δ₂ T pt.1 τ *
        modalForcing β f (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) 0 τ) volume 0 T :=
      ((hG_c.continuousOn.mul (continuousOn_modalForcing_eval hf z₁ 0)).mono
        (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
    have hI2 : IntervalIntegrable (fun τ ↦ greenZero δ₁ δ₂ T pt.1 τ *
        modalForcing β f (B2Space3.eval (ET3Space.u z₂) β) (ET3Space.evalA z₂) 0 τ) volume 0 T :=
      ((hG_c.continuousOn.mul (continuousOn_modalForcing_eval hf z₂ 0)).mono
        (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
    have hcancel : (Fourier.samarskiiIonkinCoeff β φ 0 / (1 + δ₁) +
          (pt.1 - δ₁ * (T - pt.1)) / ((1 + δ₁) * (1 + δ₂)) * Fourier.samarskiiIonkinCoeff β ψ 0 +
          ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T pt.1 τ *
            modalForcing β f (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) 0 τ) -
        (Fourier.samarskiiIonkinCoeff β φ 0 / (1 + δ₁) +
          (pt.1 - δ₁ * (T - pt.1)) / ((1 + δ₁) * (1 + δ₂)) * Fourier.samarskiiIonkinCoeff β ψ 0 +
          ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T pt.1 τ *
            modalForcing β f (B2Space3.eval (ET3Space.u z₂) β) (ET3Space.evalA z₂) 0 τ) =
        ∫ τ in (0 : ℝ)..T, greenZero δ₁ δ₂ T pt.1 τ *
          (modalForcing β f (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) 0 τ -
            modalForcing β f (B2Space3.eval (ET3Space.u z₂) β) (ET3Space.evalA z₂) 0 τ) := by
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hI1 hI2]
      exact intervalIntegral.integral_congr fun τ _ ↦ by ring
    rw [hcancel]
    have hmono := (intervalIntegral.abs_integral_le_integral_abs hT.le).trans
      (intervalIntegral.integral_mono_on hT.le
        (((hG_c.continuousOn.mul (continuousOn_sub_modalForcing_eval (β := β) f z₁ z₂ 0)).congr
          fun _ _ ↦ rfl).abs.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
        ((((continuousOn_sub_modalForcing_eval (β := β) f z₁ z₂ 0).abs.mono
          (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable (μ := volume)).const_mul _)
        fun τ hτ ↦ by
          dsimp only [Pi.mul_apply]
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_greenZero_le_corrected hδ₁ hδ₂ pt.2 hτ)
            (abs_nonneg _))
    rw [intervalIntegral.integral_const_mul] at hmono
    have hF := integral_abs_sub_modalForcing_eval_le hT f z₁ z₂ 0
      (fun _ hτ ↦ by
        rw [← ET3Space.sub_u]; exact (abs_coeff_eval_zero_le hβ _ hτ).trans hu0_diff)
      (fun _ hτ ↦ (abs_coeff_eval_zero_le hβ _ hτ).trans hu0_z2)
    rw [← ET3Space.sub_a] at hF
    rw [constB1_def]
    calc _ ≤ ((1 + 3 * δ₁ + 3 * δ₂ + δ₁ * δ₂) * T / ((1 + δ₁) * (1 + δ₂))) *
            (T * D) := hmono.trans (mul_le_mul_of_nonneg_left hF (by positivity))
      _ = _ := by ring
  have hodd_pt : ∀ k : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
        |oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) k t -
          oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β) (ET3Space.evalA z₂) k t| ≤
      s * T * (‖ET3Space.a z₁‖ * ‖B2Space3.oddModes (ET3Space.u (z₁ - z₂)) k‖ +
        ‖ET3Space.a (z₁ - z₂)‖ * ‖B2Space3.oddModes (ET3Space.u z₂) k‖) /
        Fourier.samarskiiIonkinFreq (k + 1) := fun k t _ ↦ by
    let lam := Fourier.samarskiiIonkinFreq (k + 1)
    have hlam_pos := Fourier.samarskiiIonkinFreq_succ_pos k
    have hG_c : Continuous (fun τ ↦ greenMode δ₁ δ₂ T k t τ) := by
      have heq : (fun τ ↦ greenMode δ₁ δ₂ T k t τ) = fun τ ↦
          -(1 / (rhoMode δ₁ δ₂ T k * lam)) *
            (δ₁ * Real.sin (lam * (T - τ)) * Real.cos (lam * t) +
              δ₂ * Real.cos (lam * (T - τ)) * Real.sin (lam * t) +
              δ₁ * δ₂ * Real.sin (lam * (t - τ))) +
            (1 / lam) * Real.sin (lam * max 0 (t - τ)) := by
        ext τ; by_cases hle : t ≤ τ
        · rw [greenMode_of_le δ₁ δ₂ T k hle, max_eq_left (sub_nonpos.mpr hle)]
          dsimp only [lam]; simp only [mul_zero, Real.sin_zero, add_zero]
        · rw [greenMode_of_lt δ₁ δ₂ T k (not_le.mp hle),
            max_eq_right (sub_nonneg.mpr (not_le.mp hle).le)]
      rw [heq]; fun_prop
    have hI1 : IntervalIntegrable (fun τ ↦ greenMode δ₁ δ₂ T k t τ *
        modalForcing β f (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) (2 * k + 1) τ)
        volume 0 T :=
      ((hG_c.continuousOn.mul (continuousOn_modalForcing_eval hf z₁ (2 * k + 1))).mono
        (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
    have hI2 : IntervalIntegrable (fun τ ↦ greenMode δ₁ δ₂ T k t τ *
        modalForcing β f (B2Space3.eval (ET3Space.u z₂) β) (ET3Space.evalA z₂) (2 * k + 1) τ)
        volume 0 T :=
      ((hG_c.continuousOn.mul (continuousOn_modalForcing_eval hf z₂ (2 * k + 1))).mono
        (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
    have hcancel : oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₁) β)
          (ET3Space.evalA z₁) k t -
        oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β) (ET3Space.evalA z₂) k t =
        ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ *
          (modalForcing β f (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) (2 * k + 1) τ -
            modalForcing β f (B2Space3.eval (ET3Space.u z₂) β)
              (ET3Space.evalA z₂) (2 * k + 1) τ) := by
      rw [oddModalRHS_def, oddModalRHS_def, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub hI1 hI2]
      exact intervalIntegral.integral_congr fun τ _ ↦ by ring
    rw [hcancel]
    have hG := abs_integral_greenMode_mul_le hT hc1 k
      (continuousOn_sub_modalForcing_eval (β := β) f z₁ z₂ (2 * k + 1)) t
    have hF := integral_abs_sub_modalForcing_eval_le hT f z₁ z₂ (2 * k + 1)
      (fun _ hτ ↦ by rw [← ET3Space.sub_u]; exact abs_coeff_eval_odd_le hβ _ hτ k)
      (fun _ hτ ↦ abs_coeff_eval_odd_le hβ _ hτ k)
    have h1 := mul_le_mul_of_nonneg_left
      (hG.trans (mul_le_mul_of_nonneg_left hF (div_nonneg hs_nn hlam_pos.le)))
      (pow_nonneg hlam_pos.le 3)
    refine h1.trans_eq ?_
    rw [ET3Space.sub_a]; dsimp only [lam, s, r]; field_simp [hlam_pos.ne']
  have hdiff_odd : ‖phiOddModes hT hc1 hβ hφ hψ hf z₁ - phiOddModes hT hc1 hβ hφ hψ hf z₂‖ ≤
      s * T * D := by
    have hpt_odd : ∀ k : ℕ, ‖(phiOddModes hT hc1 hβ hφ hψ hf z₁ -
        phiOddModes hT hc1 hβ hφ hψ hf z₂) k‖ ≤
        (s * T * ‖ET3Space.a z₁‖) * ‖B2Space3.oddModes (ET3Space.u (z₁ - z₂)) k‖ +
          (s * T * ‖ET3Space.a (z₁ - z₂)‖) * ‖B2Space3.oddModes (ET3Space.u z₂) k‖ :=
      fun k ↦ by
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun pt ↦ ?_
        rw [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply, ContinuousMap.sub_apply,
          phiOddModes_apply, phiOddModes_apply, ← mul_sub, abs_mul,
          abs_of_nonneg (pow_nonneg (Fourier.samarskiiIonkinFreq_succ_pos k).le 3)]
        exact (hodd_pt k pt.1 pt.2).trans
          ((div_le_self (by positivity) (hlam1 k)).trans_eq (by ring))
    have hcomb := modeSeq2_norm_le_comb2 _ _ _ (by positivity) (by positivity) hpt_odd
    calc _ ≤ (s * T * ‖ET3Space.a z₁‖) * ‖B2Space3.oddModes (ET3Space.u (z₁ - z₂))‖ +
            (s * T * ‖ET3Space.a (z₁ - z₂)‖) * ‖B2Space3.oddModes (ET3Space.u z₂)‖ := hcomb
      _ ≤ (s * T * ‖ET3Space.a z₁‖) * ‖ET3Space.u (z₁ - z₂)‖ +
            (s * T * ‖ET3Space.a (z₁ - z₂)‖) * ‖ET3Space.u z₂‖ :=
          add_le_add (mul_le_mul_of_nonneg_left huO_diff (by positivity))
            (mul_le_mul_of_nonneg_left huO_z2 (by positivity))
      _ = s * T * D := by dsimp only [D]; ring
  have hdiff_even :
      ‖phiEvenModes hT hc1 hβ hφ hψ hf z₁ - phiEvenModes hT hc1 hβ hφ hψ hf z₂‖ ≤
        constB3 T δ₁ δ₂ β * D := by
    let p2 := |2 * p|
    have hpt_even : ∀ k : ℕ, ‖(phiEvenModes hT hc1 hβ hφ hψ hf z₁ -
        phiEvenModes hT hc1 hβ hφ hψ hf z₂) k‖ ≤
        (s * T * ‖ET3Space.a z₁‖) * ‖B2Space3.evenModes (ET3Space.u (z₁ - z₂)) k‖ +
          (s * T * ‖ET3Space.a (z₁ - z₂)‖) * ‖B2Space3.evenModes (ET3Space.u z₂) k‖ +
          (p2 * s * T) * ‖(phiOddModes hT hc1 hβ hφ hψ hf z₁ -
            phiOddModes hT hc1 hβ hφ hψ hf z₂) k‖ := fun k ↦ by
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun pt ↦ ?_
      let lam := Fourier.samarskiiIonkinFreq (k + 1)
      have hlam_pos := Fourier.samarskiiIonkinFreq_succ_pos k
      have hG_c : Continuous (fun τ ↦ greenMode δ₁ δ₂ T k pt.1 τ) := by
        have heq : (fun τ ↦ greenMode δ₁ δ₂ T k pt.1 τ) = fun τ ↦
            -(1 / (rhoMode δ₁ δ₂ T k * lam)) *
              (δ₁ * Real.sin (lam * (T - τ)) * Real.cos (lam * pt.1) +
                δ₂ * Real.cos (lam * (T - τ)) * Real.sin (lam * pt.1) +
                δ₁ * δ₂ * Real.sin (lam * (pt.1 - τ))) +
              (1 / lam) * Real.sin (lam * max 0 (pt.1 - τ)) := by
          ext τ; by_cases hle : pt.1 ≤ τ
          · rw [greenMode_of_le δ₁ δ₂ T k hle, max_eq_left (sub_nonpos.mpr hle)]
            dsimp only [lam]; simp only [mul_zero, Real.sin_zero, add_zero]
          · rw [greenMode_of_lt δ₁ δ₂ T k (not_le.mp hle),
              max_eq_right (sub_nonneg.mpr (not_le.mp hle).le)]
        rw [heq]; fun_prop
      have hIf1 : IntervalIntegrable (fun τ ↦ greenMode δ₁ δ₂ T k pt.1 τ *
          modalForcing β f (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) (2 * k + 2) τ)
          volume 0 T :=
        ((hG_c.continuousOn.mul (continuousOn_modalForcing_eval hf z₁ (2 * k + 2))).mono
          (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
      have hIf2 : IntervalIntegrable (fun τ ↦ greenMode δ₁ δ₂ T k pt.1 τ *
          modalForcing β f (B2Space3.eval (ET3Space.u z₂) β) (ET3Space.evalA z₂) (2 * k + 2) τ)
          volume 0 T :=
        ((hG_c.continuousOn.mul (continuousOn_modalForcing_eval hf z₂ (2 * k + 2))).mono
          (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
      have hIo1 : IntervalIntegrable (fun τ ↦ greenMode δ₁ δ₂ T k pt.1 τ *
          oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₁) β)
            (ET3Space.evalA z₁) k τ) volume 0 T :=
        ((hG_c.continuousOn.mul (continuousOn_oddModalRHS hT hf z₁ k)).mono
          (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
      have hIo2 : IntervalIntegrable (fun τ ↦ greenMode δ₁ δ₂ T k pt.1 τ *
          oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β)
            (ET3Space.evalA z₂) k τ) volume 0 T :=
        ((hG_c.continuousOn.mul (continuousOn_oddModalRHS hT hf z₂ k)).mono
          (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
      have hcancel : evenModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₁) β)
            (ET3Space.evalA z₁) k pt.1 -
          evenModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β)
            (ET3Space.evalA z₂) k pt.1 =
          (∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k pt.1 τ *
            (modalForcing β f (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) (2 * k + 2) τ -
              modalForcing β f (B2Space3.eval (ET3Space.u z₂) β)
                (ET3Space.evalA z₂) (2 * k + 2) τ)) -
          2 * p * lam * ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k pt.1 τ *
            (oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₁) β)
                (ET3Space.evalA z₁) k τ -
              oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β)
                (ET3Space.evalA z₂) k τ) := by
        have he1 : (∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k pt.1 τ *
              modalForcing β f (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁)
                (2 * k + 2) τ) -
            (∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k pt.1 τ *
              modalForcing β f (B2Space3.eval (ET3Space.u z₂) β) (ET3Space.evalA z₂)
                (2 * k + 2) τ) =
            ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k pt.1 τ *
              (modalForcing β f (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁)
                  (2 * k + 2) τ -
                modalForcing β f (B2Space3.eval (ET3Space.u z₂) β) (ET3Space.evalA z₂)
                  (2 * k + 2) τ) := by
          rw [← intervalIntegral.integral_sub hIf1 hIf2]
          exact intervalIntegral.integral_congr fun τ _ ↦ by ring
        have he2 : (∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k pt.1 τ *
              oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₁) β)
                (ET3Space.evalA z₁) k τ) -
            (∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k pt.1 τ *
              oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β)
                (ET3Space.evalA z₂) k τ) =
            ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k pt.1 τ *
              (oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₁) β)
                  (ET3Space.evalA z₁) k τ -
                oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β)
                  (ET3Space.evalA z₂) k τ) := by
          rw [← intervalIntegral.integral_sub hIo1 hIo2]
          exact intervalIntegral.integral_congr fun τ _ ↦ by ring
        rw [evenModalRHS_def, evenModalRHS_def]
        dsimp only [p]
        linear_combination he1 - 2 * p * lam * he2
      have hterm1 : lam ^ 3 * |∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k pt.1 τ *
          (modalForcing β f (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) (2 * k + 2) τ -
            modalForcing β f (B2Space3.eval (ET3Space.u z₂) β)
              (ET3Space.evalA z₂) (2 * k + 2) τ)| ≤
          s * T * (‖ET3Space.a z₁‖ * ‖B2Space3.evenModes (ET3Space.u (z₁ - z₂)) k‖ +
            ‖ET3Space.a (z₁ - z₂)‖ * ‖B2Space3.evenModes (ET3Space.u z₂) k‖) := by
        have hG := abs_integral_greenMode_mul_le hT hc1 k
          (continuousOn_sub_modalForcing_eval (β := β) f z₁ z₂ (2 * k + 2)) pt.1
        have hF := integral_abs_sub_modalForcing_eval_le hT f z₁ z₂ (2 * k + 2)
          (fun _ hτ ↦ by rw [← ET3Space.sub_u]; exact abs_coeff_eval_even_le hβ _ hτ k)
          (fun _ hτ ↦ abs_coeff_eval_even_le hβ _ hτ k)
        have h1 := mul_le_mul_of_nonneg_left
          (hG.trans (mul_le_mul_of_nonneg_left hF (div_nonneg hs_nn hlam_pos.le)))
          (pow_nonneg hlam_pos.le 3)
        refine (h1.trans_eq ?_).trans (div_le_self (by positivity) (hlam1 k))
        rw [ET3Space.sub_a]; dsimp only [lam, s, r]
        field_simp [hlam_pos.ne']
      have hterm2 : lam ^ 3 * |2 * p * lam * ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k pt.1 τ *
          (oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₁) β)
              (ET3Space.evalA z₁) k τ -
            oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β)
              (ET3Space.evalA z₂) k τ)| ≤
          p2 * s * T * ‖(phiOddModes hT hc1 hβ hφ hψ hf z₁ -
            phiOddModes hT hc1 hβ hφ hψ hf z₂) k‖ := by
        have hodd_diff_c : ContinuousOn (fun τ ↦
            oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) k τ -
              oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β)
                (ET3Space.evalA z₂) k τ) (Set.Icc 0 T) :=
          (continuousOn_oddModalRHS hT hf z₁ k).sub (continuousOn_oddModalRHS hT hf z₂ k)
        have hG := abs_integral_greenMode_mul_le hT hc1 k hodd_diff_c pt.1
        have hmono : ∫ τ in (0 : ℝ)..T, |oddModalRHS T δ₁ δ₂ β φ ψ f
            (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) k τ -
            oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β)
              (ET3Space.evalA z₂) k τ| ≤
            T * (‖(phiOddModes hT hc1 hβ hφ hψ hf z₁ -
              phiOddModes hT hc1 hβ hφ hψ hf z₂) k‖ / lam ^ 3) := by
          have hi := (hodd_diff_c.abs.mono
            (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable (μ := volume)
          calc ∫ τ in (0 : ℝ)..T, |oddModalRHS T δ₁ δ₂ β φ ψ f
                (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) k τ -
                oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β)
                  (ET3Space.evalA z₂) k τ|
              ≤ ∫ _ in (0 : ℝ)..T, ‖(phiOddModes hT hc1 hβ hφ hψ hf z₁ -
                  phiOddModes hT hc1 hβ hφ hψ hf z₂) k‖ / lam ^ 3 := by
                refine intervalIntegral.integral_mono_on hT.le hi intervalIntegrable_const
                  fun τ hτ ↦ ?_
                have hpt_le : |(phiOddModes hT hc1 hβ hφ hψ hf z₁ -
                    phiOddModes hT hc1 hβ hφ hψ hf z₂) k ⟨τ, hτ⟩| ≤
                    ‖(phiOddModes hT hc1 hβ hφ hψ hf z₁ -
                      phiOddModes hT hc1 hβ hφ hψ hf z₂) k‖ := by
                  rw [← Real.norm_eq_abs]
                  exact ContinuousMap.norm_coe_le_norm _ (⟨τ, hτ⟩ : Set.Icc (0 : ℝ) T)
                rw [lp.coeFn_sub, Pi.sub_apply, ContinuousMap.sub_apply, phiOddModes_apply,
                  phiOddModes_apply, ← mul_sub, abs_mul, abs_of_pos (pow_pos hlam_pos 3)] at hpt_le
                exact (le_div_iff₀' (pow_pos hlam_pos 3)).mpr hpt_le
            _ = T * (‖(phiOddModes hT hc1 hβ hφ hψ hf z₁ -
                  phiOddModes hT hc1 hβ hφ hψ hf z₂) k‖ / lam ^ 3) := by
                simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have hid : lam ^ 3 * |2 * p * lam * ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k pt.1 τ *
            (oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₁) β)
                (ET3Space.evalA z₁) k τ -
              oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β)
                (ET3Space.evalA z₂) k τ)| =
            p2 * lam ^ 4 * |∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k pt.1 τ *
              (oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₁) β)
                  (ET3Space.evalA z₁) k τ -
                oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β)
                  (ET3Space.evalA z₂) k τ)| := by
          rw [abs_mul, abs_mul, abs_of_pos hlam_pos]; dsimp only [p2, lam]; ring
        rw [hid]
        refine (mul_le_mul_of_nonneg_left
          (hG.trans (mul_le_mul_of_nonneg_left hmono (div_nonneg hs_nn hlam_pos.le)))
          (by positivity)).trans_eq ?_
        dsimp only [lam, s, r, p2]; field_simp [hlam_pos.ne']
      rw [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply, ContinuousMap.sub_apply,
        phiEvenModes_apply, phiEvenModes_apply, ← mul_sub, abs_mul,
        abs_of_nonneg (pow_nonneg hlam_pos.le 3), hcancel]
      refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg hlam_pos.le 3)).trans ?_
      rw [mul_add]
      dsimp only [lam] at hterm1 hterm2
      exact (add_le_add hterm1 hterm2).trans_eq (by ring)
    have hcomb := modeSeq2_norm_le_comb3 _ _ _ _ (by positivity) (by positivity) (by positivity)
      hpt_even
    calc _ ≤ (s * T * ‖ET3Space.a z₁‖) * ‖B2Space3.evenModes (ET3Space.u (z₁ - z₂))‖ +
            (s * T * ‖ET3Space.a (z₁ - z₂)‖) * ‖B2Space3.evenModes (ET3Space.u z₂)‖ +
            (p2 * s * T) * ‖phiOddModes hT hc1 hβ hφ hψ hf z₁ -
              phiOddModes hT hc1 hβ hφ hψ hf z₂‖ := hcomb
      _ ≤ (s * T * ‖ET3Space.a z₁‖) * ‖ET3Space.u (z₁ - z₂)‖ +
            (s * T * ‖ET3Space.a (z₁ - z₂)‖) * ‖ET3Space.u z₂‖ +
            (p2 * s * T) * (s * T * D) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left huE_diff (by positivity))
            (mul_le_mul_of_nonneg_left huE_z2 (by positivity)))
            (mul_le_mul_of_nonneg_left hdiff_odd (by positivity))
      _ = (s * T + p2 * s ^ 2 * T ^ 2) * D := by dsimp only [D]; ring
      _ ≤ constB3 T δ₁ δ₂ β * D := by
          rw [constB3_def]
          have : 1 * (s * T + p2 * s ^ 2 * T ^ 2) ≤
              (2 * Real.sqrt 2) * (s * T + p2 * s ^ 2 * T ^ 2) :=
            mul_le_mul_of_nonneg_right h1_le_2rt2 (by positivity)
          nlinarith [hD_nn]
  have hdiff_two :
      ‖phiTwo hT hc1 hβ hφ hψ hf hh z₁ - phiTwo hT hc1 hβ hφ hψ hf hh z₂‖ ≤
        constB4 T δ₁ δ₂ h * D := by
    obtain ⟨hhC2, hhne⟩ := condC5_iff.mp hh
    have hhinv_cont : ContinuousOn (fun t ↦ (h t)⁻¹) (Set.Icc 0 T) := hhC2.continuousOn.inv₀ hhne
    have hnn : 0 ≤ constB4 T δ₁ δ₂ h * D := by
      rw [constB4_def]; have hs1 := supNormIcc_nonneg T (fun t ↦ (h t)⁻¹); positivity
    refine (ContinuousMap.norm_le _ hnn).mpr fun pt ↦ ?_
    rw [Real.norm_eq_abs, ContinuousMap.sub_apply, phiTwo_apply, phiTwo_apply,
      coeffRecoveryRHS_def, coeffRecoveryRHS_def]
    let S : ET3Space T → ℕ → ℝ := fun z k ↦ (-1 : ℝ) ^ (k + 1) *
      (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
        oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k pt.1
    have hS_sum : ∀ z : ET3Space T, Summable (S z) := fun z ↦ by
      refine Summable.of_norm_bounded (ModeSeq2.summable_norm_div_freq
        (phiOddModes hT hc1 hβ hφ hψ hf z)) fun k ↦ ?_
      have hlam_pos := Fourier.samarskiiIonkinFreq_succ_pos k
      have hwt : |phiOddModes hT hc1 hβ hφ hψ hf z k pt| ≤
          ‖phiOddModes hT hc1 hβ hφ hψ hf z k‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm _ pt
      rw [phiOddModes_apply] at hwt
      dsimp only [S]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_of_pos hlam_pos]
      have hid : Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
          |oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β)
            (ET3Space.evalA z) k pt.1| =
          |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 *
            oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β)
              (ET3Space.evalA z) k pt.1| / Fourier.samarskiiIonkinFreq (k + 1) := by
        rw [abs_mul, abs_pow, abs_of_pos hlam_pos]; field_simp [hlam_pos.ne']
      rw [hid]; exact div_le_div_of_nonneg_right hwt hlam_pos.le
    have hcancel : (h pt.1)⁻¹ * (iteratedDerivWithin 2 h (Set.Icc 0 T) pt.1 - f (1 / 2) pt.1 +
          (1 / 2) * ∑' k, S z₁ k) -
        (h pt.1)⁻¹ * (iteratedDerivWithin 2 h (Set.Icc 0 T) pt.1 - f (1 / 2) pt.1 +
          (1 / 2) * ∑' k, S z₂ k) =
        (h pt.1)⁻¹ * ((1 / 2) * ∑' k, (S z₁ k - S z₂ k)) := by
      rw [(hS_sum z₁).tsum_sub (hS_sum z₂)]; ring
    rw [show (h pt.1)⁻¹ * (iteratedDerivWithin 2 h (Set.Icc 0 T) pt.1 - f (1 / 2) pt.1 +
        (1 / 2) * ∑' k, (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
          oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₁) β)
            (ET3Space.evalA z₁) k pt.1) -
        (h pt.1)⁻¹ * (iteratedDerivWithin 2 h (Set.Icc 0 T) pt.1 - f (1 / 2) pt.1 +
        (1 / 2) * ∑' k, (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
          oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β)
            (ET3Space.evalA z₂) k pt.1) =
      (h pt.1)⁻¹ * ((1 / 2) * ∑' k, (S z₁ k - S z₂ k)) from hcancel]
    have hbd_k : ∀ k : ℕ, ‖S z₁ k - S z₂ k‖ ≤
        ‖(phiOddModes hT hc1 hβ hφ hψ hf z₁ - phiOddModes hT hc1 hβ hφ hψ hf z₂) k‖ /
          Fourier.samarskiiIonkinFreq (k + 1) := fun k ↦ by
      have hlam_pos := Fourier.samarskiiIonkinFreq_succ_pos k
      have hwt : |(phiOddModes hT hc1 hβ hφ hψ hf z₁ -
          phiOddModes hT hc1 hβ hφ hψ hf z₂) k pt| ≤
          ‖(phiOddModes hT hc1 hβ hφ hψ hf z₁ - phiOddModes hT hc1 hβ hφ hψ hf z₂) k‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm _ pt
      rw [lp.coeFn_sub, Pi.sub_apply, ContinuousMap.sub_apply, phiOddModes_apply,
        phiOddModes_apply, ← mul_sub] at hwt
      dsimp only [S]
      rw [show (-1 : ℝ) ^ (k + 1) * Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
          oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₁) β)
            (ET3Space.evalA z₁) k pt.1 -
          (-1 : ℝ) ^ (k + 1) * Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
            oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β)
              (ET3Space.evalA z₂) k pt.1 =
        (-1 : ℝ) ^ (k + 1) * Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
          (oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₁) β)
            (ET3Space.evalA z₁) k pt.1 -
            oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β)
              (ET3Space.evalA z₂) k pt.1) by ring]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_of_pos hlam_pos]
      have hid : Fourier.samarskiiIonkinFreq (k + 1) ^ 2 * |oddModalRHS T δ₁ δ₂ β φ ψ f
            (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) k pt.1 -
            oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β)
              (ET3Space.evalA z₂) k pt.1| =
          |Fourier.samarskiiIonkinFreq (k + 1) ^ 3 * (oddModalRHS T δ₁ δ₂ β φ ψ f
            (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) k pt.1 -
            oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z₂) β)
              (ET3Space.evalA z₂) k pt.1)| / Fourier.samarskiiIonkinFreq (k + 1) := by
        rw [abs_mul, abs_pow, abs_of_pos hlam_pos]; field_simp [hlam_pos.ne']
      rw [hid]; exact div_le_div_of_nonneg_right hwt hlam_pos.le
    have hsum_d := (hS_sum z₁).sub (hS_sum z₂)
    have hts : |∑' k, (S z₁ k - S z₂ k)| ≤
        Real.sqrt (∑' k : ℕ, 1 / Fourier.samarskiiIonkinFreq (k + 1) ^ 2) * (s * T * D) :=
      (norm_tsum_le_tsum_norm hsum_d.norm).trans
        ((Summable.tsum_le_tsum hbd_k hsum_d.norm (ModeSeq2.summable_norm_div_freq _)).trans
          ((ModeSeq2.tsum_norm_div_freq_le _).trans (mul_le_mul_of_nonneg_left hdiff_odd
            (Real.sqrt_nonneg _))))
    rw [abs_mul, abs_mul, (abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2) : |(1 / 2 : ℝ)| = 1 / 2)]
    rw [constB4_def]
    calc |(h pt.1)⁻¹| * ((1 / 2) * |∑' k, (S z₁ k - S z₂ k)|)
        ≤ supNormIcc T (fun t ↦ (h t)⁻¹) *
            ((1 / 2) * (Real.sqrt (∑' k, 1 / Fourier.samarskiiIonkinFreq (k + 1) ^ 2) *
              (s * T * D))) :=
          mul_le_mul (abs_le_supNormIcc hhinv_cont pt.2)
            (mul_le_mul_of_nonneg_left hts (by norm_num)) (by positivity) (supNormIcc_nonneg T _)
      _ = _ := by dsimp only [s, r]; ring
  have hodd_le_b2 : s * T * D ≤ constB2 T δ₁ δ₂ * D := by
    rw [constB2_def]
    calc s * T * D = 1 * (s * T * D) := (one_mul _).symm
      _ ≤ 2 * (s * T * D) :=
          mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (mul_nonneg hs_nn hT.le) hD_nn)
      _ = _ := by dsimp only [s, r]; ring
  have heq_norm : ‖phiOp hT hc1 hβ hφ hψ hf hh z₁ - phiOp hT hc1 hβ hφ hψ hf hh z₂‖ =
      ‖phiZeroMode φ ψ hT hc1 hf z₁ - phiZeroMode φ ψ hT hc1 hf z₂‖ +
        ‖phiOddModes hT hc1 hβ hφ hψ hf z₁ - phiOddModes hT hc1 hβ hφ hψ hf z₂‖ +
        ‖phiEvenModes hT hc1 hβ hφ hψ hf z₁ - phiEvenModes hT hc1 hβ hφ hψ hf z₂‖ +
        ‖phiTwo hT hc1 hβ hφ hψ hf hh z₁ - phiTwo hT hc1 hβ hφ hψ hf hh z₂‖ := by
    rw [ET3Space.norm_eq, ET3Space.sub_u, ET3Space.sub_a, phiOp_u, phiOp_u, phiOp_a, phiOp_a,
      B2Space3.norm_eq, B2Space3.sub_zeroMode, B2Space3.sub_oddModes, B2Space3.sub_evenModes,
      phiOne_def, phiOne_def, B2Space3.zeroMode_mk', B2Space3.zeroMode_mk',
      B2Space3.oddModes_mk', B2Space3.oddModes_mk', B2Space3.evenModes_mk', B2Space3.evenModes_mk']
  rw [heq_norm, constB_def, constB5_def]
  have htot := add_le_add (add_le_add (add_le_add hdiff_zero (hdiff_odd.trans hodd_le_b2))
    hdiff_even) hdiff_two
  exact htot.trans_eq (by ring)

/-- Lipschitz bound `(36)` on closed balls: $\|\Phi(z_1) - \Phi(z_2)\|_{E_T^3} \le B(T) R
\|z_1 - z_2\|_{E_T^3}$ for $z_1, z_2 \in K_R$. -/
theorem norm_phiOp_sub_le {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h) {R : ℝ} {z₁ z₂ : ET3Space T}
    (hz₁ : z₁ ∈ Metric.closedBall (0 : ET3Space T) R)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : ET3Space T) R) :
    ‖phiOp hT hc1 hβ hφ hψ hf hh z₁ - phiOp hT hc1 hβ hφ hψ hf hh z₂‖ ≤
      constB T δ₁ δ₂ β h * R * ‖z₁ - z₂‖ := by
  rw [ET3Space.mem_closedBall_zero_iff] at hz₁ hz₂
  have ha1 : ‖ET3Space.a z₁‖ ≤ R := by
    have : ‖ET3Space.a z₁‖ ≤ ‖z₁‖ := by
      rw [ET3Space.norm_eq]; linarith [norm_nonneg (ET3Space.u z₁)]
    linarith
  have hu2 : ‖ET3Space.u z₂‖ ≤ R := by
    have : ‖ET3Space.u z₂‖ ≤ ‖z₂‖ := by
      rw [ET3Space.norm_eq]; linarith [norm_nonneg (ET3Space.a z₂)]
    linarith
  have hD : ‖ET3Space.a z₁‖ * ‖ET3Space.u (z₁ - z₂)‖ +
      ‖ET3Space.a (z₁ - z₂)‖ * ‖ET3Space.u z₂‖ ≤ R * ‖z₁ - z₂‖ := by
    rw [ET3Space.norm_eq (z₁ - z₂), mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ha1 (norm_nonneg _))
      ((mul_le_mul_of_nonneg_left hu2 (norm_nonneg _)).trans_eq (mul_comm _ R))
  have hB : 0 ≤ constB T δ₁ δ₂ β h := constB_nonneg hT.le hc1 β h
  exact (norm_phiOp_sub_le_bilinear hT hc1 hβ hφ hψ hf hh z₁ z₂).trans
    ((mul_le_mul_of_nonneg_left hD hB).trans_eq (by ring))

/-- Contraction property of `phiOp` restricted to `Metric.closedBall 0 R` when `0 ≤ R ≤ A(T) + 2`
and `B(T) * (A(T) + 2)^2 < 1`. -/
theorem contractingWith_phiOp_restrict {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h)
    (hsmall : constB T δ₁ δ₂ β h * (constA T δ₁ δ₂ β φ ψ h f + 2) ^ 2 < 1)
    {R : ℝ} (hR_nn : 0 ≤ R) (hR_ub : R ≤ constA T δ₁ δ₂ β φ ψ h f + 2)
    (hmaps : Set.MapsTo (phiOp hT hc1 hβ hφ hψ hf hh)
      (Metric.closedBall (0 : ET3Space T) R) (Metric.closedBall (0 : ET3Space T) R)) :
    ContractingWith
      ⟨constB T δ₁ δ₂ β h * R, mul_nonneg (constB_nonneg hT.le hc1 β h) hR_nn⟩
      (hmaps.restrict (phiOp hT hc1 hβ hφ hψ hf hh) _ _) := by
  have hA := constA_nonneg hT.le hc1 β φ ψ h f
  have hB := constB_nonneg hT.le hc1 β h
  have hBR_lt : constB T δ₁ δ₂ β h * R < 1 := by
    have hsq : constA T δ₁ δ₂ β φ ψ h f + 2 ≤ (constA T δ₁ δ₂ β φ ψ h f + 2) ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left (hR_ub.trans hsq) hB).trans_lt hsmall
  refine ⟨hBR_lt, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
  exact norm_phiOp_sub_le hT hc1 hβ hφ hψ hf hh z₁.2 z₂.2

/-- Uniqueness of solutions to the modal operator system `(20), (22)` in `Metric.closedBall 0 R`
for any `R ≤ A(T) + 2` when `B(T) * (A(T) + 2)^2 < 1`. -/
theorem modalOperatorSolution_unique_on_ball {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ) (hψ : CondC3 β ψ)
    (hf : CondC4 T β f) (hh : CondC5 T h)
    (hsmall : constB T δ₁ δ₂ β h * (constA T δ₁ δ₂ β φ ψ h f + 2) ^ 2 < 1)
    {R : ℝ} (hR_ub : R ≤ constA T δ₁ δ₂ β φ ψ h f + 2)
    {z₁ z₂ : ET3Space T}
    (hz₁ : z₁ ∈ Metric.closedBall (0 : ET3Space T) R)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : ET3Space T) R)
    (hs₁ : IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z₁)
    (hs₂ : IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z₂) : z₁ = z₂ := by
  have hA := constA_nonneg hT.le hc1 β φ ψ h f
  have hB := constB_nonneg hT.le hc1 β h
  have hR_nn : 0 ≤ R := (norm_nonneg z₁).trans ((ET3Space.mem_closedBall_zero_iff z₁ R).mp hz₁)
  have hBR_lt : constB T δ₁ δ₂ β h * R < 1 := by
    have hsq : constA T δ₁ δ₂ β φ ψ h f + 2 ≤ (constA T δ₁ δ₂ β φ ψ h f + 2) ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left (hR_ub.trans hsq) hB).trans_lt hsmall
  have hf₁ := (phiOp_fixedPoint_iff_isModalOperatorSolution hT hc1 hβ hφ hψ hf hh z₁).mpr hs₁
  have hf₂ := (phiOp_fixedPoint_iff_isModalOperatorSolution hT hc1 hβ hφ hψ hf hh z₂).mpr hs₂
  have hlip := norm_phiOp_sub_le hT hc1 hβ hφ hψ hf hh hz₁ hz₂
  rw [hf₁, hf₂] at hlip
  have hnorm0 : ‖z₁ - z₂‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (z₁ - z₂)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

/-- Existence and uniqueness of a fixed point of `phiOp` (solution of `(20), (22)`) in
`Metric.closedBall 0 R` under `B(T) * (A(T) + 2)^2 < 1` and `A(T) + 1 ≤ R ≤ A(T) + 2`. -/
theorem modalOperatorSolution_existsUnique_on_ball {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hφ : CondC2 β φ)
    (hψ : CondC3 β ψ) (hf : CondC4 T β f) (hh : CondC5 T h)
    (hsmall : constB T δ₁ δ₂ β h * (constA T δ₁ δ₂ β φ ψ h f + 2) ^ 2 < 1)
    {R : ℝ} (hR_lb : constA T δ₁ δ₂ β φ ψ h f + 1 ≤ R)
    (hR_ub : R ≤ constA T δ₁ δ₂ β φ ψ h f + 2) :
    ∃! z ∈ Metric.closedBall (0 : ET3Space T) R, IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z := by
  have hA := constA_nonneg hT.le hc1 β φ ψ h f
  have hR_nn : 0 ≤ R := by linarith
  have hmaps := phiOp_mapsTo_closedBall hT hc1 hβ hφ hψ hf hh hsmall hR_lb hR_ub
  have hcontr := contractingWith_phiOp_restrict hT hc1 hβ hφ hψ hf hh hsmall hR_nn hR_ub hmaps
  have h0_mem : (0 : ET3Space T) ∈ Metric.closedBall (0 : ET3Space T) R :=
    Metric.mem_closedBall_self hR_nn
  obtain ⟨z, hz_mem, hz_fix, _⟩ := hcontr.exists_fixedPoint'
    (Metric.isClosed_closedBall.isComplete) hmaps h0_mem (edist_ne_top _ _)
  refine ⟨z, ⟨hz_mem, (phiOp_fixedPoint_iff_isModalOperatorSolution hT hc1 hβ hφ hψ hf hh z).mp
    hz_fix⟩, fun w ⟨hw_mem, hw_sol⟩ ↦ ?_⟩
  exact modalOperatorSolution_unique_on_ball hT hc1 hβ hφ hψ hf hh hsmall hR_ub hw_mem hz_mem
    hw_sol ((phiOp_fixedPoint_iff_isModalOperatorSolution hT hc1 hβ hφ hψ hf hh z).mp hz_fix)

end Papers.arxiv_2110_15578
