module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Leon Sallandt, Reinhold
   Schneider, "Approximating Optimal feedback Controllers of Finite Horizon Control Problems
   Using Hierarchical Tensor Formats", arXiv:2104.06108, https://arxiv.org/abs/2104.06108, DOI:
   https://doi.org/10.1137/21m1412190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06108.GeneralViscosityHJB

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.Analysis.Calculus.Gradient

/-!
# General Nonlinear HJB Viscosity Existence and Regularity (`1 ≤ σ < δ`)

This module establishes the viscosity subsolution and supersolution properties, uniform spatial
local Lipschitz regularity, $(1 - \sigma/\delta)$-Hölder continuity in time, joint continuity,
and terminal-value HJB viscosity existence of `genOptimalValueFun` for general nonlinear
$(F(t, x, u), \ell(t, x, u))$ with arbitrary growth exponents $1 \le \sigma < \delta$ under
standard Lean axioms for Theorem 2 (`main.tex:407–417`) of Oster, Sallandt, and Schneider
(`arXiv:2104.06108`).

## Main declarations

* `Papers.arxiv_2104_06108.isHJBSubsolutionOn_genOptimalValueFun`: viscosity subsolution property
  of `genOptimalValueFun` on `(0, T) × E`.
* `Papers.arxiv_2104_06108.isHJBSupersolutionOn_genOptimalValueFun`: viscosity supersolution
  property of `genOptimalValueFun` on `(0, T) × E`.
* `Papers.arxiv_2104_06108.locallyLipschitz_genOptimalValueFun`: uniform spatial local Lipschitz
  regularity of `genOptimalValueFun` on `[0, T] × E`.
* `Papers.arxiv_2104_06108.continuousOn_genOptimalValueFun`: joint continuity of
  `genOptimalValueFun` on `[0, T] × E`.
* `Papers.arxiv_2104_06108.isGenTerminalHJBViscositySolution_genOptimalValueFun`: existence
  part of Theorem 2 (`main.tex:407–417`) for general nonlinear $(F, \ell)$ with $1 \le \sigma <
  \delta$.

## Source correspondence

* `main.tex` (`arXiv:2104.06108`):
  - Lines 407–417 (Theorem 2, citing Bardi–Capuzzo-Dolcetta 1997 and Bardi–Da Lio 1997):
    `isHJBSubsolutionOn_genOptimalValueFun`, `isHJBSupersolutionOn_genOptimalValueFun`,
    `locallyLipschitz_genOptimalValueFun`, `continuousOn_genOptimalValueFun`,
    `isGenTerminalHJBViscositySolution_genOptimalValueFun`.
-/

public section

namespace Papers.arxiv_2104_06108

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

section GeneralViscosityExistence

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup U] in
private theorem gen_deriv_add_fderiv_eq_fderiv_uncurry [NormedSpace ℝ E]
    {φ : ℝ → E → ℝ} {s : ℝ} {z w : E}
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (s, z)) :
    deriv (fun τ ↦ φ τ z) s + fderiv ℝ (φ s) z w =
      fderiv ℝ (Function.uncurry φ) (s, z) (1, w) := by
  have ht : HasDerivAt (fun τ ↦ φ τ z) (fderiv ℝ (Function.uncurry φ) (s, z) (1, 0)) s :=
    ((hφ.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s z))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hx : HasFDerivAt (φ s)
      ((fderiv ℝ (Function.uncurry φ) (s, z)).comp (ContinuousLinearMap.inr ℝ ℝ E)) z :=
    (hφ.differentiableAt one_ne_zero).hasFDerivAt.comp z
      ((hasFDerivAt_const s z).prodMk (hasFDerivAt_id z))
  have hsplit : ((1 : ℝ), w) = ((1 : ℝ), (0 : E)) + ((0 : ℝ), w) := by simp
  rw [ht.deriv, hx.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    hsplit, map_add]

section SharedGeneralExistence

variable {F : ℝ → E → U → E} {ℓ : ℝ → E → U → ℝ} {c_T : E → ℝ}
  {T σ δ ℓ₀ C_F C_g : ℝ}
  (hσ : 1 ≤ σ) (hσδ : σ < δ) (hℓ₀ : 0 < ℓ₀)
  (hF_cont : Continuous (fun q : ℝ × E × U ↦ F q.1 q.2.1 q.2.2))
  (hℓ_cont : Continuous (fun q : ℝ × E × U ↦ ℓ q.1 q.2.1 q.2.2))
  (hF_growth : ∀ R₀ : ℝ, ∃ f_K : ℝ, 0 ≤ f_K ∧ ∀ t ∈ Icc 0 T,
    ∀ z ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
      ‖F t z u‖ ≤ f_K * (1 + ‖z‖ ^ σ + ‖u‖ ^ σ))
  (hlip_F : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
    ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
      ‖F t z₁ u - F t z₂ u‖ ≤ L * (1 + ‖u‖ ^ σ) * ‖z₁ - z₂‖)
  (hdiss_F : ∀ t ∈ Icc 0 T, ∀ z : E, ∀ u : U,
    ⟪z, F t z u⟫_ℝ ≤ C_F * (1 + ‖z‖ ^ 2) + C_g * (1 + ‖z‖) * ‖u‖ ^ σ)
  (ht_uc_F : ∀ R₀ : ℝ, ∀ ε > 0, ∃ δ' > 0, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
    ∀ z ∈ Metric.closedBall (0 : E) R₀, |t₁ - t₂| < δ' → ∀ u : U,
      ‖F t₁ z u - F t₂ z u‖ ≤ ε * (1 + ‖u‖ ^ σ))
  (hlip_ℓ : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc 0 T,
    ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀, ∀ u : U,
      |ℓ t z₁ u - ℓ t z₂ u| ≤ L * (1 + ‖u‖ ^ δ) * ‖z₁ - z₂‖)
  (ht_uc_ℓ : ∀ R₀ : ℝ, ∀ ε > 0, ∃ δ' > 0, ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
    ∀ z ∈ Metric.closedBall (0 : E) R₀, |t₁ - t₂| < δ' → ∀ u : U,
      |ℓ t₁ z u - ℓ t₂ z u| ≤ ε * (1 + ‖u‖ ^ δ))
  (hℓ_coerc : ∀ t ∈ Icc 0 T, ∀ z : E, ∀ u : U, ℓ₀ * ‖u‖ ^ δ ≤ ℓ t z u)
  (hlip_cT : ∀ R₀ : ℝ, ∃ L : ℝ, 0 ≤ L ∧
    ∀ z₁ ∈ Metric.closedBall (0 : E) R₀, ∀ z₂ ∈ Metric.closedBall (0 : E) R₀,
      |c_T z₁ - c_T z₂| ≤ L * ‖z₁ - z₂‖)
  (hcT_nn : ∀ z : E, 0 ≤ c_T z)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] in
include hℓ₀ hℓ_coerc in
private theorem hℓ_nn_of_coerc : ∀ t ∈ Icc 0 T, ∀ z : E, ∀ u : U, 0 ≤ ℓ t z u :=
  fun t ht z u ↦ (mul_nonneg hℓ₀.le (Real.rpow_nonneg (norm_nonneg u) δ)).trans
    (hℓ_coerc t ht z u)

include hσ hσδ hF_cont hℓ_cont hF_growth hlip_F hdiss_F in
private theorem exists_gen_const_traj {a b : ℝ} (h0a : 0 ≤ a) (hab : a ≤ b) (hbT : b ≤ T)
    (x : E) (u₀ : U) :
    ∃ y : ℝ → E, IsGenAdmissibleControlTrajOn F ℓ δ a b x (fun _ ↦ u₀) y := by
  refine exists_genAdmissibleControlTrajOn_univ_of_dissipative hab x hσ hσδ hF_cont
    (fun R₀ ↦ let ⟨f_K, hfK, hF⟩ := hF_growth R₀
      ⟨f_K, hfK, fun t ht ↦ hF t ⟨h0a.trans ht.1, ht.2.trans hbT⟩⟩)
    (fun R₀ ↦ let ⟨L, hL, hF⟩ := hlip_F R₀
      ⟨L, hL, fun t ht ↦ hF t ⟨h0a.trans ht.1, ht.2.trans hbT⟩⟩)
    (fun t ht ↦ hdiss_F t ⟨h0a.trans ht.1, ht.2.trans hbT⟩)
    (memLp_const u₀) (fun y hy_cont ↦ ?_)
  have hcomp : ContinuousOn (fun s ↦ ℓ s (y s) u₀) (Icc a b) :=
    hℓ_cont.comp_continuousOn
      (continuousOn_id.prodMk (hy_cont.prodMk continuousOn_const))
  exact hcomp.integrableOn_Icc

include hσ hσδ hF_cont hℓ_cont hF_growth hlip_F hdiss_F hℓ₀ hℓ_coerc hcT_nn in
private theorem genOptimalValueFun_nonneg_on_Icc {t : ℝ} (ht : t ∈ Icc 0 T) (x : E) :
    0 ≤ genOptimalValueFun F ℓ δ c_T T t x := by
  obtain ⟨y₀, hy₀⟩ := exists_gen_const_traj hσ hσδ hF_cont hℓ_cont hF_growth hlip_F hdiss_F
    ht.1 ht.2 le_rfl x (0 : U)
  exact genOptimalValueFun_nonneg ⟨_, genBolzaStageCost_mem_genAdmissibleCostSet hy₀⟩
    (fun s hs z u ↦ hℓ_nn_of_coerc hℓ₀ hℓ_coerc s ⟨ht.1.trans hs.1, hs.2⟩ z u) hcT_nn

include hσ hσδ hF_cont hℓ_cont hF_growth hlip_F hdiss_F hℓ₀ hℓ_coerc hcT_nn in
private theorem genOptimalValueFun_dpp_univ {t₀ t₁ : ℝ}
    (h0t₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁T : t₁ ≤ T) (x : E) :
    genOptimalValueFun F ℓ δ c_T T t₀ x =
      genLocalBellmanValue F ℓ δ (genOptimalValueFun F ℓ δ c_T T t₁) t₀ t₁ x :=
  genOptimalValueFun_eq_genLocalBellmanValue ht₀₁ ht₁T
    (fun t ht z u ↦ hℓ_nn_of_coerc hℓ₀ hℓ_coerc t ⟨h0t₀.trans ht.1, ht.2⟩ z u)
    ⟨0, by rintro _ ⟨z, rfl⟩; exact hcT_nn z⟩
    ⟨_, _, (exists_gen_const_traj hσ hσδ hF_cont hℓ_cont hF_growth hlip_F hdiss_F
      h0t₀ ht₀₁ ht₁T x (0 : U)).choose_spec⟩
    fun _ y₁ _ ↦ ⟨_, _, (exists_gen_const_traj hσ hσδ hF_cont hℓ_cont hF_growth hlip_F hdiss_F
      (h0t₀.trans ht₀₁) ht₁T le_rfl (y₁ t₁) (0 : U)).choose_spec⟩

include hσ hσδ hdiss_F in
private theorem gen_norm_le_of_dissipative_rpow_bound {a b r I_σ : ℝ} {x : E} {u : ℝ → U}
    {y : ℝ → E} (h0a : 0 ≤ a) (hbT : b ≤ T) (hr : 0 ≤ r) (hx : ‖x‖ ≤ r)
    (hy : IsGenAdmissibleControlTrajOn F ℓ δ a b x u y)
    (hu_σ : (∫ s in a..b, ‖u s‖ ^ σ) ≤ I_σ) :
    ∀ s ∈ Icc a b,
      ‖y s‖ ≤ Real.sqrt ((1 + r ^ 2) * Real.exp (2 * max C_F 0 * T + 4 * max C_g 0 * I_σ)) := by
  intro s hs
  set Cf' : ℝ := max C_F 0; set Cg' : ℝ := max C_g 0
  have hen := hy.one_add_norm_sq_le_of_dissipative hσ hσδ (le_max_right C_F 0) (le_max_right C_g 0)
    (fun τ hτ ↦ (hdiss_F τ ⟨h0a.trans hτ.1, hτ.2.trans hbT⟩ (y τ) (u τ)).trans (by
      have h1 : C_F * (1 + ‖y τ‖ ^ 2) ≤ Cf' * (1 + ‖y τ‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_left C_F 0) (by positivity)
      have h2 : C_g * (1 + ‖y τ‖) * ‖u τ‖ ^ σ ≤ Cg' * (1 + ‖y τ‖) * ‖u τ‖ ^ σ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C_g 0) (by positivity))
          (Real.rpow_nonneg (norm_nonneg _) _)
      linarith)) s hs
  have hm := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
    (Filter.Eventually.of_forall fun τ ↦ by positivity)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hy.le).mpr
      (integrableOn_one_add_norm_rpow (by linarith) hσδ.le hy.memLp_control (2 * Cf') (4 * Cg')))
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hy.le).mpr
      ((integrableOn_norm_rpow_of_memLp (by linarith) hσδ.le hy.memLp_control).const_mul
        (4 * Cg'))),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hm
  have hint : (∫ τ in a..s, (2 * Cf' + 4 * Cg' * ‖u τ‖ ^ σ)) ≤ 2 * Cf' * T + 4 * Cg' * I_σ := by
    nlinarith [h0a, hs.1, hs.2, hbT, le_max_right C_F 0, le_max_right C_g 0, hu_σ]
  have hx_r : ‖x‖ ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [norm_nonneg x, hr]) hx
  have hsq : ‖y s‖ ^ 2 ≤ (1 + r ^ 2) * Real.exp (2 * Cf' * T + 4 * Cg' * I_σ) := by
    linarith [mul_le_mul (by linarith : 1 + ‖x‖ ^ 2 ≤ 1 + r ^ 2)
      (Real.exp_le_exp.mpr hint) (Real.exp_nonneg _) (by positivity)]
  rw [← Real.sqrt_sq (norm_nonneg (y s))]; exact Real.sqrt_le_sqrt hsq

omit [CompleteSpace E] in
include hσ hσδ hℓ₀ hℓ_coerc in
private theorem integral_norm_rpow_delta_le_of_cost_bound
    {a b B : ℝ} {x : E} {u : ℝ → U} {y : ℝ → E} (h0a : 0 ≤ a) (hbT : b ≤ T)
    (hy : IsGenAdmissibleControlTrajOn F ℓ δ a b x u y)
    (hrun_le : (∫ s in a..b, ℓ s (y s) (u s)) ≤ B) :
    (∫ s in a..b, ‖u s‖ ^ δ) ≤ B / ℓ₀ := by
  have hδ_pos : 0 < δ := by linarith
  have hu_δ : IntegrableOn (fun s ↦ ‖u s‖ ^ δ) (Icc a b) volume :=
    integrableOn_norm_rpow_of_memLp hδ_pos le_rfl hy.memLp_control
  have h1 := intervalIntegral.integral_mono_on hy.le
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hy.le).mpr (hu_δ.const_mul ℓ₀))
    hy.intervalIntegrable_cost
    fun s hs ↦ hℓ_coerc s ⟨h0a.trans hs.1, hs.2.trans hbT⟩ (y s) (u s)
  rw [intervalIntegral.integral_const_mul] at h1
  rw [le_div_iff₀ hℓ₀, mul_comm]; linarith

include hσ hσδ hF_cont hℓ_cont hF_growth hlip_F hdiss_F hℓ₀ hlip_ℓ hℓ_coerc hlip_cT hcT_nn in
private theorem exists_genOptimalValueFun_upper_bound_on_ball
    (hT0 : 0 ≤ T) {r : ℝ} (hr : 0 < r) :
    ∃ V_max : ℝ, 0 ≤ V_max ∧ ∀ t ∈ Icc 0 T, ∀ x ∈ Metric.closedBall (0 : E) r,
      genOptimalValueFun F ℓ δ c_T T t x ≤ V_max := by
  set R_z : ℝ := Real.sqrt ((1 + r ^ 2) * Real.exp (2 * max C_F 0 * T + 4 * max C_g 0 * 0))
  have hRz_nn : 0 ≤ R_z := Real.sqrt_nonneg _
  have hℓ0_cont : Continuous (fun s : ℝ ↦ ℓ s 0 0) :=
    hℓ_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  obtain ⟨M_0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hℓ0_cont.continuousOn
  obtain ⟨Lℓ, hLℓ, hLℓ_b⟩ := hlip_ℓ R_z
  obtain ⟨LcT, hLcT, hLcT_b⟩ := hlip_cT R_z
  set M_ℓ : ℝ := max M_0 0 + Lℓ * R_z
  have hMℓ_nn : 0 ≤ M_ℓ := by positivity
  set V_max : ℝ := T * M_ℓ + (c_T 0 + LcT * R_z)
  refine ⟨V_max, by dsimp only [V_max]; have := hcT_nn 0; positivity, fun t ht x hx ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := exists_gen_const_traj hσ hσδ hF_cont hℓ_cont hF_growth hlip_F hdiss_F
    ht.1 ht.2 le_rfl x (0 : U)
  have hbdd : BddBelow (genAdmissibleCostSet F ℓ δ c_T t T x) :=
    bddBelow_genAdmissibleCostSet x
      (fun s hs z u ↦ hℓ_nn_of_coerc hℓ₀ hℓ_coerc s ⟨ht.1.trans hs.1, hs.2⟩ z u)
      ⟨0, by rintro _ ⟨z, rfl⟩; exact hcT_nn z⟩
  have hv_le := genLocalBellmanValue_le_of_admissible hbdd hy₀
  rw [← genOptimalValueFun_def, genBolzaStageCost_apply] at hv_le
  have hy₀_R : ∀ s ∈ Icc t T, ‖y₀ s‖ ≤ R_z :=
    gen_norm_le_of_dissipative_rpow_bound hσ hσδ hdiss_F ht.1 le_rfl hr.le
      (mem_closedBall_zero_iff.mp hx) hy₀ (by
        simp [Real.zero_rpow (show σ ≠ 0 by linarith)])
  have hℓ_int_le : (∫ s in t..T, ℓ s (y₀ s) 0) ≤ T * M_ℓ := by
    have hδ_pos : 0 < δ := by linarith
    have hmono := intervalIntegral.integral_mono_on ht.2 hy₀.intervalIntegrable_cost
      intervalIntegrable_const (g := fun _ ↦ M_ℓ) fun s hs ↦ by
        have hsT : s ∈ Icc 0 T := ⟨ht.1.trans hs.1, hs.2⟩
        have hdiff := hLℓ_b s hsT (y₀ s) (mem_closedBall_zero_iff.mpr (hy₀_R s hs))
          0 (Metric.mem_closedBall_self hRz_nn) (0 : U)
        rw [norm_zero, Real.zero_rpow hδ_pos.ne', add_zero, mul_one, sub_zero] at hdiff
        have h0s : |ℓ s 0 0| ≤ M_0 := by simpa only [Real.norm_eq_abs] using hM0 s hsT
        have h0s' : ℓ s 0 0 ≤ max M_0 0 := (le_abs_self _).trans (h0s.trans (le_max_left _ _))
        linarith [(abs_sub_le_iff.mp hdiff).1, mul_le_mul_of_nonneg_left (hy₀_R s hs) hLℓ]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    nlinarith [ht.1, ht.2, hMℓ_nn]
  have hcT_b : c_T (y₀ T) ≤ c_T 0 + LcT * R_z := by
    have hTR := hy₀_R T (right_mem_Icc.mpr ht.2)
    have hl := hLcT_b (y₀ T) (mem_closedBall_zero_iff.mpr hTR) 0
      (Metric.mem_closedBall_self hRz_nn)
    rw [sub_zero] at hl
    linarith [(abs_sub_le_iff.mp hl).1, mul_le_mul_of_nonneg_left hTR hLcT]
  dsimp only [V_max]; linarith

include hσ hσδ hℓ₀ hF_cont hℓ_cont hF_growth hlip_F hdiss_F hℓ_coerc hcT_nn in
/-- **Viscosity subsolution property of `genOptimalValueFun`** on `(0, T) × E` from the
general Bellman dynamic programming principle. -/
theorem isHJBSubsolutionOn_genOptimalValueFun :
    IsHJBSubsolutionOn (genHJBHamiltonian F ℓ) (Ioo 0 T) Set.univ
      (genOptimalValueFun F ℓ δ c_T T) := by
  set vStar := genOptimalValueFun F ℓ δ c_T T
  rw [isHJBSubsolutionOn_iff]
  intro t₀ ht₀ x₀ _ φ hφ hmax
  have hsub_ineq : ∀ u₀ : U,
      -deriv (fun t ↦ φ t x₀) t₀ - ⟪gradient (φ t₀) x₀, F t₀ x₀ u₀⟫_ℝ - ℓ t₀ x₀ u₀ ≤ 0 := by
    intro u₀
    by_contra! hpos
    set θ : ℝ := (-deriv (fun t ↦ φ t x₀) t₀ -
      ⟪gradient (φ t₀) x₀, F t₀ x₀ u₀⟫_ℝ - ℓ t₀ x₀ u₀) / 2
    have hθ : 0 < θ := by positivity
    let G_fn : ℝ × E → ℝ := fun q ↦
      fderiv ℝ (Function.uncurry φ) q (1, F q.1 q.2 u₀) + ℓ q.1 q.2 u₀
    have hG₀ : G_fn (t₀, x₀) = -2 * θ := by
      dsimp only [G_fn, θ]
      rw [← gen_deriv_add_fderiv_eq_fderiv_uncurry hφ, ← inner_gradient_left]; ring
    have hrhs_cont : Continuous (fun q : ℝ × E ↦ ((1 : ℝ), F q.1 q.2 u₀)) :=
      continuous_const.prodMk (hF_cont.comp (continuous_fst.prodMk
        (continuous_snd.prodMk continuous_const)))
    have hrun_cont : Continuous (fun q : ℝ × E ↦ ℓ q.1 q.2 u₀) :=
      hℓ_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    have hG_cont : ContinuousAt G_fn (t₀, x₀) :=
      ((hφ.continuousAt_fderiv one_ne_zero).clm_apply hrhs_cont.continuousAt).add
        hrun_cont.continuousAt
    have hev_lt : ∀ᶠ q in 𝓝 (t₀, x₀), G_fn q < -θ :=
      hG_cont.eventually (gt_mem_nhds (by rw [hG₀]; linarith))
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.mp
      ((hφ.eventually (by decide)).and (hev_lt.and hmax))
    obtain ⟨y, hy⟩ := exists_gen_const_traj hσ hσδ hF_cont hℓ_cont hF_growth hlip_F hdiss_F
      ht₀.1.le ht₀.2.le le_rfl x₀ u₀
    have hγ_ev : ∀ᶠ s in 𝓝[Icc t₀ T] t₀, (s, y s) ∈ Metric.ball (t₀, x₀) ρ := by
      have h0 : (t₀, y t₀) = (t₀, x₀) := by rw [hy.init_eq]
      exact ((continuousOn_id.prodMk hy.continuousOn) t₀ (left_mem_Icc.mpr ht₀.2.le)).eventually
        (h0 ▸ Metric.ball_mem_nhds (t₀, x₀) hρ_pos)
    obtain ⟨δ_t, hδt_pos, hδt_sub⟩ := Metric.mem_nhdsWithin_iff.mp hγ_ev
    set h : ℝ := min ((T - t₀) / 2) (δ_t / 2)
    have hh_pos : 0 < h := lt_min (by linarith [ht₀.2]) (by positivity)
    have ht₁_le : t₀ + h ≤ T := by
      have := min_le_left ((T - t₀) / 2) (δ_t / 2); linarith [ht₀.2]
    have hy_in : ∀ s ∈ Icc t₀ (t₀ + h), (s, y s) ∈ Metric.ball (t₀, x₀) ρ := fun s hs ↦ by
      refine hδt_sub ⟨?_, ⟨hs.1, hs.2.trans ht₁_le⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have h_lt : h < δ_t :=
        (min_le_right ((T - t₀) / 2) (δ_t / 2)).trans_lt (by linarith)
      linarith [hs.2]
    have hy_h := hy.restrict_left (by linarith) ht₁_le
    have hdpp := genOptimalValueFun_dpp_univ hσ hσδ hℓ₀ hF_cont hℓ_cont hF_growth hlip_F hdiss_F
      hℓ_coerc hcT_nn ht₀.1.le (by linarith) ht₁_le x₀
    have hbdd_loc : BddBelow (genAdmissibleCostSet F ℓ δ (vStar (t₀ + h)) t₀ (t₀ + h) x₀) :=
      bddBelow_genAdmissibleCostSet x₀
        (fun s hs z u ↦ hℓ_nn_of_coerc hℓ₀ hℓ_coerc s ⟨ht₀.1.le.trans hs.1, hs.2.trans ht₁_le⟩ z u)
        ⟨0, fun _ ⟨z, hz⟩ ↦ hz ▸ genOptimalValueFun_nonneg_on_Icc hσ hσδ hℓ₀ hF_cont hℓ_cont
          hF_growth hlip_F hdiss_F hℓ_coerc hcT_nn ⟨by linarith [ht₀.1], ht₁_le⟩ z⟩
    have hv_le := genLocalBellmanValue_le_of_admissible hbdd_loc hy_h
    rw [← hdpp, genBolzaStageCost_apply] at hv_le
    have hmax_end := (hρ_ball (hy_in (t₀ + h) (right_mem_Icc.mpr (by linarith)))).2.2
    have hφ_cd : ∀ s ∈ Icc t₀ (t₀ + h), ContDiffAt ℝ 1 (Function.uncurry φ) (s, y s) :=
      fun s hs ↦ (hρ_ball (hy_in s hs)).1
    have hftc := hy_h.sub_eq_integral_fderiv_uncurry hφ_cd; rw [hy.init_eq] at hftc
    have hi_ftc := hy_h.intervalIntegrable_fderiv_uncurry hφ_cd
    have hi_run := hy_h.intervalIntegrable_cost
    have hsum_le := intervalIntegral.integral_mono_on (by linarith) (hi_ftc.add hi_run)
      intervalIntegrable_const (g := fun _ ↦ -θ) fun s hs ↦ (hρ_ball (hy_in s hs)).2.1.le
    rw [intervalIntegral.integral_add hi_ftc hi_run, ← hftc,
      intervalIntegral.integral_const, smul_eq_mul] at hsum_le
    rw [show (t₀ + h - t₀) * (-θ) = -θ * h by ring] at hsum_le
    nlinarith [hh_pos, hθ]
  have hH_le : genHJBHamiltonian F ℓ t₀ x₀ (gradient (φ t₀) x₀) ≤
      deriv (fun t ↦ φ t x₀) t₀ :=
    genHJBHamiltonian_le (B := deriv (fun t ↦ φ t x₀) t₀) fun u₀ ↦ by linarith [hsub_ineq u₀]
  linarith

include hσ hσδ hℓ₀ hF_growth hlip_F ht_uc_F hlip_ℓ ht_uc_ℓ hℓ_coerc in
private theorem exists_ball_deriv_add_genRunningCost_ge
    {t₀ θ : ℝ} {x₀ : E} {ψ : ℝ → E → ℝ}
    (ht₀ : t₀ ∈ Icc 0 T) (hθ : 0 < θ) (hψ : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀))
    (hH_lt : -deriv (fun t ↦ ψ t x₀) t₀ +
      genHJBHamiltonian F ℓ t₀ x₀ (gradient (ψ t₀) x₀) = -2 * θ) :
    ∃ ρ > 0, ∀ q ∈ Metric.ball (t₀, x₀) ρ,
      ContDiffAt ℝ 1 (Function.uncurry ψ) q ∧
        (q.1 ∈ Icc 0 T → ∀ u : U,
          θ ≤ fderiv ℝ (Function.uncurry ψ) q (1, F q.1 q.2 u) + ℓ q.1 q.2 u) := by
  let Dψ : ℝ × E → ((ℝ × E) →L[ℝ] ℝ) := fderiv ℝ (Function.uncurry ψ)
  have hDψ_cont : ContinuousAt Dψ (t₀, x₀) := hψ.continuousAt_fderiv one_ne_zero
  let G : ℝ × E → U → ℝ := fun q u ↦ Dψ q (1, F q.1 q.2 u) + ℓ q.1 q.2 u
  obtain ⟨fK₀, hfK₀, hF₀⟩ := hF_growth ‖x₀‖
  have hG₀ : ∀ u : U, 2 * θ ≤ G (t₀, x₀) u := fun u ↦ by
    have hle := le_genHJBHamiltonian (p := gradient (ψ t₀) x₀) hσ hσδ hℓ₀ hfK₀
      (hF₀ t₀ ht₀ x₀ (mem_closedBall_zero_iff.mpr le_rfl)) (hℓ_coerc t₀ ht₀ x₀) u
    dsimp only [G, Dψ]
    rw [← gen_deriv_add_fderiv_eq_fderiv_uncurry hψ, ← inner_gradient_left]; linarith
  set R₀ : ℝ := ‖x₀‖ + 1
  have hR₀_pos : 0 < R₀ := by positivity
  obtain ⟨f_K, hfK, hF_b⟩ := hF_growth R₀
  obtain ⟨L_F, hLF, hF_lip⟩ := hlip_F R₀
  obtain ⟨L_ℓ, hLℓ, hℓ_lip⟩ := hlip_ℓ R₀
  set K_D : ℝ := ‖Dψ (t₀, x₀)‖ + 1
  have hKD_pos : 0 < K_D := by positivity
  have hσ_nn : 0 ≤ σ := by linarith
  have hδ_nn : 0 ≤ δ := by linarith
  set C₀ : ℝ := K_D * (1 + f_K * (1 + R₀ ^ σ))
  obtain ⟨M_u, hMu_nn, hMu_b⟩ := exists_norm_bound_superlinear_coercivity
    (U := U) hσ hσδ hℓ₀ (C₀ := C₀) (C₁ := K_D * f_K) (B := θ)
  have hlarge_u : ∀ q : ℝ × E, q.1 ∈ Icc 0 T → ‖q.2 - x₀‖ < 1 → ‖Dψ q‖ < K_D →
      ∀ u : U, M_u ≤ ‖u‖ → θ ≤ G q u := by
    intro q hq1 hqx hD u hu
    have hq2_R₀ : q.2 ∈ Metric.closedBall (0 : E) R₀ := mem_closedBall_zero_iff.mpr <|
      (norm_le_insert' q.2 x₀).trans (by dsimp only [R₀]; linarith)
    have hFq : ‖F q.1 q.2 u‖ ≤ f_K * (1 + R₀ ^ σ + ‖u‖ ^ σ) := by
      refine (hF_b q.1 hq1 q.2 hq2_R₀ u).trans (mul_le_mul_of_nonneg_left ?_ hfK)
      gcongr; exact mem_closedBall_zero_iff.mp hq2_R₀
    have hrhs : ‖((1 : ℝ), F q.1 q.2 u)‖ ≤ 1 + f_K * (1 + R₀ ^ σ) + f_K * ‖u‖ ^ σ := by
      rw [Prod.norm_def, norm_one]
      have hpos : 0 ≤ f_K * (1 + R₀ ^ σ) + f_K * ‖u‖ ^ σ := by positivity
      have heq : f_K * (1 + R₀ ^ σ + ‖u‖ ^ σ) = f_K * (1 + R₀ ^ σ) + f_K * ‖u‖ ^ σ := by ring
      exact max_le (by linarith) (hFq.trans (by linarith))
    have hlin : -(C₀ + |K_D * f_K| * ‖u‖ ^ σ) ≤ Dψ q (1, F q.1 q.2 u) := by
      have habs : |K_D * f_K| = K_D * f_K := abs_of_nonneg (mul_nonneg hKD_pos.le hfK)
      have h1 : ‖Dψ q (1, F q.1 q.2 u)‖ ≤ C₀ + |K_D * f_K| * ‖u‖ ^ σ := by
        rw [habs]
        calc ‖Dψ q (1, F q.1 q.2 u)‖
          _ ≤ ‖Dψ q‖ * ‖((1 : ℝ), F q.1 q.2 u)‖ := (Dψ q).le_opNorm _
          _ ≤ K_D * (1 + f_K * (1 + R₀ ^ σ) + f_K * ‖u‖ ^ σ) :=
              mul_le_mul hD.le hrhs (norm_nonneg _) hKD_pos.le
          _ = C₀ + K_D * f_K * ‖u‖ ^ σ := by dsimp only [C₀]; ring
      rw [Real.norm_eq_abs] at h1
      linarith [neg_abs_le (Dψ q (1, F q.1 q.2 u))]
    have hco : θ + (C₀ + |K_D * f_K| * ‖u‖ ^ σ) ≤ ℓ q.1 q.2 u :=
      (hMu_b u hu).trans (hℓ_coerc q.1 hq1 q.2 u)
    dsimp only [G]; linarith
  set s_σ : ℝ := 1 + M_u ^ σ
  set s_δ : ℝ := 1 + M_u ^ δ
  have hsσ_pos : 0 < s_σ := by positivity
  have hsδ_pos : 0 < s_δ := by positivity
  set ε_F : ℝ := θ / (6 * K_D * s_σ)
  set ε_ℓ : ℝ := θ / (6 * s_δ)
  obtain ⟨δ_tF, hδtF_pos, hδtF⟩ := ht_uc_F R₀ ε_F (by positivity)
  obtain ⟨δ_tℓ, hδtℓ_pos, hδtℓ⟩ := ht_uc_ℓ R₀ ε_ℓ (by positivity)
  set C_F0 : ℝ := 1 + f_K * (1 + R₀ ^ σ + M_u ^ σ)
  have hev_D1 : ∀ᶠ q in 𝓝 (t₀, x₀), ‖Dψ q - Dψ (t₀, x₀)‖ < θ / (3 * (C_F0 + 1)) := by
    have h1 : ContinuousAt (fun q : ℝ × E ↦ ‖Dψ q - Dψ (t₀, x₀)‖) (t₀, x₀) :=
      continuous_norm.continuousAt.comp (hDψ_cont.sub continuousAt_const)
    exact h1.eventually (gt_mem_nhds (by dsimp only; rw [sub_self, norm_zero]; positivity))
  have hev_D2 : ∀ᶠ q in 𝓝 (t₀, x₀), ‖Dψ q‖ < K_D :=
    (continuous_norm.continuousAt.comp hDψ_cont).eventually
      (gt_mem_nhds (by dsimp only [Function.comp_def, K_D]; linarith))
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_ball⟩ := Metric.mem_nhds_iff.mp
    ((hψ.eventually (by decide)).and (hev_D1.and hev_D2))
  set ρ_x : ℝ := min 1 (min (θ / (6 * (K_D * L_F * s_σ + 1))) (θ / (6 * (L_ℓ * s_δ + 1))))
  set ρ : ℝ := min ρ₀ (min δ_tF (min δ_tℓ ρ_x))
  have hρ_pos : 0 < ρ := lt_min hρ₀_pos (lt_min hδtF_pos (lt_min hδtℓ_pos
    (lt_min one_pos (lt_min (by positivity) (by positivity)))))
  refine ⟨ρ, hρ_pos, fun q hq ↦ ?_⟩
  have hq0 : q ∈ Metric.ball (t₀, x₀) ρ₀ := Metric.ball_subset_ball (min_le_left _ _) hq
  obtain ⟨hψq, hD_sub, hD_b⟩ := hρ₀_ball hq0
  refine ⟨hψq, fun hq1 u ↦ ?_⟩
  have hq_dist := Metric.mem_ball.mp hq
  rw [Prod.dist_eq, max_lt_iff] at hq_dist
  have hdt : |q.1 - t₀| < min δ_tF δ_tℓ := by
    refine lt_min ?_ ?_
    · simpa only [Real.dist_eq] using hq_dist.1.trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
    · simpa only [Real.dist_eq] using hq_dist.1.trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdx : ‖q.2 - x₀‖ < ρ_x := by
    simpa only [dist_eq_norm] using hq_dist.2.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hdx1 : ‖q.2 - x₀‖ < 1 := hdx.trans_le (min_le_left _ _)
  by_cases hu : M_u ≤ ‖u‖
  · exact hlarge_u q hq1 hdx1 hD_b u hu
  · push Not at hu
    have hu_σ : 1 + ‖u‖ ^ σ ≤ s_σ := by
      dsimp only [s_σ]; gcongr
    have hu_δ : 1 + ‖u‖ ^ δ ≤ s_δ := by
      dsimp only [s_δ]; gcongr
    have hx₀_R₀ : x₀ ∈ Metric.closedBall (0 : E) R₀ :=
      mem_closedBall_zero_iff.mpr (by dsimp only [R₀]; linarith)
    have hq2_R₀ : q.2 ∈ Metric.closedBall (0 : E) R₀ := mem_closedBall_zero_iff.mpr <|
      (norm_le_insert' q.2 x₀).trans (by dsimp only [R₀]; linarith)
    have hF_diff : ‖F q.1 q.2 u - F t₀ x₀ u‖ ≤ θ / (3 * K_D) := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (F q.1 q.2 u) (F q.1 x₀ u) (F t₀ x₀ u)
      have h1 : ‖F q.1 q.2 u - F q.1 x₀ u‖ ≤ θ / (6 * K_D) := by
        have hstep := (hF_lip q.1 hq1 q.2 hq2_R₀ x₀ hx₀_R₀ u).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu_σ hLF) (norm_nonneg _))
        have hbx : ‖q.2 - x₀‖ ≤ θ / (6 * (K_D * L_F * s_σ + 1)) :=
          hdx.le.trans ((min_le_right _ _).trans (min_le_left _ _))
        calc ‖F q.1 q.2 u - F q.1 x₀ u‖ ≤ L_F * s_σ * ‖q.2 - x₀‖ := hstep
          _ ≤ L_F * s_σ * (θ / (6 * (K_D * L_F * s_σ + 1))) :=
              mul_le_mul_of_nonneg_left hbx (by positivity)
          _ ≤ θ / (6 * K_D) := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [hθ, hKD_pos, mul_nonneg hLF hsσ_pos.le]
      have h2 : ‖F q.1 x₀ u - F t₀ x₀ u‖ ≤ θ / (6 * K_D) := by
        have hstep := (hδtF q.1 hq1 t₀ ht₀ x₀ hx₀_R₀ (lt_min_iff.mp hdt).1 u).trans
          (mul_le_mul_of_nonneg_left hu_σ (by positivity))
        exact hstep.trans_eq (by dsimp only [ε_F]; field_simp [hKD_pos.ne', hsσ_pos.ne'])
      have hdiv : θ / (6 * K_D) + θ / (6 * K_D) = θ / (3 * K_D) := by
        field_simp [hKD_pos.ne']; ring
      linarith
    have hterm1 : |Dψ q (0, F q.1 q.2 u - F t₀ x₀ u)| ≤ θ / 3 := by
      calc |Dψ q (0, F q.1 q.2 u - F t₀ x₀ u)|
        _ = ‖Dψ q (0, F q.1 q.2 u - F t₀ x₀ u)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖Dψ q‖ * ‖((0 : ℝ), F q.1 q.2 u - F t₀ x₀ u)‖ := (Dψ q).le_opNorm _
        _ ≤ K_D * ‖F q.1 q.2 u - F t₀ x₀ u‖ := by
            simpa [Prod.norm_def] using mul_le_mul_of_nonneg_right hD_b.le (norm_nonneg _)
        _ ≤ K_D * (θ / (3 * K_D)) := mul_le_mul_of_nonneg_left hF_diff hKD_pos.le
        _ = θ / 3 := by field_simp [hKD_pos.ne']
    have hterm2 : |(Dψ q - Dψ (t₀, x₀)) (1, F t₀ x₀ u)| ≤ θ / 3 := by
      have hF0_b : ‖((1 : ℝ), F t₀ x₀ u)‖ ≤ C_F0 := by
        have hr1 : ‖x₀‖ ^ σ ≤ R₀ ^ σ :=
          Real.rpow_le_rpow (norm_nonneg _) (mem_closedBall_zero_iff.mp hx₀_R₀) hσ_nn
        have hr2 : ‖u‖ ^ σ ≤ M_u ^ σ := Real.rpow_le_rpow (norm_nonneg _) hu.le hσ_nn
        have hb : ‖F t₀ x₀ u‖ ≤ f_K * (1 + R₀ ^ σ + M_u ^ σ) :=
          (hF_b t₀ ht₀ x₀ hx₀_R₀ u).trans (mul_le_mul_of_nonneg_left (by linarith) hfK)
        rw [Prod.norm_def, norm_one]
        have hCf_nn : 0 ≤ f_K * (1 + R₀ ^ σ + M_u ^ σ) := by positivity
        exact max_le (by dsimp only [C_F0]; linarith) (hb.trans (by dsimp only [C_F0]; linarith))
      calc |(Dψ q - Dψ (t₀, x₀)) (1, F t₀ x₀ u)|
        _ = ‖(Dψ q - Dψ (t₀, x₀)) (1, F t₀ x₀ u)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖Dψ q - Dψ (t₀, x₀)‖ * ‖((1 : ℝ), F t₀ x₀ u)‖ := (Dψ q - Dψ (t₀, x₀)).le_opNorm _
        _ ≤ (θ / (3 * (C_F0 + 1))) * C_F0 :=
            mul_le_mul hD_sub.le hF0_b (norm_nonneg _) (by positivity)
        _ ≤ θ / 3 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [hθ, show 0 ≤ C_F0 by positivity]
    have hterm3 : |ℓ q.1 q.2 u - ℓ t₀ x₀ u| ≤ θ / 3 := by
      have h1 : |ℓ q.1 q.2 u - ℓ q.1 x₀ u| ≤ θ / 6 := by
        have hstep := (hℓ_lip q.1 hq1 q.2 hq2_R₀ x₀ hx₀_R₀ u).trans
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu_δ hLℓ) (norm_nonneg _))
        have hbx : ‖q.2 - x₀‖ ≤ θ / (6 * (L_ℓ * s_δ + 1)) :=
          hdx.le.trans ((min_le_right _ _).trans (min_le_right _ _))
        calc |ℓ q.1 q.2 u - ℓ q.1 x₀ u| ≤ L_ℓ * s_δ * ‖q.2 - x₀‖ := hstep
          _ ≤ L_ℓ * s_δ * (θ / (6 * (L_ℓ * s_δ + 1))) :=
              mul_le_mul_of_nonneg_left hbx (by positivity)
          _ ≤ θ / 6 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [hθ, mul_nonneg hLℓ hsδ_pos.le]
      have h2 : |ℓ q.1 x₀ u - ℓ t₀ x₀ u| ≤ θ / 6 := by
        have hstep := (hδtℓ q.1 hq1 t₀ ht₀ x₀ hx₀_R₀ (lt_min_iff.mp hdt).2 u).trans
          (mul_le_mul_of_nonneg_left hu_δ (by positivity))
        exact hstep.trans_eq (by dsimp only [ε_ℓ]; field_simp [hsδ_pos.ne'])
      exact (abs_sub_le (ℓ q.1 q.2 u) (ℓ q.1 x₀ u) (ℓ t₀ x₀ u)).trans (by linarith)
    have hsplit : Dψ q (1, F q.1 q.2 u) - Dψ (t₀, x₀) (1, F t₀ x₀ u) =
        Dψ q (0, F q.1 q.2 u - F t₀ x₀ u) + (Dψ q - Dψ (t₀, x₀)) (1, F t₀ x₀ u) := by
      have hp : ((1 : ℝ), F q.1 q.2 u) - ((1 : ℝ), F t₀ x₀ u) =
          ((0 : ℝ), F q.1 q.2 u - F t₀ x₀ u) := by ext <;> simp
      rw [show Dψ q (1, F q.1 q.2 u) - Dψ (t₀, x₀) (1, F t₀ x₀ u) =
        (Dψ q (1, F q.1 q.2 u) - Dψ q (1, F t₀ x₀ u)) +
          (Dψ q (1, F t₀ x₀ u) - Dψ (t₀, x₀) (1, F t₀ x₀ u)) by ring,
        ← map_sub, hp, ← sub_apply]
    have hG_diff : |G q u - G (t₀, x₀) u| ≤ θ := by
      have heq : G q u - G (t₀, x₀) u =
          Dψ q (0, F q.1 q.2 u - F t₀ x₀ u) + (Dψ q - Dψ (t₀, x₀)) (1, F t₀ x₀ u) +
            (ℓ q.1 q.2 u - ℓ t₀ x₀ u) := by
        dsimp only [G]; linarith [hsplit]
      rw [heq]
      exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    change θ ≤ G q u
    linarith [hG₀ u, abs_le.mp hG_diff]

include hσ hσδ hℓ₀ hF_cont hℓ_cont hF_growth hlip_F hdiss_F ht_uc_F hlip_ℓ ht_uc_ℓ
  hℓ_coerc hcT_nn in
/-- **Viscosity supersolution property of `genOptimalValueFun`** on `(0, T) × E` from the
general Bellman dynamic programming principle and superlinear control coercivity. -/
theorem isHJBSupersolutionOn_genOptimalValueFun :
    IsHJBSupersolutionOn (genHJBHamiltonian F ℓ) (Ioo 0 T) Set.univ
      (genOptimalValueFun F ℓ δ c_T T) := by
  set vStar := genOptimalValueFun F ℓ δ c_T T
  rw [isHJBSupersolutionOn_iff]
  intro t₀ ht₀ x₀ _ ψ hψ hmin
  by_contra! hneg
  set θ : ℝ := -(-deriv (fun t ↦ ψ t x₀) t₀ +
    genHJBHamiltonian F ℓ t₀ x₀ (gradient (ψ t₀) x₀)) / 2
  have hθ : 0 < θ := by dsimp only [θ]; linarith
  have ht₀_mem : t₀ ∈ Icc 0 T := ⟨ht₀.1.le, ht₀.2.le⟩
  obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := exists_ball_deriv_add_genRunningCost_ge hσ hσδ hℓ₀ hF_growth
    hlip_F ht_uc_F hlip_ℓ ht_uc_ℓ hℓ_coerc ht₀_mem hθ hψ (by dsimp only [θ]; ring)
  obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.mem_nhds_iff.mp hmin
  set ρ : ℝ := min ρ₁ ρ₂
  have hρ_pos : 0 < ρ := lt_min hρ₁_pos hρ₂_pos
  have hv0_nn := genOptimalValueFun_nonneg_on_Icc hσ hσδ hℓ₀ hF_cont hℓ_cont hF_growth hlip_F
    hdiss_F hℓ_coerc hcT_nn ht₀_mem x₀
  set C_cost : ℝ := vStar t₀ x₀ + θ * T
  have hCcost_nn : 0 ≤ C_cost := by linarith [hv0_nn, mul_nonneg hθ.le (ht₀.1.trans ht₀.2).le]
  have hσ_pos : 0 < σ := by linarith
  have hδ_pos : 0 < δ := by linarith
  set α : ℝ := 1 - σ / δ
  have hα_pos : 0 < α := sub_pos.mpr ((div_lt_one hδ_pos).mpr hσδ)
  have hα_le1 : α ≤ 1 := by dsimp only [α]; linarith [div_nonneg hσ_pos.le hδ_pos.le]
  have hT_nn : 0 ≤ T := (ht₀.1.trans ht₀.2).le
  set I_ctrl : ℝ := 2 * T ^ α * (C_cost / ℓ₀ + 1) ^ (σ / δ)
  set R₀_tr : ℝ := Real.sqrt
    ((1 + ‖x₀‖ ^ 2) * Real.exp (2 * max C_F 0 * T + 4 * max C_g 0 * I_ctrl))
  obtain ⟨f_K, hfK, hF_b⟩ := hF_growth R₀_tr
  set C_ex : ℝ := f_K * (1 + R₀_tr ^ σ) + f_K * 2 * (C_cost / ℓ₀ + 1) ^ (σ / δ)
  have hCex_nn : 0 ≤ C_ex := by positivity
  set h_cap : ℝ := (ρ / (2 * (C_ex + 1))) ^ (1 / α)
  have hhcap_pos : 0 < h_cap := Real.rpow_pos_of_pos (by positivity) _
  set h : ℝ := min ((T - t₀) / 2) (min 1 (min (ρ / 2) h_cap))
  have hh_pos : 0 < h := lt_min (by linarith [ht₀.2])
    (lt_min zero_lt_one (lt_min (by positivity) hhcap_pos))
  have hh_le1 : h ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have ht₁_le : t₀ + h ≤ T := by
    have := min_le_left ((T - t₀) / 2) (min 1 (min (ρ / 2) h_cap)); linarith [ht₀.2]
  have hh_le_T : h ≤ T := by linarith [ht₀.1]
  have hh_le_ρ2 : h ≤ ρ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_le_cap : h ≤ h_cap :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hdpp := genOptimalValueFun_dpp_univ hσ hσδ hℓ₀ hF_cont hℓ_cont hF_growth hlip_F hdiss_F
    hℓ_coerc hcT_nn ht₀.1.le (by linarith) ht₁_le x₀
  obtain ⟨y₀_loc, hy₀_loc⟩ := exists_gen_const_traj hσ hσδ hF_cont hℓ_cont hF_growth hlip_F hdiss_F
    ht₀.1.le (by linarith) ht₁_le x₀ (0 : U)
  obtain ⟨u_h, y_h, hy_h, hopt_h⟩ := exists_genAdmissible_lt_genLocalBellmanValue_add
    ⟨_, genBolzaStageCost_mem_genAdmissibleCostSet hy₀_loc⟩ (ε := θ * h / 2) (by positivity)
  rw [← hdpp, genBolzaStageCost_apply] at hopt_h
  have hv1_nn := genOptimalValueFun_nonneg_on_Icc hσ hσδ hℓ₀ hF_cont hℓ_cont hF_growth hlip_F
    hdiss_F hℓ_coerc hcT_nn ⟨by linarith [ht₀.1], ht₁_le⟩ (y_h (t₀ + h))
  have hrun_le : (∫ s in t₀..(t₀ + h), ℓ s (y_h s) (u_h s)) ≤ C_cost := by
    nlinarith [hθ, hh_le_T, hh_pos]
  have hu_δ : (∫ s in t₀..(t₀ + h), ‖u_h s‖ ^ δ) ≤ C_cost / ℓ₀ :=
    integral_norm_rpow_delta_le_of_cost_bound hσ hσδ hℓ₀ hℓ_coerc ht₀.1.le ht₁_le hy_h hrun_le
  have hu_σ : (∫ s in t₀..(t₀ + h), ‖u_h s‖ ^ σ) ≤ 2 * h ^ α * (C_cost / ℓ₀ + 1) ^ (σ / δ) := by
    have hb := intervalIntegral_norm_rpow_le_of_rpow_lt hy_h.le hσ_pos hσδ (by positivity)
      hy_h.memLp_control hu_δ
    simpa only [show t₀ + h - t₀ = h by ring, α] using hb
  have hu_σ_T : (∫ s in t₀..(t₀ + h), ‖u_h s‖ ^ σ) ≤ I_ctrl :=
    hu_σ.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh_pos.le hh_le_T hα_pos.le) zero_le_two)
      (Real.rpow_nonneg (by positivity) _))
  have hy_in_R0 : ∀ s ∈ Icc t₀ (t₀ + h), ‖y_h s‖ ≤ R₀_tr :=
    gen_norm_le_of_dissipative_rpow_bound hσ hσδ hdiss_F ht₀.1.le ht₁_le (norm_nonneg x₀) le_rfl
      hy_h hu_σ_T
  have hy_exc : ∀ s ∈ Icc t₀ (t₀ + h), (s, y_h s) ∈ Metric.ball (t₀, x₀) ρ := by
    intro s hs
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith [hs.2, hh_le_ρ2, hρ_pos]
    rw [dist_eq_norm]
    have hF_dom : IntervalIntegrable (fun τ ↦ f_K * (1 + R₀_tr ^ σ + ‖u_h τ‖ ^ σ))
        volume t₀ (t₀ + h) := by
      simpa only [one_mul] using ((intervalIntegrable_iff_integrableOn_Icc_of_le hy_h.le).mpr
        (integrableOn_one_add_norm_rpow hσ_pos hσδ.le hy_h.memLp_control
          (1 + R₀_tr ^ σ) 1)).const_mul f_K
    have hy_diff : ‖y_h s - x₀‖ ≤ ∫ τ in t₀..(t₀ + h), ‖F τ (y_h τ) (u_h τ)‖ := by
      have heq := hy_h.eq_add_integral s hs
      have hs_diff : y_h s - x₀ = ∫ τ in t₀..s, F τ (y_h τ) (u_h τ) := by
        rw [heq, add_sub_cancel_left]
      rw [hs_diff]
      have h1 : ‖∫ τ in t₀..s, F τ (y_h τ) (u_h τ)‖ ≤ ∫ τ in t₀..s, ‖F τ (y_h τ) (u_h τ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm hs.1
      have h2 := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hy_h.intervalIntegrable_rhs.norm
      exact h1.trans h2
    have hF_int : (∫ τ in t₀..(t₀ + h), ‖F τ (y_h τ) (u_h τ)‖) ≤
        f_K * (1 + R₀_tr ^ σ) * h + f_K * ‖∫ τ in t₀..(t₀ + h), ‖u_h τ‖ ^ σ‖ := by
      have hm := intervalIntegral.integral_mono_on hy_h.le hy_h.intervalIntegrable_rhs.norm hF_dom
        fun τ hτ ↦ (hF_b τ ⟨ht₀.1.le.trans hτ.1, hτ.2.trans ht₁_le⟩ (y_h τ)
          (mem_closedBall_zero_iff.mpr (hy_in_R0 τ hτ)) (u_h τ)).trans
          (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
            (Real.rpow_le_rpow (norm_nonneg _) (hy_in_R0 τ hτ) hσ_pos.le)) le_rfl) hfK)
      have hF_split : (∫ τ in t₀..(t₀ + h), f_K * (1 + R₀_tr ^ σ + ‖u_h τ‖ ^ σ)) =
          f_K * (1 + R₀_tr ^ σ) * h + f_K * ∫ τ in t₀..(t₀ + h), ‖u_h τ‖ ^ σ := by
        rw [intervalIntegral.integral_const_mul]
        have hi_uσ : IntervalIntegrable (fun τ ↦ ‖u_h τ‖ ^ σ) volume t₀ (t₀ + h) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hy_h.le).mpr
            (integrableOn_norm_rpow_of_memLp hσ_pos hσδ.le hy_h.memLp_control)
        rw [intervalIntegral.integral_add intervalIntegrable_const hi_uσ,
          intervalIntegral.integral_const, smul_eq_mul, show t₀ + h - t₀ = h by ring]
        ring
      have h_int_nn : 0 ≤ ∫ τ in t₀..(t₀ + h), ‖u_h τ‖ ^ σ :=
        intervalIntegral.integral_nonneg hy_h.le fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      rw [Real.norm_of_nonneg h_int_nn]
      linarith [hm, hF_split]
    have hh_rpow : h ≤ h ^ α := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh_pos hh_le1 hα_le1
    have hpow_cap : h ^ α ≤ ρ / (2 * (C_ex + 1)) := by
      have h1 := Real.rpow_le_rpow hh_pos.le hh_le_cap hα_pos.le
      refine h1.trans_eq ?_
      dsimp only [h_cap]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    have h_int_nn : 0 ≤ ∫ τ in t₀..(t₀ + h), ‖u_h τ‖ ^ σ :=
      intervalIntegral.integral_nonneg hy_h.le fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hC_step : f_K * (1 + R₀_tr ^ σ) * h + f_K * (2 * h ^ α * (C_cost / ℓ₀ + 1) ^ (σ / δ)) ≤
        C_ex * h ^ α := by
      have hterm1 : f_K * (1 + R₀_tr ^ σ) * h ≤ f_K * (1 + R₀_tr ^ σ) * h ^ α :=
        mul_le_mul_of_nonneg_left hh_rpow (by positivity)
      dsimp only [C_ex]; nlinarith
    calc ‖y_h s - x₀‖ ≤ f_K * (1 + R₀_tr ^ σ) * h + f_K * ‖∫ τ in t₀..(t₀ + h), ‖u_h τ‖ ^ σ‖ :=
          hy_diff.trans hF_int
      _ = f_K * (1 + R₀_tr ^ σ) * h + f_K * ∫ τ in t₀..(t₀ + h), ‖u_h τ‖ ^ σ := by
          rw [Real.norm_of_nonneg h_int_nn]
      _ ≤ f_K * (1 + R₀_tr ^ σ) * h + f_K * (2 * h ^ α * (C_cost / ℓ₀ + 1) ^ (σ / δ)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hu_σ hfK) _
      _ ≤ C_ex * h ^ α := hC_step
      _ ≤ C_ex * (ρ / (2 * (C_ex + 1))) := mul_le_mul_of_nonneg_left hpow_cap hCex_nn
      _ < ρ := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [hCex_nn, hρ_pos]
  have hψ_cd : ∀ s ∈ Icc t₀ (t₀ + h), ContDiffAt ℝ 1 (Function.uncurry ψ) (s, y_h s) :=
    fun s hs ↦ (hρ₁ (s, y_h s) (Metric.ball_subset_ball (min_le_left _ _) (hy_exc s hs))).1
  have hmin_end := hρ₂ (Metric.ball_subset_ball (min_le_right _ _)
    (hy_exc (t₀ + h) (right_mem_Icc.mpr (by linarith))))
  simp only [mem_ofPred_eq] at hmin_end
  have hftc := hy_h.sub_eq_integral_fderiv_uncurry hψ_cd; rw [hy_h.init_eq] at hftc
  have hi_ftc := hy_h.intervalIntegrable_fderiv_uncurry hψ_cd
  have hi_run := hy_h.intervalIntegrable_cost
  have hint_ge := intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
    (hi_ftc.add hi_run) (f := fun _ ↦ θ) fun s hs ↦
      (hρ₁ (s, y_h s) (Metric.ball_subset_ball (min_le_left _ _) (hy_exc s hs))).2
        ⟨ht₀.1.le.trans hs.1, hs.2.trans ht₁_le⟩ (u_h s)
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_add hi_ftc hi_run, ← hftc] at hint_ge
  rw [show (t₀ + h - t₀) * θ = θ * h by ring] at hint_ge
  nlinarith [hθ, hh_pos]

omit [CompleteSpace E] in
private theorem gen_norm_sub_le_of_same_control
    {a b σ δ L_F I_σ : ℝ} {z₁ z₂ : E} {u : ℝ → U} {y₁ y₂ : ℝ → E}
    (hσ : 0 < σ) (hσδ : σ ≤ δ) (hLF : 0 ≤ L_F)
    (hy₁ : IsGenAdmissibleControlTrajOn F ℓ δ a b z₁ u y₁)
    (hy₂ : IsGenAdmissibleControlTrajOn F ℓ δ a b z₂ u y₂)
    (hF_lip : ∀ s ∈ Icc a b,
      ‖F s (y₁ s) (u s) - F s (y₂ s) (u s)‖ ≤ L_F * (1 + ‖u s‖ ^ σ) * ‖y₁ s - y₂ s‖)
    (hu_σ : (∫ s in a..b, ‖u s‖ ^ σ) ≤ I_σ) :
    ∀ s ∈ Icc a b, ‖y₁ s - y₂ s‖ ≤ Real.exp (L_F * ((b - a) + I_σ)) * ‖z₁ - z₂‖ := by
  let φ : ℝ → ℝ := fun s ↦ ‖y₁ s - y₂ s‖
  let k : ℝ → ℝ := fun s ↦ L_F * (1 + ‖u s‖ ^ σ)
  have hφ_cont : ContinuousOn φ (Icc a b) := (hy₁.continuousOn.sub hy₂.continuousOn).norm
  have hk_int : IntegrableOn k (Icc a b) volume := by
    have heq : k = fun s ↦ L_F + L_F * ‖u s‖ ^ σ := by ext s; dsimp only [k]; ring
    rw [heq]; exact integrableOn_one_add_norm_rpow hσ hσδ hy₁.memLp_control L_F L_F
  obtain ⟨Mφ, hMφ⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  have hkφ_int : IntegrableOn (fun s ↦ k s * φ s) (Icc a b) volume := by
    refine (hk_int.norm.mul_const (max Mφ 0)).mono'
      (hk_int.aestronglyMeasurable.mul (hφ_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((hMφ s hs).trans (le_max_left Mφ 0)) (norm_nonneg _)
  have hgr : ∀ r ∈ Icc a b, φ r ≤ ‖z₁ - z₂‖ + ∫ s in a..r, k s * φ s := by
    intro r hr
    have hi₁ : IntervalIntegrable (fun s ↦ F s (y₁ s) (u s)) volume a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hy₁.integrableOn_rhs.mono_set (Icc_subset_Icc_right hr.2))
    have hi₂ : IntervalIntegrable (fun s ↦ F s (y₂ s) (u s)) volume a r :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hy₂.integrableOn_rhs.mono_set (Icc_subset_Icc_right hr.2))
    have hdiff : y₁ r - y₂ r =
        (z₁ - z₂) + ∫ s in a..r, (F s (y₁ s) (u s) - F s (y₂ s) (u s)) := by
      rw [hy₁.eq_add_integral r hr, hy₂.eq_add_integral r hr,
        intervalIntegral.integral_sub hi₁ hi₂]
      abel
    have hmono := intervalIntegral.integral_mono_on hr.1 (hi₁.sub hi₂).norm
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hkφ_int.mono_set (Icc_subset_Icc_right hr.2)))
      fun s hs ↦ hF_lip s ⟨hs.1, hs.2.trans hr.2⟩
    have hn : ‖y₁ r - y₂ r‖ ≤
        ‖z₁ - z₂‖ + ‖∫ s in a..r, (F s (y₁ s) (u s) - F s (y₂ s) (u s))‖ := by
      rw [hdiff]; exact norm_add_le _ _
    exact hn.trans (add_le_add_right
      ((intervalIntegral.norm_integral_le_integral_norm hr.1).trans hmono) _)
  intro s hs
  have hod := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hφ_cont hk_int
    (Filter.Eventually.of_forall fun τ ↦ by
      change (0 : ℝ) ≤ L_F * (1 + ‖u τ‖ ^ σ); positivity) hgr s hs
  have hm := intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2
    (Filter.Eventually.of_forall fun τ ↦ by
      change (0 : ℝ) ≤ L_F * (1 + ‖u τ‖ ^ σ); positivity)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hy₁.le).mpr hk_int)
  have hk_eq : (∫ τ in a..b, k τ) = L_F * ((b - a) + ∫ τ in a..b, ‖u τ‖ ^ σ) := by
    have hi_uσ : IntervalIntegrable (fun τ ↦ ‖u τ‖ ^ σ) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hy₁.le).mpr
        (integrableOn_norm_rpow_of_memLp hσ hσδ hy₁.memLp_control)
    dsimp only [k]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const hi_uσ, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hexp : Real.exp (∫ τ in a..s, k τ) ≤ Real.exp (L_F * ((b - a) + I_σ)) := by
    refine Real.exp_le_exp.mpr (hm.trans ?_)
    rw [hk_eq]; exact mul_le_mul_of_nonneg_left (add_le_add_right hu_σ _) hLF
  rw [mul_comm]
  exact hod.trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _))

include hσ hσδ hℓ₀ hF_cont hℓ_cont hF_growth hlip_F hdiss_F hlip_ℓ hℓ_coerc hlip_cT hcT_nn in
/-- **Uniform spatial local Lipschitz regularity of `genOptimalValueFun`** on `[0, T] × E`
under local Lipschitz regularity of `F, ℓ, c_T`, one-sided dissipativity, and superlinear
control coercivity. -/
theorem locallyLipschitz_genOptimalValueFun :
    ∀ r : ℝ, 0 < r → ∃ L_r : ℝ≥0, ∀ t ∈ Icc 0 T,
      LipschitzOnWith L_r (genOptimalValueFun F ℓ δ c_T T t)
        (Metric.closedBall (0 : E) r) := by
  intro r hr
  by_cases hT0 : T < 0
  · exact ⟨0, fun t ht ↦ False.elim (hT0.not_ge (ht.1.trans ht.2))⟩
  push Not at hT0
  set vStar := genOptimalValueFun F ℓ δ c_T T
  obtain ⟨V_max, hVmax_nn, hV_ub⟩ := exists_genOptimalValueFun_upper_bound_on_ball hσ hσδ hℓ₀
    hF_cont hℓ_cont hF_growth hlip_F hdiss_F hlip_ℓ hℓ_coerc hlip_cT hcT_nn hT0 hr
  have hσ_pos : 0 < σ := by linarith
  have hδ_pos : 0 < δ := by linarith
  set α : ℝ := 1 - σ / δ
  have hα_nn : 0 ≤ α := (sub_pos.mpr ((div_lt_one hδ_pos).mpr hσδ)).le
  set I_max : ℝ := 2 * T ^ α * ((V_max + 1) / ℓ₀ + 1) ^ (σ / δ)
  set R_opt : ℝ := Real.sqrt
    ((1 + r ^ 2) * Real.exp (2 * max C_F 0 * T + 4 * max C_g 0 * I_max))
  obtain ⟨LF, hLF, hLF_opt⟩ := hlip_F R_opt
  obtain ⟨Lℓ, hLℓ, hLℓ_opt⟩ := hlip_ℓ R_opt
  obtain ⟨LcT, hLcT, hLcT_opt⟩ := hlip_cT R_opt
  set K_y : ℝ := Real.exp (LF * (T + I_max))
  set L_val : ℝ := (Lℓ * (T + (V_max + 1) / ℓ₀) + LcT) * K_y
  refine ⟨⟨L_val, by positivity⟩, fun t ht ↦ lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x₁ hx₁ x₂ hx₂
  have hone_side : ∀ z₁ ∈ Metric.closedBall (0 : E) r, ∀ z₂ ∈ Metric.closedBall (0 : E) r,
      vStar t z₂ - vStar t z₁ ≤ L_val * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set ε' : ℝ := min (ε / 2) 1
    have hε' : 0 < ε' := lt_min (by positivity) zero_lt_one
    have hε'_le1 : ε' ≤ 1 := min_le_right _ _
    obtain ⟨y₀, hy₀⟩ := exists_gen_const_traj hσ hσδ hF_cont hℓ_cont hF_growth hlip_F hdiss_F
      ht.1 ht.2 le_rfl z₁ (0 : U)
    obtain ⟨u, y₁, hy₁, hopt₁⟩ := exists_genAdmissible_lt_genLocalBellmanValue_add
      ⟨_, genBolzaStageCost_mem_genAdmissibleCostSet hy₀⟩ hε'
    rw [← genOptimalValueFun_def, genBolzaStageCost_apply] at hopt₁
    have hℓ_int_u : ∀ y : ℝ → E, ContinuousOn y (Icc t T) →
        IntegrableOn (fun s ↦ ℓ s (y s) (u s)) (Icc t T) volume := by
      intro y hy_cont
      obtain ⟨M_y, hMy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_cont
      obtain ⟨M_y1, hMy1⟩ := isCompact_Icc.exists_bound_of_continuousOn hy₁.continuousOn
      set R_b : ℝ := max (max M_y M_y1) 0
      obtain ⟨L_b, hLb, hLb_b⟩ := hlip_ℓ R_b
      have hmeas_y : AEStronglyMeasurable (fun s ↦ ℓ s (y s) (u s))
          (volume.restrict (Icc t T)) :=
        hℓ_cont.comp_aestronglyMeasurable
          (continuous_id.aestronglyMeasurable.prodMk
            ((hy_cont.aestronglyMeasurable measurableSet_Icc).prodMk
              hy₁.memLp_control.aestronglyMeasurable))
      have hdiff_int : IntegrableOn (fun s ↦ ℓ s (y s) (u s) - ℓ s (y₁ s) (u s))
          (Icc t T) volume := by
        refine ((integrableOn_one_add_norm_rpow hδ_pos le_rfl hy₁.memLp_control
          1 1).const_mul (L_b * (2 * R_b))).mono'
          (hmeas_y.sub hy₁.integrableOn_cost.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have hys_b : y s ∈ Metric.closedBall (0 : E) R_b := mem_closedBall_zero_iff.mpr
          ((hMy s hs).trans ((le_max_left _ _).trans (le_max_left _ _)))
        have hy1s_b : y₁ s ∈ Metric.closedBall (0 : E) R_b := mem_closedBall_zero_iff.mpr
          ((hMy1 s hs).trans ((le_max_right _ _).trans (le_max_left _ _)))
        have hdiff := hLb_b s ⟨ht.1.trans hs.1, hs.2⟩ (y s) hys_b (y₁ s) hy1s_b (u s)
        have hndiff : ‖y s - y₁ s‖ ≤ 2 * R_b :=
          (norm_sub_le _ _).trans (by
            linarith [mem_closedBall_zero_iff.mp hys_b, mem_closedBall_zero_iff.mp hy1s_b])
        rw [Real.norm_eq_abs]
        refine hdiff.trans ?_
        calc L_b * (1 + ‖u s‖ ^ δ) * ‖y s - y₁ s‖
          _ ≤ L_b * (1 + ‖u s‖ ^ δ) * (2 * R_b) :=
              mul_le_mul_of_nonneg_left hndiff (by positivity)
          _ = L_b * (2 * R_b) * (1 + 1 * ‖u s‖ ^ δ) := by ring
      exact (hdiff_int.add hy₁.integrableOn_cost).congr_fun
        (fun s _ ↦ sub_add_cancel _ _) measurableSet_Icc
    obtain ⟨y₂, hy₂⟩ := exists_genAdmissibleControlTrajOn_univ_of_dissipative ht.2 z₂ hσ hσδ
      hF_cont
      (fun R₀ ↦ let ⟨fK, hfK, hF⟩ := hF_growth R₀
        ⟨fK, hfK, fun s hs ↦ hF s ⟨ht.1.trans hs.1, hs.2⟩⟩)
      (fun R₀ ↦ let ⟨L, hL, hF⟩ := hlip_F R₀
        ⟨L, hL, fun s hs ↦ hF s ⟨ht.1.trans hs.1, hs.2⟩⟩)
      (fun s hs ↦ hdiss_F s ⟨ht.1.trans hs.1, hs.2⟩) hy₁.memLp_control hℓ_int_u
    have hv₂_le := genLocalBellmanValue_le_of_admissible
      (bddBelow_genAdmissibleCostSet z₂
        (fun s hs z u ↦ hℓ_nn_of_coerc hℓ₀ hℓ_coerc s ⟨ht.1.trans hs.1, hs.2⟩ z u)
        ⟨0, by rintro _ ⟨z, rfl⟩; exact hcT_nn z⟩) hy₂
    rw [← genOptimalValueFun_def, genBolzaStageCost_apply] at hv₂_le
    have hu_δ : (∫ s in t..T, ‖u s‖ ^ δ) ≤ (V_max + 1) / ℓ₀ :=
      integral_norm_rpow_delta_le_of_cost_bound hσ hσδ hℓ₀ hℓ_coerc ht.1 le_rfl hy₁
        (by linarith [hcT_nn (y₁ T), hV_ub t ht z₁ hz₁])
    have hu_σ : (∫ s in t..T, ‖u s‖ ^ σ) ≤ I_max := by
      have hb := intervalIntegral_norm_rpow_le_of_rpow_lt ht.2 hσ_pos hσδ (by positivity)
        hy₁.memLp_control hu_δ
      refine hb.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr ht.2)
          (by linarith [ht.1]) hα_nn) zero_le_two) (Real.rpow_nonneg (by positivity) _))
    have hy_in_R : ∀ (z : E) (y : ℝ → E), z ∈ Metric.closedBall (0 : E) r →
        IsGenAdmissibleControlTrajOn F ℓ δ t T z u y →
        ∀ s ∈ Icc t T, y s ∈ Metric.closedBall (0 : E) R_opt := fun z y hz hy s hs ↦
      mem_closedBall_zero_iff.mpr (gen_norm_le_of_dissipative_rpow_bound hσ hσδ hdiss_F ht.1 le_rfl
        hr.le (mem_closedBall_zero_iff.mp hz) hy hu_σ s hs)
    have hy_diff : ∀ s ∈ Icc t T, ‖y₁ s - y₂ s‖ ≤ K_y * ‖z₁ - z₂‖ := fun s hs ↦ by
      have hgr := gen_norm_sub_le_of_same_control hσ_pos hσδ.le hLF hy₁ hy₂
        (fun τ hτ ↦ hLF_opt τ ⟨ht.1.trans hτ.1, hτ.2⟩ (y₁ τ) (hy_in_R z₁ y₁ hz₁ hy₁ τ hτ)
          (y₂ τ) (hy_in_R z₂ y₂ hz₂ hy₂ τ hτ) (u τ)) hu_σ s hs
      exact hgr.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hLF)) (norm_nonneg _))
    have hdom_cost : IntervalIntegrable
        (fun s ↦ Lℓ * (K_y * ‖z₁ - z₂‖) * (1 + ‖u s‖ ^ δ)) volume t T := by
      simpa only [one_mul] using ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (integrableOn_one_add_norm_rpow hδ_pos le_rfl hy₁.memLp_control 1 1)).const_mul
        (Lℓ * (K_y * ‖z₁ - z₂‖))
    have hint_diff : (∫ s in t..T, ℓ s (y₂ s) (u s)) - (∫ s in t..T, ℓ s (y₁ s) (u s)) ≤
        Lℓ * (T + (V_max + 1) / ℓ₀) * (K_y * ‖z₁ - z₂‖) := by
      rw [← intervalIntegral.integral_sub hy₂.intervalIntegrable_cost hy₁.intervalIntegrable_cost]
      have hmono := intervalIntegral.integral_mono_on ht.2
        (hy₂.intervalIntegrable_cost.sub hy₁.intervalIntegrable_cost) hdom_cost
        fun s hs ↦ by
          have hl := hLℓ_opt s ⟨ht.1.trans hs.1, hs.2⟩ (y₂ s) (hy_in_R z₂ y₂ hz₂ hy₂ s hs)
            (y₁ s) (hy_in_R z₁ y₁ hz₁ hy₁ s hs) (u s)
          have hnd : ‖y₂ s - y₁ s‖ ≤ K_y * ‖z₁ - z₂‖ := by
            rw [norm_sub_rev]; exact hy_diff s hs
          calc ℓ s (y₂ s) (u s) - ℓ s (y₁ s) (u s)
            _ ≤ |ℓ s (y₂ s) (u s) - ℓ s (y₁ s) (u s)| := le_abs_self _
            _ ≤ Lℓ * (1 + ‖u s‖ ^ δ) * ‖y₂ s - y₁ s‖ := hl
            _ ≤ Lℓ * (1 + ‖u s‖ ^ δ) * (K_y * ‖z₁ - z₂‖) :=
                mul_le_mul_of_nonneg_left hnd (by positivity)
            _ = Lℓ * (K_y * ‖z₁ - z₂‖) * (1 + ‖u s‖ ^ δ) := by ring
      have hi_uδ : IntervalIntegrable (fun s ↦ ‖u s‖ ^ δ) volume t T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
          (integrableOn_norm_rpow_of_memLp hδ_pos le_rfl hy₁.memLp_control)
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add intervalIntegrable_const hi_uδ,
        intervalIntegral.integral_const, smul_eq_mul, mul_one] at hmono
      have hbound : (T - t) + ∫ s in t..T, ‖u s‖ ^ δ ≤ T + (V_max + 1) / ℓ₀ := by
        linarith [ht.1]
      exact hmono.trans (mul_le_mul_of_nonneg_left hbound (by positivity) |>.trans_eq (by ring))
    have hterm_diff : c_T (y₂ T) - c_T (y₁ T) ≤ LcT * (K_y * ‖z₁ - z₂‖) :=
      (le_abs_self _).trans ((hLcT_opt (y₂ T) (hy_in_R z₂ y₂ hz₂ hy₂ T (right_mem_Icc.mpr ht.2))
        (y₁ T) (hy_in_R z₁ y₁ hz₁ hy₁ T (right_mem_Icc.mpr ht.2))).trans
        (by rw [norm_sub_rev]
            exact mul_le_mul_of_nonneg_left (hy_diff T (right_mem_Icc.mpr ht.2)) hLcT))
    have hε'_lt : ε' < ε := (min_le_left _ _).trans_lt (by linarith)
    dsimp only [L_val]; linarith
  rw [Real.norm_eq_abs, abs_sub_le_iff]
  exact ⟨by rw [norm_sub_rev]; exact hone_side x₂ hx₂ x₁ hx₁, hone_side x₁ hx₁ x₂ hx₂⟩

include hσ hσδ hℓ₀ hF_cont hℓ_cont hF_growth hlip_F hdiss_F hlip_ℓ hℓ_coerc hlip_cT hcT_nn in
/-- **Joint continuity of `genOptimalValueFun` on `[0, T] × E`** via uniform spatial local
Lipschitz regularity and `(1 - σ / δ)`-Hölder continuity in time on bounded balls. -/
theorem continuousOn_genOptimalValueFun :
    ContinuousOn (Function.uncurry (genOptimalValueFun F ℓ δ c_T T))
      (Icc 0 T ×ˢ Set.univ) := by
  set vStar := genOptimalValueFun F ℓ δ c_T T
  have hlip_v := locallyLipschitz_genOptimalValueFun hσ hσδ hℓ₀ hF_cont hℓ_cont hF_growth
    hlip_F hdiss_F hlip_ℓ hℓ_coerc hlip_cT hcT_nn
  have hσ_pos : 0 < σ := by linarith
  have hδ_pos : 0 < δ := by linarith
  set α : ℝ := 1 - σ / δ
  have hα_pos : 0 < α := sub_pos.mpr ((div_lt_one hδ_pos).mpr hσδ)
  have htime_holder : ∀ x₀ : E, ∃ H_x : ℝ, 0 ≤ H_x ∧ ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
      t₁ ≤ t₂ → |vStar t₁ x₀ - vStar t₂ x₀| ≤ H_x * (t₂ - t₁) ^ α := by
    intro x₀
    by_cases hT0 : T ≤ 0
    · exact ⟨0, le_rfl, fun t₁ ht₁ t₂ ht₂ _ ↦ by
        simp [show t₁ = t₂ by linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]]⟩
    push Not at hT0
    set r : ℝ := ‖x₀‖ + 1; have hr : 0 < r := by positivity
    have hx₀_r : x₀ ∈ Metric.closedBall (0 : E) r :=
      mem_closedBall_zero_iff.mpr (by dsimp only [r]; linarith)
    obtain ⟨V_x, hVx_nn, hVx_ub⟩ := exists_genOptimalValueFun_upper_bound_on_ball hσ hσδ hℓ₀
      hF_cont hℓ_cont hF_growth hlip_F hdiss_F hlip_ℓ hℓ_coerc hlip_cT hcT_nn hT0.le hr
    set R_z : ℝ := max r
      (Real.sqrt ((1 + r ^ 2) * Real.exp (2 * max C_F 0 * T + 4 * max C_g 0 * 0)))
    have hRz_pos : 0 < R_z := lt_max_of_lt_left hr
    have hℓ0_cont : Continuous (fun s : ℝ ↦ ℓ s 0 0) :=
      hℓ_cont.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
    obtain ⟨M_0, hM0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      hℓ0_cont.continuousOn
    obtain ⟨Lℓ, hLℓ, hLℓ_b⟩ := hlip_ℓ R_z
    set M_ℓz : ℝ := max M_0 0 + Lℓ * R_z
    have hMℓz_nn : 0 ≤ M_ℓz := by positivity
    set I_x : ℝ := 2 * T ^ α * ((V_x + 1) / ℓ₀ + 1) ^ (σ / δ)
    set R_x : ℝ := max R_z
      (Real.sqrt ((1 + r ^ 2) * Real.exp (2 * max C_F 0 * T + 4 * max C_g 0 * I_x)))
    have hRx_pos : 0 < R_x := lt_max_of_lt_left hRz_pos
    obtain ⟨L_vRx, hLvRx⟩ := hlip_v R_x hRx_pos
    obtain ⟨f_K, hfK, hF_b⟩ := hF_growth R_x
    set C_F0 : ℝ := f_K * (1 + R_x ^ σ)
    set C_Fu : ℝ := 2 * f_K * ((V_x + 1) / ℓ₀ + 1) ^ (σ / δ)
    set H_x : ℝ := (M_ℓz + (L_vRx : ℝ) * C_F0) * T ^ (σ / δ) + (L_vRx : ℝ) * C_Fu
    refine ⟨H_x, by positivity, fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_⟩
    have hdpp := genOptimalValueFun_dpp_univ hσ hσδ hℓ₀ hF_cont hℓ_cont hF_growth hlip_F hdiss_F
      hℓ_coerc hcT_nn ht₁.1 ht₁₂ ht₂.2 x₀
    have hv₂_nn : ∀ z : E, 0 ≤ vStar t₂ z := fun z ↦
      genOptimalValueFun_nonneg_on_Icc hσ hσδ hℓ₀ hF_cont hℓ_cont hF_growth hlip_F hdiss_F
        hℓ_coerc hcT_nn ht₂ z
    have hdt_le_rpow : t₂ - t₁ ≤ T ^ (σ / δ) * (t₂ - t₁) ^ α := by
      rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
      · simp only [sub_self]; positivity
      have hdt_pos : 0 < t₂ - t₁ := sub_pos.mpr hlt
      have hrp : (t₂ - t₁) ^ (σ / δ) ≤ T ^ (σ / δ) :=
        Real.rpow_le_rpow hdt_pos.le (by linarith [ht₁.1, ht₂.2]) (by positivity)
      have heq : (t₂ - t₁) ^ (σ / δ) * (t₂ - t₁) ^ α = t₂ - t₁ := by
        rw [← Real.rpow_add hdt_pos]; dsimp only [α]; ring_nf; exact Real.rpow_one _
      linarith [mul_le_mul_of_nonneg_right hrp (Real.rpow_nonneg hdt_pos.le α)]
    obtain ⟨y₀, hy₀⟩ := exists_gen_const_traj hσ hσδ hF_cont hℓ_cont hF_growth hlip_F hdiss_F
      ht₁.1 ht₁₂ ht₂.2 x₀ (0 : U)
    have hy₀_Rz : ∀ s ∈ Icc t₁ t₂, ‖y₀ s‖ ≤ R_z := fun s hs ↦
      (gen_norm_le_of_dissipative_rpow_bound hσ hσδ hdiss_F ht₁.1 ht₂.2 hr.le
        (mem_closedBall_zero_iff.mp hx₀_r) hy₀ (by
          simp [Real.zero_rpow hσ_pos.ne']) s hs).trans (le_max_right _ _)
    have hx₀_Rx : x₀ ∈ Metric.closedBall (0 : E) R_x :=
      mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx₀_r).trans
        ((le_max_left _ _).trans (le_max_left _ _)))
    have hupper : vStar t₁ x₀ - vStar t₂ x₀ ≤ H_x * (t₂ - t₁) ^ α := by
      have hv_le := genLocalBellmanValue_le_of_admissible
        (bddBelow_genAdmissibleCostSet x₀
          (fun s hs z u ↦ hℓ_nn_of_coerc hℓ₀ hℓ_coerc s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩ z u)
          ⟨0, by rintro _ ⟨z, rfl⟩; exact hv₂_nn z⟩) hy₀
      rw [← hdpp, genBolzaStageCost_apply] at hv_le
      have hc_int : (∫ s in t₁..t₂, ℓ s (y₀ s) 0) ≤ M_ℓz * (t₂ - t₁) := by
        have hle := intervalIntegral.integral_mono_on ht₁₂ hy₀.intervalIntegrable_cost
          intervalIntegrable_const (g := fun _ ↦ M_ℓz) fun s hs ↦ by
            have hsT : s ∈ Icc 0 T := ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩
            have hdiff := hLℓ_b s hsT (y₀ s) (mem_closedBall_zero_iff.mpr (hy₀_Rz s hs))
              0 (Metric.mem_closedBall_self hRz_pos.le) (0 : U)
            rw [norm_zero, Real.zero_rpow hδ_pos.ne', add_zero, mul_one, sub_zero] at hdiff
            have h0s : |ℓ s 0 0| ≤ M_0 := by simpa only [Real.norm_eq_abs] using hM0 s hsT
            have h0s' : ℓ s 0 0 ≤ max M_0 0 := (le_abs_self _).trans (h0s.trans (le_max_left _ _))
            linarith [(abs_sub_le_iff.mp hdiff).1, mul_le_mul_of_nonneg_left (hy₀_Rz s hs) hLℓ]
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
      have hy₀_exc : ‖y₀ t₂ - x₀‖ ≤ C_F0 * (t₂ - t₁) := by
        have heq := hy₀.eq_add_integral t₂ (right_mem_Icc.mpr ht₁₂)
        rw [show y₀ t₂ - x₀ = ∫ s in t₁..t₂, F s (y₀ s) 0 by rw [heq, add_sub_cancel_left]]
        have hm := intervalIntegral.integral_mono_on ht₁₂ hy₀.intervalIntegrable_rhs.norm
          intervalIntegrable_const (g := fun _ ↦ C_F0) fun s hs ↦ by
            have hys_Rx : ‖y₀ s‖ ≤ R_x := (hy₀_Rz s hs).trans (le_max_left _ _)
            have hb := hF_b s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩ (y₀ s)
              (mem_closedBall_zero_iff.mpr hys_Rx) (0 : U)
            rw [norm_zero, Real.zero_rpow hσ_pos.ne', add_zero] at hb
            refine hb.trans (mul_le_mul_of_nonneg_left ?_ hfK)
            gcongr
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        exact (intervalIntegral.norm_integral_le_integral_norm ht₁₂).trans
          (hm.trans_eq (mul_comm _ _))
      have hv_diff : vStar t₂ (y₀ t₂) - vStar t₂ x₀ ≤ (L_vRx : ℝ) * (C_F0 * (t₂ - t₁)) := by
        have hl := lipschitzOnWith_iff_norm_sub_le.mp (hLvRx t₂ ht₂)
          (mem_closedBall_zero_iff.mpr
            ((hy₀_Rz t₂ (right_mem_Icc.mpr ht₁₂)).trans (le_max_left _ _))) hx₀_Rx
        rw [Real.norm_eq_abs] at hl
        exact (le_abs_self _).trans (hl.trans (mul_le_mul_of_nonneg_left hy₀_exc L_vRx.2))
      have hprod := mul_le_mul_of_nonneg_left hdt_le_rpow
        (show 0 ≤ M_ℓz + (L_vRx : ℝ) * C_F0 by positivity)
      have hterm2_nn : 0 ≤ (L_vRx : ℝ) * C_Fu * (t₂ - t₁) ^ α := by
        have : 0 ≤ (t₂ - t₁) ^ α := Real.rpow_nonneg (sub_nonneg.mpr ht₁₂) _
        positivity
      dsimp only [H_x]; linarith
    have hlower : vStar t₂ x₀ - vStar t₁ x₀ ≤ H_x * (t₂ - t₁) ^ α := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      set ε' : ℝ := min (ε / 2) 1
      have hε' : 0 < ε' := lt_min (by positivity) zero_lt_one
      have hε'_le1 : ε' ≤ 1 := min_le_right _ _
      obtain ⟨u, y, hy, hopt⟩ := exists_genAdmissible_lt_genLocalBellmanValue_add
        ⟨_, genBolzaStageCost_mem_genAdmissibleCostSet hy₀⟩ hε'
      rw [← hdpp, genBolzaStageCost_apply] at hopt
      have hu_δ : (∫ s in t₁..t₂, ‖u s‖ ^ δ) ≤ (V_x + 1) / ℓ₀ :=
        integral_norm_rpow_delta_le_of_cost_bound hσ hσδ hℓ₀ hℓ_coerc ht₁.1 ht₂.2 hy
          (by linarith [hv₂_nn (y t₂), hVx_ub t₁ ht₁ x₀ hx₀_r])
      have hu_σ : (∫ s in t₁..t₂, ‖u s‖ ^ σ) ≤
          2 * (t₂ - t₁) ^ α * ((V_x + 1) / ℓ₀ + 1) ^ (σ / δ) :=
        intervalIntegral_norm_rpow_le_of_rpow_lt ht₁₂ hσ_pos hσδ (by positivity)
          hy.memLp_control hu_δ
      have hy_Rx : ∀ s ∈ Icc t₁ t₂, ‖y s‖ ≤ R_x := fun s hs ↦
        (gen_norm_le_of_dissipative_rpow_bound hσ hσδ hdiss_F ht₁.1 ht₂.2 hr.le
          (mem_closedBall_zero_iff.mp hx₀_r) hy
          (hu_σ.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr ht₁₂)
              (by linarith [ht₁.1, ht₂.2]) hα_pos.le) zero_le_two)
            (Real.rpow_nonneg (by positivity) _))) s hs).trans (le_max_right _ _)
      have hy_exc : ‖y t₂ - x₀‖ ≤ C_F0 * (t₂ - t₁) + C_Fu * (t₂ - t₁) ^ α := by
        have heq := hy.eq_add_integral t₂ (right_mem_Icc.mpr ht₁₂)
        rw [show y t₂ - x₀ = ∫ s in t₁..t₂, F s (y s) (u s) by rw [heq, add_sub_cancel_left]]
        have hF_dom : IntervalIntegrable (fun s ↦ f_K * (1 + R_x ^ σ + ‖u s‖ ^ σ))
            volume t₁ t₂ := by
          simpa only [one_mul] using ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₁₂).mpr
            (integrableOn_one_add_norm_rpow hσ_pos hσδ.le hy.memLp_control
              (1 + R_x ^ σ) 1)).const_mul f_K
        have hm := intervalIntegral.integral_mono_on ht₁₂ hy.intervalIntegrable_rhs.norm hF_dom
          fun s hs ↦ (hF_b s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩ (y s)
            (mem_closedBall_zero_iff.mpr (hy_Rx s hs)) (u s)).trans (by gcongr; exact hy_Rx s hs)
        have hi_uσ : IntervalIntegrable (fun s ↦ ‖u s‖ ^ σ) volume t₁ t₂ :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁₂).mpr
            (integrableOn_norm_rpow_of_memLp hσ_pos hσδ.le hy.memLp_control)
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add intervalIntegrable_const hi_uσ,
          intervalIntegral.integral_const, smul_eq_mul] at hm
        have h1 := (intervalIntegral.norm_integral_le_integral_norm ht₁₂).trans hm
        dsimp only [C_F0, C_Fu]
        nlinarith [mul_le_mul_of_nonneg_left hu_σ hfK]
      have hrun_nn : 0 ≤ ∫ s in t₁..t₂, ℓ s (y s) (u s) :=
        intervalIntegral.integral_nonneg ht₁₂ fun s hs ↦
          hℓ_nn_of_coerc hℓ₀ hℓ_coerc s ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩ (y s) (u s)
      have hv_diff : vStar t₂ x₀ - vStar t₂ (y t₂) ≤ (L_vRx : ℝ) * ‖y t₂ - x₀‖ := by
        have hl := lipschitzOnWith_iff_norm_sub_le.mp (hLvRx t₂ ht₂) hx₀_Rx
          (mem_closedBall_zero_iff.mpr (hy_Rx t₂ (right_mem_Icc.mpr ht₁₂)))
        rw [Real.norm_eq_abs, norm_sub_rev] at hl; exact (le_abs_self _).trans hl
      have hε'_lt : ε' < ε := (min_le_left _ _).trans_lt (by linarith)
      have hM_nn : 0 ≤ M_ℓz * T ^ (σ / δ) * (t₂ - t₁) ^ α := by
        have : 0 ≤ (t₂ - t₁) ^ α := Real.rpow_nonneg (sub_nonneg.mpr ht₁₂) _
        positivity
      have hprod := mul_le_mul_of_nonneg_left hdt_le_rpow
        (show 0 ≤ (L_vRx : ℝ) * C_F0 by positivity)
      have hlip_step : (L_vRx : ℝ) * ‖y t₂ - x₀‖ ≤
          (L_vRx : ℝ) * C_F0 * (t₂ - t₁) + (L_vRx : ℝ) * C_Fu * (t₂ - t₁) ^ α := by
        calc (L_vRx : ℝ) * ‖y t₂ - x₀‖
          _ ≤ (L_vRx : ℝ) * (C_F0 * (t₂ - t₁) + C_Fu * (t₂ - t₁) ^ α) :=
              mul_le_mul_of_nonneg_left hy_exc L_vRx.2
          _ = _ := by ring
      have hH_expand : H_x * (t₂ - t₁) ^ α = M_ℓz * T ^ (σ / δ) * (t₂ - t₁) ^ α +
          (L_vRx : ℝ) * C_F0 * (T ^ (σ / δ) * (t₂ - t₁) ^ α) +
          (L_vRx : ℝ) * C_Fu * (t₂ - t₁) ^ α := by
        dsimp only [H_x]; ring
      linarith
    exact abs_sub_le_iff.mpr ⟨hupper, hlower⟩
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩ ε hε
  obtain ⟨L_r, hLr⟩ := hlip_v (‖x₀‖ + 1) (by positivity)
  obtain ⟨H_x, hHx_nn, hHx⟩ := htime_holder x₀
  set δ_x : ℝ := min 1 ((ε / 2) / ((L_r : ℝ) + 1))
  set δ_t : ℝ := ((ε / 2) / (H_x + 1)) ^ (1 / α)
  refine ⟨min δ_t δ_x, lt_min (Real.rpow_pos_of_pos (by positivity) _)
    (lt_min zero_lt_one (by positivity)), ?_⟩
  rintro ⟨t, x⟩ ⟨ht, _⟩ hdist
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have hdt : |t - t₀| < δ_t := by simpa [Real.dist_eq] using hdist.1.trans_le (min_le_left _ _)
  have hdx : ‖x - x₀‖ < δ_x := by simpa [dist_eq_norm] using hdist.2.trans_le (min_le_right _ _)
  have hx_in : x ∈ Metric.closedBall (0 : E) (‖x₀‖ + 1) := mem_closedBall_zero_iff.mpr <|
    (norm_le_insert' x x₀).trans (by linarith [hdx.trans_le (min_le_left _ _)])
  have hsp : |vStar t x - vStar t x₀| < ε / 2 := by
    have hl := lipschitzOnWith_iff_norm_sub_le.mp (hLr t ht) hx_in
      (mem_closedBall_zero_iff.mpr (by linarith))
    rw [Real.norm_eq_abs] at hl
    calc |vStar t x - vStar t x₀| ≤ (L_r : ℝ) * ((ε / 2) / ((L_r : ℝ) + 1)) :=
          hl.trans (mul_le_mul_of_nonneg_left (hdx.trans_le (min_le_right _ _)).le L_r.2)
      _ < ε / 2 := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [L_r.2, hε]
  have htm : |vStar t x₀ - vStar t₀ x₀| < ε / 2 := by
    have h1 : |vStar t x₀ - vStar t₀ x₀| ≤ H_x * |t - t₀| ^ α := by
      rcases le_total t t₀ with htt | htt
      · rw [abs_of_nonpos (sub_nonpos.mpr htt), neg_sub]; exact hHx t ht t₀ ht₀ htt
      · rw [abs_of_nonneg (sub_nonneg.mpr htt)]; simpa [abs_sub_comm] using hHx t₀ ht₀ t ht htt
    have hrpow_lt : |t - t₀| ^ α < (ε / 2) / (H_x + 1) := by
      refine (Real.rpow_lt_rpow (abs_nonneg _) hdt hα_pos).trans_eq ?_
      dsimp only [δ_t]
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    calc |vStar t x₀ - vStar t₀ x₀| ≤ H_x * ((ε / 2) / (H_x + 1)) :=
          h1.trans (mul_le_mul_of_nonneg_left hrpow_lt.le hHx_nn)
      _ < ε / 2 := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [hHx_nn, hε]
  rw [Real.dist_eq]
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hsp htm).trans_eq (add_halves ε))

include hσ hσδ hℓ₀ hF_cont hℓ_cont hF_growth hlip_F hdiss_F ht_uc_F hlip_ℓ ht_uc_ℓ
  hℓ_coerc hlip_cT hcT_nn in
/-- **Terminal-value HJB viscosity existence for general nonlinear `(F, ℓ)` (`1 ≤ σ < δ`)**
on `[0, T] × E` under standard local Lipschitz, dissipativity, uniform-in-control time continuity,
and superlinear control coercivity hypotheses (Theorem 2 of `main.tex:407–417`). -/
theorem isGenTerminalHJBViscositySolution_genOptimalValueFun :
    IsGenTerminalHJBViscositySolution F ℓ c_T T (genOptimalValueFun F ℓ δ c_T T) :=
  isGenTerminalHJBViscositySolution_iff.mpr
    ⟨continuousOn_genOptimalValueFun hσ hσδ hℓ₀ hF_cont hℓ_cont hF_growth hlip_F hdiss_F
        hlip_ℓ hℓ_coerc hlip_cT hcT_nn,
      genOptimalValueFun_self F ℓ δ c_T T,
      isHJBSubsolutionOn_genOptimalValueFun hσ hσδ hℓ₀ hF_cont hℓ_cont hF_growth hlip_F hdiss_F
        hℓ_coerc hcT_nn,
      isHJBSupersolutionOn_genOptimalValueFun hσ hσδ hℓ₀ hF_cont hℓ_cont hF_growth hlip_F hdiss_F
        ht_uc_F hlip_ℓ ht_uc_ℓ hℓ_coerc hcT_nn⟩

end SharedGeneralExistence

end GeneralViscosityExistence

end Papers.arxiv_2104_06108
