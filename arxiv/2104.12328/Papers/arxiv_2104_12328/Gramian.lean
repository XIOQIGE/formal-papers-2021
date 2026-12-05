module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Iman Shames, "Nonuniform
   Observability for Moving Horizon Estimation and Stability with Respect to Additive
   Perturbation", arXiv:2104.12328, https://arxiv.org/abs/2104.12328, DOI:
   https://doi.org/10.1137/22m1475132. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_12328.ControlFlow
public import Papers.arxiv_2104_12328.Observability
public import Papers.arxiv_2104_12328.Persistence
public import Papers.arxiv_2104_12328.PicardOperators
public import Papers.arxiv_2104_12328.VariationalFlow

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import PaperLib.Analysis.Convex.HessianTaylor
import PaperLib.Analysis.ODE.ControlBarrier
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Observability Gramian and Weak Persistence Hessian Theory

Formalizes Banach `Lp ∞` quadratic-form calculus, first- and second-order Fréchet derivatives of
`MHE.cumOutputError`, the nonlinear observability Gramian `MHE.obsGramian`, and the Hessian and
Gramian characterizations of weakly persistent inputs (`arXiv:2104.12328`, Lemma 3.2, Section 4.2,
Appendix A, and Appendix B) under standard Lean axioms.

## Main declarations

* `MHE.lpInnerCLM`, `MHE.lpInnerCLM_def`, `MHE.lpInnerCLM_apply`, `MHE.lpInnerCLM_symm`,
  `MHE.lpInnerCLM_self_eq_integral_norm_sq`, `MHE.abs_lpInnerCLM_le`, `MHE.contDiff_lpInner_self`,
  `MHE.fderiv_lpInner_self`, `MHE.fderiv_two_lpInner_self`, `MHE.outputJac`, `MHE.outputJac_def`,
  `MHE.outputJac_apply`, `MHE.contDiff_outputJac`, `MHE.outputSens`, `MHE.outputSens_def`,
  `MHE.outputSens_apply`, `MHE.contDiff_outputSens_xi`, `MHE.fderiv_outputSens`,
  `MHE.fderiv_outputSens_apply`, `MHE.outputLp`, `MHE.outputLp_def`, `MHE.outputLp_coeFn_ae`,
  `MHE.contDiff_outputLp`, `MHE.fderiv_outputLp_coeFn_ae`, `MHE.fderiv_two_outputLp_coeFn_ae`,
  `MHE.cumOutputError_eq_lpInnerCLM`, `MHE.obsGramian`, `MHE.obsGramian_def`,
  `MHE.obsGramian_apply`, `MHE.inner_obsGramian_eq_integral`, `MHE.obsGramian_adjoint`,
  `MHE.obsGramian_selfAdjoint`, `MHE.inner_obsGramian_self_nonneg`, `MHE.continuous_obsGramian`,
  `MHE.fderiv_cumOutputError_self`, `MHE.contDiff_one_and_fderiv_cumOutputError_self`,
  `MHE.contDiff_cumOutputError_uncurry`, `MHE.contDiff_two_cumOutputError_right`,
  `MHE.fderiv_cumOutputError_eq_integral`, `MHE.fderiv_two_cumOutputError_eq_integral`,
  `MHE.fderiv_two_cumOutputError_self`, `MHE.obsGramian_eq_half_hessian`,
  `MHE.continuous_hessian_cumOutputError`,
  `MHE.isWeaklyPersistentWithFiniteSensitivityAt_of_hessian_pos`,
  `MHE.isWeaklyPersistentAt_of_hessian_pos`,
  `MHE.exists_hessian_pos_of_isWeaklyPersistentWithFiniteSensitivityAt`,
  `MHE.isWeaklyPersistentWithFiniteSensitivityAt_iff_hessian_pos`,
  `MHE.obsGramian_pos_iff_exists_ball_hessian_pos`, `MHE.exists_obsGramian_pos_iff_hessian_pos`,
  `MHE.isWeaklyPersistentWithFiniteSensitivityAt_of_obsGramian_pos`,
  `MHE.isWeaklyPersistentAt_of_obsGramian_pos`,
  `MHE.exists_obsGramian_pos_of_isWeaklyPersistentWithFiniteSensitivityAt`,
  `MHE.isWeaklyPersistentWithFiniteSensitivityAt_iff_exists_obsGramian_pos`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace Papers.arxiv_2104_12328.MHE

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "μIcc[" a ", " b "]" => volume.restrict (Icc a b)
local notation "LpIcc[" F ", " a ", " b "]" => Lp F ∞ μIcc[a, b]
local notation "compL[" A ", " B ", " C "]" => ContinuousLinearMap.compL ℝ A B C
local notation "cFlow[" f ", " u ", " s ", " t₁ ", " ξ "]" => controlFlow f u s t₁ ξ
local notation "fD[" f ", " u ", " s ", " t₁ ", " ξ "]" => flowDeriv f u s t₁ ξ
local notation "cErr[" f ", " h ", " u ", " t₁ ", " t₂ ", " ξ₁ ", " ξ₂ "]" =>
  cumOutputError f h u t₁ t₂ ξ₁ ξ₂
local notation "rB[" f ", " u ", " x₀ ", " t ", " T ", " R "]" =>
  closedBall (refTraj f u x₀ (t - T)) R
local notation "hE[" f ", " h ", " u ", " t ", " T ", " ξ₁ ", " ξ₂ "]" =>
  fderiv ℝ (fderiv ℝ (fun ξ₂' ↦ cumOutputError f h u (t - T) t ξ₁ ξ₂')) ξ₂

section LpInnerCalculus
private lemma integral_congr_ae_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    (hab : a ≤ b) {g₁ g₂ : ℝ → E} (h : g₁ =ᵐ[μIcc[a, b]] g₂) :
    ∫ s in a..b, g₁ s = ∫ s in a..b, g₂ s :=
  intervalIntegral.integral_congr_ae_restrict
    (ae_restrict_of_ae_restrict_of_subset (uIoc_of_le hab ▸ Ioc_subset_Icc_self) h)
private lemma ae_norm_inner_lp_top_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {a b : ℝ} (v₁ v₂ : LpIcc[F, a, b]) : ∀ᵐ s ∂μIcc[a, b], ‖⟪v₁ s, v₂ s⟫_ℝ‖ ≤ ‖v₁‖ * ‖v₂‖ := by
  filter_upwards [ae_norm_le_lp_top v₁, ae_norm_le_lp_top v₂] with s hv₁ hv₂
  exact (Real.norm_eq_abs _).trans_le ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hv₁ hv₂ (norm_nonneg _) (norm_nonneg v₁)))
private lemma intervalIntegrable_inner_lp_top {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {a b : ℝ} (hab : a ≤ b) (v₁ v₂ : LpIcc[F, a, b]) :
    IntervalIntegrable (fun s ↦ ⟪v₁ s, v₂ s⟫_ℝ) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
    (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := ‖v₁‖ * ‖v₂‖)).mono'
      ((innerSL ℝ (E := F)).aestronglyMeasurable_comp₂
        (Lp.aestronglyMeasurable v₁) (Lp.aestronglyMeasurable v₂)) (ae_norm_inner_lp_top_le v₁ v₂)
private lemma abs_integral_inner_lp_top_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {a b : ℝ} (hab : a ≤ b) (v₁ v₂ : LpIcc[F, a, b]) :
    |∫ s in a..b, ⟪v₁ s, v₂ s⟫_ℝ| ≤ (b - a) * ‖v₁‖ * ‖v₂‖ := by
  have hae : ∀ᵐ s ∂volume, s ∈ uIoc a b → ‖⟪v₁ s, v₂ s⟫_ℝ‖ ≤ ‖v₁‖ * ‖v₂‖ :=
    ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
      (uIoc_of_le hab ▸ Ioc_subset_Icc_self) (ae_norm_inner_lp_top_le v₁ v₂))
  exact (Real.norm_eq_abs _).symm.trans_le ((intervalIntegral.norm_integral_le_of_norm_le_const_ae
    hae).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; ring))

/-- Continuous bilinear `L²` inner-product pairing on `Lp F ∞ (volume.restrict (Icc a b))`. -/
noncomputable def lpInnerCLM (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a b : ℝ}
    (hab : a ≤ b) : LpIcc[F, a, b] →L[ℝ] LpIcc[F, a, b] →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℝ (fun v₁ v₂ ↦ ∫ s in a..b, ⟪v₁ s, v₂ s⟫_ℝ)
    (fun v₁ v₂ w ↦ by rw [integral_congr_ae_Icc hab ((Lp.coeFn_add v₁ v₂).mono fun s hs ↦ by
      rw [hs, Pi.add_apply, inner_add_left]), intervalIntegral.integral_add
        (intervalIntegrable_inner_lp_top hab v₁ w) (intervalIntegrable_inner_lp_top hab v₂ w)])
    (fun c v w ↦ by rw [integral_congr_ae_Icc hab ((Lp.coeFn_smul c v).mono fun s hs ↦ by
      rw [hs, Pi.smul_apply, real_inner_smul_left]),
      intervalIntegral.integral_const_mul, smul_eq_mul])
    (fun v w₁ w₂ ↦ by rw [integral_congr_ae_Icc hab ((Lp.coeFn_add w₁ w₂).mono fun s hs ↦ by
      rw [hs, Pi.add_apply, inner_add_right]), intervalIntegral.integral_add
        (intervalIntegrable_inner_lp_top hab v w₁) (intervalIntegrable_inner_lp_top hab v w₂)])
    (fun c v w ↦ by rw [integral_congr_ae_Icc hab ((Lp.coeFn_smul c w).mono fun s hs ↦ by
      rw [hs, Pi.smul_apply, real_inner_smul_right]),
      intervalIntegral.integral_const_mul, smul_eq_mul]))
    (b - a) fun v₁ v₂ ↦ (Real.norm_eq_abs _).trans_le (abs_integral_inner_lp_top_le hab v₁ v₂)
theorem lpInnerCLM_def (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a b : ℝ}
    (hab : a ≤ b) (v₁ v₂ : LpIcc[F, a, b]) :
    lpInnerCLM F hab v₁ v₂ = ∫ s in a..b, ⟪v₁ s, v₂ s⟫_ℝ := by rfl

section ImplicitF
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {a b : ℝ}
@[simp, grind =] theorem lpInnerCLM_apply (hab : a ≤ b) (v₁ v₂ : LpIcc[F, a, b]) :
    lpInnerCLM F hab v₁ v₂ = ∫ s in a..b, ⟪v₁ s, v₂ s⟫_ℝ := by rfl
theorem lpInnerCLM_symm (hab : a ≤ b) (v₁ v₂ : LpIcc[F, a, b]) :
    lpInnerCLM F hab v₁ v₂ = lpInnerCLM F hab v₂ v₁ := by
  simp_rw [lpInnerCLM_apply, real_inner_comm]
theorem lpInnerCLM_self_eq_integral_norm_sq (hab : a ≤ b) (v : LpIcc[F, a, b]) :
    lpInnerCLM F hab v v = ∫ s in a..b, ‖v s‖ ^ 2 := by
  simp_rw [lpInnerCLM_apply, real_inner_self_eq_norm_sq]
theorem abs_lpInnerCLM_le (hab : a ≤ b) (v₁ v₂ : LpIcc[F, a, b]) :
    |lpInnerCLM F hab v₁ v₂| ≤ (b - a) * ‖v₁‖ * ‖v₂‖ := abs_integral_inner_lp_top_le hab v₁ v₂
theorem contDiff_lpInner_self {m : WithTop ℕ∞} (hab : a ≤ b) {φ : E → LpIcc[F, a, b]}
    (hφ : ContDiff ℝ m φ) : ContDiff ℝ m (fun z ↦ lpInnerCLM F hab (φ z) (φ z)) :=
  (lpInnerCLM F hab).isBoundedBilinearMap.contDiff.comp (hφ.prodMk hφ)
private lemma fderiv_lpInner_self_clm (hab : a ≤ b) {φ : E → LpIcc[F, a, b]} {z : E}
    (hφ : DifferentiableAt ℝ φ z) : fderiv ℝ (fun z' ↦ lpInnerCLM F hab (φ z') (φ z')) z =
      (2 : ℝ) • ((lpInnerCLM F hab (φ z)).comp (fderiv ℝ φ z)) := by
  rw [((lpInnerCLM F hab).hasFDerivAt_of_bilinear hφ.hasFDerivAt hφ.hasFDerivAt).fderiv]; ext dz
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, smul_apply, smul_eq_mul]
  rw [lpInnerCLM_symm hab (fderiv ℝ φ z dz) (φ z)]; ring
theorem fderiv_lpInner_self (hab : a ≤ b) {φ : E → LpIcc[F, a, b]} {z : E}
    (hφ : DifferentiableAt ℝ φ z) (dz : E) :
    fderiv ℝ (fun z' ↦ lpInnerCLM F hab (φ z') (φ z')) z dz =
      2 * lpInnerCLM F hab (φ z) (fderiv ℝ φ z dz) := by
  rw [fderiv_lpInner_self_clm hab hφ, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
theorem fderiv_two_lpInner_self (hab : a ≤ b) {φ : E → LpIcc[F, a, b]} (hφ : ContDiff ℝ 2 φ)
    (z dz₂ dz₁ : E) : fderiv ℝ (fderiv ℝ (fun z' ↦ lpInnerCLM F hab (φ z') (φ z'))) z dz₂ dz₁ =
      2 * lpInnerCLM F hab (fderiv ℝ φ z dz₂) (fderiv ℝ φ z dz₁) +
      2 * lpInnerCLM F hab (φ z) (fderiv ℝ (fderiv ℝ φ) z dz₂ dz₁) := by
  have hφ_d : Differentiable ℝ φ := (hφ.of_le one_le_two).differentiable one_ne_zero
  have hDφ := ((contDiff_succ_iff_fderiv.mp (by exact_mod_cast hφ :
    ContDiff ℝ ((1 : ℕ∞ω) + 1) φ)).2.2.differentiable one_ne_zero z).hasFDerivAt
  let cCLM := compL[E, LpIcc[F, a, b], ℝ]
  have hBφ : HasFDerivAt (fun z' ↦ lpInnerCLM F hab (φ z'))
      ((lpInnerCLM F hab).comp (fderiv ℝ φ z)) z :=
    (lpInnerCLM F hab).hasFDerivAt.comp z (hφ_d z).hasFDerivAt
  rw [show fderiv ℝ (fun z' ↦ lpInnerCLM F hab (φ z') (φ z')) = (2 : ℝ) • fun z' ↦
      cCLM (lpInnerCLM F hab (φ z')) (fderiv ℝ φ z') from
    funext fun z' ↦ fderiv_lpInner_self_clm hab (hφ_d z'),
    ((cCLM.hasFDerivAt_of_bilinear hBφ hDφ).const_smul (2 : ℝ)).fderiv]
  simp only [cCLM, smul_apply, add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply, smul_eq_mul]; ring
end ImplicitF
end LpInnerCalculus

section GramianAndWeakPersistence
variable {n_x n_u n_y : ℕ} {f : Euc[n_x] × Euc[n_u] → Euc[n_x]}
  {h : Euc[n_x] × Euc[n_u] → Euc[n_y]} {u : ℝ → Euc[n_u]} {U : Set Euc[n_u]}

/-- State-partial Jacobian `H(x, w) := D_x h(x, w)` of the output map `h` at `(x, w)`. -/
noncomputable def outputJac (h : Euc[n_x] × Euc[n_u] → Euc[n_y]) (x : Euc[n_x]) (w : Euc[n_u]) :
    Euc[n_x] →L[ℝ] Euc[n_y] := (fderiv ℝ h (x, w)).comp (.inl ℝ _ _)
theorem outputJac_def (h : Euc[n_x] × Euc[n_u] → Euc[n_y]) (x : Euc[n_x]) (w : Euc[n_u]) :
    outputJac h x w = (fderiv ℝ h (x, w)).comp (.inl ℝ _ _) := by rfl
@[simp, grind =] theorem outputJac_apply (h : Euc[n_x] × Euc[n_u] → Euc[n_y]) (x : Euc[n_x])
    (w : Euc[n_u]) (v : Euc[n_x]) : outputJac h x w v = fderiv ℝ h (x, w) (v, 0) := by rfl
theorem contDiff_outputJac {m : ℕ} (hh : ContDiff ℝ (m + 1) h) :
    ContDiff ℝ m (fun p : Euc[n_x] × Euc[n_u] ↦ outputJac h p.1 p.2) :=
  ((compL[Euc[n_x], Euc[n_x] × Euc[n_u], Euc[n_y]].flip (.inl ℝ _ _)).contDiff).comp
    (contDiff_succ_iff_fderiv.mp (by exact_mod_cast hh : ContDiff ℝ ((m : ℕ∞ω) + 1) h)).2.2

/-- Linearized output sensitivity `H(φ_f(s; t₁, ξ, u), u(s)) ∘ Φ_f(s; t₁, ξ, u)`. -/
noncomputable def outputSens (f : Euc[n_x] × Euc[n_u] → Euc[n_x])
    (h : Euc[n_x] × Euc[n_u] → Euc[n_y]) (u : ℝ → Euc[n_u]) (s t₁ : ℝ) (ξ : Euc[n_x]) :
    Euc[n_x] →L[ℝ] Euc[n_y] := (outputJac h cFlow[f, u, s, t₁, ξ] (u s)).comp fD[f, u, s, t₁, ξ]
theorem outputSens_def (f : Euc[n_x] × Euc[n_u] → Euc[n_x]) (h : Euc[n_x] × Euc[n_u] → Euc[n_y])
    (u : ℝ → Euc[n_u]) (s t₁ : ℝ) (ξ : Euc[n_x]) : outputSens f h u s t₁ ξ =
      (outputJac h cFlow[f, u, s, t₁, ξ] (u s)).comp fD[f, u, s, t₁, ξ] := by rfl
@[simp, grind =] theorem outputSens_apply (f : Euc[n_x] × Euc[n_u] → Euc[n_x])
    (h : Euc[n_x] × Euc[n_u] → Euc[n_y]) (u : ℝ → Euc[n_u]) (s t₁ : ℝ) (ξ Δξ : Euc[n_x]) :
    outputSens f h u s t₁ ξ Δξ =
      outputJac h cFlow[f, u, s, t₁, ξ] (u s) (fD[f, u, s, t₁, ξ] Δξ) := by rfl
local notation "oS[" f ", " h ", " u ", " s ", " t₁ ", " ξ "]" => outputSens f h u s t₁ ξ
theorem contDiff_outputSens_xi {m : ℕ} (hm : 1 ≤ m) (hf : ContDiff ℝ m f) (hh : ContDiff ℝ m h)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u) (s t₁ : ℝ) :
    ContDiff ℝ (m - 1 : ℕ) (fun ξ ↦ oS[f, h, u, s, t₁, ξ]) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm; simp only [Nat.add_sub_cancel]
  have hfk : ContDiff ℝ k (fun ξ ↦ cFlow[f, u, s, t₁, ξ]) :=
    (contDiff_controlFlow_xi (Nat.le_add_left 1 k) hf hu hflow s t₁).of_le
      (by exact_mod_cast Nat.le_succ k)
  exact compL[Euc[n_x], Euc[n_x], Euc[n_y]].isBoundedBilinearMap.contDiff.comp
    (((contDiff_outputJac hh).comp (hfk.prodMk contDiff_const)).prodMk
      (contDiff_flowDeriv_xi hf hu hflow s t₁))

/-- Bundled `Lp ∞` output trajectory `s ↦ h(φ_f(s; t₁, ξ, u), u(s))` on `Icc t₁ t₂`. -/
noncomputable def outputLp (f : Euc[n_x] × Euc[n_u] → Euc[n_x])
    (h : Euc[n_x] × Euc[n_u] → Euc[n_y]) (u : ℝ → Euc[n_u]) (t₁ t₂ : ℝ) (hf : ContDiff ℝ 1 f)
    (hh : Continuous h) (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ξ : Euc[n_x]) : LpIcc[Euc[n_y], t₁, t₂] :=
  nemLp hu ht₁ ht₁₂ hh (controlFlowPath f u t₁ t₂ hf hu hflow ht₁ ht₁₂ ξ)
theorem outputLp_def (f : Euc[n_x] × Euc[n_u] → Euc[n_x]) (h : Euc[n_x] × Euc[n_u] → Euc[n_y])
    (u : ℝ → Euc[n_u]) (t₁ t₂ : ℝ) (hf : ContDiff ℝ 1 f) (hh : Continuous h)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u) (ht₁ : 0 ≤ t₁)
    (ht₁₂ : t₁ ≤ t₂) (ξ : Euc[n_x]) : outputLp f h u t₁ t₂ hf hh hu hflow ht₁ ht₁₂ ξ =
      nemLp hu ht₁ ht₁₂ hh (controlFlowPath f u t₁ t₂ hf hu hflow ht₁ ht₁₂ ξ) := by rfl
local notation "oLp[" t₁ ", " t₂ ", " hf ", " hh ", " hu ", " hflow ", " ht₁ ", " ht₁₂ "]" =>
  outputLp f h u t₁ t₂ hf hh hu hflow ht₁ ht₁₂
local notation "cPath[" t₁ ", " t₂ ", " hf ", " hu ", " hflow ", " ht₁ ", " ht₁₂ "]" =>
  controlFlowPath f u t₁ t₂ hf hu hflow ht₁ ht₁₂

section ContH
variable {t₁ t₂ : ℝ} (hf : ContDiff ℝ 1 f) (hh : Continuous h)
  (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
  (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
include hf hh hu hflow ht₁ ht₁₂
theorem outputLp_coeFn_ae (ξ : Euc[n_x]) :
    ⇑(oLp[t₁, t₂, hf, hh, hu, hflow, ht₁, ht₁₂] ξ) =ᵐ[μIcc[t₁, t₂]]
      fun s ↦ h (cFlow[f, u, s, t₁, ξ], u s) := by
  let γ := cPath[t₁, t₂, hf, hu, hflow, ht₁, ht₁₂] ξ
  filter_upwards [nemLp_coeFn_ae hu ht₁ ht₁₂ hh γ, ae_restrict_mem measurableSet_Icc] with s hc hs
  rw [outputLp_def, hc, IccExtend_of_mem ht₁₂ γ hs, controlFlowPath_apply]
private lemma sub_outputLp_coeFn_ae (ξ₁ ξ₂ : Euc[n_x]) :
    ⇑(oLp[t₁, t₂, hf, hh, hu, hflow, ht₁, ht₁₂] ξ₂ -
        oLp[t₁, t₂, hf, hh, hu, hflow, ht₁, ht₁₂] ξ₁) =ᵐ[μIcc[t₁, t₂]]
      fun s ↦ h (cFlow[f, u, s, t₁, ξ₂], u s) - h (cFlow[f, u, s, t₁, ξ₁], u s) := by
  let Out := oLp[t₁, t₂, hf, hh, hu, hflow, ht₁, ht₁₂]
  filter_upwards [Lp.coeFn_sub (Out ξ₂) (Out ξ₁), outputLp_coeFn_ae hf hh hu hflow ht₁ ht₁₂ ξ₂,
    outputLp_coeFn_ae hf hh hu hflow ht₁ ht₁₂ ξ₁] with s hs h2 h1
  rw [hs, Pi.sub_apply, h2, h1]
theorem cumOutputError_eq_lpInnerCLM (ξ₁ ξ₂ : Euc[n_x]) : cErr[f, h, u, t₁, t₂, ξ₁, ξ₂] =
    lpInnerCLM Euc[n_y] ht₁₂
      (oLp[t₁, t₂, hf, hh, hu, hflow, ht₁, ht₁₂] ξ₂ -
        oLp[t₁, t₂, hf, hh, hu, hflow, ht₁, ht₁₂] ξ₁)
      (oLp[t₁, t₂, hf, hh, hu, hflow, ht₁, ht₁₂] ξ₂ -
        oLp[t₁, t₂, hf, hh, hu, hflow, ht₁, ht₁₂] ξ₁) := by
  rw [lpInnerCLM_self_eq_integral_norm_sq, cumOutputError_def]; symm
  exact integral_congr_ae_Icc ht₁₂ ((sub_outputLp_coeFn_ae hf hh hu hflow ht₁ ht₁₂ ξ₁ ξ₂).mono
    fun s hs ↦ by dsimp only at hs ⊢; rw [hs, norm_sub_rev])
end ContH

theorem contDiff_outputLp {t₁ t₂ : ℝ} {m : ℕ} (hm : 1 ≤ m) (hf : ContDiff ℝ m f)
    (hh : ContDiff ℝ m h) (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) : ContDiff ℝ m
      oLp[t₁, t₂, hf.of_le (by exact_mod_cast hm), hh.continuous, hu, hflow, ht₁, ht₁₂] :=
  (contDiff_nemLp hu ht₁ ht₁₂ hh).comp (contDiff_controlFlowPath hm hf hu hflow ht₁ ht₁₂)
private lemma evalCLM_fderiv_controlFlowPath {t₁ t₂ : ℝ} (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u) (ht₁ : 0 ≤ t₁)
    (ht₁₂ : t₁ ≤ t₂) (s : Icc t₁ t₂) (ξ Δξ : Euc[n_x]) :
    fderiv ℝ cPath[t₁, t₂, hf, hu, hflow, ht₁, ht₁₂] ξ Δξ s = fD[f, u, s.1, t₁, ξ] Δξ := by
  let Γ := cPath[t₁, t₂, hf, hu, hflow, ht₁, ht₁₂]
  have hΓ := (contDiff_controlFlowPath le_rfl hf hu hflow ht₁ ht₁₂).differentiable one_ne_zero ξ
  have hev := ((ContinuousMap.evalCLM ℝ s).hasFDerivAt.comp ξ hΓ.hasFDerivAt).fderiv
  rw [show (ContinuousMap.evalCLM ℝ s ∘ Γ) = fun ξ' ↦ cFlow[f, u, s.1, t₁, ξ'] from
    funext fun ξ' ↦ controlFlowPath_apply hf hu hflow ht₁ ht₁₂ ξ' s] at hev
  simpa only [flowDeriv_def, ContinuousLinearMap.comp_apply, ContinuousMap.evalCLM_apply] using
    congr_arg (fun L : Euc[n_x] →L[ℝ] Euc[n_x] ↦ L Δξ) hev.symm

/-- Nonlinear observability Gramian `𝒞(t, T, ξ, u)` on `[t - T, t]` (`def:grammian`). -/
noncomputable def obsGramian (f : Euc[n_x] × Euc[n_u] → Euc[n_x])
    (h : Euc[n_x] × Euc[n_u] → Euc[n_y]) (u : ℝ → Euc[n_u]) (t T : ℝ) (ξ : Euc[n_x]) :
    Euc[n_x] →L[ℝ] Euc[n_x] :=
  ∫ s in (t - T)..t, oS[f, h, u, s, t - T, ξ].adjoint.comp oS[f, h, u, s, t - T, ξ]
theorem obsGramian_def (f : Euc[n_x] × Euc[n_u] → Euc[n_x]) (h : Euc[n_x] × Euc[n_u] → Euc[n_y])
    (u : ℝ → Euc[n_u]) (t T : ℝ) (ξ : Euc[n_x]) : obsGramian f h u t T ξ =
      ∫ s in (t - T)..t, oS[f, h, u, s, t - T, ξ].adjoint.comp oS[f, h, u, s, t - T, ξ] := by rfl
local notation "gQ[" f ", " h ", " u ", " x₀ ", " t ", " T ", " v "]" =>
  ⟪obsGramian f h u t T (refTraj f u x₀ (t - T)) v, v⟫_ℝ
@[simp, grind =] theorem obsGramian_adjoint (f : Euc[n_x] × Euc[n_u] → Euc[n_x])
    (h : Euc[n_x] × Euc[n_u] → Euc[n_y]) (u : ℝ → Euc[n_u]) (t T : ℝ) (ξ : Euc[n_x]) :
    (obsGramian f h u t T ξ).adjoint = obsGramian f h u t T ξ := by
  let g := fun s ↦ oS[f, h, u, s, t - T, ξ].adjoint.comp oS[f, h, u, s, t - T, ξ]
  let adjCLM := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Euc[n_x]) (F := Euc[n_x])
    |>.toLinearIsometry.toContinuousLinearMap
  rw [obsGramian_def]; change adjCLM (∫ s in (t - T)..t, g s) = ∫ s in (t - T)..t, g s
  by_cases hint : IntervalIntegrable g volume (t - T) t
  · rw [← adjCLM.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change (g s).adjoint = g s; simp [g, ContinuousLinearMap.adjoint_comp]
  · rw [intervalIntegral.integral_undef hint, map_zero]
theorem obsGramian_selfAdjoint (t T : ℝ) (ξ : Euc[n_x]) :
    (obsGramian f h u t T ξ).adjoint = obsGramian f h u t T ξ ∧
      ∀ v w : Euc[n_x], ⟪obsGramian f h u t T ξ v, w⟫_ℝ = ⟪v, obsGramian f h u t T ξ w⟫_ℝ :=
  ⟨obsGramian_adjoint f h u t T ξ, fun v w ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, obsGramian_adjoint]⟩

theorem contDiff_cumOutputError_uncurry {t₁ t₂ : ℝ} {m : ℕ} (hm : 1 ≤ m) (hf : ContDiff ℝ m f)
    (hh : ContDiff ℝ m h) (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    ContDiff ℝ m (fun p : Euc[n_x] × Euc[n_x] ↦ cErr[f, h, u, t₁, t₂, p.1, p.2]) := by
  have hOut := contDiff_outputLp hm hf hh hu hflow ht₁ ht₁₂
  simp_rw [cumOutputError_eq_lpInnerCLM (hf.of_le (by exact_mod_cast hm)) hh.continuous
    hu hflow ht₁ ht₁₂]
  exact contDiff_lpInner_self ht₁₂ ((hOut.comp contDiff_snd).sub (hOut.comp contDiff_fst))
private lemma contDiff_cumOutputError_right {t₁ t₂ : ℝ} {m : ℕ} (hm : 1 ≤ m) (hf : ContDiff ℝ m f)
    (hh : ContDiff ℝ m h) (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ξ₁ : Euc[n_x]) :
    ContDiff ℝ m (fun ξ₂ ↦ cErr[f, h, u, t₁, t₂, ξ₁, ξ₂]) := by
  simp_rw [cumOutputError_eq_lpInnerCLM (hf.of_le (by exact_mod_cast hm)) hh.continuous
    hu hflow ht₁ ht₁₂]
  exact contDiff_lpInner_self ht₁₂
    ((contDiff_outputLp hm hf hh hu hflow ht₁ ht₁₂).sub contDiff_const)
@[simp, grind =] theorem fderiv_cumOutputError_self {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (ξ₁ : Euc[n_x]) :
    fderiv ℝ (fun ξ₂ ↦ cErr[f, h, u, t₁, t₂, ξ₁, ξ₂]) ξ₁ = 0 :=
  IsLocalMin.fderiv_eq_zero <| isLocalMinSol_iff_isLocalMin.mp <|
    (isGlobalMinSol_cumOutputError (f := f) (h := h) (u := u) ht₁₂ ξ₁).isLocalMinSol

private lemma exists_coercive_on_compact [NeZero n_x] {α : Type*} [TopologicalSpace α] {K : Set α}
    (hK : IsCompact K) (hKne : K.Nonempty) {B : α → Euc[n_x] →L[ℝ] Euc[n_x] →L[ℝ] ℝ}
    (hB : ContinuousOn B K) (hpos : ∀ a ∈ K, ∀ v : Euc[n_x], v ≠ 0 → 0 < B a v v) :
    ∃ μ > 0, ∀ a ∈ K, ∀ v : Euc[n_x], μ * ‖v‖ ^ 2 ≤ B a v v := by
  let S := sphere (0 : Euc[n_x]) 1
  have he₀ : (EuclideanSpace.single 0 1 : Euc[n_x]) ∈ S := by
    rw [mem_sphere_zero_iff_norm]; simp [PiLp.norm_single]
  have hΦ : ContinuousOn (fun q : α × Euc[n_x] ↦ B q.1 q.2 q.2) (K ×ˢ S) := fun q hq ↦
    isBoundedBilinearMap_apply.continuous.continuousAt.comp_continuousWithinAt
      ((isBoundedBilinearMap_apply.continuous.continuousAt.comp_continuousWithinAt
        (((hB q.1 hq.1).comp continuousWithinAt_fst fun _ (hp : _ ∈ K ×ˢ S) ↦ hp.1).prodMk
          continuousWithinAt_snd)).prodMk continuousWithinAt_snd)
  obtain ⟨⟨a₀, v₀⟩, ⟨ha₀, hv₀⟩, hmin⟩ :=
    (hK.prod (isCompact_sphere 0 1)).exists_isMinOn (hKne.prod ⟨_, he₀⟩) hΦ
  have hv₀_nz : v₀ ≠ 0 := fun h0 ↦ by have := mem_sphere_zero_iff_norm.mp hv₀; simp [h0] at this
  refine ⟨B a₀ v₀ v₀, hpos a₀ ha₀ v₀ hv₀_nz, fun a ha v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu_mem : ‖v‖⁻¹ • v ∈ S := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le),
        inv_mul_cancel₀ hnv.ne']
    have hle := isMinOn_iff.mp hmin (a, ‖v‖⁻¹ • v) ⟨ha, hu_mem⟩
    rw [show B a (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = ‖v‖⁻¹ * (‖v‖⁻¹ * B a v v) by
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]] at hle
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)).trans_eq (by field_simp [hnv.ne'])

section SmoothOne
variable (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
  (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
include hf hh hu hflow

private lemma fderiv_outputLp_eq {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ξ : Euc[n_x]) :
    fderiv ℝ oLp[t₁, t₂, hf, hh.continuous, hu, hflow, ht₁, ht₁₂] ξ =
      (evalPathCLM Euc[n_x] Euc[n_y] ht₁₂ (nemLp hu ht₁ ht₁₂
        (contDiff_outputJac (m := 0) hh).continuous
          (cPath[t₁, t₂, hf, hu, hflow, ht₁, ht₁₂] ξ))).comp
        (fderiv ℝ cPath[t₁, t₂, hf, hu, hflow, ht₁, ht₁₂] ξ) := by
  let Γ := cPath[t₁, t₂, hf, hu, hflow, ht₁, ht₁₂]
  have hΓ := (contDiff_controlFlowPath le_rfl hf hu hflow ht₁ ht₁₂).differentiable one_ne_zero ξ
  exact ((hasFDerivAt_nemLp hu ht₁ ht₁₂ hh (Γ ξ)).comp ξ hΓ.hasFDerivAt).fderiv
theorem fderiv_outputLp_coeFn_ae {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ξ Δξ : Euc[n_x]) :
    ⇑(fderiv ℝ oLp[t₁, t₂, hf, hh.continuous, hu, hflow, ht₁, ht₁₂] ξ Δξ)
      =ᵐ[μIcc[t₁, t₂]] fun s ↦ oS[f, h, u, s, t₁, ξ] Δξ := by
  let Γ := cPath[t₁, t₂, hf, hu, hflow, ht₁, ht₁₂]
  let h₁_c := (contDiff_outputJac (m := 0) hh).continuous
  rw [fderiv_outputLp_eq hf hh hu hflow ht₁ ht₁₂ ξ, ContinuousLinearMap.comp_apply]
  filter_upwards [evalPathCLM_coeFn_ae ht₁₂ (nemLp hu ht₁ ht₁₂ h₁_c (Γ ξ)) (fderiv ℝ Γ ξ Δξ),
    nemLp_coeFn_ae hu ht₁ ht₁₂ h₁_c (Γ ξ), ae_restrict_mem measurableSet_Icc] with s hev hnem hs
  rw [hev, hnem, IccExtend_of_mem ht₁₂ (Γ ξ) hs, IccExtend_of_mem ht₁₂ (fderiv ℝ Γ ξ Δξ) hs,
    evalCLM_fderiv_controlFlowPath hf hu hflow ht₁ ht₁₂ ⟨s, hs⟩ ξ Δξ, controlFlowPath_apply,
    outputSens_apply]
private lemma intervalIntegrable_obsGramian_integrand {t T : ℝ} (hT : 0 ≤ T) (ht : T ≤ t)
    (ξ : Euc[n_x]) : IntervalIntegrable
      (fun s ↦ oS[f, h, u, s, t - T, ξ].adjoint.comp oS[f, h, u, s, t - T, ξ])
      volume (t - T) t := by
  have ⟨hs₁, hs₁₂⟩ : 0 ≤ t - T ∧ t - T ≤ t := ⟨sub_nonneg.mpr ht, sub_le_self t hT⟩
  have hΦ : ContinuousOn (fun s ↦ fD[f, u, s, t - T, ξ]) (Icc (t - T) t) :=
    (continuousOn_flowDeriv hf hu hflow hs₁ hs₁₂).comp
      (continuousOn_id.prodMk continuousOn_const) fun _ hs ↦ ⟨hs, trivial⟩
  have hsens : Continuous (fun p : (Euc[n_x] × (Euc[n_x] →L[ℝ] Euc[n_x])) × Euc[n_u] ↦
      (outputJac h p.1.1 p.2).comp p.1.2) :=
    (compL[Euc[n_x], Euc[n_x], Euc[n_y]].continuous.comp
      ((contDiff_outputJac (m := 0) hh).continuous.comp
        (continuous_fst.fst.prodMk continuous_snd))).clm_apply continuous_fst.snd
  exact hu.intervalIntegrable_comp hs₁ hs₁₂
    ((isControlSol_controlFlow hf hu hflow hs₁ hs₁₂ ξ).1.prodMk hΦ)
    ((compL[Euc[n_x], Euc[n_y], Euc[n_x]].continuous.comp
      (ContinuousLinearMap.adjoint.continuous.comp hsens)).clm_apply hsens)
theorem obsGramian_apply {t T : ℝ} (hT : 0 < T) (ht : T ≤ t) (ξ v : Euc[n_x]) :
    obsGramian f h u t T ξ v =
      ∫ s in (t - T)..t, oS[f, h, u, s, t - T, ξ].adjoint (oS[f, h, u, s, t - T, ξ] v) := by
  simpa only [obsGramian_def, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply]
    using ((ContinuousLinearMap.apply ℝ Euc[n_x] v).intervalIntegral_comp_comm
      (intervalIntegrable_obsGramian_integrand hf hh hu hflow hT.le ht ξ)).symm
theorem inner_obsGramian_eq_integral {t T : ℝ} (hT : 0 < T) (ht : T ≤ t) (ξ v w : Euc[n_x]) :
    ⟪obsGramian f h u t T ξ v, w⟫_ℝ =
      ∫ s in (t - T)..t, ⟪oS[f, h, u, s, t - T, ξ] v, oS[f, h, u, s, t - T, ξ] w⟫_ℝ := by
  have hcomm := ((innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ Euc[n_x]
    v)).intervalIntegral_comp_comm
      (intervalIntegrable_obsGramian_integrand hf hh hu hflow hT.le ht ξ)
  rw [real_inner_comm]; change ((innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ Euc[n_x] v))
    (obsGramian f h u t T ξ) = _
  rw [obsGramian_def, ← hcomm]; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change ⟪w, oS[f, h, u, s, t - T, ξ].adjoint (oS[f, h, u, s, t - T, ξ] v)⟫_ℝ = _
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
theorem inner_obsGramian_self_nonneg {t T : ℝ} (hT : 0 < T) (ht : T ≤ t) (ξ v : Euc[n_x]) :
    0 ≤ ⟪obsGramian f h u t T ξ v, v⟫_ℝ := by
  rw [inner_obsGramian_eq_integral hf hh hu hflow hT ht ξ v v]
  exact intervalIntegral.integral_nonneg (sub_le_self t hT.le) fun _ _ ↦ real_inner_self_nonneg
theorem continuous_obsGramian {t T : ℝ} (hT : 0 < T) (ht : T ≤ t) :
    Continuous (fun ξ ↦ obsGramian f h u t T ξ) := by
  have ⟨hs₁, hs₁₂⟩ : 0 ≤ t - T ∧ t - T ≤ t := ⟨sub_nonneg.mpr ht, sub_le_self t hT.le⟩
  let D := fderiv ℝ oLp[t - T, t, hf, hh.continuous, hu, hflow, hs₁, hs₁₂]
  have hD := (contDiff_outputLp le_rfl hf hh hu hflow hs₁ hs₁₂).continuous_fderiv one_ne_zero
  let cCLM := compL[Euc[n_x], LpIcc[Euc[n_y], t - T, t], ℝ]
  let Q : Euc[n_x] → Euc[n_x] →L[ℝ] Euc[n_x] →L[ℝ] ℝ :=
    fun ξ ↦ ((cCLM.flip (D ξ)).comp (lpInnerCLM Euc[n_y] hs₁₂)).comp (D ξ)
  let riesz := (InnerProductSpace.toDual ℝ Euc[n_x]).symm.toLinearIsometry.toContinuousLinearMap
  rw [show (fun ξ ↦ obsGramian f h u t T ξ) = fun ξ ↦ riesz.comp (Q ξ) by
    ext ξ v : 2; refine ext_inner_right ℝ fun w ↦ ?_
    change ⟪obsGramian f h u t T ξ v, w⟫_ℝ =
      ⟪(InnerProductSpace.toDual ℝ Euc[n_x]).symm (Q ξ v), w⟫_ℝ
    rw [InnerProductSpace.toDual_symm_apply,
      inner_obsGramian_eq_integral hf hh hu hflow hT ht ξ v w]
    change _ = lpInnerCLM Euc[n_y] hs₁₂ (D ξ v) (D ξ w); rw [lpInnerCLM_apply]; symm
    exact integral_congr_ae_Icc hs₁₂ ((fderiv_outputLp_coeFn_ae hf hh hu hflow hs₁ hs₁₂ ξ v).mp
      ((fderiv_outputLp_coeFn_ae hf hh hu hflow hs₁ hs₁₂ ξ w).mono fun s hw hv ↦ by
        dsimp only [D] at hv hw ⊢; rw [hv, hw]))]
  exact continuous_const.clm_comp
    (((cCLM.flip.continuous.comp hD).clm_comp continuous_const).clm_comp hD)
theorem contDiff_one_and_fderiv_cumOutputError_self {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (ξ₁ : Euc[n_x]) : ContDiff ℝ 1 (fun ξ₂ ↦ cErr[f, h, u, t₁, t₂, ξ₁, ξ₂]) ∧
      cErr[f, h, u, t₁, t₂, ξ₁, ξ₁] = 0 ∧
      IsGlobalMinSol (fun ξ₂ ↦ cErr[f, h, u, t₁, t₂, ξ₁, ξ₂]) ξ₁ ∧
      fderiv ℝ (fun ξ₂ ↦ cErr[f, h, u, t₁, t₂, ξ₁, ξ₂]) ξ₁ = 0 :=
  ⟨contDiff_cumOutputError_right (m := 1) le_rfl hf hh hu hflow ht₁ ht₁₂ ξ₁,
    cumOutputError_self f h u t₁ t₂ ξ₁, isGlobalMinSol_cumOutputError ht₁₂ ξ₁,
    fderiv_cumOutputError_self ht₁₂ ξ₁⟩
theorem fderiv_cumOutputError_eq_integral {t T : ℝ} (hT : 0 < T) (ht : T ≤ t)
    (ξ₁ ξ₂ Δξ₂ : Euc[n_x]) : fderiv ℝ (fun ξ₂' ↦ cErr[f, h, u, t - T, t, ξ₁, ξ₂']) ξ₂ Δξ₂ =
      2 * ∫ s in (t - T)..t, ⟪h (cFlow[f, u, s, t - T, ξ₂], u s) -
        h (cFlow[f, u, s, t - T, ξ₁], u s), oS[f, h, u, s, t - T, ξ₂] Δξ₂⟫_ℝ := by
  have ⟨hs₁, hs₁₂⟩ : 0 ≤ t - T ∧ t - T ≤ t := ⟨sub_nonneg.mpr ht, sub_le_self t hT.le⟩
  let Out := oLp[t - T, t, hf, hh.continuous, hu, hflow, hs₁, hs₁₂]
  have hφ_fd := ((contDiff_outputLp le_rfl hf hh hu hflow hs₁ hs₁₂).differentiable
    one_ne_zero ξ₂).hasFDerivAt.sub_const (Out ξ₁)
  simp_rw [cumOutputError_eq_lpInnerCLM hf hh.continuous hu hflow hs₁ hs₁₂]
  rw [fderiv_lpInner_self hs₁₂ hφ_fd.differentiableAt Δξ₂, hφ_fd.fderiv, lpInnerCLM_apply]
  congr 1; exact integral_congr_ae_Icc hs₁₂
    ((sub_outputLp_coeFn_ae hf hh.continuous hu hflow hs₁ hs₁₂ ξ₁ ξ₂).mp
      ((fderiv_outputLp_coeFn_ae hf hh hu hflow hs₁ hs₁₂ ξ₂ Δξ₂).mono
        fun s hsens hsub ↦ by dsimp only at hsub hsens ⊢; rw [hsub, hsens]))
end SmoothOne

section SmoothTwo
variable (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
  (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u)
include hf hh hu hflow

theorem fderiv_outputSens (s t₁ : ℝ) (ξ Δξ : Euc[n_x]) :
    fderiv ℝ (fun ξ' ↦ oS[f, h, u, s, t₁, ξ']) ξ Δξ =
      (outputJac h cFlow[f, u, s, t₁, ξ] (u s)).comp
        (fderiv ℝ (fun ξ' ↦ fD[f, u, s, t₁, ξ']) ξ Δξ) +
      (fderiv ℝ (fun x ↦ outputJac h x (u s)) cFlow[f, u, s, t₁, ξ]
        (fD[f, u, s, t₁, ξ] Δξ)).comp fD[f, u, s, t₁, ξ] := by
  have hφ_fd : HasFDerivAt (fun ξ' ↦ cFlow[f, u, s, t₁, ξ']) fD[f, u, s, t₁, ξ] ξ :=
    ((contDiff_controlFlow_xi one_le_two hf hu hflow s t₁).differentiable (by norm_num)
      ξ).hasFDerivAt
  have hH_c1 : ContDiff ℝ 1 (fun x ↦ outputJac h x (u s)) :=
    (contDiff_outputJac (m := 1) hh).comp (contDiff_id.prodMk contDiff_const)
  have hA_fd : HasFDerivAt (fun ξ' ↦ outputJac h cFlow[f, u, s, t₁, ξ'] (u s))
      ((fderiv ℝ (fun x ↦ outputJac h x (u s)) cFlow[f, u, s, t₁, ξ]).comp
        fD[f, u, s, t₁, ξ]) ξ :=
    (hH_c1.differentiable one_ne_zero cFlow[f, u, s, t₁, ξ]).hasFDerivAt.comp ξ hφ_fd
  have hB_fd :=
    ((contDiff_flowDeriv_xi (m := 1) hf hu hflow s t₁).differentiable one_ne_zero ξ).hasFDerivAt
  let cCLM := compL[Euc[n_x], Euc[n_x], Euc[n_y]]
  change (fderiv ℝ (fun ξ' ↦ cCLM (outputJac h cFlow[f, u, s, t₁, ξ'] (u s))
    fD[f, u, s, t₁, ξ']) ξ) Δξ = _
  rw [(cCLM.hasFDerivAt_of_bilinear hA_fd hB_fd).fderiv]; rfl
theorem fderiv_outputSens_apply (s t₁ : ℝ) (ξ Δξ Δ'ξ : Euc[n_x]) :
    fderiv ℝ (fun ξ' ↦ oS[f, h, u, s, t₁, ξ']) ξ Δξ Δ'ξ =
      outputJac h cFlow[f, u, s, t₁, ξ] (u s) (fderiv ℝ (fun ξ' ↦ fD[f, u, s, t₁, ξ']) ξ Δξ Δ'ξ) +
      fderiv ℝ (fun x ↦ outputJac h x (u s)) cFlow[f, u, s, t₁, ξ]
        (fD[f, u, s, t₁, ξ] Δξ) (fD[f, u, s, t₁, ξ] Δ'ξ) := by
  rw [fderiv_outputSens hf hh hu hflow s t₁ ξ Δξ, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]

theorem fderiv_two_outputLp_coeFn_ae {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (ξ Δξ₁ Δξ₂ : Euc[n_x]) :
    ⇑(fderiv ℝ (fderiv ℝ oLp[t₁, t₂, hf.of_le one_le_two, hh.continuous, hu, hflow, ht₁, ht₁₂])
        ξ Δξ₁ Δξ₂) =ᵐ[μIcc[t₁, t₂]]
      fun s ↦ fderiv ℝ (fun ξ' ↦ oS[f, h, u, s, t₁, ξ']) ξ Δξ₁ Δξ₂ := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  let Γ := cPath[t₁, t₂, hf1, hu, hflow, ht₁, ht₁₂]
  have hΓ_c2 : ContDiff ℝ 2 Γ := contDiff_controlFlowPath one_le_two hf hu hflow ht₁ ht₁₂
  have hDΓ_c1 : ContDiff ℝ 1 (fderiv ℝ Γ) :=
    (contDiff_succ_iff_fderiv.mp (by exact_mod_cast hΓ_c2 : ContDiff ℝ ((1 : ℕ∞ω) + 1) Γ)).2.2
  let h₁ : Euc[n_x] × Euc[n_u] → (Euc[n_x] →L[ℝ] Euc[n_y]) := fun p ↦ outputJac h p.1 p.2
  have hh₁_c1 : ContDiff ℝ 1 h₁ := contDiff_outputJac (m := 1) hh
  let L_inl₂ := compL[Euc[n_x], Euc[n_x] × Euc[n_u], Euc[n_x] →L[ℝ] Euc[n_y]].flip
    (.inl ℝ Euc[n_x] _)
  have hh₂_c : Continuous (fun p ↦ L_inl₂ (fderiv ℝ h₁ p)) :=
    L_inl₂.continuous.comp (hh₁_c1.continuous_fderiv one_ne_zero)
  let B₁ := evalPathCLM Euc[n_x] Euc[n_y] ht₁₂
  let B₂ := evalPathCLM Euc[n_x] (Euc[n_x] →L[ℝ] Euc[n_y]) ht₁₂
  let M := fun ξ' : Euc[n_x] ↦ nemLp hu ht₁ ht₁₂ hh₁_c1.continuous (Γ ξ')
  let Out := oLp[t₁, t₂, hf1, hh.continuous, hu, hflow, ht₁, ht₁₂]
  have hOut_c1 : ContDiff ℝ 1 (fderiv ℝ Out) := (contDiff_succ_iff_fderiv.mp
    (by exact_mod_cast contDiff_outputLp one_le_two hf hh hu hflow ht₁ ht₁₂ :
      ContDiff ℝ ((1 : ℕ∞ω) + 1) Out)).2.2
  let apY := ContinuousLinearMap.apply ℝ LpIcc[Euc[n_y], t₁, t₂] Δξ₂
  let apC := ContinuousLinearMap.apply ℝ C(Icc t₁ t₂, Euc[n_x]) Δξ₂
  have hlhs_fd : HasFDerivAt (fun ξ' ↦ fderiv ℝ Out ξ' Δξ₂)
      (apY.comp (fderiv ℝ (fderiv ℝ Out) ξ)) ξ :=
    apY.hasFDerivAt.comp ξ (hOut_c1.differentiable one_ne_zero ξ).hasFDerivAt
  have hOut_fd_apply : (fun ξ' ↦ fderiv ℝ Out ξ' Δξ₂) = fun ξ' ↦ B₁ (M ξ') (fderiv ℝ Γ ξ' Δξ₂) :=
    funext fun ξ' ↦ by
      rw [fderiv_outputLp_eq hf1 (hh.of_le one_le_two) hu hflow ht₁ ht₁₂ ξ',
        ContinuousLinearMap.comp_apply]
  have hM_fd : HasFDerivAt M ((B₂ (nemLp hu ht₁ ht₁₂ hh₂_c (Γ ξ))).comp (fderiv ℝ Γ ξ)) ξ :=
    (hasFDerivAt_nemLp hu ht₁ ht₁₂ hh₁_c1 (Γ ξ)).comp ξ
      ((hΓ_c2.of_le one_le_two).differentiable one_ne_zero ξ).hasFDerivAt
  have hV_fd : HasFDerivAt (fun ξ' ↦ fderiv ℝ Γ ξ' Δξ₂) (apC.comp (fderiv ℝ (fderiv ℝ Γ) ξ)) ξ :=
    apC.hasFDerivAt.comp ξ (hDΓ_c1.differentiable one_ne_zero ξ).hasFDerivAt
  have hrhs_fd := (B₁.hasFDerivAt_of_bilinear hM_fd hV_fd).congr_of_eventuallyEq
    (Eventually.of_forall fun ξ' ↦ congr_fun hOut_fd_apply ξ')
  have heq := congr_arg (fun L : Euc[n_x] →L[ℝ] LpIcc[Euc[n_y], t₁, t₂] ↦ L Δξ₁)
    (hlhs_fd.unique hrhs_fd)
  simp only [apY, apC, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, add_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply] at heq; rw [heq]
  let q₁ := B₁ (M ξ) (fderiv ℝ (fderiv ℝ Γ) ξ Δξ₁ Δξ₂)
  let q₂ := B₁ (B₂ (nemLp hu ht₁ ht₁₂ hh₂_c (Γ ξ)) (fderiv ℝ Γ ξ Δξ₁)) (fderiv ℝ Γ ξ Δξ₂)
  filter_upwards [Lp.coeFn_add q₁ q₂,
    evalPathCLM_coeFn_ae ht₁₂ (M ξ) (fderiv ℝ (fderiv ℝ Γ) ξ Δξ₁ Δξ₂),
    nemLp_coeFn_ae hu ht₁ ht₁₂ hh₁_c1.continuous (Γ ξ),
    evalPathCLM_coeFn_ae ht₁₂ (B₂ (nemLp hu ht₁ ht₁₂ hh₂_c (Γ ξ)) (fderiv ℝ Γ ξ Δξ₁))
      (fderiv ℝ Γ ξ Δξ₂),
    evalPathCLM_coeFn_ae ht₁₂ (nemLp hu ht₁ ht₁₂ hh₂_c (Γ ξ)) (fderiv ℝ Γ ξ Δξ₁),
    nemLp_coeFn_ae hu ht₁ ht₁₂ hh₂_c (Γ ξ), ae_restrict_mem measurableSet_Icc]
    with s (hadd : (q₁ + q₂) s = q₁ s + q₂ s) hq1 hM hq2 hB2 hh2 hs
  rw [hadd, hq1, hM, hq2, hB2, hh2, IccExtend_of_mem ht₁₂ (Γ ξ) hs,
    IccExtend_of_mem ht₁₂ (fderiv ℝ (fderiv ℝ Γ) ξ Δξ₁ Δξ₂) hs,
    IccExtend_of_mem ht₁₂ (fderiv ℝ Γ ξ Δξ₁) hs, IccExtend_of_mem ht₁₂ (fderiv ℝ Γ ξ Δξ₂) hs,
    evalCLM_fderiv_controlFlowPath hf1 hu hflow ht₁ ht₁₂ ⟨s, hs⟩ ξ Δξ₁,
    evalCLM_fderiv_controlFlowPath hf1 hu hflow ht₁ ht₁₂ ⟨s, hs⟩ ξ Δξ₂,
    controlFlowPath_apply, fderiv_outputSens_apply hf hh hu hflow s t₁ ξ Δξ₁ Δξ₂]
  congr 1
  · congr 1; let ev₁ := compL[Euc[n_x], C(Icc t₁ t₂, Euc[n_x]), Euc[n_x]]
      (ContinuousMap.evalCLM ℝ ⟨s, hs⟩)
    rw [show (fun ξ' ↦ fD[f, u, s, t₁, ξ']) = ⇑ev₁ ∘ fderiv ℝ Γ from funext fun ξ' ↦
      ContinuousLinearMap.ext fun v ↦
        (evalCLM_fderiv_controlFlowPath hf1 hu hflow ht₁ ht₁₂ ⟨s, hs⟩ ξ' v).symm,
      (ev₁.hasFDerivAt.comp ξ (hDΓ_c1.differentiable one_ne_zero ξ).hasFDerivAt).fderiv]; rfl
  · let x := cFlow[f, u, s, t₁, ξ]
    have hjac_fd := (hh₁_c1.differentiable one_ne_zero (x, u s)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) (u s) x))
    have hfun : (h₁ ∘ fun z ↦ (id z, u s)) = fun z ↦ outputJac h z (u s) := rfl
    rw [← hfun, hjac_fd.fderiv]; rfl

theorem contDiff_two_cumOutputError_right {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂)
    (ξ₁ : Euc[n_x]) : ContDiff ℝ 2 (fun ξ₂ ↦ cErr[f, h, u, t₁, t₂, ξ₁, ξ₂]) :=
  contDiff_cumOutputError_right (m := 2) one_le_two hf hh hu hflow ht₁ ht₁₂ ξ₁
theorem fderiv_two_cumOutputError_eq_integral {t T : ℝ} (hT : 0 < T) (ht : T ≤ t)
    (ξ₁ ξ₂ Δξ₂ Δ'ξ₂ : Euc[n_x]) :
    hE[f, h, u, t, T, ξ₁, ξ₂] Δξ₂ Δ'ξ₂ = 2 * ⟪obsGramian f h u t T ξ₂ Δξ₂, Δ'ξ₂⟫_ℝ +
      2 * ∫ s in (t - T)..t, ⟪h (cFlow[f, u, s, t - T, ξ₂], u s) -
        h (cFlow[f, u, s, t - T, ξ₁], u s),
          fderiv ℝ (fun ξ' ↦ oS[f, h, u, s, t - T, ξ']) ξ₂ Δξ₂ Δ'ξ₂⟫_ℝ := by
  have ⟨hs₁, hs₁₂⟩ : 0 ≤ t - T ∧ t - T ≤ t := ⟨sub_nonneg.mpr ht, sub_le_self t hT.le⟩
  have ⟨hf1, hh1⟩ : ContDiff ℝ 1 f ∧ ContDiff ℝ 1 h := ⟨hf.of_le one_le_two, hh.of_le one_le_two⟩
  let Out := oLp[t - T, t, hf1, hh.continuous, hu, hflow, hs₁, hs₁₂]
  have hOut_c2 : ContDiff ℝ 2 Out := by
    exact_mod_cast contDiff_outputLp one_le_two hf hh hu hflow hs₁ hs₁₂
  let φ := fun ξ₂' ↦ Out ξ₂' - Out ξ₁; have hφ_c2 : ContDiff ℝ 2 φ := hOut_c2.sub contDiff_const
  have hφ_d1 : fderiv ℝ φ = fderiv ℝ Out := funext fun z ↦
    (((hOut_c2.of_le one_le_two).differentiable one_ne_zero z).hasFDerivAt.sub_const _).fderiv
  simp_rw [cumOutputError_eq_lpInnerCLM hf1 hh.continuous hu hflow hs₁ hs₁₂]
  rw [fderiv_two_lpInner_self hs₁₂ hφ_c2 ξ₂ Δξ₂ Δ'ξ₂, hφ_d1,
    inner_obsGramian_eq_integral hf1 hh1 hu hflow hT ht ξ₂ Δξ₂ Δ'ξ₂]; congr 1
  · congr 1; rw [lpInnerCLM_apply]; exact integral_congr_ae_Icc hs₁₂
      ((fderiv_outputLp_coeFn_ae hf1 hh1 hu hflow hs₁ hs₁₂ ξ₂ Δξ₂).mp
        ((fderiv_outputLp_coeFn_ae hf1 hh1 hu hflow hs₁ hs₁₂ ξ₂ Δ'ξ₂).mono fun s h2 h1 ↦ by
          dsimp only at h1 h2 ⊢; rw [h1, h2]))
  · congr 1; rw [lpInnerCLM_apply]; exact integral_congr_ae_Icc hs₁₂
      ((sub_outputLp_coeFn_ae hf1 hh.continuous hu hflow hs₁ hs₁₂ ξ₁ ξ₂).mp
        ((fderiv_two_outputLp_coeFn_ae hf hh hu hflow hs₁ hs₁₂ ξ₂ Δξ₂ Δ'ξ₂).mono
          fun s hsens2 hsub ↦ by
            dsimp only at hsub hsens2 ⊢
            rw [show φ ξ₂ s = (Out ξ₂ - Out ξ₁) s from rfl, hsub, hsens2]))
theorem fderiv_two_cumOutputError_self {t T : ℝ} (hT : 0 < T) (ht : T ≤ t)
    (ξ₁ Δξ₂ Δ'ξ₂ : Euc[n_x]) :
    hE[f, h, u, t, T, ξ₁, ξ₁] Δξ₂ Δ'ξ₂ = 2 * ⟪obsGramian f h u t T ξ₁ Δξ₂, Δ'ξ₂⟫_ℝ := by
  rw [fderiv_two_cumOutputError_eq_integral hf hh hu hflow hT ht ξ₁ ξ₁ Δξ₂ Δ'ξ₂]; simp
theorem obsGramian_eq_half_hessian {t T : ℝ} (hT : 0 < T) (ht : T ≤ t) (ξ₁ : Euc[n_x]) :
    obsGramian f h u t T ξ₁ = (1 / 2 : ℝ) •
      ((InnerProductSpace.toDual ℝ Euc[n_x]).symm.toContinuousLinearMap.comp
        hE[f, h, u, t, T, ξ₁, ξ₁]) := by
  ext v : 1; refine ext_inner_right ℝ fun w ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply, inner_smul_left, RCLike.conj_to_real]
  change ⟪obsGramian f h u t T ξ₁ v, w⟫_ℝ =
    (1 / 2 : ℝ) * ⟪(InnerProductSpace.toDual ℝ Euc[n_x]).symm (hE[f, h, u, t, T, ξ₁, ξ₁] v), w⟫_ℝ
  rw [InnerProductSpace.toDual_symm_apply,
    fderiv_two_cumOutputError_self hf hh hu hflow hT ht ξ₁ v w]; ring
theorem continuous_hessian_cumOutputError {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) :
    Continuous (fun p : Euc[n_x] × Euc[n_x] ↦
      fderiv ℝ (fderiv ℝ (fun ξ₂' ↦ cErr[f, h, u, t₁, t₂, p.1, ξ₂'])) p.2) := by
  let G : Euc[n_x] × Euc[n_x] → ℝ := fun p ↦ cErr[f, h, u, t₁, t₂, p.1, p.2]
  have hG : ContDiff ℝ 2 G := by
    exact_mod_cast contDiff_cumOutputError_uncurry one_le_two hf hh hu hflow ht₁ ht₁₂
  have hG1 : ContDiff ℝ 1 (fderiv ℝ G) :=
    (contDiff_succ_iff_fderiv.mp (by exact_mod_cast hG : ContDiff ℝ ((1 : ℕ∞ω) + 1) G)).2.2
  let R₁ := compL[Euc[n_x], Euc[n_x] × Euc[n_x], ℝ].flip (.inr ℝ Euc[n_x] Euc[n_x])
  rw [show (fun p : Euc[n_x] × Euc[n_x] ↦ fderiv ℝ (fderiv ℝ (fun ξ₂' ↦ G (p.1, ξ₂'))) p.2) =
      fun p ↦ R₁.comp ((fderiv ℝ (fderiv ℝ G) p).comp (.inr ℝ Euc[n_x] Euc[n_x])) by
    ext ⟨ξ₁, ξ₂⟩ : 1
    rw [show fderiv ℝ (fun ξ₂' ↦ G (ξ₁, ξ₂')) = fun y ↦ R₁ (fderiv ℝ G (ξ₁, y)) from funext
      fun y ↦ (((hG.of_le one_le_two).differentiable one_ne_zero (ξ₁, y)).hasFDerivAt.comp y
        ((hasFDerivAt_const ξ₁ y).prodMk (hasFDerivAt_id y))).fderiv]
    exact (R₁.hasFDerivAt.comp ξ₂ ((hG1.differentiable one_ne_zero (ξ₁, ξ₂)).hasFDerivAt.comp ξ₂
      ((hasFDerivAt_const ξ₁ ξ₂).prodMk (hasFDerivAt_id ξ₂)))).fderiv]
  exact continuous_const.clm_comp ((hG1.continuous_fderiv one_ne_zero).clm_comp continuous_const)

private lemma exists_ball_hessian_coercive_of_coercive_at {t T c_t : ℝ} (hT : 0 < T) (ht : T ≤ t)
    (hc_t : 0 < c_t) (c : Euc[n_x])
    (hcoerc : ∀ v : Euc[n_x], 2 * c_t * ‖v‖ ^ 2 ≤ hE[f, h, u, t, T, c, c] v v) :
    ∃ R > 0, ∀ ξ₁ ∈ closedBall c R, ∀ ξ₂ ∈ closedBall c R, ∀ v : Euc[n_x],
      c_t * ‖v‖ ^ 2 ≤ hE[f, h, u, t, T, ξ₁, ξ₂] v v := by
  let H : Euc[n_x] × Euc[n_x] → Euc[n_x] →L[ℝ] Euc[n_x] →L[ℝ] ℝ :=
    fun p ↦ hE[f, h, u, t, T, p.1, p.2]
  have hH : Continuous H := continuous_hessian_cumOutputError hf hh hu hflow (sub_nonneg.mpr ht)
    (sub_le_self t hT.le)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hH.continuousAt (x := (c, c))) c_t hc_t
  refine ⟨δ / 2, half_pos hδ, fun ξ₁ hξ₁ ξ₂ hξ₂ v ↦ ?_⟩
  have hdist : dist (ξ₁, ξ₂) (c, c) < δ :=
    (Prod.dist_eq ..).trans_lt ((max_le hξ₁ hξ₂).trans_lt (half_lt_self hδ))
  have hnorm_lt : ‖H (ξ₁, ξ₂) - H (c, c)‖ < c_t := by simpa only [dist_eq_norm] using hball hdist
  have hdiff_le : |(H (ξ₁, ξ₂) - H (c, c)) v v| ≤ c_t * ‖v‖ ^ 2 := by
    rw [← Real.norm_eq_abs]
    exact (((H (ξ₁, ξ₂) - H (c, c)) v).le_opNorm v).trans <|
      (mul_le_mul_of_nonneg_right ((H (ξ₁, ξ₂) - H (c, c)).le_opNorm v) (norm_nonneg v)).trans <|
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm_lt.le (norm_nonneg v))
          (norm_nonneg v)).trans_eq (by ring)
  have hsub_app : (H (ξ₁, ξ₂) - H (c, c)) v v = H (ξ₁, ξ₂) v v - H (c, c) v v := by
    simp only [sub_apply]
  rw [hsub_app] at hdiff_le; have h1 : 2 * c_t * ‖v‖ ^ 2 ≤ H (c, c) v v := hcoerc v
  have h2 : H (c, c) v v - H (ξ₁, ξ₂) v v ≤ c_t * ‖v‖ ^ 2 :=
    (neg_sub (H (ξ₁, ξ₂) v v) (H (c, c) v v) ▸ neg_le_abs _).trans hdiff_le
  change c_t * ‖v‖ ^ 2 ≤ H (ξ₁, ξ₂) v v; linarith

theorem isWeaklyPersistentWithFiniteSensitivityAt_of_hessian_pos [NeZero n_x] {x₀ : Euc[n_x]}
    (hpos : ∃ T > 0, ∀ t ≥ T, ∃ R > 0, ∀ ξ₁ ∈ rB[f, u, x₀, t, T, R],
      ∀ ξ₂ ∈ rB[f, u, x₀, t, T, R], ∀ v : Euc[n_x], v ≠ 0 → 0 < hE[f, h, u, t, T, ξ₁, ξ₂] v v) :
    IsWeaklyPersistentWithFiniteSensitivityAt f h u x₀ := by
  obtain ⟨T, hT, hpos_t⟩ := hpos; refine ⟨T, hT, fun t ht ↦ ?_⟩
  obtain ⟨R, hR, hball⟩ := hpos_t t ht
  have ⟨hs₁, hs₁₂⟩ : 0 ≤ t - T ∧ t - T ≤ t := ⟨sub_nonneg.mpr ht, sub_le_self t hT.le⟩
  let c := refTraj f u x₀ (t - T); let B := closedBall c R
  have hB_ne : B.Nonempty := ⟨c, mem_closedBall_self hR.le⟩
  obtain ⟨μ_t, hμ_pos, hcoerc⟩ := exists_coercive_on_compact
    ((isCompact_closedBall c R).prod (isCompact_closedBall c R)) (hB_ne.prod hB_ne)
    (continuous_hessian_cumOutputError hf hh hu hflow hs₁ hs₁₂).continuousOn
    (fun p hp v hv ↦ hball p.1 hp.1 p.2 hp.2 v hv)
  refine ⟨R, hR, fun r ↦ (μ_t / 2) * r ^ 2, ?_, fun ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_⟩
  · rw [hasFiniteSensitivity_iff_exists_quadratic_le]
    exact ⟨(ODE.isClassK_pow (by decide)).const_mul (half_pos hμ_pos),
      1, one_pos, μ_t / 2, half_pos hμ_pos, fun _ _ ↦ le_rfl⟩
  · have hrem := Convex.quadratic_le_taylorRemainder_of_convex isOpen_univ
      (contDiff_two_cumOutputError_right hf hh hu hflow hs₁ hs₁₂ ξ₁).contDiffOn
      (convex_closedBall c R) (subset_univ B) (fun z hz v ↦ hcoerc (ξ₁, z) ⟨hξ₁, hz⟩ v) hξ₂ hξ₁
    rw [Convex.taylorRemainder_def, norm_sub_rev] at hrem
    simpa only [cumOutputError_self, fderiv_cumOutputError_self hs₁₂ ξ₁, zero_apply,
      sub_zero] using hrem
theorem isWeaklyPersistentAt_of_hessian_pos {x₀ : Euc[n_x]} (hpos : ∃ T > 0, ∀ t ≥ T, ∃ R > 0,
    ∀ ξ₁ ∈ rB[f, u, x₀, t, T, R], ∀ ξ₂ ∈ rB[f, u, x₀, t, T, R], ∀ v : Euc[n_x], v ≠ 0 →
      0 < hE[f, h, u, t, T, ξ₁, ξ₂] v v) : IsWeaklyPersistentAt f h u x₀ := by
  rcases Nat.eq_zero_or_pos n_x with rfl | hn
  · obtain ⟨T, hT, hpos_t⟩ := hpos; refine ⟨T, hT, fun t ht ↦ ?_⟩
    obtain ⟨R, hR, _⟩ := hpos_t t ht
    refine ⟨R, hR, fun r ↦ r ^ 2, ODE.isClassK_pow (by decide), fun ξ₁ _ ξ₂ _ ↦ ?_⟩
    rw [Subsingleton.elim ξ₁ ξ₂, sub_self, norm_zero]; simp
  · have : NeZero n_x := ⟨hn.ne'⟩
    exact (isWeaklyPersistentWithFiniteSensitivityAt_of_hessian_pos
      hf hh hu hflow hpos).isWeaklyPersistentAt
theorem exists_hessian_pos_of_isWeaklyPersistentWithFiniteSensitivityAt {x₀ : Euc[n_x]}
    (hfs : IsWeaklyPersistentWithFiniteSensitivityAt f h u x₀) :
    ∃ T > 0, ∀ t ≥ T, ∃ R > 0, ∀ ξ₁ ∈ rB[f, u, x₀, t, T, R], ∀ ξ₂ ∈ rB[f, u, x₀, t, T, R],
      ∀ v : Euc[n_x], v ≠ 0 → 0 < hE[f, h, u, t, T, ξ₁, ξ₂] v v := by
  obtain ⟨T, hT, hκ⟩ := hfs; refine ⟨T, hT, fun t ht ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n_x with rfl | hn
  · exact ⟨1, one_pos, fun _ _ _ _ v hv ↦ (hv (Subsingleton.elim v 0)).elim⟩
  · have : NeZero n_x := ⟨hn.ne'⟩; obtain ⟨R', hR', κ, hsens, hbound⟩ := hκ t ht
    obtain ⟨_, r_s, hr_s, c_t, hc_t, hquad⟩ :=
      hasFiniteSensitivity_iff_exists_quadratic_le.mp hsens
    let c := refTraj f u x₀ (t - T); let u_cost := fun ξ ↦ cErr[f, h, u, t - T, t, c, ξ]
    let ψ : Euc[n_x] → ℝ := fun ξ ↦ c_t * ‖ξ - c‖ ^ 2
    have hu_c2 : ContDiffAt ℝ 2 u_cost c := (contDiff_two_cumOutputError_right hf hh hu hflow
      (sub_nonneg.mpr ht) (sub_le_self t hT.le) c).contDiffAt
    have hψ_c2 : ContDiff ℝ 2 ψ := contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
    have hmin : IsLocalMin (fun ξ ↦ u_cost ξ - ψ ξ) c := by
      rw [IsLocalMin, IsMinFilter]; filter_upwards [ball_mem_nhds c (lt_min hR' hr_s)] with ξ hξ
      have hξ_R' : ξ ∈ closedBall c R' :=
        mem_closedBall.mpr ((mem_ball.mp hξ).le.trans (min_le_left _ _))
      have hξ_rs : ‖c - ξ‖ ∈ Icc 0 r_s := ⟨norm_nonneg _, (norm_sub_rev c ξ).trans_le
        ((dist_eq_norm ξ c).symm.trans_le ((mem_ball.mp hξ).le.trans (min_le_right _ _)))⟩
      have h1 := hquad ‖c - ξ‖ hξ_rs; have h2 := hbound c (mem_closedBall_self hR'.le) ξ hξ_R'
      rw [norm_sub_rev] at h1 h2; dsimp only [u_cost, ψ]
      rw [cumOutputError_self, sub_self, norm_zero, sq, zero_mul, mul_zero, sub_zero]; linarith
    have hcoerc_c : ∀ v : Euc[n_x], 2 * c_t * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ u_cost) c v v :=
      fun v ↦ by
        have hle := ContDiff.fderiv_two_le_of_isLocalMin hu_c2 hψ_c2.contDiffAt hmin v
        have hψ_d2 : fderiv ℝ (fderiv ℝ ψ) c v v = 2 * (c_t * ‖v‖ ^ 2) :=
          ContDiff.fderiv_two_eq_of_comp_line_quadratic (c₀ := 0) (c₁ := 0) (c₂ := c_t * ‖v‖ ^ 2)
            hψ_c2.contDiffAt <| Eventually.of_forall fun s ↦ by
              simp only [ψ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
              rw [mul_pow, sq_abs]; ring
        linarith
    obtain ⟨R, hR, hcoerc⟩ :=
      exists_ball_hessian_coercive_of_coercive_at hf hh hu hflow hT ht hc_t c hcoerc_c
    exact ⟨R, hR, fun ξ₁ hξ₁ ξ₂ hξ₂ v hv ↦
      (mul_pos hc_t (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le (hcoerc ξ₁ hξ₁ ξ₂ hξ₂ v)⟩
theorem isWeaklyPersistentWithFiniteSensitivityAt_iff_hessian_pos [NeZero n_x] (x₀ : Euc[n_x]) :
    IsWeaklyPersistentWithFiniteSensitivityAt f h u x₀ ↔ ∃ T > 0, ∀ t ≥ T, ∃ R > 0,
      ∀ ξ₁ ∈ rB[f, u, x₀, t, T, R], ∀ ξ₂ ∈ rB[f, u, x₀, t, T, R], ∀ v : Euc[n_x], v ≠ 0 →
        0 < hE[f, h, u, t, T, ξ₁, ξ₂] v v :=
  ⟨exists_hessian_pos_of_isWeaklyPersistentWithFiniteSensitivityAt hf hh hu hflow,
    isWeaklyPersistentWithFiniteSensitivityAt_of_hessian_pos hf hh hu hflow⟩
theorem obsGramian_pos_iff_exists_ball_hessian_pos {t T : ℝ} (hT : 0 < T) (ht : T ≤ t)
    (x₀ : Euc[n_x]) : (∀ v : Euc[n_x], v ≠ 0 → 0 < gQ[f, h, u, x₀, t, T, v]) ↔ ∃ R > 0,
      ∀ ξ₁ ∈ rB[f, u, x₀, t, T, R], ∀ ξ₂ ∈ rB[f, u, x₀, t, T, R], ∀ v : Euc[n_x], v ≠ 0 →
        0 < hE[f, h, u, t, T, ξ₁, ξ₂] v v := by
  let c := refTraj f u x₀ (t - T); constructor
  · intro hgram; rcases Nat.eq_zero_or_pos n_x with rfl | hn
    · exact ⟨1, one_pos, fun _ _ _ _ v hv ↦ (hv (Subsingleton.elim v 0)).elim⟩
    · have : NeZero n_x := ⟨hn.ne'⟩
      obtain ⟨μ, hμ, hcoerc_H⟩ := exists_coercive_on_compact (K := {(c, c)}) isCompact_singleton
        (singleton_nonempty _) (continuous_hessian_cumOutputError hf hh hu hflow
          (sub_nonneg.mpr ht) (sub_le_self t hT.le)).continuousOn fun p hp v hv ↦ by
          rw [mem_singleton_iff.mp hp, fderiv_two_cumOutputError_self hf hh hu hflow hT ht c v v]
          linarith [hgram v hv]
      obtain ⟨R, hR, hcoerc⟩ := exists_ball_hessian_coercive_of_coercive_at hf hh hu hflow hT ht
        (half_pos hμ) c fun v ↦ by linarith [hcoerc_H (c, c) (mem_singleton _) v]
      exact ⟨R, hR, fun ξ₁ hξ₁ ξ₂ hξ₂ v hv ↦
        (mul_pos (half_pos hμ) (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le
          (hcoerc ξ₁ hξ₁ ξ₂ hξ₂ v)⟩
  · rintro ⟨R, hR, hball⟩ v hv
    have hpos := hball c (mem_closedBall_self hR.le) c (mem_closedBall_self hR.le) v hv
    rw [fderiv_two_cumOutputError_self hf hh hu hflow hT ht c v v] at hpos; linarith
theorem exists_obsGramian_pos_iff_hessian_pos (x₀ : Euc[n_x]) :
    (∃ T > 0, ∀ t ≥ T, ∀ v : Euc[n_x], v ≠ 0 → 0 < gQ[f, h, u, x₀, t, T, v]) ↔
      ∃ T > 0, ∀ t ≥ T, ∃ R > 0, ∀ ξ₁ ∈ rB[f, u, x₀, t, T, R], ∀ ξ₂ ∈ rB[f, u, x₀, t, T, R],
        ∀ v : Euc[n_x], v ≠ 0 → 0 < hE[f, h, u, t, T, ξ₁, ξ₂] v v :=
  exists_congr fun _ ↦ and_congr_right fun hT ↦ forall_congr' fun _ ↦ imp_congr_right fun ht ↦
    obsGramian_pos_iff_exists_ball_hessian_pos hf hh hu hflow hT ht x₀
theorem isWeaklyPersistentWithFiniteSensitivityAt_of_obsGramian_pos [NeZero n_x] {x₀ : Euc[n_x]}
    (hgram : ∃ T > 0, ∀ t ≥ T, ∀ v : Euc[n_x], v ≠ 0 → 0 < gQ[f, h, u, x₀, t, T, v]) :
    IsWeaklyPersistentWithFiniteSensitivityAt f h u x₀ :=
  isWeaklyPersistentWithFiniteSensitivityAt_of_hessian_pos hf hh hu hflow
    ((exists_obsGramian_pos_iff_hessian_pos hf hh hu hflow x₀).mp hgram)
theorem isWeaklyPersistentAt_of_obsGramian_pos {x₀ : Euc[n_x]}
    (hgram : ∃ T > 0, ∀ t ≥ T, ∀ v : Euc[n_x], v ≠ 0 → 0 < gQ[f, h, u, x₀, t, T, v]) :
    IsWeaklyPersistentAt f h u x₀ :=
  isWeaklyPersistentAt_of_hessian_pos hf hh hu hflow
    ((exists_obsGramian_pos_iff_hessian_pos hf hh hu hflow x₀).mp hgram)
theorem exists_obsGramian_pos_of_isWeaklyPersistentWithFiniteSensitivityAt {x₀ : Euc[n_x]}
    (hfs : IsWeaklyPersistentWithFiniteSensitivityAt f h u x₀) :
    ∃ T > 0, ∀ t ≥ T, ∀ v : Euc[n_x], v ≠ 0 → 0 < gQ[f, h, u, x₀, t, T, v] :=
  (exists_obsGramian_pos_iff_hessian_pos hf hh hu hflow x₀).mpr
    (exists_hessian_pos_of_isWeaklyPersistentWithFiniteSensitivityAt hf hh hu hflow hfs)
theorem isWeaklyPersistentWithFiniteSensitivityAt_iff_exists_obsGramian_pos [NeZero n_x]
    (x₀ : Euc[n_x]) : IsWeaklyPersistentWithFiniteSensitivityAt f h u x₀ ↔
      ∃ T > 0, ∀ t ≥ T, ∀ v : Euc[n_x], v ≠ 0 → 0 < gQ[f, h, u, x₀, t, T, v] :=
  ⟨exists_obsGramian_pos_of_isWeaklyPersistentWithFiniteSensitivityAt hf hh hu hflow,
    isWeaklyPersistentWithFiniteSensitivityAt_of_obsGramian_pos hf hh hu hflow⟩
end SmoothTwo
end GramianAndWeakPersistence
end Papers.arxiv_2104_12328.MHE
