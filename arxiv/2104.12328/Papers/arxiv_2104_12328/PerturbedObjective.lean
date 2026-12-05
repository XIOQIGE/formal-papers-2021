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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2104_12328.ControlFlow
public import Papers.arxiv_2104_12328.Gramian
public import Papers.arxiv_2104_12328.Observability
public import Papers.arxiv_2104_12328.PicardOperators
public import Papers.arxiv_2104_12328.ProcessNoiseFlow

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Perturbed MHE Objective and Joint Fréchet Derivatives

Formalizes `\tilde{l}` on finite-window and global `Lp ∞` disturbance spaces (`arXiv:2104.12328`,
Section 4.4 and Appendix F) under standard Lean axioms: Banach `Lp ∞` quadratic decomposition,
joint `C^m` smoothness, partial-derivative integrals, and operator-norm and Hessian bounds.

## Source correspondence

- `ex_article.tex`, Section 4.4
  (`\label{pb:receding_perturbed_horizon_gen_state}`) and Appendix F
  (`\label{lem:xi_v_diff_l_perturbed}`).
- Formalization note (`(F.5)`–`(F.6)`): `D_v D_ξ \tilde{l}` and `D_w D_ξ \tilde{l}` carry a
  leading `-2` factor omitted in display (`fderiv_v_fderiv_perturbedCumError_xi_eq_integral`,
  `fderiv_w_fderiv_perturbedCumError_xi_eq_integral`,
  `fderiv_eta_fderiv_perturbedCumError_xi_sign_counterexample`).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace

namespace Papers.arxiv_2104_12328.MHE

local notation "Euc[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "μIcc[" a ", " b "]" => volume.restrict (Icc a b)
local notation "compL[" A ", " B ", " C "]" => ContinuousLinearMap.compL ℝ A B C
local notation "cFlow[" f ", " u ", " s ", " t₁ ", " ξ "]" => controlFlow f u s t₁ ξ
local notation "pTraj[" f ", " u ", " x₀ ", " w ", " s "]" => perturbedRefTraj f u x₀ w s
local notation "oS[" f ", " h ", " u ", " s ", " t₁ ", " ξ "]" => outputSens f h u s t₁ ξ
local notation "rT[" f ", " u ", " x₀ ", " t ", " T "]" => refTraj f u x₀ (t - T)
local notation "rB[" f ", " u ", " x₀ ", " t ", " T ", " R "]" => closedBall rT[f, u, x₀, t, T] R
local notation "WNS[" n_y ", " n_x ", " t ", " T "]" => WindowNoiseSpace n_y n_x t T
local notation "GNS[" n_y ", " n_x "]" => GlobalNoiseSpace n_y n_x
local notation "MN[" n_y ", " t ", " T "]" => MeasNoiseLp n_y (t - T) t
local notation "PN[" n_x ", " t "]" => ProcNoiseLp n_x t
local notation "oLp1[" f ", " h ", " u ", " t ", " T ", " hf ", " hh ", " hu ", " hp ", " hT ", "
    ht "]" => outputLp f h u (t - T) t hf hh hu (HasGlobalPerturbedFlow.hasGlobalControlFlow hp)
      (sub_nonneg.mpr ht) (sub_le_self t hT)
local notation "oLp2[" f ", " h ", " u ", " t ", " T ", " hf ", " hh ", " hu ", " hp ", " hT ", "
    ht "]" => outputLp f h u (t - T) t (ContDiff.of_le hf one_le_two) (ContDiff.continuous hh) hu
      (HasGlobalPerturbedFlow.hasGlobalControlFlow hp) (sub_nonneg.mpr ht) (sub_le_self t hT)
local notation "sqInt[" f ", " h ", " u ", " x₀ ", " t ", " T ", " ξ ", " v ", " w "]" =>
  ∫ s in (t - T)..t,
    ‖h (pTraj[f, u, x₀, w, s], u s) + v s - h (cFlow[f, u, s, t - T, ξ], u s)‖ ^ 2
section PerturbedObjectiveTheory
variable {n_x n_u n_y : ℕ} {f : Euc[n_x] × Euc[n_u] → Euc[n_x]}
  {h : Euc[n_x] × Euc[n_u] → Euc[n_y]} {u : ℝ → Euc[n_u]} {U : Set Euc[n_u]}
  {x₀ : Euc[n_x]} {t T : ℝ}
private lemma integral_congr_ae_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
    (hab : a ≤ b) {g₁ g₂ : ℝ → E} (h : g₁ =ᵐ[μIcc[a, b]] g₂) :
    ∫ s in a..b, g₁ s = ∫ s in a..b, g₂ s :=
  intervalIntegral.integral_congr_ae_restrict
    (ae_restrict_of_ae_restrict_of_subset (uIoc_of_le hab ▸ Ioc_subset_Icc_self) h)
/-- Perturbed moving-horizon cumulative output error on `WindowNoiseSpace n_y n_x t T`. -/
noncomputable def perturbedCumError (f : Euc[n_x] × Euc[n_u] → Euc[n_x])
    (h : Euc[n_x] × Euc[n_u] → Euc[n_y]) (u : ℝ → Euc[n_u]) (x₀ : Euc[n_x]) (t T : ℝ)
    (ξ : Euc[n_x]) (η : WNS[n_y, n_x, t, T]) : ℝ := sqInt[f, h, u, x₀, t, T, ξ, η.1, η.2]
theorem perturbedCumError_def (f : Euc[n_x] × Euc[n_u] → Euc[n_x])
    (h : Euc[n_x] × Euc[n_u] → Euc[n_y]) (u : ℝ → Euc[n_u]) (x₀ : Euc[n_x]) (t T : ℝ)
    (ξ : Euc[n_x]) (η : WNS[n_y, n_x, t, T]) :
    perturbedCumError f h u x₀ t T ξ η = sqInt[f, h, u, x₀, t, T, ξ, η.1, η.2] := by rfl
@[simp, grind =] theorem perturbedCumError_apply (f : Euc[n_x] × Euc[n_u] → Euc[n_x])
    (h : Euc[n_x] × Euc[n_u] → Euc[n_y]) (u : ℝ → Euc[n_u]) (x₀ : Euc[n_x]) (t T : ℝ)
    (ξ : Euc[n_x]) (η : WNS[n_y, n_x, t, T]) :
    perturbedCumError f h u x₀ t T ξ η = sqInt[f, h, u, x₀, t, T, ξ, η.1, η.2] := by rfl
/-- Perturbed moving-horizon cumulative output error on `GlobalNoiseSpace n_y n_x`. -/
noncomputable def globalPerturbedCumError (f : Euc[n_x] × Euc[n_u] → Euc[n_x])
    (h : Euc[n_x] × Euc[n_u] → Euc[n_y]) (u : ℝ → Euc[n_u]) (x₀ : Euc[n_x]) (t T : ℝ)
    (ξ : Euc[n_x]) (η : GNS[n_y, n_x]) : ℝ := sqInt[f, h, u, x₀, t, T, ξ, η.1, η.2]
theorem globalPerturbedCumError_def (f : Euc[n_x] × Euc[n_u] → Euc[n_x])
    (h : Euc[n_x] × Euc[n_u] → Euc[n_y]) (u : ℝ → Euc[n_u]) (x₀ : Euc[n_x]) (t T : ℝ)
    (ξ : Euc[n_x]) (η : GNS[n_y, n_x]) :
    globalPerturbedCumError f h u x₀ t T ξ η = sqInt[f, h, u, x₀, t, T, ξ, η.1, η.2] := by rfl
@[simp, grind =] theorem globalPerturbedCumError_apply (f : Euc[n_x] × Euc[n_u] → Euc[n_x])
    (h : Euc[n_x] × Euc[n_u] → Euc[n_y]) (u : ℝ → Euc[n_u]) (x₀ : Euc[n_x]) (t T : ℝ)
    (ξ : Euc[n_x]) (η : GNS[n_y, n_x]) :
    globalPerturbedCumError f h u x₀ t T ξ η = sqInt[f, h, u, x₀, t, T, ξ, η.1, η.2] := by rfl
local notation "pErr[" f ", " h ", " u ", " x₀ ", " t ", " T ", " ξ ", " η "]" =>
  perturbedCumError f h u x₀ t T ξ η
local notation "gErr[" f ", " h ", " u ", " x₀ ", " t ", " T ", " ξ ", " η "]" =>
  globalPerturbedCumError f h u x₀ t T ξ η
local notation "dPErr[" f ", " h ", " u ", " x₀ ", " t ", " T ", " ξ ", " η "]" =>
  fderiv ℝ (fun ξ' ↦ perturbedCumError f h u x₀ t T ξ' η) ξ
local notation "dGErr[" f ", " h ", " u ", " x₀ ", " t ", " T ", " ξ ", " η "]" =>
  fderiv ℝ (fun ξ' ↦ globalPerturbedCumError f h u x₀ t T ξ' η) ξ
local notation "hPErr[" f ", " h ", " u ", " x₀ ", " t ", " T ", " ξ ", " η "]" =>
  fderiv ℝ (fderiv ℝ (fun ξ' ↦ perturbedCumError f h u x₀ t T ξ' η)) ξ
local notation "hGErr[" f ", " h ", " u ", " x₀ ", " t ", " T ", " ξ ", " η "]" =>
  fderiv ℝ (fderiv ℝ (fun ξ' ↦ globalPerturbedCumError f h u x₀ t T ξ' η)) ξ
theorem perturbedCumError_nonneg (hT : 0 ≤ T) (ξ : Euc[n_x]) (η : WNS[n_y, n_x, t, T]) :
    0 ≤ pErr[f, h, u, x₀, t, T, ξ, η] :=
  intervalIntegral.integral_nonneg (sub_le_self t hT) fun _ _ ↦ sq_nonneg _
/-- Zero-noise reduction of `perturbedCumError` to `cumOutputError` centered at `x(t - T)`. -/
theorem perturbedCumError_zero (hf : ContDiff ℝ 1 f) (hu : IsPiecewiseContinuousInput u U)
    (hflow : HasGlobalControlFlow f u) (hT : 0 ≤ T) (ht : T ≤ t) (ξ : Euc[n_x]) :
    pErr[f, h, u, x₀, t, T, ξ, 0] = cumOutputError f h u (t - T) t rT[f, u, x₀, t, T] ξ := by
  rw [perturbedCumError_def, cumOutputError_def]
  refine integral_congr_ae_Icc (sub_le_self t hT) ?_
  filter_upwards [Lp.coeFn_zero Euc[n_y] ∞ μIcc[t - T, t], ae_restrict_mem measurableSet_Icc]
    with s hv hs
  have htraj : pTraj[f, u, x₀, (0 : PN[n_x, t]), s] = cFlow[f, u, s, t - T, rT[f, u, x₀, t, T]] :=
    by rw [perturbedRefTraj_congr_ae hf hu hs.2 (Lp.coeFn_zero Euc[n_x] ∞ μIcc[0, t]) x₀,
      perturbedRefTraj_zero, refTraj_eq_controlFlow hf hu hflow ht hs x₀]
  change ‖h (pTraj[f, u, x₀, (0 : PN[n_x, t]), s], u s) + (0 : MN[n_y, t, T]) s - _‖ ^ 2 = _
  rw [htraj, show (0 : MN[n_y, t, T]) s = 0 from hv, add_zero]
theorem globalPerturbedCumError_nonneg (hT : 0 ≤ T) (ξ : Euc[n_x]) (η : GNS[n_y, n_x]) :
    0 ≤ gErr[f, h, u, x₀, t, T, ξ, η] :=
  intervalIntegral.integral_nonneg (sub_le_self t hT) fun _ _ ↦ sq_nonneg _
/-- Restriction bridge identifying `globalPerturbedCumError` with `perturbedCumError` composed
with `restrictWindowNoiseCLM` for `0 ≤ T ≤ t`. -/
theorem globalPerturbedCumError_eq_perturbedCumError_restrict (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hT : 0 ≤ T) (ht : T ≤ t) (ξ : Euc[n_x])
    (η : GNS[n_y, n_x]) : gErr[f, h, u, x₀, t, T, ξ, η] =
      pErr[f, h, u, x₀, t, T, ξ, restrictWindowNoiseCLM n_y n_x ht η] := by
  rw [globalPerturbedCumError_def, perturbedCumError_def, restrictWindowNoiseCLM_apply]
  refine integral_congr_ae_Icc (sub_le_self t hT) ?_
  filter_upwards [restrictLpCLM_coeFn_ae (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr
    (sub_nonneg.mpr ht))) η.1, ae_restrict_mem measurableSet_Icc] with s hv hs
  rw [hv, perturbedRefTraj_restrictLpCLM hf hu (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0)
    (Icc_subset_Icc_right hs.2) x₀ η.2]
theorem globalPerturbedCumError_zero (hf : ContDiff ℝ 1 f) (hu : IsPiecewiseContinuousInput u U)
    (hflow : HasGlobalControlFlow f u) (hT : 0 ≤ T) (ht : T ≤ t) (ξ : Euc[n_x]) :
    gErr[f, h, u, x₀, t, T, ξ, 0] = cumOutputError f h u (t - T) t rT[f, u, x₀, t, T] ξ := by
  rw [globalPerturbedCumError_eq_perturbedCumError_restrict hf hu hT ht ξ 0, map_zero,
    perturbedCumError_zero hf hu hflow hT ht ξ]
private noncomputable def restrictContMapCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c d : ℝ} (hsub : Icc a b ⊆ Icc c d) : C(Icc c d, E) →L[ℝ] C(Icc a b, E) :=
  LinearMap.mkContinuous
    { toFun := fun γ ↦ γ.comp ⟨Set.inclusion hsub, continuous_inclusion hsub⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1 fun γ ↦ by
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg γ)]
      exact fun s ↦ ContinuousMap.norm_coe_le_norm γ ⟨s.1, hsub s.2⟩
/-- Bundled `Lp ∞` perturbed output trajectory `s ↦ h(x̃(s, w), u(s))` on `Icc (t - T) t`. -/
noncomputable def perturbedOutputLp (f : Euc[n_x] × Euc[n_u] → Euc[n_x])
    (h : Euc[n_x] × Euc[n_u] → Euc[n_y]) (u : ℝ → Euc[n_u]) (x₀ : Euc[n_x]) (t T : ℝ)
    (hf : ContDiff ℝ 1 f) (hh : Continuous h) (hu : IsPiecewiseContinuousInput u U)
    (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 ≤ T) (ht : T ≤ t) (w : PN[n_x, t]) :
    MN[n_y, t, T] :=
  nemLp hu (sub_nonneg.mpr ht) (sub_le_self t hT) hh (restrictContMapCLM Euc[n_x]
    (Icc_subset_Icc_left (sub_nonneg.mpr ht))
    (perturbedRefPath f u x₀ t hf hu hpflow (hT.trans ht) w))
local notation "pOLp[" f ", " h ", " u ", " x₀ ", " t ", " T ", " hf ", " hh ", " hu ", " hp ", "
    hT ", " ht "]" => perturbedOutputLp f h u x₀ t T hf hh hu hp hT ht
local notation "pRes[" f ", " h ", " u ", " x₀ ", " t ", " T ", " hf ", " hh ", " hu ", " hp ", "
    hT ", " ht ", " ξ ", " η "]" =>
  oLp1[f, h, u, t, T, hf, hh, hu, hp, hT, ht] ξ -
    pOLp[f, h, u, x₀, t, T, hf, hh, hu, hp, hT, ht] η.2 - η.1
theorem perturbedOutputLp_coeFn_ae (hf : ContDiff ℝ 1 f) (hh : Continuous h)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 ≤ T)
    (ht : T ≤ t) (w : PN[n_x, t]) :
    ⇑(pOLp[f, h, u, x₀, t, T, hf, hh, hu, hpflow, hT, ht] w) =ᵐ[μIcc[t - T, t]]
      fun s ↦ h (pTraj[f, u, x₀, w, s], u s) := by
  let γ := restrictContMapCLM Euc[n_x] (Icc_subset_Icc_left (sub_nonneg.mpr ht))
    (perturbedRefPath f u x₀ t hf hu hpflow (hT.trans ht) w)
  filter_upwards [nemLp_coeFn_ae hu (sub_nonneg.mpr ht) (sub_le_self t hT) hh γ,
    ae_restrict_mem measurableSet_Icc] with s hnem hs
  change (nemLp hu (sub_nonneg.mpr ht) (sub_le_self t hT) hh γ) s = _
  rw [hnem, IccExtend_of_mem (sub_le_self t hT) γ hs]; rfl
/-- `C^m` smoothness (`1 ≤ m`) of `w ↦ perturbedOutputLp ... w` on `ProcNoiseLp n_x t`. -/
theorem contDiff_perturbedOutputLp {m : ℕ} (hm : 1 ≤ m) (hf : ContDiff ℝ m f)
    (hh : ContDiff ℝ m h) (hu : IsPiecewiseContinuousInput u U)
    (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 ≤ T) (ht : T ≤ t) :
    ContDiff ℝ m pOLp[f, h, u, x₀, t, T, hf.of_le (by exact_mod_cast hm), hh.continuous, hu,
      hpflow, hT, ht] :=
  (contDiff_nemLp hu (sub_nonneg.mpr ht) (sub_le_self t hT) hh).comp
    ((restrictContMapCLM Euc[n_x] (Icc_subset_Icc_left (sub_nonneg.mpr ht))).contDiff.comp
      (contDiff_perturbedRefPath hm hf hu hpflow (hT.trans ht)))
/-- Almost-everywhere evaluation of the Fréchet derivative of `perturbedOutputLp` at `(w, Δw)`. -/
theorem fderiv_perturbedOutputLp_coeFn_ae (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 ≤ T)
    (ht : T ≤ t) (w Δw : PN[n_x, t]) :
    ⇑(fderiv ℝ pOLp[f, h, u, x₀, t, T, hf, hh.continuous, hu, hpflow, hT, ht] w Δw)
      =ᵐ[μIcc[t - T, t]] fun s ↦ outputJac h pTraj[f, u, x₀, w, s] (u s)
        (fderiv ℝ (fun w' : PN[n_x, t] ↦ pTraj[f, u, x₀, w', s]) w Δw) := by
  have ⟨hs₁, hs₁₂⟩ : 0 ≤ t - T ∧ t - T ≤ t := ⟨sub_nonneg.mpr ht, sub_le_self t hT⟩
  have hsub : Icc (t - T) t ⊆ Icc 0 t := Icc_subset_Icc_left hs₁
  let R := restrictContMapCLM Euc[n_x] hsub
  let Γ := perturbedRefPath f u x₀ t hf hu hpflow (hT.trans ht)
  have hΓ := (contDiff_perturbedRefPath (x₀ := x₀) le_rfl hf hu hpflow
    (hT.trans ht)).differentiable one_ne_zero w
  have hg₁_c : Continuous
      ((compL[Euc[n_x], Euc[n_x] × Euc[n_u], Euc[n_y]].flip (.inl ℝ Euc[n_x] _)) ∘ fderiv ℝ h) :=
    (compL[Euc[n_x], Euc[n_x] × Euc[n_u], Euc[n_y]].flip (.inl ℝ Euc[n_x] _)).continuous.comp
      (hh.continuous_fderiv one_ne_zero)
  let M := nemLp hu hs₁ hs₁₂ (contDiff_outputJac (m := 0) hh).continuous (R (Γ w))
  have hM_eq : nemLp hu hs₁ hs₁₂ hg₁_c (R (Γ w)) = M := Lp.ext <| by
    filter_upwards [nemLp_coeFn_ae hu hs₁ hs₁₂ hg₁_c (R (Γ w)),
      nemLp_coeFn_ae hu hs₁ hs₁₂ (contDiff_outputJac (m := 0) hh).continuous (R (Γ w))]
      with s h1 h2; rw [h1, h2, outputJac_def]; rfl
  rw [show fderiv ℝ pOLp[f, h, u, x₀, t, T, hf, hh.continuous, hu, hpflow, hT, ht] w =
      (evalPathCLM Euc[n_x] Euc[n_y] hs₁₂ M).comp (R.comp (fderiv ℝ Γ w)) by
        rw [← hM_eq]; exact ((hasFDerivAt_nemLp hu hs₁ hs₁₂ hh (R (Γ w))).comp w
          (R.hasFDerivAt.comp w hΓ.hasFDerivAt)).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [evalPathCLM_coeFn_ae hs₁₂ M (R (fderiv ℝ Γ w Δw)),
    nemLp_coeFn_ae hu hs₁ hs₁₂ (contDiff_outputJac (m := 0) hh).continuous (R (Γ w)),
    ae_restrict_mem measurableSet_Icc] with s hev hnem hs
  have hev_s : fderiv ℝ (fun w' : PN[n_x, t] ↦ pTraj[f, u, x₀, w', s]) w Δw =
      (fderiv ℝ Γ w Δw) ⟨s, hsub hs⟩ := congr_arg (· Δw)
    (((ContinuousMap.evalCLM ℝ (M := Euc[n_x]) (⟨s, hsub hs⟩ : Icc 0 t)).hasFDerivAt.comp w
      hΓ.hasFDerivAt).fderiv)
  rw [hev, hnem, IccExtend_of_mem hs₁₂ (R (Γ w)) hs,
    IccExtend_of_mem hs₁₂ (R (fderiv ℝ Γ w Δw)) hs, hev_s]; rfl
private lemma perturbedResidual_coeFn_ae (hf : ContDiff ℝ 1 f) (hh : Continuous h)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 ≤ T)
    (ht : T ≤ t) (ξ : Euc[n_x]) (η : WNS[n_y, n_x, t, T]) :
    ⇑pRes[f, h, u, x₀, t, T, hf, hh, hu, hpflow, hT, ht, ξ, η] =ᵐ[μIcc[t - T, t]]
      fun s ↦ h (cFlow[f, u, s, t - T, ξ], u s) - h (pTraj[f, u, x₀, η.2, s], u s) - η.1 s := by
  filter_upwards [Lp.coeFn_sub (oLp1[f, h, u, t, T, hf, hh, hu, hpflow, hT, ht] ξ -
      pOLp[f, h, u, x₀, t, T, hf, hh, hu, hpflow, hT, ht] η.2) η.1,
    Lp.coeFn_sub (oLp1[f, h, u, t, T, hf, hh, hu, hpflow, hT, ht] ξ)
      (pOLp[f, h, u, x₀, t, T, hf, hh, hu, hpflow, hT, ht] η.2),
    outputLp_coeFn_ae hf hh hu hpflow.hasGlobalControlFlow (sub_nonneg.mpr ht)
      (sub_le_self t hT) ξ,
    perturbedOutputLp_coeFn_ae (x₀ := x₀) hf hh hu hpflow hT ht η.2] with s hsub1 hsub2 h1 h2
  rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, h1, h2]
/-- Banach `Lp ∞` quadratic-form decomposition of `perturbedCumError` via `lpInnerCLM`. -/
theorem perturbedCumError_eq_lpInnerCLM (hf : ContDiff ℝ 1 f) (hh : Continuous h)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 ≤ T)
    (ht : T ≤ t) (ξ : Euc[n_x]) (η : WNS[n_y, n_x, t, T]) :
    pErr[f, h, u, x₀, t, T, ξ, η] = lpInnerCLM Euc[n_y] (sub_le_self t hT)
      pRes[f, h, u, x₀, t, T, hf, hh, hu, hpflow, hT, ht, ξ, η]
      pRes[f, h, u, x₀, t, T, hf, hh, hu, hpflow, hT, ht, ξ, η] := by
  rw [lpInnerCLM_self_eq_integral_norm_sq, perturbedCumError_def]; symm
  refine integral_congr_ae_Icc (sub_le_self t hT) ?_
  filter_upwards [perturbedResidual_coeFn_ae (x₀ := x₀) hf hh hu hpflow hT ht ξ η] with s hs
  rw [hs, show h (cFlow[f, u, s, t - T, ξ], u s) - h (pTraj[f, u, x₀, η.2, s], u s) - η.1 s =
    -(h (pTraj[f, u, x₀, η.2, s], u s) + η.1 s - h (cFlow[f, u, s, t - T, ξ], u s)) by abel,
    norm_neg]
private lemma contDiff_partial_fderiv_fst {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {G : E₁ × E₂ → F} (hG : ContDiff ℝ (m + 1) G) :
    ContDiff ℝ m (fun p : E₁ × E₂ ↦ fderiv ℝ (fun x ↦ G (x, p.2)) p.1) := by
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  let R := compL[E₁, E₁ × E₂, F].flip (.inl ℝ E₁ E₂)
  rw [show (fun p : E₁ × E₂ ↦ fderiv ℝ (fun x ↦ G (x, p.2)) p.1) = fun p ↦ R (fderiv ℝ G p) from
    funext fun p ↦ (((hG1.differentiable one_ne_zero p).hasFDerivAt.comp p.1
      ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))).fderiv)]
  exact R.contDiff.comp (contDiff_succ_iff_fderiv.mp
    (by exact_mod_cast hG : ContDiff ℝ ((m : ℕ∞ω) + 1) G)).2.2
private lemma contDiff_partial_fderiv_two_fst {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {m : ℕ} {G : E₁ × E₂ → F} (hG : ContDiff ℝ (m + 2) G) :
    ContDiff ℝ m (fun p : E₁ × E₂ ↦ fderiv ℝ (fderiv ℝ (fun x ↦ G (x, p.2))) p.1) :=
  contDiff_partial_fderiv_fst (m := m) (contDiff_partial_fderiv_fst (m := m + 1) hG)
/-- Joint `C^m` smoothness (`1 ≤ m`) of `(ξ, η) ↦ perturbedCumError f h u x₀ t T ξ η`. -/
theorem contDiff_perturbedCumError {m : ℕ} (hm : 1 ≤ m) (hf : ContDiff ℝ m f)
    (hh : ContDiff ℝ m h) (hu : IsPiecewiseContinuousInput u U)
    (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 ≤ T) (ht : T ≤ t) :
    ContDiff ℝ m (fun p : Euc[n_x] × WNS[n_y, n_x, t, T] ↦
      pErr[f, h, u, x₀, t, T, p.1, p.2]) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast hm)
  have hOut := (contDiff_outputLp hm hf hh hu hpflow.hasGlobalControlFlow (sub_nonneg.mpr ht)
    (sub_le_self t hT)).comp (contDiff_fst (E := Euc[n_x]) (F := WNS[n_y, n_x, t, T]))
  have hPOut := (contDiff_perturbedOutputLp (x₀ := x₀) hm hf hh hu hpflow hT ht).comp
    (contDiff_snd.comp (contDiff_snd (E := Euc[n_x]) (F := WNS[n_y, n_x, t, T])))
  rw [show (fun p : Euc[n_x] × WNS[n_y, n_x, t, T] ↦ pErr[f, h, u, x₀, t, T, p.1, p.2]) =
    fun p ↦ lpInnerCLM Euc[n_y] (sub_le_self t hT)
      pRes[f, h, u, x₀, t, T, hf1, hh.continuous, hu, hpflow, hT, ht, p.1, p.2]
      pRes[f, h, u, x₀, t, T, hf1, hh.continuous, hu, hpflow, hT, ht, p.1, p.2] from
    funext fun p ↦ perturbedCumError_eq_lpInnerCLM hf1 hh.continuous hu hpflow hT ht p.1 p.2]
  exact contDiff_lpInner_self (sub_le_self t hT)
    ((hOut.sub hPOut).sub (contDiff_fst.comp contDiff_snd))
/-- Joint `C^m` smoothness (`1 ≤ m`) of `(ξ, η) ↦ globalPerturbedCumError f h u x₀ t T ξ η`. -/
theorem contDiff_globalPerturbedCumError {m : ℕ} (hm : 1 ≤ m) (hf : ContDiff ℝ m f)
    (hh : ContDiff ℝ m h) (hu : IsPiecewiseContinuousInput u U)
    (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 ≤ T) (ht : T ≤ t) :
    ContDiff ℝ m (fun p : Euc[n_x] × GNS[n_y, n_x] ↦ gErr[f, h, u, x₀, t, T, p.1, p.2]) := by
  rw [show (fun p : Euc[n_x] × GNS[n_y, n_x] ↦ gErr[f, h, u, x₀, t, T, p.1, p.2]) =
    (fun q : Euc[n_x] × WNS[n_y, n_x, t, T] ↦ pErr[f, h, u, x₀, t, T, q.1, q.2]) ∘
      fun p ↦ (p.1, restrictWindowNoiseCLM n_y n_x ht p.2) from funext fun p ↦
    globalPerturbedCumError_eq_perturbedCumError_restrict (hf.of_le (by exact_mod_cast hm)) hu
      hT ht p.1 p.2]
  exact (contDiff_perturbedCumError hm hf hh hu hpflow hT ht).comp
    (contDiff_fst.prodMk ((restrictWindowNoiseCLM n_y n_x ht).contDiff.comp contDiff_snd))
/-- `C^m` smoothness (`1 ≤ m`) of `ξ ↦ perturbedCumError f h u x₀ t T ξ η` for fixed `η`. -/
theorem contDiff_perturbedCumError_xi {m : ℕ} (hm : 1 ≤ m) (hf : ContDiff ℝ m f)
    (hh : ContDiff ℝ m h) (hu : IsPiecewiseContinuousInput u U)
    (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 ≤ T) (ht : T ≤ t) (η : WNS[n_y, n_x, t, T]) :
    ContDiff ℝ m (fun ξ ↦ pErr[f, h, u, x₀, t, T, ξ, η]) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast hm)
  rw [show (fun ξ ↦ pErr[f, h, u, x₀, t, T, ξ, η]) = fun ξ ↦
    lpInnerCLM Euc[n_y] (sub_le_self t hT)
      pRes[f, h, u, x₀, t, T, hf1, hh.continuous, hu, hpflow, hT, ht, ξ, η]
      pRes[f, h, u, x₀, t, T, hf1, hh.continuous, hu, hpflow, hT, ht, ξ, η] from
    funext fun ξ ↦ perturbedCumError_eq_lpInnerCLM hf1 hh.continuous hu hpflow hT ht ξ η]
  exact contDiff_lpInner_self (sub_le_self t hT) (((contDiff_outputLp hm hf hh hu
    hpflow.hasGlobalControlFlow (sub_nonneg.mpr ht) (sub_le_self t hT)).sub contDiff_const).sub
    contDiff_const)
section SmoothFDeriv2
variable (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h) (hu : IsPiecewiseContinuousInput u U)
  (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 ≤ T) (ht : T ≤ t)
include hf hh hu hpflow hT ht
/-- Joint `C^1` smoothness of `(ξ, η) ↦ D_ξ \tilde{l}(ξ, η)` under `C^2` regularity. -/
theorem contDiff_one_fderiv_perturbedCumError_xi :
    ContDiff ℝ 1 (fun p : Euc[n_x] × WNS[n_y, n_x, t, T] ↦ dPErr[f, h, u, x₀, t, T, p.1, p.2]) :=
  contDiff_partial_fderiv_fst (contDiff_perturbedCumError one_le_two hf hh hu hpflow hT ht)
/-- Joint continuity of `(ξ, η) ↦ D²_ξ \tilde{l}(ξ, η)` under `C^2` regularity. -/
theorem continuous_fderiv_two_perturbedCumError_xi :
    Continuous (fun p : Euc[n_x] × WNS[n_y, n_x, t, T] ↦ hPErr[f, h, u, x₀, t, T, p.1, p.2]) :=
  (contDiff_partial_fderiv_two_fst (m := 0)
    (contDiff_perturbedCumError one_le_two hf hh hu hpflow hT ht)).continuous
theorem contDiff_one_fderiv_globalPerturbedCumError_xi :
    ContDiff ℝ 1 (fun p : Euc[n_x] × GNS[n_y, n_x] ↦ dGErr[f, h, u, x₀, t, T, p.1, p.2]) :=
  contDiff_partial_fderiv_fst (contDiff_globalPerturbedCumError one_le_two hf hh hu hpflow hT ht)
end SmoothFDeriv2
section SmoothFDeriv3
variable (hf : ContDiff ℝ 3 f) (hh : ContDiff ℝ 3 h) (hu : IsPiecewiseContinuousInput u U)
  (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 ≤ T) (ht : T ≤ t)
include hf hh hu hpflow hT ht
/-- Joint `C^1` smoothness of `(ξ, η) ↦ D²_ξ \tilde{l}(ξ, η)` under `C^3` regularity. -/
theorem contDiff_one_fderiv_two_perturbedCumError_xi :
    ContDiff ℝ 1 (fun p : Euc[n_x] × WNS[n_y, n_x, t, T] ↦ hPErr[f, h, u, x₀, t, T, p.1, p.2]) :=
  contDiff_partial_fderiv_two_fst (contDiff_perturbedCumError (by norm_num) hf hh hu hpflow hT ht)
theorem contDiff_one_fderiv_two_globalPerturbedCumError_xi :
    ContDiff ℝ 1 (fun p : Euc[n_x] × GNS[n_y, n_x] ↦ hGErr[f, h, u, x₀, t, T, p.1, p.2]) :=
  contDiff_partial_fderiv_two_fst
    (contDiff_globalPerturbedCumError (by norm_num) hf hh hu hpflow hT ht)
end SmoothFDeriv3
private lemma fderiv_perturbedCumError_xi_clm (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 ≤ T)
    (ht : T ≤ t) (ξ : Euc[n_x]) (η : WNS[n_y, n_x, t, T]) :
    dPErr[f, h, u, x₀, t, T, ξ, η] = (2 : ℝ) • ((lpInnerCLM Euc[n_y] (sub_le_self t hT)
      pRes[f, h, u, x₀, t, T, hf, hh.continuous, hu, hpflow, hT, ht, ξ, η]).comp
      (fderiv ℝ oLp1[f, h, u, t, T, hf, hh.continuous, hu, hpflow, hT, ht] ξ)) := by
  let Out := oLp1[f, h, u, t, T, hf, hh.continuous, hu, hpflow, hT, ht]
  let POut := pOLp[f, h, u, x₀, t, T, hf, hh.continuous, hu, hpflow, hT, ht]
  have hφ_fd : HasFDerivAt (fun ξ' ↦ Out ξ' - POut η.2 - η.1) (fderiv ℝ Out ξ) ξ :=
    ((((contDiff_outputLp le_rfl hf hh hu hpflow.hasGlobalControlFlow (sub_nonneg.mpr ht)
      (sub_le_self t hT)).differentiable one_ne_zero ξ).hasFDerivAt.sub_const
      (POut η.2)).sub_const η.1)
  ext Δξ; simp_rw [perturbedCumError_eq_lpInnerCLM hf hh.continuous hu hpflow hT ht]
  rw [fderiv_lpInner_self (sub_le_self t hT) hφ_fd.differentiableAt Δξ, hφ_fd.fderiv]; rfl
/-- Explicit integral formula for `D_ξ \tilde{l}(ξ, η) Δξ`. -/
theorem fderiv_perturbedCumError_xi_eq_integral (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 ≤ T)
    (ht : T ≤ t) (ξ Δξ : Euc[n_x]) (η : WNS[n_y, n_x, t, T]) :
    dPErr[f, h, u, x₀, t, T, ξ, η] Δξ = 2 * ∫ s in (t - T)..t,
      ⟪h (cFlow[f, u, s, t - T, ξ], u s) - h (pTraj[f, u, x₀, η.2, s], u s) - η.1 s,
        oS[f, h, u, s, t - T, ξ] Δξ⟫_ℝ := by
  rw [fderiv_perturbedCumError_xi_clm hf hh hu hpflow hT ht ξ η]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, lpInnerCLM_apply]; congr 1
  exact integral_congr_ae_Icc (sub_le_self t hT)
    ((perturbedResidual_coeFn_ae (x₀ := x₀) hf hh.continuous hu hpflow hT ht ξ η).mp
      ((fderiv_outputLp_coeFn_ae hf hh hu hpflow.hasGlobalControlFlow (sub_nonneg.mpr ht)
        (sub_le_self t hT) ξ Δξ).mono fun s hsens hres ↦ by
          dsimp only at hres hsens ⊢; rw [hres, hsens]))
theorem fderiv_perturbedCumError_xi_ref_zero (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u) (hT : 0 ≤ T)
    (ht : T ≤ t) : dPErr[f, h, u, x₀, t, T, rT[f, u, x₀, t, T], 0] = 0 := by
  simp_rw [perturbedCumError_zero hf hu hflow hT ht]
  exact fderiv_cumOutputError_self (sub_le_self t hT) rT[f, u, x₀, t, T]
theorem fderiv_globalPerturbedCumError_xi_ref_zero (hf : ContDiff ℝ 1 f)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u) (hT : 0 ≤ T)
    (ht : T ≤ t) : dGErr[f, h, u, x₀, t, T, rT[f, u, x₀, t, T], 0] = 0 := by
  simp_rw [globalPerturbedCumError_zero hf hu hflow hT ht]
  exact fderiv_cumOutputError_self (sub_le_self t hT) rT[f, u, x₀, t, T]
private lemma fderiv_two_perturbedCumError_xi_eq_lpInner (hf : ContDiff ℝ 2 f)
    (hh : ContDiff ℝ 2 h) (hu : IsPiecewiseContinuousInput u U)
    (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 ≤ T) (ht : T ≤ t) (ξ Δξ Δ'ξ : Euc[n_x])
    (η : WNS[n_y, n_x, t, T]) : hPErr[f, h, u, x₀, t, T, ξ, η] Δξ Δ'ξ =
      2 * lpInnerCLM Euc[n_y] (sub_le_self t hT)
        (fderiv ℝ oLp2[f, h, u, t, T, hf, hh, hu, hpflow, hT, ht] ξ Δξ)
        (fderiv ℝ oLp2[f, h, u, t, T, hf, hh, hu, hpflow, hT, ht] ξ Δ'ξ) +
      2 * lpInnerCLM Euc[n_y] (sub_le_self t hT)
        pRes[f, h, u, x₀, t, T, hf.of_le one_le_two, hh.continuous, hu, hpflow, hT, ht, ξ, η]
        (fderiv ℝ (fderiv ℝ oLp2[f, h, u, t, T, hf, hh, hu, hpflow, hT, ht]) ξ Δξ Δ'ξ) := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  let Out := oLp1[f, h, u, t, T, hf1, hh.continuous, hu, hpflow, hT, ht]
  let POut := pOLp[f, h, u, x₀, t, T, hf1, hh.continuous, hu, hpflow, hT, ht]
  have hOut_c2 : ContDiff ℝ 2 Out := by
    exact_mod_cast contDiff_outputLp one_le_two hf hh hu hpflow.hasGlobalControlFlow
      (sub_nonneg.mpr ht) (sub_le_self t hT)
  have hOut_d1 := (hOut_c2.of_le one_le_two).differentiable one_ne_zero
  simp_rw [perturbedCumError_eq_lpInnerCLM hf1 hh.continuous hu hpflow hT ht]
  rw [fderiv_two_lpInner_self (sub_le_self t hT) ((hOut_c2.sub contDiff_const).sub contDiff_const)
    ξ Δξ Δ'ξ, show fderiv ℝ (fun ξ' ↦ Out ξ' - POut η.2 - η.1) = fderiv ℝ Out from
      funext fun z ↦ (((hOut_d1 z).hasFDerivAt.sub_const _).sub_const _).fderiv]
/-- Explicit integral formula for `D²_ξ \tilde{l}(ξ, η) Δξ Δ'ξ`. -/
theorem fderiv_two_perturbedCumError_xi_eq_integral (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 < T)
    (ht : T ≤ t) (ξ Δξ Δ'ξ : Euc[n_x]) (η : WNS[n_y, n_x, t, T]) :
    hPErr[f, h, u, x₀, t, T, ξ, η] Δξ Δ'ξ = 2 * ⟪obsGramian f h u t T ξ Δξ, Δ'ξ⟫_ℝ +
      2 * ∫ s in (t - T)..t, ⟪h (cFlow[f, u, s, t - T, ξ], u s) -
        h (pTraj[f, u, x₀, η.2, s], u s) - η.1 s,
        fderiv ℝ (fun ξ' ↦ oS[f, h, u, s, t - T, ξ']) ξ Δξ Δ'ξ⟫_ℝ := by
  have ⟨hs₁, hs₁₂⟩ : 0 ≤ t - T ∧ t - T ≤ t := ⟨sub_nonneg.mpr ht, sub_le_self t hT.le⟩
  have ⟨hf1, hh1⟩ : ContDiff ℝ 1 f ∧ ContDiff ℝ 1 h := ⟨hf.of_le one_le_two, hh.of_le one_le_two⟩
  have hflow := hpflow.hasGlobalControlFlow
  rw [fderiv_two_perturbedCumError_xi_eq_lpInner hf hh hu hpflow hT.le ht ξ Δξ Δ'ξ η,
    inner_obsGramian_eq_integral hf1 hh1 hu hflow hT ht ξ Δξ Δ'ξ]; congr 1
  · congr 1; rw [lpInnerCLM_apply]; exact integral_congr_ae_Icc hs₁₂
      ((fderiv_outputLp_coeFn_ae hf1 hh1 hu hflow hs₁ hs₁₂ ξ Δξ).mp
        ((fderiv_outputLp_coeFn_ae hf1 hh1 hu hflow hs₁ hs₁₂ ξ Δ'ξ).mono fun s h2 h1 ↦ by
          dsimp only at h1 h2 ⊢; rw [h1, h2]))
  · congr 1; rw [lpInnerCLM_apply]; exact integral_congr_ae_Icc hs₁₂
      ((perturbedResidual_coeFn_ae (x₀ := x₀) hf1 hh.continuous hu hpflow hT.le ht ξ η).mp
        ((fderiv_two_outputLp_coeFn_ae hf hh hu hflow hs₁ hs₁₂ ξ Δξ Δ'ξ).mono
          fun s hsens2 hres ↦ by dsimp only at hres hsens2 ⊢; rw [hres, hsens2]))
theorem fderiv_two_perturbedCumError_xi_ref_zero (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u) (hT : 0 < T)
    (ht : T ≤ t) (Δξ Δ'ξ : Euc[n_x]) : hPErr[f, h, u, x₀, t, T, rT[f, u, x₀, t, T], 0] Δξ Δ'ξ =
      2 * ⟪obsGramian f h u t T rT[f, u, x₀, t, T] Δξ, Δ'ξ⟫_ℝ := by
  simp_rw [perturbedCumError_zero (hf.of_le one_le_two) hu hflow hT.le ht]
  exact fderiv_two_cumOutputError_self hf hh hu hflow hT ht rT[f, u, x₀, t, T] Δξ Δ'ξ
theorem fderiv_two_globalPerturbedCumError_xi_ref_zero (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (hu : IsPiecewiseContinuousInput u U) (hflow : HasGlobalControlFlow f u) (hT : 0 < T)
    (ht : T ≤ t) (Δξ Δ'ξ : Euc[n_x]) : hGErr[f, h, u, x₀, t, T, rT[f, u, x₀, t, T], 0] Δξ Δ'ξ =
      2 * ⟪obsGramian f h u t T rT[f, u, x₀, t, T] Δξ, Δ'ξ⟫_ℝ := by
  simp_rw [globalPerturbedCumError_zero (hf.of_le one_le_two) hu hflow hT.le ht]
  exact fderiv_two_cumOutputError_self hf hh hu hflow hT ht rT[f, u, x₀, t, T] Δξ Δ'ξ
private lemma norm_sub_zero_le_of_fderiv_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {ν C : ℝ} (hν : 0 ≤ ν)
    (hg : Differentiable ℝ g) (hg0 : g 0 = 0) (hC : ∀ x : E, ‖x‖ ≤ ν → ‖fderiv ℝ g x‖ ≤ C)
    {x : E} (hx : ‖x‖ ≤ ν) : ‖g x‖ ≤ C * ‖x‖ := by
  have h0 : (0 : E) ∈ closedBall (0 : E) ν := mem_closedBall_zero_iff.mpr (by simpa using hν)
  simpa only [hg0, sub_zero] using Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ ↦ hg y)
    (fun y hy ↦ hC y (mem_closedBall_zero_iff.mp hy)) (convex_closedBall (0 : E) ν) h0
    (mem_closedBall_zero_iff.mpr hx)
section EtaDerivativesAndBounds
variable (hf : ContDiff ℝ 1 f) (hh : ContDiff ℝ 1 h) (hu : IsPiecewiseContinuousInput u U)
  (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 ≤ T) (ht : T ≤ t)
include hf hh hu hpflow hT ht
private lemma hasFDerivAt_fderiv_perturbedCumError_xi_eta (ξ : Euc[n_x])
    (η : WNS[n_y, n_x, t, T]) :
    HasFDerivAt (fun η' : WNS[n_y, n_x, t, T] ↦ dPErr[f, h, u, x₀, t, T, ξ, η'])
      (((-2 : ℝ) • ((compL[Euc[n_x], MN[n_y, t, T], ℝ].flip
        (fderiv ℝ oLp1[f, h, u, t, T, hf, hh.continuous, hu, hpflow, hT, ht] ξ)).comp
        (lpInnerCLM Euc[n_y] (sub_le_self t hT)))).comp
        (ContinuousLinearMap.fst ℝ MN[n_y, t, T] PN[n_x, t] +
          (fderiv ℝ pOLp[f, h, u, x₀, t, T, hf, hh.continuous, hu, hpflow, hT, ht] η.2).comp
            (ContinuousLinearMap.snd ℝ MN[n_y, t, T] PN[n_x, t]))) η := by
  let Out := oLp1[f, h, u, t, T, hf, hh.continuous, hu, hpflow, hT, ht]
  let POut := pOLp[f, h, u, x₀, t, T, hf, hh.continuous, hu, hpflow, hT, ht]
  let A : MN[n_y, t, T] →L[ℝ] (Euc[n_x] →L[ℝ] ℝ) := (2 : ℝ) • ((compL[Euc[n_x], MN[n_y, t, T],
    ℝ].flip (fderiv ℝ Out ξ)).comp (lpInnerCLM Euc[n_y] (sub_le_self t hT)))
  have hPOut_fd : HasFDerivAt POut (fderiv ℝ POut η.2) η.2 :=
    ((contDiff_perturbedOutputLp (x₀ := x₀) le_rfl hf hh hu hpflow hT ht).differentiable
      one_ne_zero η.2).hasFDerivAt
  have hres_fd : HasFDerivAt (fun η' : WNS[n_y, n_x, t, T] ↦ Out ξ - POut η'.2 - η'.1)
      (-((fderiv ℝ POut η.2).comp (.snd ℝ _ _)) - (.fst ℝ _ _)) η :=
    (((hasFDerivAt_const (Out ξ) η).fun_sub (hPOut_fd.comp η hasFDerivAt_snd)).fun_sub
      hasFDerivAt_fst).congr_fderiv (by simp only [zero_sub])
  refine ((A.hasFDerivAt.comp η hres_fd).congr_of_eventuallyEq (Eventually.of_forall fun η' ↦ by
    change dPErr[f, h, u, x₀, t, T, ξ, η'] = A (Out ξ - POut η'.2 - η'.1)
    rw [fderiv_perturbedCumError_xi_clm hf hh hu hpflow hT ht ξ η']; rfl)).congr_fderiv
    (ContinuousLinearMap.ext fun Δη ↦ ContinuousLinearMap.ext fun Δξ ↦ ?_)
  simp only [A, ContinuousLinearMap.comp_apply, smul_apply, add_apply, sub_apply, neg_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, map_neg, map_sub, map_add, smul_eq_mul]; ring
/-- Explicit integral formula for `D_η D_ξ \tilde{l}(ξ, η) Δη Δξ`. -/
theorem fderiv_eta_fderiv_perturbedCumError_xi_eq_integral (ξ Δξ : Euc[n_x])
    (η Δη : WNS[n_y, n_x, t, T]) :
    fderiv ℝ (fun η' ↦ dPErr[f, h, u, x₀, t, T, ξ, η']) η Δη Δξ =
      -2 * ∫ s in (t - T)..t, ⟪Δη.1 s + outputJac h pTraj[f, u, x₀, η.2, s] (u s)
        (fderiv ℝ (fun w' : PN[n_x, t] ↦ pTraj[f, u, x₀, w', s]) η.2 Δη.2),
        oS[f, h, u, s, t - T, ξ] Δξ⟫_ℝ := by
  let POut := pOLp[f, h, u, x₀, t, T, hf, hh.continuous, hu, hpflow, hT, ht]
  rw [(hasFDerivAt_fderiv_perturbedCumError_xi_eta (x₀ := x₀) hf hh hu hpflow hT ht ξ η).fderiv]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    smul_eq_mul, lpInnerCLM_apply]; congr 1
  exact integral_congr_ae_Icc (sub_le_self t hT) ((Lp.coeFn_add Δη.1 (fderiv ℝ POut η.2
    Δη.2)).mp ((fderiv_perturbedOutputLp_coeFn_ae (x₀ := x₀) hf hh hu hpflow hT ht η.2 Δη.2).mp
    ((fderiv_outputLp_coeFn_ae hf hh hu hpflow.hasGlobalControlFlow (sub_nonneg.mpr ht)
      (sub_le_self t hT) ξ Δξ).mono fun s hs hp hadd ↦ by
        dsimp only at hs hp hadd ⊢; rw [hadd, Pi.add_apply, hp, hs])))
/-- Explicit integral formula for `D_v D_ξ \tilde{l}(ξ, (v, w)) Δv Δξ` with leading minus sign. -/
theorem fderiv_v_fderiv_perturbedCumError_xi_eq_integral (ξ Δξ : Euc[n_x])
    (v Δv : MN[n_y, t, T]) (w : PN[n_x, t]) :
    fderiv ℝ (fun v' ↦ dPErr[f, h, u, x₀, t, T, ξ, (v', w)]) v Δv Δξ =
      -2 * ∫ s in (t - T)..t, ⟪Δv s, oS[f, h, u, s, t - T, ξ] Δξ⟫_ℝ := by
  have hη := hasFDerivAt_fderiv_perturbedCumError_xi_eta (x₀ := x₀) hf hh hu hpflow hT ht ξ (v, w)
  rw [show (fun v' ↦ dPErr[f, h, u, x₀, t, T, ξ, (v', w)]) =
    (fun η' ↦ dPErr[f, h, u, x₀, t, T, ξ, η']) ∘ fun x ↦ (id x, w) from rfl,
    (hη.comp v ((hasFDerivAt_id (𝕜 := ℝ) v).prodMk (hasFDerivAt_const (𝕜 := ℝ) w v))).fderiv,
    ContinuousLinearMap.comp_apply, ← hη.fderiv,
    show ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] PN[n_x, t])) Δv = (Δv, 0) from rfl,
    fderiv_eta_fderiv_perturbedCumError_xi_eq_integral hf hh hu hpflow hT ht ξ Δξ (v, w) (Δv, 0)]
  simp only [map_zero, add_zero]
/-- Explicit integral formula for `D_w D_ξ \tilde{l}(ξ, (v, w)) Δw Δξ` with leading minus sign. -/
theorem fderiv_w_fderiv_perturbedCumError_xi_eq_integral (ξ Δξ : Euc[n_x])
    (v : MN[n_y, t, T]) (w Δw : PN[n_x, t]) :
    fderiv ℝ (fun w' ↦ dPErr[f, h, u, x₀, t, T, ξ, (v, w')]) w Δw Δξ =
      -2 * ∫ s in (t - T)..t, ⟪outputJac h pTraj[f, u, x₀, w, s] (u s)
        (fderiv ℝ (fun w' : PN[n_x, t] ↦ pTraj[f, u, x₀, w', s]) w Δw),
        oS[f, h, u, s, t - T, ξ] Δξ⟫_ℝ := by
  have hη := hasFDerivAt_fderiv_perturbedCumError_xi_eta (x₀ := x₀) hf hh hu hpflow hT ht ξ (v, w)
  rw [show (fun w' ↦ dPErr[f, h, u, x₀, t, T, ξ, (v, w')]) =
    (fun η' ↦ dPErr[f, h, u, x₀, t, T, ξ, η']) ∘ Prod.mk v from rfl,
    (hη.comp w ((hasFDerivAt_const (𝕜 := ℝ) v w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w))).fderiv,
    ContinuousLinearMap.comp_apply, ← hη.fderiv,
    show ((0 : _ →L[ℝ] MN[n_y, t, T]).prod (ContinuousLinearMap.id ℝ _)) Δw = (0, Δw) from rfl,
    fderiv_eta_fderiv_perturbedCumError_xi_eq_integral hf hh hu hpflow hT ht ξ Δξ (v, w) (0, Δw)]
  congr 1; refine integral_congr_ae_Icc (sub_le_self t hT) ?_
  filter_upwards [Lp.coeFn_zero Euc[n_y] ∞ μIcc[t - T, t]] with s hz
  have hz0 : (0 : MN[n_y, t, T]) s = 0 := hz; simp only [hz0, zero_add]
private lemma norm_fderiv_outputLp_le {M_s : ℝ} (hMs : 0 ≤ M_s) (ξ : Euc[n_x])
    (hbound : ∀ s ∈ Icc (t - T) t, ‖oS[f, h, u, s, t - T, ξ]‖ ≤ M_s) :
    ‖fderiv ℝ oLp1[f, h, u, t, T, hf, hh.continuous, hu, hpflow, hT, ht] ξ‖ ≤ M_s :=
  ContinuousLinearMap.opNorm_le_bound _ hMs fun Δξ ↦ norm_lp_top_le_of_ae _ (mul_nonneg hMs
    (norm_nonneg Δξ)) <| by
      filter_upwards [fderiv_outputLp_coeFn_ae hf hh hu hpflow.hasGlobalControlFlow
        (sub_nonneg.mpr ht) (sub_le_self t hT) ξ Δξ, ae_restrict_mem measurableSet_Icc]
        with s hs hsm
      rw [hs]; exact ((oS[f, h, u, s, t - T, ξ]).le_opNorm Δξ).trans
        (mul_le_mul_of_nonneg_right (hbound s hsm) (norm_nonneg Δξ))
private lemma norm_fderiv_perturbedOutputLp_le {M_H M_w : ℝ} (hMH : 0 ≤ M_H) (hMw : 0 ≤ M_w)
    (w : PN[n_x, t]) (hH : ∀ s ∈ Icc (t - T) t, ‖outputJac h pTraj[f, u, x₀, w, s] (u s)‖ ≤ M_H)
    (hw : ∀ s ∈ Icc (t - T) t,
      ‖fderiv ℝ (fun w' : PN[n_x, t] ↦ pTraj[f, u, x₀, w', s]) w‖ ≤ M_w) :
    ‖fderiv ℝ pOLp[f, h, u, x₀, t, T, hf, hh.continuous, hu, hpflow, hT, ht] w‖ ≤ M_H * M_w :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hMH hMw) fun Δw ↦ norm_lp_top_le_of_ae _
    (mul_nonneg (mul_nonneg hMH hMw) (norm_nonneg Δw)) <| by
      filter_upwards [fderiv_perturbedOutputLp_coeFn_ae (x₀ := x₀) hf hh hu hpflow hT ht w Δw,
        ae_restrict_mem measurableSet_Icc] with s hs hsm
      rw [hs]; exact ((outputJac h pTraj[f, u, x₀, w, s] (u s)).le_opNorm _).trans <|
        (mul_le_mul (hH s hsm) (((fderiv ℝ (fun w' : PN[n_x, t] ↦ pTraj[f, u, x₀, w', s])
          w).le_opNorm Δw).trans (mul_le_mul_of_nonneg_right (hw s hsm) (norm_nonneg Δw)))
          (norm_nonneg _) hMH).trans_eq (mul_assoc M_H M_w ‖Δw‖).symm
/-- Quantitative operator-norm bound on `D_η D_ξ \tilde{l}(ξ, η)` over `WindowNoiseSpace`. -/
theorem norm_fderiv_eta_fderiv_perturbedCumError_xi_le {M_s M_H M_w : ℝ} (hMs : 0 ≤ M_s)
    (hMH : 0 ≤ M_H) (hMw : 0 ≤ M_w) (ξ : Euc[n_x]) (η : WNS[n_y, n_x, t, T])
    (hS : ∀ s ∈ Icc (t - T) t, ‖oS[f, h, u, s, t - T, ξ]‖ ≤ M_s)
    (hH : ∀ s ∈ Icc (t - T) t, ‖outputJac h pTraj[f, u, x₀, η.2, s] (u s)‖ ≤ M_H)
    (hw : ∀ s ∈ Icc (t - T) t,
      ‖fderiv ℝ (fun w' : PN[n_x, t] ↦ pTraj[f, u, x₀, w', s]) η.2‖ ≤ M_w) :
    ‖fderiv ℝ (fun η' ↦ dPErr[f, h, u, x₀, t, T, ξ, η']) η‖ ≤ 2 * T * M_s * (1 + M_H * M_w) := by
  let Out := oLp1[f, h, u, t, T, hf, hh.continuous, hu, hpflow, hT, ht]
  let POut := pOLp[f, h, u, x₀, t, T, hf, hh.continuous, hu, hpflow, hT, ht]
  rw [(hasFDerivAt_fderiv_perturbedCumError_xi_eta (x₀ := x₀) hf hh hu hpflow hT ht ξ η).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Δη ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun Δξ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, smul_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  have hsum : ‖Δη.1 + fderiv ℝ POut η.2 Δη.2‖ ≤ (1 + M_H * M_w) * ‖Δη‖ := by
    have h2 := ((fderiv ℝ POut η.2).le_opNorm Δη.2).trans <| mul_le_mul
      (norm_fderiv_perturbedOutputLp_le (x₀ := x₀) hf hh hu hpflow hT ht hMH hMw η.2 hH hw)
      (norm_snd_le Δη) (norm_nonneg _) (mul_nonneg hMH hMw)
    linarith [norm_add_le Δη.1 (fderiv ℝ POut η.2 Δη.2), norm_fst_le Δη]
  have hout := ((fderiv ℝ Out ξ).le_opNorm Δξ).trans (mul_le_mul_of_nonneg_right
    (norm_fderiv_outputLp_le hf hh hu hpflow hT ht hMs ξ hS) (norm_nonneg Δξ))
  have hpair := abs_lpInnerCLM_le (sub_le_self t hT) (Δη.1 + fderiv ℝ POut η.2 Δη.2)
    (fderiv ℝ Out ξ Δξ); rw [sub_sub_cancel] at hpair
  exact (mul_le_mul_of_nonneg_left (hpair.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsum hT)
    hout (norm_nonneg _) (by positivity))) zero_le_two).trans_eq (by ring)
/-- Quantitative operator-norm bound on `D_η D_ξ \tilde{l}(ξ, η)` over `GlobalNoiseSpace`. -/
theorem norm_fderiv_eta_fderiv_globalPerturbedCumError_xi_le {M_s M_H M_w : ℝ} (hMs : 0 ≤ M_s)
    (hMH : 0 ≤ M_H) (hMw : 0 ≤ M_w) (ξ : Euc[n_x]) (η : GNS[n_y, n_x])
    (hS : ∀ s ∈ Icc (t - T) t, ‖oS[f, h, u, s, t - T, ξ]‖ ≤ M_s)
    (hH : ∀ s ∈ Icc (t - T) t, ‖outputJac h pTraj[f, u, x₀, η.2, s] (u s)‖ ≤ M_H)
    (hw : ∀ s ∈ Icc (t - T) t, ‖fderiv ℝ (fun w' : PN[n_x, t] ↦ pTraj[f, u, x₀, w', s])
      (restrictLpCLM Euc[n_x] Icc_subset_Ici_self η.2)‖ ≤ M_w) :
    ‖fderiv ℝ (fun η' ↦ dGErr[f, h, u, x₀, t, T, ξ, η']) η‖ ≤ 2 * T * M_s * (1 + M_H * M_w) := by
  let R := restrictWindowNoiseCLM n_y n_x ht
  have hfd := hasFDerivAt_fderiv_perturbedCumError_xi_eta (x₀ := x₀) hf hh hu hpflow hT ht ξ (R η)
  rw [show (fun η' ↦ dGErr[f, h, u, x₀, t, T, ξ, η']) =
    (fun ηw ↦ dPErr[f, h, u, x₀, t, T, ξ, ηw]) ∘ R from funext fun η' ↦ by
      simp_rw [globalPerturbedCumError_eq_perturbedCumError_restrict hf hu hT ht _ η']; rfl,
    (hfd.comp η R.hasFDerivAt).fderiv, ← hfd.fderiv]
  refine ((ContinuousLinearMap.opNorm_comp_le _ R).trans (mul_le_mul
    (norm_fderiv_eta_fderiv_perturbedCumError_xi_le (x₀ := x₀) hf hh hu hpflow hT ht hMs hMH hMw
      ξ (R η) hS (fun s hs ↦ ?_) hw) (norm_restrictWindowNoiseCLM_le n_y n_x ht) (norm_nonneg R)
      (by positivity))).trans_eq (mul_one _)
  rw [restrictWindowNoiseCLM_apply, perturbedRefTraj_restrictLpCLM hf hu
    (Icc_subset_Ici_self : Icc (0 : ℝ) t ⊆ Ici 0) (Icc_subset_Icc_right hs.2) x₀ η.2]
  exact hH s hs
/-- Mean-value bound on `‖D_ξ \tilde{l}(x(t - T), η)‖` over `WindowNoiseSpace n_y n_x t T`. -/
theorem norm_fderiv_perturbedCumError_xi_ref_le {ν C : ℝ} (hν : 0 ≤ ν)
    (hC : ∀ η' : WNS[n_y, n_x, t, T], ‖η'‖ ≤ ν →
      ‖fderiv ℝ (fun η'' ↦ dPErr[f, h, u, x₀, t, T, rT[f, u, x₀, t, T], η'']) η'‖ ≤ C)
    {η : WNS[n_y, n_x, t, T]} (hη : ‖η‖ ≤ ν) :
    ‖dPErr[f, h, u, x₀, t, T, rT[f, u, x₀, t, T], η]‖ ≤ C * ‖η‖ :=
  norm_sub_zero_le_of_fderiv_le hν (fun η' ↦ (hasFDerivAt_fderiv_perturbedCumError_xi_eta
    (x₀ := x₀) hf hh hu hpflow hT ht _ η').differentiableAt)
    (fderiv_perturbedCumError_xi_ref_zero hf hu hpflow.hasGlobalControlFlow hT ht) hC hη
/-- Mean-value bound on `‖D_ξ \tilde{l}(x(t - T), η)‖` over `GlobalNoiseSpace n_y n_x`. -/
theorem norm_fderiv_globalPerturbedCumError_xi_ref_le {ν C : ℝ} (hν : 0 ≤ ν)
    (hC : ∀ η' : GNS[n_y, n_x], ‖η'‖ ≤ ν →
      ‖fderiv ℝ (fun η'' ↦ dGErr[f, h, u, x₀, t, T, rT[f, u, x₀, t, T], η'']) η'‖ ≤ C)
    {η : GNS[n_y, n_x]} (hη : ‖η‖ ≤ ν) :
    ‖dGErr[f, h, u, x₀, t, T, rT[f, u, x₀, t, T], η]‖ ≤ C * ‖η‖ := by
  let R := restrictWindowNoiseCLM n_y n_x ht
  refine norm_sub_zero_le_of_fderiv_le hν (fun η' ↦ ?_)
    (fderiv_globalPerturbedCumError_xi_ref_zero hf hu hpflow.hasGlobalControlFlow hT ht) hC hη
  rw [show (fun η'' ↦ dGErr[f, h, u, x₀, t, T, rT[f, u, x₀, t, T], η'']) =
    (fun ηw ↦ dPErr[f, h, u, x₀, t, T, rT[f, u, x₀, t, T], ηw]) ∘ R from funext fun η'' ↦ by
      simp_rw [globalPerturbedCumError_eq_perturbedCumError_restrict hf hu hT ht _ η'']; rfl]
  exact ((hasFDerivAt_fderiv_perturbedCumError_xi_eta (x₀ := x₀) hf hh hu hpflow hT ht _
    (R η')).comp η' R.hasFDerivAt).differentiableAt
end EtaDerivativesAndBounds
private lemma abs_lpInnerCLM_bilinear_bound (hT : 0 ≤ T) {A B : Euc[n_x] →L[ℝ] MN[n_y, t, T]}
    {C D : Euc[n_x] →L[ℝ] Euc[n_x] →L[ℝ] MN[n_y, t, T]} {r : MN[n_y, t, T]} {a b c d e : ℝ}
    (ha : 0 ≤ a) (he : 0 ≤ e) (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ a) (hAB : ‖A - B‖ ≤ b)
    (hCD : ‖C - D‖ ≤ c) (hD : ‖D‖ ≤ d) (hr : ‖r‖ ≤ e) (v₁ v₂ : Euc[n_x]) :
    ‖(2 * lpInnerCLM Euc[n_y] (sub_le_self t hT) (A v₁) (A v₂) + 2 * lpInnerCLM Euc[n_y]
      (sub_le_self t hT) r (C v₁ v₂)) - 2 * lpInnerCLM Euc[n_y] (sub_le_self t hT) (B v₁)
        (B v₂)‖ ≤ (2 * T * (2 * a * b + c * e + d * ‖r‖)) * ‖v₁‖ * ‖v₂‖ := by
  let I := lpInnerCLM Euc[n_y] (sub_le_self t hT)
  have hI : ∀ x y, |I x y| ≤ T * ‖x‖ * ‖y‖ := fun x y ↦ by
    simpa only [I, sub_sub_cancel] using abs_lpInnerCLM_le (sub_le_self t hT) x y
  have hb : ∀ {x : Euc[n_x]} (L : Euc[n_x] →L[ℝ] MN[n_y, t, T]) {m : ℝ}, ‖L‖ ≤ m →
      ‖L x‖ ≤ m * ‖x‖ := fun {x} L {_} hm ↦
    (L.le_opNorm x).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg x))
  have hbb : ∀ (Q : Euc[n_x] →L[ℝ] Euc[n_x] →L[ℝ] MN[n_y, t, T]) {m : ℝ}, ‖Q‖ ≤ m →
      ‖Q v₁ v₂‖ ≤ m * ‖v₁‖ * ‖v₂‖ := fun Q {_} hm ↦
    hb (Q v₁) ((Q.le_opNorm v₁).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg v₁)))
  have hb_nn : 0 ≤ b := (norm_nonneg _).trans hAB
  have ht1 := (hI ((A - B) v₁) (A v₂)).trans <| mul_le_mul (mul_le_mul_of_nonneg_left
    (hb _ hAB) hT) (hb _ hA) (norm_nonneg _) (by positivity)
  have ht2 := (hI (B v₁) ((A - B) v₂)).trans <| mul_le_mul (mul_le_mul_of_nonneg_left
    (hb _ hB) hT) (hb _ hAB) (norm_nonneg _) (by positivity)
  have ht3 := (hI r ((C - D) v₁ v₂)).trans <| mul_le_mul (mul_le_mul_of_nonneg_left
    hr hT) (hbb _ hCD) (norm_nonneg _) (by positivity)
  have ht4 := (hI r (D v₁ v₂)).trans <| mul_le_mul (le_refl (T * ‖r‖)) (hbb _ hD)
    (norm_nonneg _) (by positivity)
  have h1 : I (A v₁) (A v₂) - I (B v₁) (B v₂) = I ((A - B) v₁) (A v₂) + I (B v₁) ((A - B) v₂) :=
    by rw [sub_apply, sub_apply, map_sub, map_sub, sub_apply]; ring
  have h2 : I r (C v₁ v₂) = I r ((C - D) v₁ v₂) + I r (D v₁ v₂) := by
    rw [sub_apply, sub_apply, (I r).map_sub]; ring
  rw [Real.norm_eq_abs, show (2 * I (A v₁) (A v₂) + 2 * I r (C v₁ v₂)) - 2 * I (B v₁) (B v₂) =
    2 * ((I ((A - B) v₁) (A v₂) + I (B v₁) ((A - B) v₂)) + (I r ((C - D) v₁ v₂) +
      I r (D v₁ v₂))) by linarith, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  nlinarith [abs_add_le (I ((A - B) v₁) (A v₂) + I (B v₁) ((A - B) v₂)) (I r ((C - D) v₁ v₂) +
    I r (D v₁ v₂)), abs_add_le (I ((A - B) v₁) (A v₂)) (I (B v₁) ((A - B) v₂)),
    abs_add_le (I r ((C - D) v₁ v₂)) (I r (D v₁ v₂))]
section TubeOscillationBounds
variable {R ν M₁ M₂ M₃ M_H M_w : ℝ} (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
  (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 ≤ T)
  (ht : T ≤ t) (hR : 0 ≤ R) (hν : 0 ≤ ν) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
  (hMH : 0 ≤ M_H) (hMw : 0 ≤ M_w) (hD₁ : ∀ ξ' ∈ rB[f, u, x₀, t, T, R],
    ‖fderiv ℝ oLp2[f, h, u, t, T, hf, hh, hu, hpflow, hT, ht] ξ'‖ ≤ M₁)
  (hD₂_ref : ‖fderiv ℝ (fderiv ℝ oLp2[f, h, u, t, T, hf, hh, hu, hpflow, hT, ht])
    rT[f, u, x₀, t, T]‖ ≤ M₂)
  (hL₁ : ∀ ξ' ∈ rB[f, u, x₀, t, T, R], ‖fderiv ℝ oLp2[f, h, u, t, T, hf, hh, hu, hpflow, hT,
    ht] ξ' - fderiv ℝ oLp2[f, h, u, t, T, hf, hh, hu, hpflow, hT, ht] rT[f, u, x₀, t, T]‖ ≤
      M₂ * ‖ξ' - rT[f, u, x₀, t, T]‖)
  (hL₂ : ∀ ξ' ∈ rB[f, u, x₀, t, T, R], ‖fderiv ℝ (fderiv ℝ oLp2[f, h, u, t, T, hf, hh, hu, hpflow,
    hT, ht]) ξ' - fderiv ℝ (fderiv ℝ oLp2[f, h, u, t, T, hf, hh, hu, hpflow, hT, ht])
      rT[f, u, x₀, t, T]‖ ≤ M₃ * ‖ξ' - rT[f, u, x₀, t, T]‖)
  (hH : ∀ w' : PN[n_x, t], ‖w'‖ ≤ ν → ∀ s ∈ Icc (t - T) t, ‖outputJac h pTraj[f, u, x₀, w', s]
    (u s)‖ ≤ M_H)
  (hw : ∀ w' : PN[n_x, t], ‖w'‖ ≤ ν → ∀ s ∈ Icc (t - T) t,
    ‖fderiv ℝ (fun w'' : PN[n_x, t] ↦ pTraj[f, u, x₀, w'', s]) w'‖ ≤ M_w)
include hf hh hu hpflow hT ht hR hν hM₁ hM₂ hM₃ hMH hMw hD₁ hD₂_ref hL₁ hL₂ hH hw
/-- Direct oscillation bound on `‖D²_ξ \tilde{l}(ξ, η) - D²_ξ \tilde{l}(c, 0)‖` over
`WindowNoiseSpace` from tube norm and Lipschitz bounds on `outputLp`, `outputJac`, and
`D_w perturbedRefTraj`. -/
theorem norm_fderiv_two_perturbedCumError_sub_le_of_bounds {ξ : Euc[n_x]}
    (hξ : ξ ∈ rB[f, u, x₀, t, T, R]) {η : WNS[n_y, n_x, t, T]} (hη : ‖η‖ ≤ ν) :
    ‖hPErr[f, h, u, x₀, t, T, ξ, η] - hPErr[f, h, u, x₀, t, T, rT[f, u, x₀, t, T], 0]‖ ≤
      2 * T * (3 * M₁ * M₂ + M₃ * (M₁ * R + (1 + M_H * M_w) * ν)) *
        ‖ξ - rT[f, u, x₀, t, T]‖ + 2 * T * M₂ * (1 + M_H * M_w) * ‖η‖ := by
  have ⟨hs₁, hs₁₂⟩ : 0 ≤ t - T ∧ t - T ≤ t := ⟨sub_nonneg.mpr ht, sub_le_self t hT⟩
  have ⟨hf1, hh1⟩ : ContDiff ℝ 1 f ∧ ContDiff ℝ 1 h := ⟨hf.of_le one_le_two, hh.of_le one_le_two⟩
  have hflow := hpflow.hasGlobalControlFlow; let c := rT[f, u, x₀, t, T]
  let Out := oLp1[f, h, u, t, T, hf1, hh.continuous, hu, hpflow, hT, ht]
  let POut := pOLp[f, h, u, x₀, t, T, hf1, hh.continuous, hu, hpflow, hT, ht]
  have hPOut_0 : POut 0 = Out c := Lp.ext <| by
    filter_upwards [perturbedOutputLp_coeFn_ae (x₀ := x₀) hf1 hh.continuous hu hpflow hT ht 0,
      outputLp_coeFn_ae hf1 hh.continuous hu hflow hs₁ hs₁₂ c,
      ae_restrict_mem measurableSet_Icc] with s hp ho hs
    rw [hp, ho, perturbedRefTraj_congr_ae hf1 hu hs.2 (Lp.coeFn_zero Euc[n_x] ∞ μIcc[0, t]) x₀,
      perturbedRefTraj_zero, refTraj_eq_controlFlow hf1 hu hflow ht hs x₀]
  have hOut_d1 := (contDiff_outputLp le_rfl hf1 hh1 hu hflow hs₁ hs₁₂).differentiable one_ne_zero
  have hOut_diff := Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hOut_d1 z) hD₁
    (convex_closedBall c R) (mem_closedBall_self hR) hξ
  have hPOut_d := (contDiff_perturbedOutputLp (x₀ := x₀) le_rfl hf1 hh1 hu hpflow hT
    ht).differentiable one_ne_zero
  have hPOut_diff : ‖POut η.2 - POut 0‖ ≤ M_H * M_w * ‖η.2‖ := by
    refine norm_sub_zero_le_of_fderiv_le hν (g := fun w' ↦ POut w' - POut 0)
      (fun w' ↦ (hPOut_d w').sub_const (POut 0)) (sub_self _) (fun w' hw' ↦ ?_)
      ((norm_snd_le η).trans hη)
    rw [((hPOut_d w').hasFDerivAt.sub_const (POut 0)).fderiv]
    exact norm_fderiv_perturbedOutputLp_le (x₀ := x₀) hf1 hh1 hu hpflow hT ht hMH hMw w'
      (hH w' hw') (hw w' hw')
  have hres_le : ‖Out ξ - POut η.2 - η.1‖ ≤ M₁ * ‖ξ - c‖ + (1 + M_H * M_w) * ‖η‖ := by
    rw [show Out ξ - POut η.2 - η.1 = (Out ξ - Out c) - (POut η.2 - POut 0) - η.1 by
      rw [hPOut_0]; abel]
    have h3 := hPOut_diff.trans (mul_le_mul_of_nonneg_left (norm_snd_le η) (mul_nonneg hMH hMw))
    linarith [norm_sub_le ((Out ξ - Out c) - (POut η.2 - POut 0)) η.1,
      norm_sub_le (Out ξ - Out c) (POut η.2 - POut 0), norm_fst_le η]
  have hres_box := hres_le.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mem_closedBall_iff_norm.mp hξ) hM₁) (mul_le_mul_of_nonneg_left hη (by positivity)))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₁ ↦
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v₂ ↦ ?_
  rw [sub_apply, sub_apply, fderiv_two_perturbedCumError_xi_eq_lpInner hf hh hu hpflow hT ht ξ v₁
    v₂ η, fderiv_two_perturbedCumError_xi_eq_lpInner hf hh hu hpflow hT ht c v₁ v₂ 0,
    show Out c - POut (0 : WNS[n_y, n_x, t, T]).2 - (0 : WNS[n_y, n_x, t, T]).1 = 0 by
      change Out c - POut 0 - 0 = 0; rw [hPOut_0, sub_self, sub_zero],
    map_zero, zero_apply, mul_zero, add_zero]
  refine (abs_lpInnerCLM_bilinear_bound hT hM₁ (by positivity) (hD₁ ξ hξ)
    (hD₁ c (mem_closedBall_self hR)) (hL₁ ξ hξ) (hL₂ ξ hξ) hD₂_ref hres_box v₁ v₂).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v₁)) (norm_nonneg v₂))
  linarith [mul_le_mul_of_nonneg_left hres_le (mul_nonneg (mul_nonneg zero_le_two hT) hM₂)]
theorem norm_fderiv_two_globalPerturbedCumError_sub_le_of_bounds {ξ : Euc[n_x]}
    (hξ : ξ ∈ rB[f, u, x₀, t, T, R]) {η : GNS[n_y, n_x]} (hη : ‖η‖ ≤ ν) :
    ‖hGErr[f, h, u, x₀, t, T, ξ, η] - hGErr[f, h, u, x₀, t, T, rT[f, u, x₀, t, T], 0]‖ ≤
      2 * T * (3 * M₁ * M₂ + M₃ * (M₁ * R + (1 + M_H * M_w) * ν)) *
        ‖ξ - rT[f, u, x₀, t, T]‖ + 2 * T * M₂ * (1 + M_H * M_w) * ‖η‖ := by
  have hRη_le := norm_restrictWindowNoiseCLM_apply_le n_y n_x ht η
  simp_rw [globalPerturbedCumError_eq_perturbedCumError_restrict (hf.of_le one_le_two) hu hT ht _
    η, globalPerturbedCumError_eq_perturbedCumError_restrict (hf.of_le one_le_two) hu hT ht _ 0,
    map_zero]
  exact (norm_fderiv_two_perturbedCumError_sub_le_of_bounds (x₀ := x₀) hf hh hu hpflow hT ht hR hν
    hM₁ hM₂ hM₃ hMH hMw hD₁ hD₂_ref hL₁ hL₂ hH hw hξ (hRη_le.trans hη)).trans <|
      add_le_add_right (mul_le_mul_of_nonneg_left hRη_le (by positivity)) _
end TubeOscillationBounds
private lemma norm_prod_sub_zero_le_of_fderiv_le {E₁ E₂ F : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {H : E₁ × E₂ → F} {R ν a₁ : ℝ} (hR : 0 ≤ R) (hν : 0 ≤ ν) (c : E₁)
    (hH : Differentiable ℝ H) (ha₁ : ∀ x ∈ closedBall c R, ∀ y : E₂, ‖y‖ ≤ ν → ‖fderiv ℝ H
      (x, y)‖ ≤ a₁) {x : E₁} (hx : x ∈ closedBall c R) {y : E₂} (hy : ‖y‖ ≤ ν) :
    ‖H (x, y) - H (c, 0)‖ ≤ a₁ * max ‖x - c‖ ‖y‖ := by
  have h0 : (c, (0 : E₂)) ∈ closedBall c R ×ˢ closedBall (0 : E₂) ν :=
    ⟨mem_closedBall_self hR, mem_closedBall_zero_iff.mpr (by simpa using hν)⟩
  have hxy : (x, y) ∈ closedBall c R ×ˢ closedBall (0 : E₂) ν :=
    ⟨hx, mem_closedBall_zero_iff.mpr hy⟩
  simpa only [Prod.mk_sub_mk, sub_zero, Prod.norm_mk] using
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun (p : E₁ × E₂) _ ↦ hH p) (fun p hp ↦
      ha₁ p.1 (mem_prod.mp hp).1 p.2 (mem_closedBall_zero_iff.mp (mem_prod.mp hp).2))
      ((convex_closedBall c R).prod (convex_closedBall (0 : E₂) ν)) h0 hxy
section C3OscillationBounds
variable {R ν a₁ : ℝ} (hf : ContDiff ℝ 3 f) (hh : ContDiff ℝ 3 h)
  (hu : IsPiecewiseContinuousInput u U) (hpflow : HasGlobalPerturbedFlow f u) (hT : 0 ≤ T)
  (ht : T ≤ t) (hR : 0 ≤ R) (hν : 0 ≤ ν) (c : Euc[n_x])
include hf hh hu hpflow hT ht hR hν
/-- Quantitative `C^3` mean-value bound on `‖D²_ξ \tilde{l}(ξ, η) - D²_ξ \tilde{l}(c, 0)‖` over
`closedBall c R ×ˢ closedBall 0 ν` in `ℝ^{n_x} × WindowNoiseSpace n_y n_x t T`. -/
theorem norm_fderiv_two_perturbedCumError_sub_le
    (ha₁ : ∀ ξ' ∈ closedBall c R, ∀ η' : WNS[n_y, n_x, t, T], ‖η'‖ ≤ ν → ‖fderiv ℝ
      (fun p : Euc[n_x] × WNS[n_y, n_x, t, T] ↦ hPErr[f, h, u, x₀, t, T, p.1, p.2])
      (ξ', η')‖ ≤ a₁) {ξ : Euc[n_x]} (hξ : ξ ∈ closedBall c R) {η : WNS[n_y, n_x, t, T]}
    (hη : ‖η‖ ≤ ν) :
    ‖hPErr[f, h, u, x₀, t, T, ξ, η] - hPErr[f, h, u, x₀, t, T, c, 0]‖ ≤ a₁ * max ‖ξ - c‖ ‖η‖ :=
  norm_prod_sub_zero_le_of_fderiv_le hR hν c ((contDiff_one_fderiv_two_perturbedCumError_xi hf hh
    hu hpflow hT ht).differentiable one_ne_zero) ha₁ hξ hη
theorem norm_fderiv_two_globalPerturbedCumError_sub_le
    (ha₁ : ∀ ξ' ∈ closedBall c R, ∀ η' : GNS[n_y, n_x], ‖η'‖ ≤ ν → ‖fderiv ℝ
      (fun p : Euc[n_x] × GNS[n_y, n_x] ↦ hGErr[f, h, u, x₀, t, T, p.1, p.2]) (ξ', η')‖ ≤ a₁)
    {ξ : Euc[n_x]} (hξ : ξ ∈ closedBall c R) {η : GNS[n_y, n_x]} (hη : ‖η‖ ≤ ν) :
    ‖hGErr[f, h, u, x₀, t, T, ξ, η] - hGErr[f, h, u, x₀, t, T, c, 0]‖ ≤ a₁ * max ‖ξ - c‖ ‖η‖ :=
  norm_prod_sub_zero_le_of_fderiv_le hR hν c ((contDiff_one_fderiv_two_globalPerturbedCumError_xi
    hf hh hu hpflow hT ht).differentiable one_ne_zero) ha₁ hξ hη
end C3OscillationBounds
/-- Formalization note (`lem:xi_v_diff_l_perturbed`, `(F.5)`–`(F.6)`): on `n_x = n_u = n_y = 1`,
`f = 0`, `h(x, u) = x`, `u = 0`, `x₀ = 0`, `T = 1`, `t = 1`, `ξ = 0`, `(v, w) = (0, 0)`, and
constant perturbations `Δv ≡ e₀`, `Δw ≡ e₀`, both `(F.5)` and `(F.6)` omit the leading minus sign:
`D_v D_ξ \tilde{l}(0, (0, 0)) Δv e₀ = -2 ≠ +2` and
`D_w D_ξ \tilde{l}(0, (0, 0)) Δw e₀ = -1 ≠ +1`. -/
theorem fderiv_eta_fderiv_perturbedCumError_xi_sign_counterexample :
    let e₀ : Euc[1] := EuclideanSpace.single 0 1
    let f : Euc[1] × Euc[1] → Euc[1] := 0
    let h : Euc[1] × Euc[1] → Euc[1] := Prod.fst
    let u : ℝ → Euc[1] := 0
    ∃ (Δv : MN[1, 1, 1]) (Δw : PN[1, 1]),
      ContDiff ℝ 3 f ∧ ContDiff ℝ 3 h ∧ IsPiecewiseContinuousInput u univ ∧
      HasGlobalPerturbedFlow f u ∧
      fderiv ℝ (fun v' ↦ dPErr[f, h, u, 0, 1, 1, 0, (v', (0 : PN[1, 1]))]) 0 Δv e₀ ≠
        2 * ∫ s in (1 - 1 : ℝ)..1, ⟪Δv s, oS[f, h, u, s, 1 - 1, 0] e₀⟫_ℝ ∧
      fderiv ℝ (fun w' ↦ dPErr[f, h, u, 0, 1, 1, 0, ((0 : MN[1, 1, 1]), w')]) 0 Δw e₀ ≠
        2 * ∫ s in (1 - 1 : ℝ)..1,
          ⟪outputJac h pTraj[f, u, 0, (0 : PN[1, 1]), s] (u s)
              (fderiv ℝ (fun w' : PN[1, 1] ↦ pTraj[f, u, 0, w', s]) 0 Δw),
            oS[f, h, u, s, 1 - 1, 0] e₀⟫_ℝ := by
  intro e₀ f h u
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hf : ContDiff ℝ 3 f := contDiff_const
  have hh : ContDiff ℝ 3 h := contDiff_fst
  have hu : IsPiecewiseContinuousInput u univ := isPiecewiseContinuousInput_const (mem_univ _)
  have hprimCont : ∀ {s₁ s₂ : ℝ} (hs₁₂ : s₁ ≤ s₂)
      (w : Lp Euc[1] ∞ (volume.restrict (Icc s₁ s₂))),
      ContinuousOn (fun s ↦ ∫ τ in s₁..s, w τ) (Icc s₁ s₂) := fun {s₁ s₂} hs₁₂ w ↦ by
    have hint : IntegrableOn w (uIcc s₁ s₂) volume := by
      rw [uIcc_of_le hs₁₂]; exact integrableOn_Icc_of_lp_top_subset Subset.rfl w
    have hc := intervalIntegral.continuousOn_primitive_interval hint
    rwa [uIcc_of_le hs₁₂] at hc
  have hpflow : HasGlobalPerturbedFlow f u := fun s₁ s₂ _ hs₁₂ ξ w ↦
    ⟨fun s ↦ ξ + ∫ τ in s₁..s, w τ, continuousOn_const.add (hprimCont hs₁₂ w),
      fun _ _ ↦ by simp [f]⟩
  have hmem_v : MemLp (fun _ : ℝ ↦ e₀) ∞ μIcc[1 - 1, 1] :=
    memLp_top_of_bound continuous_const.aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ he₀.le)
  have hmem_w : MemLp (fun _ : ℝ ↦ e₀) ∞ μIcc[0, 1] :=
    memLp_top_of_bound continuous_const.aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ he₀.le)
  let Δv : MN[1, 1, 1] := hmem_v.toLp (fun _ ↦ e₀)
  let Δw : PN[1, 1] := hmem_w.toLp (fun _ ↦ e₀)
  have hflow_id : ∀ s : ℝ, (fun ξ' : Euc[1] ↦ cFlow[f, u, s, 0, ξ']) = id := fun s ↦ by
    ext1 ξ'; rcases le_or_gt 0 s with hs | hs
    · exact controlFlow_eq_of_isControlSol (hf.of_le (by norm_num)) hu le_rfl
        ⟨continuousOn_const, fun _ _ ↦ by simp [f]⟩ s ⟨hs, le_rfl⟩
    · rw [controlFlow_def, dite_eq_right (fun hc ↦ (not_le_of_gt hs hc.2.1).elim)]; rfl
  have hsens_eq : ∀ s : ℝ, oS[f, h, u, s, 1 - 1, 0] e₀ = e₀ := fun s ↦ by
    rw [sub_self, outputSens_apply, outputJac_apply,
      show fderiv ℝ h (cFlow[f, u, s, 0, 0], u s) =
        (ContinuousLinearMap.fst ℝ Euc[1] Euc[1] : Euc[1] × Euc[1] →L[ℝ] Euc[1]) from
        (ContinuousLinearMap.fst ℝ Euc[1] Euc[1]).hasFDerivAt.fderiv,
      flowDeriv_def, hflow_id s, fderiv_id]; rfl
  have hptraj_eq : ∀ {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1),
      (fun w' : PN[1, 1] ↦ pTraj[f, u, 0, w', s]) =
        (ContinuousMap.evalCLM ℝ (⟨s, hs⟩ : Icc (0 : ℝ) 1)).comp
          (primCLM Euc[1] zero_le_one) := fun {s} hs ↦ by
    ext1 w'
    have hsol : IsPerturbedControlSol f u w' 0 1 0 (fun τ ↦ ∫ r in (0 : ℝ)..τ, w' r) :=
      ⟨hprimCont zero_le_one w', fun _ _ ↦ by simp [f]⟩
    rw [perturbedRefTraj_def, perturbedControlFlow_eq_of_isPerturbedControlSol
      (hf.of_le (by norm_num)) hu (integrableOn_lp_top w') le_rfl hsol s hs]; rfl
  refine ⟨Δv, Δw, hf, hh, hu, hpflow, ?_, ?_⟩
  · rw [fderiv_v_fderiv_perturbedCumError_xi_eq_integral (hf.of_le (by norm_num))
      (hh.of_le (by norm_num)) hu hpflow zero_le_one le_rfl 0 e₀ 0 Δv 0]
    have hIv : ∫ s in (1 - 1 : ℝ)..1, ⟪Δv s, oS[f, h, u, s, 1 - 1, 0] e₀⟫_ℝ = 1 := by
      have hae : (fun s ↦ ⟪Δv s, oS[f, h, u, s, 1 - 1, 0] e₀⟫_ℝ) =ᵐ[μIcc[1 - 1, 1]]
          fun _ ↦ (1 : ℝ) := by
        filter_upwards [hmem_v.coeFn_toLp] with s hv
        have hv' : Δv s = e₀ := hv
        rw [hv', hsens_eq s, real_inner_self_eq_norm_sq, he₀, one_pow]
      rw [integral_congr_ae_Icc (by norm_num) hae, intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    rw [hIv]; norm_num
  · rw [fderiv_w_fderiv_perturbedCumError_xi_eq_integral (hf.of_le (by norm_num))
      (hh.of_le (by norm_num)) hu hpflow zero_le_one le_rfl 0 e₀ 0 0 Δw]
    have hIw : ∫ s in (1 - 1 : ℝ)..1, ⟪outputJac h pTraj[f, u, 0, (0 : PN[1, 1]), s] (u s)
        (fderiv ℝ (fun w' : PN[1, 1] ↦ pTraj[f, u, 0, w', s]) 0 Δw),
          oS[f, h, u, s, 1 - 1, 0] e₀⟫_ℝ = 1 / 2 := by
      rw [sub_self]
      have hint : ∀ s ∈ Icc (0 : ℝ) 1, ⟪outputJac h pTraj[f, u, 0, (0 : PN[1, 1]), s] (u s)
          (fderiv ℝ (fun w' : PN[1, 1] ↦ pTraj[f, u, 0, w', s]) 0 Δw),
            oS[f, h, u, s, 0, 0] e₀⟫_ℝ = s := fun s hs ↦ by
        have hfd : fderiv ℝ (fun w' : PN[1, 1] ↦ pTraj[f, u, 0, w', s]) 0 Δw =
            ∫ r in (0 : ℝ)..s, Δw r := by
          rw [hptraj_eq hs,
            ((ContinuousMap.evalCLM ℝ (⟨s, hs⟩ : Icc (0 : ℝ) 1)).comp
              (primCLM Euc[1] zero_le_one)).hasFDerivAt.fderiv]; rfl
        have hΔw_int : ∫ r in (0 : ℝ)..s, Δw r = s • e₀ := by
          have hae_r : (fun r ↦ Δw r) =ᵐ[μIcc[0, s]] fun _ ↦ e₀ :=
            ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hmem_w.coeFn_toLp
          rw [integral_congr_ae_Icc hs.1 hae_r, intervalIntegral.integral_const, sub_zero]
        have hJ : outputJac h pTraj[f, u, 0, (0 : PN[1, 1]), s] (u s) (s • e₀) = s • e₀ := by
          rw [outputJac_apply, show fderiv ℝ h (pTraj[f, u, 0, (0 : PN[1, 1]), s], u s) =
            (ContinuousLinearMap.fst ℝ Euc[1] Euc[1] : Euc[1] × Euc[1] →L[ℝ] Euc[1]) from
            (ContinuousLinearMap.fst ℝ Euc[1] Euc[1]).hasFDerivAt.fderiv]; rfl
        rw [hfd, hΔw_int, hJ, show oS[f, h, u, s, 0, 0] e₀ = e₀ by simpa using hsens_eq s,
          real_inner_smul_left, real_inner_self_eq_norm_sq, he₀, one_pow, mul_one]
      rw [intervalIntegral.integral_congr fun s hs ↦ hint s (by
        rw [uIcc_of_le zero_le_one] at hs; exact hs),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ ↦ (s * s) / 2)
          (f' := fun s : ℝ ↦ s)
          (fun s _ ↦ (((hasDerivAt_id s).mul (hasDerivAt_id s)).div_const 2).congr_deriv
            (by simp only [id_eq]; ring))
          (continuous_id.intervalIntegrable 0 1)]
      norm_num
    rw [hIw]; norm_num
end PerturbedObjectiveTheory

end Papers.arxiv_2104_12328.MHE
