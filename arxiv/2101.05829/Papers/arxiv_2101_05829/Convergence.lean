module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radoslaw Pytlak, Damian Suski, "Numerical
   procedure for optimal control of hybrid systems with sliding modes, Part I",
   arXiv:2101.05829, https://arxiv.org/abs/2101.05829. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ButcherOrderExt
public import Papers.arxiv_2101_05829.AdjointConvergence
public import Papers.arxiv_2101_05829.DiscreteAdjoint
public import Papers.arxiv_2101_05829.ForwardConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of Discrete Reduced Gradients and Concrete Radau IIA Witness

Formalization of the discrete reduced-gradient convergence theorem from Section 5
(`sec_discrete_EqnsPI.tex`, lines 657–683) of Pytlak and Suski (`arXiv:2101.05829`), grounded in
the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **General discrete reduced-gradient convergence**: `discrete_reduced_gradient_convergence`,
   combining the quadrature-order `B(pTilde)` estimate on the coupled flow
   `H_grad`, `forward_state_and_stage_global_error`, and
   `discrete_adjoint_local_and_global_error` to obtain `O(h_k h_m^{pTilde_d})` local error and
   `O(h_m^{pTilde_d})` global error across non-uniform partitions.
2. **3-stage Radau IIA specialization**: `discrete_reduced_gradient_radauIIA3_convergence`
   yielding `O(h_k h_m^3)` local and `O(h_m^3)` global discrete reduced-gradient error.
3. **Concrete 2D double-integrator witness**: `radauIIA3_convergence_witness`, verifying joint
   non-vacuity of `forward_radauIIA3_global_error`, `discrete_adjoint_radauIIA3_global_error`,
   and `discrete_reduced_gradient_radauIIA3_convergence` on `EuclideanSpace ℝ (Fin 2)`.
-/

public section

open scoped InnerProductSpace ContinuousLinearMap NNReal Topology intervalIntegral

namespace Papers.arxiv_2101_05829

/-! ### 1. Discrete Reduced-Gradient Convergence -/

section ReducedGradientConvergence

private lemma grid_mono_and_sub_conv {K : ℕ} {t h : ℕ → ℝ} {t₀ t_f : ℝ}
    (ht0 : t 0 = t₀) (htK : t K = t_f)
    (hh_pos : ∀ k < K, 0 < h k) (ht_step : ∀ k < K, t (k + 1) = t k + h k) :
    (∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ K → t a ≤ t b) ∧
      (∀ k < K, Set.Icc (t k) (t (k + 1)) ⊆ Set.Icc t₀ t_f) := by
  have ht_mono : ∀ ⦃a b : ℕ⦄, a ≤ b → b ≤ K → t a ≤ t b := by
    intro a b hab hb
    induction b with
    | zero =>
      cases Nat.le_zero.mp hab
      exact le_rfl
    | succ r ihr =>
      rcases hab.eq_or_lt with rfl | hlt
      · exact le_rfl
      · rw [ht_step r (by omega)]
        linarith [ihr (by omega) (by omega), hh_pos r (by omega)]
  refine ⟨ht_mono, fun k hk τ hτ ↦ ?_⟩
  exact ⟨(ht0 ▸ ht_mono (Nat.zero_le k) hk.le).trans hτ.1,
    hτ.2.trans (htK ▸ ht_mono (Nat.succ_le_of_lt hk) le_rfl)⟩

private lemma sum_h_Ico_eq_sub {K k_lo k_hi : ℕ} {t h : ℕ → ℝ}
    (hkhi : k_hi ≤ K) (ht_step : ∀ k < K, t (k + 1) = t k + h k) (hle : k_lo ≤ k_hi) :
    (∑ k ∈ Finset.Ico k_lo k_hi, h k) = t k_hi - t k_lo := by
  have hsum : (∑ k ∈ Finset.Ico k_lo k_hi, h k) =
      ∑ k ∈ Finset.Ico k_lo k_hi, (t (k + 1) - t k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkK : k < K := lt_of_lt_of_le (Finset.mem_Ico.mp hk).2 hkhi
    rw [ht_step k hkK]
    ring
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.Ico k_lo (k_lo + n), (t (k + 1) - t k) =
      t (k_lo + n) - t k_lo := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right _ _), ihm]
      ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [hsum, htel]

/-- **Discrete reduced-gradient local and global error (`sec_discrete_EqnsPI.tex:657-682`)**:
under forward order `p` and stage order `q` (`1 ≤ q`), adjoint order `pBar` and stage order
`qBar` (`1 ≤ qBar`), quadrature order `pTilde` (`1 ≤ pTilde`), nodes in `[0, 1]`, nonzero
weights, and `ContDiff ℝ (max (max (max p q + 1) (max pBar qBar + 2)) (pTilde + 1))`
vector field `f`, there exist uniform constants `C_locGrad, C_grad ≥ 0` and `h₀ > 0`
(independent of `K`, `t`, `h`, `k_lo`, `k_hi`, `u_n`) such that across every partition
`0 < h k ≤ hm ≤ h₀`:
1. each step `k ∈ [k_lo, k_hi)` incurs local reduced-gradient error at most
   `C_locGrad * h k * hm ^ pTilde_d`, and
2. the control-interval discrete reduced gradient approximates the exact integral within
   `C_grad * hm ^ pTilde_d`,
where `pTilde_d = min pTilde (min (qBar + 1) (min (min pBar (min p (q + 1))) (min p (q + 1) + 1)))`.
-/
theorem discrete_reduced_gradient_convergence {s : ℕ} {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    (T : ButcherTableau s) {p q pBar qBar pTilde : ℕ}
    (hq : 1 ≤ q) (hqBar : 1 ≤ qBar) (hpTilde : 1 ≤ pTilde)
    (hord : T.IsOrder p) (hC : T.HasStageOrder q)
    (hordBar : T.adjointTableau.IsOrder pBar) (hCBar : T.adjointTableau.HasStageOrder qBar)
    (hBTilde : T.HasQuadratureOrder pTilde)
    (hnodes : ∀ i : Fin s, T.nodes i ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i : Fin s, T.weights i ≠ 0)
    {f : E → U → E}
    (hf_cd : ContDiff ℝ ((max (max (max p q + 1) (max pBar qBar + 2)) (pTilde + 1) : ℕ))
      (Function.uncurry f))
    {x₀ lam₀ : E} {u₀ : U} {R_x R_lam R_u L_x : ℝ} (hLx : 0 ≤ L_x)
    (hf_lip : ∀ w ∈ Metric.closedBall u₀ R_u, ∀ x y : E, ‖f x w - f y w‖ ≤ L_x * ‖x - y‖)
    {t₀ t_f : ℝ} (ht₀f : t₀ ≤ t_f) :
    ∃ C_locGrad ≥ 0, ∃ C_grad ≥ 0, ∃ h₀ > 0,
      ∀ {K k_lo k_hi : ℕ} (t h : ℕ → ℝ) (u : ℕ → U)
        (xGrid : ℕ → E) (xStages : ℕ → Fin s → E) (xExact lamExact : ℝ → E)
        (Λ R : ℕ → AugmentedVec s E) (u_n : U) (hm : ℝ),
        0 ≤ hm → hm ≤ h₀ →
        k_lo ≤ k_hi → k_hi ≤ K →
        t 0 = t₀ → t K = t_f →
        (∀ k < K, 0 < h k) → (∀ k < K, h k ≤ hm) → (∀ k < K, t (k + 1) = t k + h k) →
        (∀ k < K, u k ∈ Metric.closedBall u₀ R_u) →
        (∀ k ∈ Finset.Ico k_lo k_hi, u k = u_n) →
        (∀ τ ∈ Set.Icc t₀ t_f, xExact τ ∈ Metric.closedBall x₀ R_x) →
        (∀ τ ∈ Set.Icc t₀ t_f, lamExact τ ∈ Metric.closedBall lam₀ R_lam) →
        (∀ k < K, ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
          HasDerivWithinAt xExact (f (xExact τ) (u k)) (Set.Icc (t k) (t (k + 1))) τ) →
        (∀ k < K, ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
          HasDerivWithinAt lamExact
            (-(fderiv ℝ (fun x ↦ f x (u k)) (xExact τ)).adjoint (lamExact τ))
            (Set.Icc (t k) (t (k + 1))) τ) →
        xGrid 0 = xExact t₀ →
        (∀ k < K, T.IsStageSolution (fun x ↦ f x (u k)) (h k) (xGrid k) (xStages (k + 1))) →
        (∀ k < K, xGrid (k + 1) =
          T.stageOut (fun x ↦ f x (u k)) (h k) (xGrid k) (xStages (k + 1))) →
        (Λ K).1 = 0 → (Λ K).2 = lamExact t_f →
        (∀ k < K, IsDiscreteAdjointPair T
          (fun j ↦ fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) j))
          (h k) (Λ k) (R k) (Λ (k + 1))) →
        (∀ k ∈ Finset.Ico k_lo k_hi,
          ‖(∫ τ in t k..t (k + 1),
              (fderiv ℝ (fun w ↦ f (xExact τ) w) u_n).adjoint (lamExact τ)) -
            (-(discreteJacUAdj T
              (fun j ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) u_n) (h k) (R k)))‖ ≤
            C_locGrad * h k * hm ^ (min pTilde (min (qBar + 1)
              (min (min pBar (min p (q + 1))) (min p (q + 1) + 1))))) ∧
        ‖(∫ τ in t k_lo..t k_hi,
            (fderiv ℝ (fun w ↦ f (xExact τ) w) u_n).adjoint (lamExact τ)) -
          (∑ k ∈ Finset.Ico k_lo k_hi,
            -(discreteJacUAdj T
              (fun j ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) u_n) (h k) (R k)))‖ ≤
          C_grad * hm ^ (min pTilde (min (qBar + 1)
            (min (min pBar (min p (q + 1))) (min p (q + 1) + 1)))) := by
  have hf_fwd_cd : ContDiff ℝ (max p q + 1) (Function.uncurry f) :=
    hf_cd.of_le (by
      exact_mod_cast (le_max_left (max p q + 1) (max pBar qBar + 2)).trans
        (le_max_left _ (pTilde + 1)))
  have hf_adj_cd : ContDiff ℝ ((max (max p q + 1) (max pBar qBar + 2) : ℕ))
      (Function.uncurry f) :=
    hf_cd.of_le (by exact_mod_cast le_max_left _ (pTilde + 1))
  have hf_pt_cd : ContDiff ℝ (pTilde + 1) (Function.uncurry f) :=
    hf_cd.of_le (by exact_mod_cast le_max_right _ (pTilde + 1))
  obtain ⟨_, _, C_s, hCs_nn, h₀_fwd, hh₀_fwd, hfwd⟩ :=
    forward_state_and_stage_global_error T hq hord hC hnodes hf_fwd_cd hLx hf_lip ht₀f
  obtain ⟨_, _, _, _, C_stage, hCstage_nn, h₀_adj, hh₀_adj, hadj⟩ :=
    discrete_adjoint_local_and_global_error T hq hqBar hord hC hordBar hCBar hnodes hb
      hf_adj_cd hLx hf_lip ht₀f
  let v_fwd := forwardCutoffField x₀ u₀ R_x R_u f
  have hv_cd_1 : ContDiff ℝ 1 v_fwd := forwardCutoffField_contDiff x₀ u₀ R_x R_u
    (hf_pt_cd.of_le (by exact_mod_cast Nat.le_add_left 1 pTilde))
  obtain ⟨K_fwd, hv_lip⟩ :=
    hv_cd_1.lipschitzWith_of_hasCompactSupport
      (forwardCutoffField_hasCompactSupport x₀ u₀ R_x R_u f) one_ne_zero
  let v_adj := adjointCutoffField x₀ lam₀ u₀ R_x R_lam R_u f hv_lip
  let m : ℕ := pTilde - 1
  have hm_succ : m + 1 = pTilde := Nat.sub_add_cancel hpTilde
  have hf_m2 : ContDiff ℝ (m + 2) (Function.uncurry f) :=
    hf_pt_cd.of_le (by exact_mod_cast (by omega : m + 2 ≤ pTilde + 1))
  have hv_cd_pT : ContDiff ℝ pTilde v_fwd := by
    rw [← hm_succ]
    exact_mod_cast forwardCutoffField_contDiff x₀ u₀ R_x R_u
      (hf_pt_cd.of_le (by exact_mod_cast (by omega : m + 1 ≤ pTilde + 1)))
  have hv_adj_pT : ContDiff ℝ pTilde v_adj := by
    rw [← hm_succ]
    exact_mod_cast adjointCutoffField_contDiff x₀ lam₀ u₀ R_x R_lam R_u hv_lip hf_m2
  have hv_adj_1 : ContDiff ℝ 1 v_adj :=
    hv_adj_pT.of_le (by exact_mod_cast hpTilde)
  obtain ⟨K_adj, hg_lip⟩ :=
    hv_adj_1.lipschitzWith_of_hasCompactSupport
      (adjointCutoffField_hasCompactSupport x₀ lam₀ u₀ R_x R_lam R_u f hv_lip) one_ne_zero
  have hflow_fwd_cd :
      ContDiff ℝ pTilde (Function.uncurry (TauCeti.flowOfLipschitz v_fwd hv_lip)) := by
    have h1 : ContDiff ℝ (m + 1) v_fwd := by
      rw [← hm_succ] at hv_cd_pT
      exact_mod_cast hv_cd_pT
    have hcd := TauCeti.contDiff_flowOfLipschitz m v_fwd hv_lip (by exact_mod_cast h1)
    rw [← hm_succ]
    exact_mod_cast hcd
  have hflow_adj_cd :
      ContDiff ℝ pTilde (Function.uncurry (TauCeti.flowOfLipschitz v_adj hg_lip)) := by
    have h1 : ContDiff ℝ (m + 1) v_adj := by
      rw [← hm_succ] at hv_adj_pT
      exact_mod_cast hv_adj_pT
    have hcd := TauCeti.contDiff_flowOfLipschitz m v_adj hg_lip (by exact_mod_cast h1)
    rw [← hm_succ]
    exact_mod_cast hcd
  have hfu_cd_pT : ContDiff ℝ pTilde (fun p : E × U ↦ fderiv ℝ (fun w ↦ f p.1 w) p.2) :=
    contDiff_fderiv_u hf_pt_cd
  let H_grad : ℝ × (ℝ × E × E × U) → U := fun pt ↦
    (fderiv ℝ (fun w ↦
      f ((TauCeti.flowOfLipschitz v_fwd hv_lip (pt.1 + pt.2.1) (pt.2.2.1, pt.2.2.2.2)).1) w)
        pt.2.2.2.2).adjoint ((TauCeti.flowOfLipschitz v_adj hg_lip pt.1 pt.2).2.2.1)
  have hH_grad_cd : ContDiff ℝ pTilde H_grad := by
    have harg_fwd : ContDiff ℝ pTilde
        (fun pt : ℝ × (ℝ × E × E × U) ↦ (pt.1 + pt.2.1, (pt.2.2.1, pt.2.2.2.2))) :=
      (contDiff_fst.add (contDiff_fst.comp contDiff_snd)).prodMk
        ((contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).prodMk
          (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
    have hxt : ContDiff ℝ pTilde
        (fun pt : ℝ × (ℝ × E × E × U) ↦
          (TauCeti.flowOfLipschitz v_fwd hv_lip (pt.1 + pt.2.1) (pt.2.2.1, pt.2.2.2.2)).1) :=
      contDiff_fst.comp (hflow_fwd_cd.comp harg_fwd)
    have hwt : ContDiff ℝ pTilde (fun pt : ℝ × (ℝ × E × E × U) ↦ pt.2.2.2.2) :=
      contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hadj_op : ContDiff ℝ pTilde
        (fun pt : ℝ × (ℝ × E × E × U) ↦
          (fderiv ℝ (fun w ↦ f ((TauCeti.flowOfLipschitz v_fwd hv_lip
            (pt.1 + pt.2.1) (pt.2.2.1, pt.2.2.2.2)).1) w) pt.2.2.2.2).adjoint) :=
      (contDiff_adjoint_clm.of_le le_top).comp (hfu_cd_pT.comp (hxt.prodMk hwt))
    have hlamt : ContDiff ℝ pTilde
        (fun pt : ℝ × (ℝ × E × E × U) ↦
          (TauCeti.flowOfLipschitz v_adj hg_lip pt.1 pt.2).2.2.1) :=
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).comp
        (hflow_adj_cd.comp (contDiff_fst.prodMk contDiff_snd))
    exact hadj_op.clm_apply hlamt
  let S_lam_cpt : Set (ℝ × (ℝ × E × E × U)) :=
    (Set.Icc (-1 : ℝ) 0) ×ˢ ((Set.Icc (0 : ℝ) 1) ×ˢ
      ((Metric.closedBall x₀ R_x) ×ˢ ((Metric.closedBall lam₀ R_lam) ×ˢ
        (Metric.closedBall u₀ R_u))))
  have hS_lam_cpt : IsCompact S_lam_cpt :=
    isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_closedBall x₀ R_x).prod
      ((isCompact_closedBall lam₀ R_lam).prod (isCompact_closedBall u₀ R_u))))
  obtain ⟨M_grad, hM_grad_nn, hM_grad⟩ :=
    exists_bound_iteratedFDeriv_on_compact hH_grad_cd hS_lam_cpt
  have hfu_cd_1 : ContDiff ℝ 1 (fun p : E × U ↦ fderiv ℝ (fun w ↦ f p.1 w) p.2) :=
    hfu_cd_pT.of_le (by exact_mod_cast hpTilde)
  obtain ⟨M_fu, hM_fu_nn, L_fu, hL_fu_nn, hfu_bd, hfu_lip⟩ :=
    exists_bound_and_lipschitz_on_ball hfu_cd_1 x₀ u₀ (max R_x 0 + C_s) R_u
  let B_lam : ℝ := ‖lam₀‖ + max R_lam 0
  have hB_lam_nn : 0 ≤ B_lam := by positivity
  let h₀ : ℝ := min 1 (min h₀_fwd h₀_adj)
  have hh₀_pos : 0 < h₀ := lt_min zero_lt_one (lt_min hh₀_fwd hh₀_adj)
  let C_locGrad : ℝ :=
    (1 + T.weightNorm) * M_grad / (pTilde.factorial : ℝ) +
      T.weightNorm * (M_fu * C_stage + L_fu * C_s * B_lam)
  have hC_locGrad_nn : 0 ≤ C_locGrad := by
    have := T.weightNorm_nonneg
    positivity
  let C_grad : ℝ := C_locGrad * (t_f - t₀)
  have hC_grad_nn : 0 ≤ C_grad := mul_nonneg hC_locGrad_nn (sub_nonneg.mpr ht₀f)
  let pTilde_d : ℕ :=
    min pTilde (min (qBar + 1) (min (min pBar (min p (q + 1))) (min p (q + 1) + 1)))
  refine ⟨C_locGrad, hC_locGrad_nn, C_grad, hC_grad_nn, h₀, hh₀_pos,
    fun {K k_lo k_hi} t h u xGrid xStages xExact lamExact Λ R u_n hm hhm hhm_h₀
      hklo hkhi ht0 htK hh_pos hh_le ht_step hu_mem hu_const hx_mem hlam_mem hx_ode hlam_ode
      hx0 hxStages hxStep hΛK1 hΛK2 hAdjPair ↦ ?_⟩
  have hhm_one : hm ≤ 1 := hhm_h₀.trans (min_le_left _ _)
  have hhm_fwd : hm ≤ h₀_fwd := hhm_h₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhm_adj : hm ≤ h₀_adj := hhm_h₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hfwd_res := hfwd t h u xGrid xStages xExact hm hhm hhm_fwd ht0 htK hh_pos hh_le ht_step
    hu_mem hx_mem hx_ode hx0 hxStages hxStep
  have hadj_res := hadj t h u xGrid xStages xExact lamExact Λ R hm hhm hhm_adj ht0 htK hh_pos
    hh_le ht_step hu_mem hx_mem hlam_mem hx_ode hlam_ode hx0 hxStages hxStep hΛK1 hΛK2 hAdjPair
  have hzero_stage : ∀ k ≤ K, (Λ k).1 = 0 :=
    discreteAdjoint_stage_mul_eq_zero T _ h Λ R hAdjPair hΛK1
  obtain ⟨ht_mono, hsub_Icc⟩ := grid_mono_and_sub_conv ht0 htK hh_pos ht_step
  have hloc_step : ∀ k ∈ Finset.Ico k_lo k_hi,
      IntervalIntegrable
        (fun τ ↦ (fderiv ℝ (fun w ↦ f (xExact τ) w) u_n).adjoint (lamExact τ))
        MeasureTheory.volume (t k) (t (k + 1)) ∧
      ‖(∫ τ in t k..t (k + 1),
          (fderiv ℝ (fun w ↦ f (xExact τ) w) u_n).adjoint (lamExact τ)) -
        (-(discreteJacUAdj T
          (fun j ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) u_n) (h k) (R k)))‖ ≤
        C_locGrad * h k * hm ^ pTilde_d := by
    intro k hk
    have hk_mem := Finset.mem_Ico.mp hk
    have hkK : k < K := lt_of_lt_of_le hk_mem.2 hkhi
    have huk_eq : u k = u_n := hu_const k hk
    have hun_mem : u_n ∈ Metric.closedBall u₀ R_u := huk_eq ▸ hu_mem k hkK
    have hx_ode_k : ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
        HasDerivWithinAt xExact (f (xExact τ) u_n) (Set.Icc (t k) (t (k + 1))) τ := by
      simpa only [huk_eq] using hx_ode k hkK
    have hlam_ode_k : ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
        HasDerivWithinAt lamExact
          (-(fderiv ℝ (fun x ↦ f x u_n) (xExact τ)).adjoint (lamExact τ))
          (Set.Icc (t k) (t (k + 1))) τ := by
      simpa only [huk_eq] using hlam_ode k hkK
    let g_step : ℝ → U := fun τ ↦
      (fderiv ℝ (fun w ↦ f (xExact τ) w) u_n).adjoint (lamExact τ)
    have hflow_sub : ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
        g_step τ = H_grad (τ - t (k + 1), (h k, xExact (t k), lamExact (t (k + 1)), u_n)) :=
      fun τ hτ ↦ by
        have hx_fl :
            (TauCeti.flowOfLipschitz v_fwd hv_lip ((τ - t (k + 1)) + h k)
              (xExact (t k), u_n)).1 = xExact τ := by
          have hsub_t : τ - t k = (τ - t (k + 1)) + h k := by
            rw [ht_step k hkK]
            ring
          rw [← hsub_t]
          have hfl0 := flowOfLipschitz_forwardCutoffField_eq_exact hv_lip
            ⟨le_rfl, (ht_step k hkK ▸ le_of_lt (by linarith [hh_pos k hkK]))⟩ hτ
            (fun s hs ↦ Metric.closedBall_subset_closedBall
              (by linarith [le_max_left R_x 0]) (hx_mem s (hsub_Icc k hkK hs)))
            (Metric.closedBall_subset_closedBall (by linarith [le_max_left R_u 0]) hun_mem)
            hx_ode_k
          exact congrArg Prod.fst hfl0
        have hlam_fl :
            (TauCeti.flowOfLipschitz v_adj hg_lip (τ - t (k + 1))
              (h k, xExact (t k), lamExact (t (k + 1)), u_n)).2.2.1 = lamExact τ := by
          have hσ : τ - t (k + 1) ∈ Set.Icc (-h k) 0 := by
            rw [ht_step k hkK] at hτ ⊢
            exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
          have hfl1 := flowOfLipschitz_adjointCutoffField_eq_exact hv_lip hg_lip
            (hh_pos k hkK) ((hh_le k hkK).trans hhm_one) (ht_step k hkK) hun_mem
            (fun s hs ↦ hx_mem s (hsub_Icc k hkK hs)) hx_ode_k
            (fun s hs ↦ hlam_mem s (hsub_Icc k hkK hs)) hlam_ode_k hσ
          have hadd : t (k + 1) + (τ - t (k + 1)) = τ := by ring
          simpa only [hadd] using congrArg (fun q ↦ q.2.2.1) hfl1
        dsimp only [H_grad, g_step]
        rw [hx_fl, hlam_fl]
    have hM_sub : ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
        ‖iteratedFDeriv ℝ pTilde H_grad
          (τ - t (k + 1), (h k, xExact (t k), lamExact (t (k + 1)), u_n))‖ ≤ M_grad :=
      fun τ hτ ↦ by
        have htk_le : t k ≤ t (k + 1) := by rw [ht_step k hkK]; linarith [hh_pos k hkK]
        refine hM_grad _ ⟨⟨?_, ?_⟩, ⟨(hh_pos k hkK).le, (hh_le k hkK).trans hhm_one⟩,
          hx_mem _ (hsub_Icc k hkK ⟨le_rfl, htk_le⟩),
          hlam_mem _ (hsub_Icc k hkK ⟨htk_le, le_rfl⟩), hun_mem⟩
        · change -1 ≤ τ - t (k + 1)
          linarith [hτ.1, ht_step k hkK, (hh_le k hkK).trans hhm_one]
        · change τ - t (k + 1) ≤ 0
          linarith [hτ.2]
    have htk_lt : t k < t (k + 1) := by
      rw [ht_step k hkK]
      linarith [hh_pos k hkK]
    have hderiv_bd := norm_iteratedDerivWithin_eq_comp_flow_le hH_grad_cd htk_lt
      (t (k + 1)) (h k, xExact (t k), lamExact (t (k + 1)), u_n) hflow_sub hM_sub
    have hint : IntervalIntegrable g_step MeasureTheory.volume (t k) (t (k + 1)) :=
      (hderiv_bd.1.continuousOn).intervalIntegrable_of_Icc htk_lt.le
    refine ⟨hint, ?_⟩
    have hquad_step := T.norm_integral_sub_evalInterval_le_of_hasQuadratureOrder hpTilde hBTilde
      hnodes (t₀ := t k) (dt := h k) (B := M_grad) (hh_pos k hkK)
      (by simpa only [← ht_step k hkK] using hderiv_bd.1)
      (by simpa only [← ht_step k hkK] using hderiv_bd.2)
    rw [← ht_step k hkK] at hquad_step
    have hquad_le :
        ‖(∫ τ in t k..t (k + 1), g_step τ) -
            h k • ∑ i : Fin s, T.weights i • g_step (t k + h k * T.nodes i)‖ ≤
          (1 + T.weightNorm) * M_grad / (pTilde.factorial : ℝ) * h k * hm ^ pTilde := by
      refine hquad_step.trans ?_
      have hp_pow : h k ^ pTilde ≤ hm ^ pTilde :=
        pow_le_pow_left₀ (hh_pos k hkK).le (hh_le k hkK) pTilde
      have hwn := T.weightNorm_nonneg
      have hcoeff_nn : 0 ≤ (1 + T.weightNorm) * M_grad / (pTilde.factorial : ℝ) := by positivity
      calc (1 + T.weightNorm) * M_grad / (pTilde.factorial : ℝ) * h k ^ (pTilde + 1)
          = (1 + T.weightNorm) * M_grad / (pTilde.factorial : ℝ) * h k * h k ^ pTilde := by
              rw [pow_succ']; ring
        _ ≤ (1 + T.weightNorm) * M_grad / (pTilde.factorial : ℝ) * h k * hm ^ pTilde :=
              mul_le_mul_of_nonneg_left hp_pow (mul_nonneg hcoeff_nn (hh_pos k hkK).le)
    have hdiscr_eq :
        -(discreteJacUAdj T (fun j ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) u_n)
            (h k) (R k)) =
          h k • ∑ i : Fin s, T.weights i •
            (fderiv ℝ (fun w ↦ f (xStages (k + 1) i) w) u_n).adjoint
              (hagerStageAdj T (R k) (Λ (k + 1)).2 i) := by
      have hpair_k : IsDiscreteAdjointPair T
          (fun j ↦ fderiv ℝ (fun x ↦ f x u_n) (xStages (k + 1) j))
          (h k) (Λ k) (R k) (Λ (k + 1)) := by
        simpa only [huk_eq] using hAdjPair k hkK
      exact neg_discreteJacUAdj_eq_hager T hb
        (fun j ↦ fderiv ℝ (fun x ↦ f x u_n) (xStages (k + 1) j))
        (fun j ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) u_n)
        (h k) (Λ k) (R k) (Λ (k + 1)) (hzero_stage (k + 1) hkK) hpair_k
    have hnodes_mem : ∀ i : Fin s, t k + h k * T.nodes i ∈ Set.Icc (t k) (t (k + 1)) :=
      fun i ↦ by
        rw [ht_step k hkK]
        have hi := hnodes i
        exact ⟨by nlinarith [hi.1, hh_pos k hkK], by nlinarith [hi.2, hh_pos k hkK]⟩
    have hx_ex_mem : ∀ i : Fin s,
        xExact (t k + h k * T.nodes i) ∈ Metric.closedBall x₀ (max R_x 0 + C_s) := fun i ↦
      Metric.closedBall_subset_closedBall (by linarith [le_max_left R_x 0])
        (hx_mem _ (hsub_Icc k hkK (hnodes_mem i)))
    have hx_stg_mem : ∀ i : Fin s,
        xStages (k + 1) i ∈ Metric.closedBall x₀ (max R_x 0 + C_s) := fun i ↦ by
      have hpow : hm ^ (min p (q + 1)) ≤ 1 := pow_le_one₀ hhm hhm_one
      have h1 : ‖xStages (k + 1) i - xExact (t k + h k * T.nodes i)‖ ≤ C_s :=
        (hfwd_res.2 k hkK i).trans (mul_le_of_le_one_right hCs_nn hpow)
      have hx_ex := hx_mem _ (hsub_Icc k hkK (hnodes_mem i))
      rw [Metric.mem_closedBall, dist_eq_norm] at hx_ex ⊢
      calc ‖xStages (k + 1) i - x₀‖
          = ‖(xStages (k + 1) i - xExact (t k + h k * T.nodes i)) +
              (xExact (t k + h k * T.nodes i) - x₀)‖ := by abel_nf
        _ ≤ ‖xStages (k + 1) i - xExact (t k + h k * T.nodes i)‖ +
              ‖xExact (t k + h k * T.nodes i) - x₀‖ := norm_add_le _ _
        _ ≤ C_s + R_x := add_le_add h1 hx_ex
        _ ≤ max R_x 0 + C_s := by linarith [le_max_left R_x 0]
    let qBarPlus : ℕ := min (qBar + 1) (min (min pBar (min p (q + 1))) (min p (q + 1) + 1))
    have hp_pt : pTilde_d ≤ pTilde := min_le_left _ _
    have hp_qbp : pTilde_d ≤ qBarPlus := min_le_right _ _
    have hp_fwd : pTilde_d ≤ min p (q + 1) :=
      hp_qbp.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hterm_diff : ∀ i : Fin s,
        ‖(fderiv ℝ (fun w ↦ f (xExact (t k + h k * T.nodes i)) w) u_n).adjoint
              (lamExact (t k + h k * T.nodes i)) -
            (fderiv ℝ (fun w ↦ f (xStages (k + 1) i) w) u_n).adjoint
              (hagerStageAdj T (R k) (Λ (k + 1)).2 i)‖ ≤
          (M_fu * C_stage + L_fu * C_s * B_lam) * hm ^ pTilde_d := fun i ↦ by
      let A_ex : E →L[ℝ] U :=
        (fderiv ℝ (fun w ↦ f (xExact (t k + h k * T.nodes i)) w) u_n).adjoint
      let A_p : E →L[ℝ] U :=
        (fderiv ℝ (fun w ↦ f (xStages (k + 1) i) w) u_n).adjoint
      let lam_ex := lamExact (t k + h k * T.nodes i)
      let lam_p := hagerStageAdj T (R k) (Λ (k + 1)).2 i
      have hsplit : A_ex lam_ex - A_p lam_p =
          (A_ex - A_p) lam_ex + A_p (lam_ex - lam_p) := by
        simp [sub_eq_add_neg, add_assoc]
      have hA_p_norm : ‖A_p‖ ≤ M_fu := by
        dsimp only [A_p]
        rw [LinearIsometryEquiv.norm_map]
        exact hfu_bd _ (hx_stg_mem i) u_n hun_mem
      have hA_diff_norm : ‖A_ex - A_p‖ ≤ L_fu * (C_s * hm ^ (min p (q + 1))) := by
        have heq : A_ex - A_p =
            (fderiv ℝ (fun w ↦ f (xExact (t k + h k * T.nodes i)) w) u_n -
              fderiv ℝ (fun w ↦ f (xStages (k + 1) i) w) u_n).adjoint := by
          simp [A_ex, A_p, map_sub]
        rw [heq, LinearIsometryEquiv.norm_map]
        refine (hfu_lip _ _ (hx_ex_mem i) (hx_stg_mem i) u_n hun_mem).trans ?_
        exact mul_le_mul_of_nonneg_left
          (by simpa only [norm_sub_rev] using hfwd_res.2 k hkK i) hL_fu_nn
      have hlam_ex_bd : ‖lam_ex‖ ≤ B_lam :=
        mem_closedBall_norm_le (hlam_mem _ (hsub_Icc k hkK (hnodes_mem i)))
      have hlam_diff_bd : ‖lam_ex - lam_p‖ ≤ C_stage * hm ^ qBarPlus := by
        simpa only [lam_ex, lam_p, norm_sub_rev] using hadj_res.2.2.2 k hkK i
      have hpow_qbp : hm ^ qBarPlus ≤ hm ^ pTilde_d :=
        pow_le_pow_of_le_one hhm hhm_one hp_qbp
      have hpow_fwd : hm ^ (min p (q + 1)) ≤ hm ^ pTilde_d :=
        pow_le_pow_of_le_one hhm hhm_one hp_fwd
      calc ‖A_ex lam_ex - A_p lam_p‖
          ≤ ‖(A_ex - A_p) lam_ex‖ + ‖A_p (lam_ex - lam_p)‖ := by rw [hsplit]; exact norm_add_le _ _
        _ ≤ ‖A_ex - A_p‖ * ‖lam_ex‖ + ‖A_p‖ * ‖lam_ex - lam_p‖ :=
            add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
        _ ≤ (L_fu * (C_s * hm ^ (min p (q + 1)))) * B_lam + M_fu * (C_stage * hm ^ qBarPlus) :=
            add_le_add
              (mul_le_mul hA_diff_norm hlam_ex_bd (norm_nonneg _) (by positivity))
              (mul_le_mul hA_p_norm hlam_diff_bd (norm_nonneg _) hM_fu_nn)
        _ ≤ (L_fu * (C_s * hm ^ pTilde_d)) * B_lam + M_fu * (C_stage * hm ^ pTilde_d) := by gcongr
        _ = (M_fu * C_stage + L_fu * C_s * B_lam) * hm ^ pTilde_d := by ring
    have hstage_quad_err :
        ‖h k • ∑ i : Fin s, T.weights i • g_step (t k + h k * T.nodes i) -
            (-(discreteJacUAdj T
              (fun j ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) u_n) (h k) (R k)))‖ ≤
          T.weightNorm * (M_fu * C_stage + L_fu * C_s * B_lam) * h k * hm ^ pTilde_d := by
      rw [hdiscr_eq, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (hh_pos k hkK),
        ← Finset.sum_sub_distrib]
      simp_rw [← smul_sub]
      have hsum : ‖∑ i : Fin s, T.weights i •
            (g_step (t k + h k * T.nodes i) -
              (fderiv ℝ (fun w ↦ f (xStages (k + 1) i) w) u_n).adjoint
                (hagerStageAdj T (R k) (Λ (k + 1)).2 i))‖ ≤
          T.weightNorm * ((M_fu * C_stage + L_fu * C_s * B_lam) * hm ^ pTilde_d) := by
        refine (norm_sum_le _ _).trans ?_
        simp_rw [norm_smul, Real.norm_eq_abs]
        calc ∑ i : Fin s, |T.weights i| *
              ‖g_step (t k + h k * T.nodes i) -
                (fderiv ℝ (fun w ↦ f (xStages (k + 1) i) w) u_n).adjoint
                  (hagerStageAdj T (R k) (Λ (k + 1)).2 i)‖
            ≤ ∑ i : Fin s, |T.weights i| *
                ((M_fu * C_stage + L_fu * C_s * B_lam) * hm ^ pTilde_d) :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left (hterm_diff i) (abs_nonneg _)
          _ = T.weightNorm * ((M_fu * C_stage + L_fu * C_s * B_lam) * hm ^ pTilde_d) := by
              rw [← Finset.sum_mul, ButcherTableau.weightNorm_def]
      calc h k * ‖∑ i : Fin s, T.weights i • _‖
          ≤ h k * (T.weightNorm * ((M_fu * C_stage + L_fu * C_s * B_lam) * hm ^ pTilde_d)) :=
            mul_le_mul_of_nonneg_left hsum (hh_pos k hkK).le
        _ = T.weightNorm * (M_fu * C_stage + L_fu * C_s * B_lam) * h k * hm ^ pTilde_d := by ring
    have hpow_pt : hm ^ pTilde ≤ hm ^ pTilde_d := pow_le_pow_of_le_one hhm hhm_one hp_pt
    have hwn := T.weightNorm_nonneg
    calc ‖(∫ τ in t k..t (k + 1), g_step τ) -
          (-(discreteJacUAdj T
            (fun j ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) u_n) (h k) (R k)))‖
        ≤ ‖(∫ τ in t k..t (k + 1), g_step τ) -
              h k • ∑ i : Fin s, T.weights i • g_step (t k + h k * T.nodes i)‖ +
            ‖h k • ∑ i : Fin s, T.weights i • g_step (t k + h k * T.nodes i) -
              (-(discreteJacUAdj T
                (fun j ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) u_n) (h k) (R k)))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (1 + T.weightNorm) * M_grad / (pTilde.factorial : ℝ) * h k * hm ^ pTilde +
            T.weightNorm * (M_fu * C_stage + L_fu * C_s * B_lam) * h k * hm ^ pTilde_d :=
          add_le_add hquad_le hstage_quad_err
      _ ≤ (1 + T.weightNorm) * M_grad / (pTilde.factorial : ℝ) * h k * hm ^ pTilde_d +
            T.weightNorm * (M_fu * C_stage + L_fu * C_s * B_lam) * h k * hm ^ pTilde_d := by
          have hk0 := (hh_pos k hkK).le
          gcongr
      _ = C_locGrad * h k * hm ^ pTilde_d := by dsimp only [C_locGrad]; ring
  refine ⟨fun k hk ↦ (hloc_step k hk).2, ?_⟩
  have hsum_int :
      (∑ k ∈ Finset.Ico k_lo k_hi, ∫ τ in t k..t (k + 1),
          (fderiv ℝ (fun w ↦ f (xExact τ) w) u_n).adjoint (lamExact τ)) =
        ∫ τ in t k_lo..t k_hi,
          (fderiv ℝ (fun w ↦ f (xExact τ) w) u_n).adjoint (lamExact τ) :=
    intervalIntegral.sum_integral_adjacent_intervals_Ico hklo
      fun k hk ↦ (hloc_step k (Finset.mem_Ico.mpr hk)).1
  rw [← hsum_int, ← Finset.sum_sub_distrib]
  calc ‖∑ k ∈ Finset.Ico k_lo k_hi,
        ((∫ τ in t k..t (k + 1),
            (fderiv ℝ (fun w ↦ f (xExact τ) w) u_n).adjoint (lamExact τ)) -
          (-(discreteJacUAdj T
            (fun j ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) u_n) (h k) (R k))))‖
      ≤ ∑ k ∈ Finset.Ico k_lo k_hi,
          ‖(∫ τ in t k..t (k + 1),
              (fderiv ℝ (fun w ↦ f (xExact τ) w) u_n).adjoint (lamExact τ)) -
            (-(discreteJacUAdj T
              (fun j ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) u_n) (h k) (R k)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Ico k_lo k_hi, C_locGrad * h k * hm ^ pTilde_d :=
        Finset.sum_le_sum fun k hk ↦ (hloc_step k hk).2
    _ = C_locGrad * (∑ k ∈ Finset.Ico k_lo k_hi, h k) * hm ^ pTilde_d := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = C_locGrad * (t k_hi - t k_lo) * hm ^ pTilde_d := by
        rw [sum_h_Ico_eq_sub hkhi ht_step hklo]
    _ ≤ C_grad * hm ^ pTilde_d := by
        have hlen : t k_hi - t k_lo ≤ t_f - t₀ := by
          have h1 : t 0 ≤ t k_lo := ht_mono (Nat.zero_le k_lo) (hklo.trans hkhi)
          have h2 : t k_hi ≤ t K := ht_mono hkhi le_rfl
          linarith [ht0, htK]
        dsimp only [C_grad]
        gcongr

/-- Specialization of `discrete_reduced_gradient_convergence` to the 3-stage Radau IIA scheme
(`p = 5, q = 3, pBar = 5, qBar = 2, pTilde = 5`): local reduced-gradient error `O(h_k h_m^3)` and
global reduced-gradient error `O(h_m^3)` (`sec_discrete_EqnsPI.tex:675-682`). -/
theorem discrete_reduced_gradient_radauIIA3_convergence {E U : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    {f : E → U → E} (hf_cd : ContDiff ℝ 7 (Function.uncurry f))
    {x₀ lam₀ : E} {u₀ : U} {R_x R_lam R_u L_x : ℝ} (hLx : 0 ≤ L_x)
    (hf_lip : ∀ w ∈ Metric.closedBall u₀ R_u, ∀ x y : E, ‖f x w - f y w‖ ≤ L_x * ‖x - y‖)
    {t₀ t_f : ℝ} (ht₀f : t₀ ≤ t_f) :
    ∃ C_locGrad ≥ 0, ∃ C_grad ≥ 0, ∃ h₀ > 0,
      ∀ {K k_lo k_hi : ℕ} (t h : ℕ → ℝ) (u : ℕ → U)
        (xGrid : ℕ → E) (xStages : ℕ → Fin 3 → E) (xExact lamExact : ℝ → E)
        (Λ R : ℕ → AugmentedVec 3 E) (u_n : U) (hm : ℝ),
        0 ≤ hm → hm ≤ h₀ →
        k_lo ≤ k_hi → k_hi ≤ K →
        t 0 = t₀ → t K = t_f →
        (∀ k < K, 0 < h k) → (∀ k < K, h k ≤ hm) → (∀ k < K, t (k + 1) = t k + h k) →
        (∀ k < K, u k ∈ Metric.closedBall u₀ R_u) →
        (∀ k ∈ Finset.Ico k_lo k_hi, u k = u_n) →
        (∀ τ ∈ Set.Icc t₀ t_f, xExact τ ∈ Metric.closedBall x₀ R_x) →
        (∀ τ ∈ Set.Icc t₀ t_f, lamExact τ ∈ Metric.closedBall lam₀ R_lam) →
        (∀ k < K, ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
          HasDerivWithinAt xExact (f (xExact τ) (u k)) (Set.Icc (t k) (t (k + 1))) τ) →
        (∀ k < K, ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
          HasDerivWithinAt lamExact
            (-(fderiv ℝ (fun x ↦ f x (u k)) (xExact τ)).adjoint (lamExact τ))
            (Set.Icc (t k) (t (k + 1))) τ) →
        xGrid 0 = xExact t₀ →
        (∀ k < K, ButcherTableau.radauIIA3Tableau.IsStageSolution
          (fun x ↦ f x (u k)) (h k) (xGrid k) (xStages (k + 1))) →
        (∀ k < K, xGrid (k + 1) = ButcherTableau.radauIIA3Tableau.stageOut
          (fun x ↦ f x (u k)) (h k) (xGrid k) (xStages (k + 1))) →
        (Λ K).1 = 0 → (Λ K).2 = lamExact t_f →
        (∀ k < K, IsDiscreteAdjointPair ButcherTableau.radauIIA3Tableau
          (fun j ↦ fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) j))
          (h k) (Λ k) (R k) (Λ (k + 1))) →
        (∀ k ∈ Finset.Ico k_lo k_hi,
          ‖(∫ τ in t k..t (k + 1),
              (fderiv ℝ (fun w ↦ f (xExact τ) w) u_n).adjoint (lamExact τ)) -
            (-(discreteJacUAdj ButcherTableau.radauIIA3Tableau
              (fun j ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) u_n) (h k) (R k)))‖ ≤
            C_locGrad * h k * hm ^ 3) ∧
        ‖(∫ τ in t k_lo..t k_hi,
            (fderiv ℝ (fun w ↦ f (xExact τ) w) u_n).adjoint (lamExact τ)) -
          (∑ k ∈ Finset.Ico k_lo k_hi,
            -(discreteJacUAdj ButcherTableau.radauIIA3Tableau
              (fun j ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) u_n) (h k) (R k)))‖ ≤
          C_grad * hm ^ 3 := by
  have hf7 : ContDiff ℝ ((max (max (max 5 3 + 1) (max 5 2 + 2)) (5 + 1) : ℕ))
      (Function.uncurry f) := by
    norm_num
    exact hf_cd
  have hordBar : ButcherTableau.radauIIA3Tableau.adjointTableau.IsOrder 5 := by
    rw [← ButcherTableau.radauIA3Tableau_def]
    exact ButcherTableau.radauIA3Tableau_isOrder_five
  have hCBar : ButcherTableau.radauIIA3Tableau.adjointTableau.HasStageOrder 2 := by
    rw [← ButcherTableau.radauIA3Tableau_def]
    exact ButcherTableau.radauIA3Tableau_hasStageOrder_two
  obtain ⟨C_locGrad, hClg, C_grad, hCg, h₀, hh₀, hmain⟩ :=
    discrete_reduced_gradient_convergence ButcherTableau.radauIIA3Tableau
      (by omega : 1 ≤ 3) (by omega : 1 ≤ 2) (by omega : 1 ≤ 5)
      ButcherTableau.radauIIA3Tableau_isOrder_five
      ButcherTableau.radauIIA3Tableau_hasStageOrder_three
      hordBar hCBar ButcherTableau.radauIIA3Tableau_hasQuadratureOrder_five
      ButcherTableau.radauIIA3Tableau_nodes_mem_Icc
      (fun i ↦ (ButcherTableau.radauIIA3Tableau_weights_pos i).ne') hf7 hLx hf_lip ht₀f
  refine ⟨C_locGrad, hClg, C_grad, hCg, h₀, hh₀, fun {K k_lo k_hi} t h u xGrid xStages xExact
    lamExact Λ R u_n hm hhm hhm_h₀ hklo hkhi ht0 htK hh_pos hh_le ht_step hu_mem hu_const
    hx_mem hlam_mem hx_ode hlam_ode hx0 hxStg hxOut hK1 hK2 hAdj ↦ ?_⟩
  have hres := hmain t h u xGrid xStages xExact lamExact Λ R u_n hm hhm hhm_h₀ hklo hkhi ht0 htK
    hh_pos hh_le ht_step hu_mem hu_const hx_mem hlam_mem hx_ode hlam_ode hx0 hxStg hxOut hK1 hK2
    hAdj
  have hmin :
      min 5 (min (2 + 1) (min (min 5 (min 5 (3 + 1))) (min 5 (3 + 1) + 1))) = 3 := by
    norm_num
  rwa [hmin] at hres

end ReducedGradientConvergence

/-! ### 2. Concrete Non-Vacuous 2D Radau IIA Convergence Witness -/

section RadauIIA3Witness

private noncomputable def convDblA :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi
      ![0, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0]).comp
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap)

private theorem convDblA_apply (x : EuclideanSpace ℝ (Fin 2)) :
    convDblA x = !₂[0, x.ofLp 0] := by
  ext i; fin_cases i <;> simp [convDblA]

private theorem norm_convDblA_le : ‖convDblA‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_two, convDblA_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  linarith [sq_nonneg (x.ofLp 1)]

private theorem convDblA_adjoint_apply (y : EuclideanSpace ℝ (Fin 2)) :
    convDblA.adjoint y = !₂[y.ofLp 1, 0] := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, convDblA_apply, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private noncomputable def convDblB : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![ContinuousLinearMap.id ℝ ℝ, 0])

private theorem convDblB_apply (w : ℝ) : convDblB w = !₂[w, 0] := by
  ext i; fin_cases i <;> simp [convDblB]

private theorem convDblB_adjoint_apply (y : EuclideanSpace ℝ (Fin 2)) :
    convDblB.adjoint y = y.ofLp 0 := by
  have h := ContinuousLinearMap.adjoint_inner_right convDblB 1 y
  simp only [PiLp.inner_apply, Fin.sum_univ_two, convDblB_apply, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, mul_one] at h
  exact h

private lemma sum_range_step_linear (K : ℕ) (hm : ℝ) :
    (∑ k ∈ Finset.range K, hm * (1 - (k : ℝ) * hm - hm / 2)) =
      (K : ℝ) * hm - ((K : ℝ) * hm) ^ 2 / 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Concrete non-vacuous 2-dimensional double-integrator witness on `EuclideanSpace ℝ (Fin 2)` over
`[0, 1]` jointly satisfying all hypotheses and conclusions of `forward_radauIIA3_global_error`,
`discrete_adjoint_radauIIA3_global_error`, and `discrete_reduced_gradient_radauIIA3_convergence`
with exact continuous and discrete reduced gradient `1 / 2`. -/
theorem radauIIA3_convergence_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x w ↦ !₂[w, x.ofLp 0];
    let xExact : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ !₂[τ, τ ^ 2 / 2];
    let lamExact : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦ !₂[1 - τ, 1];
    ∃ (K : ℕ) (t h : ℕ → ℝ) (u : ℕ → ℝ)
      (xGrid : ℕ → EuclideanSpace ℝ (Fin 2))
      (xStages : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2))
      (Λ R : ℕ → AugmentedVec 3 (EuclideanSpace ℝ (Fin 2)))
      (hm C_x C_s C_loc C_lam C_stage C_locGrad C_grad : ℝ),
      0 < K ∧ 0 < hm ∧
      0 ≤ C_x ∧ 0 ≤ C_s ∧ 0 ≤ C_loc ∧ 0 ≤ C_lam ∧ 0 ≤ C_stage ∧
      0 ≤ C_locGrad ∧ 0 ≤ C_grad ∧
      (∀ k < K, u k = 1) ∧
      (∫ τ in (0 : ℝ)..(1 : ℝ),
        (fderiv ℝ (fun w ↦ f (xExact τ) w) (1 : ℝ)).adjoint (lamExact τ)) = 1 / 2 ∧
      (∑ k ∈ Finset.Ico 0 K, -(discreteJacUAdj ButcherTableau.radauIIA3Tableau
        (fun j ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) (1 : ℝ)) (h k) (R k))) = 1 / 2 ∧
      (∀ k ≤ K, ‖xGrid k - xExact (t k)‖ ≤ C_x * hm ^ 5) ∧
      (∀ k < K, ∀ i : Fin 3,
        ‖xStages (k + 1) i - xExact (t k + h k * ButcherTableau.radauIIA3Tableau.nodes i)‖ ≤
          C_s * hm ^ 4) ∧
      (∀ k < K, ∀ Λ_loc R_loc : AugmentedVec 3 (EuclideanSpace ℝ (Fin 2)),
        IsDiscreteAdjointPair ButcherTableau.radauIIA3Tableau
          (fun j ↦ fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) j))
          (h k) Λ_loc R_loc (0, lamExact (t (k + 1))) →
        ‖Λ_loc.2 - lamExact (t k)‖ ≤ C_loc * h k * hm ^ 4) ∧
      (∀ k ≤ K, ‖(Λ k).2 - lamExact (t k)‖ ≤ C_lam * hm ^ 4) ∧
      (∀ k < K, ∀ i : Fin 3,
        ‖hagerStageAdj ButcherTableau.radauIIA3Tableau (R k) (Λ (k + 1)).2 i -
          lamExact (t k + h k * ButcherTableau.radauIIA3Tableau.nodes i)‖ ≤
            C_stage * hm ^ 3) ∧
      (∀ k ∈ Finset.Ico 0 K,
        ‖(∫ τ in t k..t (k + 1),
            (fderiv ℝ (fun w ↦ f (xExact τ) w) (1 : ℝ)).adjoint (lamExact τ)) -
          (-(discreteJacUAdj ButcherTableau.radauIIA3Tableau
            (fun j ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) (1 : ℝ)) (h k) (R k)))‖ ≤
          C_locGrad * h k * hm ^ 3) ∧
      ‖(∫ τ in t 0..t K,
          (fderiv ℝ (fun w ↦ f (xExact τ) w) (1 : ℝ)).adjoint (lamExact τ)) -
        (∑ k ∈ Finset.Ico 0 K,
          -(discreteJacUAdj ButcherTableau.radauIIA3Tableau
            (fun j ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) (1 : ℝ)) (h k) (R k)))‖ ≤
        C_grad * hm ^ 3 := by
  intro f xExact lamExact
  let T := ButcherTableau.radauIIA3Tableau
  have hf_eq : ∀ x w, f x w = convDblA x + convDblB w := fun x w ↦ by
    ext i; fin_cases i <;> simp [f, convDblA_apply, convDblB_apply]
  let fLin : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    convDblA.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) +
      convDblB.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)
  have hf_unc : Function.uncurry f = fLin := by
    ext p i
    change (f p.1 p.2).ofLp i = (fLin p).ofLp i
    rw [hf_eq p.1 p.2]
    rfl
  have hf_cd7 : ContDiff ℝ 7 (Function.uncurry f) := hf_unc ▸ fLin.contDiff.of_le le_top
  have hf_cd6 : ContDiff ℝ 6 (Function.uncurry f) := hf_cd7.of_le (by norm_num)
  have hf_lip : ∀ w ∈ Metric.closedBall (1 : ℝ) 1,
      ∀ x y : EuclideanSpace ℝ (Fin 2), ‖f x w - f y w‖ ≤ (1 : ℝ) * ‖x - y‖ := by
    intro w _ x y
    rw [hf_eq x w, hf_eq y w, add_sub_add_right_eq_sub, ← map_sub, one_mul]
    exact (ContinuousLinearMap.le_opNorm convDblA _).trans
      (mul_le_of_le_one_left (norm_nonneg _) norm_convDblA_le)
  obtain ⟨C_x, hCx, C_s, hCs, h₀_fwd, hh₀_fwd, hfwd⟩ :=
    forward_radauIIA3_global_error hf_cd6 (x₀ := 0) (u₀ := (1 : ℝ)) (R_x := 2) (R_u := 1)
      zero_le_one hf_lip (t₀ := 0) (t_f := 1) zero_le_one
  obtain ⟨C_loc, hCloc, C_lam, hClam, C_stage, hCstage, h₀_adj, hh₀_adj, hadj⟩ :=
    discrete_adjoint_radauIIA3_global_error hf_cd7 (x₀ := 0) (lam₀ := 0) (u₀ := (1 : ℝ))
      (R_x := 2) (R_lam := 2) (R_u := 1) zero_le_one hf_lip (t₀ := 0) (t_f := 1) zero_le_one
  obtain ⟨C_locGrad, hClg, C_grad, hCg, h₀_grad, hh₀_grad, hgrad⟩ :=
    discrete_reduced_gradient_radauIIA3_convergence hf_cd7 (x₀ := 0) (lam₀ := 0) (u₀ := (1 : ℝ))
      (R_x := 2) (R_lam := 2) (R_u := 1) zero_le_one hf_lip (t₀ := 0) (t_f := 1) zero_le_one
  let h₀_all : ℝ := min h₀_fwd (min h₀_adj h₀_grad)
  have hh₀_all : 0 < h₀_all := lt_min hh₀_fwd (lt_min hh₀_adj hh₀_grad)
  obtain ⟨N, hN_lt⟩ := exists_nat_one_div_lt hh₀_all
  let K : ℕ := N + 1
  have hK_pos : 0 < K := Nat.succ_pos N
  let hm : ℝ := 1 / (K : ℝ)
  have hhm_pos : 0 < hm := by positivity
  have hhm_le : hm ≤ h₀_all := by
    have hK_eq : hm = 1 / ((N : ℝ) + 1) := by simp [hm, K, Nat.cast_add, Nat.cast_one]
    rw [hK_eq]
    exact hN_lt.le
  have hhm_fwd : hm ≤ h₀_fwd := hhm_le.trans (min_le_left _ _)
  have hhm_adj : hm ≤ h₀_adj := hhm_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhm_grad : hm ≤ h₀_grad := hhm_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let t : ℕ → ℝ := fun k ↦ (k : ℝ) * hm
  let h : ℕ → ℝ := fun _ ↦ hm
  let u : ℕ → ℝ := fun _ ↦ 1
  let xGrid : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ xExact (t k)
  let xStages : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun k i ↦ xExact (t (k - 1) + h (k - 1) * T.nodes i)
  let Λ : ℕ → AugmentedVec 3 (EuclideanSpace ℝ (Fin 2)) := fun k ↦ (0, lamExact (t k))
  let lamStages : ℕ → Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    fun k i ↦ lamExact (t k + h k * T.nodes i)
  let R : ℕ → AugmentedVec 3 (EuclideanSpace ℝ (Fin 2)) :=
    fun k ↦ (hagerInvR T (fun _ ↦ convDblA) (h k) (lamStages k), lamExact (t (k + 1)))
  have ht0 : t 0 = 0 := by simp [t]
  have htK : t K = 1 := by
    simp only [t, hm]
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
    field_simp
  have ht_step : ∀ k < K, t (k + 1) = t k + h k := fun k _ ↦ by
    simp only [t, h, Nat.cast_add, Nat.cast_one]
    ring
  have hu_mem : ∀ k < K, u k ∈ Metric.closedBall (1 : ℝ) 1 := fun _ _ ↦ by
    simp [u]
  have hx_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      xExact τ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
    fun τ hτ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      simp only [Fin.sum_univ_two, xExact, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.norm_eq_abs, sq_abs]
      have hτ2 : τ ^ 2 ≤ 1 := by nlinarith [hτ.1, hτ.2]
      nlinarith [sq_nonneg (τ ^ 2)]
  have hlam_mem : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      lamExact τ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := fun τ hτ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    simp only [Fin.sum_univ_two, lamExact, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (1 - τ), hτ.1, hτ.2]
  have hx_deriv : ∀ τ : ℝ, HasDerivAt xExact (f (xExact τ) 1) τ := fun τ ↦ by
    have heq : xExact = fun s : ℝ ↦
        s • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
          (s ^ 2 / 2) • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
      ext s i
      fin_cases i <;> simp [xExact]
    have hval : f (xExact τ) 1 =
        (1 : ℝ) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
          τ • (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) := by
      ext i
      fin_cases i <;> simp [f, xExact]
    have h0 := (hasDerivAt_id τ).smul_const (!₂[1, 0] : EuclideanSpace ℝ (Fin 2))
    have h1 := ((hasDerivAt_pow 2 τ).div_const 2).smul_const (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))
    have hadd := h0.add h1
    rw [show ((↑(2 : ℕ) : ℝ) * τ ^ (2 - 1) / 2) = τ by simp] at hadd
    rw [hval, heq]
    exact hadd
  have hx_ode : ∀ k < K, ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
      HasDerivWithinAt xExact (f (xExact τ) (u k)) (Set.Icc (t k) (t (k + 1))) τ :=
    fun _ _ τ _ ↦ (hx_deriv τ).hasDerivWithinAt
  have hfx_deriv : ∀ w : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun z ↦ f z w) x = convDblA := fun w x ↦ by
    have heq : (fun z ↦ f z w) = fun z ↦ convDblA z + convDblB w := funext fun z ↦ hf_eq z w
    rw [heq]
    exact (convDblA.hasFDerivAt.add_const (convDblB w)).fderiv
  have hfu_deriv : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ w : ℝ,
      fderiv ℝ (fun w' ↦ f x w') w = convDblB := fun x w ↦ by
    have heq : (fun w' ↦ f x w') = fun w' ↦ convDblA x + convDblB w' :=
      funext fun w' ↦ hf_eq x w'
    rw [heq]
    exact (convDblB.hasFDerivAt.const_add (convDblA x)).fderiv
  have hlam_deriv : ∀ τ : ℝ, HasDerivAt lamExact (-(convDblA.adjoint (lamExact τ))) τ :=
    fun τ ↦ by
      have heq : lamExact = fun s : ℝ ↦
          (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) +
            (1 - s) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
        ext s i
        fin_cases i <;> simp [lamExact]
      have hval : -(convDblA.adjoint (lamExact τ)) =
          (-1 : ℝ) • (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) := by
        rw [convDblA_adjoint_apply]
        ext i
        fin_cases i <;> simp [lamExact]
      have h1 := (hasDerivAt_const τ (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))).add
        (((hasDerivAt_id τ).const_sub (1 : ℝ)).smul_const
          (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)))
      rw [zero_add] at h1
      rw [hval, heq]
      exact h1
  have hlam_ode : ∀ k < K, ∀ τ ∈ Set.Icc (t k) (t (k + 1)),
      HasDerivWithinAt lamExact
        (-(fderiv ℝ (fun x ↦ f x (u k)) (xExact τ)).adjoint (lamExact τ))
        (Set.Icc (t k) (t (k + 1))) τ := fun _ _ τ _ ↦ by
    rw [hfx_deriv]
    exact (hlam_deriv τ).hasDerivWithinAt
  have hB1 : ∑ i : Fin 3, T.weights i = 1 := ButcherTableau.radauIIA3Tableau_sum_weights
  have hB2 : ∑ i : Fin 3, T.weights i * T.nodes i = 1 / 2 := by
    have hq := ButcherTableau.radauIIA3Tableau_hasQuadratureOrder_five 2 (by omega) (by omega)
    norm_num at hq
    exact hq
  have hxStages : ∀ k < K,
      T.IsStageSolution (fun x ↦ f x (u k)) (h k) (xGrid k) (xStages (k + 1)) :=
    fun k hk ↦ by
      rw [ButcherTableau.isStageSolution_iff_forall]
      intro i
      have hnc : T.nodes i = ∑ j : Fin 3, T.matrix i j :=
        ButcherTableau.radauIIA3Tableau_isNodeConsistent i
      have hC2 : ∑ j : Fin 3, T.matrix i j * T.nodes j = T.nodes i ^ 2 / 2 := by
        have hc := ButcherTableau.radauIIA3Tableau_hasStageOrder_three i 2 (by omega) (by omega)
        norm_num at hc
        exact hc
      rw [PiLp.ext_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simp only [xStages, xGrid, xExact, f, u, h, Nat.add_sub_cancel,
          PiLp.add_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply,
          Matrix.cons_val_zero, smul_eq_mul]
        rw [← Finset.sum_mul, ← hnc]
        ring
      · simp only [xStages, xGrid, xExact, f, u, h, Nat.add_sub_cancel,
          PiLp.add_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
        have hsum : (∑ j : Fin 3, T.matrix i j * (t k + hm * T.nodes j)) =
            t k * (∑ j : Fin 3, T.matrix i j) + hm * ∑ j : Fin 3, T.matrix i j * T.nodes j := by
          calc ∑ j : Fin 3, T.matrix i j * (t k + hm * T.nodes j)
              = ∑ j : Fin 3, (T.matrix i j * t k + hm * (T.matrix i j * T.nodes j)) :=
                Finset.sum_congr rfl fun j _ ↦ by ring
            _ = (∑ j : Fin 3, T.matrix i j * t k) +
                  ∑ j : Fin 3, hm * (T.matrix i j * T.nodes j) := Finset.sum_add_distrib
            _ = (∑ j : Fin 3, T.matrix i j) * t k +
                  hm * ∑ j : Fin 3, T.matrix i j * T.nodes j := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
            _ = t k * (∑ j : Fin 3, T.matrix i j) +
                  hm * ∑ j : Fin 3, T.matrix i j * T.nodes j := by ring
        rw [hsum, ← hnc, hC2]
        ring
  have hxStep : ∀ k < K, xGrid (k + 1) =
      T.stageOut (fun x ↦ f x (u k)) (h k) (xGrid k) (xStages (k + 1)) := fun k hk ↦ by
    rw [ButcherTableau.stageOut_apply, PiLp.ext_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · simp only [xGrid, xStages, xExact, f, u, h, Nat.add_sub_cancel, ht_step k hk,
        PiLp.add_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply,
        Matrix.cons_val_zero, smul_eq_mul]
      rw [← Finset.sum_mul, hB1]
      ring
    · simp only [xGrid, xStages, xExact, f, u, h, Nat.add_sub_cancel, ht_step k hk,
        PiLp.add_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      have hsum : (∑ i : Fin 3, T.weights i * (t k + hm * T.nodes i)) =
          t k * (∑ i : Fin 3, T.weights i) + hm * ∑ i : Fin 3, T.weights i * T.nodes i := by
        calc ∑ i : Fin 3, T.weights i * (t k + hm * T.nodes i)
            = ∑ i : Fin 3, (T.weights i * t k + hm * (T.weights i * T.nodes i)) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (∑ i : Fin 3, T.weights i * t k) +
                ∑ i : Fin 3, hm * (T.weights i * T.nodes i) := Finset.sum_add_distrib
          _ = (∑ i : Fin 3, T.weights i) * t k +
                hm * ∑ i : Fin 3, T.weights i * T.nodes i := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
          _ = t k * (∑ i : Fin 3, T.weights i) +
                hm * ∑ i : Fin 3, T.weights i * T.nodes i := by ring
      rw [hsum, hB1, hB2]
      ring
  have hb : ∀ i : Fin 3, T.weights i ≠ 0 :=
    fun i ↦ (ButcherTableau.radauIIA3Tableau_weights_pos i).ne'
  have hAdj_all : ∀ k < K,
      hagerStageAdj T (R k) (Λ (k + 1)).2 = lamStages k ∧
      IsDiscreteAdjointPair T
        (fun j ↦ fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) j))
        (h k) (Λ k) (R k) (Λ (k + 1)) := fun k hk ↦ by
    have hstg : ∀ i : Fin 3, lamStages k i =
        (Λ (k + 1)).2 + h k • ∑ j : Fin 3,
          T.adjointTableau.matrix i j • convDblA.adjoint (lamStages k j) := fun i ↦ by
      rw [← ButcherTableau.radauIA3Tableau_def]
      have hnc := ButcherTableau.radauIA3Tableau_isNodeConsistent i
      rw [PiLp.ext_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simp only [lamStages, Λ, lamExact, h, convDblA_adjoint_apply, ht_step k hk,
          PiLp.add_apply, WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, mul_one]
        rw [← hnc, ButcherTableau.radauIA3Tableau_def, ButcherTableau.adjointTableau_nodes_apply]
        ring
      · simp [lamStages, Λ, lamExact, convDblA_adjoint_apply]
    have hL2 : (Λ k).2 = (Λ (k + 1)).2 + h k • ∑ i : Fin 3,
        T.adjointTableau.weights i • convDblA.adjoint (lamStages k i) := by
      rw [PiLp.ext_iff, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simp only [Λ, lamStages, lamExact, h, convDblA_adjoint_apply, ht_step k hk,
          ButcherTableau.adjointTableau_weights_apply, PiLp.add_apply, WithLp.ofLp_smul,
          WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, mul_one]
        rw [hB1]
        ring
      · simp [Λ, lamStages, lamExact, convDblA_adjoint_apply]
    have hres := hagerAdjointRK_to_discreteAdjointPair T hb (fun _ ↦ convDblA) (h k)
      (lamStages k) (Λ k) (Λ (k + 1)) rfl hstg rfl hL2
    refine ⟨hres.1, ?_⟩
    have hfx_eq : (fun j : Fin 3 ↦ fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) j)) =
        fun _ ↦ convDblA := funext fun j ↦ hfx_deriv (u k) (xStages (k + 1) j)
    rw [hfx_eq]
    exact hres.2
  have hAdj : ∀ k < K, IsDiscreteAdjointPair T
      (fun j ↦ fderiv ℝ (fun x ↦ f x (u k)) (xStages (k + 1) j))
      (h k) (Λ k) (R k) (Λ (k + 1)) := fun k hk ↦ (hAdj_all k hk).2
  have hxGrid0 : xGrid 0 = xExact 0 := by simp [xGrid, ht0]
  have hfwd_res := hfwd t h u xGrid xStages xExact hm hhm_pos.le hhm_fwd ht0 htK
    (fun _ _ ↦ hhm_pos) (fun _ _ ↦ le_rfl) ht_step hu_mem hx_mem hx_ode hxGrid0 hxStages hxStep
  have hadj_res := hadj t h u xGrid xStages xExact lamExact Λ R hm hhm_pos.le hhm_adj ht0 htK
    (fun _ _ ↦ hhm_pos) (fun _ _ ↦ le_rfl) ht_step hu_mem hx_mem hlam_mem hx_ode hlam_ode
    hxGrid0 hxStages hxStep rfl (by simp [Λ, htK]) hAdj
  have hgrad_res := hgrad (k_lo := 0) (k_hi := K) t h u xGrid xStages xExact lamExact Λ R (1 : ℝ) hm
    hhm_pos.le hhm_grad (Nat.zero_le K) le_rfl ht0 htK (fun _ _ ↦ hhm_pos) (fun _ _ ↦ le_rfl)
    ht_step hu_mem (fun _ _ ↦ rfl) hx_mem hlam_mem hx_ode hlam_ode hxGrid0 hxStages hxStep rfl
    (by simp [Λ, htK]) hAdj
  have hint_eq : (∫ τ in (0 : ℝ)..(1 : ℝ),
      (fderiv ℝ (fun w ↦ f (xExact τ) w) (1 : ℝ)).adjoint (lamExact τ)) = 1 / 2 := by
    have hfn : (fun τ : ℝ ↦ (fderiv ℝ (fun w ↦ f (xExact τ) w) (1 : ℝ)).adjoint (lamExact τ)) =
        fun τ ↦ 1 - τ := by
      ext τ
      rw [hfu_deriv, convDblB_adjoint_apply]
      simp [lamExact]
    rw [hfn]
    have hanti : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - τ) τ := fun τ _ ↦ by
      have hsub := (hasDerivAt_id τ).sub ((hasDerivAt_pow 2 τ).div_const 2)
      rwa [show (1 - (↑(2 : ℕ) : ℝ) * τ ^ (2 - 1) / 2) = 1 - τ by simp] at hsub
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hanti
      ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
    norm_num
  have hsum_eq : (∑ k ∈ Finset.Ico 0 K, -(discreteJacUAdj T
      (fun j ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) (1 : ℝ)) (h k) (R k))) = 1 / 2 := by
    have hterm : ∀ k ∈ Finset.Ico 0 K,
        -(discreteJacUAdj T
          (fun j ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) (1 : ℝ)) (h k) (R k)) =
          hm * (1 - (k : ℝ) * hm - hm / 2) := fun k hk ↦ by
      have hkK : k < K := (Finset.mem_Ico.mp hk).2
      have hfu_eq : (fun j : Fin 3 ↦ fderiv ℝ (fun w ↦ f (xStages (k + 1) j) w) (1 : ℝ)) =
          fun _ ↦ convDblB := funext fun j ↦ hfu_deriv (xStages (k + 1) j) 1
      have hfx_eq : (fun j : Fin 3 ↦ fderiv ℝ (fun x ↦ f x 1) (xStages (k + 1) j)) =
          fun _ ↦ convDblA := funext fun j ↦ hfx_deriv 1 (xStages (k + 1) j)
      have hpair_k : IsDiscreteAdjointPair T (fun _ ↦ convDblA) (h k) (Λ k) (R k) (Λ (k + 1)) := by
        simpa only [u, hfx_eq] using hAdj k hkK
      rw [hfu_eq, neg_discreteJacUAdj_eq_hager T hb (fun _ ↦ convDblA) (fun _ ↦ convDblB) (h k)
        (Λ k) (R k) (Λ (k + 1)) rfl hpair_k, (hAdj_all k hkK).1]
      simp only [h, smul_eq_mul, convDblB_adjoint_apply, lamStages, lamExact, Matrix.cons_val_zero,
        t]
      have hsum : (∑ i : Fin 3, T.weights i * (1 - ((k : ℝ) * hm + hm * T.nodes i))) =
          (1 - (k : ℝ) * hm) * (∑ i : Fin 3, T.weights i) -
            hm * ∑ i : Fin 3, T.weights i * T.nodes i := by
        calc ∑ i : Fin 3, T.weights i * (1 - ((k : ℝ) * hm + hm * T.nodes i))
            = ∑ i : Fin 3, ((1 - (k : ℝ) * hm) * T.weights i -
                hm * (T.weights i * T.nodes i)) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (∑ i : Fin 3, (1 - (k : ℝ) * hm) * T.weights i) -
                ∑ i : Fin 3, hm * (T.weights i * T.nodes i) := Finset.sum_sub_distrib _ _
          _ = (1 - (k : ℝ) * hm) * (∑ i : Fin 3, T.weights i) -
                hm * ∑ i : Fin 3, T.weights i * T.nodes i := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
      rw [hsum, hB1, hB2]
      ring
    rw [Finset.sum_congr rfl hterm, Nat.Ico_zero_eq_range, sum_range_step_linear]
    have hKhm : (K : ℝ) * hm = 1 := by
      simp only [hm]
      have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos.ne'
      field_simp
    rw [hKhm]
    norm_num
  exact ⟨K, t, h, u, xGrid, xStages, Λ, R, hm, C_x, C_s, C_loc, C_lam, C_stage, C_locGrad,
    C_grad, hK_pos, hhm_pos, hCx, hCs, hCloc, hClam, hCstage, hClg, hCg, (fun _ _ ↦ rfl),
    hint_eq, hsum_eq, hfwd_res.1, hfwd_res.2, hadj_res.1, hadj_res.2.1, hadj_res.2.2,
    hgrad_res.1, hgrad_res.2⟩

end RadauIIA3Witness

end Papers.arxiv_2101_05829
