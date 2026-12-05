module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Johannes Muhle-Karbe,
   Florian Stebegg, "Liquidity Provision with Adverse Selection and Inventory Costs",
   arXiv:2107.12094 (v1), https://arxiv.org/abs/2107.12094. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12094.Defs
public import Papers.arxiv_2107_12094.ConditionalPayoff

import PaperLib.Analysis.ODE.UpperLowerComparison
import PaperLib.Analysis.PlanarHamiltonian.Quadrature
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Existence and Barrier Bounds for the Oligopoly ODE (`arXiv:2107.12094`, Appendix B)

Formalizes the barrier construction, Remark `\label{rem:recipe}`, and half-line + global
existence results for the oligopoly equilibrium ODE (`\label{thm:ODE}`, `July26.tex:919-1073`,
`1109-1117`), both under `AssType ∧ AssGOli` (including `γd = 0` when `inf g' = 0`) and under
`AssODEEx` together with compact-gap monotonicity on `[y_-, (id - g)⁻¹(0)]` and
`[(id - g)⁻¹(0), y_+]`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Pointwise Topology

namespace Papers.arxiv_2107_12094

section BarrierDefinitions

/-- General barrier hypothesis predicate for the oligopoly equilibrium ODE, covering both
`AssType ∧ AssGOli` (even when `γd = 0` and `Cg = 1`) and `AssODEEx` + gap monotonicity. -/
def ODEBarrierHypotheses (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (δ Cg Cf : ℝ) : Prop :=
  2 ≤ K ∧ 0 < γc ∧ 0 ≤ γd ∧ 0 < δ ∧ 0 < Cg ∧ 0 < Cf ∧
    ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ (∀ y : ℝ, 0 < f y) ∧ Integrable f volume ∧
    Cg ≤ (γd + (K : ℝ) * γc) / ((K : ℝ) * γc) ∧
    (∀ y : ℝ, δ ≤ 1 - deriv g y ∧ 1 - deriv g y ≤ Cg) ∧
    (∀ y : ℝ, 1 - deriv g y < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc)) ∧
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    (∀ y ≤ z0, δ ≤ 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ∧
      1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ Cf) ∧
    (∀ y ≥ z0, δ ≤ 1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ∧
      1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ≤ Cf)

theorem odeBarrierHypotheses_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (δ Cg Cf : ℝ) :
    ODEBarrierHypotheses K γc γd f g δ Cg Cf =
      (2 ≤ K ∧ 0 < γc ∧ 0 ≤ γd ∧ 0 < δ ∧ 0 < Cg ∧ 0 < Cf ∧
        ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ (∀ y : ℝ, 0 < f y) ∧ Integrable f volume ∧
        Cg ≤ (γd + (K : ℝ) * γc) / ((K : ℝ) * γc) ∧
        (∀ y : ℝ, δ ≤ 1 - deriv g y ∧ 1 - deriv g y ≤ Cg) ∧
        (∀ y : ℝ, 1 - deriv g y < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc)) ∧
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        (∀ y ≤ z0, δ ≤ 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ∧
          1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ Cf) ∧
        (∀ y ≥ z0, δ ≤ 1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ∧
          1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ≤ Cf)) := by rfl

@[grind =]
theorem odeBarrierHypotheses_iff {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ} :
    ODEBarrierHypotheses K γc γd f g δ Cg Cf ↔
      2 ≤ K ∧ 0 < γc ∧ 0 ≤ γd ∧ 0 < δ ∧ 0 < Cg ∧ 0 < Cf ∧
        ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ (∀ y : ℝ, 0 < f y) ∧ Integrable f volume ∧
        Cg ≤ (γd + (K : ℝ) * γc) / ((K : ℝ) * γc) ∧
        (∀ y : ℝ, δ ≤ 1 - deriv g y ∧ 1 - deriv g y ≤ Cg) ∧
        (∀ y : ℝ, 1 - deriv g y < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc)) ∧
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        (∀ y ≤ z0, δ ≤ 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ∧
          1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y ≤ Cf) ∧
        (∀ y ≥ z0, δ ≤ 1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ∧
          1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y ≤ Cf) := by
  rw [odeBarrierHypotheses_def]

/-- Lower barrier `v(n)` on `(-∞, 0]` (`\label{eq:pf:thm:ODE:v}`, `July26.tex:1013`). -/
noncomputable def odeLowerMinus (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n : ℝ) : ℝ :=
  let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  Function.invFunOn (fun u : ℝ ↦ effCDF f u / f u + u - g u) (Set.Iic z0)
    ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n

theorem odeLowerMinus_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n : ℝ) :
    odeLowerMinus K γc γd f g n =
      let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
      Function.invFunOn (fun u : ℝ ↦ effCDF f u / f u + u - g u) (Set.Iic z0)
        ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n := by rfl

/-- Upper barrier `w(n)` on `(-∞, 0]` (`\label{eq:pf:thm:ODE:w}`, `July26.tex:1014`). -/
noncomputable def odeUpperMinus (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n : ℝ) : ℝ :=
  Function.invFun (fun u : ℝ ↦ u - g u) ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n

theorem odeUpperMinus_def (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n : ℝ) :
    odeUpperMinus K γc γd g n = Function.invFun (fun u : ℝ ↦ u - g u)
      ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n := by rfl

/-- Lower barrier `w_+(n)` on `[0, ∞)` where `A(n, w_+(n)) = 0`. -/
noncomputable def odeLowerPlus (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n : ℝ) : ℝ :=
  Function.invFun (fun u : ℝ ↦ u - g u) ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n

theorem odeLowerPlus_def (K : ℕ) (γc γd : ℝ) (g : ℝ → ℝ) (n : ℝ) :
    odeLowerPlus K γc γd g n = Function.invFun (fun u : ℝ ↦ u - g u)
      ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n := by rfl

/-- Upper barrier `v_+(n)` on `[0, ∞)` where `B_+(n, v_+(n)) = 0`. -/
noncomputable def odeUpperPlus (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n : ℝ) : ℝ :=
  let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  Function.invFunOn (fun u : ℝ ↦ -(effSurvival f u / f u) + u - g u) (Set.Ici z0)
    ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n

theorem odeUpperPlus_def (K : ℕ) (γc γd : ℝ) (f g : ℝ → ℝ) (n : ℝ) :
    odeUpperPlus K γc γd f g n =
      let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
      Function.invFunOn (fun u : ℝ ↦ -(effSurvival f u / f u) + u - g u) (Set.Ici z0)
        ((γd + (K : ℝ) * γc) * n) - (K : ℝ) * γc * n := by rfl

/-- First quadratic barrier parameter inequality (`July26.tex:953`). -/
def odeLowerEpsCond (K : ℕ) (γc γd δ Cf εv : ℝ) : Prop :=
  (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc -
    ((K : ℝ) - 1) * γc * δ * (1 - εv) / (Cf * εv) ≤ 0

theorem odeLowerEpsCond_def (K : ℕ) (γc γd δ Cf εv : ℝ) :
    odeLowerEpsCond K γc γd δ Cf εv =
      ((γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc -
        ((K : ℝ) - 1) * γc * δ * (1 - εv) / (Cf * εv) ≤ 0) := by rfl

@[grind =]
theorem odeLowerEpsCond_iff {K : ℕ} {γc γd δ Cf εv : ℝ} :
    odeLowerEpsCond K γc γd δ Cf εv ↔
      (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc -
        ((K : ℝ) - 1) * γc * δ * (1 - εv) / (Cf * εv) ≤ 0 := by rw [odeLowerEpsCond_def]

/-- Second quadratic barrier parameter inequality (`July26.tex:954`). -/
def odeUpperEpsCond (K : ℕ) (γc γd δ Cg Cf εw : ℝ) : Prop :=
  (1 - εw) * (γd + (K : ℝ) * γc) / Cg + εw * (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc -
    ((K : ℝ) - 1) * γc * Cg * εw / (δ * (1 - εw)) ≥ 0

theorem odeUpperEpsCond_def (K : ℕ) (γc γd δ Cg Cf εw : ℝ) :
    odeUpperEpsCond K γc γd δ Cg Cf εw =
      ((1 - εw) * (γd + (K : ℝ) * γc) / Cg + εw * (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc -
        ((K : ℝ) - 1) * γc * Cg * εw / (δ * (1 - εw)) ≥ 0) := by rfl

@[grind =]
theorem odeUpperEpsCond_iff {K : ℕ} {γc γd δ Cg Cf εw : ℝ} :
    odeUpperEpsCond K γc γd δ Cg Cf εw ↔
      (1 - εw) * (γd + (K : ℝ) * γc) / Cg + εw * (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc -
        ((K : ℝ) - 1) * γc * Cg * εw / (δ * (1 - εw)) ≥ 0 := by rw [odeUpperEpsCond_def]

end BarrierDefinitions

section BasicCalculusAndBridges

private lemma mvt_on_Icc_lower {p : ℝ → ℝ} {a b c : ℝ} {s : Set ℝ} (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ s) (hcd : ContDiffOn ℝ 1 p s) (hge : ∀ x ∈ s, c ≤ deriv p x) :
    c * (b - a) ≤ p b - p a := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  obtain ⟨ξ, hξ, hξ_eq⟩ := exists_deriv_eq_slope p hlt (hcd.mono hsub).continuousOn
    (((hcd.mono hsub).differentiableOn one_ne_zero).mono Ioo_subset_Icc_self)
  rw [(div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hξ_eq.symm]
  exact mul_le_mul_of_nonneg_right (hge ξ (hsub ⟨hξ.1.le, hξ.2.le⟩)) (sub_nonneg.mpr hab)

private lemma mvt_lower_bound {ψ : ℝ → ℝ} {a b l : ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hab : a ≤ b) (hbnd : ∀ y ∈ Set.Icc a b, l ≤ deriv ψ y) : l * (b - a) ≤ ψ b - ψ a :=
  mvt_on_Icc_lower hab Subset.rfl hψ_cd.contDiffOn hbnd

private lemma mvt_interval_bounds {ψ : ℝ → ℝ} {a b l u : ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hab : a ≤ b) (hbnd : ∀ y ∈ Set.Icc a b, l ≤ deriv ψ y ∧ deriv ψ y ≤ u) :
    l * (b - a) ≤ ψ b - ψ a ∧ ψ b - ψ a ≤ u * (b - a) :=
  ⟨mvt_lower_bound hψ_cd hab fun y hy ↦ (hbnd y hy).1, by
    have hneg := mvt_lower_bound hψ_cd.neg hab fun y hy ↦ by
      rw [(hψ_cd.differentiable one_ne_zero y).hasDerivAt.fun_neg.deriv]
      exact neg_le_neg (hbnd y hy).2
    linarith⟩

private lemma contDiff_neg_comp_neg {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ContDiff ℝ 1 (fun u : ℝ ↦ -φ (-u)) := (hφ.comp contDiff_neg).neg

private lemma deriv_neg_comp_neg {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (u : ℝ) :
    deriv (fun t ↦ -φ (-t)) u = deriv φ (-u) := by
  have h1 : HasDerivAt (fun t ↦ -φ (-t)) (-(deriv φ (-u) * -1)) u :=
    ((hφ.differentiable one_ne_zero (-u)).hasDerivAt.comp u (hasDerivAt_id u).neg).fun_neg
  rw [h1.deriv]; ring

private lemma integrable_eff_props {f : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f) (hf_pos : ∀ y, 0 < f y)
    (hf_int : Integrable f volume) :
    (∀ x : ℝ, 0 < effCDF f x) ∧ (∀ x : ℝ, 0 < effSurvival f x) ∧
      (∀ x : ℝ, effCDF f x + effSurvival f x = ∫ y, f y) ∧
      (∀ x : ℝ, HasDerivAt (effCDF f) (f x) x) ∧ (∀ x : ℝ, HasDerivAt (effSurvival f) (-f x) x) ∧
      ContDiff ℝ 1 (effCDF f) ∧ ContDiff ℝ 1 (effSurvival f) := by
  have hf_cont := hf_cd.continuous
  have hsum (x : ℝ) : effCDF f x + effSurvival f x = ∫ y, f y := by
    rw [effCDF_def, effSurvival_def, ← compl_Iic, integral_add_compl measurableSet_Iic hf_int]
  have hpos_set {s : Set ℝ} {a b : ℝ} (hab : a < b) (hs : Ioc a b ⊆ s) : 0 < ∫ y in s, f y := by
    obtain ⟨m, _, hm⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hf_cont.continuousOn
    refine ((mul_pos (sub_pos.mpr hab) (hf_pos m)).trans_le ?_).trans_le
      (setIntegral_mono_set hf_int.integrableOn (ae_of_all _ fun y ↦ (hf_pos y).le)
        (Eventually.of_forall hs))
    rw [← smul_eq_mul, ← Real.volume_real_Ioc_of_le hab.le, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      hf_int.integrableOn measurableSet_Ioc fun _ hy ↦ hm (Ioc_subset_Icc_self hy)
  have hF_deriv (x : ℝ) : HasDerivAt (effCDF f) (f x) x := by
    have heq : effCDF f = fun t ↦ effCDF f 0 + ∫ y in (0 : ℝ)..t, f y := funext fun t ↦ by
      rw [effCDF_def, effCDF_def]
      rcases le_total 0 t with ht | ht
      · rw [← Iic_union_Ioc_eq_Iic ht, setIntegral_union (Iic_disjoint_Ioc le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn,
          intervalIntegral.integral_of_le ht]
      · have h0 := setIntegral_union (Iic_disjoint_Ioc (a := t) (b := t) (c := 0) le_rfl)
          measurableSet_Ioc hf_int.integrableOn hf_int.integrableOn
        rw [Iic_union_Ioc_eq_Iic ht] at h0
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht]; linarith
    exact heq ▸ (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 x)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hf_cont.continuousAt).const_add _
  have hFb_deriv (x : ℝ) : HasDerivAt (effSurvival f) (-f x) x :=
    (show effSurvival f = fun t ↦ (∫ y, f y) - effCDF f t from
      funext fun t ↦ eq_sub_of_add_eq' (hsum t)) ▸ (hF_deriv x).const_sub _
  have hcd_mk {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x) (hc : Continuous h') :
      ContDiff ℝ 1 h := contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt,
    (funext fun x ↦ (hd x).deriv).symm ▸ hc⟩
  exact ⟨fun x ↦ effCDF_def f x ▸ hpos_set (sub_one_lt x) Ioc_subset_Iic_self,
    fun x ↦ effSurvival_def f x ▸ hpos_set (lt_add_one x) Ioc_subset_Ioi_self,
    hsum, hF_deriv, hFb_deriv, hcd_mk hF_deriv hf_cont, hcd_mk hFb_deriv hf_cont.neg⟩

private lemma barrier_phi_derivs {f g : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f) (hg_cd : ContDiff ℝ 1 g)
    (hf_pos : ∀ y, 0 < f y) (hf_int : Integrable f volume) :
    (∀ x, 0 < effCDF f x) ∧ (∀ x, 0 < effSurvival f x) ∧
      ContDiff ℝ 1 (effCDF f) ∧ ContDiff ℝ 1 (effSurvival f) ∧
      ContDiff ℝ 1 (fun u : ℝ ↦ u - g u) ∧
      (∀ y, deriv (fun u : ℝ ↦ u - g u) y = 1 - deriv g y) ∧
      ContDiff ℝ 1 (fun u ↦ effCDF f u / f u + u - g u) ∧
      (∀ y, deriv (fun u ↦ effCDF f u / f u + u - g u) y =
        1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y) ∧
      ContDiff ℝ 1 (fun u ↦ -(effSurvival f u / f u) + u - g u) ∧
      (∀ y, deriv (fun u ↦ -(effSurvival f u / f u) + u - g u) y =
        1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y) := by
  obtain ⟨hFp, hFbp, _, hFd, hFbd, hFc, hFbc⟩ := integrable_eff_props hf_cd hf_pos hf_int
  have hfd := hf_cd.differentiable one_ne_zero; have hgd := hg_cd.differentiable one_ne_zero
  refine ⟨hFp, hFbp, hFc, hFbc, contDiff_id.sub hg_cd, fun y ↦
    ((hasDerivAt_id' y).fun_sub (hgd y).hasDerivAt).deriv,
    ((hFc.div hf_cd fun u ↦ (hf_pos u).ne').add contDiff_id).sub hg_cd, fun y ↦ by
      have hq := ((hFd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne').differentiableAt.hasDerivAt
      rw [((hq.fun_add (hasDerivAt_id' y)).fun_sub (hgd y).hasDerivAt).deriv]; ring,
    (((hFbc.div hf_cd fun u ↦ (hf_pos u).ne').neg).add contDiff_id).sub hg_cd, fun y ↦ by
      have hq := ((hFbd y).fun_div (hfd y).hasDerivAt (hf_pos y).ne').differentiableAt.hasDerivAt
      rw [((hq.fun_neg.fun_add (hasDerivAt_id' y)).fun_sub (hgd y).hasDerivAt).deriv]; ring⟩

private lemma deriv_pos_invFun_global {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_deriv : ∀ y : ℝ, δ ≤ deriv φ y) :
    StrictMono φ ∧ (∀ t : ℝ, ∃! y : ℝ, φ y = t) ∧
      (∀ t : ℝ, φ (Function.invFun φ t) = t) ∧ (∀ y : ℝ, Function.invFun φ (φ y) = y) ∧
      StrictMono (Function.invFun φ) ∧ Continuous (Function.invFun φ) ∧
      (∀ t : ℝ, HasDerivAt (Function.invFun φ) (deriv φ (Function.invFun φ t))⁻¹ t) := by
  have hφ_sm : StrictMono φ := strictMono_of_deriv_pos fun y ↦ hδ.trans_le (hφ_deriv y)
  have hex : ∀ t : ℝ, ∃! y : ℝ, φ y = t := fun t ↦ by
    let d := (t - φ 0) / δ
    have hlin (u v : ℝ) (huv : u ≤ v) := mvt_lower_bound hφ_cd huv fun c _ ↦ hφ_deriv c
    have hlo : φ (min 0 d) ≤ t := by
      linarith [hlin (min 0 d) 0 (min_le_left _ _), (le_div_iff₀ hδ).mp (min_le_right 0 d)]
    have hhi : t ≤ φ (max 0 d) := by
      linarith [hlin 0 (max 0 d) (le_max_left _ _), (div_le_iff₀ hδ).mp (le_max_right 0 d)]
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc ((min_le_left 0 d).trans (le_max_left 0 d))
      hφ_cd.continuous.continuousOn (⟨hlo, hhi⟩ : t ∈ Icc _ _)
    exact ⟨y, hy, fun y' hy' ↦ hφ_sm.injective (hy'.trans hy.symm)⟩
  let ψ := Function.invFun φ
  have hright : ∀ t : ℝ, φ (ψ t) = t := fun t ↦ Function.invFun_eq (hex t).exists
  have hψ_cont : Continuous ψ := continuousOn_univ.mp <| ODE.strictMono_inv_continuousOn
    (hφ_sm.strictMonoOn univ) (fun _ _ ↦ mem_univ _) (fun t _ ↦ hright t) convex_univ
  exact ⟨hφ_sm, hex, hright, fun y ↦ hφ_sm.injective (hright (φ y)),
    fun t₁ t₂ hlt ↦ hφ_sm.lt_iff_lt.mp (by rw [hright t₁, hright t₂]; exact hlt), hψ_cont,
    fun t ↦ HasDerivAt.of_local_left_inverse hψ_cont.continuousAt (hφ_cd.differentiable
      one_ne_zero (ψ t)).hasDerivAt (hδ.trans_le (hφ_deriv (ψ t))).ne'
      (Eventually.of_forall hright)⟩

private lemma exists_root_of_deriv_pos_left {φ : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_pos_top : ∃ R : ℝ, ∀ y ≥ R, 0 < φ y)
    (hφ_deriv : ∀ y ≤ sInf {u : ℝ | φ u = 0}, δ ≤ deriv φ y) :
    {u : ℝ | φ u = 0}.Nonempty ∧ BddBelow {u : ℝ | φ u = 0} ∧
      φ (sInf {u : ℝ | φ u = 0}) = 0 := by
  let S : Set ℝ := {u : ℝ | φ u = 0}; let r := sInf S
  have hsm : StrictMonoOn φ (Iic r) := strictMonoOn_of_deriv_pos (convex_Iic r)
    hφ_cd.continuous.continuousOn fun y hy ↦ hδ.trans_le (hφ_deriv y (interior_subset hy))
  have hne : S.Nonempty := by
    by_contra hSe; rw [not_nonempty_iff_eq_empty] at hSe
    have hr0 : r = 0 := by simp [r, S, hSe]
    obtain ⟨R, hR⟩ := hφ_pos_top; let d := (-1 - φ 0) / δ
    have hbot := mvt_lower_bound hφ_cd (min_le_left 0 d) fun c hc ↦ hφ_deriv c (hc.2.trans hr0.ge)
    obtain ⟨u, _, hu⟩ := intermediate_value_Icc ((min_le_left 0 d).trans (le_max_right R 0))
      hφ_cd.continuous.continuousOn (⟨by linarith [(le_div_iff₀ hδ).mp (min_le_right 0 d)],
        (hR (max R 0) (le_max_left _ _)).le⟩ : (0 : ℝ) ∈ Icc _ _)
    exact eq_empty_iff_forall_notMem.mp hSe u hu
  have hbdd : BddBelow S := by
    by_contra hnb; have hr0 : r = 0 := Real.sInf_of_not_bddBelow hnb
    obtain ⟨u₂, hu₂S, hu₂⟩ : ∃ u₂ ∈ S, u₂ < 0 := by by_contra! h; exact hnb ⟨0, h⟩
    obtain ⟨u₁, hu₁S, hu₁⟩ : ∃ u₁ ∈ S, u₁ < u₂ := by by_contra! h; exact hnb ⟨u₂, h⟩
    have hlt := hsm (hu₁.le.trans (hu₂.le.trans hr0.ge)) (hu₂.le.trans hr0.ge) hu₁
    change φ u₁ = 0 at hu₁S; change φ u₂ = 0 at hu₂S; linarith
  exact ⟨hne, hbdd, (isClosed_eq hφ_cd.continuous continuous_const).csInf_mem hne hbdd⟩

/-- `AssType ∧ AssGOli` implies `ODEBarrierHypotheses` (with `Cg = 1`, handling `γd = 0` as well
as `γd > 0`). -/
theorem assType_assGOli_satisfies_barrier_hypotheses {Ω : Type*} [MeasurableSpace Ω]
    {fM fS : ℝ → ℝ} {ε S M : Ω → ℝ} {μ : Measure Ω} {K : ℕ} {γc γd : ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hγd : 0 ≤ γd) (hAss : AssType fM fS ε S M μ)
    (hGOli : AssGOli (condMean fM fS γc)) :
    ∃ δ Cf : ℝ,
      ODEBarrierHypotheses K γc γd (effDensity fM fS γc) (condMean fM fS γc) δ 1 Cf := by
  let f := effDensity fM fS γc; let g := condMean fM fS γc
  have hf_lc := isLogConcavePDF_effDensity hAss hγc; have hf_pos := effDensity_pos hAss hγc
  have hf_cd := contDiff_effDensity hAss hγc; have hg_cd := contDiff_condMean hAss hγc
  obtain ⟨hF_pos, hFb_pos, _, _, _, _, hφM_cd, hφM_d, hφP_cd, hφP_d⟩ :=
    barrier_phi_derivs hf_cd hg_cd hf_pos hf_lc.integrable
  obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_one_sub_deriv_of_assType_assGOli hAss hγc hGOli
  have hg_pos := deriv_pos_condMean hAss hγc
  have hCg_le : (1 : ℝ) ≤ (γd + (K : ℝ) * γc) / ((K : ℝ) * γc) := by
    rw [one_le_div (by positivity)]; linarith
  obtain ⟨xStar, _, hleft, hright⟩ := hf_lc.exists_mode_rightDeriv hf_pos
  have hf_diff := hf_cd.differentiable one_ne_zero
  have hdr (y : ℝ) : derivWithin f (Ioi y) y = deriv f y :=
    (hf_diff y).hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi y)
  let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  let φM : ℝ → ℝ := fun u ↦ effCDF f u / f u + u - g u
  let φP : ℝ → ℝ := fun u ↦ -(effSurvival f u / f u) + u - g u
  have hne : (Icc (min xStar z0) (max xStar z0)).Nonempty := nonempty_Icc.mpr min_le_max
  obtain ⟨m₁, _, hm₁⟩ :=
    isCompact_Icc.exists_isMaxOn hne (contDiff_one_iff_deriv.mp hφM_cd).2.continuousOn
  obtain ⟨m₂, _, hm₂⟩ :=
    isCompact_Icc.exists_isMaxOn hne (contDiff_one_iff_deriv.mp hφP_cd).2.continuousOn
  have hd_S (y : ℝ) :=
    (hasDerivAt_effSurvival hAss hγc y).fun_div (hf_diff y).hasDerivAt (hf_pos y).ne'
  refine ⟨δ, max 2 (max (deriv φM m₁) (deriv φP m₂)), hK, hγc, hγd, hδ, zero_lt_one,
    by positivity, hf_cd, hg_cd, hf_pos, hf_lc.integrable, hCg_le,
    fun y ↦ ⟨hδ_le y, by linarith [hg_pos y]⟩,
    fun y ↦ (by linarith [hg_pos y] : 1 - deriv g y < 1).trans_le hCg_le,
    fun y hy ↦ ⟨?_, ?_⟩, fun y hy ↦ ⟨?_, ?_⟩⟩
  · have hnn := hf_lc.deriv_cdf_div_nonneg hf_pos hf_cd y
    simp only [← effCDF_def] at hnn; linarith [hδ_le y]
  · by_cases hyx : y < xStar
    · have hFd := hf_lc.deriv_cdf_div_eq hf_pos hf_cd y; simp only [← effCDF_def] at hFd
      have hle1 : deriv (fun u ↦ effCDF f u / f u) y ≤ 1 := by
        rw [hFd, div_le_one (sq_pos_of_pos (hf_pos y))]
        nlinarith [(hF_pos y).le, show 0 ≤ deriv f y from hdr y ▸ hleft y hyx]
      linarith [hg_pos y, le_max_left (2 : ℝ) (max (deriv φM m₁) (deriv φP m₂))]
    · have h : deriv φM y ≤ deriv φM m₁ :=
        hm₁ ⟨(min_le_left _ _).trans (not_lt.mp hyx), hy.trans (le_max_right _ _)⟩
      exact (hφM_d y ▸ h).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hnn := hf_lc.deriv_neg_survival_div_nonneg hf_pos hf_cd y
    simp only [← effSurvival_def] at hnn; rw [(hd_S y).fun_neg.deriv] at hnn
    rw [(hd_S y).deriv]; linarith [hδ_le y]
  · by_cases hyx : xStar ≤ y
    · have hle1 : -deriv (fun u ↦ effSurvival f u / f u) y ≤ 1 := by
        rw [(hd_S y).deriv, show -((-f y * f y - effSurvival f y * deriv f y) / f y ^ 2) =
          (f y ^ 2 + effSurvival f y * deriv f y) / f y ^ 2 by ring,
          div_le_one (sq_pos_of_pos (hf_pos y))]
        nlinarith [(hFb_pos y).le, show deriv f y ≤ 0 from hdr y ▸ hright y hyx]
      linarith [hg_pos y, le_max_left (2 : ℝ) (max (deriv φM m₁) (deriv φP m₂))]
    · have h : deriv φP y ≤ deriv φP m₂ :=
        hm₂ ⟨(min_le_right _ _).trans hy, (not_le.mp hyx).le.trans (le_max_left _ _)⟩
      exact (hφP_d y ▸ h).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Bridge from `AssODEEx`, integrability of `f`, and compact-gap monotonicity on
`[y_-, (id - g)⁻¹(0)]` and `[(id - g)⁻¹(0), y_+]` to `ODEBarrierHypotheses` with
`Cg < (γd + K * γc) / (K * γc)`. -/
theorem assODEEx_satisfies_barrier_hypotheses {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hγd : 0 ≤ γd) (hf_int : Integrable f volume)
    (hEx : AssODEEx K γc γd f g)
    (hGapM : ∀ y ∈ Set.Icc (sInf {u : ℝ | effCDF f u / f u + u - g u = 0})
        (Function.invFun (fun u : ℝ ↦ u - g u) 0),
      0 < 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y)
    (hGapP : ∀ y ∈ Set.Icc (Function.invFun (fun u : ℝ ↦ u - g u) 0)
        (sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}),
      0 < 1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y) :
    ∃ δ Cg Cf : ℝ, Cg < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc) ∧
      ODEBarrierHypotheses K γc γd f g δ Cg Cf := by
  rcases assODEEx_def K γc γd f g ▸ hEx with
    ⟨hf_cd, hg_cd, hf_pos, δ, Cg, Cf, hδ, hCg, hCf, hCg_lt, hg_bnd, hfM_bnd, hfP_bnd⟩
  obtain ⟨hF_pos, hFb_pos, _, _, hφ0_cd, hφ0_d, hφM_cd, hφM_d, hφP_cd, hφP_d⟩ :=
    barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  obtain ⟨hφ0_sm, _, hφ0_right, _⟩ :=
    deriv_pos_invFun_global hδ hφ0_cd fun y ↦ (hφ0_d y).symm ▸ (hg_bnd y).1
  have hz0 := hφ0_right 0; let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  let φM : ℝ → ℝ := fun y ↦ effCDF f y / f y + y - g y
  let φP : ℝ → ℝ := fun y ↦ -(effSurvival f y / f y) + y - g y
  let yMinus := sInf {u : ℝ | φM u = 0}; let yPlus := sSup {u : ℝ | φP u = 0}
  obtain ⟨_, _, hyM_eq⟩ := exists_root_of_deriv_pos_left hδ hφM_cd ⟨z0, fun y hy ↦ by
    have := hz0 ▸ hφ0_sm.monotone hy; have := div_pos (hF_pos y) (hf_pos y); linarith⟩
    fun y hy ↦ (hφM_d y).symm ▸ (hfM_bnd y hy).1
  have hyMinus_lt : yMinus < z0 := hφ0_sm.lt_iff_lt.mp <| by
    have := div_pos (hF_pos yMinus) (hf_pos yMinus); change φM yMinus = 0 at hyM_eq; linarith
  let φPn : ℝ → ℝ := fun u ↦ -φP (-u)
  have hyP_neg : -sInf {u : ℝ | φPn u = 0} = yPlus := by
    rw [show {u : ℝ | φPn u = 0} = -{u : ℝ | φP u = 0} from
      Set.ext fun _ ↦ by dsimp [φPn]; exact neg_eq_zero, Real.sInf_neg, neg_neg]
  obtain ⟨_, _, hyP_neg_eq⟩ := exists_root_of_deriv_pos_left hδ (contDiff_neg_comp_neg hφP_cd)
    ⟨-z0, fun u hu ↦ by
      have := hz0 ▸ hφ0_sm.monotone (show -u ≤ z0 by linarith)
      have := div_pos (hFb_pos (-u)) (hf_pos (-u)); linarith⟩
    fun u hu ↦ (deriv_neg_comp_neg hφP_cd u).symm ▸ (hφP_d (-u)).symm ▸
      (hfP_bnd (-u) (by change yPlus ≤ -u; rw [← hyP_neg]; linarith)).1
  have hz0_lt : z0 < yPlus := hφ0_sm.lt_iff_lt.mp <| by
    have := div_pos (hFb_pos yPlus) (hf_pos yPlus)
    change -φP (-sInf {u : ℝ | φPn u = 0}) = 0 at hyP_neg_eq
    rw [hyP_neg] at hyP_neg_eq; dsimp [φP] at hyP_neg_eq; linarith
  have hM'_c := (contDiff_one_iff_deriv.mp hφM_cd).2
  have hP'_c := (contDiff_one_iff_deriv.mp hφP_cd).2
  have hI1 := nonempty_Icc.mpr hyMinus_lt.le; have hI2 := nonempty_Icc.mpr hz0_lt.le
  obtain ⟨m₁, hm₁m, hm₁⟩ := isCompact_Icc.exists_isMinOn hI1 hM'_c.continuousOn
  obtain ⟨M₁, _, hM₁⟩ := isCompact_Icc.exists_isMaxOn hI1 hM'_c.continuousOn
  obtain ⟨m₂, hm₂m, hm₂⟩ := isCompact_Icc.exists_isMinOn hI2 hP'_c.continuousOn
  obtain ⟨M₂, _, hM₂⟩ := isCompact_Icc.exists_isMaxOn hI2 hP'_c.continuousOn
  refine ⟨min δ (min (deriv φM m₁) (deriv φP m₂)), Cg, max Cf (max (deriv φM M₁) (deriv φP M₂)),
    hCg_lt, odeBarrierHypotheses_iff.mpr ⟨hK, hγc, hγd, lt_min hδ (lt_min ((hφM_d m₁).symm ▸
      hGapM m₁ hm₁m) ((hφP_d m₂).symm ▸ hGapP m₂ hm₂m)), hCg,
    lt_of_lt_of_le hCf (le_max_left _ _), hf_cd, hg_cd, hf_pos, hf_int, hCg_lt.le,
    fun y ↦ ⟨(min_le_left _ _).trans (hg_bnd y).1, (hg_bnd y).2⟩,
    fun y ↦ (hg_bnd y).2.trans_lt hCg_lt, fun y hy ↦ ⟨?_, ?_⟩, fun y hy ↦ ⟨?_, ?_⟩⟩⟩
  · rcases le_or_gt y yMinus with h | h; · exact (min_le_left _ _).trans (hfM_bnd y h).1
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (hφM_d y ▸ hm₁ ⟨h.le, hy⟩))
  · rcases le_or_gt y yMinus with h | h; · exact (hfM_bnd y h).2.trans (le_max_left _ _)
    have h : deriv φM y ≤ deriv φM M₁ := hM₁ ⟨h.le, hy⟩
    exact (hφM_d y ▸ h).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rcases le_or_gt yPlus y with h | h; · exact (min_le_left _ _).trans (hfP_bnd y h).1
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (hφP_d y ▸ hm₂ ⟨hy, h.le⟩))
  · rcases le_or_gt yPlus y with h | h; · exact (hfP_bnd y h).2.trans (le_max_left _ _)
    have h : deriv φP y ≤ deriv φP M₂ := hM₂ ⟨hy, h.le⟩
    exact (hφP_d y ▸ h).trans ((le_max_right _ _).trans (le_max_right _ _))

end BasicCalculusAndBridges

section BarrierEstimates

private lemma inv_scaled_deriv_bounds {ψ : ℝ → ℝ} {c k n d l u : ℝ} (hc : 0 ≤ c) (hl : 0 < l)
    (hd_l : l ≤ d) (hd_u : d ≤ u) (hd : HasDerivAt ψ d⁻¹ (c * n)) :
    HasDerivAt (fun t ↦ ψ (c * t) - k * t) (c / d - k) n ∧
      c / u - k ≤ c / d - k ∧ c / d - k ≤ c / l - k :=
  ⟨((hd.comp n (by simpa using (hasDerivAt_id n).const_mul c)).sub
      (by simpa using (hasDerivAt_id n).const_mul k)).congr_deriv (by rw [div_eq_mul_inv]; ring),
    by linarith [div_le_div_of_nonneg_left hc (hl.trans_le hd_l) hd_u],
    by linarith [div_le_div_of_nonneg_left hc hl hd_l]⟩

private lemma deriv_pos_invFunOn_Iic {φ : ℝ → ℝ} {δ b : ℝ} (hδ : 0 < δ)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_deriv : ∀ y ≤ b, δ ≤ deriv φ y) :
    let ψ := Function.invFunOn φ (Set.Iic b)
    StrictMonoOn φ (Set.Iic b) ∧
      (∀ t < φ b, ψ t < b ∧ φ (ψ t) = t ∧ (∀ y ≤ b, φ y = t → y = ψ t) ∧
        ContinuousAt ψ t ∧ HasDerivAt ψ (deriv φ (ψ t))⁻¹ t) ∧
      (∀ y ≤ b, ψ (φ y) = y) := by
  let ψ := Function.invFunOn φ (Iic b)
  have hφ_sm : StrictMonoOn φ (Iic b) := strictMonoOn_of_deriv_pos (convex_Iic b)
    hφ_cd.continuous.continuousOn fun y hy ↦ hδ.trans_le (hφ_deriv y (interior_subset hy))
  have hex : ∀ t < φ b, ∃ y ∈ Iic b, φ y = t := fun t ht ↦ by
    let a := min (b - 1) (b + (t - φ b) / δ)
    have ha_lt : a < b := min_lt_of_left_lt (by linarith)
    have hd : a - b ≤ (t - φ b) / δ := sub_le_iff_le_add'.mpr (min_le_right _ _)
    obtain ⟨y, hyIcc, hy_eq⟩ := intermediate_value_Icc ha_lt.le hφ_cd.continuous.continuousOn
      ⟨by linarith [mvt_lower_bound hφ_cd ha_lt.le fun c hc ↦ hφ_deriv c hc.2,
        (le_div_iff₀ hδ).mp hd], ht.le⟩
    exact ⟨y, hyIcc.2, hy_eq⟩
  have hlt : ∀ t < φ b, ψ t < b := fun t ht ↦ (Function.invFunOn_mem (hex t ht)).lt_of_ne
    fun heq ↦ ht.ne (by rw [← Function.invFunOn_eq (hex t ht), heq])
  have heq : ∀ t < φ b, φ (ψ t) = t := fun t ht ↦ Function.invFunOn_eq (hex t ht)
  have hcont : ∀ t < φ b, ContinuousAt ψ t := fun t ht ↦
    (ODE.strictMono_inv_continuousOn hφ_sm (fun s hs ↦ (hlt s hs).le)
      heq (convex_Iic b)).continuousAt (isOpen_Iio.mem_nhds ht)
  exact ⟨hφ_sm, fun t ht ↦ ⟨hlt t ht, heq t ht, fun y hy hy_eq ↦
      hφ_sm.injOn hy (Function.invFunOn_mem (hex t ht)) (hy_eq.trans (heq t ht).symm),
    hcont t ht, HasDerivAt.of_local_left_inverse (hcont t ht)
      (hφ_cd.differentiable one_ne_zero (ψ t)).hasDerivAt
      (hδ.trans_le (hφ_deriv (ψ t) (hlt t ht).le)).ne'
      (eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ heq s hs)⟩,
    fun y hy ↦ hφ_sm.injOn (Function.invFunOn_apply_mem hy) hy (Function.invFunOn_apply_eq hy)⟩

private lemma deriv_pos_invFunOn_Ici {φ : ℝ → ℝ} {δ b : ℝ} (hδ : 0 < δ)
    (hφ_cd : ContDiff ℝ 1 φ) (hφ_deriv : ∀ y ≥ b, δ ≤ deriv φ y) :
    let ψ := Function.invFunOn φ (Set.Ici b)
    StrictMonoOn φ (Set.Ici b) ∧
      (∀ t > φ b, b < ψ t ∧ φ (ψ t) = t ∧ (∀ y ≥ b, φ y = t → y = ψ t) ∧
        ContinuousAt ψ t ∧ HasDerivAt ψ (deriv φ (ψ t))⁻¹ t) := by
  let φn : ℝ → ℝ := fun u ↦ -φ (-u)
  obtain ⟨hsm_n, hprops_n, _⟩ := deriv_pos_invFunOn_Iic (b := -b) hδ
    (contDiff_neg_comp_neg hφ_cd) fun u _ ↦ (deriv_neg_comp_neg hφ_cd u).symm ▸ hφ_deriv (-u)
      (by linarith)
  have hφ_sm : StrictMonoOn φ (Ici b) := fun x hx y hy hxy ↦ by
    have h1 := hsm_n (neg_le_neg (mem_Ici.mp hy)) (neg_le_neg (mem_Ici.mp hx)) (neg_lt_neg hxy)
    simpa [φn] using h1
  let ψ := Function.invFunOn φ (Ici b); let ψn := Function.invFunOn φn (Iic (-b))
  have hnt : ∀ t > φ b, -t < φn (-b) := fun t ht ↦ by simp only [φn, neg_neg]; linarith
  have hex : ∀ t > φ b, ∃ y ∈ Ici b, φ y = t := fun t ht ↦
    let ⟨_, hn_eq, _⟩ := hprops_n (-t) (hnt t ht)
    ⟨-ψn (-t), mem_Ici.mpr (by linarith), by change -φ (-ψn (-t)) = -t at hn_eq; linarith⟩
  have heq_neg : ∀ t > φ b, ψ t = -ψn (-t) := fun t ht ↦
    let ⟨_, hn_eq, _⟩ := hprops_n (-t) (hnt t ht)
    hφ_sm.injOn (Function.invFunOn_mem (hex t ht)) (mem_Ici.mpr (by linarith)) <| by
      change -φ (-ψn (-t)) = -t at hn_eq; rw [Function.invFunOn_eq (hex t ht)]; linarith
  refine ⟨hφ_sm, fun t ht ↦ ?_⟩
  obtain ⟨_, _, _, hn_cont, hn_deriv⟩ := hprops_n (-t) (hnt t ht)
  have hev : ψ =ᶠ[𝓝 t] fun s ↦ -ψn (-s) := eventually_of_mem (Ioi_mem_nhds ht) fun _ ↦ heq_neg _
  exact ⟨by change b < ψ t; rw [heq_neg t ht]; linarith, Function.invFunOn_eq (hex t ht),
    fun y hy hy_eq ↦ hφ_sm.injOn hy (Function.invFunOn_mem (hex t ht))
      (hy_eq.trans (Function.invFunOn_eq (hex t ht)).symm),
    ((hn_cont.comp continuousAt_neg).neg).congr_of_eventuallyEq hev,
    ((hn_deriv.comp t (hasDerivAt_id t).neg).fun_neg.congr_of_eventuallyEq hev).congr_deriv
      (by rw [deriv_neg_comp_neg hφ_cd (ψn (-t)),
        show -ψn (-t) = ψ t from (heq_neg t ht).symm]; ring)⟩

/-- Basic properties, identity `A(n, w n) = 0`, and derivative bounds (`\label{eq:w prime}`)
for `odeUpperMinus` and `odeLowerPlus`. -/
theorem odeUpperMinus_props {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) :
    let w := odeUpperMinus K γc γd g
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    odeLowerPlus K γc γd g = w ∧ w 0 = z0 ∧ Continuous w ∧
      (∀ n : ℝ, odeNumA K γc γd g n (w n) = 0) ∧
      (∀ n ≤ 0, w n + (K : ℝ) * γc * n ≤ z0) ∧ (∀ n ≥ 0, z0 ≤ w n + (K : ℝ) * γc * n) ∧
      (∀ n : ℝ, ∃ w' : ℝ, HasDerivAt w w' n ∧
        (γd + (K : ℝ) * γc) / Cg - (K : ℝ) * γc ≤ w' ∧
        w' ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc ∧ 0 < w') := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨hK, hγc, hγd, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, hg_lt, _⟩
  obtain ⟨_, _, _, _, hφ0_cd, hφ0_d, _⟩ := barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  obtain ⟨_, _, hright, _, hψ_sm, hψ_cont, hψ_deriv⟩ :=
    deriv_pos_invFun_global hδ hφ0_cd fun y ↦ (hφ0_d y).symm ▸ (hg_bnd y).1
  let ψ0 := Function.invFun (fun u : ℝ ↦ u - g u); let c := γd + (K : ℝ) * γc
  have hc_pos : 0 < c := by positivity
  refine ⟨rfl, by simp [odeUpperMinus_def],
    (hψ_cont.comp (continuous_const.mul continuous_id)).sub (continuous_const.mul continuous_id),
    fun n ↦ ?_,
    fun n hn ↦ by simpa [odeUpperMinus_def, ψ0] using
      hψ_sm.monotone (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hn),
    fun n hn ↦ by simpa [odeUpperMinus_def, ψ0] using hψ_sm.monotone (mul_nonneg hc_pos.le hn),
    fun n ↦ ?_⟩
  · have hr := hright (c * n); simp only [odeUpperMinus_def, odeNumA_apply] at hr ⊢
    change ψ0 (c * n) - g (ψ0 (c * n)) = c * n at hr
    rw [show ψ0 ((γd + ↑K * γc) * n) - ↑K * γc * n + ↑K * γc * n = ψ0 (c * n) by ring]
    dsimp [c] at hr; linarith
  · let y := ψ0 (c * n)
    obtain ⟨hd, h1, h2⟩ := inv_scaled_deriv_bounds (k := (K : ℝ) * γc) hc_pos.le hδ
      (hg_bnd y).1 (hg_bnd y).2 ((hψ_deriv (c * n)).congr_deriv (by rw [hφ0_d y]))
    exact ⟨_, hd, h1, h2, sub_pos.mpr <| (lt_div_iff₀ (hδ.trans_le (hg_bnd y).1)).mpr
      (by linarith [(lt_div_iff₀ (by positivity : 0 < (K : ℝ) * γc)).mp (hg_lt y)])⟩

/-- Properties, root identity `B_-(n, v n) = 0`, `v < w`, and derivative bounds
(`\label{eq:v prime}`) for `odeLowerMinus` on `(-∞, 0]`. -/
theorem odeLowerMinus_props {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) :
    let v := odeLowerMinus K γc γd f g
    let w := odeUpperMinus K γc γd g
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
    v 0 = yMinus ∧ ContinuousOn v (Set.Iic 0) ∧
      (∀ n ≤ 0, v n < w n ∧ v n + (K : ℝ) * γc * n < z0 ∧
        odeDenMinus K γc γd f g n (v n) = 0) ∧
      (∀ n ≤ 0, ∃ v' : ℝ, HasDerivAt v v' n ∧
        (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc ≤ v' ∧
        v' ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨hK, hγc, hγd, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, hfM_bnd, _⟩
  obtain ⟨hF_pos, _, _, _, hφ0_cd, hφ0_d, hφM_cd, hφM_d, _⟩ :=
    barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  obtain ⟨hφ0_sm, _, hφ0_r, _⟩ :=
    deriv_pos_invFun_global hδ hφ0_cd fun y ↦ (hφ0_d y).symm ▸ (hg_bnd y).1
  have hz0 := hφ0_r 0; let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  let φM : ℝ → ℝ := fun u ↦ effCDF f u / f u + u - g u
  obtain ⟨hφM_sm, hprops, _⟩ :=
    deriv_pos_invFunOn_Iic hδ hφM_cd fun y hy ↦ (hφM_d y).symm ▸ (hfM_bnd y hy).1
  let ψM := Function.invFunOn φM (Iic z0); let c := γd + (K : ℝ) * γc
  have hc_pos : 0 < c := by positivity
  have hφM_z0 : 0 < φM z0 := by have := div_pos (hF_pos z0) (hf_pos z0); dsimp [φM]; linarith
  let v := odeLowerMinus K γc γd f g; let w := odeUpperMinus K γc γd g
  have hv_eq (t : ℝ) : v t + (K : ℝ) * γc * t = ψM (c * t) := by
    simp [v, odeLowerMinus_def, ψM, φM, z0, c]
  have hcn (n : ℝ) (hn : n ≤ 0) : c * n < φM z0 :=
    (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hn).trans_lt hφM_z0
  have hv0_root : v 0 = sInf {u : ℝ | φM u = 0} := by
    obtain ⟨_, heq0, huniq0, _⟩ := hprops 0 hφM_z0
    have hset : {u : ℝ | φM u = 0} = {ψM 0} := Set.ext fun u ↦ ⟨fun hu ↦ by
      rcases le_or_gt u z0 with h | h; · exact huniq0 u h hu
      · have := hφ0_sm h; have := div_pos (hF_pos u) (hf_pos u); change φM u = 0 at hu
        dsimp [φM] at hu; linarith, fun hu ↦ hu ▸ heq0⟩
    rw [show v 0 = ψM 0 by simpa using hv_eq 0, hset, csInf_singleton]
  have hw_spec := odeUpperMinus_props hB
  refine ⟨hv0_root, fun n hn ↦ let ⟨_, _, _, hcψ, _⟩ := hprops (c * n) (hcn n hn)
    ((hcψ.comp (continuousAt_const.mul continuousAt_id)).sub
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨hlt, heq, _⟩ := hprops (c * n) (hcn n hn)
    have hvn_lt : v n + (K : ℝ) * γc * n < z0 := hv_eq n ▸ hlt
    have heq' : φM (v n + (K : ℝ) * γc * n) = c * n := hv_eq n ▸ heq
    have hw_A := hw_spec.2.2.2.1 n; rw [odeNumA_apply] at hw_A
    refine ⟨lt_of_not_ge fun hle ↦ ?_, hvn_lt, by
      rw [odeDenMinus_def, odeNumA_apply]; dsimp [φM, c] at heq'; linarith⟩
    have := hφM_sm.monotoneOn (hw_spec.2.2.2.2.1 n hn) hvn_lt.le (by linarith)
    have := div_pos (hF_pos (w n + (K : ℝ) * γc * n)) (hf_pos (w n + (K : ℝ) * γc * n))
    dsimp [φM, c] at heq' this; linarith
  · obtain ⟨hlt, _, _, _, hdψ⟩ := hprops (c * n) (hcn n hn)
    have hy_bnd := hfM_bnd (ψM (c * n)) hlt.le; rw [← hφM_d (ψM (c * n))] at hy_bnd
    exact ⟨_, inv_scaled_deriv_bounds (k := (K : ℝ) * γc) hc_pos.le hδ hy_bnd.1 hy_bnd.2 hdψ⟩

/-- Properties, root identity `B_+(n, v_+ n) = 0`, `w_+ < v_+`, and derivative bounds for
`odeUpperPlus` on `[0, ∞)`. -/
theorem odeUpperPlus_props {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) :
    let wPlus := odeLowerPlus K γc γd g
    let vPlus := odeUpperPlus K γc γd f g
    let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
    let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
    vPlus 0 = yPlus ∧ ContinuousOn vPlus (Set.Ici 0) ∧
      (∀ n ≥ 0, wPlus n < vPlus n ∧ z0 < vPlus n + (K : ℝ) * γc * n ∧
        odeDenPlus K γc γd f g n (vPlus n) = 0) ∧
      (∀ n ≥ 0, ∃ v' : ℝ, HasDerivAt vPlus v' n ∧
        (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc ≤ v' ∧
        v' ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨hK, hγc, hγd, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, _, hfP_bnd⟩
  obtain ⟨_, hFb_pos, _, _, hφ0_cd, hφ0_d, _, _, hφP_cd, hφP_d⟩ :=
    barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  obtain ⟨hφ0_sm, _, hφ0_r, _⟩ :=
    deriv_pos_invFun_global hδ hφ0_cd fun y ↦ (hφ0_d y).symm ▸ (hg_bnd y).1
  have hz0 := hφ0_r 0; let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  let φP : ℝ → ℝ := fun u ↦ -(effSurvival f u / f u) + u - g u
  obtain ⟨hφP_sm, hprops⟩ :=
    deriv_pos_invFunOn_Ici hδ hφP_cd fun y hy ↦ (hφP_d y).symm ▸ (hfP_bnd y hy).1
  let ψP := Function.invFunOn φP (Ici z0); let c := γd + (K : ℝ) * γc
  have hc_pos : 0 < c := by positivity
  have hφP_z0 : φP z0 < 0 := by have := div_pos (hFb_pos z0) (hf_pos z0); dsimp [φP]; linarith
  let vPlus := odeUpperPlus K γc γd f g; let wPlus := odeLowerPlus K γc γd g
  have hv_eq (t : ℝ) : vPlus t + (K : ℝ) * γc * t = ψP (c * t) := by
    simp [vPlus, odeUpperPlus_def, ψP, φP, z0, c]
  have hcn (n : ℝ) (hn : 0 ≤ n) : φP z0 < c * n := hφP_z0.trans_le (mul_nonneg hc_pos.le hn)
  have hv0_root : vPlus 0 = sSup {u : ℝ | φP u = 0} := by
    obtain ⟨_, heq0, huniq0, _⟩ := hprops 0 hφP_z0
    have hset : {u : ℝ | φP u = 0} = {ψP 0} := Set.ext fun u ↦ ⟨fun hu ↦ by
      rcases le_or_gt z0 u with h | h; · exact huniq0 u h hu
      · have := hφ0_sm h; have := div_pos (hFb_pos u) (hf_pos u); change φP u = 0 at hu
        dsimp [φP] at hu; linarith, fun hu ↦ hu ▸ heq0⟩
    rw [show vPlus 0 = ψP 0 by simpa using hv_eq 0, hset, csSup_singleton]
  have hw_spec := odeUpperMinus_props hB
  refine ⟨hv0_root, fun n hn ↦ let ⟨_, _, _, hcψ, _⟩ := hprops (c * n) (hcn n hn)
    ((hcψ.comp (continuousAt_const.mul continuousAt_id)).sub
      (continuousAt_const.mul continuousAt_id)).continuousWithinAt, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨hgt, heq, _⟩ := hprops (c * n) (hcn n hn)
    have hvn_gt : z0 < vPlus n + (K : ℝ) * γc * n := hv_eq n ▸ hgt
    have heq' : φP (vPlus n + (K : ℝ) * γc * n) = c * n := hv_eq n ▸ heq
    have hw_eq := hw_spec.1; have hw_z := hw_eq ▸ hw_spec.2.2.2.2.2.1 n hn
    have hw_A := hw_spec.2.2.2.1 n; rw [← hw_eq, odeNumA_apply] at hw_A
    refine ⟨lt_of_not_ge fun hle ↦ ?_, hvn_gt, by
      rw [odeDenPlus_def, odeNumA_apply]; dsimp [φP, c] at heq'; linarith⟩
    have := hφP_sm.monotoneOn hvn_gt.le hw_z (by linarith)
    have := div_pos (hFb_pos (wPlus n + (K : ℝ) * γc * n)) (hf_pos (wPlus n + (K : ℝ) * γc * n))
    dsimp [φP, c] at heq' this; linarith
  · obtain ⟨hgt, _, _, _, hdψ⟩ := hprops (c * n) (hcn n hn)
    have hy_bnd := hfP_bnd (ψP (c * n)) hgt.le; rw [← hφP_d (ψP (c * n))] at hy_bnd
    exact ⟨_, inv_scaled_deriv_bounds (k := (K : ℝ) * γc) hc_pos.le hδ hy_bnd.1 hy_bnd.2 hdψ⟩

/-- Comparison bounds on `A(n, z)` and `B_-(n, z)` for `n ≤ 0` and `v(n) ≤ z ≤ w(n)`
(`\label{eq:pf:thm:ODE:A comp}`, `\label{eq:pf:thm:ODE:B comp}`). -/
theorem odeNumA_odeDenMinus_bounds {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) {n z : ℝ} (hn : n ≤ 0)
    (hvz : odeLowerMinus K γc γd f g n ≤ z) (hzw : z ≤ odeUpperMinus K γc γd g n) :
    δ * (odeUpperMinus K γc γd g n - z) ≤ odeNumA K γc γd g n z ∧
      odeNumA K γc γd g n z ≤ Cg * (odeUpperMinus K γc γd g n - z) ∧
      δ * (z - odeLowerMinus K γc γd f g n) ≤ odeDenMinus K γc γd f g n z ∧
      odeDenMinus K γc γd f g n z ≤ Cf * (z - odeLowerMinus K γc γd f g n) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨_, _, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, hfM_bnd, _⟩
  obtain ⟨_, _, _, _, hφ0_cd, hφ0_d, hφM_cd, hφM_d, _⟩ :=
    barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  have hw_s := odeUpperMinus_props hB; have hv_s := odeLowerMinus_props hB
  let v := odeLowerMinus K γc γd f g; let w := odeUpperMinus K γc γd g
  let φ0 : ℝ → ℝ := fun u ↦ u - g u; let φM : ℝ → ℝ := fun u ↦ effCDF f u / f u + u - g u
  let k := (K : ℝ) * γc
  have hmvt_A := mvt_interval_bounds hφ0_cd (by linarith : z + k * n ≤ w n + k * n)
    fun y _ ↦ hφ0_d y ▸ hg_bnd y
  have hA_eq : odeNumA K γc γd g n z = φ0 (w n + k * n) - φ0 (z + k * n) := by
    have hw_A := hw_s.2.2.2.1 n; rw [odeNumA_apply] at hw_A ⊢; dsimp [φ0, k] at *; linarith
  have hmvt_B := mvt_interval_bounds hφM_cd (by linarith : v n + k * n ≤ z + k * n)
    fun y hy ↦ hφM_d y ▸ hfM_bnd y (hy.2.trans (by linarith [hw_s.2.2.2.2.1 n hn]))
  have hB_eq : odeDenMinus K γc γd f g n z = φM (z + k * n) - φM (v n + k * n) := by
    have hv_B := (hv_s.2.2.1 n hn).2.2
    rw [odeDenMinus_def, odeNumA_apply] at hv_B ⊢; dsimp [φM, k] at *; linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Comparison bounds on `A(n, z)` and `B_+(n, z)` for `n ≥ 0` and `w_+(n) ≤ z ≤ v_+(n)`. -/
theorem odeNumA_odeDenPlus_bounds {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) {n z : ℝ} (hn : 0 ≤ n)
    (hwz : odeLowerPlus K γc γd g n ≤ z) (hzv : z ≤ odeUpperPlus K γc γd f g n) :
    -Cg * (z - odeLowerPlus K γc γd g n) ≤ odeNumA K γc γd g n z ∧
      odeNumA K γc γd g n z ≤ -δ * (z - odeLowerPlus K γc γd g n) ∧
      -Cf * (odeUpperPlus K γc γd f g n - z) ≤ odeDenPlus K γc γd f g n z ∧
      odeDenPlus K γc γd f g n z ≤ -δ * (odeUpperPlus K γc γd f g n - z) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨_, _, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, _, hfP_bnd⟩
  obtain ⟨_, _, _, _, hφ0_cd, hφ0_d, _, _, hφP_cd, hφP_d⟩ :=
    barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  have hw_s := odeUpperMinus_props hB; have hv_s := odeUpperPlus_props hB
  let wPlus := odeLowerPlus K γc γd g; let vPlus := odeUpperPlus K γc γd f g
  let φ0 : ℝ → ℝ := fun u ↦ u - g u; let φP : ℝ → ℝ := fun u ↦ -(effSurvival f u / f u) + u - g u
  let k := (K : ℝ) * γc
  have hmvt_A := mvt_interval_bounds hφ0_cd (by linarith : wPlus n + k * n ≤ z + k * n)
    fun y _ ↦ hφ0_d y ▸ hg_bnd y
  have hw_eq := hw_s.1; have hw_z0 := hw_eq ▸ hw_s.2.2.2.2.2.1 n hn
  have hA_eq : odeNumA K γc γd g n z = -(φ0 (z + k * n) - φ0 (wPlus n + k * n)) := by
    have hw_A := hw_s.2.2.2.1 n
    rw [← hw_eq] at hw_A; rw [odeNumA_apply] at hw_A ⊢; dsimp [φ0, k] at *; linarith
  have hmvt_B := mvt_interval_bounds hφP_cd (by linarith : z + k * n ≤ vPlus n + k * n)
    fun y hy ↦ hφP_d y ▸ hfP_bnd y (hw_z0.trans (by linarith [hy.1]))
  have hB_eq : odeDenPlus K γc γd f g n z = -(φP (vPlus n + k * n) - φP (z + k * n)) := by
    have hv_B := (hv_s.2.2.1 n hn).2.2
    rw [odeDenPlus_def, odeNumA_apply] at hv_B ⊢; dsimp [φP, k] at *; linarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end BarrierEstimates

section QuadraticRecipe

/-- Under `ODEBarrierHypotheses`, `δ < Cf` always holds strictly at `z0 = (id - g)⁻¹(0)`. -/
theorem ODEBarrierHypotheses.delta_lt_Cf {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) : δ < Cf := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨_, _, _, hδ, _, _, hf_cd, hg_cd, hf_pos, hf_int, _, hg_bnd, _, hfM_bnd, hfP_bnd⟩
  obtain ⟨hF_pos, hFb_pos, _, hF_deriv, hFb_deriv, _⟩ := integrable_eff_props hf_cd hf_pos hf_int
  let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
  have hM := hfM_bnd z0 le_rfl; have hP := hfP_bnd z0 le_rfl; have hg0 := (hg_bnd z0).1
  by_contra! hle
  have hf_sq : 0 < f z0 ^ 2 := sq_pos_of_pos (hf_pos z0)
  have hf_d := (hf_cd.differentiable one_ne_zero z0).hasDerivAt
  have hF_le := ((hF_deriv z0).fun_div hf_d (hf_pos z0).ne').deriv ▸
    (by linarith : deriv (fun u ↦ effCDF f u / f u) z0 ≤ 0)
  have hFb_ge := ((hFb_deriv z0).fun_div hf_d (hf_pos z0).ne').deriv ▸
    (by linarith : 0 ≤ deriv (fun u ↦ effSurvival f u / f u) z0)
  nlinarith [(div_le_iff₀ hf_sq).mp (by simpa using hF_le),
    (le_div_iff₀ hf_sq).mp (by simpa using hFb_ge), hF_pos z0, hFb_pos z0, hf_pos z0]

/-- Any `εv, εw ∈ (0, 1)` satisfying the two quadratic inequalities (`July26.tex:953-954`)
automatically satisfy `εv + εw < 1` (`July26.tex:956`). -/
theorem eps_add_lt_one_of_odeEpsCond {K : ℕ} {γc γd δ Cg Cf εv εw : ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hγd : 0 ≤ γd) (hδ : 0 < δ) (hδCg : δ ≤ Cg) (hδCf : δ < Cf)
    (hεv : εv ∈ Set.Ioo 0 1) (hεw : εw ∈ Set.Ioo 0 1)
    (hCv : odeLowerEpsCond K γc γd δ Cf εv) (hCw : odeUpperEpsCond K γc γd δ Cg Cf εw) :
    εv + εw < 1 := by
  rw [odeLowerEpsCond_iff] at hCv; rw [odeUpperEpsCond_iff] at hCw
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
  set a := γd + (K : ℝ) * γc; set b := ((K : ℝ) - 1) * γc; have hc : 0 < a := by positivity
  have h1w : (0 : ℝ) < 1 - εw := sub_pos.mpr hεw.2
  have hLHS : b * (εw / (1 - εw)) ≤ b * Cg * εw / (δ * (1 - εw)) := by
    rw [le_div_iff₀ (mul_pos hδ h1w), show b * (εw / (1 - εw)) * (δ * (1 - εw)) = b * δ * εw by
      field_simp [h1w.ne']]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδCg (by positivity)) hεw.1.le
  have hRHS : b * δ * (1 - εv) / (Cf * εv) < b * ((1 - εv) / εv) := by
    rw [show b * δ * (1 - εv) / (Cf * εv) = b * ((1 - εv) / εv) * (δ / Cf) by ring]
    exact mul_lt_of_lt_one_right (mul_pos (mul_pos hK1 hγc) (div_pos (sub_pos.mpr hεv.2) hεv.1))
      ((div_lt_one (hδ.trans hδCf)).mpr hδCf)
  have hratio' : εw / (1 - εw) < (1 - εv) / εv := lt_of_mul_lt_mul_left (by
    linarith [div_le_div_of_nonneg_left (mul_nonneg h1w.le hc.le) hδ hδCg,
      div_lt_div_of_pos_left (mul_pos hεw.1 hc) hδ hδCf,
      show (1 - εw) * a / δ + εw * a / δ = a / δ by ring]) (mul_nonneg hK1.le hγc.le)
  rw [div_lt_div_iff₀ h1w hεv.1] at hratio'; linarith

/-- Existence of the exact quadratic root `εv ∈ (0, 1)` solving `odeLowerEpsCond` with
equality (`\label{rem:recipe}(a)`, `July26.tex:953`). -/
theorem exists_lower_eps_root {K : ℕ} {γc γd δ Cf : ℝ} (hK : 2 ≤ K) (hγc : 0 < γc)
    (hδ : 0 < δ) (hδ_lt : δ < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc)) (hCf : 0 < Cf) :
    ∃ εv ∈ Set.Ioo (0 : ℝ) 1,
      ((γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc -
        ((K : ℝ) - 1) * γc * δ * (1 - εv) / (Cf * εv) = 0) ∧
      odeLowerEpsCond K γc γd δ Cf εv := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
  have hk : 0 < (K : ℝ) * γc := mul_pos (by positivity) hγc
  set a := (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc; set b := ((K : ℝ) - 1) * γc * δ / Cf
  have ha : 0 < a := sub_pos.mpr ((lt_div_iff₀ hδ).mpr (by linarith [(lt_div_iff₀ hk).mp hδ_lt]))
  have hb : 0 < b := div_pos (mul_pos (mul_pos hK1 hγc) hδ) hCf
  have heq : (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc -
      ((K : ℝ) - 1) * γc * δ * (1 - b / (a + b)) / (Cf * (b / (a + b))) = 0 := by
    rw [show (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc = a from rfl,
      show ((K : ℝ) - 1) * γc * δ = b * Cf by dsimp [b]; field_simp [hCf.ne']]
    field_simp [ha.ne', hb.ne', hCf.ne']; ring
  exact ⟨b / (a + b), ⟨div_pos hb (add_pos ha hb), (div_lt_one (add_pos ha hb)).mpr
    (lt_add_of_pos_left b ha)⟩, heq, odeLowerEpsCond_iff.mpr heq.le⟩

/-- Existence of the exact quadratic root `εw ∈ (0, 1)` solving `odeUpperEpsCond` with
equality (`\label{rem:recipe}(a)`, `July26.tex:954`). -/
theorem exists_upper_eps_root {K : ℕ} {γc γd δ Cg Cf : ℝ} (hK : 2 ≤ K) (hγc : 0 < γc)
    (hδ : 0 < δ) (hCg : 0 < Cg) (hCg_lt : Cg < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc))
    (hCf : 0 < Cf) :
    ∃ εw ∈ Set.Ioo (0 : ℝ) 1,
      ((1 - εw) * (γd + (K : ℝ) * γc) / Cg + εw * (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc -
        ((K : ℝ) - 1) * γc * Cg * εw / (δ * (1 - εw)) = 0) ∧
      odeUpperEpsCond K γc γd δ Cg Cf εw := by
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
  have hk : 0 < (K : ℝ) * γc := mul_pos (by positivity) hγc
  set c := γd + (K : ℝ) * γc
  have hc : 0 < c := lt_trans (mul_pos hCg hk) ((lt_div_iff₀ hk).mp hCg_lt)
  let φ : ℝ → ℝ := fun ε ↦ (1 - ε) * c / Cg + ε * c / Cf - (K : ℝ) * γc -
    ((K : ℝ) - 1) * γc * Cg * ε / (δ * (1 - ε))
  have hφ0 : 0 < φ 0 := by
    have hdiv : (K : ℝ) * γc < c / Cg :=
      (lt_div_iff₀ hCg).mpr (by linarith [(lt_div_iff₀ hk).mp hCg_lt])
    simp only [φ, sub_zero, one_mul, mul_zero, zero_mul, zero_div, add_zero]; linarith
  let B := c / Cg + c / Cf + 1
  let t := min (1 / 2 : ℝ) (((K : ℝ) - 1) * γc * Cg / (2 * δ * B))
  let ε₁ := 1 - t; have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have hε₁_half : 1 / 2 ≤ ε₁ := by dsimp [ε₁]; linarith [show t ≤ 1 / 2 from min_le_left _ _]
  have hφε₁ : φ ε₁ < 0 := by
    have h1 : (1 - ε₁) * c / Cg ≤ c / Cg :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left hc.le (by dsimp [ε₁]; linarith)) hCg.le
    have h2 : ε₁ * c / Cf ≤ c / Cf :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_left hc.le (by dsimp [ε₁]; linarith)) hCf.le
    have h3 : B ≤ ((K : ℝ) - 1) * γc * Cg * ε₁ / (δ * (1 - ε₁)) := by
      have ht_prod : t * (2 * δ * B) ≤ ((K : ℝ) - 1) * γc * Cg :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      rw [le_div_iff₀ (mul_pos hδ (by dsimp [ε₁]; linarith))]
      nlinarith [mul_le_mul_of_nonneg_left hε₁_half (by positivity : 0 ≤ ((K : ℝ) - 1) * γc * Cg),
        show 1 - ε₁ = t by dsimp [ε₁]; ring]
    dsimp [φ]; linarith
  have hcont : ContinuousOn φ (Icc 0 ε₁) :=
    (((((continuousOn_const.sub continuousOn_id).mul continuousOn_const).div_const Cg).add
      ((continuousOn_id.mul continuousOn_const).div_const Cf)).sub continuousOn_const).sub
      ((continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) fun x hx ↦
        (mul_pos hδ (by dsimp [ε₁] at hx; linarith [hx.2])).ne')
  obtain ⟨εw, hεw_mem, hεw_eq⟩ :=
    intermediate_value_Icc' (by dsimp [ε₁]; linarith) hcont ⟨hφε₁.le, hφ0.le⟩
  exact ⟨εw, ⟨hεw_mem.1.lt_of_ne' fun h ↦ by rw [h] at hεw_eq; linarith,
    hεw_mem.2.trans_lt (by dsimp [ε₁]; linarith)⟩, hεw_eq, odeUpperEpsCond_iff.mpr hεw_eq.ge⟩

end QuadraticRecipe

section ExistenceTheorems

private lemma convex_combo_strict_between {a b ε : ℝ} (hab : a < b) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    a < (1 - ε) * a + ε * b ∧ (1 - ε) * a + ε * b < b ∧
      a < (1 - ε) * b + ε * a ∧ (1 - ε) * b + ε * a < b := by
  have h1 := mul_pos hε.1 (sub_pos.mpr hab)
  have h2 := mul_pos (sub_pos.mpr hε.2) (sub_pos.mpr hab)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma lt_of_local_le_of_hasDerivAt {u v : ℝ → ℝ} {n u' v' : ℝ}
    (hle : u n ≤ v n) (hev : ∀ᶠ t in 𝓝 n, u t ≤ v t)
    (hu : u n = v n → HasDerivAt u u' n) (hv : u n = v n → HasDerivAt v v' n)
    (hne : u' ≠ v') : u n < v n := by
  refine hle.lt_of_ne fun heq ↦ hne ?_
  have hmin : IsLocalMin (fun t ↦ v t - u t) n :=
    hev.mono fun t ht ↦ by simp only [heq, sub_self, sub_nonneg]; exact ht
  linarith [hmin.hasDerivAt_eq_zero ((hv heq).sub (hu heq))]

private lemma ode_rhs_continuous (K : ℕ) (γc γd : ℝ) {f g : ℝ → ℝ} (hf_cd : ContDiff ℝ 1 f)
    (hg_cd : ContDiff ℝ 1 g) (hf_pos : ∀ y, 0 < f y) (hf_int : Integrable f volume) :
    Continuous (fun p : ℝ × ℝ ↦ odeNumA K γc γd g p.1 p.2) ∧
      Continuous (fun p : ℝ × ℝ ↦ odeDenMinus K γc γd f g p.1 p.2) ∧
      Continuous (fun p : ℝ × ℝ ↦ odeDenPlus K γc γd f g p.1 p.2) := by
  obtain ⟨_, _, hFc, hFbc, _⟩ := barrier_phi_derivs hf_cd hg_cd hf_pos hf_int
  have hlin : Continuous (fun p : ℝ × ℝ ↦ p.2 + (K : ℝ) * γc * p.1) :=
    continuous_snd.add (continuous_const.mul continuous_fst)
  have hA : Continuous (fun p : ℝ × ℝ ↦ odeNumA K γc γd g p.1 p.2) := by
    simp only [odeNumA_apply]
    exact ((continuous_const.mul continuous_fst).sub continuous_snd).add
      (hg_cd.continuous.comp hlin)
  refine ⟨hA,
    by simp only [odeDenMinus_def]; exact ((hFc.continuous.comp hlin).div
      (hf_cd.continuous.comp hlin) fun p ↦ (hf_pos _).ne').sub hA,
    by simp only [odeDenPlus_def]; exact (((hFbc.continuous.comp hlin).div
      (hf_cd.continuous.comp hlin) fun p ↦ (hf_pos _).ne').neg).sub hA⟩

private lemma ratio_band_bounds {cK δ Cg Cf v w εv εw z A B : ℝ}
    (hcK : 0 < cK) (hδ : 0 < δ) (hCg : 0 < Cg) (hCf : 0 < Cf) (hvw : v < w)
    (hεv : εv ∈ Set.Ioo (0 : ℝ) 1) (hεw1 : εw < 1)
    (hz_low : (1 - εv) * v + εv * w ≤ z) (hz_high : z ≤ (1 - εw) * w + εw * v) (hzw : z < w)
    (hb : δ * (w - z) ≤ A ∧ A ≤ Cg * (w - z) ∧ δ * (z - v) ≤ B ∧ B ≤ Cf * (z - v)) :
    cK * A / B ≤ cK * Cg * (1 - εv) / (δ * εv) ∧
      (0 < εw → cK * δ * εw / (Cf * (1 - εw)) ≤ cK * A / B) := by
  have hzv : v < z := (convex_combo_strict_between hvw hεv).1.trans_le hz_low
  have hwv : 0 < w - v := sub_pos.mpr hvw
  have hL : cK * δ * (w - z) / (Cf * (z - v)) ≤ cK * A / B := by
    simpa only [mul_assoc] using div_le_div₀
      (mul_nonneg hcK.le ((mul_nonneg hδ.le (sub_nonneg.mpr hzw.le)).trans hb.1))
      (mul_le_mul_of_nonneg_left hb.1 hcK.le) ((mul_pos hδ (sub_pos.mpr hzv)).trans_le hb.2.2.1)
      hb.2.2.2
  have hU : cK * A / B ≤ cK * Cg * (w - z) / (δ * (z - v)) := by
    simpa only [mul_assoc] using div_le_div₀
      (mul_nonneg hcK.le (mul_nonneg hCg.le (sub_nonneg.mpr hzw.le)))
      (mul_le_mul_of_nonneg_left hb.2.1 hcK.le) (mul_pos hδ (sub_pos.mpr hzv)) hb.2.2.1
  refine ⟨hU.trans ?_, fun hεw0 ↦ le_trans ?_ hL⟩
  · rw [show cK * Cg * (1 - εv) / (δ * εv) = cK * Cg * ((1 - εv) * (w - v)) /
        (δ * (εv * (w - v))) by field_simp [hwv.ne', hδ.ne', hεv.1.ne']]
    exact div_le_div₀ (mul_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr hεv.2.le) hwv.le))
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (mul_pos hδ (mul_pos hεv.1 hwv)) (mul_le_mul_of_nonneg_left (by linarith) hδ.le)
  · rw [show cK * δ * εw / (Cf * (1 - εw)) = cK * δ * (εw * (w - v)) /
        (Cf * ((1 - εw) * (w - v))) by field_simp [hwv.ne', hCf.ne', (sub_pos.mpr hεw1).ne']]
    exact div_le_div₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hzw.le))
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (mul_pos hCf (sub_pos.mpr hzv)) (mul_le_mul_of_nonneg_left (by linarith) hCf.le)

private lemma lower_eps_ratio_ineq {K : ℕ} {γc γd δ Cg Cf εv v w z A B v' w' : ℝ}
    (hcK : 0 < ((K : ℝ) - 1) * γc) (hδ : 0 < δ) (hCg : 0 < Cg) (hCf : 0 < Cf)
    (hεv : εv ∈ Set.Ioo (0 : ℝ) 1) (hCv : odeLowerEpsCond K γc γd δ Cf εv) (hvw : v < w)
    (hz : z = (1 - εv) * v + εv * w)
    (hb : δ * (w - z) ≤ A ∧ A ≤ Cg * (w - z) ∧ δ * (z - v) ≤ B ∧ B ≤ Cf * (z - v))
    (hv' : v' ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc)
    (hw' : w' ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc) :
    (1 - εv) * v' + εv * w' ≤ ((K : ℝ) - 1) * γc * A / B := by
  have hL := (ratio_band_bounds hcK hδ hCg hCf hvw hεv (sub_lt_self 1 hεv.1) hz.ge
    (by linarith) (hz ▸ (convex_combo_strict_between hvw hεv).2.1) hb).2 (sub_pos.mpr hεv.2)
  rw [sub_sub_cancel] at hL
  nlinarith [sub_nonneg.mpr hεv.2.le, hεv.1, odeLowerEpsCond_iff.mp hCv]

private lemma upper_eps_ratio_ineq {K : ℕ} {γc γd δ Cg Cf εw v w z A B w' v' : ℝ}
    (hcK : 0 < ((K : ℝ) - 1) * γc) (hδ : 0 < δ) (hCg : 0 < Cg) (hCf : 0 < Cf)
    (hεw : εw ∈ Set.Ioo (0 : ℝ) 1) (hCw : odeUpperEpsCond K γc γd δ Cg Cf εw) (hvw : v < w)
    (hz : z = (1 - εw) * w + εw * v)
    (hb : δ * (w - z) ≤ A ∧ A ≤ Cg * (w - z) ∧ δ * (z - v) ≤ B ∧ B ≤ Cf * (z - v))
    (hw' : (γd + (K : ℝ) * γc) / Cg - (K : ℝ) * γc ≤ w')
    (hv' : (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc ≤ v') :
    ((K : ℝ) - 1) * γc * A / B ≤ (1 - εw) * w' + εw * v' := by
  have h1w : 1 - εw ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hεw.2, sub_lt_self 1 hεw.1⟩
  have hU := (ratio_band_bounds hcK hδ hCg hCf hvw h1w hεw.2 (by linarith) hz.le
    (hz ▸ (convex_combo_strict_between hvw hεw).2.2.2) hb).1
  rw [sub_sub_cancel] at hU
  have hCw' := odeUpperEpsCond_iff.mp hCw; rw [mul_div_assoc, mul_div_assoc] at hCw'
  nlinarith [sub_nonneg.mpr hεw.2.le, hεw.1]

private lemma barrier_eps_setup {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf εv εw : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hεv : εv ∈ Set.Ioo (0 : ℝ) 1) (hCv : odeLowerEpsCond K γc γd δ Cf εv)
    (hεwCond : εw = 0 ∨ (εw ∈ Set.Ioo (0 : ℝ) 1 ∧ odeUpperEpsCond K γc γd δ Cg Cf εw)) :
    0 < ((K : ℝ) - 1) * γc ∧ 0 ≤ εw ∧ εw < 1 ∧ εv + εw < 1 := by
  rcases (odeBarrierHypotheses_iff.mp hB) with ⟨hK, hγc, hγd, hδ, _, _, _, _, _, _, _, hg_bnd, _⟩
  have hcK : 0 < ((K : ℝ) - 1) * γc :=
    mul_pos (sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))) hγc
  rcases hεwCond with rfl | ⟨hεw, hCw⟩
  · exact ⟨hcK, le_rfl, zero_lt_one, by linarith [hεv.2]⟩
  · exact ⟨hcK, hεw.1.le, hεw.2, eps_add_lt_one_of_odeEpsCond hK hγc hγd hδ
      ((hg_bnd 0).1.trans (hg_bnd 0).2) hB.delta_lt_Cf hεv hεw hCv hCw⟩

private lemma barrier_derivs_pack {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) :
    (∀ n : ℝ, HasDerivAt (odeUpperMinus K γc γd g) (deriv (odeUpperMinus K γc γd g) n) n ∧
      (γd + (K : ℝ) * γc) / Cg - (K : ℝ) * γc ≤ deriv (odeUpperMinus K γc γd g) n ∧
      deriv (odeUpperMinus K γc γd g) n ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc ∧
      0 < deriv (odeUpperMinus K γc γd g) n) ∧
    (∀ n ≤ 0, HasDerivAt (odeLowerMinus K γc γd f g) (deriv (odeLowerMinus K γc γd f g) n) n ∧
      (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc ≤ deriv (odeLowerMinus K γc γd f g) n ∧
      deriv (odeLowerMinus K γc γd f g) n ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc) ∧
    (∀ n ≥ 0, HasDerivAt (odeUpperPlus K γc γd f g) (deriv (odeUpperPlus K γc γd f g) n) n ∧
      (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc ≤ deriv (odeUpperPlus K γc γd f g) n ∧
      deriv (odeUpperPlus K γc γd f g) n ≤ (γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc) :=
  ⟨fun n ↦ let ⟨_, hd, h⟩ := (odeUpperMinus_props hB).2.2.2.2.2.2 n; hd.deriv ▸ ⟨hd, h⟩,
   fun n hn ↦ let ⟨_, hd, h⟩ := (odeLowerMinus_props hB).2.2.2 n hn; hd.deriv ▸ ⟨hd, h⟩,
   fun n hn ↦ let ⟨_, hd, h⟩ := (odeUpperPlus_props hB).2.2.2 n hn; hd.deriv ▸ ⟨hd, h⟩⟩

private lemma odeNumA_odeDenPlus_neg_bounds {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) {n z : ℝ} (hn : 0 ≤ n)
    (hwz : odeLowerPlus K γc γd g n ≤ z) (hzv : z ≤ odeUpperPlus K γc γd f g n) :
    δ * (-odeLowerPlus K γc γd g n - -z) ≤ -odeNumA K γc γd g n z ∧
      -odeNumA K γc γd g n z ≤ Cg * (-odeLowerPlus K γc γd g n - -z) ∧
      δ * (-z - -odeUpperPlus K γc γd f g n) ≤ -odeDenPlus K γc γd f g n z ∧
      -odeDenPlus K γc γd f g n z ≤ Cf * (-z - -odeUpperPlus K γc γd f g n) :=
  let hb := odeNumA_odeDenPlus_bounds hB hn hwz hzv
  ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma alphaP_neg_eq (c A B : ℝ) : c * A / B = c * (-A) / (-B) :=
  (neg_div_neg_eq (c * A) B).symm.trans (by rw [mul_neg])

private lemma exists_left_sol_between_eps {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ}
    {δ Cg Cf εv εw : ℝ} (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hεv : εv ∈ Set.Ioo (0 : ℝ) 1) (hCv : odeLowerEpsCond K γc γd δ Cf εv)
    (hεwCond : εw = 0 ∨ (εw ∈ Set.Ioo (0 : ℝ) 1 ∧ odeUpperEpsCond K γc γd δ Cg Cf εw)) :
    let v := odeLowerMinus K γc γd f g; let w := odeUpperMinus K γc γd g
    let αM := fun n z ↦ ((K : ℝ) - 1) * γc * odeNumA K γc γd g n z / odeDenMinus K γc γd f g n z
    ∃ pM : ℝ → ℝ, ContinuousOn pM (Set.Iic 0) ∧ StrictMonoOn pM (Set.Iic 0) ∧
      (∀ n ≤ 0, (1 - εv) * v n + εv * w n ≤ pM n ∧ pM n ≤ (1 - εw) * w n + εw * v n ∧
        v n < pM n) ∧
      (∀ n < 0, pM n < w n ∧ HasDerivAt pM (αM n (pM n)) n ∧
        0 < αM n (pM n) ∧ odeDenMinus K γc γd f g n (pM n) ≠ 0) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨_, _, _, hδ, hCg, hCf, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  obtain ⟨hcK, hεw0, _, hsum⟩ := barrier_eps_setup hB hεv hCv hεwCond
  obtain ⟨hA_cont, hBM_cont, _⟩ := ode_rhs_continuous K γc γd hf_cd hg_cd hf_pos hf_int
  have hw_s := odeUpperMinus_props hB; have hv_s := odeLowerMinus_props hB
  obtain ⟨hw_d, hv_d, _⟩ := barrier_derivs_pack hB
  let v := odeLowerMinus K γc γd f g; let w := odeUpperMinus K γc γd g
  let vEps : ℝ → ℝ := fun n ↦ (1 - εv) * v n + εv * w n
  let wEps : ℝ → ℝ := fun n ↦ (1 - εw) * w n + εw * v n
  let αM (n z : ℝ) := ((K : ℝ) - 1) * γc * odeNumA K γc γd g n z / odeDenMinus K γc γd f g n z
  have hαM_cont : ContinuousOn (Function.uncurry αM)
      {p : ℝ × ℝ | p.1 ∈ Iic 0 ∧ vEps p.1 ≤ p.2 ∧ p.2 ≤ wEps p.1} :=
    (continuousOn_const.mul hA_cont.continuousOn).div hBM_cont.continuousOn fun p hp ↦
      let hg := (hv_s.2.2.1 p.1 hp.1).1
      let hv_lt := (convex_combo_strict_between hg hεv).1.trans_le hp.2.1
      (lt_of_lt_of_le (mul_pos hδ (sub_pos.mpr hv_lt)) (odeNumA_odeDenMinus_bounds hB hp.1
        hv_lt.le (hp.2.2.trans (by dsimp [wEps]; nlinarith [hεw0, hg]))).2.2.1).ne'
  obtain ⟨pM, hpM_cont, hpM_btw, _, hpM_deriv⟩ :=
    ODE.exists_hasDerivWithinAt_Iic_between_of_forward (v := vEps) (w := wEps)
      ((continuousOn_const.mul hv_s.2.1).add (continuousOn_const.mul hw_s.2.2.1.continuousOn))
      ((continuousOn_const.mul hw_s.2.2.1.continuousOn).add (continuousOn_const.mul hv_s.2.1))
      (fun n hn ↦ ((hv_d n hn.le).1.const_mul (1 - εv)).add ((hw_d n).1.const_mul εv))
      (fun n hn ↦ ((hw_d n).1.const_mul (1 - εw)).add ((hv_d n hn.le).1.const_mul εw))
      (fun n hn ↦ by dsimp [vEps, wEps]; nlinarith [hsum, (hv_s.2.2.1 n hn).1]) hαM_cont
      (fun n hn' ↦ let hg := (hv_s.2.2.1 n hn'.le).1
        let ⟨hv_lt, hw_gt, _⟩ := convex_combo_strict_between hg hεv
        lower_eps_ratio_ineq hcK hδ hCg hCf hεv hCv hg rfl
          (odeNumA_odeDenMinus_bounds hB hn'.le hv_lt.le hw_gt.le) (hv_d n hn'.le).2.2
          (hw_d n).2.2.1)
      (fun n hn' ↦ by
        rcases hεwCond with rfl | ⟨hεw, hCw⟩
        · dsimp [αM, wEps]; simp only [sub_zero, one_mul, zero_mul, add_zero]
          rw [hw_s.2.2.2.1 n, mul_zero, zero_div]; exact (hw_d n).2.2.2.le
        · let hg := (hv_s.2.2.1 n hn'.le).1
          let ⟨_, _, hv_lt, hw_gt⟩ := convex_combo_strict_between hg hεw
          exact upper_eps_ratio_ineq hcK hδ hCg hCf hεw hCw hg rfl
            (odeNumA_odeDenMinus_bounds hB hn'.le hv_lt.le hw_gt.le) (hw_d n).2.1
            (hv_d n hn'.le).2.1)
  have hpM_lt_w : ∀ n < 0, pM n < w n := fun n hn ↦ by
    rcases hεwCond with rfl | ⟨hεw, _⟩
    · have hle : ∀ t ≤ 0, pM t ≤ w t := fun t ht ↦
        (hpM_btw t ht).2.trans (by dsimp [wEps]; linarith)
      exact lt_of_local_le_of_hasDerivAt (u' := 0) (hle n hn.le) (Eventually.mono
        (Iio_mem_nhds hn) fun t ht ↦ hle t ht.le) (fun h ↦ (hpM_deriv n hn).congr_deriv
        (by dsimp [αM]; rw [h, hw_s.2.2.2.1 n, mul_zero, zero_div])) (fun _ ↦ (hw_d n).1)
        (hw_d n).2.2.2.ne
    · exact (hpM_btw n hn.le).2.trans_lt
        (convex_combo_strict_between (hv_s.2.2.1 n hn.le).1 hεw).2.2.2
  have hv_lt_pM : ∀ n ≤ 0, v n < pM n := fun n hn ↦
    (convex_combo_strict_between (hv_s.2.2.1 n hn).1 hεv).1.trans_le (hpM_btw n hn).1
  have hpM_pos : ∀ n < 0, 0 < αM n (pM n) ∧ odeDenMinus K γc γd f g n (pM n) ≠ 0 := fun n hn ↦
    let hb := odeNumA_odeDenMinus_bounds hB hn.le (hv_lt_pM n hn.le).le (hpM_lt_w n hn).le
    let hD := lt_of_lt_of_le (mul_pos hδ (sub_pos.mpr (hv_lt_pM n hn.le))) hb.2.2.1
    ⟨div_pos (mul_pos hcK (lt_of_lt_of_le (mul_pos hδ (sub_pos.mpr (hpM_lt_w n hn))) hb.1)) hD,
      hD.ne'⟩
  exact ⟨pM, hpM_cont, strictMonoOn_of_deriv_pos (convex_Iic 0) hpM_cont fun n hn ↦ by
      rw [interior_Iic] at hn; rw [(hpM_deriv n hn).deriv]; exact (hpM_pos n hn).1,
    fun n hn ↦ ⟨(hpM_btw n hn).1, (hpM_btw n hn).2, hv_lt_pM n hn⟩,
    fun n hn ↦ ⟨hpM_lt_w n hn, hpM_deriv n hn, hpM_pos n hn⟩⟩

private lemma exists_right_sol_between_eps {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ}
    {δ Cg Cf εv εw : ℝ} (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hεv : εv ∈ Set.Ioo (0 : ℝ) 1) (hCv : odeLowerEpsCond K γc γd δ Cf εv)
    (hεwCond : εw = 0 ∨ (εw ∈ Set.Ioo (0 : ℝ) 1 ∧ odeUpperEpsCond K γc γd δ Cg Cf εw)) :
    let wPlus := odeLowerPlus K γc γd g; let vPlus := odeUpperPlus K γc γd f g
    let αP := fun n z ↦ ((K : ℝ) - 1) * γc * odeNumA K γc γd g n z / odeDenPlus K γc γd f g n z
    ∃ pP : ℝ → ℝ, ContinuousOn pP (Set.Ici 0) ∧ StrictMonoOn pP (Set.Ici 0) ∧
      (∀ n ≥ 0, (1 - εw) * wPlus n + εw * vPlus n ≤ pP n ∧
        pP n ≤ (1 - εv) * vPlus n + εv * wPlus n ∧ pP n < vPlus n) ∧
      (∀ n > 0, wPlus n < pP n ∧ HasDerivAt pP (αP n (pP n)) n ∧
        0 < αP n (pP n) ∧ odeDenPlus K γc γd f g n (pP n) ≠ 0) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨_, _, _, hδ, hCg, hCf, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  obtain ⟨hcK, hεw0, _, hsum⟩ := barrier_eps_setup hB hεv hCv hεwCond
  obtain ⟨hA_cont, _, hBP_cont⟩ := ode_rhs_continuous K γc γd hf_cd hg_cd hf_pos hf_int
  have hw_s := odeUpperMinus_props hB; have hvP_s := odeUpperPlus_props hB
  obtain ⟨hw_d, _, hvP_d⟩ := barrier_derivs_pack hB
  let wPlus := odeLowerPlus K γc γd g; let vPlus := odeUpperPlus K γc γd f g
  have hwP_eq : wPlus = odeUpperMinus K γc γd g := hw_s.1
  let wPlusEps : ℝ → ℝ := fun n ↦ (1 - εw) * wPlus n + εw * vPlus n
  let vPlusEps : ℝ → ℝ := fun n ↦ (1 - εv) * vPlus n + εv * wPlus n
  let αP (n z : ℝ) := ((K : ℝ) - 1) * γc * odeNumA K γc γd g n z / odeDenPlus K γc γd f g n z
  have hαP_cont : ContinuousOn (Function.uncurry αP)
      {p : ℝ × ℝ | p.1 ∈ Ici 0 ∧ wPlusEps p.1 ≤ p.2 ∧ p.2 ≤ vPlusEps p.1} :=
    (continuousOn_const.mul hA_cont.continuousOn).div hBP_cont.continuousOn fun p hp ↦
      let hgap := (hvP_s.2.2.1 p.1 hp.1).1
      let hw_le : wPlus p.1 ≤ p.2 := by dsimp [wPlusEps] at hp; nlinarith [hεw0, hgap, hp.2.1]
      let hv_gt := hp.2.2.trans_lt (convex_combo_strict_between hgap hεv).2.2.2
      ((odeNumA_odeDenPlus_bounds hB hp.1 hw_le hv_gt.le).2.2.2.trans_lt
        (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) (sub_pos.mpr hv_gt))).ne
  have hwP_c : Continuous wPlus := hwP_eq ▸ hw_s.2.2.1
  obtain ⟨pP, hpP_cont, hpP_btw, _, hpP_deriv⟩ :=
    ODE.exists_hasDerivWithinAt_Ici_between_of_backward (v := wPlusEps) (w := vPlusEps)
      ((continuousOn_const.mul hwP_c.continuousOn).add (continuousOn_const.mul hvP_s.2.1))
      ((continuousOn_const.mul hvP_s.2.1).add (continuousOn_const.mul hwP_c.continuousOn))
      (fun n hn ↦ ((hwP_eq ▸ (hw_d n).1).const_mul (1 - εw)).add ((hvP_d n hn.le).1.const_mul εw))
      (fun n hn ↦ ((hvP_d n hn.le).1.const_mul (1 - εv)).add ((hwP_eq ▸ (hw_d n).1).const_mul εv))
      (fun n hn ↦ by dsimp [wPlusEps, vPlusEps]; nlinarith [hsum, (hvP_s.2.2.1 n hn).1]) hαP_cont
      (fun n hn' ↦ let hgap := (hvP_s.2.2.1 n hn'.le).1
        let ⟨_, _, hw_gt, hv_gt⟩ := convex_combo_strict_between hgap hεv
        by dsimp [αP]; rw [alphaP_neg_eq]
           exact lower_eps_ratio_ineq hcK hδ hCg hCf hεv hCv (neg_lt_neg hgap) (by ring)
             (odeNumA_odeDenPlus_neg_bounds hB hn'.le hw_gt.le hv_gt.le) (hvP_d n hn'.le).2.2
             (hwP_eq ▸ (hw_d n).2.2.1))
      (fun n hn' ↦ by
        rcases hεwCond with rfl | ⟨hεw, hCw⟩
        · dsimp [αP, wPlusEps]; simp only [sub_zero, one_mul, zero_mul, add_zero]
          rw [hwP_eq, hw_s.2.2.2.1 n, mul_zero, zero_div]; exact (hw_d n).2.2.2.le
        · let hgap := (hvP_s.2.2.1 n hn'.le).1
          let ⟨hw_gt, hv_gt, _⟩ := convex_combo_strict_between hgap hεw
          dsimp [αP]; rw [alphaP_neg_eq]
          exact upper_eps_ratio_ineq hcK hδ hCg hCf hεw hCw (neg_lt_neg hgap) (by ring)
            (odeNumA_odeDenPlus_neg_bounds hB hn'.le hw_gt.le hv_gt.le)
            (hwP_eq ▸ (hw_d n).2.1) (hvP_d n hn'.le).2.1)
  have hwP_lt_pP : ∀ n > 0, wPlus n < pP n := fun n hn ↦ by
    rcases hεwCond with rfl | ⟨hεw, _⟩
    · have hle : ∀ t ≥ 0, wPlus t ≤ pP t := fun t ht ↦
        (by dsimp [wPlusEps]; linarith : wPlus t ≤ wPlusEps t).trans (hpP_btw t ht).1
      exact lt_of_local_le_of_hasDerivAt (v' := 0) (hle n hn.le) (Eventually.mono
        (Ioi_mem_nhds hn) fun t ht ↦ hle t ht.le) (fun _ ↦ hwP_eq ▸ (hw_d n).1)
        (fun h ↦ (hpP_deriv n hn).congr_deriv (by
          dsimp [αP]; rw [← h, hwP_eq, hw_s.2.2.2.1 n, mul_zero, zero_div])) (hw_d n).2.2.2.ne'
    · exact (convex_combo_strict_between (hvP_s.2.2.1 n hn.le).1 hεw).1.trans_le
        (hpP_btw n hn.le).1
  have hpP_lt_vP : ∀ n ≥ 0, pP n < vPlus n := fun n hn ↦
    (hpP_btw n hn).2.trans_lt (convex_combo_strict_between (hvP_s.2.2.1 n hn).1 hεv).2.2.2
  have hpP_pos : ∀ n > 0, 0 < αP n (pP n) ∧ odeDenPlus K γc γd f g n (pP n) ≠ 0 := fun n hn ↦
    let hb := odeNumA_odeDenPlus_bounds hB hn.le (hwP_lt_pP n hn).le (hpP_lt_vP n hn.le).le
    let hD : odeDenPlus K γc γd f g n (pP n) < 0 := by
      linarith [mul_pos hδ (sub_pos.mpr (hpP_lt_vP n hn.le)), hb.2.2.2]
    ⟨div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hcK (by
      linarith [mul_pos hδ (sub_pos.mpr (hwP_lt_pP n hn)), hb.2.1])) hD, hD.ne⟩
  exact ⟨pP, hpP_cont, strictMonoOn_of_deriv_pos (convex_Ici 0) hpP_cont fun n hn ↦ by
      rw [interior_Ici] at hn; rw [(hpP_deriv n hn).deriv]; exact (hpP_pos n hn).1,
    fun n hn ↦ ⟨(hpP_btw n hn).1, (hpP_btw n hn).2, hpP_lt_vP n hn⟩,
    fun n hn ↦ ⟨hwP_lt_pP n hn, hpP_deriv n hn, hpP_pos n hn⟩⟩

private lemma contDiffOn_ode_branch {s : Set ℝ} (hs_open : IsOpen s) {c : ℝ}
    {N D : ℝ × ℝ → ℝ} (hN : Continuous N) (hD : Continuous D) {p : ℝ → ℝ}
    (hp_c : ContinuousOn p s) (hD0 : ∀ n ∈ s, D (n, p n) ≠ 0)
    (hp_d : ∀ n ∈ s, HasDerivAt p (c * N (n, p n) / D (n, p n)) n) : ContDiffOn ℝ 1 p s :=
  (contDiffOn_one_iff_derivWithin hs_open.uniqueDiffOn).mpr
    ⟨fun n hn ↦ (hp_d n hn).differentiableAt.differentiableWithinAt,
     (((continuousOn_const (c := c)).mul (hN.comp_continuousOn (continuousOn_id.prodMk hp_c))).div
       (hD.comp_continuousOn (continuousOn_id.prodMk hp_c)) hD0).congr fun n hn ↦ by
       rw [derivWithin_of_isOpen hs_open hn, (hp_d n hn).deriv]; rfl⟩

/-- Core barrier existence theorem on `ℝ \ {0}` (`\label{thm:ODE}`, `July26.tex:948-1072`)
supporting both `εw = 0` (`Cg = 1` when `γd = 0`) and `εw ∈ (0, 1)` satisfying
`odeUpperEpsCond` (yielding uniform derivative bounds and `±∞` limits). -/
theorem exists_oligopolyODESol_of_barrier_with_eps {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ}
    {δ Cg Cf εv εw : ℝ} (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hεv : εv ∈ Set.Ioo (0 : ℝ) 1) (hCv : odeLowerEpsCond K γc γd δ Cf εv)
    (hεwCond : εw = 0 ∨ (εw ∈ Set.Ioo (0 : ℝ) 1 ∧ odeUpperEpsCond K γc γd δ Cg Cf εw)) :
    ∃ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p ∧
      (∀ n < 0, (1 - εv) * odeLowerMinus K γc γd f g n + εv * odeUpperMinus K γc γd g n ≤ p n ∧
        p n ≤ (1 - εw) * odeUpperMinus K γc γd g n + εw * odeLowerMinus K γc γd f g n ∧
        odeLowerMinus K γc γd f g n < p n ∧ p n < odeUpperMinus K γc γd g n) ∧
      (∀ n > 0, (1 - εw) * odeLowerPlus K γc γd g n + εw * odeUpperPlus K γc γd f g n ≤ p n ∧
        p n ≤ (1 - εv) * odeUpperPlus K γc γd f g n + εv * odeLowerPlus K γc γd g n ∧
        odeLowerPlus K γc γd g n < p n ∧ p n < odeUpperPlus K γc γd f g n) ∧
      (∀ n ∈ ({0}ᶜ : Set ℝ),
        0 < deriv p n ∧ deriv p n ≤ ((K : ℝ) - 1) * γc * Cg * (1 - εv) / (δ * εv)) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
        p0M ≤ p0P ∧
        let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
        let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        (1 - εv) * yMinus + εv * z0 ≤ p0M ∧ p0M ≤ εw * yMinus + (1 - εw) * z0 ∧
        εw * yPlus + (1 - εw) * z0 ≤ p0P ∧ p0P ≤ (1 - εv) * yPlus + εv * z0) ∧
      (0 < εw →
        (∀ n ∈ ({0}ᶜ : Set ℝ), ((K : ℝ) - 1) * γc * δ * εw / (Cf * (1 - εw)) ≤ deriv p n) ∧
        Tendsto p atBot atBot ∧ Tendsto p atTop atTop) := by
  classical
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨_, _, _, hδ, hCg, hCf, hf_cd, hg_cd, hf_pos, hf_int, _⟩
  obtain ⟨hcK, hεw0, hεw1, _⟩ := barrier_eps_setup hB hεv hCv hεwCond
  obtain ⟨hA_cont, hBM_cont, hBP_cont⟩ := ode_rhs_continuous K γc γd hf_cd hg_cd hf_pos hf_int
  obtain ⟨pM, hpM_c, hpM_sm, hpM_b, hpM_d⟩ := exists_left_sol_between_eps hB hεv hCv hεwCond
  obtain ⟨pP, hpP_c, hpP_sm, hpP_b, hpP_d⟩ := exists_right_sol_between_eps hB hεv hCv hεwCond
  have hw_s := odeUpperMinus_props hB; have hv_s := odeLowerMinus_props hB
  have hvP_s := odeUpperPlus_props hB; let cK := ((K : ℝ) - 1) * γc
  let p : ℝ → ℝ := fun n ↦ if n < 0 then pM n else if 0 < n then pP n else (pM 0 + pP 0) / 2
  have hpM_eq : ∀ n < 0, p n = pM n := fun _ hn ↦ by simp [p, hn]
  have hpP_eq : ∀ n > 0, p n = pP n := fun _ hn ↦ by simp [p, hn.not_gt, hn]
  have hp_dM : ∀ n < 0, HasDerivAt p (cK * odeNumA K γc γd g n (p n) /
      odeDenMinus K γc γd f g n (p n)) n := fun n hn ↦ hpM_eq n hn ▸
    (hpM_d n hn).2.1.congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hn) hpM_eq)
  have hp_dP : ∀ n > 0, HasDerivAt p (cK * odeNumA K γc γd g n (p n) /
      odeDenPlus K γc γd f g n (p n)) n := fun n hn ↦ hpP_eq n hn ▸
    (hpP_d n hn).2.1.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hn) hpP_eq)
  have hpM0_le_hpP0 : pM 0 ≤ pP 0 := by
    have h1 := (hpM_b 0 le_rfl).2.1; have h2 := (hpP_b 0 le_rfl).1
    have h3 := (hvP_s.2.2.1 0 le_rfl).1; rw [hw_s.1] at h2 h3
    nlinarith [hεw0, (hv_s.2.2.1 0 le_rfl).1]
  have hp_sm : StrictMonoOn p ({0}ᶜ) := fun n₁ hn₁ n₂ hn₂ hlt ↦ by
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hn₁) with h₁ | h₁ <;>
      rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hn₂) with h₂ | h₂
    · rw [hpM_eq n₁ h₁, hpM_eq n₂ h₂]; exact hpM_sm h₁.le h₂.le hlt
    · rw [hpM_eq n₁ h₁, hpP_eq n₂ h₂]
      exact (hpM_sm h₁.le le_rfl h₁).trans_le (hpM0_le_hpP0.trans (hpP_sm le_rfl h₂.le h₂).le)
    · linarith
    · rw [hpP_eq n₁ h₁, hpP_eq n₂ h₂]; exact hpP_sm h₁.le h₂.le hlt
  have hp_cdM : ContDiffOn ℝ 1 p (Iio 0) := contDiffOn_ode_branch isOpen_Iio hA_cont hBM_cont
    ((hpM_c.mono Iio_subset_Iic_self).congr hpM_eq) (fun n hn ↦ hpM_eq n hn ▸ (hpM_d n hn).2.2.2)
    hp_dM
  have hp_cdP : ContDiffOn ℝ 1 p (Ioi 0) := contDiffOn_ode_branch isOpen_Ioi hA_cont hBP_cont
    ((hpP_c.mono Ioi_subset_Ici_self).congr hpP_eq) (fun n hn ↦ hpP_eq n hn ▸ (hpP_d n hn).2.2.2)
    hp_dP
  have hcompl : ({0}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 := Set.ext fun _ ↦ ne_iff_lt_or_gt
  have hp_dbnd : ∀ n ∈ ({0}ᶜ : Set ℝ), 0 < deriv p n ∧
      deriv p n ≤ ((K : ℝ) - 1) * γc * Cg * (1 - εv) / (δ * εv) ∧
      (0 < εw → ((K : ℝ) - 1) * γc * δ * εw / (Cf * (1 - εw)) ≤ deriv p n) := fun n hn ↦ by
    rcases lt_or_gt_of_ne (mem_compl_singleton_iff.mp hn) with hn' | hn'
    · rw [(hp_dM n hn').deriv, hpM_eq n hn']
      exact ⟨(hpM_d n hn').2.2.1, ratio_band_bounds hcK hδ hCg hCf (hv_s.2.2.1 n hn'.le).1 hεv
        hεw1 (hpM_b n hn'.le).1 (hpM_b n hn'.le).2.1 (hpM_d n hn').1
        (odeNumA_odeDenMinus_bounds hB hn'.le (hpM_b n hn'.le).2.2.le (hpM_d n hn').1.le)⟩
    · rw [(hp_dP n hn').deriv, hpP_eq n hn']
      refine ⟨(hpP_d n hn').2.2.1, ?_⟩; rw [alphaP_neg_eq]
      exact ratio_band_bounds hcK hδ hCg hCf (neg_lt_neg (hvP_s.2.2.1 n hn'.le).1) hεv hεw1
        (by linarith [(hpP_b n hn'.le).2.1]) (by linarith [(hpP_b n hn'.le).1])
        (neg_lt_neg (hpP_d n hn').1)
        (odeNumA_odeDenPlus_neg_bounds hB hn'.le (hpP_d n hn').1.le (hpP_b n hn'.le).2.2.le)
  refine ⟨p, isOligopolyODESol_iff.mpr ⟨hp_sm, hcompl ▸ hp_cdM.union_of_isOpen hp_cdP isOpen_Iio
      isOpen_Ioi, fun n hn ↦ ⟨hpM_eq n hn ▸ (hpM_d n hn).2.2.2, (hp_dM n hn).deriv⟩,
      fun n hn ↦ ⟨hpP_eq n hn ▸ (hpP_d n hn).2.2.2, (hp_dP n hn).deriv⟩⟩,
    fun n hn ↦ let h := hpM_b n hn.le; hpM_eq n hn ▸ ⟨h.1, h.2.1, h.2.2, (hpM_d n hn).1⟩,
    fun n hn ↦ let h := hpP_b n hn.le; hpP_eq n hn ▸ ⟨h.1, h.2.1, (hpP_d n hn).1, h.2.2⟩,
    fun n hn ↦ ⟨(hp_dbnd n hn).1, (hp_dbnd n hn).2.1⟩,
    ⟨pM 0, pP 0,
      ((hpM_c 0 le_rfl).mono_left (nhdsWithin_mono 0 Iio_subset_Iic_self)).congr'
        (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hpM_eq t ht).symm),
      ((hpP_c 0 le_rfl).mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)).congr'
        (Eventually.mono self_mem_nhdsWithin fun t ht ↦ (hpP_eq t ht).symm),
      hpM0_le_hpP0, by
        have hbM := hpM_b 0 le_rfl; have hbP := hpP_b 0 le_rfl
        rw [hv_s.1, hw_s.2.1] at hbM; rw [hw_s.1, hw_s.2.1, hvP_s.1] at hbP
        exact ⟨hbM.1, by linarith [hbM.2.1], by linarith [hbP.1], hbP.2.1⟩⟩,
    fun hεw_pos ↦
      let c := ((K : ℝ) - 1) * γc * δ * εw / (Cf * (1 - εw))
      let hc : 0 < c :=
        div_pos (mul_pos (mul_pos hcK hδ) hεw_pos) (mul_pos hCf (sub_pos.mpr hεw1))
      ⟨fun n hn ↦ (hp_dbnd n hn).2.2 hεw_pos,
        tendsto_atBot.mpr fun B ↦ (eventually_le_atBot (min (-1) (-1 - (p (-1) - B) / c))).mono
          fun n hn ↦ by
            linarith [mvt_on_Icc_lower (hn.trans (min_le_left _ _))
              (fun _ ht ↦ lt_of_le_of_lt ht.2 (by norm_num)) hp_cdM
              fun x hx ↦ (hp_dbnd x hx.ne).2.2 hεw_pos, (div_le_iff₀ hc).mp
              (by linarith [hn.trans (min_le_right _ _)] : (p (-1) - B) / c ≤ -1 - n)],
        tendsto_atTop.mpr fun B ↦ (eventually_ge_atTop (max 1 (1 + (B - p 1) / c))).mono
          fun n hn ↦ by
            linarith [mvt_on_Icc_lower ((le_max_left _ _).trans hn)
              (fun _ ht ↦ lt_of_lt_of_le zero_lt_one ht.1) hp_cdP
              fun x hx ↦ (hp_dbnd x hx.ne').2.2 hεw_pos, (div_le_iff₀ hc).mp
              (by linarith [(le_max_right _ _).trans hn] : (B - p 1) / c ≤ n - 1)]⟩⟩

private lemma yMinus_lt_z0_lt_yPlus {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) :
    sInf {u : ℝ | effCDF f u / f u + u - g u = 0} < Function.invFun (fun u ↦ u - g u) 0 ∧
      Function.invFun (fun u ↦ u - g u) 0 <
        sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0} :=
  ⟨by have h := (odeLowerMinus_props hB).2.2.1 0 le_rfl
      rw [(odeLowerMinus_props hB).1, (odeUpperMinus_props hB).2.1] at h; exact h.1,
   by have h := (odeUpperPlus_props hB).2.2.1 0 le_rfl
      rw [(odeUpperPlus_props hB).1, (odeUpperMinus_props hB).1,
        (odeUpperMinus_props hB).2.1] at h; exact h.1⟩

/-- Unconditional existence of an increasing `C¹` solution on `ℝ \ {0}` to the oligopoly
equilibrium ODE under `ODEBarrierHypotheses` (covering both `γd = 0` and `γd > 0`). -/
theorem exists_oligopolyODESol_of_barrier {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf) :
    ∃ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p ∧
      (∀ n < 0, odeLowerMinus K γc γd f g n < p n ∧ p n < odeUpperMinus K γc γd g n) ∧
      (∀ n > 0, odeLowerPlus K γc γd g n < p n ∧ p n < odeUpperPlus K γc γd f g n) ∧
      (∃ C > 0, ∀ n ∈ ({0}ᶜ : Set ℝ), 0 < deriv p n ∧ deriv p n ≤ C) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
        p0M ≤ p0P ∧
        let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
        let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        yMinus < p0M ∧ p0M ≤ z0 ∧ z0 ≤ p0P ∧ p0P < yPlus) := by
  rcases (odeBarrierHypotheses_iff.mp hB) with
    ⟨hK, hγc, _, hδ, hCg, hCf, _, _, _, _, _, hg_bnd, hg_lt, _⟩
  obtain ⟨εv, hεv, _, hCv⟩ :=
    exists_lower_eps_root hK hγc hδ ((hg_bnd 0).1.trans_lt (hg_lt 0)) hCf
  obtain ⟨p, hp_sol, hpM, hpP, hp_d, ⟨p0M, p0P, h0M, h0P, h0le, h0_1, h0_2, h0_3, h0_4⟩, _⟩ :=
    exists_oligopolyODESol_of_barrier_with_eps hB hεv hCv (Or.inl rfl)
  obtain ⟨hv0, hvP0⟩ := yMinus_lt_z0_lt_yPlus hB
  exact ⟨p, hp_sol, fun n hn ↦ (hpM n hn).2.2, fun n hn ↦ (hpP n hn).2.2,
    ⟨_, (hp_d 1 one_ne_zero).1.trans_le (hp_d 1 one_ne_zero).2, hp_d⟩,
    p0M, p0P, h0M, h0P, h0le, (convex_combo_strict_between hv0 hεv).1.trans_le h0_1,
    by linarith, by linarith, h0_4.trans_lt (convex_combo_strict_between hvP0 hεv).2.2.2⟩

/-- Barrier bounds, endpoint intervals (`July26.tex:951-960`), uniform positive derivative
bounds, and `±∞` limits (`\label{thm:ODE}(a)-(b)`) for any `(εv, εw)` satisfying
`odeLowerEpsCond` and `odeUpperEpsCond`. -/
theorem exists_oligopolyODESol_of_barrier_recipe_eps {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ}
    {δ Cg Cf εv εw : ℝ} (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hεv : εv ∈ Set.Ioo (0 : ℝ) 1) (hεw : εw ∈ Set.Ioo (0 : ℝ) 1)
    (hCv : odeLowerEpsCond K γc γd δ Cf εv) (hCw : odeUpperEpsCond K γc γd δ Cg Cf εw) :
    εv + εw < 1 ∧ ∃ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p ∧
      (∀ n < 0, (1 - εv) * odeLowerMinus K γc γd f g n + εv * odeUpperMinus K γc γd g n ≤ p n ∧
        p n ≤ (1 - εw) * odeUpperMinus K γc γd g n + εw * odeLowerMinus K γc γd f g n) ∧
      (∀ n > 0, (1 - εw) * odeLowerPlus K γc γd g n + εw * odeUpperPlus K γc γd f g n ≤ p n ∧
        p n ≤ (1 - εv) * odeUpperPlus K γc γd f g n + εv * odeLowerPlus K γc γd g n) ∧
      (0 < ((K : ℝ) - 1) * γc * δ * εw / (Cf * (1 - εw)) ∧
        ∀ n ∈ ({0}ᶜ : Set ℝ),
          ((K : ℝ) - 1) * γc * δ * εw / (Cf * (1 - εw)) ≤ deriv p n ∧
          deriv p n ≤ ((K : ℝ) - 1) * γc * Cg * (1 - εv) / (δ * εv)) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
        p0M ≤ p0P ∧
        let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
        let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        (1 - εv) * yMinus + εv * z0 ≤ p0M ∧ p0M ≤ εw * yMinus + (1 - εw) * z0 ∧
        εw * yPlus + (1 - εw) * z0 ≤ p0P ∧ p0P ≤ (1 - εv) * yPlus + εv * z0) ∧
      Tendsto p atBot atBot ∧ Tendsto p atTop atTop := by
  rcases (odeBarrierHypotheses_iff.mp hB) with ⟨_, _, _, hδ, _, hCf, _⟩
  obtain ⟨hcK, _, _, hsum⟩ := barrier_eps_setup hB hεv hCv (Or.inr ⟨hεw, hCw⟩)
  obtain ⟨p, hp_sol, hpM, hpP, hp_d, h0, hbot_top⟩ :=
    exists_oligopolyODESol_of_barrier_with_eps hB hεv hCv (Or.inr ⟨hεw, hCw⟩)
  obtain ⟨hp_low, hbot, htop⟩ := hbot_top hεw.1
  exact ⟨hsum, p, hp_sol, fun n hn ↦ ⟨(hpM n hn).1, (hpM n hn).2.1⟩,
    fun n hn ↦ ⟨(hpP n hn).1, (hpP n hn).2.1⟩,
    ⟨div_pos (mul_pos (mul_pos hcK hδ) hεw.1) (mul_pos hCf (sub_pos.mpr hεw.2)),
      fun n hn ↦ ⟨hp_low n hn, (hp_d n hn).2⟩⟩, h0, hbot, htop⟩

/-- Explicit quadratic recipe (`\label{rem:recipe}(a)`, `\label{thm:ODE}(a)-(b)`): when
`Cg < (γd + K * γc) / (K * γc)`, the optimal quadratic equality roots `εv, εw ∈ (0, 1)` satisfy
`εv + εw < 1` and yield a global solution on `ℝ \ {0}` with uniform positive derivative bounds,
explicit `(εv, εw)` barrier bands, and `±∞` limits. -/
theorem exists_oligopolyODESol_of_barrier_recipe {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hCg_lt : Cg < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc)) :
    ∃ εv ∈ Set.Ioo (0 : ℝ) 1, ∃ εw ∈ Set.Ioo (0 : ℝ) 1,
      ((γd + (K : ℝ) * γc) / δ - (K : ℝ) * γc -
        ((K : ℝ) - 1) * γc * δ * (1 - εv) / (Cf * εv) = 0) ∧
      ((1 - εw) * (γd + (K : ℝ) * γc) / Cg + εw * (γd + (K : ℝ) * γc) / Cf - (K : ℝ) * γc -
        ((K : ℝ) - 1) * γc * Cg * εw / (δ * (1 - εw)) = 0) ∧
      εv + εw < 1 ∧ ∃ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p ∧
        (∀ n < 0, (1 - εv) * odeLowerMinus K γc γd f g n + εv * odeUpperMinus K γc γd g n ≤ p n ∧
          p n ≤ (1 - εw) * odeUpperMinus K γc γd g n + εw * odeLowerMinus K γc γd f g n) ∧
        (∀ n > 0, (1 - εw) * odeLowerPlus K γc γd g n + εw * odeUpperPlus K γc γd f g n ≤ p n ∧
          p n ≤ (1 - εv) * odeUpperPlus K γc γd f g n + εv * odeLowerPlus K γc γd g n) ∧
        (0 < ((K : ℝ) - 1) * γc * δ * εw / (Cf * (1 - εw)) ∧
          ∀ n ∈ ({0}ᶜ : Set ℝ),
            ((K : ℝ) - 1) * γc * δ * εw / (Cf * (1 - εw)) ≤ deriv p n ∧
            deriv p n ≤ ((K : ℝ) - 1) * γc * Cg * (1 - εv) / (δ * εv)) ∧
        (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
          p0M ≤ p0P ∧
          let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
          let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
          let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
          (1 - εv) * yMinus + εv * z0 ≤ p0M ∧ p0M ≤ εw * yMinus + (1 - εw) * z0 ∧
          εw * yPlus + (1 - εw) * z0 ≤ p0P ∧ p0P ≤ (1 - εv) * yPlus + εv * z0) ∧
        Tendsto p atBot atBot ∧ Tendsto p atTop atTop := by
  rcases (odeBarrierHypotheses_iff.mp hB) with ⟨hK, hγc, _, hδ, hCg, hCf, _, _, _, _, _, hg, _⟩
  obtain ⟨εv, hεv, heqv, hCv⟩ :=
    exists_lower_eps_root hK hγc hδ (((hg 0).1.trans (hg 0).2).trans_lt hCg_lt) hCf
  obtain ⟨εw, hεw, heqw, hCw⟩ := exists_upper_eps_root hK hγc hδ hCg hCg_lt hCf
  exact ⟨εv, hεv, εw, hεw, heqv, heqw,
    exists_oligopolyODESol_of_barrier_recipe_eps hB hεv hεw hCv hCw⟩

private lemma boundedDeriv_of_barrier_lt {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ} {δ Cg Cf : ℝ}
    (hB : ODEBarrierHypotheses K γc γd f g δ Cg Cf)
    (hCg_lt : Cg < (γd + (K : ℝ) * γc) / ((K : ℝ) * γc)) :
    ∃ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p ∧
      (∀ n < 0, odeLowerMinus K γc γd f g n < p n ∧ p n < odeUpperMinus K γc γd g n) ∧
      (∀ n > 0, odeLowerPlus K γc γd g n < p n ∧ p n < odeUpperPlus K γc γd f g n) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ n ∈ ({0}ᶜ : Set ℝ), c₁ ≤ deriv p n ∧ deriv p n ≤ c₂) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
        p0M ≤ p0P ∧
        let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
        let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        yMinus < p0M ∧ p0M < z0 ∧ z0 < p0P ∧ p0P < yPlus) ∧
      Tendsto p atBot atBot ∧ Tendsto p atTop atTop := by
  rcases (odeBarrierHypotheses_iff.mp hB) with ⟨hK, hγc, _, hδ, hCg, hCf, _, _, _, _, _, hg, _⟩
  obtain ⟨εv, hεv, _, hCv⟩ :=
    exists_lower_eps_root hK hγc hδ (((hg 0).1.trans (hg 0).2).trans_lt hCg_lt) hCf
  obtain ⟨εw, hεw, _, hCw⟩ := exists_upper_eps_root hK hγc hδ hCg hCg_lt hCf
  obtain ⟨p, hp_sol, hpM, hpP, hp_d, ⟨p0M, p0P, h0M, h0P, h0le, h0_1, h0_2, h0_3, h0_4⟩, hbt⟩ :=
    exists_oligopolyODESol_of_barrier_with_eps hB hεv hCv (Or.inr ⟨hεw, hCw⟩)
  obtain ⟨hp_low, hbot, htop⟩ := hbt hεw.1; obtain ⟨hv0, hvP0⟩ := yMinus_lt_z0_lt_yPlus hB
  have hK1 : (0 : ℝ) < (K : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < K))
  exact ⟨p, hp_sol, fun n hn ↦ (hpM n hn).2.2, fun n hn ↦ (hpP n hn).2.2,
    ⟨_, _, div_pos (mul_pos (mul_pos (mul_pos hK1 hγc) hδ) hεw.1)
      (mul_pos hCf (sub_pos.mpr hεw.2)), fun n hn ↦ ⟨hp_low n hn, (hp_d n hn).2⟩⟩,
    ⟨p0M, p0P, h0M, h0P, h0le, (convex_combo_strict_between hv0 hεv).1.trans_le h0_1,
      h0_2.trans_lt (by linarith [(convex_combo_strict_between hv0 hεw).2.2.2]),
      lt_of_lt_of_le (by linarith [(convex_combo_strict_between hvP0 hεw).1]) h0_3,
      h0_4.trans_lt (convex_combo_strict_between hvP0 hεv).2.2.2⟩, hbot, htop⟩

/-- Global existence of an increasing `C¹` solution on `ℝ \ {0}` to the oligopoly equilibrium
ODE under `AssType ∧ AssGOli` for all `γd ≥ 0` (including `γd = 0` when `inf g' = 0`). -/
theorem exists_oligopolyODESol_of_assType_assGOli {Ω : Type*} [MeasurableSpace Ω]
    {fM fS : ℝ → ℝ} {ε S M : Ω → ℝ} {μ : Measure Ω} {K : ℕ} {γc γd : ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hγd : 0 ≤ γd) (hAss : AssType fM fS ε S M μ)
    (hGOli : AssGOli (condMean fM fS γc)) :
    let f := effDensity fM fS γc; let g := condMean fM fS γc
    ∃ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p ∧
      (∀ n < 0, odeLowerMinus K γc γd f g n < p n ∧ p n < odeUpperMinus K γc γd g n) ∧
      (∀ n > 0, odeLowerPlus K γc γd g n < p n ∧ p n < odeUpperPlus K γc γd f g n) ∧
      (∃ C > 0, ∀ n ∈ ({0}ᶜ : Set ℝ), 0 < deriv p n ∧ deriv p n ≤ C) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
        p0M ≤ p0P ∧
        let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
        let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        yMinus < p0M ∧ p0M ≤ z0 ∧ z0 ≤ p0P ∧ p0P < yPlus) := by
  obtain ⟨_, _, hB⟩ :=
    assType_assGOli_satisfies_barrier_hypotheses (γd := γd) hK hγc hγd hAss hGOli
  exact exists_oligopolyODESol_of_barrier hB

/-- Under `AssType ∧ AssGOli` and strict inventory cost `0 < γd`, there exists a solution to the
oligopoly ODE with derivatives bounded away from `0` and `∞`, barrier bounds, and `±∞` limits
(`\label{thm:ODE}(b)`). -/
theorem exists_oligopolyODESol_boundedDeriv_of_assType_assGOli {Ω : Type*} [MeasurableSpace Ω]
    {fM fS : ℝ → ℝ} {ε S M : Ω → ℝ} {μ : Measure Ω} {K : ℕ} {γc γd : ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hγd : 0 < γd) (hAss : AssType fM fS ε S M μ)
    (hGOli : AssGOli (condMean fM fS γc)) :
    let f := effDensity fM fS γc; let g := condMean fM fS γc
    ∃ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p ∧
      (∀ n < 0, odeLowerMinus K γc γd f g n < p n ∧ p n < odeUpperMinus K γc γd g n) ∧
      (∀ n > 0, odeLowerPlus K γc γd g n < p n ∧ p n < odeUpperPlus K γc γd f g n) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ n ∈ ({0}ᶜ : Set ℝ), c₁ ≤ deriv p n ∧ deriv p n ≤ c₂) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
        p0M ≤ p0P ∧
        let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
        let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        yMinus < p0M ∧ p0M < z0 ∧ z0 < p0P ∧ p0P < yPlus) ∧
      Tendsto p atBot atBot ∧ Tendsto p atTop atTop := by
  obtain ⟨_, _, hB⟩ :=
    assType_assGOli_satisfies_barrier_hypotheses (γd := γd) hK hγc hγd.le hAss hGOli
  exact boundedDeriv_of_barrier_lt hB ((one_lt_div (by positivity : 0 < (K : ℝ) * γc)).mpr (by
    linarith))

/-- Global existence (`\label{thm:ODE}(a)-(b)`) under Appendix Assumption `\label{ass:ODE:ex}`
together with integrability of `f` and compact-gap monotonicity on `[y_-, (id - g)⁻¹(0)]` and
`[(id - g)⁻¹(0), y_+]`. -/
theorem exists_oligopolyODESol_of_assODEEx {K : ℕ} {γc γd : ℝ} {f g : ℝ → ℝ}
    (hK : 2 ≤ K) (hγc : 0 < γc) (hγd : 0 ≤ γd) (hf_int : Integrable f volume)
    (hEx : AssODEEx K γc γd f g)
    (hGapM : ∀ y ∈ Set.Icc (sInf {u : ℝ | effCDF f u / f u + u - g u = 0})
        (Function.invFun (fun u : ℝ ↦ u - g u) 0),
      0 < 1 + deriv (fun u ↦ effCDF f u / f u) y - deriv g y)
    (hGapP : ∀ y ∈ Set.Icc (Function.invFun (fun u : ℝ ↦ u - g u) 0)
        (sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}),
      0 < 1 - deriv (fun u ↦ effSurvival f u / f u) y - deriv g y) :
    ∃ p : ℝ → ℝ, IsOligopolyODESol K γc γd f g p ∧
      (∀ n < 0, odeLowerMinus K γc γd f g n < p n ∧ p n < odeUpperMinus K γc γd g n) ∧
      (∀ n > 0, odeLowerPlus K γc γd g n < p n ∧ p n < odeUpperPlus K γc γd f g n) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ ∀ n ∈ ({0}ᶜ : Set ℝ), c₁ ≤ deriv p n ∧ deriv p n ≤ c₂) ∧
      (∃ p0M p0P : ℝ, Tendsto p (𝓝[<] 0) (𝓝 p0M) ∧ Tendsto p (𝓝[>] 0) (𝓝 p0P) ∧
        p0M ≤ p0P ∧
        let yMinus := sInf {u : ℝ | effCDF f u / f u + u - g u = 0}
        let yPlus := sSup {u : ℝ | -(effSurvival f u / f u) + u - g u = 0}
        let z0 := Function.invFun (fun u : ℝ ↦ u - g u) 0
        yMinus < p0M ∧ p0M < z0 ∧ z0 < p0P ∧ p0P < yPlus) ∧
      Tendsto p atBot atBot ∧ Tendsto p atTop atTop := by
  obtain ⟨_, _, _, hCg_lt, hB⟩ :=
    assODEEx_satisfies_barrier_hypotheses hK hγc hγd hf_int hEx hGapM hGapP
  exact boundedDeriv_of_barrier_lt hB hCg_lt

end ExistenceTheorems

end Papers.arxiv_2107_12094
