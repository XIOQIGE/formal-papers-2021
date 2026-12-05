module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. R. Yafaev, "Semiclassical analysis in
   the limit circle case", arXiv:2106.04196, https://arxiv.org/abs/2106.04196. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04196.JostSolutions

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Semiclassical Analysis in the Limit Circle Case: Connection Coefficients

Connection coefficients $\sigma_\pm(z)$ and $\tau_\pm(z)$ relating the canonical fundamental pair
$(\varphi_z, \theta_z)$ to the semiclassical Jost basis $(f_z, \overline{f_{\bar{z}}})$,
Schwarz symmetry, entire dependence on $z$, asymptotic formulas (Theorem `LC`), Wronskian and
$L^2$-norm identities (Proposition `LCx`), and the power-law benchmark for D. R. Yafaev,
*Semiclassical analysis in the limit circle case* (`arXiv:2106.04196`, Sections 2.3–2.4), under
standard Lean axioms.

## Main declarations

* `connSigmaPlus`, `connSigmaMinus`, `connTauPlus`, `connTauMinus`: connection coefficients
  (`\label{eq:LCx}`).
* `regPhi_eq_conn_comb`, `regPhiDeriv_eq_conn_comb`, `regTheta_eq_conn_comb`,
  `regThetaDeriv_eq_conn_comb`: Jost-basis decompositions (`\label{eq:LC}`, `\label{eq:LCq}`).
* `connSigmaMinus_eq_star_connSigmaPlus_star`, `connTauMinus_eq_star_connTauPlus_star`,
  `differentiable_connSigmaPlus`, `differentiable_connSigmaMinus`, `differentiable_connTauPlus`,
  `differentiable_connTauMinus`: Schwarz symmetry (`\label{eq:LS}`) and entire dependence on $z$.
* `regPhi_asymp`, `regTheta_asymp`, `regPhiDeriv_asymp`, `regThetaDeriv_asymp`: Theorem `LC`
  (`\label{eq:LC1P}`, `\label{eq:LC2q}`, `\label{eq:LC1P+}`).
* `conn_wronskian_id`, `norm_sq_connSigmaMinus_sub_connSigmaPlus`, `integral_norm_sq_regPhi_pos`,
  `norm_connSigmaPlus_ne_norm_connSigmaMinus_of_im_ne_zero`,
  `connSigmaPlus_sub_mul_connSigmaMinus_ne_zero`: Wronskian identity (`\label{eq:Wro}`) and
  Proposition `LCx` (`\label{eq:LC2p}`).
* `powerLaw_satisfies_semiclassical`: Section 2.4 power-law benchmark (`\label{eq:pa}`).

## Source correspondence

* `main.tex` (`\label{eq:LC}`–`\label{eq:pa}`): Sections 2.3–2.4.
-/

namespace Papers.arxiv_2106_04196

public section

noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology

/-! ### 2.3 Connection Coefficients $\sigma_\pm(z)$, $\tau_\pm(z)$, Theorem `LC` & Prop. `LCx` -/

/-- Connection coefficient $\sigma_+(z) = (2i)^{-1}\{\varphi_z, \overline{f_{\bar{z}}}\}$
(`\label{eq:LCx}`). -/
@[expose] def connSigmaPlus (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) (x₀ : ℝ) (z : ℂ) :
    ℂ := (2 * Complex.I)⁻¹ * SturmLiouville.wronskian p
  (SturmLiouville.regPhi p q α z) (SturmLiouville.regPhiDeriv p q α z)
  (fun t ↦ starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) t))
  (fun t ↦ starRingEnd ℂ (jostSolDeriv p q x₀ (starRingEnd ℂ z) t)) 0

theorem connSigmaPlus_def (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) (x₀ : ℝ) (z : ℂ) :
    connSigmaPlus p q α x₀ z = (2 * Complex.I)⁻¹ * SturmLiouville.wronskian p
      (SturmLiouville.regPhi p q α z) (SturmLiouville.regPhiDeriv p q α z)
      (fun t ↦ starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) t))
      (fun t ↦ starRingEnd ℂ (jostSolDeriv p q x₀ (starRingEnd ℂ z) t)) 0 := rfl

/-- Connection coefficient $\sigma_-(z) = -(2i)^{-1}\{\varphi_z, f_z\}$ (`\label{eq:LCx}`). -/
@[expose] def connSigmaMinus (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) (x₀ : ℝ) (z : ℂ) :
    ℂ := -((2 * Complex.I)⁻¹ * SturmLiouville.wronskian p
  (SturmLiouville.regPhi p q α z) (SturmLiouville.regPhiDeriv p q α z)
  (jostSol p q x₀ z) (jostSolDeriv p q x₀ z) 0)

theorem connSigmaMinus_def (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) (x₀ : ℝ) (z : ℂ) :
    connSigmaMinus p q α x₀ z = -((2 * Complex.I)⁻¹ * SturmLiouville.wronskian p
      (SturmLiouville.regPhi p q α z) (SturmLiouville.regPhiDeriv p q α z)
      (jostSol p q x₀ z) (jostSolDeriv p q x₀ z) 0) := rfl

/-- Connection coefficient $\tau_+(z) = (2i)^{-1}\{\theta_z, \overline{f_{\bar{z}}}\}$
(`\label{eq:LCx}`). -/
@[expose] def connTauPlus (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) (x₀ : ℝ) (z : ℂ) : ℂ :=
  (2 * Complex.I)⁻¹ * SturmLiouville.wronskian p
    (SturmLiouville.regTheta p q α z) (SturmLiouville.regThetaDeriv p q α z)
    (fun t ↦ starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) t))
    (fun t ↦ starRingEnd ℂ (jostSolDeriv p q x₀ (starRingEnd ℂ z) t)) 0

theorem connTauPlus_def (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) (x₀ : ℝ) (z : ℂ) :
    connTauPlus p q α x₀ z = (2 * Complex.I)⁻¹ * SturmLiouville.wronskian p
      (SturmLiouville.regTheta p q α z) (SturmLiouville.regThetaDeriv p q α z)
      (fun t ↦ starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) t))
      (fun t ↦ starRingEnd ℂ (jostSolDeriv p q x₀ (starRingEnd ℂ z) t)) 0 := rfl

/-- Connection coefficient $\tau_-(z) = -(2i)^{-1}\{\theta_z, f_z\}$ (`\label{eq:LCx}`). -/
@[expose] def connTauMinus (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) (x₀ : ℝ) (z : ℂ) : ℂ :=
  -((2 * Complex.I)⁻¹ * SturmLiouville.wronskian p
    (SturmLiouville.regTheta p q α z) (SturmLiouville.regThetaDeriv p q α z)
    (jostSol p q x₀ z) (jostSolDeriv p q x₀ z) 0)

theorem connTauMinus_def (p q : ℝ → ℝ) (α : SturmLiouville.BoundaryParam) (x₀ : ℝ) (z : ℂ) :
    connTauMinus p q α x₀ z = -((2 * Complex.I)⁻¹ * SturmLiouville.wronskian p
      (SturmLiouville.regTheta p q α z) (SturmLiouville.regThetaDeriv p q α z)
      (jostSol p q x₀ z) (jostSolDeriv p q x₀ z) 0) := rfl

private lemma isSol_eq_jost_comb {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (z : ℂ) {u u' : ℝ → ℂ}
    (hu : SturmLiouville.IsSol p q z u u') :
    Set.EqOn u (fun x ↦ ((2 * Complex.I)⁻¹ * SturmLiouville.wronskian p u u'
        (fun t ↦ starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) t))
        (fun t ↦ starRingEnd ℂ (jostSolDeriv p q x₀ (starRingEnd ℂ z) t)) 0) * jostSol p q x₀ z x +
      (-((2 * Complex.I)⁻¹ * SturmLiouville.wronskian p u u'
        (jostSol p q x₀ z) (jostSolDeriv p q x₀ z) 0)) *
        starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) x)) (Set.Ici 0) ∧
    Set.EqOn u' (fun x ↦ ((2 * Complex.I)⁻¹ * SturmLiouville.wronskian p u u'
        (fun t ↦ starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) t))
        (fun t ↦ starRingEnd ℂ (jostSolDeriv p q x₀ (starRingEnd ℂ z) t)) 0) *
        jostSolDeriv p q x₀ z x + (-((2 * Complex.I)⁻¹ * SturmLiouville.wronskian p u u'
        (jostSol p q x₀ z) (jostSolDeriv p q x₀ z) 0)) *
        starRingEnd ℂ (jostSolDeriv p q x₀ (starRingEnd ℂ z) x)) (Set.Ici 0) := by
  have hW := wronskian_jostSol_jostSolConj hcoeff htail hflux z self_mem_Ici
  obtain ⟨h1, h2⟩ := (isSol_jostSol hcoeff z).eq_linear_comb_of_wronskian_ne_zero
    ordConnected_Ici subset_rfl hcoeff (isSol_jostSolConj hcoeff z) hu self_mem_Ici
    (by rw [hW]; exact mul_ne_zero two_ne_zero Complex.I_ne_zero)
  exact ⟨fun x hx ↦ by rw [h1 hx, hW]; ring, fun x hx ↦ by rw [h2 hx, hW]; ring⟩

/-- Basis decomposition `\label{eq:LC}`:
$\varphi_z(x) = \sigma_+(z) f_z(x) + \sigma_-(z) \overline{f_{\bar{z}}(x)}$ on $[0, \infty)$. -/
theorem regPhi_eq_conn_comb {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam) (z : ℂ)
    {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    SturmLiouville.regPhi p q α z x = connSigmaPlus p q α x₀ z * jostSol p q x₀ z x +
      connSigmaMinus p q α x₀ z * starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) x) :=
  (isSol_eq_jost_comb hcoeff htail hflux z (SturmLiouville.isSol_regPhi hcoeff α z)).1 hx

/-- Derivative basis decomposition:
$\varphi_z'(x) = \sigma_+(z) f_z'(x) + \sigma_-(z) \overline{f_{\bar{z}}'(x)}$ on $[0, \infty)$. -/
theorem regPhiDeriv_eq_conn_comb {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam) (z : ℂ)
    {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    SturmLiouville.regPhiDeriv p q α z x = connSigmaPlus p q α x₀ z * jostSolDeriv p q x₀ z x +
      connSigmaMinus p q α x₀ z * starRingEnd ℂ (jostSolDeriv p q x₀ (starRingEnd ℂ z) x) :=
  (isSol_eq_jost_comb hcoeff htail hflux z (SturmLiouville.isSol_regPhi hcoeff α z)).2 hx

/-- Basis decomposition `\label{eq:LCq}`:
$\theta_z(x) = \tau_+(z) f_z(x) + \tau_-(z) \overline{f_{\bar{z}}(x)}$ on $[0, \infty)$. -/
theorem regTheta_eq_conn_comb {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam) (z : ℂ)
    {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    SturmLiouville.regTheta p q α z x = connTauPlus p q α x₀ z * jostSol p q x₀ z x +
      connTauMinus p q α x₀ z * starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) x) :=
  (isSol_eq_jost_comb hcoeff htail hflux z (SturmLiouville.isSol_regTheta hcoeff α z)).1 hx

/-- Derivative basis decomposition:
$\theta_z'(x) = \tau_+(z) f_z'(x) + \tau_-(z) \overline{f_{\bar{z}}'(x)}$ on $[0, \infty)$. -/
theorem regThetaDeriv_eq_conn_comb {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam) (z : ℂ)
    {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    SturmLiouville.regThetaDeriv p q α z x = connTauPlus p q α x₀ z * jostSolDeriv p q x₀ z x +
      connTauMinus p q α x₀ z * starRingEnd ℂ (jostSolDeriv p q x₀ (starRingEnd ℂ z) x) :=
  (isSol_eq_jost_comb hcoeff htail hflux z (SturmLiouville.isSol_regTheta hcoeff α z)).2 hx

/-- Schwarz symmetry `\label{eq:LS}`: $\sigma_-(z) = \overline{\sigma_+(\bar{z})}$. -/
theorem connSigmaMinus_eq_star_connSigmaPlus_star {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (x₀ : ℝ) (z : ℂ) :
    connSigmaMinus p q α x₀ z = starRingEnd ℂ (connSigmaPlus p q α x₀ (starRingEnd ℂ z)) := by
  rw [connSigmaMinus_def, connSigmaPlus_def, map_mul,
    show starRingEnd ℂ ((2 * Complex.I)⁻¹) = -((2 * Complex.I)⁻¹) by
      simp only [map_inv₀, map_mul, map_ofNat, Complex.conj_I, mul_neg, neg_inv], neg_mul]
  congr 2; simp only [SturmLiouville.wronskian_apply, map_mul, map_sub, Complex.conj_ofReal,
    starRingEnd_self_apply, SturmLiouville.regPhi_conj hcoeff α (starRingEnd ℂ z) self_mem_Ici,
    SturmLiouville.regPhiDeriv_conj hcoeff α (starRingEnd ℂ z) self_mem_Ici]

/-- Schwarz symmetry `\label{eq:LS}`: $\tau_-(z) = \overline{\tau_+(\bar{z})}$. -/
theorem connTauMinus_eq_star_connTauPlus_star {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (x₀ : ℝ) (z : ℂ) :
    connTauMinus p q α x₀ z = starRingEnd ℂ (connTauPlus p q α x₀ (starRingEnd ℂ z)) := by
  rw [connTauMinus_def, connTauPlus_def, map_mul,
    show starRingEnd ℂ ((2 * Complex.I)⁻¹) = -((2 * Complex.I)⁻¹) by
      simp only [map_inv₀, map_mul, map_ofNat, Complex.conj_I, mul_neg, neg_inv], neg_mul]
  congr 2; simp only [SturmLiouville.wronskian_apply, map_mul, map_sub, Complex.conj_ofReal,
    starRingEnd_self_apply, SturmLiouville.regTheta_conj hcoeff α (starRingEnd ℂ z) self_mem_Ici,
    SturmLiouville.regThetaDeriv_conj hcoeff α (starRingEnd ℂ z) self_mem_Ici]

private lemma differentiable_conj_comp_conj {g : ℂ → ℂ} (hg : Differentiable ℂ g) :
    Differentiable ℂ (fun z ↦ starRingEnd ℂ (g (starRingEnd ℂ z))) := by
  intro z₀; let L : ℂ := starRingEnd ℂ (deriv g (starRingEnd ℂ z₀))
  refine (hasDerivAt_iff_isLittleO_nhds_zero (f' := L).mpr ?_).differentiableAt
  have hg0 := hasDerivAt_iff_isLittleO_nhds_zero.mp (hg (starRingEnd ℂ z₀)).hasDerivAt
  rw [Asymptotics.isLittleO_iff] at hg0 ⊢; intro c hc
  have hlim : Tendsto (fun h : ℂ ↦ starRingEnd ℂ h) (𝓝 0) (𝓝 0) := by
    simpa using (Complex.continuous_conj.tendsto 0)
  filter_upwards [hlim.eventually (hg0 hc)] with h hh
  rw [show ‖starRingEnd ℂ (g (starRingEnd ℂ (z₀ + h))) -
      starRingEnd ℂ (g (starRingEnd ℂ z₀)) - h • L‖ =
      ‖g (starRingEnd ℂ z₀ + starRingEnd ℂ h) - g (starRingEnd ℂ z₀) -
        starRingEnd ℂ h • deriv g (starRingEnd ℂ z₀)‖ by
    rw [← Complex.norm_conj]; congr 1; simp [L, smul_eq_mul]]
  simpa using hh

private lemma differentiable_conn_wronskian {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    {u u' : ℂ → ℝ → ℂ} (hu : Differentiable ℂ (fun z ↦ u z 0))
    (hu' : Differentiable ℂ (fun z ↦ u' z 0)) :
    Differentiable ℂ (fun z ↦ (2 * Complex.I)⁻¹ * SturmLiouville.wronskian p (u z) (u' z)
      (fun t ↦ starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) t))
      (fun t ↦ starRingEnd ℂ (jostSolDeriv p q x₀ (starRingEnd ℂ z) t)) 0) := by
  refine fun z ↦ ((((hu'.mul (differentiable_conj_comp_conj
      (differentiable_jostSol hcoeff htail self_mem_Ici))).sub
    (hu.mul (differentiable_conj_comp_conj
      (differentiable_jostSolDeriv hcoeff htail self_mem_Ici)))).const_mul
    ((2 * Complex.I)⁻¹ * (p 0 : ℂ))) z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ by
        simp only [Pi.mul_apply, Pi.sub_apply]; rw [SturmLiouville.wronskian_apply]; ring)

/-- Entire holomorphic dependence of $\sigma_+(z)$ on $\mathbb{C}$. -/
theorem differentiable_connSigmaPlus {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (α : SturmLiouville.BoundaryParam) : Differentiable ℂ (connSigmaPlus p q α x₀) :=
  differentiable_conn_wronskian hcoeff htail (SturmLiouville.differentiable_regPhi hcoeff α 0)
    (SturmLiouville.differentiable_regPhiDeriv hcoeff α 0)

/-- Entire holomorphic dependence of $\sigma_-(z)$ on $\mathbb{C}$. -/
theorem differentiable_connSigmaMinus {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (α : SturmLiouville.BoundaryParam) : Differentiable ℂ (connSigmaMinus p q α x₀) :=
  fun z ↦ ((differentiable_conj_comp_conj
    (differentiable_connSigmaPlus hcoeff htail α)) z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ connSigmaMinus_eq_star_connSigmaPlus_star hcoeff α x₀ w)

/-- Entire holomorphic dependence of $\tau_+(z)$ on $\mathbb{C}$. -/
theorem differentiable_connTauPlus {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (α : SturmLiouville.BoundaryParam) : Differentiable ℂ (connTauPlus p q α x₀) :=
  differentiable_conn_wronskian hcoeff htail (SturmLiouville.differentiable_regTheta hcoeff α 0)
    (SturmLiouville.differentiable_regThetaDeriv hcoeff α 0)

/-- Entire holomorphic dependence of $\tau_-(z)$ on $\mathbb{C}$. -/
theorem differentiable_connTauMinus {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (α : SturmLiouville.BoundaryParam) : Differentiable ℂ (connTauMinus p q α x₀) :=
  fun z ↦ ((differentiable_conj_comp_conj
    (differentiable_connTauPlus hcoeff htail α)) z).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w ↦ connTauMinus_eq_star_connTauPlus_star hcoeff α x₀ w)

private lemma norm_cexp_I_scPhase (p q : ℝ → ℝ) (x₀ x : ℝ) :
    ‖Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_neg_I_scPhase (p q : ℝ → ℝ) (x₀ x : ℝ) :
    ‖Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))‖ = 1 := by
  have h : -Complex.I * (scPhase p q x₀ x : ℂ) =
      ((-scPhase p q x₀ x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma tendsto_conn_comb_asymp (p q : ℝ → ℝ) (x₀ : ℝ) (cp cm : ℂ) (g₁ g₂ : ℝ → ℂ)
    (hg₁ : Tendsto g₁ atTop (𝓝 1)) (hg₂ : Tendsto g₂ atTop (𝓝 1)) :
    Tendsto (fun x ↦
        (cp * (g₁ x * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ))) +
          cm * (starRingEnd ℂ (g₂ x) * Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ)))) -
        (cp * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ)) +
          cm * Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))))
      atTop (𝓝 0) := by
  have he1 : Tendsto (fun x ↦ g₁ x - 1) atTop (𝓝 0) := by simpa using hg₁.sub_const 1
  have he2 : Tendsto (fun x ↦ starRingEnd ℂ (g₂ x - 1)) atTop (𝓝 0) := by
    have h1 := (Complex.continuous_conj.tendsto 0).comp (by simpa using hg₂.sub_const 1)
    rwa [map_zero] at h1
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      simpa using ((tendsto_zero_iff_norm_tendsto_zero.mp he1).const_mul ‖cp‖).add
        ((tendsto_zero_iff_norm_tendsto_zero.mp he2).const_mul ‖cm‖)))
  filter_upwards with x
  rw [show (cp * (g₁ x * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ))) +
        cm * (starRingEnd ℂ (g₂ x) * Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ)))) -
      (cp * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ)) +
        cm * Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))) =
      cp * ((g₁ x - 1) * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ))) +
      cm * (starRingEnd ℂ (g₂ x - 1) * Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))) by
    rw [map_sub, map_one]; ring]
  refine (norm_add_le _ _).trans_eq ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_cexp_I_scPhase, norm_cexp_neg_I_scPhase,
    mul_one, mul_one, map_sub, map_one]

private lemma star_cexp_I_scPhase (p q : ℝ → ℝ) (x₀ x : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ))) =
      Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ)) := by
  rw [← Complex.exp_conj]; congr 1; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]

private lemma tendsto_sol_asymp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (z cp cm : ℂ) (u : ℝ → ℂ)
    (hu : ∀ x ∈ Set.Ici (0 : ℝ),
      u x = cp * jostSol p q x₀ z x + cm * starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) x)) :
    Tendsto (fun x ↦ u x / (scAmp p q x : ℂ) -
        (cp * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ)) +
          cm * Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))))
      atTop (𝓝 0) := by
  refine (tendsto_conn_comb_asymp p q x₀ cp cm
    (fun x ↦ jostSol p q x₀ z x / scAnsatz p q x₀ x)
    (fun x ↦ jostSol p q x₀ (starRingEnd ℂ z) x / scAnsatz p q x₀ x)
    (jostSol_asymp hcoeff htail z) (jostSol_asymp hcoeff htail (starRingEnd ℂ z))).congr' ?_
  filter_upwards [Ici_mem_atTop x₀] with x hx
  have ha_ne : (scAmp p q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scAmp_ne_zero hcoeff htail hx)
  have hA_ne := scAnsatz_ne_zero hcoeff htail hx
  rw [hu x (htail.hx₀_pos.le.trans hx)]
  congr 1; rw [map_div₀, scAnsatz_apply, map_mul, Complex.conj_ofReal, star_cexp_I_scPhase]
  field_simp [ha_ne, hA_ne]

/-- **Theorem `LC` (`\label{eq:LC1P}`)**: semiclassical asymptotics of $\varphi_z(x)$ as
$x \to \infty$. -/
theorem regPhi_asymp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam) (z : ℂ) :
    Tendsto (fun x ↦ SturmLiouville.regPhi p q α z x / (scAmp p q x : ℂ) -
        (connSigmaPlus p q α x₀ z * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ)) +
          connSigmaMinus p q α x₀ z * Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))))
      atTop (𝓝 0) :=
  tendsto_sol_asymp hcoeff htail z _ _ _ fun _ hx ↦ regPhi_eq_conn_comb hcoeff htail hflux α z hx

/-- **Theorem `LC` (`\label{eq:LC2q}`)**: semiclassical asymptotics of $\theta_z(x)$ as
$x \to \infty$. -/
theorem regTheta_asymp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam) (z : ℂ) :
    Tendsto (fun x ↦ SturmLiouville.regTheta p q α z x / (scAmp p q x : ℂ) -
        (connTauPlus p q α x₀ z * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ)) +
          connTauMinus p q α x₀ z * Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))))
      atTop (𝓝 0) :=
  tendsto_sol_asymp hcoeff htail z _ _ _ fun _ hx ↦ regTheta_eq_conn_comb hcoeff htail hflux α z hx

/-- **Theorem `LC` (`\label{eq:LC1P+}`)**: semiclassical derivative asymptotics of $\varphi_z'(x)$
as $x \to \infty$. -/
theorem regPhiDeriv_asymp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam) (z : ℂ) :
    Tendsto (fun x ↦
        SturmLiouville.regPhiDeriv p q α z x /
          (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) -
        (connSigmaPlus p q α x₀ z * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ)) -
          connSigmaMinus p q α x₀ z * Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))))
      atTop (𝓝 0) := by
  refine (tendsto_conn_comb_asymp p q x₀ (connSigmaPlus p q α x₀ z) (-connSigmaMinus p q α x₀ z)
    (fun x ↦ jostSolDeriv p q x₀ z x / (Complex.I * (scFreq p q x : ℂ) * scAnsatz p q x₀ x))
    (fun x ↦ jostSolDeriv p q x₀ (starRingEnd ℂ z) x /
      (Complex.I * (scFreq p q x : ℂ) * scAnsatz p q x₀ x))
    (jostSolDeriv_asymp hcoeff htail hflux z)
    (jostSolDeriv_asymp hcoeff htail hflux (starRingEnd ℂ z))).congr' ?_
  filter_upwards [Ici_mem_atTop x₀] with x hx
  have ha_ne : (scAmp p q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scAmp_ne_zero hcoeff htail hx)
  have hξ_ne : (scFreq p q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scFreq_ne_zero hcoeff htail hx)
  have hA_ne := scAnsatz_ne_zero hcoeff htail hx
  rw [regPhiDeriv_eq_conn_comb hcoeff htail hflux α z (htail.hx₀_pos.le.trans hx),
    map_div₀, scAnsatz_apply]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, star_cexp_I_scPhase]
  field_simp [ha_ne, hξ_ne, hA_ne, Complex.I_ne_zero]; ring

/-- **Theorem `LC`** (differentiated `\label{eq:LC2q}`): semiclassical derivative asymptotics of
$\theta_z'(x)$ as $x \to \infty$. -/
theorem regThetaDeriv_asymp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam) (z : ℂ) :
    Tendsto (fun x ↦
        SturmLiouville.regThetaDeriv p q α z x /
          (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) -
        (connTauPlus p q α x₀ z * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ)) -
          connTauMinus p q α x₀ z * Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))))
      atTop (𝓝 0) := by
  refine (tendsto_conn_comb_asymp p q x₀ (connTauPlus p q α x₀ z) (-connTauMinus p q α x₀ z)
    (fun x ↦ jostSolDeriv p q x₀ z x / (Complex.I * (scFreq p q x : ℂ) * scAnsatz p q x₀ x))
    (fun x ↦ jostSolDeriv p q x₀ (starRingEnd ℂ z) x /
      (Complex.I * (scFreq p q x : ℂ) * scAnsatz p q x₀ x))
    (jostSolDeriv_asymp hcoeff htail hflux z)
    (jostSolDeriv_asymp hcoeff htail hflux (starRingEnd ℂ z))).congr' ?_
  filter_upwards [Ici_mem_atTop x₀] with x hx
  have ha_ne : (scAmp p q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scAmp_ne_zero hcoeff htail hx)
  have hξ_ne : (scFreq p q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scFreq_ne_zero hcoeff htail hx)
  have hA_ne := scAnsatz_ne_zero hcoeff htail hx
  rw [regThetaDeriv_eq_conn_comb hcoeff htail hflux α z (htail.hx₀_pos.le.trans hx),
    map_div₀, scAnsatz_apply]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, star_cexp_I_scPhase]
  field_simp [ha_ne, hξ_ne, hA_ne, Complex.I_ne_zero]; ring

/-- **Wronskian determinant identity (`\label{eq:Wro}`)**:
$2i(\sigma_+(z)\tau_-(z) - \sigma_-(z)\tau_+(z)) = 1$ for all $z \in \mathbb{C}$. -/
theorem conn_wronskian_id {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam) (z : ℂ) :
    2 * Complex.I *
      (connSigmaPlus p q α x₀ z * connTauMinus p q α x₀ z -
        connSigmaMinus p q α x₀ z * connTauPlus p q α x₀ z) = 1 := by
  let f₁ := jostSol p q x₀ z; let f₁' := jostSolDeriv p q x₀ z
  let f₂ := fun t ↦ starRingEnd ℂ (jostSol p q x₀ (starRingEnd ℂ z) t)
  let f₂' := fun t ↦ starRingEnd ℂ (jostSolDeriv p q x₀ (starRingEnd ℂ z) t)
  have hW := wronskian_jostSol_jostSolConj hcoeff htail hflux z self_mem_Ici
  rw [← SturmLiouville.wronskian_regPhi_regTheta hcoeff α z self_mem_Ici,
    SturmLiouville.wronskian_apply, regPhi_eq_conn_comb hcoeff htail hflux α z self_mem_Ici,
    regPhiDeriv_eq_conn_comb hcoeff htail hflux α z self_mem_Ici,
    regTheta_eq_conn_comb hcoeff htail hflux α z self_mem_Ici,
    regThetaDeriv_eq_conn_comb hcoeff htail hflux α z self_mem_Ici]
  have hW_expand : (p 0 : ℂ) *
      ((connSigmaPlus p q α x₀ z * f₁' 0 + connSigmaMinus p q α x₀ z * f₂' 0) *
          (connTauPlus p q α x₀ z * f₁ 0 + connTauMinus p q α x₀ z * f₂ 0) -
        (connSigmaPlus p q α x₀ z * f₁ 0 + connSigmaMinus p q α x₀ z * f₂ 0) *
          (connTauPlus p q α x₀ z * f₁' 0 + connTauMinus p q α x₀ z * f₂' 0)) =
      (connSigmaPlus p q α x₀ z * connTauMinus p q α x₀ z -
        connSigmaMinus p q α x₀ z * connTauPlus p q α x₀ z) *
        SturmLiouville.wronskian p f₁ f₁' f₂ f₂' 0 := by rw [SturmLiouville.wronskian_apply]; ring
  dsimp only [f₁, f₁', f₂, f₂'] at hW hW_expand; rw [hW_expand, hW]; ring

/-- **Proposition `LCx` (`\label{eq:LC2p}`)**:
$|\sigma_-(z)|^2 - |\sigma_+(z)|^2 = (\mathrm{Im}\, z)\int_0^\infty |\varphi_z(x)|^2\,dx$ for
$z \in \mathbb{C}$. -/
theorem norm_sq_connSigmaMinus_sub_connSigmaPlus {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam) (z : ℂ) :
    ‖connSigmaMinus p q α x₀ z‖ ^ 2 - ‖connSigmaPlus p q α x₀ z‖ ^ 2 =
      z.im * ∫ x in Set.Ioi (0 : ℝ), ‖SturmLiouville.regPhi p q α z x‖ ^ 2 := by
  have hrhs_lim : Tendsto (fun x ↦ z.im * ∫ y in (0 : ℝ)..x, ‖SturmLiouville.regPhi p q α z y‖ ^ 2)
      atTop (𝓝 (z.im * ∫ y in Set.Ioi (0 : ℝ), ‖SturmLiouville.regPhi p q α z y‖ ^ 2)) :=
    (MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0
      (isLimitCircleAtInf_of_semiclassical hcoeff htail hflux z _ _
        (SturmLiouville.isSol_regPhi hcoeff α z)) tendsto_id).const_mul z.im
  let sp := connSigmaPlus p q α x₀ z; let sm := connSigmaMinus p q α x₀ z
  let ep : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ))
  let em : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))
  let ε₀ : ℝ → ℂ := fun x ↦
    starRingEnd ℂ (SturmLiouville.regPhi p q α z x / (scAmp p q x : ℂ) - (sp * ep x + sm * em x))
  let ε₁ : ℝ → ℂ := fun x ↦
    SturmLiouville.regPhiDeriv p q α z x / (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) -
      (sp * ep x - sm * em x)
  have hε₀ : Tendsto ε₀ atTop (𝓝 0) := by
    have h0 := (Complex.continuous_conj.tendsto 0).comp (regPhi_asymp hcoeff htail hflux α z)
    rwa [map_zero] at h0
  have hε₁ : Tendsto ε₁ atTop (𝓝 0) := regPhiDeriv_asymp hcoeff htail hflux α z
  let rem : ℝ → ℂ := fun x ↦ Complex.I * ((sp * ep x - sm * em x) * ε₀ x +
    ε₁ x * (starRingEnd ℂ sp * em x + starRingEnd ℂ sm * ep x) + ε₁ x * ε₀ x)
  have hrem : Tendsto rem atTop (𝓝 0) := by
    let B₀ : ℝ := ‖sp‖ + ‖sm‖
    have hmaj : Tendsto (fun x ↦ B₀ * ‖ε₀ x‖ + ‖ε₁ x‖ * B₀ + ‖ε₁ x‖ * ‖ε₀ x‖) atTop (𝓝 0) := by
      have h0 := tendsto_zero_iff_norm_tendsto_zero.mp hε₀
      have h1 := tendsto_zero_iff_norm_tendsto_zero.mp hε₁
      simpa using ((h0.const_mul B₀).add (h1.mul_const B₀)).add (h1.mul h0)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj)
    filter_upwards with x
    have hb1 : ‖sp * ep x - sm * em x‖ ≤ B₀ := (norm_sub_le _ _).trans_eq (by
      dsimp only [ep, em]
      rw [norm_mul, norm_mul, norm_cexp_I_scPhase, norm_cexp_neg_I_scPhase, mul_one, mul_one])
    have hb2 : ‖starRingEnd ℂ sp * em x + starRingEnd ℂ sm * ep x‖ ≤ B₀ :=
      (norm_add_le _ _).trans_eq (by
        dsimp only [ep, em]; rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
          norm_cexp_I_scPhase, norm_cexp_neg_I_scPhase, mul_one, mul_one])
    dsimp only [rem]; rw [norm_mul, Complex.norm_I, one_mul]
    have h1 := norm_add_le ((sp * ep x - sm * em x) * ε₀ x +
      ε₁ x * (starRingEnd ℂ sp * em x + starRingEnd ℂ sm * ep x)) (ε₁ x * ε₀ x)
    have h2 := norm_add_le ((sp * ep x - sm * em x) * ε₀ x)
      (ε₁ x * (starRingEnd ℂ sp * em x + starRingEnd ℂ sm * ep x))
    rw [norm_mul] at h1; rw [norm_mul, norm_mul] at h2
    linarith [mul_le_mul_of_nonneg_right hb1 (norm_nonneg (ε₀ x)),
      mul_le_mul_of_nonneg_left hb2 (norm_nonneg (ε₁ x))]
  have hlhs_lim : Tendsto (fun x ↦ -((p x : ℂ) * SturmLiouville.regPhiDeriv p q α z x *
      starRingEnd ℂ (SturmLiouville.regPhi p q α z x)).im) atTop (𝓝 (‖sm‖ ^ 2 - ‖sp‖ ^ 2)) := by
    have hlim' : Tendsto (fun x ↦ -(rem x).im + (‖sm‖ ^ 2 - ‖sp‖ ^ 2))
        atTop (𝓝 (‖sm‖ ^ 2 - ‖sp‖ ^ 2)) := by
      simpa using ((Complex.continuous_im.tendsto 0).comp hrem).neg.add_const (‖sm‖ ^ 2 - ‖sp‖ ^ 2)
    refine hlim'.congr' ?_
    filter_upwards [Ici_mem_atTop x₀] with x hx
    have ha_ne : (scAmp p q x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scAmp_ne_zero hcoeff htail hx)
    have hIAa_ne : Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ) ≠ 0 := mul_ne_zero
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (scFreq_ne_zero hcoeff htail hx)))
      ha_ne
    have hrel : (p x : ℂ) * (scFreq p q x : ℂ) * (scAmp p q x : ℂ) ^ 2 = 1 := by
      exact_mod_cast scAmp_mul_scFreq_sq hcoeff htail hx
    have h_ep_em : ep x * em x = 1 := by
      dsimp only [ep, em]; rw [← Complex.exp_add]; convert Complex.exp_zero; ring
    have hconj_ep : starRingEnd ℂ (ep x) = em x := star_cexp_I_scPhase p q x₀ x
    have hconj_em : starRingEnd ℂ (em x) = ep x := by rw [← hconj_ep, starRingEnd_self_apply]
    have hφ'_eq : SturmLiouville.regPhiDeriv p q α z x =
        (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) * (sp * ep x - sm * em x + ε₁ x) := by
      dsimp only [ε₁]; rw [add_sub_cancel, mul_div_cancel₀ _ hIAa_ne]
    have hφc_eq : starRingEnd ℂ (SturmLiouville.regPhi p q α z x) =
        (scAmp p q x : ℂ) * (starRingEnd ℂ sp * em x + starRingEnd ℂ sm * ep x + ε₀ x) := by
      dsimp only [ε₀]; rw [map_sub, map_div₀, Complex.conj_ofReal, map_add, map_mul, map_mul,
        hconj_ep, hconj_em, add_sub_cancel, ← Complex.conj_ofReal, ← map_div₀, ← map_mul,
        mul_div_cancel₀ _ ha_ne]
    let w : ℂ := sp * starRingEnd ℂ sm * (ep x * ep x)
    have hmain : (sp * ep x - sm * em x) * (starRingEnd ℂ sp * em x + starRingEnd ℂ sm * ep x) =
        ((‖sp‖ ^ 2 - ‖sm‖ ^ 2 : ℝ) : ℂ) + (w - starRingEnd ℂ w) := by
      rw [show starRingEnd ℂ w = sm * starRingEnd ℂ sp * (em x * em x) by
        dsimp only [w]; rw [map_mul, map_mul, map_mul, starRingEnd_self_apply, hconj_ep]; ring]
      dsimp only [w]
      have hnorm1 : sp * starRingEnd ℂ sp = ((‖sp‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hnorm2 : sm * starRingEnd ℂ sm = ((‖sm‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      calc (sp * ep x - sm * em x) * (starRingEnd ℂ sp * em x + starRingEnd ℂ sm * ep x)
          = (sp * starRingEnd ℂ sp) * (ep x * em x) - (sm * starRingEnd ℂ sm) * (ep x * em x) +
              (sp * starRingEnd ℂ sm * (ep x * ep x) - sm * starRingEnd ℂ sp * (em x * em x)) := by
              ring
        _ = _ := by rw [h_ep_em, hnorm1, hnorm2]; push_cast; ring
    have hprod : (p x : ℂ) * SturmLiouville.regPhiDeriv p q α z x *
        starRingEnd ℂ (SturmLiouville.regPhi p q α z x) =
        Complex.I * (((‖sp‖ ^ 2 - ‖sm‖ ^ 2 : ℝ) : ℂ) + (w - starRingEnd ℂ w)) + rem x := by
      rw [hφ'_eq, hφc_eq]; dsimp only [rem]
      calc (p x : ℂ) * ((Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) *
              (sp * ep x - sm * em x + ε₁ x)) *
            ((scAmp p q x : ℂ) * (starRingEnd ℂ sp * em x + starRingEnd ℂ sm * ep x + ε₀ x))
          = ((p x : ℂ) * (scFreq p q x : ℂ) * (scAmp p q x : ℂ) ^ 2) *
              (Complex.I * ((sp * ep x - sm * em x) *
                (starRingEnd ℂ sp * em x + starRingEnd ℂ sm * ep x) +
                ((sp * ep x - sm * em x) * ε₀ x +
                  ε₁ x * (starRingEnd ℂ sp * em x + starRingEnd ℂ sm * ep x) + ε₁ x * ε₀ x))) := by
              ring
        _ = _ := by rw [hrel, one_mul, hmain]; ring
    have hw_im : (Complex.I * (w - starRingEnd ℂ w)).im = 0 := by
      rw [Complex.sub_conj]; simp [Complex.mul_im]
    rw [hprod]; simp only [Complex.add_im, mul_add, hw_im, add_zero, Complex.I_mul_im,
      Complex.ofReal_re]; ring
  exact tendsto_nhds_unique (hlhs_lim.congr' (by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
    exact SturmLiouville.neg_im_mul_regPhiDeriv_mul_conj_regPhi hcoeff α z hx)) hrhs_lim

/-- Strict positivity $\int_0^\infty |\varphi_z(x)|^2\,dx > 0$ for every $z \in \mathbb{C}$. -/
theorem integral_norm_sq_regPhi_pos {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam) (z : ℂ) :
    0 < ∫ x in Set.Ioi (0 : ℝ), ‖SturmLiouville.regPhi p q α z x‖ ^ 2 := by
  refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _) fun hzero ↦ ?_
  have hint := isLimitCircleAtInf_of_semiclassical hcoeff htail hflux z _ _
    (SturmLiouville.isSol_regPhi hcoeff α z)
  have hφ_zero : Set.EqOn (SturmLiouville.regPhi p q α z) 0 (Set.Ici (0 : ℝ)) :=
    eqOn_Ici_zero_of_ae_eq_halfLine
      (SturmLiouville.isSol_regPhi hcoeff α z).continuousOn_u continuousOn_const
      (((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hint).mp
        hzero.symm).mono fun _ hx ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp hx))
  cases α with
  | finite a =>
    have h0 := hφ_zero self_mem_Ici
    rw [SturmLiouville.regPhi_finite_zero hcoeff a z, Pi.zero_apply] at h0; exact one_ne_zero h0
  | dirichlet =>
    have hd1 := ((SturmLiouville.isSol_regPhi hcoeff .dirichlet z 0 self_mem_Ici).1).derivWithin
      (uniqueDiffOn_Ici 0 0 self_mem_Ici)
    have hd2 : derivWithin (SturmLiouville.regPhi p q .dirichlet z) (Set.Ici 0) 0 = 0 := by
      rw [derivWithin_congr (fun _ hy ↦ hφ_zero hy) (hφ_zero self_mem_Ici)]
      simp only [Pi.zero_apply]; exact congrFun (derivWithin_const (Set.Ici (0 : ℝ)) (0 : ℂ)) 0
    have h1 := hd1.symm.trans hd2
    rw [SturmLiouville.regPhiDeriv_dirichlet_zero hcoeff z] at h1; exact one_ne_zero h1

/-- For $\mathrm{Im}\, z \ne 0$, $|\sigma_+(z)| \ne |\sigma_-(z)|$. -/
theorem norm_connSigmaPlus_ne_norm_connSigmaMinus_of_im_ne_zero {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam) {z : ℂ}
    (hz : z.im ≠ 0) : ‖connSigmaPlus p q α x₀ z‖ ≠ ‖connSigmaMinus p q α x₀ z‖ := by
  intro heq; have hid := norm_sq_connSigmaMinus_sub_connSigmaPlus hcoeff htail hflux α z
  rw [heq, sub_self] at hid
  rcases mul_eq_zero.mp hid.symm with him | hint
  · exact hz him
  · exact (integral_norm_sq_regPhi_pos hcoeff htail hflux α z).ne' hint

/-- For $\mathrm{Im}\, z \ne 0$ and $|\omega| = 1$, $\sigma_+(z) - \omega \sigma_-(z) \ne 0$. -/
theorem connSigmaPlus_sub_mul_connSigmaMinus_ne_zero {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam) {z ω : ℂ}
    (hz : z.im ≠ 0) (hω : ‖ω‖ = 1) :
    connSigmaPlus p q α x₀ z - ω * connSigmaMinus p q α x₀ z ≠ 0 := by
  intro hzero; apply norm_connSigmaPlus_ne_norm_connSigmaMinus_of_im_ne_zero hcoeff htail hflux α hz
  rw [sub_eq_zero.mp hzero, norm_mul, hω, one_mul]

/-! ### 2.4 Power-Law Benchmark (`\label{eq:pa}`) -/

private lemma hasDerivWithinAt_rpow_Ici_one (c : ℝ) {x : ℝ} (hx : x ∈ Set.Ici (1 : ℝ)) :
    HasDerivWithinAt (fun t : ℝ ↦ t ^ c) (c * x ^ (c - 1)) (Set.Ici (1 : ℝ)) x :=
  (Real.hasDerivAt_rpow_const (Or.inl (zero_lt_one.trans_le hx).ne')).hasDerivWithinAt

/-- **Power-law benchmark (`\label{eq:pa}`)**: for $p(x) = x^\beta$ and $q(x) = x^\gamma$ on
$[1, \infty)$ with $\beta + \gamma > 2$ and $\beta - \gamma < 2$, both `IsSemiclassicalTailCoeff`
and `HasVanishingAmpFlux` hold. -/
theorem powerLaw_satisfies_semiclassical {β γ : ℝ} (h1 : 2 < β + γ) (h2 : β - γ < 2) :
    IsSemiclassicalTailCoeff (fun x : ℝ ↦ x ^ β) (fun x : ℝ ↦ x ^ γ) 1 ∧
      HasVanishingAmpFlux (fun x : ℝ ↦ x ^ β) (fun x : ℝ ↦ x ^ γ) 1 := by
  let c : ℝ := -(β + γ) / 4; have hc_def : c = -(β + γ) / 4 := rfl
  have ha_eq : ∀ x ∈ Set.Ici (1 : ℝ),
      scAmp (fun t : ℝ ↦ t ^ β) (fun t : ℝ ↦ t ^ γ) x = x ^ c := fun x hx ↦ by
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    rw [scAmp_apply, ← Real.rpow_add hx0, ← Real.rpow_mul hx0.le]; congr 1; rw [hc_def]; ring
  have ha'_eq : ∀ x ∈ Set.Ici (1 : ℝ),
      derivWithin (scAmp (fun t : ℝ ↦ t ^ β) (fun t : ℝ ↦ t ^ γ)) (Set.Ici (1 : ℝ)) x =
        c * x ^ (c - 1) := fun x hx ↦ by
    have hcongr : scAmp (fun t : ℝ ↦ t ^ β) (fun t : ℝ ↦ t ^ γ) =ᶠ[𝓝[Set.Ici 1] x]
        fun t : ℝ ↦ t ^ c := by filter_upwards [self_mem_nhdsWithin] with t ht; exact ha_eq t ht
    rw [hcongr.derivWithin_eq (ha_eq x hx)]
    exact (hasDerivWithinAt_rpow_Ici_one c hx).derivWithin (uniqueDiffOn_Ici 1 x hx)
  have hpa'_eq : ∀ x ∈ Set.Ici (1 : ℝ),
      x ^ β * derivWithin (scAmp (fun t : ℝ ↦ t ^ β) (fun t : ℝ ↦ t ^ γ)) (Set.Ici (1 : ℝ)) x =
        c * x ^ (β + c - 1) := fun x hx ↦ by
    rw [ha'_eq x hx, ← mul_assoc, mul_comm (x ^ β) c, mul_assoc,
      ← Real.rpow_add (zero_lt_one.trans_le hx)]; congr 2; ring
  have hpa''_eq : ∀ x ∈ Set.Ici (1 : ℝ),
      derivWithin (fun t : ℝ ↦ t ^ β *
        derivWithin (scAmp (fun s : ℝ ↦ s ^ β) (fun s : ℝ ↦ s ^ γ)) (Set.Ici (1 : ℝ)) t)
        (Set.Ici (1 : ℝ)) x = c * (β + c - 1) * x ^ (β + c - 2) := fun x hx ↦ by
    rw [(by filter_upwards [self_mem_nhdsWithin] with t ht; exact hpa'_eq t ht :
      (fun t : ℝ ↦ t ^ β * derivWithin (scAmp (fun s : ℝ ↦ s ^ β) (fun s : ℝ ↦ s ^ γ))
        (Set.Ici (1 : ℝ)) t) =ᶠ[𝓝[Set.Ici 1] x] fun t : ℝ ↦ c * t ^ (β + c - 1)).derivWithin_eq
        (hpa'_eq x hx),
      ((hasDerivWithinAt_rpow_Ici_one (β + c - 1) hx).const_mul c).derivWithin
        (uniqueDiffOn_Ici 1 x hx), show β + c - 1 - 1 = β + c - 2 by ring]; ring
  refine ⟨⟨zero_lt_one, fun x hx ↦ Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) γ,
    contDiffOn_id.rpow_const_of_ne fun x hx ↦ (zero_lt_one.trans_le hx).ne',
    contDiffOn_id.rpow_const_of_ne fun x hx ↦ (zero_lt_one.trans_le hx).ne', ?_, ?_⟩, ?_⟩
  · refine ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).mpr
        (integrableOn_Ioi_rpow_of_lt (a := 2 * c) (by rw [hc_def]; linarith) zero_lt_one)).congr_fun
      (fun x hx ↦ ?_) measurableSet_Ici
    rw [ha_eq x hx, ← Real.rpow_natCast, ← Real.rpow_mul (zero_lt_one.trans_le hx).le]; ring
  · have hint : IntegrableOn (fun x : ℝ ↦ (c * (β + c - 1)) * x ^ (β + 2 * c - 2))
        (Set.Ici (1 : ℝ)) :=
      ((integrableOn_Ici_iff_integrableOn_Ioi (by simp)).mpr
        (integrableOn_Ioi_rpow_of_lt (a := β + 2 * c - 2)
          (by rw [hc_def]; linarith) zero_lt_one)).const_mul _
    refine hint.congr_fun (fun x hx ↦ ?_) measurableSet_Ici
    rw [ha_eq x hx, hpa''_eq x hx, ← mul_assoc, mul_comm (x ^ c), mul_assoc,
      ← Real.rpow_add (zero_lt_one.trans_le hx)]; ring
  · refine (by simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by rw [hc_def]; linarith)).const_mul c :
        Tendsto (fun x : ℝ ↦ c * x ^ (-(1 - β - 2 * c))) atTop (𝓝 0)).congr' ?_
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with x hx
    rw [hpa'_eq x hx, ha_eq x hx, mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hx)]; ring

end

end

end Papers.arxiv_2106_04196
