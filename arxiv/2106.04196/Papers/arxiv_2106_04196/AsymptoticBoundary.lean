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

public import Papers.arxiv_2106_04196.ConnectionCoefficients
public import Papers.arxiv_2106_04196.JostSolutions
public import Papers.arxiv_2106_04196.MaximalOpAdjoint
public import Papers.arxiv_2106_04196.MinimalMaximalOp
public import Papers.arxiv_2106_04196.QuasiResolvent

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Semiclassical Analysis in the Limit Circle Case: Asymptotic Boundary Conditions

Formalization of Sections 4.1 and 4.2 of D. R. Yafaev, *Semiclassical analysis in the limit
circle case* (`arXiv:2106.04196`), covering:
- Theorem `LCR` (`\label{LCR}`, `\label{eq:LC2}`, `\label{eq:LC31}`): semiclassical large-$x$
  asymptotics of every $u \in \mathcal{D}(H_{\max})$, construction and $z$-independence of the
  asymptotic boundary functionals $s_+(u), s_-(u)$, and surjectivity of
  $u \mapsto (s_+(u), s_-(u))$ onto $\mathbb{C}^2$.
- Proposition `resAS` (`\label{resAS}`, `\label{eq:ABS}`): asymptotic Green's identity. In
  `main.tex` (`\label{eq:ABS}`, line 873), Yafaev's compiled
  equation misprints `-2i` as `+2i` (contradicting `\label{eq:qres4}` and proof line 896).
  In Mathlib's conjugate-left inner product `⟪x, y⟫_ℂ = ∫ x̄ y = ⟨y, x⟩_Yaf`, the true identity
  is `⟪v, H_max u⟫_ℂ - ⟪H_max v, u⟫_ℂ = -2i(s_+(u)\overline{s_+(v)} - s_-(u)\overline{s_-(v)})`
  (equivalently `⟪H_max u, v⟫_ℂ - ⟪u, H_max v⟫_ℂ =
  2i(\overline{s_+(u)} s_+(v) - \overline{s_-(u)} s_-(v))`).
- Proposition `ABS` (`\label{ABS}`, `\label{eq:ABS4}`): characterization of
  $\mathcal{D}(H_{\min})$ inside $\mathcal{D}(H_{\max})$ by $v(x) = o(a(x))$ as $x \to \infty$
  and $s_+(v) = s_-(v) = 0$, inducing
  $\mathcal{D}(H_{\max}) / \mathcal{D}(H_{\min}) \simeq_{\mathbb{C}} \mathbb{C}^2$.
- Theorem `ABX` (`\label{ABX}`, `\label{eq:gen2}`, `\label{eq:ABX2}`): self-adjointness and
  completeness of the unit-circle family $H_\omega$ ($|\omega| = 1$) defined by
  $s_+(u) = \omega s_-(u)$.

## Main declarations

* `Papers.«arxiv-2106.04196».asympCoeffPlus`, `Papers.«arxiv-2106.04196».asympCoeffMinus`:
  asymptotic boundary functionals $s_+(u)$ and $s_-(u)$ on $\mathcal{D}(H_{\max})$.
* `Papers.«arxiv-2106.04196».maxOp_domain_asymp`,
  `Papers.«arxiv-2106.04196».asympCoeff_eq_of_any_z`,
  `Papers.«arxiv-2106.04196».exists_maxOp_domain_with_asympCoeff`:
  Theorem `LCR` (`\label{LCR}`).
* `Papers.«arxiv-2106.04196».inner_maxOp_sub_inner_eq`,
  `Papers.«arxiv-2106.04196».inner_maxOp_sub_inner_repaired`,
  `Papers.«arxiv-2106.04196».counterexample_prop_resAS_compiled_eq_ABS`:
  Proposition `resAS` (`\label{resAS}`, `\label{eq:ABS}`, repaired sign and genuine-carrier
  counterexample to the compiled `+2i` formula).
* `Papers.«arxiv-2106.04196».mem_minOp_domain_iff_asympCoeff_eq_zero`,
  `Papers.«arxiv-2106.04196».tendsto_div_scAmp_zero_iff_asympCoeff_eq_zero`,
  `Papers.«arxiv-2106.04196».mem_minOp_domain_iff_tendsto_div_scAmp`,
  `Papers.«arxiv-2106.04196».maxOpModMinOpEquiv`:
  Proposition `ABS` (`\label{ABS}`, `\label{eq:ABS4}`) and Section 4.1 quotient isomorphism.
* `Papers.«arxiv-2106.04196».extOp`, `Papers.«arxiv-2106.04196».isSelfAdjoint_extOp`,
  `Papers.«arxiv-2106.04196».exists_eq_extOp_of_isSelfAdjoint`:
  self-adjoint extensions $H_\omega$ (`\label{eq:gen2}`) and Theorem `ABX` (`\label{ABX}`).
-/

namespace Papers.arxiv_2106_04196

public section

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped Topology InnerProductSpace LinearPMap

/-! ### 4.1 Asymptotic Boundary Functionals and Theorem `LCR` -/

/-- The asymptotic boundary functional $s_+(u)$ (`\label{eq:LC31}`, evaluated at $z = 0$) on the
domain of the maximal operator $H_{\max}$. -/
@[expose] def asympCoeffPlus {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) (u : (maxOp p q α).domain) : ℂ :=
  quasiResolventCoord hcoeff α hl2 0 u ((maxOp p q α) u) * connSigmaPlus p q α x₀ 0 +
    ⟪regPhiL2 hcoeff α hl2 0, (maxOp p q α) u⟫_ℂ * connTauPlus p q α x₀ 0

theorem asympCoeffPlus_def {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) (u : (maxOp p q α).domain) :
    asympCoeffPlus hcoeff α hl2 x₀ u =
      quasiResolventCoord hcoeff α hl2 0 u ((maxOp p q α) u) * connSigmaPlus p q α x₀ 0 +
        ⟪regPhiL2 hcoeff α hl2 0, (maxOp p q α) u⟫_ℂ * connTauPlus p q α x₀ 0 :=
  rfl

/-- The asymptotic boundary functional $s_-(u)$ (`\label{eq:LC31}`, evaluated at $z = 0$) on the
domain of the maximal operator $H_{\max}$. -/
@[expose] def asympCoeffMinus {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) (u : (maxOp p q α).domain) : ℂ :=
  quasiResolventCoord hcoeff α hl2 0 u ((maxOp p q α) u) * connSigmaMinus p q α x₀ 0 +
    ⟪regPhiL2 hcoeff α hl2 0, (maxOp p q α) u⟫_ℂ * connTauMinus p q α x₀ 0

theorem asympCoeffMinus_def {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) (u : (maxOp p q α).domain) :
    asympCoeffMinus hcoeff α hl2 x₀ u =
      quasiResolventCoord hcoeff α hl2 0 u ((maxOp p q α) u) * connSigmaMinus p q α x₀ 0 +
        ⟪regPhiL2 hcoeff α hl2 0, (maxOp p q α) u⟫_ℂ * connTauMinus p q α x₀ 0 :=
  rfl

private lemma quasiResolventCoord_add {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) (u₁ h₁ u₂ h₂ : L2HalfLine) :
    quasiResolventCoord hcoeff α hl2 z (u₁ + u₂) (h₁ + h₂) =
      quasiResolventCoord hcoeff α hl2 z u₁ h₁ +
        quasiResolventCoord hcoeff α hl2 z u₂ h₂ := by
  simp only [quasiResolventCoord_def, map_add]
  have hsub : (u₁ + u₂) - (quasiResolvent hcoeff α hl2 z h₁ + quasiResolvent hcoeff α hl2 z h₂) =
      (u₁ - quasiResolvent hcoeff α hl2 z h₁) + (u₂ - quasiResolvent hcoeff α hl2 z h₂) := by
    module
  rw [hsub, inner_add_right, add_div]

private lemma quasiResolventCoord_smul {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z c : ℂ) (u h : L2HalfLine) :
    quasiResolventCoord hcoeff α hl2 z (c • u) (c • h) =
      c * quasiResolventCoord hcoeff α hl2 z u h := by
  simp only [quasiResolventCoord_def, map_smul, ← smul_sub, inner_smul_right, mul_div_assoc]

theorem asympCoeffPlus_add {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (x₀ : ℝ)
    (u v : (maxOp p q α).domain) :
    asympCoeffPlus hcoeff α hl2 x₀ (u + v) =
      asympCoeffPlus hcoeff α hl2 x₀ u + asympCoeffPlus hcoeff α hl2 x₀ v := by
  rw [asympCoeffPlus_def, asympCoeffPlus_def, asympCoeffPlus_def,
    Submodule.coe_add, LinearPMap.map_add, quasiResolventCoord_add, inner_add_right]
  ring

theorem asympCoeffPlus_smul {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) (c : ℂ)
    (u : (maxOp p q α).domain) :
    asympCoeffPlus hcoeff α hl2 x₀ (c • u) = c * asympCoeffPlus hcoeff α hl2 x₀ u := by
  rw [asympCoeffPlus_def, asympCoeffPlus_def,
    Submodule.coe_smul, LinearPMap.map_smul, quasiResolventCoord_smul, inner_smul_right]
  ring

@[simp]
theorem asympCoeffPlus_zero {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) :
    asympCoeffPlus hcoeff α hl2 x₀ 0 = 0 := by
  simpa using asympCoeffPlus_smul hcoeff α hl2 x₀ 0 0

theorem asympCoeffMinus_add {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (x₀ : ℝ)
    (u v : (maxOp p q α).domain) :
    asympCoeffMinus hcoeff α hl2 x₀ (u + v) =
      asympCoeffMinus hcoeff α hl2 x₀ u + asympCoeffMinus hcoeff α hl2 x₀ v := by
  rw [asympCoeffMinus_def, asympCoeffMinus_def, asympCoeffMinus_def,
    Submodule.coe_add, LinearPMap.map_add, quasiResolventCoord_add, inner_add_right]
  ring

theorem asympCoeffMinus_smul {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) (c : ℂ)
    (u : (maxOp p q α).domain) :
    asympCoeffMinus hcoeff α hl2 x₀ (c • u) = c * asympCoeffMinus hcoeff α hl2 x₀ u := by
  rw [asympCoeffMinus_def, asympCoeffMinus_def,
    Submodule.coe_smul, LinearPMap.map_smul, quasiResolventCoord_smul, inner_smul_right]
  ring

@[simp]
theorem asympCoeffMinus_zero {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) :
    asympCoeffMinus hcoeff α hl2 x₀ 0 = 0 := by
  simpa using asympCoeffMinus_smul hcoeff α hl2 x₀ 0 0

private lemma tendsto_tail_integral_zero {g : ℝ → ℂ}
    (hg : IntegrableOn g (Set.Ioi (0 : ℝ))) :
    Tendsto (fun x ↦ ∫ y in Set.Ioi x, g y) atTop (𝓝 0) := by
  have hid : Tendsto (fun x : ℝ ↦ x) atTop atTop := tendsto_id
  have h1 := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hg hid
  have h2 : Tendsto (fun x ↦ (∫ y in Set.Ioi (0 : ℝ), g y) - ∫ y in (0 : ℝ)..x, g y)
      atTop (𝓝 0) := by
    have hsub := (tendsto_const_nhds (x := ∫ y in Set.Ioi (0 : ℝ), g y)).sub h1
    simpa only [sub_self] using hsub
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx0
  rw [intervalIntegral.integral_of_le hx0, ← Set.Ioc_union_Ioi_eq_Ioi hx0,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hg.mono_set Ioc_subset_Ioi_self) (hg.mono_set (Set.Ioi_subset_Ioi hx0)),
    add_sub_cancel_left]

private lemma tendsto_prefix_integral_inner {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) (h : L2HalfLine) :
    Tendsto (fun x ↦ ∫ y in Set.Ioo (0 : ℝ) x, SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y)
      atTop (𝓝 ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h⟫_ℂ) := by
  have hφ_int := integrableOn_regPhi_mul_Ioi hcoeff α hl2 z h
  have hinner : (∫ y in Set.Ioi (0 : ℝ), SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y) =
      ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h⟫_ℂ := by
    rw [inner_L2HalfLine_eq_integral]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
      (coeFn_regPhiL2_ae hcoeff α hl2 (starRingEnd ℂ z))] with y hy hy0
    rw [hy hy0, ← SturmLiouville.regPhi_conj hcoeff α z (Ioi_subset_Ici_self hy0),
      starRingEnd_self_apply]
  rw [← hinner]
  have hid : Tendsto (fun x : ℝ ↦ x) atTop atTop := tendsto_id
  refine (intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hφ_int hid).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx0
  rw [intervalIntegral.integral_of_le hx0, integral_Ioc_eq_integral_Ioo]

private lemma quasiResolventFnDeriv_asymp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) (h : L2HalfLine) :
    Tendsto (fun x ↦
        quasiResolventFnDeriv p q α z h x /
          (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) -
        ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h⟫_ℂ *
          (connTauPlus p q α x₀ z * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ)) -
            connTauMinus p q α x₀ z * Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))))
      atTop (𝓝 0) := by
  let c := ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h⟫_ℂ
  let A : ℝ → ℂ := fun x ↦ ∫ y in Set.Ioo (0 : ℝ) x, SturmLiouville.regPhi p q α z y * (h : ℝ → ℂ) y
  let B : ℝ → ℂ := fun x ↦ ∫ y in Set.Ioi x, SturmLiouville.regTheta p q α z y * (h : ℝ → ℂ) y
  let ep : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ))
  let em : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))
  let E_θ : ℝ → ℂ := fun x ↦
    SturmLiouville.regThetaDeriv p q α z x /
      (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) -
    (connTauPlus p q α x₀ z * ep x - connTauMinus p q α x₀ z * em x)
  let E_φ : ℝ → ℂ := fun x ↦
    SturmLiouville.regPhiDeriv p q α z x /
      (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) -
    (connSigmaPlus p q α x₀ z * ep x - connSigmaMinus p q α x₀ z * em x)
  have hE_θ : Tendsto E_θ atTop (𝓝 0) := regThetaDeriv_asymp hcoeff htail hflux α z
  have hE_φ : Tendsto E_φ atTop (𝓝 0) := regPhiDeriv_asymp hcoeff htail hflux α z
  have hA : Tendsto A atTop (𝓝 c) := tendsto_prefix_integral_inner hcoeff α hl2 z h
  have hB : Tendsto B atTop (𝓝 0) :=
    tendsto_tail_integral_zero (integrableOn_regTheta_mul_Ioi hcoeff α hl2 z h)
  let M_θ : ℝ := ‖connTauPlus p q α x₀ z‖ + ‖connTauMinus p q α x₀ z‖
  let M_φ : ℝ := ‖connSigmaPlus p q α x₀ z‖ + ‖connSigmaMinus p q α x₀ z‖
  have hmaj : Tendsto (fun x ↦
      (‖E_θ x‖ + M_θ) * ‖A x - c‖ + ‖c‖ * ‖E_θ x‖ + (‖E_φ x‖ + M_φ) * ‖B x‖) atTop (𝓝 0) := by
    have hAc : Tendsto (fun x ↦ A x - c) atTop (𝓝 0) := by
      simpa only [sub_self] using hA.sub_const c
    have hEθ_norm : Tendsto (fun x ↦ ‖E_θ x‖) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero (E := ℂ)).mp hE_θ
    have hEφ_norm : Tendsto (fun x ↦ ‖E_φ x‖) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero (E := ℂ)).mp hE_φ
    have hAc_norm : Tendsto (fun x ↦ ‖A x - c‖) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero (E := ℂ)).mp hAc
    have hB_norm : Tendsto (fun x ↦ ‖B x‖) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero (E := ℂ)).mp hB
    have hEθ_add : Tendsto (fun x ↦ ‖E_θ x‖ + M_θ) atTop (𝓝 M_θ) := by
      simpa only [zero_add] using hEθ_norm.add (tendsto_const_nhds (x := M_θ))
    have hEφ_add : Tendsto (fun x ↦ ‖E_φ x‖ + M_φ) atTop (𝓝 M_φ) := by
      simpa only [zero_add] using hEφ_norm.add (tendsto_const_nhds (x := M_φ))
    have h1 := hEθ_add.mul hAc_norm
    have h2 := hEθ_norm.const_mul ‖c‖
    have h3 := hEφ_add.mul hB_norm
    simpa only [zero_add, zero_mul, mul_zero, add_zero] using (h1.add h2).add h3
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj)
  filter_upwards with x
  have hnorm_ep : ‖ep x‖ = 1 := by
    dsimp only [ep]
    rw [show Complex.I * (scPhase p q x₀ x : ℂ) = ((scPhase p q x₀ x : ℂ) * Complex.I) by ring,
      Complex.norm_exp_ofReal_mul_I]
  have hnorm_em : ‖em x‖ = 1 := by
    dsimp only [em]
    rw [show -Complex.I * (scPhase p q x₀ x : ℂ) = (((-scPhase p q x₀ x : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hθ_bnd : ‖SturmLiouville.regThetaDeriv p q α z x /
      (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ))‖ ≤ ‖E_θ x‖ + M_θ := by
    have heq : SturmLiouville.regThetaDeriv p q α z x /
        (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) =
        E_θ x + (connTauPlus p q α x₀ z * ep x - connTauMinus p q α x₀ z * em x) := by
      dsimp only [E_θ]; ring
    rw [heq]
    have hsub_le : ‖connTauPlus p q α x₀ z * ep x - connTauMinus p q α x₀ z * em x‖ ≤ M_θ := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, hnorm_ep, hnorm_em, mul_one, mul_one]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hsub_le)
  have hφ_bnd : ‖SturmLiouville.regPhiDeriv p q α z x /
      (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ))‖ ≤ ‖E_φ x‖ + M_φ := by
    have heq : SturmLiouville.regPhiDeriv p q α z x /
        (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) =
        E_φ x + (connSigmaPlus p q α x₀ z * ep x - connSigmaMinus p q α x₀ z * em x) := by
      dsimp only [E_φ]; ring
    rw [heq]
    have hsub_le : ‖connSigmaPlus p q α x₀ z * ep x - connSigmaMinus p q α x₀ z * em x‖ ≤ M_φ := by
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_mul, norm_mul, hnorm_ep, hnorm_em, mul_one, mul_one]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hsub_le)
  have hsplit : quasiResolventFnDeriv p q α z h x /
        (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) -
      c * (connTauPlus p q α x₀ z * ep x - connTauMinus p q α x₀ z * em x) =
      (SturmLiouville.regThetaDeriv p q α z x /
        (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ))) * (A x - c) +
      c * E_θ x +
      (SturmLiouville.regPhiDeriv p q α z x /
        (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ))) * B x := by
    simp only [quasiResolventFnDeriv_apply, A, B, E_θ]; ring
  rw [hsplit]
  calc ‖(SturmLiouville.regThetaDeriv p q α z x /
          (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ))) * (A x - c) +
        c * E_θ x +
        (SturmLiouville.regPhiDeriv p q α z x /
          (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ))) * B x‖
      ≤ ‖(SturmLiouville.regThetaDeriv p q α z x /
            (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ))) * (A x - c) +
          c * E_θ x‖ +
        ‖(SturmLiouville.regPhiDeriv p q α z x /
            (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ))) * B x‖ := norm_add_le _ _
    _ ≤ ‖(SturmLiouville.regThetaDeriv p q α z x /
            (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ))) * (A x - c)‖ +
        ‖c * E_θ x‖ +
        ‖(SturmLiouville.regPhiDeriv p q α z x /
            (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ))) * B x‖ :=
      add_le_add_left (norm_add_le _ _) _
    _ ≤ _ := by
      rw [norm_mul, norm_mul, norm_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hθ_bnd (norm_nonneg _)) le_rfl)
        (mul_le_mul_of_nonneg_right hφ_bnd (norm_nonneg _))

private lemma maxOp_sub_smul_asymp_of_z {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) (u : (maxOp p q α).domain)
    {ũ ũ' : ℝ → ℂ} (hu_ae : ((u : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] ũ)
    (hũ_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ũ (ũ' x) (Set.Ici (0 : ℝ)) x)
    (_hũ'_cont : ContinuousOn ũ' (Set.Ici (0 : ℝ))) :
    let h_z : L2HalfLine := (maxOp p q α) u - z • (u : L2HalfLine)
    let Γ_z : ℂ := quasiResolventCoord hcoeff α hl2 z u h_z
    let sP : ℂ := Γ_z * connSigmaPlus p q α x₀ z +
      ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h_z⟫_ℂ * connTauPlus p q α x₀ z
    let sM : ℂ := Γ_z * connSigmaMinus p q α x₀ z +
      ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h_z⟫_ℂ * connTauMinus p q α x₀ z
    Tendsto (fun x ↦ ũ x / (scAmp p q x : ℂ) -
        (sP * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ)) +
          sM * Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ)))) atTop (𝓝 0) ∧
    Tendsto (fun x ↦ ũ' x / (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) -
        (sP * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ)) -
          sM * Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ)))) atTop (𝓝 0) := by
  intro h_z Γ_z sP sM
  have hu_eq : (u : L2HalfLine) =
      Γ_z • regPhiL2 hcoeff α hl2 z + quasiResolvent hcoeff α hl2 z h_z :=
    eq_smul_regPhi_add_quasiResolvent_of_maxOp_sub_smul hcoeff α hl2 z u.property rfl
  let w : ℝ → ℂ := fun x ↦ Γ_z * SturmLiouville.regPhi p q α z x + quasiResolventFn p q α z h_z x
  let w' : ℝ → ℂ := fun x ↦
    Γ_z * SturmLiouville.regPhiDeriv p q α z x + quasiResolventFnDeriv p q α z h_z x
  have hu_ae_w : ((u : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] w := by
    have hcoe : ((u : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure]
        ((Γ_z • regPhiL2 hcoeff α hl2 z +
          quasiResolvent hcoeff α hl2 z h_z : L2HalfLine) : ℝ → ℂ) := by
      rw [hu_eq]
    filter_upwards [hcoe, Lp.coeFn_add (Γ_z • regPhiL2 hcoeff α hl2 z)
        (quasiResolvent hcoeff α hl2 z h_z),
      Lp.coeFn_smul Γ_z (regPhiL2 hcoeff α hl2 z),
      coeFn_regPhiL2_ae hcoeff α hl2 z,
      coeFn_quasiResolvent_ae hcoeff α hl2 z h_z] with x hx hadd hsmul hφx hqx
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hφx, hqx, smul_eq_mul] at hx
    exact hx
  have hw_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt w (w' x) (Set.Ici (0 : ℝ)) x := fun x hx ↦
    ((SturmLiouville.isSol_regPhi hcoeff α z x hx).1.const_mul Γ_z).add
      (hasDerivWithinAt_quasiResolventFn hcoeff α hl2 z h_z hx)
  have hũ_eq_w : Set.EqOn ũ w (Set.Ici (0 : ℝ)) :=
    eqOn_Ici_zero_of_ae_eq_halfLine (fun x hx ↦ (hũ_deriv x hx).continuousWithinAt)
      (fun x hx ↦ (hw_deriv x hx).continuousWithinAt) (hu_ae.symm.trans hu_ae_w)
  have hũ'_eq_w' : Set.EqOn ũ' w' (Set.Ici (0 : ℝ)) := by
    intro x hx
    have h1 := (hũ_deriv x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)
    have h2 := (hw_deriv x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)
    rw [← h1, ← h2]
    exact derivWithin_congr hũ_eq_w (hũ_eq_w hx)
  let c_z := ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h_z⟫_ℂ
  let ep : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ))
  let em : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))
  refine ⟨?_, ?_⟩
  · have hq0 : Tendsto (fun x ↦
        quasiResolventFn p q α z h_z x / (scAmp p q x : ℂ) -
        c_z * (connTauPlus p q α x₀ z * ep x + connTauMinus p q α x₀ z * em x)) atTop (𝓝 0) := by
      let M : ℝ := (‖connSigmaPlus p q α x₀ z‖ + ‖connSigmaMinus p q α x₀ z‖ + 1) +
        (‖connTauPlus p q α x₀ z‖ + ‖connTauMinus p q α x₀ z‖ + 1)
      have hM_pos : 0 < M := by positivity
      have hφ_ev : ∀ᶠ x in atTop,
          ‖SturmLiouville.regPhi p q α z x / (scAmp p q x : ℂ) -
            (connSigmaPlus p q α x₀ z * ep x + connSigmaMinus p q α x₀ z * em x)‖ < 1 :=
        (tendsto_zero_iff_norm_tendsto_zero.mp (regPhi_asymp hcoeff htail hflux α z)).eventually
          (gt_mem_nhds zero_lt_one)
      have hθ_ev : ∀ᶠ x in atTop,
          ‖SturmLiouville.regTheta p q α z x / (scAmp p q x : ℂ) -
            (connTauPlus p q α x₀ z * ep x + connTauMinus p q α x₀ z * em x)‖ < 1 :=
        (tendsto_zero_iff_norm_tendsto_zero.mp (regTheta_asymp hcoeff htail hflux α z)).eventually
          (gt_mem_nhds zero_lt_one)
      have hrem_zero : Tendsto (fun x ↦
          (quasiResolventFn p q α z h_z x - SturmLiouville.regTheta p q α z x * c_z) /
            (scAmp p q x : ℂ)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
          ((isLittleO_iff.mp (quasiResolventFn_asymp hcoeff α hl2 z h_z))
            (div_pos (half_pos hε) hM_pos))
        obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hφ_ev
        obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp hθ_ev
        refine ⟨max (max x₀ N₁) (max N₂ N₃), fun x hx ↦ ?_⟩
        have hx₀ : x₀ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
        have hx₁ : N₁ ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
        have hx₂ : N₂ ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
        have hx₃ : N₃ ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
        have ha_pos : 0 < scAmp p q x := scAmp_pos hcoeff htail hx₀
        have hnorm_ep : ‖ep x‖ = 1 := by
          dsimp only [ep]
          rw [show Complex.I * (scPhase p q x₀ x : ℂ) =
            ((scPhase p q x₀ x : ℂ) * Complex.I) by ring,
            Complex.norm_exp_ofReal_mul_I]
        have hnorm_em : ‖em x‖ = 1 := by
          dsimp only [em]
          rw [show -Complex.I * (scPhase p q x₀ x : ℂ) =
            (((-scPhase p q x₀ x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have hφ_div : ‖SturmLiouville.regPhi p q α z x / (scAmp p q x : ℂ)‖ ≤
            ‖connSigmaPlus p q α x₀ z‖ + ‖connSigmaMinus p q α x₀ z‖ + 1 := by
          have heq : SturmLiouville.regPhi p q α z x / (scAmp p q x : ℂ) =
              (SturmLiouville.regPhi p q α z x / (scAmp p q x : ℂ) -
                (connSigmaPlus p q α x₀ z * ep x + connSigmaMinus p q α x₀ z * em x)) +
              (connSigmaPlus p q α x₀ z * ep x + connSigmaMinus p q α x₀ z * em x) := by
            ring
          rw [heq]
          calc ‖_ + _‖ ≤ ‖SturmLiouville.regPhi p q α z x / (scAmp p q x : ℂ) -
                  (connSigmaPlus p q α x₀ z * ep x + connSigmaMinus p q α x₀ z * em x)‖ +
                ‖connSigmaPlus p q α x₀ z * ep x + connSigmaMinus p q α x₀ z * em x‖ :=
                norm_add_le _ _
            _ ≤ 1 + (‖connSigmaPlus p q α x₀ z‖ + ‖connSigmaMinus p q α x₀ z‖) := by
                refine add_le_add (hN₂ x hx₂).le ((norm_add_le _ _).trans_eq ?_)
                rw [norm_mul, norm_mul, hnorm_ep, hnorm_em, mul_one, mul_one]
            _ = _ := by ring
        have hθ_div : ‖SturmLiouville.regTheta p q α z x / (scAmp p q x : ℂ)‖ ≤
            ‖connTauPlus p q α x₀ z‖ + ‖connTauMinus p q α x₀ z‖ + 1 := by
          have heq : SturmLiouville.regTheta p q α z x / (scAmp p q x : ℂ) =
              (SturmLiouville.regTheta p q α z x / (scAmp p q x : ℂ) -
                (connTauPlus p q α x₀ z * ep x + connTauMinus p q α x₀ z * em x)) +
              (connTauPlus p q α x₀ z * ep x + connTauMinus p q α x₀ z * em x) := by
            ring
          rw [heq]
          calc ‖_ + _‖ ≤ ‖SturmLiouville.regTheta p q α z x / (scAmp p q x : ℂ) -
                  (connTauPlus p q α x₀ z * ep x + connTauMinus p q α x₀ z * em x)‖ +
                ‖connTauPlus p q α x₀ z * ep x + connTauMinus p q α x₀ z * em x‖ :=
                norm_add_le _ _
            _ ≤ 1 + (‖connTauPlus p q α x₀ z‖ + ‖connTauMinus p q α x₀ z‖) := by
                refine add_le_add (hN₃ x hx₃).le ((norm_add_le _ _).trans_eq ?_)
                rw [norm_mul, norm_mul, hnorm_ep, hnorm_em, mul_one, mul_one]
            _ = _ := by ring
        have hsum_le : ‖SturmLiouville.regPhi p q α z x‖ + ‖SturmLiouville.regTheta p q α z x‖ ≤
            M * scAmp p q x := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
            div_le_iff₀ ha_pos] at hφ_div hθ_div
          dsimp only [M]; linarith
        have ho := hN₁ x hx₁
        rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at ho
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_div,
          Complex.norm_real, Real.norm_of_nonneg ha_pos.le, div_lt_iff₀ ha_pos]
        calc ‖quasiResolventFn p q α z h_z x - SturmLiouville.regTheta p q α z x * c_z‖
            ≤ ((ε / 2) / M) * (‖SturmLiouville.regPhi p q α z x‖ +
                ‖SturmLiouville.regTheta p q α z x‖) := ho
          _ ≤ ((ε / 2) / M) * (M * scAmp p q x) :=
              mul_le_mul_of_nonneg_left hsum_le (div_nonneg (half_pos hε).le hM_pos.le)
          _ = (ε / 2) * scAmp p q x := by field_simp [hM_pos.ne']
          _ < ε * scAmp p q x := mul_lt_mul_of_pos_right (half_lt_self hε) ha_pos
      have hθ_term : Tendsto (fun x ↦
          c_z * (SturmLiouville.regTheta p q α z x / (scAmp p q x : ℂ) -
            (connTauPlus p q α x₀ z * ep x + connTauMinus p q α x₀ z * em x))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (regTheta_asymp hcoeff htail hflux α z).const_mul c_z
      have hsum1 : Tendsto (fun x ↦
          (quasiResolventFn p q α z h_z x - SturmLiouville.regTheta p q α z x * c_z) /
            (scAmp p q x : ℂ) +
          c_z * (SturmLiouville.regTheta p q α z x / (scAmp p q x : ℂ) -
            (connTauPlus p q α x₀ z * ep x + connTauMinus p q α x₀ z * em x))) atTop (𝓝 0) := by
        simpa only [add_zero] using hrem_zero.add hθ_term
      refine hsum1.congr' ?_
      filter_upwards with x; ring
    have hφ_term : Tendsto (fun x ↦
        Γ_z * (SturmLiouville.regPhi p q α z x / (scAmp p q x : ℂ) -
          (connSigmaPlus p q α x₀ z * ep x + connSigmaMinus p q α x₀ z * em x))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (regPhi_asymp hcoeff htail hflux α z).const_mul Γ_z
    have hsum2 : Tendsto (fun x ↦
        Γ_z * (SturmLiouville.regPhi p q α z x / (scAmp p q x : ℂ) -
          (connSigmaPlus p q α x₀ z * ep x + connSigmaMinus p q α x₀ z * em x)) +
        (quasiResolventFn p q α z h_z x / (scAmp p q x : ℂ) -
          c_z * (connTauPlus p q α x₀ z * ep x + connTauMinus p q α x₀ z * em x))) atTop (𝓝 0) := by
      simpa only [add_zero] using hφ_term.add hq0
    refine hsum2.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
    rw [hũ_eq_w hx]
    dsimp only [w, sP, sM, c_z, ep, em]; ring
  · have hφ'_term : Tendsto (fun x ↦
        Γ_z * (SturmLiouville.regPhiDeriv p q α z x /
            (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) -
          (connSigmaPlus p q α x₀ z * ep x - connSigmaMinus p q α x₀ z * em x))) atTop (𝓝 0) := by
      simpa only [mul_zero] using (regPhiDeriv_asymp hcoeff htail hflux α z).const_mul Γ_z
    have hq'_term := quasiResolventFnDeriv_asymp hcoeff htail hflux α hl2 z h_z
    have hsum3 : Tendsto (fun x ↦
        Γ_z * (SturmLiouville.regPhiDeriv p q α z x /
            (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) -
          (connSigmaPlus p q α x₀ z * ep x - connSigmaMinus p q α x₀ z * em x)) +
        (quasiResolventFnDeriv p q α z h_z x /
            (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) -
          ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h_z⟫_ℂ *
            (connTauPlus p q α x₀ z * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ)) -
              connTauMinus p q α x₀ z *
                Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))))) atTop (𝓝 0) := by
      simpa only [add_zero] using hφ'_term.add hq'_term
    refine hsum3.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
    rw [hũ'_eq_w' hx]
    dsimp only [w', sP, sM, c_z, ep, em]; ring

/-- **Theorem `LCR` (`\label{LCR}`, `\label{eq:LC2}`)**: every $u \in \mathcal{D}(H_{\max})$
admits the semiclassical large-$x$ asymptotics
$$u(x) = a(x)\big(s_+(u)e^{i\Xi(x)} + s_-(u)e^{-i\Xi(x)} + o(1)\big), \quad x \to \infty.$$ -/
theorem maxOp_domain_asymp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (u : (maxOp p q α).domain)
    {ũ ũ' : ℝ → ℂ} (hu_ae : ((u : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] ũ)
    (hũ_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ũ (ũ' x) (Set.Ici (0 : ℝ)) x)
    (hũ'_cont : ContinuousOn ũ' (Set.Ici (0 : ℝ))) :
    Tendsto (fun x ↦ ũ x / (scAmp p q x : ℂ) -
        (asympCoeffPlus hcoeff α hl2 x₀ u * Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ)) +
          asympCoeffMinus hcoeff α hl2 x₀ u * Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))))
      atTop (𝓝 0) := by
  have h0 := (maxOp_sub_smul_asymp_of_z hcoeff htail hflux α hl2 0 u hu_ae hũ_deriv hũ'_cont).1
  simpa only [zero_smul, sub_zero, starRingEnd_apply, star_zero, asympCoeffPlus_def,
    asympCoeffMinus_def] using h0

/-- **Theorem `LCR` (`\label{eq:LC31}`)**: for any $z \in \mathbb{C}$ and any
$u \in \mathcal{D}(H_{\max})$, the asymptotic coefficients $s_\pm(u)$ satisfy
$$s_\pm(u) = \Gamma(z; (H_{\max} - z I)u)\,\sigma_\pm(z) +
  \langle (H_{\max} - z I)u, \varphi_{\bar{z}} \rangle\,\tau_\pm(z).$$ -/
theorem asympCoeff_eq_of_any_z {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (z : ℂ) (u : (maxOp p q α).domain) :
    let h_z : L2HalfLine := (maxOp p q α) u - z • (u : L2HalfLine)
    let Γ_z : ℂ := quasiResolventCoord hcoeff α hl2 z u h_z
    asympCoeffPlus hcoeff α hl2 x₀ u =
      Γ_z * connSigmaPlus p q α x₀ z +
        ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h_z⟫_ℂ * connTauPlus p q α x₀ z ∧
    asympCoeffMinus hcoeff α hl2 x₀ u =
      Γ_z * connSigmaMinus p q α x₀ z +
        ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h_z⟫_ℂ * connTauMinus p q α x₀ z := by
  intro h_z Γ_z
  obtain ⟨ũ, ũ', _, hu_ae, hũ_deriv, hũ'_cont, _, _, _⟩ :=
    (mem_maxOp_graph_iff p q α _ _).mp
      ((maxOp p q α).mem_graph_iff.mpr ⟨u, rfl, rfl⟩)
  obtain ⟨h0_u, h0_d⟩ :=
    maxOp_sub_smul_asymp_of_z hcoeff htail hflux α hl2 0 u hu_ae hũ_deriv hũ'_cont
  obtain ⟨hz_u, hz_d⟩ :=
    maxOp_sub_smul_asymp_of_z hcoeff htail hflux α hl2 z u hu_ae hũ_deriv hũ'_cont
  simp only [zero_smul, sub_zero, starRingEnd_apply, star_zero] at h0_u h0_d
  let sP_z : ℂ := Γ_z * connSigmaPlus p q α x₀ z +
    ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h_z⟫_ℂ * connTauPlus p q α x₀ z
  let sM_z : ℂ := Γ_z * connSigmaMinus p q α x₀ z +
    ⟪regPhiL2 hcoeff α hl2 (starRingEnd ℂ z), h_z⟫_ℂ * connTauMinus p q α x₀ z
  let ΔP : ℂ := sP_z - asympCoeffPlus hcoeff α hl2 x₀ u
  let ΔM : ℂ := sM_z - asympCoeffMinus hcoeff α hl2 x₀ u
  let ep : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ))
  let em : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))
  have hdiff_u : Tendsto (fun x ↦ ΔP * ep x + ΔM * em x) atTop (𝓝 0) := by
    have hsub : Tendsto (fun x ↦ (ũ x / (scAmp p q x : ℂ) -
        (asympCoeffPlus hcoeff α hl2 x₀ u * ep x + asympCoeffMinus hcoeff α hl2 x₀ u * em x)) -
        (ũ x / (scAmp p q x : ℂ) - (sP_z * ep x + sM_z * em x))) atTop (𝓝 (0 - 0)) :=
      h0_u.sub hz_u
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards with x
    dsimp only [ΔP, ΔM, sP_z, sM_z, ep, em]; ring
  have hdiff_d : Tendsto (fun x ↦ ΔP * ep x - ΔM * em x) atTop (𝓝 0) := by
    have hsub : Tendsto (fun x ↦
        (ũ' x / (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) -
          (asympCoeffPlus hcoeff α hl2 x₀ u * ep x - asympCoeffMinus hcoeff α hl2 x₀ u * em x)) -
        (ũ' x / (Complex.I * (scFreq p q x : ℂ) * (scAmp p q x : ℂ)) -
          (sP_z * ep x - sM_z * em x))) atTop (𝓝 (0 - 0)) :=
      h0_d.sub hz_d
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards with x
    dsimp only [ΔP, ΔM, sP_z, sM_z, ep, em]; ring
  have hP_zero : ΔP = 0 := by
    have h2P : Tendsto (fun x ↦ (2 * ΔP) * ep x) atTop (𝓝 0) := by
      have hadd : Tendsto (fun x ↦ (ΔP * ep x + ΔM * em x) + (ΔP * ep x - ΔM * em x))
          atTop (𝓝 (0 + 0)) := hdiff_u.add hdiff_d
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards with x; ring
    have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp h2P
    have hconst : Tendsto (fun _ : ℝ ↦ ‖2 * ΔP‖) atTop (𝓝 0) := by
      refine hnorm.congr' ?_
      filter_upwards with x
      have hnorm_ep : ‖ep x‖ = 1 := by
        dsimp only [ep]
        rw [show Complex.I * (scPhase p q x₀ x : ℂ) = ((scPhase p q x₀ x : ℂ) * Complex.I) by ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hnorm_ep, mul_one]
    have h0_norm : 0 = ‖2 * ΔP‖ :=
      tendsto_nhds_unique (f := fun _ : ℝ ↦ ‖2 * ΔP‖) (l := atTop)
        hconst (tendsto_const_nhds (x := ‖2 * ΔP‖))
    exact (mul_eq_zero.mp (norm_eq_zero.mp h0_norm.symm)).resolve_left two_ne_zero
  have hM_zero : ΔM = 0 := by
    have h2M : Tendsto (fun x ↦ (2 * ΔM) * em x) atTop (𝓝 0) := by
      have hsub : Tendsto (fun x ↦ (ΔP * ep x + ΔM * em x) - (ΔP * ep x - ΔM * em x))
          atTop (𝓝 (0 - 0)) := hdiff_u.sub hdiff_d
      rw [sub_self] at hsub
      refine hsub.congr' ?_
      filter_upwards with x; ring
    have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp h2M
    have hconst : Tendsto (fun _ : ℝ ↦ ‖2 * ΔM‖) atTop (𝓝 0) := by
      refine hnorm.congr' ?_
      filter_upwards with x
      have hnorm_em : ‖em x‖ = 1 := by
        dsimp only [em]
        rw [show -Complex.I * (scPhase p q x₀ x : ℂ) =
          (((-scPhase p q x₀ x : ℝ) : ℂ) * Complex.I) by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hnorm_em, mul_one]
    have h0_norm : 0 = ‖2 * ΔM‖ :=
      tendsto_nhds_unique (f := fun _ : ℝ ↦ ‖2 * ΔM‖) (l := atTop)
        hconst (tendsto_const_nhds (x := ‖2 * ΔM‖))
    exact (mul_eq_zero.mp (norm_eq_zero.mp h0_norm.symm)).resolve_left two_ne_zero
  exact ⟨(sub_eq_zero.mp hP_zero).symm, (sub_eq_zero.mp hM_zero).symm⟩

private lemma regPhiL2_zero_isMaxPair {p q : ℝ → ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) :
    IsMaxPair p q α (regPhiL2 hcoeff α hl2 0) 0 := by
  refine ⟨SturmLiouville.regPhi p q α 0, SturmLiouville.regPhiDeriv p q α 0,
    fun y ↦ -(q y : ℂ) * SturmLiouville.regPhi p q α 0 y,
    coeFn_regPhiL2_ae hcoeff α hl2 0,
    fun x hx ↦ (SturmLiouville.isSol_regPhi hcoeff α 0 x hx).1,
    (SturmLiouville.isSol_regPhi hcoeff α 0).continuousOn_u'
      hcoeff.continuousOn_p hcoeff.hp_pos,
    SturmLiouville.satisfiesBCZero_regPhi hcoeff α 0,
    fun b hb ↦ ?_, ?_⟩
  · have hcont : ContinuousOn (fun y ↦ -(q y : ℂ) * SturmLiouville.regPhi p q α 0 y)
        (Set.Icc 0 b) :=
      ((Complex.continuous_ofReal.comp_continuousOn hcoeff.hq_cont).neg.mul
        (SturmLiouville.isSol_regPhi hcoeff α 0).continuousOn_u).mono Icc_subset_Ici_self
    refine ⟨hcont.integrableOn_Icc, fun t ht ↦ ?_⟩
    have hcont1 : ContinuousOn
        (fun s ↦ (p s : ℂ) * SturmLiouville.regPhiDeriv p q α 0 s) (Set.Icc 0 t) :=
      ((Complex.continuous_ofReal.comp_continuousOn hcoeff.continuousOn_p).mul
        ((SturmLiouville.isSol_regPhi hcoeff α 0).continuousOn_u'
          hcoeff.continuousOn_p hcoeff.hp_pos)).mono Icc_subset_Ici_self
    exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 hcont1
      (fun s hs ↦ by
        have hd := ((SturmLiouville.isSol_regPhi hcoeff α 0 s
          (Ioo_subset_Icc_self hs).1).2).mono (Set.Ioi_subset_Ici hs.1.le)
        simpa only [zero_mul, add_zero] using hd)
      ((hcont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)).symm
  · filter_upwards [Lp.coeFn_zero ℂ 2 halfLineMeasure] with x hx
    rw [hx, Pi.zero_apply]; ring

/-- **Theorem `LCR` (surjectivity, `\label{eq:LC3x}`)**: for arbitrary $s_+, s_- \in \mathbb{C}$,
there exists $u \in \mathcal{D}(H_{\max})$ with $s_+(u) = s_+$ and $s_-(u) = s_-$. -/
theorem exists_maxOp_domain_with_asympCoeff {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (sP sM : ℂ) :
    ∃ u : (maxOp p q α).domain,
      asympCoeffPlus hcoeff α hl2 x₀ u = sP ∧ asympCoeffMinus hcoeff α hl2 x₀ u = sM := by
  let sp := connSigmaPlus p q α x₀ 0; let sm := connSigmaMinus p q α x₀ 0
  let tp := connTauPlus p q α x₀ 0; let tm := connTauMinus p q α x₀ 0
  let Γ : ℂ := 2 * Complex.I * (sP * tm - sM * tp)
  let c : ℂ := 2 * Complex.I * (sp * sM - sm * sP)
  have hφ0_ne : ⟪regPhiL2 hcoeff α hl2 0, regPhiL2 hcoeff α hl2 0⟫_ℂ ≠ 0 := by
    intro h0
    have hsq : ‖regPhiL2 hcoeff α hl2 0‖ ^ 2 = 0 := by
      rw [inner_self_eq_zero.mp h0, norm_zero, sq, zero_mul]
    rw [norm_sq_L2HalfLine_eq_integral] at hsq
    have hcongr : (∫ x in Set.Ioi (0 : ℝ), ‖(regPhiL2 hcoeff α hl2 0 : ℝ → ℂ) x‖ ^ 2) =
        ∫ x in Set.Ioi (0 : ℝ), ‖SturmLiouville.regPhi p q α 0 x‖ ^ 2 := by
      refine setIntegral_congr_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp
        (coeFn_regPhiL2_ae hcoeff α hl2 0)] with x hx hx0
      rw [hx hx0]
    rw [hcongr] at hsq
    exact (integral_norm_sq_regPhi_pos hcoeff htail hflux α 0).ne' hsq
  let h : L2HalfLine := (c / ⟪regPhiL2 hcoeff α hl2 0, regPhiL2 hcoeff α hl2 0⟫_ℂ) •
    regPhiL2 hcoeff α hl2 0
  have hinner_h : ⟪regPhiL2 hcoeff α hl2 0, h⟫_ℂ = c := by
    simp only [h, inner_smul_right, div_mul_cancel₀ _ hφ0_ne]
  have hφ0_dom : regPhiL2 hcoeff α hl2 0 ∈ (maxOp p q α).domain := by
    obtain ⟨y, hy1, _⟩ := (maxOp p q α).mem_graph_iff.mp
      ((mem_maxOp_graph_iff p q α _ _).mpr (regPhiL2_zero_isMaxPair hcoeff α hl2))
    dsimp only at hy1; rw [← hy1]; exact y.property
  have hφ0_apply : (maxOp p q α) ⟨regPhiL2 hcoeff α hl2 0, hφ0_dom⟩ = 0 := by
    obtain ⟨y, hy1, hy2⟩ := (maxOp p q α).mem_graph_iff.mp
      ((mem_maxOp_graph_iff p q α _ _).mpr (regPhiL2_zero_isMaxPair hcoeff α hl2))
    have hy_eq : y = ⟨regPhiL2 hcoeff α hl2 0, hφ0_dom⟩ := Subtype.ext hy1
    dsimp only at hy2; rw [← hy_eq, hy2]
  let u : (maxOp p q α).domain :=
    Γ • ⟨regPhiL2 hcoeff α hl2 0, hφ0_dom⟩ +
      ⟨quasiResolvent hcoeff α hl2 0 h, quasiResolvent_mem_maxOp_domain hcoeff α hl2 0 h⟩
  have hu_apply : (maxOp p q α) u = h := by
    have hr := maxOp_sub_smul_quasiResolvent hcoeff α hl2 0 h
    simp only [zero_smul, sub_zero] at hr
    dsimp only [u]
    rw [LinearPMap.map_add, LinearPMap.map_smul, hφ0_apply, smul_zero, zero_add, hr]
  have hΓ_eq : quasiResolventCoord hcoeff α hl2 0 u ((maxOp p q α) u) = Γ := by
    rw [hu_apply]
    exact (quasiResolventCoord_unique hcoeff α hl2 0 rfl).symm
  have hW := conn_wronskian_id hcoeff htail hflux α 0
  have hW' : 2 * Complex.I * (sp * tm - sm * tp) = 1 := hW
  refine ⟨u, ?_, ?_⟩
  · rw [asympCoeffPlus_def, hΓ_eq, hu_apply, hinner_h]
    dsimp only [sp, sm, tp, tm, Γ, c] at hW' ⊢
    linear_combination sP * hW'
  · rw [asympCoeffMinus_def, hΓ_eq, hu_apply, hinner_h]
    dsimp only [sp, sm, tp, tm, Γ, c] at hW' ⊢
    linear_combination sM * hW'

/-! ### 4.2 Asymptotic Green's Identity and Extensions $H_\omega$ -/

/-- **Proposition `resAS` (`\label{resAS}`, `\label{eq:ABS}`, conjugate form)**: for all
$u, v \in \mathcal{D}(H_{\max})$,
$$\langle H_{\max} u, v \rangle_{\mathbb{C}} - \langle u, H_{\max} v \rangle_{\mathbb{C}} =
  2i\big(\overline{s_+(u)}\,s_+(v) - \overline{s_-(u)}\,s_-(v)\big).$$
In Mathlib's conjugate-left inner product `⟪x, y⟫_ℂ = ∫ x̄ y = ⟨y, x⟩_Yaf`, this is the
complex conjugate of the true identity
`⟪v, H_max u⟫_ℂ - ⟪H_max v, u⟫_ℂ = -2i(s_+(u)\overline{s_+(v)} - s_-(u)\overline{s_-(v)})`.
(The compiled preprint misprints `-2i` as `+2i` in `\label{eq:ABS}`, contradicting
`\label{eq:qres4}` and its own proof step
$-i p(x)(u'(x)\bar{v}(x) - u(x)\bar{v}'(x)) = 2(s_+(u)\overline{s_+(v)} -
s_-(u)\overline{s_-(v)}) + o(1)$; see `inner_maxOp_sub_inner_repaired` and
`counterexample_prop_resAS_compiled_eq_ABS`.) -/
theorem inner_maxOp_sub_inner_eq {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (u v : (maxOp p q α).domain) :
    ⟪(maxOp p q α) u, (v : L2HalfLine)⟫_ℂ - ⟪(u : L2HalfLine), (maxOp p q α) v⟫_ℂ =
      2 * Complex.I *
        (starRingEnd ℂ (asympCoeffPlus hcoeff α hl2 x₀ u) * asympCoeffPlus hcoeff α hl2 x₀ v -
          starRingEnd ℂ (asympCoeffMinus hcoeff α hl2 x₀ u) *
            asympCoeffMinus hcoeff α hl2 x₀ v) := by
  obtain ⟨ũ, ũ', f_u, hu_ae, hũ_deriv, hũ'_cont, hbc_u, hf_u, hw_u⟩ :=
    (mem_maxOp_graph_iff p q α _ _).mp ((maxOp p q α).mem_graph_iff.mpr ⟨u, rfl, rfl⟩)
  obtain ⟨v1, v1', f_v, hv_ae, hv1_deriv, hv1'_cont, hbc_v, hf_v, hw_v⟩ :=
    (mem_maxOp_graph_iff p q α _ _).mp ((maxOp p q α).mem_graph_iff.mpr ⟨v, rfl, rfl⟩)
  have hgreen := greens_identity_maxOp hu_ae hũ_deriv hũ'_cont hbc_u hf_u hw_u
    hv_ae hv1_deriv hv1'_cont hbc_v hf_v hw_v
  let hu := (maxOp p q α) u
  let hv := (maxOp p q α) v
  let Γu := quasiResolventCoord hcoeff α hl2 0 u hu
  let Γv := quasiResolventCoord hcoeff α hl2 0 v hv
  let cu := ⟪regPhiL2 hcoeff α hl2 0, hu⟫_ℂ
  let cv := ⟪regPhiL2 hcoeff α hl2 0, hv⟫_ℂ
  have hdecomp : ∀ (w : (maxOp p q α).domain) {w1 w1' : ℝ → ℂ},
      ((w : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] w1 →
      (∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt w1 (w1' x) (Set.Ici (0 : ℝ)) x) →
      ∀ x ∈ Set.Ici (0 : ℝ),
        let hw := (maxOp p q α) w
        let Γw := quasiResolventCoord hcoeff α hl2 0 w hw
        let C₁ : ℝ → ℂ := fun t ↦ Γw +
          ∫ y in Set.Ioi t, SturmLiouville.regTheta p q α 0 y * (hw : ℝ → ℂ) y
        let C₂ : ℝ → ℂ := fun t ↦
          ∫ y in Set.Ioo (0 : ℝ) t, SturmLiouville.regPhi p q α 0 y * (hw : ℝ → ℂ) y
        w1 x = C₁ x * SturmLiouville.regPhi p q α 0 x + C₂ x * SturmLiouville.regTheta p q α 0 x ∧
        w1' x = C₁ x * SturmLiouville.regPhiDeriv p q α 0 x +
          C₂ x * SturmLiouville.regThetaDeriv p q α 0 x := by
    intro w w1 w1' hw_ae hw1_deriv
    let hw := (maxOp p q α) w
    let Γw := quasiResolventCoord hcoeff α hl2 0 w hw
    have hw_eq : (w : L2HalfLine) =
        Γw • regPhiL2 hcoeff α hl2 0 + quasiResolvent hcoeff α hl2 0 hw := by
      simpa using eq_smul_regPhi_add_quasiResolvent_of_maxOp_sub_smul hcoeff α hl2 0 w.property rfl
    let g : ℝ → ℂ := fun x ↦ Γw * SturmLiouville.regPhi p q α 0 x + quasiResolventFn p q α 0 hw x
    let g' : ℝ → ℂ := fun x ↦
      Γw * SturmLiouville.regPhiDeriv p q α 0 x + quasiResolventFnDeriv p q α 0 hw x
    have hw_ae_g : ((w : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] g := by
      have hcoe : ((w : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure]
          ((Γw • regPhiL2 hcoeff α hl2 0 +
            quasiResolvent hcoeff α hl2 0 hw : L2HalfLine) : ℝ → ℂ) := by
        rw [hw_eq]
      filter_upwards [hcoe, Lp.coeFn_add (Γw • regPhiL2 hcoeff α hl2 0)
          (quasiResolvent hcoeff α hl2 0 hw),
        Lp.coeFn_smul Γw (regPhiL2 hcoeff α hl2 0),
        coeFn_regPhiL2_ae hcoeff α hl2 0,
        coeFn_quasiResolvent_ae hcoeff α hl2 0 hw] with x hx hadd hsmul hφx hqx
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, hφx, hqx, smul_eq_mul] at hx; exact hx
    have hg_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (g' x) (Set.Ici (0 : ℝ)) x :=
      fun x hx ↦
        ((SturmLiouville.isSol_regPhi hcoeff α 0 x hx).1.const_mul Γw).add
          (hasDerivWithinAt_quasiResolventFn hcoeff α hl2 0 hw hx)
    have hw1_eq : Set.EqOn w1 g (Set.Ici (0 : ℝ)) :=
      eqOn_Ici_zero_of_ae_eq_halfLine (fun x hx ↦ (hw1_deriv x hx).continuousWithinAt)
        (fun x hx ↦ (hg_deriv x hx).continuousWithinAt) (hw_ae.symm.trans hw_ae_g)
    intro x hx
    have hd_eq : w1' x = g' x := by
      rw [← (hw1_deriv x hx).derivWithin (uniqueDiffOn_Ici 0 x hx),
        ← (hg_deriv x hx).derivWithin (uniqueDiffOn_Ici 0 x hx)]
      exact derivWithin_congr hw1_eq (hw1_eq hx)
    refine ⟨?_, ?_⟩
    · rw [hw1_eq hx]; dsimp only [g, Γw, hw]; rw [quasiResolventFn_apply]; ring
    · rw [hd_eq]; dsimp only [g', Γw, hw]; rw [quasiResolventFnDeriv_apply]; ring
  let C₁u : ℝ → ℂ := fun t ↦ Γu +
    ∫ y in Set.Ioi t, SturmLiouville.regTheta p q α 0 y * (hu : ℝ → ℂ) y
  let C₂u : ℝ → ℂ := fun t ↦
    ∫ y in Set.Ioo (0 : ℝ) t, SturmLiouville.regPhi p q α 0 y * (hu : ℝ → ℂ) y
  let C₁v : ℝ → ℂ := fun t ↦ Γv +
    ∫ y in Set.Ioi t, SturmLiouville.regTheta p q α 0 y * (hv : ℝ → ℂ) y
  let C₂v : ℝ → ℂ := fun t ↦
    ∫ y in Set.Ioo (0 : ℝ) t, SturmLiouville.regPhi p q α 0 y * (hv : ℝ → ℂ) y
  have hC₁u : Tendsto C₁u atTop (𝓝 Γu) := by
    simpa only [add_zero] using
      (tendsto_tail_integral_zero (integrableOn_regTheta_mul_Ioi hcoeff α hl2 0 hu)).const_add Γu
  have hC₂u : Tendsto C₂u atTop (𝓝 cu) := by
    simpa only [cu, map_zero] using tendsto_prefix_integral_inner hcoeff α hl2 0 hu
  have hC₁v : Tendsto C₁v atTop (𝓝 Γv) := by
    simpa only [add_zero] using
      (tendsto_tail_integral_zero (integrableOn_regTheta_mul_Ioi hcoeff α hl2 0 hv)).const_add Γv
  have hC₂v : Tendsto C₂v atTop (𝓝 cv) := by
    simpa only [cv, map_zero] using tendsto_prefix_integral_inner hcoeff α hl2 0 hv
  have hlim_rhs : Tendsto (fun x ↦
      (p x : ℂ) * (ũ x * starRingEnd ℂ (v1' x) - ũ' x * starRingEnd ℂ (v1 x))) atTop
      (𝓝 (cu * starRingEnd ℂ Γv - Γu * starRingEnd ℂ cv)) := by
    have hcomb : Tendsto (fun x ↦
        C₂u x * starRingEnd ℂ (C₁v x) - C₁u x * starRingEnd ℂ (C₂v x)) atTop
        (𝓝 (cu * starRingEnd ℂ Γv - Γu * starRingEnd ℂ cv)) :=
      (hC₂u.mul ((Complex.continuous_conj.tendsto _).comp hC₁v)).sub
        (hC₁u.mul ((Complex.continuous_conj.tendsto _).comp hC₂v))
    refine hcomb.congr' ?_
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
    obtain ⟨hu1, hu2⟩ := hdecomp u hu_ae hũ_deriv x hx
    obtain ⟨hv1, hv2⟩ := hdecomp v hv_ae hv1_deriv x hx
    have hφ_real : starRingEnd ℂ (SturmLiouville.regPhi p q α 0 x) =
        SturmLiouville.regPhi p q α 0 x := by
      simpa using SturmLiouville.regPhi_conj hcoeff α 0 hx
    have hφ'_real : starRingEnd ℂ (SturmLiouville.regPhiDeriv p q α 0 x) =
        SturmLiouville.regPhiDeriv p q α 0 x := by
      simpa using SturmLiouville.regPhiDeriv_conj hcoeff α 0 hx
    have hθ_real : starRingEnd ℂ (SturmLiouville.regTheta p q α 0 x) =
        SturmLiouville.regTheta p q α 0 x := by
      simpa using SturmLiouville.regTheta_conj hcoeff α 0 hx
    have hθ'_real : starRingEnd ℂ (SturmLiouville.regThetaDeriv p q α 0 x) =
        SturmLiouville.regThetaDeriv p q α 0 x := by
      simpa using SturmLiouville.regThetaDeriv_conj hcoeff α 0 hx
    have hW := SturmLiouville.wronskian_regPhi_regTheta hcoeff α 0 hx
    simp only [SturmLiouville.wronskian_apply] at hW
    rw [hu1, hu2, hv1, hv2]
    simp only [map_add, map_mul, hφ_real, hφ'_real, hθ_real, hθ'_real]
    dsimp only [C₁u, C₂u, C₁v, C₂v, Γu, Γv, hu, hv]
    calc _ = _ * ((p x : ℂ) * (SturmLiouville.regPhiDeriv p q α 0 x *
          SturmLiouville.regTheta p q α 0 x -
        SturmLiouville.regPhi p q α 0 x * SturmLiouville.regThetaDeriv p q α 0 x)) := by
          rw [hW, mul_one]
      _ = _ := by simp only [map_add]; ring
  have huniq : (⟪(v : L2HalfLine), hu⟫_ℂ - ⟪hv, (u : L2HalfLine)⟫_ℂ) =
      cu * starRingEnd ℂ Γv - Γu * starRingEnd ℂ cv :=
    tendsto_nhds_unique hgreen hlim_rhs
  have hinner_lhs : ⟪hu, (v : L2HalfLine)⟫_ℂ - ⟪(u : L2HalfLine), hv⟫_ℂ =
      starRingEnd ℂ cu * Γv - starRingEnd ℂ Γu * cv := by
    have hconj := congrArg (starRingEnd ℂ) huniq
    simp only [map_sub, map_mul, starRingEnd_self_apply] at hconj
    rw [inner_conj_symm (u : L2HalfLine) hv, inner_conj_symm hu (v : L2HalfLine)] at hconj
    exact hconj
  rw [hinner_lhs]
  let sp := connSigmaPlus p q α x₀ 0; let sm := connSigmaMinus p q α x₀ 0
  let tp := connTauPlus p q α x₀ 0; let tm := connTauMinus p q α x₀ 0
  have hsm_conj : starRingEnd ℂ sp = sm := by
    simpa [sp, sm] using (connSigmaMinus_eq_star_connSigmaPlus_star hcoeff α x₀ 0).symm
  have hsp_conj : starRingEnd ℂ sm = sp := by
    rw [← hsm_conj, starRingEnd_self_apply]
  have htm_conj : starRingEnd ℂ tp = tm := by
    simpa [tp, tm] using (connTauMinus_eq_star_connTauPlus_star hcoeff α x₀ 0).symm
  have htp_conj : starRingEnd ℂ tm = tp := by
    rw [← htm_conj, starRingEnd_self_apply]
  have hW := conn_wronskian_id hcoeff htail hflux α 0
  have hW' : 2 * Complex.I * (sp * tm - sm * tp) = 1 := hW
  dsimp only [sp, sm, tp, tm] at hsm_conj hsp_conj htm_conj htp_conj hW'
  rw [asympCoeffPlus_def, asympCoeffPlus_def, asympCoeffMinus_def, asympCoeffMinus_def]
  simp only [map_add, map_mul, hsm_conj, hsp_conj, htm_conj, htp_conj]
  dsimp only [Γu, Γv, cu, cv, hu, hv]
  calc _ = _ * (2 * Complex.I * (connSigmaPlus p q α x₀ 0 * connTauMinus p q α x₀ 0 -
        connSigmaMinus p q α x₀ 0 * connTauPlus p q α x₀ 0)) := by rw [hW', mul_one]
    _ = _ := by ring

/-- **Proposition `resAS` (`\label{resAS}`, `\label{eq:ABS}`, repaired)**: directly in the
`\label{eq:qres4}` / Yafaev inner-product convention
$\langle u, v \rangle_{\mathrm{Yaf}} = \langle v, u \rangle_{\mathbb{C}}$, for all
$u, v \in \mathcal{D}(H_{\max})$,
$$\langle v, H_{\max} u \rangle_{\mathbb{C}} - \langle H_{\max} v, u \rangle_{\mathbb{C}} =
  -2i\big(s_+(u)\overline{s_+(v)} - s_-(u)\overline{s_-(v)}\big),$$
repairing the `+2i` sign misprint in compiled `\label{eq:ABS}`. -/
theorem inner_maxOp_sub_inner_repaired {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (u v : (maxOp p q α).domain) :
    ⟪(v : L2HalfLine), (maxOp p q α) u⟫_ℂ - ⟪(maxOp p q α) v, (u : L2HalfLine)⟫_ℂ =
      -(2 * Complex.I) *
        (asympCoeffPlus hcoeff α hl2 x₀ u *
            starRingEnd ℂ (asympCoeffPlus hcoeff α hl2 x₀ v) -
          asympCoeffMinus hcoeff α hl2 x₀ u *
            starRingEnd ℂ (asympCoeffMinus hcoeff α hl2 x₀ v)) := by
  have h := congrArg (starRingEnd ℂ) (inner_maxOp_sub_inner_eq hcoeff htail hflux α hl2 u v)
  simp only [map_sub, map_mul, map_ofNat, Complex.conj_I, starRingEnd_self_apply] at h
  rw [inner_conj_symm, inner_conj_symm] at h
  linear_combination h

/-- Genuine-carrier counterexample to the compiled `+2i` sign in Proposition `resAS`
(`\label{resAS}`, `\label{eq:ABS}`): for $p(x) = 1$, $q(x) = x^4$ on $(0, \infty)$,
$\alpha = \mathrm{finite}\;0$, $x_0 = 1$, and $u = v \in \mathcal{D}(H_{\max})$ with
$s_+(u) = 1$ and $s_-(u) = 0$, the true identity gives `-2i`, which differs from the
compiled `+2i` value `2i`. -/
theorem counterexample_prop_resAS_compiled_eq_ABS :
    let p : ℝ → ℝ := fun _ ↦ 1
    let q : ℝ → ℝ := fun x ↦ x ^ 4
    let α : SturmLiouville.BoundaryParam := .finite 0
    ∃ (hcoeff : SturmLiouville.IsRegularCoeff p q)
      (_htail : IsSemiclassicalTailCoeff p q 1)
      (_hflux : HasVanishingAmpFlux p q 1)
      (hl2 : HasL2RegularPair p q α)
      (u v : (maxOp p q α).domain),
      ⟪(v : L2HalfLine), (maxOp p q α) u⟫_ℂ - ⟪(maxOp p q α) v, (u : L2HalfLine)⟫_ℂ ≠
        2 * Complex.I *
          (asympCoeffPlus hcoeff α hl2 1 u *
              starRingEnd ℂ (asympCoeffPlus hcoeff α hl2 1 v) -
            asympCoeffMinus hcoeff α hl2 1 u *
              starRingEnd ℂ (asympCoeffMinus hcoeff α hl2 1 v)) := by
  intro p q α
  have hp_eq : p = fun x : ℝ ↦ x ^ (0 : ℝ) := by ext x; simp [p]
  have hq_eq : q = fun x : ℝ ↦ x ^ (4 : ℝ) := by ext x; simp [q]
  have hcoeff : SturmLiouville.IsRegularCoeff p q :=
    ⟨fun _ _ ↦ zero_lt_one, contDiffOn_const, (continuous_pow 4).continuousOn⟩
  obtain ⟨htail, hflux⟩ := powerLaw_satisfies_semiclassical (β := 0) (γ := 4) (by norm_num)
    (by norm_num)
  rw [← hp_eq, ← hq_eq] at htail hflux
  have hl2 : HasL2RegularPair p q α :=
    (isLimitCircleAtInf_of_semiclassical hcoeff htail hflux).hasL2RegularPair hcoeff α
  obtain ⟨u, huP, huM⟩ := exists_maxOp_domain_with_asympCoeff hcoeff htail hflux α hl2 1 0
  refine ⟨hcoeff, htail, hflux, hl2, u, u, ?_⟩
  rw [inner_maxOp_sub_inner_repaired hcoeff htail hflux α hl2 u u, huP, huM]
  intro heq
  simp only [map_one, map_zero, mul_one, mul_zero, sub_zero] at heq
  have h4 : (4 : ℂ) * Complex.I = 0 := by linear_combination -heq
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero h4

/-- **Proposition `ABS` (`\label{ABS}`, `\label{eq:ABS4}`)**: a vector
$v \in \mathcal{D}(H_{\max})$ belongs to $\mathcal{D}(H_{\min})$ if and only if
$s_+(v) = s_-(v) = 0$. -/
theorem mem_minOp_domain_iff_asympCoeff_eq_zero {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (v : (maxOp p q α).domain) :
    (v : L2HalfLine) ∈ (minOp hcoeff α).domain ↔
      asympCoeffPlus hcoeff α hl2 x₀ v = 0 ∧ asympCoeffMinus hcoeff α hl2 x₀ v = 0 := by
  have hadj_eq : (maxOp p q α)† = minOp hcoeff α := minOp_eq_adjoint_maxOp hcoeff α
  have hdense_max : Dense ((maxOp p q α).domain : Set L2HalfLine) :=
    (dense_minPreOp_domain hcoeff α).mono (minPreOp_le_maxOp hcoeff α).1
  have hdom_iff : (v : L2HalfLine) ∈ (minOp hcoeff α).domain ↔
      ∀ u : (maxOp p q α).domain,
        ⟪(u : L2HalfLine), (maxOp p q α) v⟫_ℂ = ⟪(maxOp p q α) u, (v : L2HalfLine)⟫_ℂ := by
    rw [← hadj_eq]
    refine ⟨fun hv u ↦ ?_, fun hform ↦ ?_⟩
    · have h_isAdj : (maxOp p q α)†.IsFormalAdjoint (maxOp p q α) :=
        LinearPMap.adjoint_isFormalAdjoint hdense_max
      have h_eq := h_isAdj ⟨(v : L2HalfLine), hv⟩ u
      have hle : (maxOp p q α)† ≤ maxOp p q α := by
        rw [hadj_eq]; exact minOp_le_maxOp hcoeff α
      have h_op : (maxOp p q α)† ⟨(v : L2HalfLine), hv⟩ = (maxOp p q α) v :=
        @hle.2 ⟨(v : L2HalfLine), hv⟩ v rfl
      rw [h_op] at h_eq
      dsimp only at h_eq
      rw [← inner_conj_symm (u : L2HalfLine) ((maxOp p q α) v),
        ← inner_conj_symm ((maxOp p q α) u) (v : L2HalfLine), h_eq]
    · let S : L2HalfLine →ₗ.[ℂ] L2HalfLine :=
        (maxOp p q α).domRestrict (Submodule.span ℂ {(v : L2HalfLine)})
      have hS_le : S ≤ maxOp p q α := LinearPMap.domRestrict_le
      have hS_adj : S.IsFormalAdjoint (maxOp p q α) := by
        intro x u
        obtain ⟨hx_sp, hx_max⟩ := x.property
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx_sp
        rcases hx_sp with ⟨c, hc⟩
        have hxv : (x : L2HalfLine) = c • (v : L2HalfLine) := hc.symm
        have hSx : S x = c • (maxOp p q α) v := by
          have h1 : S x = (maxOp p q α) ⟨x.1, hx_max⟩ := @hS_le.2 x ⟨x.1, hx_max⟩ rfl
          have h2 : (⟨x.1, hx_max⟩ : (maxOp p q α).domain) = c • v := Subtype.ext hxv
          rw [h1, h2, LinearPMap.map_smul]
        rw [hSx, hxv, inner_smul_left, inner_smul_left,
          ← inner_conj_symm ((maxOp p q α) v) (u : L2HalfLine),
          ← inner_conj_symm (v : L2HalfLine) ((maxOp p q α) u), hform u]
      have hv_S : (v : L2HalfLine) ∈ S.domain :=
        ⟨Submodule.mem_span_singleton_self _, v.property⟩
      exact (LinearPMap.IsFormalAdjoint.symm hS_adj).le_adjoint hdense_max |>.1 hv_S
  rw [hdom_iff]
  refine ⟨fun hform ↦ ?_, fun ⟨hP, hM⟩ u ↦ ?_⟩
  · obtain ⟨u₁, hu₁P, hu₁M⟩ := exists_maxOp_domain_with_asympCoeff hcoeff htail hflux α hl2 1 0
    obtain ⟨u₂, hu₂P, hu₂M⟩ := exists_maxOp_domain_with_asympCoeff hcoeff htail hflux α hl2 0 1
    have h1 := inner_maxOp_sub_inner_eq hcoeff htail hflux α hl2 u₁ v
    rw [hform u₁, sub_self, hu₁P, hu₁M] at h1
    have h2 := inner_maxOp_sub_inner_eq hcoeff htail hflux α hl2 u₂ v
    rw [hform u₂, sub_self, hu₂P, hu₂M] at h2
    have h2i_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hsP : starRingEnd ℂ (asympCoeffPlus hcoeff α hl2 x₀ v) = 0 := by
      have h1' := (mul_eq_zero.mp h1.symm).resolve_left h2i_ne
      simpa using h1'
    have hsM : starRingEnd ℂ (asympCoeffMinus hcoeff α hl2 x₀ v) = 0 := by
      have h2' := (mul_eq_zero.mp h2.symm).resolve_left h2i_ne
      simpa using h2'
    refine ⟨?_, ?_⟩
    · rw [← starRingEnd_self_apply (asympCoeffPlus hcoeff α hl2 x₀ v), hsP, map_zero]
    · rw [← starRingEnd_self_apply (asympCoeffMinus hcoeff α hl2 x₀ v), hsM, map_zero]
  · have h1 := inner_maxOp_sub_inner_eq hcoeff htail hflux α hl2 u v
    rw [hP, hM, mul_zero, mul_zero, sub_self, mul_zero] at h1
    exact (sub_eq_zero.mp h1).symm

/-- **Proposition `ABS` (asymptotic vanishing equivalence, `\label{ABS}`)**: for
$v \in \mathcal{D}(H_{\max})$ with $C^1([0, \infty))$ representative $\tilde{v}$, we have
$\tilde{v}(x) / a(x) \to 0$ as $x \to \infty$ if and only if $s_+(v) = s_-(v) = 0$. -/
theorem tendsto_div_scAmp_zero_iff_asympCoeff_eq_zero {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (v : (maxOp p q α).domain)
    {ũ ũ' : ℝ → ℂ} (hv_ae : ((v : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] ũ)
    (hũ_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ũ (ũ' x) (Set.Ici (0 : ℝ)) x)
    (hũ'_cont : ContinuousOn ũ' (Set.Ici (0 : ℝ))) :
    Tendsto (fun x ↦ ũ x / (scAmp p q x : ℂ)) atTop (𝓝 0) ↔
      asympCoeffPlus hcoeff α hl2 x₀ v = 0 ∧ asympCoeffMinus hcoeff α hl2 x₀ v = 0 := by
  let sP : ℂ := asympCoeffPlus hcoeff α hl2 x₀ v
  let sM : ℂ := asympCoeffMinus hcoeff α hl2 x₀ v
  let ep : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * (scPhase p q x₀ x : ℂ))
  let em : ℝ → ℂ := fun x ↦ Complex.exp (-Complex.I * (scPhase p q x₀ x : ℂ))
  have hasymp := maxOp_domain_asymp hcoeff htail hflux α hl2 v hv_ae hũ_deriv hũ'_cont
  refine ⟨fun hv_lim ↦ ?_, fun ⟨hP, hM⟩ ↦ ?_⟩
  · have hosc : Tendsto (fun x ↦ sP * ep x + sM * em x) atTop (𝓝 0) := by
      have hsub := hv_lim.sub hasymp
      rw [sub_self] at hsub
      refine hsub.congr' (Eventually.of_forall fun x ↦ ?_)
      dsimp only [sP, sM, ep, em]; ring
    have h_lt : ∀ ε > 0, ‖sP + sM‖ < ε ∧ ‖sP - sM‖ < ε := by
      intro ε hε
      obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hosc ε hε
      let M : ℝ := max x₀ M₀
      obtain ⟨k, hk⟩ := exists_nat_gt (scPhase p q x₀ M / (2 * Real.pi))
      have hk_lt : scPhase p q x₀ M < (k : ℝ) * (2 * Real.pi) :=
        (div_lt_iff₀ (by positivity)).mp hk
      let t₁ : ℝ := (k : ℝ) * (2 * Real.pi)
      let t₂ : ℝ := (k : ℝ) * (2 * Real.pi) + Real.pi / 2
      have ht₁₂ : t₁ < t₂ := lt_add_of_pos_right t₁ (by positivity)
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp (tendsto_scPhase_atTop hcoeff htail hflux) t₂
      let B : ℝ := max M N
      have hMB : M ≤ B := le_max_left M N
      have ht₂_le : t₂ ≤ scPhase p q x₀ B := hN B (le_max_right M N)
      have hΞ_ici : ContinuousOn (scPhase p q x₀) (Set.Ici x₀) :=
        fun x hx ↦ (hasDerivWithinAt_scPhase hcoeff htail hx).continuousWithinAt
      have hΞ_cont : ContinuousOn (scPhase p q x₀) (Set.Icc M B) :=
        hΞ_ici.mono fun x hx ↦ (le_max_left x₀ M₀).trans hx.1
      have hiv := intermediate_value_Icc hMB hΞ_cont
      obtain ⟨x₁, hx₁_mem, hx₁⟩ := hiv ⟨hk_lt.le, ht₁₂.le.trans ht₂_le⟩
      obtain ⟨x₂, hx₂_mem, hx₂⟩ := hiv ⟨hk_lt.le.trans ht₁₂.le, ht₂_le⟩
      have h1 : ‖sP + sM‖ < ε := by
        have hep1 : ep x₁ = 1 := by
          dsimp only [ep]
          rw [show Complex.I * (scPhase p q x₀ x₁ : ℂ) =
              (k : ℂ) * (2 * Real.pi * Complex.I) by rw [hx₁]; push_cast; ring,
            Complex.exp_nat_mul_two_pi_mul_I]
        have hem1 : em x₁ = 1 := by
          dsimp only [em]
          rw [show -Complex.I * (scPhase p q x₀ x₁ : ℂ) =
              -((k : ℂ) * (2 * Real.pi * Complex.I)) by rw [hx₁]; push_cast; ring,
            Complex.exp_neg, Complex.exp_nat_mul_two_pi_mul_I, inv_one]
        have hd1 := hM₀ x₁ ((le_max_right x₀ M₀).trans hx₁_mem.1)
        rwa [hep1, hem1, mul_one, mul_one, dist_zero_right] at hd1
      have h2 : ‖sP - sM‖ < ε := by
        have hep2 : ep x₂ = Complex.I := by
          dsimp only [ep]
          rw [show Complex.I * (scPhase p q x₀ x₂ : ℂ) =
              (k : ℂ) * (2 * Real.pi * Complex.I) + Real.pi / 2 * Complex.I by
                rw [hx₂]; dsimp only [t₂]; push_cast; ring,
            Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul,
            Complex.exp_pi_div_two_mul_I]
        have hem2 : em x₂ = -Complex.I := by
          dsimp only [em]
          rw [show -Complex.I * (scPhase p q x₀ x₂ : ℂ) =
              -(Complex.I * (scPhase p q x₀ x₂ : ℂ)) by ring, Complex.exp_neg]
          change (ep x₂)⁻¹ = -Complex.I
          rw [hep2, Complex.inv_I]
        have hd2 := hM₀ x₂ ((le_max_right x₀ M₀).trans hx₂_mem.1)
        rw [hep2, hem2, dist_zero_right,
          show sP * Complex.I + sM * -Complex.I = Complex.I * (sP - sM) by ring,
          norm_mul, Complex.norm_I, one_mul] at hd2
        exact hd2
      exact ⟨h1, h2⟩
    have hsum : sP + sM = 0 :=
      by_contra fun h ↦ lt_irrefl _ (h_lt ‖sP + sM‖ (norm_pos_iff.mpr h)).1
    have hdiff : sP - sM = 0 :=
      by_contra fun h ↦ lt_irrefl _ (h_lt ‖sP - sM‖ (norm_pos_iff.mpr h)).2
    exact ⟨(mul_eq_zero.mp (by linear_combination hsum + hdiff : (2 : ℂ) * sP = 0)).resolve_left
        two_ne_zero,
      (mul_eq_zero.mp (by linear_combination hsum - hdiff : (2 : ℂ) * sM = 0)).resolve_left
        two_ne_zero⟩
  · refine hasymp.congr' (Eventually.of_forall fun x ↦ ?_)
    change ũ x / (scAmp p q x : ℂ) - (sP * ep x + sM * em x) = ũ x / (scAmp p q x : ℂ)
    dsimp only [sP, sM]
    rw [hP, hM, zero_mul, zero_mul, add_zero, sub_zero]

/-- **Proposition `ABS` (`\label{ABS}`)**: a vector $v \in \mathcal{D}(H_{\max})$ with
$C^1([0, \infty))$ representative $\tilde{v}$ belongs to $\mathcal{D}(H_{\min})$ if and only if
$\tilde{v}(x) = o(a(x))$ as $x \to \infty$. -/
theorem mem_minOp_domain_iff_tendsto_div_scAmp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (v : (maxOp p q α).domain)
    {ũ ũ' : ℝ → ℂ} (hv_ae : ((v : L2HalfLine) : ℝ → ℂ) =ᵐ[halfLineMeasure] ũ)
    (hũ_deriv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivWithinAt ũ (ũ' x) (Set.Ici (0 : ℝ)) x)
    (hũ'_cont : ContinuousOn ũ' (Set.Ici (0 : ℝ))) :
    (v : L2HalfLine) ∈ (minOp hcoeff α).domain ↔
      Tendsto (fun x ↦ ũ x / (scAmp p q x : ℂ)) atTop (𝓝 0) :=
  (mem_minOp_domain_iff_asympCoeff_eq_zero hcoeff htail hflux α hl2 v).trans
    (tendsto_div_scAmp_zero_iff_asympCoeff_eq_zero hcoeff htail hflux α hl2 v
      hv_ae hũ_deriv hũ'_cont).symm

private def asympCoeffMap {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) :
    (maxOp p q α).domain →ₗ[ℂ] ℂ × ℂ where
  toFun u := (asympCoeffPlus hcoeff α hl2 x₀ u, asympCoeffMinus hcoeff α hl2 x₀ u)
  map_add' u v := Prod.ext (asympCoeffPlus_add hcoeff α hl2 x₀ u v)
    (asympCoeffMinus_add hcoeff α hl2 x₀ u v)
  map_smul' c u := Prod.ext (asympCoeffPlus_smul hcoeff α hl2 x₀ c u)
    (asympCoeffMinus_smul hcoeff α hl2 x₀ c u)

private lemma asympCoeffMap_surjective {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) :
    Function.Surjective (asympCoeffMap hcoeff α hl2 x₀) := by
  rintro ⟨sP, sM⟩
  obtain ⟨u, huP, huM⟩ := exists_maxOp_domain_with_asympCoeff hcoeff htail hflux α hl2 sP sM
  exact ⟨u, Prod.ext huP huM⟩

/-- Factor-space isomorphism (`\label{eq:mapping}`): the asymptotic boundary map
$u \mapsto (s_+(u), s_-(u))$ induces a complex linear isomorphism
$\mathcal{D}(H_{\max}) / \mathcal{D}(H_{\min}) \simeq_{\mathbb{C}} \mathbb{C}^2$. -/
noncomputable def maxOpModMinOpEquiv {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) :
    ((maxOp p q α).domain ⧸
      Submodule.comap (maxOp p q α).domain.subtype (minOp hcoeff α).domain) ≃ₗ[ℂ] ℂ × ℂ :=
  (Submodule.quotEquivOfEq
    (Submodule.comap (maxOp p q α).domain.subtype (minOp hcoeff α).domain)
    (LinearMap.ker (asympCoeffMap hcoeff α hl2 x₀))
    (by
      ext u
      rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_ker, Prod.mk_eq_zero]
      exact mem_minOp_domain_iff_asympCoeff_eq_zero hcoeff htail hflux α hl2 u)).trans
    ((asympCoeffMap hcoeff α hl2 x₀).quotKerEquivOfSurjective
      (asympCoeffMap_surjective hcoeff htail hflux α hl2))

@[simp]
theorem maxOpModMinOpEquiv_apply_mk {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (u : (maxOp p q α).domain) :
    maxOpModMinOpEquiv hcoeff htail hflux α hl2 (Submodule.Quotient.mk u) =
      (asympCoeffPlus hcoeff α hl2 x₀ u, asympCoeffMinus hcoeff α hl2 x₀ u) := by
  rw [maxOpModMinOpEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk
    (asympCoeffMap hcoeff α hl2 x₀)
    (asympCoeffMap_surjective hcoeff htail hflux α hl2) u

/-- The domain submodule $\mathcal{D}(H_\omega) \subset \mathcal{D}(H_{\max})$ distinguished by
the asymptotic boundary condition $s_+(u) = \omega s_-(u)$ (`\label{eq:gen2}`). -/
@[expose] def extOpDomain {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) (ω : ℂ) :
    Submodule ℂ (maxOp p q α).domain where
  carrier := {u | asympCoeffPlus hcoeff α hl2 x₀ u = ω * asympCoeffMinus hcoeff α hl2 x₀ u}
  zero_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, asympCoeffPlus_add, asympCoeffMinus_add] at ha hb ⊢
    rw [ha, hb]; ring
  smul_mem' c _ ha := by
    simp only [Set.mem_ofPred_eq, asympCoeffPlus_smul, asympCoeffMinus_smul] at ha ⊢
    rw [ha]; ring

/-- The operator $H_\omega$ (`\label{eq:gen2}`), defined as the restriction of $H_{\max}$ to
$\mathcal{D}(H_\omega) = \{u \in \mathcal{D}(H_{\max}) : s_+(u) = \omega s_-(u)\}$. -/
@[expose] def extOp {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) (ω : ℂ) :
    L2HalfLine →ₗ.[ℂ] L2HalfLine :=
  (maxOp p q α).domRestrict ((extOpDomain hcoeff α hl2 x₀ ω).map (maxOp p q α).domain.subtype)

theorem extOp_def {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) (ω : ℂ) :
    extOp hcoeff α hl2 x₀ ω =
      (maxOp p q α).domRestrict
        ((extOpDomain hcoeff α hl2 x₀ ω).map (maxOp p q α).domain.subtype) :=
  rfl

theorem mem_extOp_domain_iff {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) (ω : ℂ)
    (u : L2HalfLine) :
    u ∈ (extOp hcoeff α hl2 x₀ ω).domain ↔
      ∃ hu : u ∈ (maxOp p q α).domain,
        asympCoeffPlus hcoeff α hl2 x₀ ⟨u, hu⟩ = ω * asympCoeffMinus hcoeff α hl2 x₀ ⟨u, hu⟩ := by
  rw [extOp_def, LinearPMap.domRestrict_domain, Submodule.mem_inf]
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hu, hbc⟩ ↦ ⟨⟨⟨u, hu⟩, hbc, rfl⟩, hu⟩⟩
  rcases h1 with ⟨v, hv, rfl⟩
  exact ⟨v.property, hv⟩

theorem extOp_le_maxOp {p q : ℝ → ℝ} (hcoeff : SturmLiouville.IsRegularCoeff p q)
    (α : SturmLiouville.BoundaryParam) (hl2 : HasL2RegularPair p q α) (x₀ : ℝ) (ω : ℂ) :
    extOp hcoeff α hl2 x₀ ω ≤ maxOp p q α := by
  rw [extOp_def]
  exact LinearPMap.domRestrict_le

theorem minOp_le_extOp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) (ω : ℂ) :
    minOp hcoeff α ≤ extOp hcoeff α hl2 x₀ ω := by
  have hle_max := minOp_le_maxOp hcoeff α
  have hle_ext := extOp_le_maxOp hcoeff α hl2 x₀ ω
  refine ⟨fun u hu ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · rw [mem_extOp_domain_iff]
    refine ⟨hle_max.1 hu, ?_⟩
    obtain ⟨hP, hM⟩ :=
      (mem_minOp_domain_iff_asympCoeff_eq_zero hcoeff htail hflux α hl2 ⟨u, hle_max.1 hu⟩).mp hu
    rw [hP, hM, mul_zero]
  · let y' : (maxOp p q α).domain := ⟨y.1, hle_ext.1 y.property⟩
    exact (@hle_max.2 x y' hxy).trans (@hle_ext.2 y y' rfl).symm

/-- **Theorem `ABX` (forward direction, `\label{ABX}`)**: for every $\omega \in \mathbb{T}$
($|\omega| = 1$), the operator $H_\omega$ is self-adjoint on $L^2(\mathbb{R}_+)$. -/
theorem isSelfAdjoint_extOp {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {ω : ℂ} (hω : ‖ω‖ = 1) :
    IsSelfAdjoint (extOp hcoeff α hl2 x₀ ω) := by
  have hω_mul : ω * starRingEnd ℂ ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω, one_pow, Complex.ofReal_one]
  have hdense : Dense ((extOp hcoeff α hl2 x₀ ω).domain : Set L2HalfLine) :=
    (dense_minPreOp_domain hcoeff α).mono
      ((minPreOp_le_minOp hcoeff α).trans (minOp_le_extOp hcoeff htail hflux α hl2 ω)).1
  have hle_ext := extOp_le_maxOp hcoeff α hl2 x₀ ω
  have hsym : (extOp hcoeff α hl2 x₀ ω).IsFormalAdjoint (extOp hcoeff α hl2 x₀ ω) := by
    intro u v
    let u' : (maxOp p q α).domain := ⟨u.1, hle_ext.1 u.property⟩
    let v' : (maxOp p q α).domain := ⟨v.1, hle_ext.1 v.property⟩
    have hu_eq : (extOp hcoeff α hl2 x₀ ω) u = (maxOp p q α) u' := @hle_ext.2 u u' rfl
    have hv_eq : (extOp hcoeff α hl2 x₀ ω) v = (maxOp p q α) v' := @hle_ext.2 v v' rfl
    obtain ⟨_, hu_bc⟩ := (mem_extOp_domain_iff hcoeff α hl2 x₀ ω u.1).mp u.property
    obtain ⟨_, hv_bc⟩ := (mem_extOp_domain_iff hcoeff α hl2 x₀ ω v.1).mp v.property
    have hgreen := inner_maxOp_sub_inner_eq hcoeff htail hflux α hl2 u' v'
    have hprod : starRingEnd ℂ (asympCoeffPlus hcoeff α hl2 x₀ u') *
          asympCoeffPlus hcoeff α hl2 x₀ v' -
        starRingEnd ℂ (asympCoeffMinus hcoeff α hl2 x₀ u') *
          asympCoeffMinus hcoeff α hl2 x₀ v' = 0 := by
      have hu_bc' : asympCoeffPlus hcoeff α hl2 x₀ u' = ω * asympCoeffMinus hcoeff α hl2 x₀ u' :=
        hu_bc
      have hv_bc' : asympCoeffPlus hcoeff α hl2 x₀ v' = ω * asympCoeffMinus hcoeff α hl2 x₀ v' :=
        hv_bc
      rw [hu_bc', hv_bc', map_mul]
      calc (starRingEnd ℂ ω * starRingEnd ℂ (asympCoeffMinus hcoeff α hl2 x₀ u')) *
              (ω * asympCoeffMinus hcoeff α hl2 x₀ v') -
            starRingEnd ℂ (asympCoeffMinus hcoeff α hl2 x₀ u') *
              asympCoeffMinus hcoeff α hl2 x₀ v'
          = (ω * starRingEnd ℂ ω - 1) * (starRingEnd ℂ (asympCoeffMinus hcoeff α hl2 x₀ u') *
              asympCoeffMinus hcoeff α hl2 x₀ v') := by ring
        _ = 0 := by rw [hω_mul, sub_self, zero_mul]
    rw [hprod, mul_zero] at hgreen
    rw [hu_eq, hv_eq]
    exact sub_eq_zero.mp hgreen
  refine le_antisymm ?_ (hsym.le_adjoint hdense)
  have hadj_le_max : (extOp hcoeff α hl2 x₀ ω)† ≤ maxOp p q α := by
    rw [← maxOp_eq_adjoint_minOp hcoeff α]
    exact LinearPMap.adjoint_antitone
      ((dense_minPreOp_domain hcoeff α).mono (minPreOp_le_minOp hcoeff α).1)
      (minOp_le_extOp hcoeff htail hflux α hl2 ω)
  obtain ⟨u₀, hu₀P, hu₀M⟩ := exists_maxOp_domain_with_asympCoeff hcoeff htail hflux α hl2 ω 1
  have hu₀_mem : (u₀ : L2HalfLine) ∈ (extOp hcoeff α hl2 x₀ ω).domain :=
    (mem_extOp_domain_iff hcoeff α hl2 x₀ ω u₀.1).mpr
      ⟨u₀.property, by rw [hu₀P, hu₀M, mul_one]⟩
  refine ⟨fun v hv ↦ ?_, fun {x y} hxy ↦ ?_⟩
  · have hv_max : v ∈ (maxOp p q α).domain := hadj_le_max.1 hv
    let v' : (maxOp p q α).domain := ⟨v, hv_max⟩
    have hadj_val : (extOp hcoeff α hl2 x₀ ω)† ⟨v, hv⟩ = (maxOp p q α) v' :=
      @hadj_le_max.2 ⟨v, hv⟩ v' rfl
    have hform := (LinearPMap.adjoint_isFormalAdjoint hdense)
      ⟨v, hv⟩ ⟨(u₀ : L2HalfLine), hu₀_mem⟩
    have hu₀_val : (extOp hcoeff α hl2 x₀ ω) ⟨(u₀ : L2HalfLine), hu₀_mem⟩ = (maxOp p q α) u₀ :=
      @hle_ext.2 ⟨(u₀ : L2HalfLine), hu₀_mem⟩ u₀ rfl
    rw [hadj_val, hu₀_val] at hform
    dsimp only at hform
    have hform_conj : ⟪(maxOp p q α) u₀, (v' : L2HalfLine)⟫_ℂ =
        ⟪(u₀ : L2HalfLine), (maxOp p q α) v'⟫_ℂ := by
      rw [← inner_conj_symm ((maxOp p q α) u₀) (v' : L2HalfLine),
        ← inner_conj_symm (u₀ : L2HalfLine) ((maxOp p q α) v'), hform]
    have hgreen := inner_maxOp_sub_inner_eq hcoeff htail hflux α hl2 u₀ v'
    rw [hform_conj, sub_self, hu₀P, hu₀M, map_one, one_mul] at hgreen
    have h2i_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hdiff0 : starRingEnd ℂ ω * asympCoeffPlus hcoeff α hl2 x₀ v' -
        asympCoeffMinus hcoeff α hl2 x₀ v' = 0 :=
      (mul_eq_zero.mp hgreen.symm).resolve_left h2i_ne
    have hstar_eq : starRingEnd ℂ ω * asympCoeffPlus hcoeff α hl2 x₀ v' =
        asympCoeffMinus hcoeff α hl2 x₀ v' := sub_eq_zero.mp hdiff0
    have hbc_v : asympCoeffPlus hcoeff α hl2 x₀ v' = ω * asympCoeffMinus hcoeff α hl2 x₀ v' := by
      calc asympCoeffPlus hcoeff α hl2 x₀ v'
          = (ω * starRingEnd ℂ ω) * asympCoeffPlus hcoeff α hl2 x₀ v' := by rw [hω_mul, one_mul]
        _ = ω * (starRingEnd ℂ ω * asympCoeffPlus hcoeff α hl2 x₀ v') := by ring
        _ = ω * asympCoeffMinus hcoeff α hl2 x₀ v' := by rw [hstar_eq]
    exact (mem_extOp_domain_iff hcoeff α hl2 x₀ ω v).mpr ⟨hv_max, hbc_v⟩
  · let y' : (maxOp p q α).domain := ⟨y.1, hle_ext.1 y.property⟩
    exact (@hadj_le_max.2 x y' hxy).trans (@hle_ext.2 y y' rfl).symm

/-- **Theorem `ABX` (converse, `\label{ABX}`, `\label{eq:ABX2}`)**: every self-adjoint extension
$H$ between $H_{\min}$ and $H_{\max}$ ($H_{\min} \le H = H^* \le H_{\max}$) coincides with
$H_\omega$ for some $\omega \in \mathbb{T}$ ($|\omega| = 1$). -/
theorem exists_eq_extOp_of_isSelfAdjoint {p q : ℝ → ℝ} {x₀ : ℝ}
    (hcoeff : SturmLiouville.IsRegularCoeff p q) (htail : IsSemiclassicalTailCoeff p q x₀)
    (hflux : HasVanishingAmpFlux p q x₀) (α : SturmLiouville.BoundaryParam)
    (hl2 : HasL2RegularPair p q α) {H : L2HalfLine →ₗ.[ℂ] L2HalfLine}
    (hmin : minOp hcoeff α ≤ H) (hSA : IsSelfAdjoint H) (hmax : H ≤ maxOp p q α) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ H = extOp hcoeff α hl2 x₀ ω := by
  have hSA' : H† = H := hSA
  have hdense_H : Dense (H.domain : Set L2HalfLine) :=
    (dense_minPreOp_domain hcoeff α).mono ((minPreOp_le_minOp hcoeff α).trans hmin).1
  have hsym : H.IsFormalAdjoint H := by
    have hadj_fa := LinearPMap.adjoint_isFormalAdjoint hdense_H
    rwa [hSA'] at hadj_fa
  have habs_eq : ∀ u v : H.domain,
      let u' : (maxOp p q α).domain := ⟨u.1, hmax.1 u.property⟩
      let v' : (maxOp p q α).domain := ⟨v.1, hmax.1 v.property⟩
      asympCoeffPlus hcoeff α hl2 x₀ u' * starRingEnd ℂ (asympCoeffPlus hcoeff α hl2 x₀ v') =
        asympCoeffMinus hcoeff α hl2 x₀ u' *
          starRingEnd ℂ (asympCoeffMinus hcoeff α hl2 x₀ v') := by
    intro u v u' v'
    have hgreen := inner_maxOp_sub_inner_eq hcoeff htail hflux α hl2 u' v'
    have hu_eq : H u = (maxOp p q α) u' := @hmax.2 u u' rfl
    have hv_eq : H v = (maxOp p q α) v' := @hmax.2 v v' rfl
    have hform := hsym u v
    rw [hu_eq, hv_eq] at hform
    rw [hform, sub_self] at hgreen
    have h2i_ne : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hconj0 := congrArg (starRingEnd ℂ)
      (sub_eq_zero.mp ((mul_eq_zero.mp hgreen.symm).resolve_left h2i_ne))
    simpa only [map_mul, starRingEnd_self_apply] using hconj0
  have hex_v0 : ∃ v₀ : H.domain,
      asympCoeffMinus hcoeff α hl2 x₀ ⟨v₀.1, hmax.1 v₀.property⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hle_min : H ≤ minOp hcoeff α := by
      refine ⟨fun u hu ↦ ?_, fun {x y} hxy ↦ ?_⟩
      · have hM0 := hall ⟨u, hu⟩
        have hself := habs_eq ⟨u, hu⟩ ⟨u, hu⟩
        dsimp only at hself
        rw [hM0, map_zero, mul_zero, mul_eq_zero, map_eq_zero] at hself
        have hP0 : asympCoeffPlus hcoeff α hl2 x₀ ⟨u, hmax.1 hu⟩ = 0 := by
          rcases hself with h | h <;> exact h
        exact (mem_minOp_domain_iff_asympCoeff_eq_zero hcoeff htail hflux α hl2
          ⟨u, hmax.1 hu⟩).mpr ⟨hP0, hM0⟩
      · let x' : (maxOp p q α).domain := ⟨x.1, hmax.1 x.property⟩
        exact (@hmax.2 x x' rfl).trans (@(minOp_le_maxOp hcoeff α).2 y x' hxy.symm).symm
    have hmin_eq : minOp hcoeff α = H := le_antisymm hmin hle_min
    have hmax_eq_min : maxOp p q α = minOp hcoeff α := by
      rw [← maxOp_eq_adjoint_minOp hcoeff α, hmin_eq, hSA']
    obtain ⟨u₁, hu₁P, hu₁M⟩ := exists_maxOp_domain_with_asympCoeff hcoeff htail hflux α hl2 1 0
    have hu₁_min : (u₁ : L2HalfLine) ∈ (minOp hcoeff α).domain := by
      rw [← hmax_eq_min]; exact u₁.property
    have hP0 := ((mem_minOp_domain_iff_asympCoeff_eq_zero hcoeff htail hflux α hl2 u₁).mp
      hu₁_min).1
    rw [hu₁P] at hP0
    exact one_ne_zero hP0
  obtain ⟨v₀, hv₀M⟩ := hex_v0
  let v₀' : (maxOp p q α).domain := ⟨v₀.1, hmax.1 v₀.property⟩
  let ω : ℂ := asympCoeffPlus hcoeff α hl2 x₀ v₀' / asympCoeffMinus hcoeff α hl2 x₀ v₀'
  have hω_norm : ‖ω‖ = 1 := by
    have hself := habs_eq v₀ v₀
    dsimp only at hself
    have hnorm_sq : ‖asympCoeffPlus hcoeff α hl2 x₀ v₀'‖ ^ 2 =
        ‖asympCoeffMinus hcoeff α hl2 x₀ v₀'‖ ^ 2 := by
      have hre := congrArg Complex.re hself
      rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_re] at hre
      exact hre
    rw [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at hnorm_sq
    dsimp only [ω]
    rw [norm_div, hnorm_sq, div_self (norm_ne_zero_iff.mpr hv₀M)]
  have hω_mul : ω * starRingEnd ℂ ω = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hω_norm, one_pow, Complex.ofReal_one]
  have hle_ext := extOp_le_maxOp hcoeff α hl2 x₀ ω
  have hH_le_ext : H ≤ extOp hcoeff α hl2 x₀ ω := by
    refine ⟨fun u hu ↦ ?_, fun {x y} hxy ↦ ?_⟩
    · rw [mem_extOp_domain_iff]
      refine ⟨hmax.1 hu, ?_⟩
      let u' : (maxOp p q α).domain := ⟨u, hmax.1 hu⟩
      have hcross' := habs_eq v₀ ⟨u, hu⟩
      dsimp only at hcross'
      have hv₀_bc : asympCoeffPlus hcoeff α hl2 x₀ v₀' =
          ω * asympCoeffMinus hcoeff α hl2 x₀ v₀' :=
        (div_mul_cancel₀ _ hv₀M).symm
      change asympCoeffPlus hcoeff α hl2 x₀ v₀' *
          starRingEnd ℂ (asympCoeffPlus hcoeff α hl2 x₀ u') =
        asympCoeffMinus hcoeff α hl2 x₀ v₀' *
          starRingEnd ℂ (asympCoeffMinus hcoeff α hl2 x₀ u') at hcross'
      rw [hv₀_bc] at hcross'
      have hcross_conj := congrArg (starRingEnd ℂ) hcross'
      simp only [map_mul, starRingEnd_self_apply] at hcross_conj
      have hcancel : starRingEnd ℂ (asympCoeffMinus hcoeff α hl2 x₀ v₀') *
          (starRingEnd ℂ ω * asympCoeffPlus hcoeff α hl2 x₀ u') =
          starRingEnd ℂ (asympCoeffMinus hcoeff α hl2 x₀ v₀') *
            asympCoeffMinus hcoeff α hl2 x₀ u' := by
        linear_combination hcross_conj
      have hstar_eq : starRingEnd ℂ ω * asympCoeffPlus hcoeff α hl2 x₀ u' =
          asympCoeffMinus hcoeff α hl2 x₀ u' :=
        mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hv₀M) hcancel
      calc asympCoeffPlus hcoeff α hl2 x₀ u'
          = (ω * starRingEnd ℂ ω) * asympCoeffPlus hcoeff α hl2 x₀ u' := by rw [hω_mul, one_mul]
        _ = ω * (starRingEnd ℂ ω * asympCoeffPlus hcoeff α hl2 x₀ u') := by ring
        _ = ω * asympCoeffMinus hcoeff α hl2 x₀ u' := by rw [hstar_eq]
    · let y' : (maxOp p q α).domain := ⟨y.1, hle_ext.1 y.property⟩
      exact (@hmax.2 x y' hxy).trans (@hle_ext.2 y y' rfl).symm
  exact ⟨ω, hω_norm, hSA.eq_of_le (isSelfAdjoint_extOp hcoeff htail hflux α hl2 hω_norm) hH_le_ext⟩

end

end

end Papers.arxiv_2106_04196
