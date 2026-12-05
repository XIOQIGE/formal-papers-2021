module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. I. Suleimanov, A. M. Shavlukov,
   "Integrable Abel equation and asymptotics of symmetry solutions of Korteweg-de Vries
   equation", arXiv:2109.06512 (v1), https://arxiv.org/abs/2109.06512, DOI:
   https://doi.org/10.13108/2021-13-2-99. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06512.RealityAndSolutions
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Wronskian

/-!
# Kudashev ODE Implicit Function Theorem & Table 1 Trajectory Witness (`arXiv:2109.06512`)

This module completes the local solution theory and non-vacuity verification for Section 2 of
B. I. Suleimanov and A. M. Shavlukov, *"Integrable Abel equation and asymptotics of symmetry
solutions of Korteweg-de Vries equation"* (`arXiv:2109.06512v1`).

## Main declarations

* `exists_isKudashevODESol_of_realFirstIntegral`: real Implicit Function Theorem showing that
  near any `(R₀, z₀) ∈ abDomainℝ` where `partialZCoeffPoly`, `kudashevNum`, and `kudashevDen`
  are nonzero, the real rotated first-integral level sets `suleimanovRealFirstIntegral σ R z = c`
  locally determine a 1-parameter family `R(z; c)` of smooth solutions of Kudashev's ODE Eq. (2.5)
  with `R(z₀; c₀) = R₀`.
* `coeffC1_one_zero_eq`, `coeffC1_one_zero_norm_lt_half`, `coeffC1_one_zero_im_pos`: exact
  evaluation of the hypergeometric argument `c₁` at the Table 1 initial datum `(R₀, z₀) = (1, 0)`
  (`z(1) = 0`), giving `c₁ = 16 / 143 + (12 * √30 / 143) * I` with `‖c₁‖ < 1 / 2` and
  `0 < c₁.im`.
* `one_zero_mem_abDomainℝ`, `one_zero_mem_abDomainℂ`, `partialZCoeffPoly_one_zero_ne_zero`:
  rigorous proof via hypergeometric tail estimates that `(1, 0)` lies in the nondegenerate
  analytic domain and satisfies the Implicit Function Theorem transversality hypotheses.
* `exists_isAbelODESol_through_one_zero`, `exists_isKudashevODESol_through_zero_one`: concrete
  1-parameter families of real solutions of Abel's equation Eq. (2.6) passing through `z(1) = 0` and
  of Kudashev's ODE Eq. (2.5) passing through `R(0) = 1`.

## Source correspondence

* `main.tex` (Section 2, Table 1, `arXiv:2109.06512v1`):
  - Local general solution `R(z; c)` of Kudashev's ODE Eq. (2.5):
    `exists_isKudashevODESol_of_realFirstIntegral`.
  - Trajectory branch through `z(1) = 0` (Table 1): `exists_isAbelODESol_through_one_zero`,
    `exists_isKudashevODESol_through_zero_one`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2109_06512

open scoped Topology

/-! ### 1. Real Implicit Function Theorem for Kudashev's ODE Eq. (2.5) -/

private lemma exists_isKudashevODESol_of_realFirstIntegral_signed {R₀ z₀ : ℝ} {σ : ℝ}
    {D₀ : Set (ℝ × ℝ)} (hp : (R₀, z₀) ∈ abDomainℝ) (hD₀ : IsOpen D₀) (hpD₀ : (R₀, z₀) ∈ D₀)
    (hsign : ∀ p : ℝ × ℝ, p ∈ abDomainℝ ∩ D₀ →
      suleimanovFirstIntegral (p.1 : ℂ) (p.2 : ℂ) =
        Complex.exp ((σ : ℂ) * Complex.I * Real.pi / 3) *
          (suleimanovRealFirstIntegral σ p.1 p.2 : ℂ))
    (hnondeg : partialZCoeffPoly (R₀ : ℂ) (z₀ : ℂ)
      (Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt (R₀ : ℂ)) ≠ 0)
    (hDen₀ : kudashevDen R₀ z₀ ≠ 0) :
    ∃ (V W : Set ℝ) (R : ℝ → ℝ → ℝ),
      IsOpen V ∧ z₀ ∈ V ∧ IsOpen W ∧ suleimanovRealFirstIntegral σ R₀ z₀ ∈ W ∧
      R (suleimanovRealFirstIntegral σ R₀ z₀) z₀ = R₀ ∧
      ∀ c ∈ W, (∀ z ∈ V, (R c z, z) ∈ abDomainℝ) ∧
        (∀ z ∈ V, suleimanovRealFirstIntegral σ (R c z) z = c) ∧
        IsKudashevODESol (R c) V := by
  let rot : ℂ := Complex.exp (-(σ : ℂ) * Complex.I * Real.pi / 3)
  let Iℝ : ℝ × ℝ → ℝ := Function.uncurry (suleimanovRealFirstIntegral σ)
  let D : Set ((ℝ × ℝ) × ℝ) := {q | (q.2, q.1.1) ∈ abDomainℝ ∩ D₀}
  have hD : IsOpen D :=
    (isOpen_abDomainℝ.inter hD₀).preimage
      (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
  have hIℝ_cd : ContDiffOn ℝ 1 Iℝ abDomainℝ := by
    intro p hp'
    have hpC := ofReal_mem_abDomainℂ_of_mem_abDomainℝ hp'
    have hana := analyticAt_suleimanovFirstIntegral_uncurry hpC
    have hanaR : AnalyticAt ℝ (Function.uncurry suleimanovFirstIntegral) ((p.1 : ℂ), (p.2 : ℂ)) :=
      hana.restrictScalars
    have hcdC : ContDiffAt ℝ 1 (Function.uncurry suleimanovFirstIntegral)
        ((p.1 : ℂ), (p.2 : ℂ)) :=
      hanaR.contDiffAt (n := 1)
    have hemb : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦ ((q.1 : ℂ), (q.2 : ℂ))) p :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).prodMk
        (Complex.ofRealCLM.contDiff.comp contDiff_snd) |>.contDiffAt
    have hcomp : ContDiffAt ℝ 1 (fun q : ℝ × ℝ ↦
        rot * (Function.uncurry suleimanovFirstIntegral ∘
          fun q : ℝ × ℝ ↦ ((q.1 : ℂ), (q.2 : ℂ))) q) p :=
      contDiffAt_const.mul (hcdC.comp p hemb)
    exact (Complex.reCLM.contDiff.contDiffAt.comp p hcomp).contDiffWithinAt
  let H : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ Iℝ (q.2, q.1.1) - q.1.2
  have hH : ContDiffOn ℝ 1 H D :=
    ((hIℝ_cd.mono Set.inter_subset_left).comp (contDiff_snd.prodMk contDiff_fst.fst).contDiffOn
      (fun _ hq ↦ hq)).sub contDiff_fst.snd.contDiffOn
  set c₀ : ℝ := suleimanovRealFirstIntegral σ R₀ z₀
  have hmem₀ : ((z₀, c₀), R₀) ∈ D := ⟨hp, hpD₀⟩
  have hH0 : H ((z₀, c₀), R₀) = 0 := sub_self c₀
  have hpC₀ := ofReal_mem_abDomainℂ_of_mem_abDomainℝ hp
  have hdzC_ne : deriv (fun w : ℂ ↦ suleimanovFirstIntegral (R₀ : ℂ) w) (z₀ : ℂ) ≠ 0 :=
    (deriv_snd_suleimanovFirstIntegral_ne_zero_iff hpC₀).mpr hnondeg
  have hpde₀ := suleimanovFirstIntegral_pde_of_mem_abDomainℂ hpC₀
  have habelC₀ : abelRHS (R₀ : ℂ) (z₀ : ℂ) ≠ 0 := by
    rw [← kudashevDen_eq_abelRHS]
    have hcast : ((kudashevDen R₀ z₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hDen₀
    simpa [kudashevDen_def] using hcast
  have hdRC_ne : deriv (fun r : ℂ ↦ suleimanovFirstIntegral r (z₀ : ℂ)) (R₀ : ℂ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add] at hpde₀
    exact mul_ne_zero habelC₀ hdzC_ne hpde₀
  have hdR_rel :
      deriv (fun r : ℝ ↦ suleimanovRealFirstIntegral σ r z₀) R₀ =
        (rot * deriv (fun r : ℂ ↦ suleimanovFirstIntegral r (z₀ : ℂ)) (R₀ : ℂ)).re := by
    have hd1 : HasDerivAt (fun r : ℝ ↦ suleimanovFirstIntegral (r : ℂ) (z₀ : ℂ))
        (deriv (fun r : ℂ ↦ suleimanovFirstIntegral r (z₀ : ℂ)) (R₀ : ℂ)) R₀ := by
      simpa [Function.comp_def] using
        ((analyticAt_suleimanovFirstIntegral_fst hpC₀).differentiableAt.hasDerivAt).comp_of_eq
          R₀ Complex.ofRealCLM.hasDerivAt rfl
    have hd2 : HasDerivAt (fun r : ℝ ↦ suleimanovRealFirstIntegral σ r z₀)
        (Complex.reCLM (rot * deriv (fun r : ℂ ↦ suleimanovFirstIntegral r (z₀ : ℂ)) (R₀ : ℂ)))
        R₀ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt R₀ (hd1.const_mul rot)
    simpa [Complex.reCLM_apply] using hd2.deriv
  have hdR_im_zero :
      (rot * deriv (fun r : ℂ ↦ suleimanovFirstIntegral r (z₀ : ℂ)) (R₀ : ℂ)).im = 0 := by
    have hev_dom : ∀ᶠ r : ℝ in 𝓝 R₀, (r, z₀) ∈ abDomainℝ ∩ D₀ :=
      (continuousAt_id.prodMk continuousAt_const)
        ((isOpen_abDomainℝ.inter hD₀).mem_nhds ⟨hp, hpD₀⟩)
    have hd1 : HasDerivAt (fun r : ℝ ↦ rot * suleimanovFirstIntegral (r : ℂ) (z₀ : ℂ))
        (rot * deriv (fun r : ℂ ↦ suleimanovFirstIntegral r (z₀ : ℂ)) (R₀ : ℂ)) R₀ := by
      have h0 : HasDerivAt (fun r : ℝ ↦ suleimanovFirstIntegral (r : ℂ) (z₀ : ℂ))
          (deriv (fun r : ℂ ↦ suleimanovFirstIntegral r (z₀ : ℂ)) (R₀ : ℂ)) R₀ := by
        simpa [Function.comp_def] using
          ((analyticAt_suleimanovFirstIntegral_fst hpC₀).differentiableAt.hasDerivAt).comp_of_eq
            R₀ Complex.ofRealCLM.hasDerivAt rfl
      exact h0.const_mul rot
    have hev_real : (fun r : ℝ ↦ rot * suleimanovFirstIntegral (r : ℂ) (z₀ : ℂ)) =ᶠ[𝓝 R₀]
        fun r : ℝ ↦ (suleimanovRealFirstIntegral σ r z₀ : ℂ) := by
      filter_upwards [hev_dom] with r hr
      rw [hsign (r, z₀) hr]
      dsimp only [rot]
      rw [← mul_assoc, ← Complex.exp_add,
        show -(σ : ℂ) * Complex.I * Real.pi / 3 + (σ : ℂ) * Complex.I * Real.pi / 3 = 0 by ring,
        Complex.exp_zero, one_mul]
    have hd_im : HasDerivAt (fun r : ℝ ↦ (rot * suleimanovFirstIntegral (r : ℂ) (z₀ : ℂ)).im)
        (rot * deriv (fun r : ℂ ↦ suleimanovFirstIntegral r (z₀ : ℂ)) (R₀ : ℂ)).im R₀ :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt R₀ hd1
    have hev_im : (fun r : ℝ ↦ (rot * suleimanovFirstIntegral (r : ℂ) (z₀ : ℂ)).im) =ᶠ[𝓝 R₀] 0 := by
      filter_upwards [hev_real] with r hr
      simp [hr]
    exact (hd_im.congr_of_eventuallyEq hev_im.symm).unique (hasDerivAt_const R₀ (0 : ℝ))
  set dR : ℝ := deriv (fun r : ℝ ↦ suleimanovRealFirstIntegral σ r z₀) R₀
  have hdR : dR ≠ 0 := by
    intro h0
    apply hdRC_ne
    have hprod0 : rot * deriv (fun r : ℂ ↦ suleimanovFirstIntegral r (z₀ : ℂ)) (R₀ : ℂ) = 0 := by
      apply Complex.ext
      · rw [← hdR_rel]; exact h0
      · exact hdR_im_zero
    exact (mul_eq_zero.mp hprod0).resolve_left (Complex.exp_ne_zero _)
  have hdH : HasFDerivAt (fun r : ℝ ↦ H ((z₀, c₀), r)) (dR • ContinuousLinearMap.id ℝ ℝ) R₀ := by
    have hd0 : HasDerivAt (fun r : ℝ ↦ Iℝ (r, z₀)) dR R₀ :=
      (((hIℝ_cd.contDiffAt (isOpen_abDomainℝ.mem_nhds hp)).comp (g := Iℝ) R₀
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero).hasDerivAt
    have hd1 : HasDerivAt (fun r : ℝ ↦ suleimanovRealFirstIntegral σ r z₀ - c₀) dR R₀ :=
      hd0.sub_const c₀
    rw [show dR • ContinuousLinearMap.id ℝ ℝ = (1 : ℝ →L[ℝ] ℝ).smulRight dR from
      ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm]]
    exact hd1.hasFDerivAt
  have hslice := ((hH.contDiffAt (hD.mem_nhds hmem₀)).differentiableAt
    one_ne_zero).hasFDerivAt.comp R₀ (hasFDerivAt_prodMk_right (z₀, c₀) R₀) |>.unique hdH
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun v ↦ dR * v, map_add' := mul_add dR,
      map_smul' := fun a b ↦ by simp [mul_left_comm], invFun := fun v ↦ dR⁻¹ * v,
      left_inv := fun v ↦ by simp [hdR], right_inv := fun v ↦ by simp [hdR],
      continuous_toFun := continuous_const_mul dR, continuous_invFun := continuous_const_mul dR⁻¹ }
  have hi : (fderiv ℝ H ((z₀, c₀), R₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible :=
    ⟨e, by rw [hslice]; exact ContinuousLinearMap.ext fun v ↦ by simp [e, smul_eq_mul]⟩
  obtain ⟨W₀, hW₀, hmemW₀, hψ⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hH hD hmem₀ one_ne_zero hi
  let hAt := hH.contDiffAt (hD.mem_nhds hmem₀)
  let ψ : ℝ × ℝ → ℝ := hAt.implicitFunction one_ne_zero hi
  have hψ_self : ψ (z₀, c₀) = R₀ := hAt.implicitFunction_apply_self one_ne_zero hi
  have hψ_cont : ContinuousAt ψ (z₀, c₀) := (hψ.contDiffAt (hW₀.mem_nhds hmemW₀)).continuousAt
  have hψ_dom_ev : ∀ᶠ q in 𝓝 (z₀, c₀), (ψ q, q.1) ∈ abDomainℝ ∩ D₀ :=
    (hψ_cont.prodMk continuousAt_fst)
      ((isOpen_abDomainℝ.inter hD₀).mem_nhds (by simpa [hψ_self] using ⟨hp, hpD₀⟩))
  have hψ_imp : ∀ᶠ q in 𝓝 (z₀, c₀), suleimanovRealFirstIntegral σ (ψ q) q.1 = q.2 := by
    filter_upwards [hAt.eventually_apply_implicitFunction one_ne_zero hi] with q hq
    exact sub_eq_zero.mp (hq.trans hH0)
  have hden_ev : ∀ᶠ q in 𝓝 (z₀, c₀), kudashevDen (ψ q) q.1 ≠ 0 := by
    have hcont : ContinuousAt (fun q : ℝ × ℝ ↦ kudashevDen (ψ q) q.1) (z₀, c₀) := by
      have hfst : ContinuousAt (fun q : ℝ × ℝ ↦ q.1) (z₀, c₀) := continuousAt_fst
      simp only [kudashevDen_def]
      fun_prop
    exact hcont.eventually_ne (by simpa [hψ_self] using hDen₀)
  have hnondeg_ev : ∀ᶠ q in 𝓝 (z₀, c₀),
      partialZCoeffPoly (ψ q : ℂ) (q.1 : ℂ)
        (Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt (ψ q : ℂ)) ≠ 0 := by
    have hcont : ContinuousAt (fun q : ℝ × ℝ ↦
        partialZCoeffPoly (ψ q : ℂ) (q.1 : ℂ)
          (Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt (ψ q : ℂ))) (z₀, c₀) := by
      have hpR₀ : 3 * (ψ (z₀, c₀) : ℂ) ^ 4 - (ψ (z₀, c₀) : ℂ) ^ 2 ∈ Complex.slitPlane := by
        simpa [hψ_self] using hpC₀.1
      have hs_cont : ContinuousAt (fun q : ℝ × ℝ ↦ branchSqrt (ψ q : ℂ)) (z₀, c₀) :=
        ContinuousAt.comp (g := branchSqrt) (f := fun q : ℝ × ℝ ↦ (ψ q : ℂ))
          ((analyticAt_branchSqrt_of_mem_slitPlane hpR₀).continuousAt)
          (Complex.continuous_ofReal.continuousAt.comp hψ_cont)
      have hfst : ContinuousAt (fun q : ℝ × ℝ ↦ (ψ q : ℂ)) (z₀, c₀) :=
        Complex.continuous_ofReal.continuousAt.comp hψ_cont
      have hsnd : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 : ℂ)) (z₀, c₀) :=
        Complex.continuous_ofReal.continuousAt.comp continuousAt_fst
      simp only [partialZCoeffPoly_def, coreCDenT_def, coreCNumT_def, coreA0T_def, coreB0_def]
      fun_prop
    exact hcont.eventually_ne (by simpa [hψ_self] using hnondeg)
  obtain ⟨W₁, hW₁_sub, hW₁_open, hW₁_mem⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hW₀.mem_nhds hmemW₀)
      (Filter.inter_mem hψ_dom_ev
        (Filter.inter_mem hψ_imp (Filter.inter_mem hden_ev hnondeg_ev))))
  obtain ⟨V, W, hV, hW, hzV, hcW, hVW⟩ := isOpen_prod_iff.mp hW₁_open z₀ c₀ hW₁_mem
  refine ⟨V, W, fun c' z ↦ ψ (z, c'), hV, hzV, hW, hcW, hψ_self, fun c' hc' ↦ ?_⟩
  have hdomC0 : ∀ z ∈ V, (ψ (z, c'), z) ∈ abDomainℝ ∩ D₀ := fun z hz ↦
    (hW₁_sub (hVW (Set.mk_mem_prod hz hc'))).2.1
  have hdomC : ∀ z ∈ V, (ψ (z, c'), z) ∈ abDomainℝ := fun z hz ↦ (hdomC0 z hz).1
  have himpC : ∀ z ∈ V, suleimanovRealFirstIntegral σ (ψ (z, c')) z = c' := fun z hz ↦
    (hW₁_sub (hVW (Set.mk_mem_prod hz hc'))).2.2.1
  rw [IsKudashevODESol_def]
  refine ⟨hdomC, himpC, hV, fun z hz ↦ ?_⟩
  have hzc : (z, c') ∈ W₁ := hVW (Set.mk_mem_prod hz hc')
  have hden_ne : kudashevDen (ψ (z, c')) z ≠ 0 := (hW₁_sub hzc).2.2.2.1
  have hψ_diff_slice : DifferentiableAt ℝ (fun z' ↦ ψ (z', c')) z :=
    ((hψ.contDiffAt (hW₀.mem_nhds (hW₁_sub hzc).1)).differentiableAt one_ne_zero).comp z
      (differentiableAt_id.prodMk (differentiableAt_const c'))
  have hpC := ofReal_mem_abDomainℂ_of_mem_abDomainℝ (hdomC z hz)
  have hp_ana := analyticAt_suleimanovFirstIntegral_uncurry hpC
  have hp_fderivC := hp_ana.differentiableAt.hasFDerivAt
  have hp_fderivR := hp_fderivC.restrictScalars ℝ
  set L := fderiv ℂ (fun q : ℂ × ℂ ↦ suleimanovFirstIntegral q.1 q.2) ((ψ (z, c') : ℂ), (z : ℂ))
  have hR_line : HasDerivAt (fun r : ℂ ↦ (r, (z : ℂ))) ((1 : ℂ), (0 : ℂ)) (ψ (z, c') : ℂ) :=
    (hasDerivAt_id (ψ (z, c') : ℂ)).prodMk (hasDerivAt_const (ψ (z, c') : ℂ) (z : ℂ))
  have hz_line : HasDerivAt (fun w : ℂ ↦ ((ψ (z, c') : ℂ), w)) ((0 : ℂ), (1 : ℂ)) (z : ℂ) :=
    (hasDerivAt_const (z : ℂ) (ψ (z, c') : ℂ)).prodMk (hasDerivAt_id (z : ℂ))
  have hR_deriv :
      deriv (fun r : ℂ ↦ suleimanovFirstIntegral r (z : ℂ)) (ψ (z, c') : ℂ) = L (1, 0) := by
    simpa [L, Function.comp_def] using (hp_fderivC.comp_hasDerivAt (ψ (z, c') : ℂ) hR_line).deriv
  have hz_deriv :
      deriv (fun w : ℂ ↦ suleimanovFirstIntegral (ψ (z, c') : ℂ) w) (z : ℂ) = L (0, 1) := by
    simpa [L, Function.comp_def] using (hp_fderivC.comp_hasDerivAt (z : ℂ) hz_line).deriv
  have hψ_hasd : HasDerivAt (fun z' : ℝ ↦ ψ (z', c')) (deriv (fun z' ↦ ψ (z', c')) z) z :=
    hψ_diff_slice.hasDerivAt
  have hcurve : HasDerivAt (fun z' : ℝ ↦ ((ψ (z', c') : ℂ), (z' : ℂ)))
      (((deriv (fun z' ↦ ψ (z', c')) z : ℝ) : ℂ), (1 : ℂ)) z :=
    hψ_hasd.ofReal_comp.prodMk Complex.ofRealCLM.hasDerivAt
  have hcomp := hp_fderivR.comp_hasDerivAt z hcurve
  have hev_const : (fun z' : ℝ ↦ suleimanovFirstIntegral (ψ (z', c') : ℂ) (z' : ℂ)) =ᶠ[𝓝 z]
      fun _ ↦ Complex.exp ((σ : ℂ) * Complex.I * Real.pi / 3) * (c' : ℂ) := by
    filter_upwards [hV.mem_nhds hz] with z' hz'
    rw [hsign (ψ (z', c'), z') (hdomC0 z' hz'), himpC z' hz']
  have hderiv_zero : L (((deriv (fun z' ↦ ψ (z', c')) z : ℝ) : ℂ), (1 : ℂ)) = 0 := by
    simpa [L, Function.comp_def] using
      (hcomp.congr_of_eventuallyEq hev_const.symm).unique (hasDerivAt_const z _)
  have hvec : (((deriv (fun z' ↦ ψ (z', c')) z : ℝ) : ℂ), (1 : ℂ)) =
      ((deriv (fun z' ↦ ψ (z', c')) z : ℝ) : ℂ) • ((1 : ℂ), (0 : ℂ)) +
        (1 : ℂ) • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul,
    ← hR_deriv, ← hz_deriv] at hderiv_zero
  have hpde := suleimanovFirstIntegral_pde_of_mem_abDomainℂ hpC
  have hdz_ne : deriv (fun w : ℂ ↦ suleimanovFirstIntegral (ψ (z, c') : ℂ) w) (z : ℂ) ≠ 0 :=
    (deriv_snd_suleimanovFirstIntegral_ne_zero_iff hpC).mpr (hW₁_sub hzc).2.2.2.2
  have habel_ne : abelRHS (ψ (z, c') : ℂ) (z : ℂ) ≠ 0 := by
    rw [← kudashevDen_eq_abelRHS]
    have hcast : ((kudashevDen (ψ (z, c')) z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_ne
    simpa [kudashevDen_def] using hcast
  have hdR_ne : deriv (fun r : ℂ ↦ suleimanovFirstIntegral r (z : ℂ)) (ψ (z, c') : ℂ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add] at hpde
    exact mul_ne_zero habel_ne hdz_ne hpde
  have hprod : deriv (fun r : ℂ ↦ suleimanovFirstIntegral r (z : ℂ)) (ψ (z, c') : ℂ) *
      (abelRHS (ψ (z, c') : ℂ) (z : ℂ) * ((deriv (fun z' ↦ ψ (z', c')) z : ℝ) : ℂ) -
        kudashevNum (ψ (z, c') : ℂ) (z : ℂ)) = 0 := by
    linear_combination abelRHS (ψ (z, c') : ℂ) (z : ℂ) * hderiv_zero - hpde
  have hkudC : abelRHS (ψ (z, c') : ℂ) (z : ℂ) * ((deriv (fun z' ↦ ψ (z', c')) z : ℝ) : ℂ) =
      kudashevNum (ψ (z, c') : ℂ) (z : ℂ) :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hdR_ne)
  rw [← kudashevDen_eq_abelRHS] at hkudC
  have hkudR : kudashevDen (ψ (z, c')) z * deriv (fun z' ↦ ψ (z', c')) z =
      kudashevNum (ψ (z, c')) z :=
    Complex.ofReal_injective (by simpa [kudashevDen_def, kudashevNum_def] using hkudC)
  rw [mul_comm] at hkudR
  have hderiv_eq : deriv (fun z' ↦ ψ (z', c')) z =
      kudashevNum (ψ (z, c')) z / kudashevDen (ψ (z, c')) z :=
    eq_div_of_mul_eq hden_ne hkudR
  dsimp only
  exact ⟨hderiv_eq ▸ hψ_hasd, hden_ne⟩

private def abDomainℝImNeg : Set (ℝ × ℝ) :=
  abDomainℝ ∩ {p | (coeffC1 (p.1 : ℂ) (p.2 : ℂ) (branchSqrt (p.1 : ℂ))).im < 0}

private def abDomainℝImPos : Set (ℝ × ℝ) :=
  abDomainℝ ∩ {p | 0 < (coeffC1 (p.1 : ℂ) (p.2 : ℂ) (branchSqrt (p.1 : ℂ))).im}

private lemma isOpen_abDomainℝImNeg : IsOpen abDomainℝImNeg := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hp', hp_im⟩
  exact Filter.inter_mem (isOpen_abDomainℝ.mem_nhds hp')
    ((continuousAt_coeffC1_im_of_mem_abDomainℝ hp').eventually_lt continuousAt_const hp_im)

private lemma isOpen_abDomainℝImPos : IsOpen abDomainℝImPos := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hp', hp_im⟩
  exact Filter.inter_mem (isOpen_abDomainℝ.mem_nhds hp')
    (continuousAt_const.eventually_lt (continuousAt_coeffC1_im_of_mem_abDomainℝ hp') hp_im)

/-- **Real Implicit Function Theorem for Kudashev's ODE Eq. (2.5)**: near any `(R₀, z₀) ∈ abDomainℝ`
where `partialZCoeffPoly (R₀ : ℂ) (z₀ : ℂ) (i √15 branchSqrt R₀) ≠ 0` and `kudashevDen R₀ z₀ ≠ 0`,
there is a sign `σ ∈ {1, -1}` such that the real rotated first-integral level sets
`suleimanovRealFirstIntegral σ R z = c` locally determine a 1-parameter family `R(z; c)` of
smooth solutions of Eq. (2.5) with `R(z₀; c₀) = R₀`. -/
theorem exists_isKudashevODESol_of_realFirstIntegral {R₀ z₀ : ℝ} (hp : (R₀, z₀) ∈ abDomainℝ)
    (hnondeg : partialZCoeffPoly (R₀ : ℂ) (z₀ : ℂ)
      (Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt (R₀ : ℂ)) ≠ 0)
    (hDen₀ : kudashevDen R₀ z₀ ≠ 0) :
    ∃ (σ : ℝ) (V W : Set ℝ) (R : ℝ → ℝ → ℝ),
      (σ = 1 ∨ σ = -1) ∧ IsOpen V ∧ z₀ ∈ V ∧ IsOpen W ∧
      suleimanovRealFirstIntegral σ R₀ z₀ ∈ W ∧
      R (suleimanovRealFirstIntegral σ R₀ z₀) z₀ = R₀ ∧
      ∀ c ∈ W, (∀ z ∈ V, (R c z, z) ∈ abDomainℝ) ∧
        (∀ z ∈ V, suleimanovRealFirstIntegral σ (R c z) z = c) ∧
        IsKudashevODESol (R c) V := by
  have him_ne := coeffC1_im_ne_zero_of_mem_abDomainℝ hp
  rcases lt_or_gt_of_ne him_ne with him_neg | him_pos
  · obtain ⟨V, W, R, hV, hzV, hW, hcW, hR0, hsol⟩ :=
      exists_isKudashevODESol_of_realFirstIntegral_signed (σ := -1) (D₀ := abDomainℝImNeg) hp
        isOpen_abDomainℝImNeg ⟨hp, him_neg⟩
        (fun p hp' ↦ by
          convert suleimanovFirstIntegral_eq_cexp_mul_real_of_im_neg hp'.1 hp'.2.2 using 2
          simp) hnondeg hDen₀
    exact ⟨-1, V, W, R, Or.inr rfl, hV, hzV, hW, hcW, hR0, hsol⟩
  · obtain ⟨V, W, R, hV, hzV, hW, hcW, hR0, hsol⟩ :=
      exists_isKudashevODESol_of_realFirstIntegral_signed (σ := 1) (D₀ := abDomainℝImPos) hp
        isOpen_abDomainℝImPos ⟨hp, him_pos⟩
        (fun p hp' ↦ by
          convert suleimanovFirstIntegral_eq_cexp_mul_real_of_im_pos hp'.1 hp'.2.2 using 2
          simp) hnondeg hDen₀
    exact ⟨1, V, W, R, Or.inl rfl, hV, hzV, hW, hcW, hR0, hsol⟩

/-! ### 2. Concrete Table 1 Trajectory Witness at `(R₀, z₀) = (1, 0)` -/

private lemma one_third_lt_one_sq : (1 / 3 : ℝ) < (1 : ℝ) ^ 2 := by norm_num

private lemma branchSqrt_one_eq : branchSqrt (1 : ℂ) = (Real.sqrt 2 : ℂ) := by
  have h1 : ((1 : ℝ) : ℂ) = (1 : ℂ) := Complex.ofReal_one
  have h := branchSqrt_ofReal_eq one_third_lt_one_sq
  rw [h1] at h
  convert h using 2
  norm_num

private lemma sqrt15_mul_sqrt2_eq_sqrt30 :
    (Real.sqrt 15 : ℂ) * (Real.sqrt 2 : ℂ) = (Real.sqrt 30 : ℂ) := by
  have h : Real.sqrt 15 * Real.sqrt 2 = Real.sqrt 30 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  exact_mod_cast h

private lemma coreCNum_one_eq :
    coreCNum (1 : ℂ) (branchSqrt (1 : ℂ)) = (8 * Real.sqrt 30 : ℂ) * Complex.I := by
  rw [coreCNum_def, branchSqrt_one_eq]
  have h1 : 4 * (3 * (1 : ℂ) ^ 2 - 1) * (Complex.I * (Real.sqrt 15 : ℂ) * (Real.sqrt 2 : ℂ)) =
      8 * ((Real.sqrt 15 : ℂ) * (Real.sqrt 2 : ℂ)) * Complex.I := by ring
  rw [h1, sqrt15_mul_sqrt2_eq_sqrt30]

private lemma coreCDen_one_zero_eq :
    coreCDen (1 : ℂ) (0 : ℂ) (branchSqrt (1 : ℂ)) =
      (90 : ℂ) + (4 * Real.sqrt 30 : ℂ) * Complex.I := by
  rw [coreCDen_def, coeffB1_def, branchSqrt_one_eq]
  have h1 : 2 * Complex.I * (Real.sqrt 15 : ℂ) * (Real.sqrt 2 : ℂ) * (3 * (1 : ℂ) ^ 2 - 1) +
      126 * (1 : ℂ) ^ 4 + 9 * (0 : ℂ) * (1 : ℂ) - 36 * (1 : ℂ) ^ 2 =
      (90 : ℂ) + 4 * ((Real.sqrt 15 : ℂ) * (Real.sqrt 2 : ℂ)) * Complex.I := by ring
  rw [h1, sqrt15_mul_sqrt2_eq_sqrt30]

/-- Exact algebraic value of the hypergeometric argument `c₁` at the Table 1 initial datum
`(R₀, z₀) = (1, 0)`. -/
theorem coeffC1_one_zero_eq :
    coeffC1 (1 : ℂ) (0 : ℂ) (branchSqrt (1 : ℂ)) =
      (16 / 143 : ℂ) + (12 * Real.sqrt 30 / 143 : ℂ) * Complex.I := by
  have hb1 : coeffB1 (1 : ℂ) (0 : ℂ) (branchSqrt (1 : ℂ)) ≠ 0 := by
    simpa using coeffB1_ne_zero_of_real (z := 0) one_third_lt_one_sq
  have hb2 : coeffB2 (1 : ℂ) (branchSqrt (1 : ℂ)) ≠ 0 := by
    simpa using coeffB2_ne_zero_of_real one_third_lt_one_sq
  rw [coeffC1_eq_coreCNum_div_coreCDen (branchSqrt_sq (1 : ℂ)) hb1 hb2,
    coreCNum_one_eq, coreCDen_one_zero_eq]
  have hden_ne : (90 : ℂ) + (4 * Real.sqrt 30 : ℂ) * Complex.I ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  have hs30 : (Real.sqrt 30 : ℂ) ^ 2 = 30 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [div_eq_iff hden_ne]
  ring_nf
  simp only [Complex.I_sq, hs30]
  ring

/-- At `(R₀, z₀) = (1, 0)`, `‖c₁‖ < 1 / 2` (with exact squared modulus `32 / 143`). -/
theorem coeffC1_one_zero_norm_lt_half :
    ‖coeffC1 (1 : ℂ) (0 : ℂ) (branchSqrt (1 : ℂ))‖ < 1 / 2 := by
  rw [coeffC1_one_zero_eq]
  have hsplit : (16 / 143 : ℂ) + (12 * Real.sqrt 30 / 143 : ℂ) * Complex.I =
      ((16 / 143 : ℝ) : ℂ) + ((12 * Real.sqrt 30 / 143 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsplit]
  have hns : ‖((16 / 143 : ℝ) : ℂ) + ((12 * Real.sqrt 30 / 143 : ℝ) : ℂ) * Complex.I‖ ^ 2 <
      (1 / 2 : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
    have hs30 : Real.sqrt 30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
    calc (16 / 143 : ℝ) ^ 2 + (12 * Real.sqrt 30 / 143 : ℝ) ^ 2
        = 256 / 20449 + 144 * Real.sqrt 30 ^ 2 / 20449 := by ring
      _ = 256 / 20449 + 144 * 30 / 20449 := by rw [hs30]
      _ < (1 / 2 : ℝ) ^ 2 := by norm_num
  nlinarith [norm_nonneg (((16 / 143 : ℝ) : ℂ) + ((12 * Real.sqrt 30 / 143 : ℝ) : ℂ) * Complex.I)]

/-- At `(R₀, z₀) = (1, 0)`, `(coeffC1 1 0 (branchSqrt 1)).im > 0`, selecting `σ = 1`. -/
theorem coeffC1_one_zero_im_pos :
    0 < (coeffC1 (1 : ℂ) (0 : ℂ) (branchSqrt (1 : ℂ))).im := by
  rw [coeffC1_one_zero_eq]
  have hsplit : (16 / 143 : ℂ) + (12 * Real.sqrt 30 / 143 : ℂ) * Complex.I =
      ((16 / 143 : ℝ) : ℂ) + ((12 * Real.sqrt 30 / 143 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsplit, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, zero_add, mul_one, mul_zero, add_zero]
  have hs30 : 0 < Real.sqrt 30 := Real.sqrt_pos.mpr (by norm_num)
  positivity

private lemma pochhammer_bound_F3_succ (n : ℕ) :
    ‖(ascPochhammer ℂ (n + 1)).eval (-5 / 6 : ℂ)‖ *
        ‖(ascPochhammer ℂ (n + 1)).eval (1 / 6 : ℂ)‖ ≤
      (5 / 48 : ℝ) * (‖(ascPochhammer ℂ (n + 1)).eval (4 / 3 : ℂ)‖ *
        ((n + 1).factorial : ℝ)) := by
  induction n with
  | zero =>
    simp only [ascPochhammer_succ_eval, ascPochhammer_zero, Polynomial.eval_one, one_mul,
      Nat.cast_zero, add_zero]
    have h1 : ‖(-5 / 6 : ℂ)‖ = 5 / 6 := by
      have hcast : (-5 / 6 : ℂ) = ((-5 / 6 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by norm_num)]
      norm_num
    have h2 : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by
      have hcast : (1 / 6 : ℂ) = ((1 / 6 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have h3 : ‖(4 / 3 : ℂ)‖ = 4 / 3 := by
      have hcast : (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [h1, h2, h3]
    norm_num
  | succ n ih =>
    set m := n + 1
    simp only [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul]
    have h1 : ‖(-5 / 6 : ℂ) + (m : ℂ)‖ ≤ (m : ℝ) + 1 := by
      have hcast : (-5 / 6 : ℂ) + (m : ℂ) = (((m : ℝ) - 5 / 6 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m]
    have h2 : ‖(1 / 6 : ℂ) + (m : ℂ)‖ ≤ (m : ℝ) + 4 / 3 := by
      have hcast : (1 / 6 : ℂ) + (m : ℂ) = (((m : ℝ) + 1 / 6 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith
    have h3 : ‖(4 / 3 : ℂ) + (m : ℂ)‖ = (m : ℝ) + 4 / 3 := by
      have hcast : (4 / 3 : ℂ) + (m : ℂ) = (((m : ℝ) + 4 / 3 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h3]
    have hfac_pos : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hstep : ‖(-5 / 6 : ℂ) + (m : ℂ)‖ * ‖(1 / 6 : ℂ) + (m : ℂ)‖ ≤
        ((m : ℝ) + 4 / 3) * ((m : ℝ) + 1) := by
      nlinarith [norm_nonneg ((-5 / 6 : ℂ) + (m : ℂ)), norm_nonneg ((1 / 6 : ℂ) + (m : ℂ))]
    calc (‖(ascPochhammer ℂ m).eval (-5 / 6 : ℂ)‖ * ‖(-5 / 6 : ℂ) + (m : ℂ)‖) *
          (‖(ascPochhammer ℂ m).eval (1 / 6 : ℂ)‖ * ‖(1 / 6 : ℂ) + (m : ℂ)‖)
        = (‖(ascPochhammer ℂ m).eval (-5 / 6 : ℂ)‖ * ‖(ascPochhammer ℂ m).eval (1 / 6 : ℂ)‖) *
            (‖(-5 / 6 : ℂ) + (m : ℂ)‖ * ‖(1 / 6 : ℂ) + (m : ℂ)‖) := by ring
      _ ≤ ((5 / 48 : ℝ) * (‖(ascPochhammer ℂ m).eval (4 / 3 : ℂ)‖ * (m.factorial : ℝ))) *
            (((m : ℝ) + 4 / 3) * ((m : ℝ) + 1)) := by
          exact mul_le_mul ih hstep
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (by positivity)
      _ = (5 / 48 : ℝ) * (‖(ascPochhammer ℂ m).eval (4 / 3 : ℂ)‖ * ((m : ℝ) + 4 / 3) *
            (((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ))) := by push_cast; ring

private lemma pochhammer_bound_F4 (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval (1 / 6 : ℂ)‖ * ‖(ascPochhammer ℂ n).eval (7 / 6 : ℂ)‖ ≤
      ‖(ascPochhammer ℂ n).eval (7 / 3 : ℂ)‖ * (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ascPochhammer_succ_eval, norm_mul, Nat.factorial_succ, Nat.cast_mul]
    have h1 : ‖(1 / 6 : ℂ) + (n : ℂ)‖ ≤ (n : ℝ) + 1 := by
      have hcast : (1 / 6 : ℂ) + (n : ℂ) = (((n : ℝ) + 1 / 6 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith
    have h2 : ‖(7 / 6 : ℂ) + (n : ℂ)‖ ≤ (n : ℝ) + 7 / 3 := by
      have hcast : (7 / 6 : ℂ) + (n : ℂ) = (((n : ℝ) + 7 / 6 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith
    have h3 : ‖(7 / 3 : ℂ) + (n : ℂ)‖ = (n : ℝ) + 7 / 3 := by
      have hcast : (7 / 3 : ℂ) + (n : ℂ) = (((n : ℝ) + 7 / 3 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [h3]
    have hfac_pos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hstep : ‖(1 / 6 : ℂ) + (n : ℂ)‖ * ‖(7 / 6 : ℂ) + (n : ℂ)‖ ≤
        ((n : ℝ) + 7 / 3) * ((n : ℝ) + 1) := by
      nlinarith [norm_nonneg ((1 / 6 : ℂ) + (n : ℂ)), norm_nonneg ((7 / 6 : ℂ) + (n : ℂ))]
    calc (‖(ascPochhammer ℂ n).eval (1 / 6 : ℂ)‖ * ‖(1 / 6 : ℂ) + (n : ℂ)‖) *
          (‖(ascPochhammer ℂ n).eval (7 / 6 : ℂ)‖ * ‖(7 / 6 : ℂ) + (n : ℂ)‖)
        = (‖(ascPochhammer ℂ n).eval (1 / 6 : ℂ)‖ * ‖(ascPochhammer ℂ n).eval (7 / 6 : ℂ)‖) *
            (‖(1 / 6 : ℂ) + (n : ℂ)‖ * ‖(7 / 6 : ℂ) + (n : ℂ)‖) := by ring
      _ ≤ (‖(ascPochhammer ℂ n).eval (7 / 3 : ℂ)‖ * (n.factorial : ℝ)) *
            (((n : ℝ) + 7 / 3) * ((n : ℝ) + 1)) := by
          exact mul_le_mul ih hstep
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) hfac_pos.le)
      _ = ‖(ascPochhammer ℂ n).eval (7 / 3 : ℂ)‖ * ((n : ℝ) + 7 / 3) *
            (((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ)) := by push_cast; ring

private lemma pochhammer_four_thirds_ne_zero (n : ℕ) :
    (ascPochhammer ℂ n).eval (4 / 3 : ℂ) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero ih ?_
    have hcast : (4 / 3 : ℂ) + (n : ℂ) = (((n : ℝ) + 4 / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (by positivity)

private lemma pochhammer_seven_thirds_ne_zero (n : ℕ) :
    (ascPochhammer ℂ n).eval (7 / 3 : ℂ) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    refine mul_ne_zero ih ?_
    have hcast : (7 / 3 : ℂ) + (n : ℂ) = (((n : ℝ) + 7 / 3 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr (by positivity)

private lemma norm_F3_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) w - 1‖ ≤ 5 / 48 := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  set f : ℕ → ℂ := fun n ↦
    ((ascPochhammer ℂ n).eval (-5 / 6 : ℂ) * (ascPochhammer ℂ n).eval (1 / 6 : ℂ) /
      ((ascPochhammer ℂ n).eval (4 / 3 : ℂ) * (n.factorial : ℂ))) * w ^ n
  have hterm : ∀ n : ℕ, ((n.factorial : ℂ)⁻¹ * (ascPochhammer ℂ n).eval (-5 / 6 : ℂ) *
      (ascPochhammer ℂ n).eval (1 / 6 : ℂ) *
      ((ascPochhammer ℂ n).eval (4 / 3 : ℂ))⁻¹) • w ^ n = f n := fun n ↦ by
    dsimp only [f]
    rw [smul_eq_mul]
    ring
  simp_rw [hterm]
  have hf_bound : ∀ n : ℕ, ‖f n‖ ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    dsimp only [f]
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have hden_pos : 0 < ‖(ascPochhammer ℂ n).eval (4 / 3 : ℂ)‖ * (n.factorial : ℝ) :=
      mul_pos (norm_pos_iff.mpr (pochhammer_four_thirds_ne_zero n))
        (Nat.cast_pos.mpr (Nat.factorial_pos n))
    have hcoeff : ‖(ascPochhammer ℂ n).eval (-5 / 6 : ℂ)‖ *
        ‖(ascPochhammer ℂ n).eval (1 / 6 : ℂ)‖ /
        (‖(ascPochhammer ℂ n).eval (4 / 3 : ℂ)‖ * (n.factorial : ℝ)) ≤ 1 := by
      cases n with
      | zero => simp
      | succ m =>
        refine (div_le_one hden_pos).mpr ?_
        linarith [pochhammer_bound_F3_succ m, hden_pos]
    calc (‖(ascPochhammer ℂ n).eval (-5 / 6 : ℂ)‖ * ‖(ascPochhammer ℂ n).eval (1 / 6 : ℂ)‖ /
            (‖(ascPochhammer ℂ n).eval (4 / 3 : ℂ)‖ * (n.factorial : ℝ))) * ‖w‖ ^ n
        ≤ 1 * ‖w‖ ^ n := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (norm_nonneg w) n)
      _ = ‖w‖ ^ n := one_mul _
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg w) hw n
  have hf_succ_bound : ∀ n : ℕ, ‖f (n + 1)‖ ≤ (5 / 48 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := fun n ↦ by
    dsimp only [f]
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have hden_pos : 0 < ‖(ascPochhammer ℂ (n + 1)).eval (4 / 3 : ℂ)‖ *
        ((n + 1).factorial : ℝ) :=
      mul_pos (norm_pos_iff.mpr (pochhammer_four_thirds_ne_zero (n + 1)))
        (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1)))
    have hcoeff : ‖(ascPochhammer ℂ (n + 1)).eval (-5 / 6 : ℂ)‖ *
        ‖(ascPochhammer ℂ (n + 1)).eval (1 / 6 : ℂ)‖ /
        (‖(ascPochhammer ℂ (n + 1)).eval (4 / 3 : ℂ)‖ * ((n + 1).factorial : ℝ)) ≤ 5 / 48 :=
      (div_le_iff₀ hden_pos).mpr (pochhammer_bound_F3_succ n)
    calc (‖(ascPochhammer ℂ (n + 1)).eval (-5 / 6 : ℂ)‖ *
            ‖(ascPochhammer ℂ (n + 1)).eval (1 / 6 : ℂ)‖ /
            (‖(ascPochhammer ℂ (n + 1)).eval (4 / 3 : ℂ)‖ * ((n + 1).factorial : ℝ))) *
            ‖w‖ ^ (n + 1)
        ≤ (5 / 48 : ℝ) * ‖w‖ ^ (n + 1) :=
          mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (norm_nonneg w) (n + 1))
      _ ≤ (5 / 48 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hw (n + 1)) (by norm_num)
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hf_sum : Summable f := Summable.of_norm_bounded hgeom hf_bound
  have hf0 : f 0 = 1 := by simp [f]
  have htsum_sub : (∑' n : ℕ, f n) - 1 = ∑' n : ℕ, f (n + 1) := by
    rw [hf_sum.tsum_eq_zero_add, hf0]
    ring
  have hgeom_shift : Summable (fun n : ℕ ↦ (5 / 48 : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) :=
    ((summable_nat_add_iff 1).mpr hgeom).mul_left (5 / 48 : ℝ)
  have hf_shift_norm : Summable (fun n : ℕ ↦ ‖f (n + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf_succ_bound hgeom_shift
  rw [htsum_sub]
  calc ‖∑' n : ℕ, f (n + 1)‖
      ≤ ∑' n : ℕ, ‖f (n + 1)‖ := norm_tsum_le_tsum_norm hf_shift_norm
    _ ≤ ∑' n : ℕ, (5 / 48 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) :=
        hf_shift_norm.tsum_le_tsum hf_succ_bound hgeom_shift
    _ = ∑' n : ℕ, (5 / 96 : ℝ) * (1 / 2 : ℝ) ^ n := by
        refine tsum_congr fun n ↦ ?_; ring
    _ = (5 / 96 : ℝ) * ∑' n : ℕ, (1 / 2 : ℝ) ^ n := tsum_mul_left
    _ = (5 / 96 : ℝ) * (1 - 1 / 2 : ℝ)⁻¹ := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 5 / 48 := by norm_num

private lemma norm_F4_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖₂F₁ (1 / 6 : ℂ) (7 / 6 : ℂ) (7 / 3 : ℂ) w‖ ≤ 2 := by
  rw [ordinaryHypergeometric_eq_tsum]
  dsimp only
  set f : ℕ → ℂ := fun n ↦
    ((ascPochhammer ℂ n).eval (1 / 6 : ℂ) * (ascPochhammer ℂ n).eval (7 / 6 : ℂ) /
      ((ascPochhammer ℂ n).eval (7 / 3 : ℂ) * (n.factorial : ℂ))) * w ^ n
  have hterm : ∀ n : ℕ, ((n.factorial : ℂ)⁻¹ * (ascPochhammer ℂ n).eval (1 / 6 : ℂ) *
      (ascPochhammer ℂ n).eval (7 / 6 : ℂ) *
      ((ascPochhammer ℂ n).eval (7 / 3 : ℂ))⁻¹) • w ^ n = f n := fun n ↦ by
    dsimp only [f]
    rw [smul_eq_mul]
    ring
  simp_rw [hterm]
  have hf_bound : ∀ n : ℕ, ‖f n‖ ≤ (1 / 2 : ℝ) ^ n := fun n ↦ by
    dsimp only [f]
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    have hden_pos : 0 < ‖(ascPochhammer ℂ n).eval (7 / 3 : ℂ)‖ * (n.factorial : ℝ) :=
      mul_pos (norm_pos_iff.mpr (pochhammer_seven_thirds_ne_zero n))
        (Nat.cast_pos.mpr (Nat.factorial_pos n))
    have hcoeff : ‖(ascPochhammer ℂ n).eval (1 / 6 : ℂ)‖ *
        ‖(ascPochhammer ℂ n).eval (7 / 6 : ℂ)‖ /
        (‖(ascPochhammer ℂ n).eval (7 / 3 : ℂ)‖ * (n.factorial : ℝ)) ≤ 1 :=
      (div_le_one hden_pos).mpr (pochhammer_bound_F4 n)
    calc (‖(ascPochhammer ℂ n).eval (1 / 6 : ℂ)‖ * ‖(ascPochhammer ℂ n).eval (7 / 6 : ℂ)‖ /
            (‖(ascPochhammer ℂ n).eval (7 / 3 : ℂ)‖ * (n.factorial : ℝ))) * ‖w‖ ^ n
        ≤ 1 * ‖w‖ ^ n := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (norm_nonneg w) n)
      _ = ‖w‖ ^ n := one_mul _
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (norm_nonneg w) hw n
  have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hf_norm : Summable (fun n : ℕ ↦ ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf_bound hgeom
  calc ‖∑' n : ℕ, f n‖
      ≤ ∑' n : ℕ, ‖f n‖ := norm_tsum_le_tsum_norm hf_norm
    _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n := hf_norm.tsum_le_tsum hf_bound hgeom
    _ = (1 - 1 / 2 : ℝ)⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
    _ = 2 := by norm_num

/-- Nonvanishing of `coreL2 1 0` via hypergeometric tail estimates at `(R₀, z₀) = (1, 0)`. -/
theorem coreL2_one_zero_ne_zero : coreL2 (1 : ℂ) (0 : ℂ) ≠ 0 := by
  set c₁ : ℂ := coeffC1 (1 : ℂ) (0 : ℂ) (branchSqrt (1 : ℂ))
  have hc1_eq : c₁ = (16 / 143 : ℂ) + (12 * Real.sqrt 30 / 143 : ℂ) * Complex.I :=
    coeffC1_one_zero_eq
  have hc1_norm : ‖c₁‖ < 1 := lt_trans coeffC1_one_zero_norm_lt_half (by norm_num)
  have hc1_slit : c₁ ∈ Complex.slitPlane := by
    simpa using coeffC1_mem_slitPlane_of_real (z := 0) one_third_lt_one_sq
  have hc1_ne : c₁ ≠ 0 := Complex.slitPlane_ne_zero hc1_slit
  have hA0 : coreA0 (1 : ℂ) (0 : ℂ) (branchSqrt (1 : ℂ)) =
      (490 : ℂ) - (10 * Real.sqrt 30 : ℂ) * Complex.I := by
    rw [coreA0_def, branchSqrt_one_eq]
    have h1 :
        10 * (1 : ℂ) * (72 * (1 : ℂ) ^ 4 - 24 * (1 : ℂ) ^ 2 + 1) + 45 * (1 : ℂ) ^ 2 * (0 : ℂ) +
          (2 * (1 : ℂ) * (1 - 6 * (1 : ℂ) ^ 2) - 3 * (0 : ℂ)) *
            (Complex.I * (Real.sqrt 15 : ℂ) * (Real.sqrt 2 : ℂ)) =
        (490 : ℂ) - 10 * ((Real.sqrt 15 : ℂ) * (Real.sqrt 2 : ℂ)) * Complex.I := by ring
    rw [h1, sqrt15_mul_sqrt2_eq_sqrt30]
  have hB0 : coreB0 (1 : ℂ) = (-2040 : ℂ) := by rw [coreB0_def]; norm_num
  have hpow : c₁ ^ (-2 / 3 : ℂ) = c₁⁻¹ * c₁ ^ (1 / 3 : ℂ) := by
    calc c₁ ^ (-2 / 3 : ℂ) = c₁ ^ ((-1 : ℂ) + (1 / 3 : ℂ)) := by ring_nf
      _ = c₁ ^ (-1 : ℂ) * c₁ ^ (1 / 3 : ℂ) := Complex.cpow_add (-1) (1 / 3) hc1_ne
      _ = c₁⁻¹ * c₁ ^ (1 / 3 : ℂ) := by rw [Complex.cpow_neg_one]
  have hg2_val : hgSol2 c₁ = c₁ ^ (1 / 3 : ℂ) * ₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) c₁ := by
    rw [hgSol2_apply, Complex.hypergeometricSecondSol_apply]
    congr 1
    · rw [show (1 : ℂ) - 2 / 3 = 1 / 3 by norm_num]
    · rw [show (-7 / 6 : ℂ) - 2 / 3 + 1 = -5 / 6 by norm_num,
        show (-1 / 6 : ℂ) - 2 / 3 + 1 = 1 / 6 by norm_num,
        show (2 : ℂ) - 2 / 3 = 4 / 3 by norm_num]
  have hd2 := deriv_hgSol2 hc1_slit hc1_norm
  set F₃ : ℂ := ₂F₁ (-5 / 6 : ℂ) (1 / 6 : ℂ) (4 / 3 : ℂ) c₁
  set F₄ : ℂ := ₂F₁ (1 / 6 : ℂ) (7 / 6 : ℂ) (7 / 3 : ℂ) c₁
  set M : ℂ := ((490 : ℂ) - (10 * Real.sqrt 30 : ℂ) * Complex.I) + (-680 : ℂ) * c₁⁻¹
  have hL2_eq : coreL2 (1 : ℂ) (0 : ℂ) = c₁ ^ (1 / 3 : ℂ) * (M * F₃ + (425 / 2 : ℂ) * F₄) := by
    rw [coreL2_def, abelOp_apply]
    change coreA0 (1 : ℂ) (0 : ℂ) (branchSqrt (1 : ℂ)) * hgSol2 c₁ +
      coreB0 (1 : ℂ) * deriv hgSol2 c₁ = _
    rw [hA0, hB0, hg2_val, hd2, hpow]
    dsimp only [M, F₃, F₄]
    ring
  have hs30 : (Real.sqrt 30 : ℂ) ^ 2 = 30 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hM_eq : M = (150 : ℂ) + (245 * Real.sqrt 30 : ℂ) * Complex.I := by
    dsimp only [M]
    rw [hc1_eq]
    have hc1_ne' : (16 / 143 : ℂ) + (12 * Real.sqrt 30 / 143 : ℂ) * Complex.I ≠ 0 :=
      hc1_eq ▸ hc1_ne
    rw [← sub_eq_zero]
    have hmul : (((490 : ℂ) - (10 * Real.sqrt 30 : ℂ) * Complex.I) +
        (-680 : ℂ) * ((16 / 143 : ℂ) + (12 * Real.sqrt 30 / 143 : ℂ) * Complex.I)⁻¹ -
        ((150 : ℂ) + (245 * Real.sqrt 30 : ℂ) * Complex.I)) *
        ((16 / 143 : ℂ) + (12 * Real.sqrt 30 / 143 : ℂ) * Complex.I) = 0 := by
      have h1 : (((490 : ℂ) - (10 * Real.sqrt 30 : ℂ) * Complex.I) +
          (-680 : ℂ) * ((16 / 143 : ℂ) + (12 * Real.sqrt 30 / 143 : ℂ) * Complex.I)⁻¹ -
          ((150 : ℂ) + (245 * Real.sqrt 30 : ℂ) * Complex.I)) *
          ((16 / 143 : ℂ) + (12 * Real.sqrt 30 / 143 : ℂ) * Complex.I) =
          ((340 : ℂ) - (255 * Real.sqrt 30 : ℂ) * Complex.I) *
            ((16 / 143 : ℂ) + (12 * Real.sqrt 30 / 143 : ℂ) * Complex.I) +
            (-680 : ℂ) * (((16 / 143 : ℂ) + (12 * Real.sqrt 30 / 143 : ℂ) * Complex.I)⁻¹ *
              ((16 / 143 : ℂ) + (12 * Real.sqrt 30 / 143 : ℂ) * Complex.I)) := by ring
      rw [h1, inv_mul_cancel₀ hc1_ne']
      ring_nf
      simp only [Complex.I_sq, hs30]
      ring
    exact (mul_eq_zero.mp hmul).resolve_right hc1_ne'
  have hM_norm : 1350 ≤ ‖M‖ := by
    rw [hM_eq]
    have hsplit : (150 : ℂ) + (245 * Real.sqrt 30 : ℂ) * Complex.I =
        ((150 : ℝ) : ℂ) + ((245 * Real.sqrt 30 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hsplit]
    have hns : (1350 : ℝ) ^ 2 ≤
        ‖((150 : ℝ) : ℂ) + ((245 * Real.sqrt 30 : ℝ) : ℂ) * Complex.I‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
      have hs30R : Real.sqrt 30 ^ 2 = 30 := Real.sq_sqrt (by norm_num)
      calc (1350 : ℝ) ^ 2 ≤ 150 ^ 2 + 245 ^ 2 * 30 := by norm_num
        _ = 150 ^ 2 + 245 ^ 2 * Real.sqrt 30 ^ 2 := by rw [hs30R]
        _ = 150 ^ 2 + (245 * Real.sqrt 30) ^ 2 := by ring
    nlinarith [norm_nonneg (((150 : ℝ) : ℂ) + ((245 * Real.sqrt 30 : ℝ) : ℂ) * Complex.I)]
  have hF3_norm : 43 / 48 ≤ ‖F₃‖ := by
    have hsub : ‖F₃ - 1‖ ≤ 5 / 48 := norm_F3_sub_one_le coeffC1_one_zero_norm_lt_half.le
    have htri : ‖(1 : ℂ)‖ - ‖F₃‖ ≤ ‖(1 : ℂ) - F₃‖ := norm_sub_norm_le 1 F₃
    rw [norm_one, norm_sub_rev] at htri
    linarith
  have hF4_norm : ‖F₄‖ ≤ 2 := norm_F4_le coeffC1_one_zero_norm_lt_half.le
  have hMF3 : 58050 / 48 ≤ ‖M * F₃‖ := by
    rw [norm_mul]
    nlinarith [norm_nonneg M, norm_nonneg F₃]
  have h425F4 : ‖(425 / 2 : ℂ) * F₄‖ ≤ 425 := by
    rw [norm_mul]
    have hc : ‖(425 / 2 : ℂ)‖ = 425 / 2 := by
      have hcast : (425 / 2 : ℂ) = ((425 / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    nlinarith [norm_nonneg F₄]
  have hsum_ne : M * F₃ + (425 / 2 : ℂ) * F₄ ≠ 0 := by
    intro h0
    have htri : ‖M * F₃‖ - ‖-((425 / 2 : ℂ) * F₄)‖ ≤
        ‖M * F₃ - (-((425 / 2 : ℂ) * F₄))‖ :=
      norm_sub_norm_le (M * F₃) (-((425 / 2 : ℂ) * F₄))
    rw [norm_neg, sub_neg_eq_add, h0, norm_zero] at htri
    linarith
  have hcpow_ne : c₁ ^ (1 / 3 : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hc1_ne)
  rw [hL2_eq]
  exact mul_ne_zero hcpow_ne hsum_ne

/-- `(1, 0)` lies in the real nondegenerate domain `abDomainℝ`. -/
theorem one_zero_mem_abDomainℝ : ((1 : ℝ), (0 : ℝ)) ∈ abDomainℝ := by
  rw [mem_abDomainℝ_iff]
  have hb1 : coeffB1 (1 : ℂ) (0 : ℂ) (branchSqrt (1 : ℂ)) ≠ 0 := by
    simpa using coeffB1_ne_zero_of_real (z := 0) one_third_lt_one_sq
  have hb2 : coeffB2 (1 : ℂ) (branchSqrt (1 : ℂ)) ≠ 0 := by
    simpa using coeffB2_ne_zero_of_real one_third_lt_one_sq
  have hc1_slit : coeffC1 (1 : ℂ) (0 : ℂ) (branchSqrt (1 : ℂ)) ∈ Complex.slitPlane := by
    simpa using coeffC1_mem_slitPlane_of_real (z := 0) one_third_lt_one_sq
  have hc1_norm : ‖coeffC1 (1 : ℂ) (0 : ℂ) (branchSqrt (1 : ℂ))‖ < 1 :=
    lt_trans (by simpa using coeffC1_one_zero_norm_lt_half) (by norm_num)
  have hB0 : coreB0 (1 : ℂ) ≠ 0 := by
    simpa using coreB0_ne_zero_of_real one_third_lt_one_sq
  have hden := suleimanovDen_eq_core (branchSqrt_sq (1 : ℂ)) hb1 hb2 hc1_slit hc1_norm hB0
  have hden_ne : suleimanovDenWith (1 : ℂ) (0 : ℂ) (coeffA3 (1 : ℂ) (0 : ℂ))
      (branchSqrt (1 : ℂ)) ≠ 0 := by
    rw [hden]
    have hBnum : suleimanovBNum (1 : ℂ) (branchSqrt (1 : ℂ)) ≠ 0 := by
      simpa using suleimanovBNum_ne_zero_of_real one_third_lt_one_sq
    exact mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero hBnum hB0)) coreL2_one_zero_ne_zero
  refine ⟨one_third_lt_one_sq, ?_, ?_⟩
  · simpa using hc1_norm
  · simpa using hden_ne

/-- `(1, 0)` lies in the complex nondegenerate domain `abDomainℂ`. -/
theorem one_zero_mem_abDomainℂ : ((1 : ℂ), (0 : ℂ)) ∈ abDomainℂ := by
  simpa using ofReal_mem_abDomainℂ_of_mem_abDomainℝ one_zero_mem_abDomainℝ

/-- Nonvanishing of `partialZCoeffPoly` at `(R₀, z₀) = (1, 0)`. -/
theorem partialZCoeffPoly_one_zero_ne_zero :
    partialZCoeffPoly (1 : ℂ) (0 : ℂ)
      (Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt (1 : ℂ)) ≠ 0 := by
  set T : ℂ := Complex.I * (Real.sqrt 15 : ℂ) * branchSqrt (1 : ℂ)
  have hT_eq : T = (Real.sqrt 30 : ℂ) * Complex.I := by
    dsimp only [T]
    rw [branchSqrt_one_eq]
    calc Complex.I * (Real.sqrt 15 : ℂ) * (Real.sqrt 2 : ℂ)
        = ((Real.sqrt 15 : ℂ) * (Real.sqrt 2 : ℂ)) * Complex.I := by ring
      _ = (Real.sqrt 30 : ℂ) * Complex.I := by rw [sqrt15_mul_sqrt2_eq_sqrt30]
  have hs30 : (Real.sqrt 30 : ℂ) ^ 2 = 30 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hT2 : T ^ 2 = -30 := by
    rw [hT_eq]
    calc ((Real.sqrt 30 : ℂ) * Complex.I) ^ 2 = (Real.sqrt 30 : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = 30 * (-1) := by rw [hs30, Complex.I_sq]
      _ = -30 := by norm_num
  have hT3 : T ^ 3 = -30 * T := by
    calc T ^ 3 = T ^ 2 * T := by ring
      _ = -30 * T := by rw [hT2]
  have hT4 : T ^ 4 = 900 := by
    calc T ^ 4 = (T ^ 2) ^ 2 := by ring
      _ = (-30) ^ 2 := by rw [hT2]
      _ = 900 := by norm_num
  have hpoly : partialZCoeffPoly (1 : ℂ) (0 : ℂ) T =
      (-327767040000 : ℂ) + (13547520000 : ℂ) * T := by
    rw [partialZCoeffPoly_def, coreCDenT_def, coreCNumT_def, coreA0T_def, coreB0_def]
    ring_nf
    simp only [hT2, hT3, hT4]
    ring
  intro h0
  rw [hpoly, hT_eq] at h0
  have hre := congrArg Complex.re h0
  simp at hre

/-- `kudashevNum 1 0 = 320 ≠ 0`. -/
theorem kudashevNum_one_zero_ne_zero : kudashevNum (1 : ℝ) (0 : ℝ) ≠ 0 := by
  rw [kudashevNum_def]; norm_num

/-- `kudashevDen 1 0 = 810 ≠ 0`. -/
theorem kudashevDen_one_zero_ne_zero : kudashevDen (1 : ℝ) (0 : ℝ) ≠ 0 := by
  rw [kudashevDen_def]; norm_num

/-- **Table 1 Trajectory Witness for Abel's Equation Eq. (2.6)**: near `(R₀, z₀) = (1, 0)`, the
level
sets `suleimanovRealFirstIntegral 1 R (z R) = c` determine a 1-parameter family of smooth
solutions of Abel's equation Eq. (2.6) with `z(1; c₀) = 0`. -/
theorem exists_isAbelODESol_through_one_zero :
    ∃ (U W : Set ℝ) (z : ℝ → ℝ → ℝ),
      IsOpen U ∧ (1 : ℝ) ∈ U ∧ IsOpen W ∧ suleimanovRealFirstIntegral 1 1 0 ∈ W ∧
      z (suleimanovRealFirstIntegral 1 1 0) 1 = 0 ∧
      ∀ c ∈ W, (∀ R ∈ U, (R, z c R) ∈ abDomainℝ) ∧
        (∀ R ∈ U, suleimanovRealFirstIntegral 1 R (z c R) = c) ∧
        IsAbelODESol (z c) U := by
  have hpD₀ : ((1 : ℝ), (0 : ℝ)) ∈ abDomainℝImPos := by
    refine ⟨one_zero_mem_abDomainℝ, ?_⟩
    simpa using coeffC1_one_zero_im_pos
  exact exists_isAbelODESol_of_realFirstIntegral_signed (σ := 1) (D₀ := abDomainℝImPos)
    one_zero_mem_abDomainℝ isOpen_abDomainℝImPos hpD₀
    (fun p hp' ↦ by
      convert suleimanovFirstIntegral_eq_cexp_mul_real_of_im_pos hp'.1 hp'.2.2 using 2
      simp)
    (by simpa using partialZCoeffPoly_one_zero_ne_zero)

/-- **Table 1 Trajectory Witness for Kudashev's ODE Eq. (2.5)**: near `(R₀, z₀) = (1, 0)`, the level
sets `suleimanovRealFirstIntegral 1 R z = c` determine a 1-parameter family of smooth solutions
of Kudashev's ODE Eq. (2.5) with `R(0; c₀) = 1`. -/
theorem exists_isKudashevODESol_through_zero_one :
    ∃ (V W : Set ℝ) (R : ℝ → ℝ → ℝ),
      IsOpen V ∧ (0 : ℝ) ∈ V ∧ IsOpen W ∧ suleimanovRealFirstIntegral 1 1 0 ∈ W ∧
      R (suleimanovRealFirstIntegral 1 1 0) 0 = 1 ∧
      ∀ c ∈ W, (∀ z ∈ V, (R c z, z) ∈ abDomainℝ) ∧
        (∀ z ∈ V, suleimanovRealFirstIntegral 1 (R c z) z = c) ∧
        IsKudashevODESol (R c) V := by
  have hpD₀ : ((1 : ℝ), (0 : ℝ)) ∈ abDomainℝImPos := by
    refine ⟨one_zero_mem_abDomainℝ, ?_⟩
    simpa using coeffC1_one_zero_im_pos
  exact exists_isKudashevODESol_of_realFirstIntegral_signed (σ := 1) (D₀ := abDomainℝImPos)
    one_zero_mem_abDomainℝ isOpen_abDomainℝImPos hpD₀
    (fun p hp' ↦ by
      convert suleimanovFirstIntegral_eq_cexp_mul_real_of_im_pos hp'.1 hp'.2.2 using 2
      simp)
    (by simpa using partialZCoeffPoly_one_zero_ne_zero)
    kudashevDen_one_zero_ne_zero

end Papers.arxiv_2109_06512
