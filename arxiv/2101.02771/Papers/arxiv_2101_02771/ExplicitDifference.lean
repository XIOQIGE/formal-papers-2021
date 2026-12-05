/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Farmer, "Strong multiplicity one
   for the Selberg class", arXiv:2101.02771, https://arxiv.org/abs/2101.02771, DOI:
   https://doi.org/10.1112/mtk.12093. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02771.Archimedean
public import Papers.arxiv_2101_02771.DirichletEstimates

import PaperLib.NumberTheory.SelbergClass.ExplicitFormula
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Pole-Order Equality and Shifted Explicit-Formula Difference

Pole-order equality, complete off-line zero multiplicity agreement, the shifted explicit-formula
difference identity (eq. (10)), and continuity of the explicit-formula terms for Michael Farmer,
*"Strong multiplicity one for the Selberg class"* (`arXiv:2101.02771`, Sections 2–3), proved under
standard Lean axioms:

1. **Pole-order and off-line zero equality** (`poleOrder_eq_of_thin_prime_agree`,
   `analyticOrderNatAt_xiFunction_eq_of_re_ne_half`): if $F, G \in \mathcal{S}$ satisfy
   $a_F(p) = a_G(p)$ outside a thin prime set $E$, then $m_F = m_G$ and
   $\mathrm{ord}_\rho(\xi_F) = \mathrm{ord}_\rho(\xi_G)$ for every $\rho \in \mathbb{C}$ with
   $\mathrm{Re}(\rho) \ne 1/2$.
2. **Shifted explicit-formula difference** (`summable_zeroSumTerm`, `zeroSumTerm_sub_eq`,
   `continuousOn_archimedeanTerm`, `continuous_dirichletTerm`, `continuousOn_zeroSumTerm_sub`):
   $Z_F(t, L, \mu) - Z_G(t, L, \mu) = (H_F(t, L, \mu) - H_G(t, L, \mu)) -
   (D_F(t, L, \mu) - D_G(t, L, \mu))$ (eq. (10)), together with continuity on $[T, 2T]$.

## Main declarations

- `Papers.«arxiv-2101.02771».poleOrder_eq_of_thin_prime_agree`
- `Papers.«arxiv-2101.02771».analyticOrderNatAt_xiFunction_eq_of_re_ne_half`
- `Papers.«arxiv-2101.02771».summable_zeroSumTerm`
- `Papers.«arxiv-2101.02771».zeroSumTerm_sub_eq`
- `Papers.«arxiv-2101.02771».continuousOn_archimedeanTerm`
- `Papers.«arxiv-2101.02771».continuous_dirichletTerm`
- `Papers.«arxiv-2101.02771».continuousOn_zeroSumTerm_sub`

## Source correspondence

- `main.tex` (`arXiv:2101.02771`):
  - Section 2 (eq. (3)): `poleOrder_eq_of_thin_prime_agree`,
    `analyticOrderNatAt_xiFunction_eq_of_re_ne_half`.
  - Section 3 (eq. (10)): `summable_zeroSumTerm`, `zeroSumTerm_sub_eq`,
    `continuousOn_archimedeanTerm`, `continuous_dirichletTerm`, `continuousOn_zeroSumTerm_sub`.
-/

public section

namespace Papers.arxiv_2101_02771

open Complex Filter MeasureTheory Set Topology SelbergClass
open scoped BigOperators

noncomputable section

/-! ### 1. Pole-Order Equality and Complete Off-Line Zero Agreement -/

private lemma analyticOrderAt_xiFunction_ne_top {H : SelbergLFunction} (hH : H.IsSelbergClass)
    (z : ℂ) : analyticOrderAt H.xiFunction z ≠ ⊤ := fun htop ↦ by
  have hev : H.xiFunction =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
  have hzero_all := AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
    (fun w _ ↦ hH.xiEntire.analyticAt w) (fun _ _ ↦ analyticAt_const)
    isPreconnected_univ (Set.mem_univ z) (hev.filter_mono nhdsWithin_le_nhds).frequently
  exact hH.xiFunction_ne_zero_of_one_lt_re (s := 2) (by norm_num)
    (hzero_all (Set.mem_univ (2 : ℂ)))

private lemma analyticOrderNatAt_xiFunction_one_sub_conj {H : SelbergLFunction}
    (hH : H.IsSelbergClass) (ρ : ℂ) :
    analyticOrderNatAt H.xiFunction (1 - starRingEnd ℂ ρ) =
      analyticOrderNatAt H.xiFunction ρ := by
  let ρ' : ℂ := 1 - starRingEnd ℂ ρ
  let n : ℕ := analyticOrderNatAt H.xiFunction ρ'
  have htheta' : H.xiFunction =Θ[𝓝 ρ'] fun w : ℂ ↦ (w - ρ') ^ n :=
    (hH.xiEntire.analyticAt ρ').analyticOrderAt_eq_natCast_iff_isTheta.mp
      (ENat.natCast_toNat (analyticOrderAt_xiFunction_ne_top hH ρ')).symm
  let τ : ℂ → ℂ := fun s ↦ 1 - starRingEnd ℂ s
  have hcomp := htheta'.comp_tendsto
    ((continuous_const.sub Complex.continuous_conj).continuousAt.tendsto : Tendsto τ (𝓝 ρ) (𝓝 ρ'))
  have hnorm_lhs : ∀ s : ℂ, ‖H.xiFunction s‖ = ‖H.xiFunction (τ s)‖ := fun s ↦ by
    rw [hH.functionalEquation s, norm_mul, hH.rootNumber_norm, one_mul, Complex.norm_conj]
  have hnorm_rhs : ∀ s : ℂ, ‖(s - ρ) ^ n‖ = ‖(τ s - ρ') ^ n‖ := fun s ↦ by
    rw [norm_pow, norm_pow]; congr 1
    rw [show τ s - ρ' = -starRingEnd ℂ (s - ρ) by dsimp only [τ, ρ']; rw [map_sub]; ring,
      norm_neg, Complex.norm_conj]
  obtain ⟨c₁, hc₁⟩ := Asymptotics.isBigO_iff.mp hcomp.1
  obtain ⟨c₂, hc₂⟩ := Asymptotics.isBigO_iff.mp hcomp.2
  have hord_ρ : analyticOrderAt H.xiFunction ρ = (n : ℕ∞) :=
    (hH.xiEntire.analyticAt ρ).analyticOrderAt_eq_natCast_iff_isTheta.mpr
      ⟨Asymptotics.isBigO_iff.mpr
         ⟨c₁, by filter_upwards [hc₁] with s hs; rwa [hnorm_lhs, hnorm_rhs]⟩,
       Asymptotics.isBigO_iff.mpr
         ⟨c₂, by filter_upwards [hc₂] with s hs; rwa [hnorm_lhs, hnorm_rhs]⟩⟩
  dsimp only [analyticOrderNatAt]; rw [hord_ρ, ENat.toNat_natCast]; rfl

private lemma xiFunction_one_ne_zero_of_poleOrder_pos {H : SelbergLFunction}
    (hH : H.IsSelbergClass) (hm : 0 < H.poleOrder) : H.xiFunction 1 ≠ 0 := by
  let ψ : ℂ → ℂ := fun s ↦ desingularizedEval (fun z ↦ (z - 1) ^ H.poleOrder * H.funVal z) s
  let U : Set ℂ := {s : ℂ | 0 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_pre : IsPreconnected U :=
    ((convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm).isPreconnected
  let g : ℂ → ℂ := fun s ↦ s ^ H.poleOrder * H.gammaFactor s * ψ s
  have hg_diff : DifferentiableOn ℂ g U := fun s hs ↦ by
    have hQ : (H.conductor : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.conductor_pos.ne'
    have hcQ : DifferentiableAt ℂ (fun w : ℂ ↦ (H.conductor : ℂ) ^ w) s := by
      have hcp : (fun w : ℂ ↦ (H.conductor : ℂ) ^ w) =
          fun w ↦ Complex.exp (Complex.log (H.conductor : ℂ) * w) :=
        funext (Complex.cpow_def_of_ne_zero hQ)
      rw [hcp]; fun_prop
    have hΓ : DifferentiableAt ℂ
        (fun w : ℂ ↦ ∏ j : Fin H.numGamma,
          Complex.Gamma ((H.gammaScale j : ℂ) * w + H.gammaShift j)) s :=
      DifferentiableAt.fun_finsetProd fun j _ ↦ by
        have hne : ∀ k : ℕ, (H.gammaScale j : ℂ) * s + H.gammaShift j ≠ -(k : ℂ) := fun k hk ↦ by
          have hre := congrArg Complex.re hk
          simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, neg_re,
            natCast_re] at hre
          linarith [mul_pos (hH.gammaScale_pos j) (show 0 < s.re from hs),
            hH.gammaShift_re_nonneg j, Nat.cast_nonneg (α := ℝ) k]
        exact (Complex.differentiableAt_Gamma _ hne).comp s (by fun_prop)
    have hgam : DifferentiableAt ℂ H.gammaFactor s := by
      rw [show H.gammaFactor = fun w ↦ (H.conductor : ℂ) ^ w *
          ∏ j : Fin H.numGamma, Complex.Gamma ((H.gammaScale j : ℂ) * w + H.gammaShift j) from
        funext H.gammaFactor_def]
      exact hcQ.mul hΓ
    exact (((differentiableAt_id.pow H.poleOrder).mul hgam).mul
      (hH.analyticContinuation s)).differentiableWithinAt
  have heq_gt1 : ∀ s : ℂ, 1 < s.re → H.xiFunction s = g s := fun s hs ↦ by
    rw [hH.xiFunction_eq_raw_of_one_lt_re hs, SelbergLFunction.rawXiFunction_def,
      SelbergLFunction.rawPhiFunction_def]
    have hcont : ContinuousAt (fun z ↦ (z - 1) ^ H.poleOrder * H.funVal z) s :=
      ((continuousAt_id.sub continuousAt_const).pow H.poleOrder).mul
        (hH.continuousAt_funVal_of_one_lt_re hs)
    have hψ : ψ s = (s - 1) ^ H.poleOrder * H.funVal s :=
      SelbergClass.desingularizedEval_eq_of_continuousAt hcont
    dsimp only [g]; rw [hψ]; ring
  have hxi_an : AnalyticOnNhd ℂ H.xiFunction U := fun s _ ↦ hH.xiEntire.analyticAt s
  have heq_U : Set.EqOn H.xiFunction g U :=
    hxi_an.eqOn_of_preconnected_of_frequently_eq
      (hg_diff.analyticOnNhd hU_open) hU_pre (by simp [U] : (2 : ℂ) ∈ U)
      ((Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re)) fun s hs ↦ heq_gt1 s hs).filter_mono
        nhdsWithin_le_nhds).frequently
  intro hxi1
  have h1U : (1 : ℂ) ∈ U := by simp [U]
  have hψ1 : ψ 1 = 0 := by
    have hg1 : g 1 = 0 := (heq_U h1U).symm.trans hxi1
    dsimp only [g] at hg1; rw [one_pow, one_mul] at hg1
    exact (mul_eq_zero.mp hg1).resolve_left (hH.gammaFactor_ne_zero_of_re_pos (by simp))
  let z : ℕ → ℂ := fun n ↦ (1 : ℂ) + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)
  have hz_ne1 : ∀ n : ℕ, z n ≠ 1 := fun n h ↦ by
    have : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) = 0 := by linear_combination h
    have : ((n : ℝ) + 1)⁻¹ = 0 := Complex.ofReal_eq_zero.mp this
    exact (inv_pos.mpr (by positivity : 0 < (n : ℝ) + 1)).ne' this
  have hz_gt1 : ∀ n : ℕ, 1 < (z n).re := fun n ↦ by
    dsimp only [z]; simp only [add_re, one_re, ofReal_re]
    linarith [inv_pos.mpr (by positivity : 0 < (n : ℝ) + 1)]
  have hz_tend : Tendsto z atTop (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Filter.Eventually.of_forall hz_ne1⟩
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
      simpa [Nat.cast_add, Nat.cast_one] using (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).congr fun n ↦ by
      simp [z]
  have htop := (hH.poleOrder_minimal (H.poleOrder - 1) (Nat.sub_lt hm zero_lt_one)).comp hz_tend
  have hslope := (hasDerivAt_iff_tendsto_slope.mp
    (hH.analyticContinuation 1).hasDerivAt).comp hz_tend
  have hnorm_lim := hslope.norm
  have hmatch : ∀ n : ℕ,
      ‖(z n - 1) ^ (H.poleOrder - 1) * H.funVal (z n)‖ = ‖slope ψ 1 (z n)‖ := fun n ↦ by
    have hψ_zn : ψ (z n) = (z n - 1) ^ H.poleOrder * H.funVal (z n) :=
      SelbergClass.desingularizedEval_eq_of_continuousAt
        (((continuousAt_id.sub continuousAt_const).pow H.poleOrder).mul
          (hH.continuousAt_funVal_of_one_lt_re (hz_gt1 n)))
    have hzn1 : z n - 1 ≠ 0 := sub_ne_zero.mpr (hz_ne1 n)
    rw [slope_def_field, hψ1, sub_zero, hψ_zn]
    congr 1
    have hpow : (z n - 1) ^ H.poleOrder = (z n - 1) ^ (H.poleOrder - 1) * (z n - 1) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hpow, mul_comm ((z n - 1) ^ (H.poleOrder - 1)) (z n - 1), mul_assoc,
      mul_div_cancel_left₀ _ hzn1]
  exact not_tendsto_nhds_of_tendsto_atTop
    (htop.congr fun n ↦ hmatch n) (‖deriv ψ 1‖) hnorm_lim

/-- Equality of pole orders $m_F = m_G$ (Section 2) when $a_F(p) = a_G(p)$ outside a thin prime
set $E$. -/
theorem poleOrder_eq_of_thin_prime_agree {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p) :
    F.poleOrder = G.poleOrder := by
  have hord := (poleOrder_and_analyticOrderNatAt_xiFunction_eq hF hG hE hagree).1
  by_cases hFp : F.poleOrder = 0 <;> by_cases hGp : G.poleOrder = 0
  · omega
  · have hG1 := xiFunction_one_ne_zero_of_poleOrder_pos hG (Nat.pos_of_ne_zero hGp)
    have hordG : analyticOrderNatAt G.xiFunction 1 = 0 := by
      rw [analyticOrderNatAt, ENat.toNat_eq_zero]
      exact Or.inl (analyticOrderAt_eq_zero.mpr (Or.inr hG1))
    omega
  · have hF1 := xiFunction_one_ne_zero_of_poleOrder_pos hF (Nat.pos_of_ne_zero hFp)
    have hordF : analyticOrderNatAt F.xiFunction 1 = 0 := by
      rw [analyticOrderNatAt, ENat.toNat_eq_zero]
      exact Or.inl (analyticOrderAt_eq_zero.mpr (Or.inr hF1))
    omega
  · have hF1 := xiFunction_one_ne_zero_of_poleOrder_pos hF (Nat.pos_of_ne_zero hFp)
    have hG1 := xiFunction_one_ne_zero_of_poleOrder_pos hG (Nat.pos_of_ne_zero hGp)
    have hordF : analyticOrderNatAt F.xiFunction 1 = 0 := by
      rw [analyticOrderNatAt, ENat.toNat_eq_zero]
      exact Or.inl (analyticOrderAt_eq_zero.mpr (Or.inr hF1))
    have hordG : analyticOrderNatAt G.xiFunction 1 = 0 := by
      rw [analyticOrderNatAt, ENat.toNat_eq_zero]
      exact Or.inl (analyticOrderAt_eq_zero.mpr (Or.inr hG1))
    omega

/-- Complete off-line zero multiplicity agreement: for every $\rho \in \mathbb{C}$ with
$\mathrm{Re}(\rho) \ne 1/2$, $\mathrm{ord}_\rho(\xi_F) = \mathrm{ord}_\rho(\xi_G)$. -/
theorem analyticOrderNatAt_xiFunction_eq_of_re_ne_half {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p)
    {ρ : ℂ} (hρ : ρ.re ≠ 1 / 2) :
    analyticOrderNatAt F.xiFunction ρ = analyticOrderNatAt G.xiFunction ρ := by
  have hm := poleOrder_eq_of_thin_prime_agree hF hG hE hagree
  have h := poleOrder_and_analyticOrderNatAt_xiFunction_eq hF hG hE hagree
  have h1 : analyticOrderNatAt F.xiFunction 1 = analyticOrderNatAt G.xiFunction 1 := by
    have h1' := h.1; rw [hm] at h1'; omega
  by_cases hρ0 : ρ = 0
  · subst hρ0
    have hsymF := analyticOrderNatAt_xiFunction_one_sub_conj hF 0
    have hsymG := analyticOrderNatAt_xiFunction_one_sub_conj hG 0
    simp only [map_zero, sub_zero] at hsymF hsymG
    exact hsymF.symm.trans (h1.trans hsymG)
  · by_cases hρ1 : ρ = 1
    · exact hρ1 ▸ h1
    · exact h.2 ρ hρ hρ0 hρ1

/-! ### 2. Shifted Explicit-Formula Difference and Continuity -/

private noncomputable def shiftedKernelTest (t L μ x : ℝ) : ℂ :=
  ((1 / L : ℝ) : ℂ) * (farmerKernel μ (x / L) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))

private lemma contDiff_shiftedKernelTest (t : ℝ) {L μ : ℝ} (hμ : 3 ≤ μ) :
    ContDiff ℝ 2 (shiftedKernelTest t L μ) := by
  have hk : ContDiff ℝ 2 (fun x : ℝ ↦ ((farmerKernel μ (x / L) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_farmerKernel hμ).comp (contDiff_id.div_const L))
  have he : ContDiff ℝ 2 (fun x : ℝ ↦ Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))) :=
    (Complex.contDiff_exp (𝕜 := ℂ) (n := 2)).restrict_scalars ℝ |>.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff)
  change ContDiff ℝ 2 fun x : ℝ ↦
    ((1 / L : ℝ) : ℂ) * (farmerKernel μ (x / L) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))
  exact (contDiff_const.mul hk).mul he

private lemma hasCompactSupport_shiftedKernelTest (t : ℝ) {L μ : ℝ} (hL : 0 < L) :
    HasCompactSupport (shiftedKernelTest t L μ) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -L) (b := L))
    fun x hx ↦ by_contra fun hmem ↦ (Function.mem_support.mp hx) ?_
  have hgt : 1 < |x / L| := by
    rw [abs_div, abs_of_pos hL, one_lt_div hL]
    exact lt_of_not_ge fun hle ↦ hmem (abs_le.mp hle)
  simp [shiftedKernelTest, farmerKernel_eq_zero_of_one_lt_abs hgt]

private lemma bilatFourier_shiftedKernelTest (t : ℝ) {L μ : ℝ} (hL : 0 < L) (hμ : 3 ≤ μ)
    (r : ℝ) :
    SelbergLFunction.bilatFourier (shiftedKernelTest t L μ) (1 / 2 + Complex.I * (r : ℂ)) =
      (farmerFourier μ (L * (r - t)) : ℂ) := by
  rw [SelbergLFunction.bilatFourier_def, fourierIntegral_farmerKernel hμ (L * (r - t))]
  have hcongr : (fun x : ℝ ↦ shiftedKernelTest t L μ x *
        Complex.exp ((1 / 2 + Complex.I * (r : ℂ) - 1 / 2) * (x : ℂ))) =
      fun x : ℝ ↦ ((1 / L : ℝ) : ℂ) *
        ((farmerKernel μ (x / L) : ℂ) * Complex.exp (Complex.I * ((r - t : ℝ) : ℂ) * (x : ℂ))) :=
    funext fun x ↦ by
      dsimp only [shiftedKernelTest]
      have hexp : Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) *
          Complex.exp ((1 / 2 + Complex.I * (r : ℂ) - 1 / 2) * (x : ℂ)) =
          Complex.exp (Complex.I * ((r - t : ℝ) : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [mul_assoc _ _ (Complex.exp _), hexp]; ring
  rw [hcongr, integral_const_mul]
  have hscale := Measure.integral_comp_mul_left
    (g := fun x : ℝ ↦ (farmerKernel μ (x / L) : ℂ) *
      Complex.exp (Complex.I * ((r - t : ℝ) : ℂ) * (x : ℂ))) L
  rw [abs_inv, abs_of_pos hL, Complex.real_smul, ← one_div] at hscale
  rw [← hscale]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [mul_div_cancel_left₀ y hL.ne']
  congr 2; push_cast; ring

private lemma analyticOrderNatAt_xiFunction_pos_iff {H : SelbergLFunction} (hH : H.IsSelbergClass)
    (ρ : ℂ) : 0 < analyticOrderNatAt H.xiFunction ρ ↔ H.xiFunction ρ = 0 := by
  constructor
  · intro hpos
    by_contra hne
    have h0 : analyticOrderAt H.xiFunction ρ = 0 := analyticOrderAt_eq_zero.mpr (Or.inr hne)
    simp [analyticOrderNatAt, h0] at hpos
  · intro h0
    refine Nat.pos_of_ne_zero fun hnat ↦ ?_
    have hne0 : analyticOrderAt H.xiFunction ρ ≠ 0 :=
      (hH.xiEntire.analyticAt ρ).analyticOrderAt_ne_zero.mpr h0
    exact hne0 (by
      rw [← ENat.natCast_toNat (analyticOrderAt_xiFunction_ne_top hH ρ)]
      change (analyticOrderNatAt H.xiFunction ρ : ℕ∞) = 0
      simp [hnat])

/-- Absolute summability of the critical-line zero sum `zeroSumTerm F t L μ` for any
$F \in \mathcal{S}$, $L > 0$, $\mu \ge 3$, and $t \in \mathbb{R}$. -/
theorem summable_zeroSumTerm {F : SelbergLFunction} (hF : F.IsSelbergClass)
    (t : ℝ) {L μ : ℝ} (hL : 0 < L) (hμ : 3 ≤ μ) :
    Summable fun γ : {γ : ℝ // F.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) = 0} ↦
      (analyticOrderNatAt F.xiFunction (1 / 2 + Complex.I * (γ.1 : ℂ)) : ℂ) *
        (farmerFourier μ (L * (γ.1 - t)) : ℂ) := by
  have hsum := hF.summable_analyticOrderNatAt_mul_bilatFourier
    (contDiff_shiftedKernelTest t hμ) (hasCompactSupport_shiftedKernelTest t hL)
  let ι : {γ : ℝ // F.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) = 0} →
      {ρ : ℂ // F.xiFunction ρ = 0} :=
    fun γ ↦ ⟨1 / 2 + Complex.I * (γ.1 : ℂ), γ.2⟩
  have hinj : Function.Injective ι := fun a b hab ↦ by
    have h := congrArg Subtype.val hab
    have hI : Complex.I * (a.1 : ℂ) = Complex.I * (b.1 : ℂ) := by linear_combination h
    exact Subtype.ext (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hI))
  exact (hsum.comp_injective hinj).congr fun γ ↦ by
    dsimp only [Function.comp_apply, ι]; rw [bilatFourier_shiftedKernelTest t hL hμ γ.1]

/-- Shifted explicit-formula difference identity (eq. (10)):
$Z_F(t, L, \mu) - Z_G(t, L, \mu) = (H_F(t, L, \mu) - H_G(t, L, \mu)) -
(D_F(t, L, \mu) - D_G(t, L, \mu))$. -/
theorem zeroSumTerm_sub_eq {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p)
    (t : ℝ) {L μ : ℝ} (hL : 0 < L) (hμ : 3 ≤ μ) :
    zeroSumTerm F t L μ - zeroSumTerm G t L μ =
      (archimedeanTerm F t L μ - archimedeanTerm G t L μ) -
        (dirichletTerm F t L μ - dirichletTerm G t L μ) := by
  let u := shiftedKernelTest t L μ
  have hu_diff : ContDiff ℝ 2 u := contDiff_shiftedKernelTest t hμ
  have hu_supp : HasCompactSupport u := hasCompactSupport_shiftedKernelTest t hL
  have hEF := hF.weilExplicitFormula hu_diff hu_supp
  have hEG := hG.weilExplicitFormula hu_diff hu_supp
  have hsplit_zero : ∀ (H : SelbergLFunction) (hH : H.IsSelbergClass),
      (∑' ρ : {ρ : ℂ // H.xiFunction ρ = 0},
        (analyticOrderNatAt H.xiFunction ρ.1 : ℂ) * SelbergLFunction.bilatFourier u ρ.1) =
      zeroSumTerm H t L μ +
        ∑' ρ : {ρ : ℂ // H.xiFunction ρ = 0 ∧ ρ.re ≠ 1 / 2},
          (analyticOrderNatAt H.xiFunction ρ.1 : ℂ) * SelbergLFunction.bilatFourier u ρ.1 :=
    fun H hH ↦ by
      have hsumH := hH.summable_analyticOrderNatAt_mul_bilatFourier hu_diff hu_supp
      let s : Set {ρ : ℂ // H.xiFunction ρ = 0} := {ρ | ρ.1.re = 1 / 2}
      have hsp2 := hsumH.tsum_subtype_add_tsum_subtype_compl s
      rw [← hsp2]; congr 1
      · let e1 : {γ : ℝ // H.xiFunction (1 / 2 + Complex.I * (γ : ℂ)) = 0} ≃ ↑s :=
          { toFun := fun γ ↦ ⟨⟨1 / 2 + Complex.I * (γ.1 : ℂ), γ.2⟩, by simp [s]⟩
            invFun := fun ρ ↦ ⟨ρ.1.1.im, by
              have hre : ρ.1.1.re = 1 / 2 := ρ.2
              have heq : 1 / 2 + Complex.I * (ρ.1.1.im : ℂ) = ρ.1.1 := by
                apply Complex.ext <;> simp [hre]
              rw [heq]; exact ρ.1.2⟩
            left_inv := fun γ ↦ Subtype.ext (by simp)
            right_inv := fun ρ ↦ by
              have hre : ρ.1.1.re = 1 / 2 := ρ.2
              exact Subtype.ext (Subtype.ext (Complex.ext (by simp [hre]) (by simp))) }
        rw [zeroSumTerm_def, ← e1.tsum_eq (fun ρ : ↑s ↦
          (analyticOrderNatAt H.xiFunction ρ.1.1 : ℂ) * SelbergLFunction.bilatFourier u ρ.1.1)]
        refine tsum_congr fun γ ↦ ?_
        change (analyticOrderNatAt H.xiFunction (1 / 2 + Complex.I * (γ.1 : ℂ)) : ℂ) *
            SelbergLFunction.bilatFourier (shiftedKernelTest t L μ)
              (1 / 2 + Complex.I * (γ.1 : ℂ)) = _
        rw [bilatFourier_shiftedKernelTest t hL hμ γ.1]
      · let e2 : {ρ : ℂ // H.xiFunction ρ = 0 ∧ ρ.re ≠ 1 / 2} ≃ ↑sᶜ :=
          { toFun := fun ρ ↦ ⟨⟨ρ.1, ρ.2.1⟩, ρ.2.2⟩
            invFun := fun ρ ↦ ⟨ρ.1.1, ρ.1.2, ρ.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        exact (e2.tsum_eq (fun ρ : ↑sᶜ ↦
          (analyticOrderNatAt H.xiFunction ρ.1.1 : ℂ) *
            SelbergLFunction.bilatFourier u ρ.1.1)).symm
  have hoff_eq :
      (∑' ρ : {ρ : ℂ // F.xiFunction ρ = 0 ∧ ρ.re ≠ 1 / 2},
        (analyticOrderNatAt F.xiFunction ρ.1 : ℂ) * SelbergLFunction.bilatFourier u ρ.1) =
      ∑' ρ : {ρ : ℂ // G.xiFunction ρ = 0 ∧ ρ.re ≠ 1 / 2},
        (analyticOrderNatAt G.xiFunction ρ.1 : ℂ) * SelbergLFunction.bilatFourier u ρ.1 := by
    have hiff : ∀ ρ : ℂ, ρ.re ≠ 1 / 2 → (F.xiFunction ρ = 0 ↔ G.xiFunction ρ = 0) :=
      fun ρ hρ ↦ by
        rw [← analyticOrderNatAt_xiFunction_pos_iff hF ρ,
          ← analyticOrderNatAt_xiFunction_pos_iff hG ρ,
          analyticOrderNatAt_xiFunction_eq_of_re_ne_half hF hG hE hagree hρ]
    let eFG : {ρ : ℂ // F.xiFunction ρ = 0 ∧ ρ.re ≠ 1 / 2} ≃
        {ρ : ℂ // G.xiFunction ρ = 0 ∧ ρ.re ≠ 1 / 2} :=
      { toFun := fun ρ ↦ ⟨ρ.1, (hiff ρ.1 ρ.2.2).mp ρ.2.1, ρ.2.2⟩
        invFun := fun ρ ↦ ⟨ρ.1, (hiff ρ.1 ρ.2.2).mpr ρ.2.1, ρ.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← eFG.tsum_eq (fun ρ : {ρ : ℂ // G.xiFunction ρ = 0 ∧ ρ.re ≠ 1 / 2} ↦
      (analyticOrderNatAt G.xiFunction ρ.1 : ℂ) * SelbergLFunction.bilatFourier u ρ.1)]
    refine tsum_congr fun ρ ↦ ?_
    change (analyticOrderNatAt F.xiFunction ρ.1 : ℂ) * SelbergLFunction.bilatFourier u ρ.1 =
      (analyticOrderNatAt G.xiFunction ρ.1 : ℂ) * SelbergLFunction.bilatFourier u ρ.1
    rw [analyticOrderNatAt_xiFunction_eq_of_re_ne_half hF hG hE hagree ρ.2.2]
  have harch_eq : ∀ H : SelbergLFunction,
      (1 / (2 * (Real.pi : ℂ))) *
        (∫ r : ℝ, SelbergLFunction.bilatFourier u (1 / 2 + Complex.I * (r : ℂ)) *
          (2 * (Real.log H.conductor : ℂ) +
            ∑ j : Fin H.numGamma, (H.gammaScale j : ℂ) *
              (Complex.digamma
                  ((H.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + H.gammaShift j) +
                starRingEnd ℂ (Complex.digamma
                  ((H.gammaScale j : ℂ) * (1 / 2 + Complex.I * (r : ℂ)) + H.gammaShift j))))) =
      archimedeanTerm H t L μ := fun H ↦ by
    rw [archimedeanTerm_def]; congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only
    rw [bilatFourier_shiftedKernelTest t hL hμ r, ← archimedeanLogDerivSum_def]
  have hdir_eq : ∀ H : SelbergLFunction,
      (∑' m : ℕ,
        ((H.genVonMangoldt m / ((m : ℂ) ^ (1 / 2 : ℂ))) * u (Real.log (m : ℝ)) +
          (starRingEnd ℂ (H.genVonMangoldt m) / ((m : ℂ) ^ (1 / 2 : ℂ))) *
            u (-Real.log (m : ℝ)))) =
      dirichletTerm H t L μ := fun H ↦ by
    rw [dirichletTerm_def, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp [H.genVonMangoldt_zero]
    · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      have hlogm : Complex.log (m : ℂ) = (Real.log (m : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log hm_pos.le]
      have hcp1 : (m : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (t : ℂ)) =
          (m : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)) := by
        rw [Complex.cpow_add _ _ hm0]
        congr 1; rw [Complex.cpow_def_of_ne_zero hm0, hlogm]; ring_nf
      have hcp2 : (m : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (t : ℂ)) =
          (m : ℂ) ^ (1 / 2 : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)) := by
        rw [Complex.cpow_sub _ _ hm0, div_eq_mul_inv]
        congr 1; rw [Complex.cpow_def_of_ne_zero hm0, hlogm, ← Complex.exp_neg]; congr 1; ring
      have hexp1 : Complex.exp (-Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)) =
          (Complex.exp (Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)))⁻¹ := by
        rw [← Complex.exp_neg]; congr 1; ring
      have hexp2 : Complex.exp (-Complex.I * (t : ℂ) * ((-Real.log (m : ℝ) : ℝ) : ℂ)) =
          (Complex.exp (-Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)))⁻¹ := by
        rw [Complex.ofReal_neg, ← Complex.exp_neg]; congr 1; ring
      dsimp only [u, shiftedKernelTest]
      rw [hcp1, hcp2]
      have hL_cast : ((1 / L : ℝ) : ℂ) = 1 / (L : ℂ) := by push_cast; rfl
      rw [hL_cast]
      have h1 : (H.genVonMangoldt m / (m : ℂ) ^ (1 / 2 : ℂ)) *
            (1 / (L : ℂ) * (farmerKernel μ (Real.log (m : ℝ) / L) : ℂ) *
              Complex.exp (-Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ))) =
          1 / (L : ℂ) *
            ((H.genVonMangoldt m /
              ((m : ℂ) ^ (1 / 2 : ℂ) *
                Complex.exp (Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)))) *
              (farmerKernel μ (Real.log (m : ℝ) / L) : ℂ)) := by
        rw [hexp1]; simp only [div_eq_mul_inv, mul_inv]; ring
      have h2 : (starRingEnd ℂ (H.genVonMangoldt m) / (m : ℂ) ^ (1 / 2 : ℂ)) *
            (1 / (L : ℂ) * (farmerKernel μ (-Real.log (m : ℝ) / L) : ℂ) *
              Complex.exp (-Complex.I * (t : ℂ) * ((-Real.log (m : ℝ) : ℝ) : ℂ))) =
          1 / (L : ℂ) *
            ((starRingEnd ℂ (H.genVonMangoldt m) /
              ((m : ℂ) ^ (1 / 2 : ℂ) *
                Complex.exp (-Complex.I * (t : ℂ) * (Real.log (m : ℝ) : ℂ)))) *
              (farmerKernel μ (-Real.log (m : ℝ) / L) : ℂ)) := by
        rw [hexp2]; simp only [div_eq_mul_inv, mul_inv]; ring
      rw [h1, h2, ← mul_add]
  rw [hsplit_zero F hF, harch_eq F, hdir_eq F] at hEF
  rw [hsplit_zero G hG, harch_eq G, hdir_eq G] at hEG
  have hpole := poleOrder_eq_of_thin_prime_agree hF hG hE hagree
  rw [hpole] at hEF
  linear_combination hEF - hEG - hoff_eq

/-- Continuity of `t ↦ archimedeanTerm F t L (μ : ℝ)` on `Set.Icc T (2 * T)`. -/
theorem continuousOn_archimedeanTerm {F : SelbergLFunction} (hF : F.IsSelbergClass)
    {T L : ℝ} (hT : 0 ≤ T) (hL : 0 < L) {μ : ℕ} (hμ : 3 ≤ μ) :
    ContinuousOn (fun t : ℝ ↦ archimedeanTerm F t L (μ : ℝ)) (Set.Icc T (2 * T)) := by
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have hshift : (fun t : ℝ ↦ archimedeanTerm F t L (μ : ℝ)) =
      fun t : ℝ ↦ (1 / (2 * (Real.pi : ℂ))) *
        ∫ u : ℝ, (farmerFourier (μ : ℝ) (L * u) : ℂ) * archimedeanLogDerivSum F (u + t) := by
    ext t; rw [archimedeanTerm_def]; congr 1
    simpa [sub_add_cancel] using integral_sub_right_eq_self
      (fun u : ℝ ↦ (farmerFourier (μ : ℝ) (L * u) : ℂ) * archimedeanLogDerivSum F (u + t)) t
  rw [hshift]
  choose C_dig hC_dig_pos hC_dig using fun j : Fin F.numGamma ↦
    exists_norm_digamma_sub_log_le (hF.gammaScale_pos j) (hF.gammaShift_re_nonneg j)
  choose c_g hc_g_pos hc_g using fun j : Fin F.numGamma ↦
    exists_norm_gammaArg_ge_one_add (hF.gammaScale_pos j) (hF.gammaShift_re_nonneg j)
  let C_g : Fin F.numGamma → ℝ := fun j ↦ F.gammaScale j + ‖F.gammaShift j‖ + 1
  have hC_g_pos : ∀ j, 0 < C_g j := fun j ↦ by
    have := (hF.gammaScale_pos j).le; positivity
  let B : ℝ := 2 * |Real.log F.conductor| + 1 +
    ∑ j : Fin F.numGamma, F.gammaScale j *
      (2 * (C_dig j / c_g j) + 2 * (|Real.log (C_g j)| + Real.log (1 + 2 * T) +
        |Real.log (c_g j)| + 4))
  refine continuousOn_const.mul (continuousOn_of_dominated
    (bound := fun u : ℝ ↦ B * |farmerFourier (μ : ℝ) (L * u)| * (1 + |u|)) ?_ ?_ ?_ ?_)
  · intro t _
    exact ((Complex.continuous_ofReal.comp
      ((continuous_farmerFourier hμ_real).comp (continuous_const.mul continuous_id))).mul
      ((continuous_archimedeanLogDerivSum hF).comp
        (continuous_id.add continuous_const))).aestronglyMeasurable
  · intro t ht
    refine Filter.Eventually.of_forall fun u ↦ ?_
    have ht_abs : |t| ≤ 2 * T := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hbound_u : ‖archimedeanLogDerivSum F (u + t)‖ ≤ B * (1 + |u|) := by
      rw [archimedeanLogDerivSum_def]
      have htri : ‖2 * (Real.log F.conductor : ℂ) +
          ∑ j : Fin F.numGamma, gammaDigammaTerm F j (u + t)‖ ≤
          ‖2 * (Real.log F.conductor : ℂ)‖ + ∑ j : Fin F.numGamma, ‖gammaDigammaTerm F j (u + t)‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      have hcond : ‖2 * (Real.log F.conductor : ℂ)‖ ≤
          (2 * |Real.log F.conductor| + 1) * (1 + |u|) := by
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
        nlinarith [abs_nonneg (Real.log F.conductor), abs_nonneg u]
      have hsum_le : ∑ j : Fin F.numGamma, ‖gammaDigammaTerm F j (u + t)‖ ≤
          (∑ j : Fin F.numGamma, F.gammaScale j *
            (2 * (C_dig j / c_g j) + 2 * (|Real.log (C_g j)| + Real.log (1 + 2 * T) +
              |Real.log (c_g j)| + 4))) * (1 + |u|) := by
        rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
        set z := gammaArg (F.gammaScale j) (F.gammaShift j) (u + t)
        have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (half_pos (hF.gammaScale_pos j))
          (norm_gammaArg_ge_half (hF.gammaShift_re_nonneg j) _)
        have hdig_sub : ‖Complex.digamma z - Complex.log z‖ ≤ C_dig j / c_g j := by
          calc ‖Complex.digamma z - Complex.log z‖ ≤ C_dig j / ‖z‖ := hC_dig j (u + t)
            _ ≤ C_dig j / c_g j := div_le_div_of_nonneg_left (hC_dig_pos j).le (hc_g_pos j)
                ((by ring : c_g j = c_g j * (1 + 0)).le.trans
                  ((mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (u + t)])
                    (hc_g_pos j).le).trans (hc_g j (u + t))))
        have hz_ub : ‖z‖ ≤ C_g j * (1 + 2 * T) * (1 + |u|) := by
          have h1 : ‖z‖ ≤ C_g j * (1 + |u + t|) := by
            dsimp only [z, C_g]; rw [gammaArg_def]
            calc ‖(F.gammaScale j : ℂ) * (1 / 2 + Complex.I * ((u + t : ℝ) : ℂ)) +
                  F.gammaShift j‖
                ≤ F.gammaScale j * (1 / 2 + |u + t|) + ‖F.gammaShift j‖ := by
                  refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                    abs_of_pos (hF.gammaScale_pos j)]
                  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_)
                    (hF.gammaScale_pos j).le
                  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
                    show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
              _ ≤ (F.gammaScale j + ‖F.gammaShift j‖ + 1) * (1 + |u + t|) := by
                  nlinarith [(hF.gammaScale_pos j).le, norm_nonneg (F.gammaShift j),
                    abs_nonneg (u + t)]
          have h2 : 1 + |u + t| ≤ (1 + 2 * T) * (1 + |u|) := by
            nlinarith [abs_add_le u t, abs_nonneg u]
          exact h1.trans ((mul_le_mul_of_nonneg_left h2 (hC_g_pos j).le).trans_eq (by ring))
        have hz_lb : c_g j ≤ ‖z‖ := (by ring : c_g j = c_g j * (1 + 0)).le.trans
          ((mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (u + t)]) (hc_g_pos j).le).trans
            (hc_g j (u + t)))
        have habs_log : |Real.log ‖z‖| ≤
            |Real.log (C_g j)| + Real.log (1 + 2 * T) + |Real.log (c_g j)| + |u| := by
          rw [abs_le]; refine ⟨?_, ?_⟩
          · have hlow := Real.log_le_log (hc_g_pos j) hz_lb
            have := neg_abs_le (Real.log (c_g j))
            have := Real.log_nonneg (by linarith : 1 ≤ 1 + 2 * T)
            linarith [abs_nonneg (Real.log (C_g j)), abs_nonneg u]
          · have h1 := Real.log_le_log hz_pos hz_ub
            rw [Real.log_mul (mul_ne_zero (hC_g_pos j).ne' (by linarith)) (by positivity),
              Real.log_mul (hC_g_pos j).ne' (by linarith)] at h1
            have h2 : Real.log (1 + |u|) ≤ |u| :=
              (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
            linarith [le_abs_self (Real.log (C_g j)), abs_nonneg (Real.log (c_g j))]
        have hnorm_log : ‖Complex.log z‖ ≤
            (|Real.log (C_g j)| + Real.log (1 + 2 * T) + |Real.log (c_g j)| + 4) * (1 + |u|) := by
          have him : |(Complex.log z).im| ≤ Real.pi := by
            rw [Complex.log_im, abs_le]; exact ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
          have hnorm : ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
            have := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
            rw [Complex.log_re] at this; linarith
          have hpi4 := Real.pi_le_four
          nlinarith [abs_nonneg (Real.log (C_g j)), Real.log_nonneg (by linarith : 1 ≤ 1 + 2 * T),
            abs_nonneg (Real.log (c_g j)), abs_nonneg u]
        rw [gammaDigammaTerm_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hF.gammaScale_pos j)]
        have h1 : ‖Complex.digamma z‖ ≤ ‖Complex.digamma z - Complex.log z‖ + ‖Complex.log z‖ := by
          simpa using norm_add_le (Complex.digamma z - Complex.log z) (Complex.log z)
        have hconj : ‖Complex.digamma z + starRingEnd ℂ (Complex.digamma z)‖ ≤
            2 * (C_dig j / c_g j) + 2 *
              (|Real.log (C_g j)| + Real.log (1 + 2 * T) + |Real.log (c_g j)| + 4) *
                (1 + |u|) := by
          have := norm_add_conj_le (Complex.digamma z); linarith
        have hA_nn : 0 ≤ C_dig j / c_g j := div_nonneg (hC_dig_pos j).le (hc_g_pos j).le
        have h1u : 2 * (C_dig j / c_g j) ≤ 2 * (C_dig j / c_g j) * (1 + |u|) := by
          nlinarith [abs_nonneg u]
        calc F.gammaScale j * ‖Complex.digamma z + starRingEnd ℂ (Complex.digamma z)‖
            ≤ F.gammaScale j * (2 * (C_dig j / c_g j) + 2 *
                (|Real.log (C_g j)| + Real.log (1 + 2 * T) + |Real.log (c_g j)| + 4) *
                  (1 + |u|)) :=
              mul_le_mul_of_nonneg_left hconj (hF.gammaScale_pos j).le
          _ ≤ F.gammaScale j * (2 * (C_dig j / c_g j) * (1 + |u|) + 2 *
                (|Real.log (C_g j)| + Real.log (1 + 2 * T) + |Real.log (c_g j)| + 4) *
                  (1 + |u|)) :=
              mul_le_mul_of_nonneg_left (by linarith) (hF.gammaScale_pos j).le
          _ = _ := by ring
      exact (htri.trans (add_le_add hcond hsum_le)).trans_eq (by dsimp [B]; ring)
    exact (mul_le_mul_of_nonneg_left hbound_u (abs_nonneg _)).trans_eq (by ring)
  · have hEq : (fun u : ℝ ↦ B * |farmerFourier (μ : ℝ) (L * u)| * (1 + |u|)) =
        fun u : ℝ ↦ B * (|farmerFourier (μ : ℝ) (L * u)| * (1 + |u|)) := by ext u; ring
    rw [hEq]; exact (integrable_abs_farmerFourier_mul_one_add hμ hL).const_mul B
  · refine Filter.Eventually.of_forall fun u ↦ ?_
    exact (continuous_const.mul ((continuous_archimedeanLogDerivSum hF).comp
      (continuous_const.add continuous_id))).continuousOn

/-- Continuity of `t ↦ dirichletTerm F t L μ` on `ℝ` for `4 ≤ L`. -/
theorem continuous_dirichletTerm (F : SelbergLFunction) {L : ℝ} (hL : 4 ≤ L) (μ : ℝ) :
    Continuous fun t : ℝ ↦ dirichletTerm F t L μ := by
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hvanish : ∀ (t : ℝ) (m : ℕ), m ∉ Finset.Icc 2 ⌊Real.exp L⌋₊ →
      (F.genVonMangoldt m / ((m : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))) *
          (farmerKernel μ (Real.log (m : ℝ) / L) : ℂ) +
        (starRingEnd ℂ (F.genVonMangoldt m) / ((m : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (t : ℂ)))) *
          (farmerKernel μ (-Real.log (m : ℝ) / L) : ℂ) = 0 := fun t m hm ↦ by
    simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hm2 | hm_hi
    · interval_cases m <;> simp [F.genVonMangoldt_zero, F.genVonMangoldt_one]
    · have hexp_lt : Real.exp L < (m : ℝ) := Nat.lt_of_floor_lt hm_hi
      have hm_pos : (0 : ℝ) < (m : ℝ) := (Real.exp_pos L).trans hexp_lt
      have hdiv_gt : 1 < Real.log (m : ℝ) / L :=
        (one_lt_div (by linarith)).mpr ((Real.lt_log_iff_exp_lt hm_pos).mpr hexp_lt)
      have hk1 : farmerKernel μ (Real.log (m : ℝ) / L) = 0 :=
        farmerKernel_eq_zero_of_one_lt_abs (hdiv_gt.trans_le (le_abs_self _))
      have hk2 : farmerKernel μ (-Real.log (m : ℝ) / L) = 0 := by
        rw [show -Real.log (m : ℝ) / L = -(Real.log (m : ℝ) / L) by ring, farmerKernel_neg]
        exact farmerKernel_eq_zero_of_one_lt_abs (hdiv_gt.trans_le (le_abs_self _))
      simp [hk1, hk2]
  have heq : (fun t : ℝ ↦ dirichletTerm F t L μ) = fun t : ℝ ↦ (1 / (L : ℂ)) *
      ∑ m ∈ Finset.Icc 2 ⌊Real.exp L⌋₊,
        ((F.genVonMangoldt m / ((m : ℂ) ^ ((1 / 2 : ℂ) + Complex.I * (t : ℂ)))) *
            (farmerKernel μ (Real.log (m : ℝ) / L) : ℂ) +
          (starRingEnd ℂ (F.genVonMangoldt m) / ((m : ℂ) ^ ((1 / 2 : ℂ) - Complex.I * (t : ℂ)))) *
            (farmerKernel μ (-Real.log (m : ℝ) / L) : ℂ)) :=
    funext fun t ↦ by rw [dirichletTerm_def, tsum_eq_sum (hvanish t)]
  rw [heq]
  refine continuous_const.mul (continuous_finset_sum' _ fun m hm ↦ ?_)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
  have hm_re : 0 < (m : ℂ).re := by
    simp only [Complex.natCast_re, Nat.cast_pos]; have := (Finset.mem_Icc.mp hm).1; omega
  exact Continuous.add
    ((continuous_const.div (continuous_const.cpow (by fun_prop) (fun _ ↦ Or.inl hm_re))
      (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hm0))).mul continuous_const)
    ((continuous_const.div (continuous_const.cpow (by fun_prop) (fun _ ↦ Or.inl hm_re))
      (fun _ ↦ Complex.cpow_ne_zero_iff.mpr (Or.inl hm0))).mul continuous_const)

/-- Continuity of `t ↦ zeroSumTerm F t L (μ : ℝ) - zeroSumTerm G t L (μ : ℝ)` on `Set.Icc T (2 * T)`
under thin-prime agreement. -/
theorem continuousOn_zeroSumTerm_sub {F G : SelbergLFunction}
    (hF : F.IsSelbergClass) (hG : G.IsSelbergClass) {E : Set ℕ} {δ : ℝ}
    (hE : IsThinPrimeSet E δ) (hagree : ∀ p : ℕ, p.Prime → p ∉ E → F.coeff p = G.coeff p)
    {T L : ℝ} (hT : 0 ≤ T) (hL : 4 ≤ L) {μ : ℕ} (hμ : 3 ≤ μ) :
    ContinuousOn (fun t : ℝ ↦ zeroSumTerm F t L (μ : ℝ) - zeroSumTerm G t L (μ : ℝ))
      (Set.Icc T (2 * T)) := by
  have hL_pos : 0 < L := by linarith
  have hμ_real : (3 : ℝ) ≤ (μ : ℝ) := by exact_mod_cast hμ
  have heq : (fun t : ℝ ↦ zeroSumTerm F t L (μ : ℝ) - zeroSumTerm G t L (μ : ℝ)) =
      fun t : ℝ ↦ (archimedeanTerm F t L (μ : ℝ) - archimedeanTerm G t L (μ : ℝ)) -
        (dirichletTerm F t L (μ : ℝ) - dirichletTerm G t L (μ : ℝ)) :=
    funext fun t ↦ zeroSumTerm_sub_eq hF hG hE hagree t hL_pos hμ_real
  rw [heq]
  exact ((continuousOn_archimedeanTerm hF hT hL_pos hμ).sub
    (continuousOn_archimedeanTerm hG hT hL_pos hμ)).sub
    (((continuous_dirichletTerm F hL (μ : ℝ)).sub
      (continuous_dirichletTerm G hL (μ : ℝ))).continuousOn)

end

end Papers.arxiv_2101_02771
