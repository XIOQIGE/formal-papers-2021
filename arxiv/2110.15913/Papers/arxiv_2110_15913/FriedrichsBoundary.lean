module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15913.SelfAdjointExtensions
public import Papers.arxiv_2110_15913.SemiboundedTFAE

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Principal/Nonprincipal Boundary Frames and Asymptotic Boundary Values (Theorem 2.9)

This module formalizes Theorem 2.9 (`\lb{t2.13}`, `(2.22)`–`(2.25)`) of Gesztesy, Piorkowski, and
Stanfill (`arXiv:2110.15913v1`) under standard Lean axioms, together with its one-limit-circle
counterparts used in Sections 4 and 5.2:

1. **Patched principal/nonprincipal boundary frames (`(2.23)`)**: construction of real boundary
   frames `(v₁, v₂)` in `dom(T_max)` agreeing with `(û_a(λ₀, ·), u_a(λ₀, ·))` near `a` (and with
   `(û_b(λ₀, ·), u_b(λ₀, ·))` near `b` in the quasi-regular case).
2. **Asymptotic quotient characterizations (`(2.24)`–`(2.25)`, Theorem 2.9)**: for every
   `g ∈ dom(T_max)`, `g(x) / û_a(λ₀, x) → g̃(a)` and
   `(g(x) - g̃(a) û_a(λ₀, x)) / u_a(λ₀, x) → g̃'(a)` as `x ↓ a`, and symmetrically at `x ↑ b`.

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2110_15913

section PatchedFramesAndQuotients

variable {a b : EReal} {p q r : ℝ → ℝ}

private lemma coe_slMaxConj' (h : Hypothesis2_1 a b p q r) (f : (slMaxOp h).domain) :
    ((slMaxConj h f : (slMaxOp h).domain) : SLHilbert a b r) = conjLp (f : SLHilbert a b r) := by
  refine Lp.ext ?_
  have h0 := (slMaxRep_conj h f).1
  have hae : (fun t ↦ conj (slMaxRep0 h f t)) =ᵐ[slMeasure a b r]
      ((slMaxConj h f : (slMaxOp h).domain) : SLHilbert a b r) := by
    have hsub : (fun t ↦ conj (slMaxRep0 h f t)) =ᵐ[slMeasure a b r]
        slMaxRep0 h (slMaxConj h f) := by
      rw [ae_slMeasure_eq h]
      exact (ae_restrict_mem (MeasurableSet.openInterval a b)).mono fun t ht ↦ (h0 ht).symm
    exact hsub.trans (slMaxRep0_ae_eq h (slMaxConj h f))
  have hae_r : (fun t ↦ conj (slMaxRep0 h f t)) =ᵐ[slMeasure a b r]
      (conjLp (f : SLHilbert a b r) : ℝ → ℂ) := by
    filter_upwards [slMaxRep0_ae_eq h f, coeFn_conjLp (f : SLHilbert a b r)] with t ht1 ht2
    rw [ht1, ht2]
  exact hae.symm.trans hae_r

private lemma slMaxConj_half_add (h : Hypothesis2_1 a b p q r) (w : (slMaxOp h).domain) :
    slMaxConj h (((2 : ℂ)⁻¹) • (w + slMaxConj h w)) = ((2 : ℂ)⁻¹) • (w + slMaxConj h w) := by
  let v : (slMaxOp h).domain := ((2 : ℂ)⁻¹) • (w + slMaxConj h w)
  have h2 : conj ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by rw [map_inv₀, map_ofNat]
  refine Subtype.ext ?_
  change ((slMaxConj h v : (slMaxOp h).domain) : SLHilbert a b r) = (v : SLHilbert a b r)
  rw [coe_slMaxConj']; refine Lp.ext ?_
  filter_upwards [coeFn_conjLp (v : SLHilbert a b r),
    Lp.coeFn_smul ((2 : ℂ)⁻¹) ((w : SLHilbert a b r) + (slMaxConj h w : SLHilbert a b r)),
    Lp.coeFn_add (w : SLHilbert a b r) (slMaxConj h w : SLHilbert a b r),
    coe_slMaxConj' h w ▸ coeFn_conjLp (w : SLHilbert a b r)] with t ht1 ht2 ht3 ht4
  rw [ht1]
  change conj ((((2 : ℂ)⁻¹) • ((w : SLHilbert a b r) + (slMaxConj h w : SLHilbert a b r))) t) =
    (((2 : ℂ)⁻¹) • ((w : SLHilbert a b r) + (slMaxConj h w : SLHilbert a b r))) t
  rw [ht2, Pi.smul_apply, smul_eq_mul, ht3, Pi.add_apply, ht4]
  simp only [map_mul, map_add, Complex.conj_conj, h2]; ring

private lemma sym_real_slMaxOp_of_left_sol (h : Hypothesis2_1 a b p q r)
    (hLC : IsLimitCircleAtLeft a b p q r) {c lam : ℝ} (hc : c ∈ openInterval a b)
    {u₀ u₁ : ℝ → ℝ} (hu : IsRealSLHomSol a b p q r lam u₀ u₁) :
    ∃ v : (slMaxOp h).domain, slMaxConj h v = v ∧
      ∀ x ∈ openInterval a b, x ≤ c →
        slMaxRep0 h v x = (u₀ x : ℂ) ∧ slMaxRep1 h v x = (u₁ x : ℂ) := by
  obtain ⟨d, hd_cb⟩ := nonempty_openInterval hc.2
  have hd : d ∈ openInterval a b := ⟨hc.1.trans hd_cb.1, hd_cb.2⟩
  have hcd : c < d := EReal.coe_lt_coe_iff.mp hd_cb.1
  have hu_l2 : MemLp (fun t ↦ (u₀ t : ℂ)) 2 (slMeasure a c r) :=
    (memL2NearLeft_iff_memLp h hu.1.1.1 hc).mp (hLC (lam : ℂ) _ _ hu.1)
  have hTu_l2 : MemLp (fun t ↦ (lam : ℂ) * (u₀ t : ℂ)) 2 (slMeasure a c r) :=
    hu_l2.const_smul (lam : ℂ)
  obtain ⟨w, hwL, _⟩ := exists_slMaxOp_patch h hc hd hcd hu.1 hu_l2 hTu_l2
    (IsSLQuasiSol.zero a b p q r) MemLp.zero MemLp.zero
  refine ⟨((2 : ℂ)⁻¹) • (w + slMaxConj h w), slMaxConj_half_add h w, fun x hx hxc ↦ ?_⟩
  have hw_rep := hwL x hx hxc; have hc_rep := slMaxRep_conj h w
  have hadd := slMaxRep_add h w (slMaxConj h w)
  have hsm := slMaxRep_smul h ((2 : ℂ)⁻¹) (w + slMaxConj h w)
  refine ⟨?_, ?_⟩
  · rw [hsm.1 hx]; dsimp only; rw [hadd.1 hx]; dsimp only; rw [hc_rep.1 hx]; dsimp only
    rw [hw_rep.1, Complex.conj_ofReal]; ring
  · rw [hsm.2 hx]; dsimp only; rw [hadd.2 hx]; dsimp only; rw [hc_rep.2.1 hx]; dsimp only
    rw [hw_rep.2, Complex.conj_ofReal]; ring

private lemma sym_real_slMaxOp_of_two_sols (h : Hypothesis2_1 a b p q r)
    (hQR : IsQuasiRegular a b p q r) {c d lam : ℝ} (hc : c ∈ openInterval a b)
    (hd : d ∈ openInterval a b) (hcd : c < d) {uL₀ uL₁ uR₀ uR₁ : ℝ → ℝ}
    (huL : IsRealSLHomSol a b p q r lam uL₀ uL₁) (huR : IsRealSLHomSol a b p q r lam uR₀ uR₁) :
    ∃ v : (slMaxOp h).domain, slMaxConj h v = v ∧
      (∀ x ∈ openInterval a b, x ≤ c →
        slMaxRep0 h v x = (uL₀ x : ℂ) ∧ slMaxRep1 h v x = (uL₁ x : ℂ)) ∧
      (∀ x ∈ openInterval a b, d ≤ x →
        slMaxRep0 h v x = (uR₀ x : ℂ) ∧ slMaxRep1 h v x = (uR₁ x : ℂ)) := by
  obtain ⟨hLC_L, hLC_R⟩ := (isQuasiRegular_iff a b p q r).mp hQR
  have huL_l2 : MemLp (fun t ↦ (uL₀ t : ℂ)) 2 (slMeasure a c r) :=
    (memL2NearLeft_iff_memLp h huL.1.1.1 hc).mp (hLC_L (lam : ℂ) _ _ huL.1)
  have huR_l2 : MemLp (fun t ↦ (uR₀ t : ℂ)) 2 (slMeasure d b r) :=
    (memL2NearRight_iff_memLp h huR.1.1.1 hd).mp (hLC_R (lam : ℂ) _ _ huR.1)
  obtain ⟨w, hwL, hwR⟩ := exists_slMaxOp_patch h hc hd hcd huL.1 huL_l2
    (huL_l2.const_smul (lam : ℂ)) huR.1 huR_l2 (huR_l2.const_smul (lam : ℂ))
  have hc_rep := slMaxRep_conj h w
  have hadd := slMaxRep_add h w (slMaxConj h w)
  have hsm := slMaxRep_smul h ((2 : ℂ)⁻¹) (w + slMaxConj h w)
  refine ⟨((2 : ℂ)⁻¹) • (w + slMaxConj h w), slMaxConj_half_add h w,
    fun x hx hxc ↦ ?_, fun x hx hdx ↦ ?_⟩
  · have hw_rep := hwL x hx hxc
    refine ⟨?_, ?_⟩
    · rw [hsm.1 hx]; dsimp only; rw [hadd.1 hx]; dsimp only; rw [hc_rep.1 hx]; dsimp only
      rw [hw_rep.1, Complex.conj_ofReal]; ring
    · rw [hsm.2 hx]; dsimp only; rw [hadd.2 hx]; dsimp only; rw [hc_rep.2.1 hx]; dsimp only
      rw [hw_rep.2, Complex.conj_ofReal]; ring
  · have hw_rep := hwR x hx hdx
    refine ⟨?_, ?_⟩
    · rw [hsm.1 hx]; dsimp only; rw [hadd.1 hx]; dsimp only; rw [hc_rep.1 hx]; dsimp only
      rw [hw_rep.1, Complex.conj_ofReal]; ring
    · rw [hsm.2 hx]; dsimp only; rw [hadd.2 hx]; dsimp only; rw [hc_rep.2.1 hx]; dsimp only
      rw [hw_rep.2, Complex.conj_ofReal]; ring

/-- Construction of a real left-endpoint boundary frame `(v₁, v₂)` from a normalized left
principal/nonprincipal pair `(u_a(λ₀, ·), û_a(λ₀, ·))` when `τ` is limit circle at `a`. -/
theorem exists_principalLeftBoundaryFrame (h : Hypothesis2_1 a b p q r)
    (hLC : IsLimitCircleAtLeft a b p q r) {c lam₀ : ℝ} (hc : c ∈ openInterval a b)
    {uL₀ uL₁ uHatL₀ uHatL₁ : ℝ → ℝ}
    (hpL : IsPrincipalNonprincipalPairLeft a b p q r c lam₀ uL₀ uL₁ uHatL₀ uHatL₁) :
    ∃ v₁ v₂ : (slMaxOp h).domain, IsRealSLLeftBoundaryFrame h v₁ v₂ ∧
      ∀ x ∈ openInterval a b, x ≤ c →
        slMaxRep0 h v₁ x = (uHatL₀ x : ℂ) ∧ slMaxRep1 h v₁ x = (uHatL₁ x : ℂ) ∧
          slMaxRep0 h v₂ x = (uL₀ x : ℂ) ∧ slMaxRep1 h v₂ x = (uL₁ x : ℂ) := by
  obtain ⟨v₁, hv₁_c, hv₁_eq⟩ := sym_real_slMaxOp_of_left_sol h hLC hc hpL.2.1
  obtain ⟨v₂, hv₂_c, hv₂_eq⟩ := sym_real_slMaxOp_of_left_sol h hLC hc hpL.1
  have := rightFilter_neBot h.lt
  have hW12 : wronskianConjLeft h v₁ v₂ = 1 := by
    rw [wronskianConjLeft_eq, hv₁_c]
    refine tendsto_nhds_unique (tendsto_wronskianLeft h v₁ v₂) (tendsto_const_nhds.congr' ?_)
    filter_upwards [openInterval_mem_rightFilter hc.1] with t ht
    have htab : t ∈ openInterval a b := ⟨ht.1, ht.2.trans hc.2⟩
    have htc : t ≤ c := (EReal.coe_lt_coe_iff.mp ht.2).le
    rw [slWronskian_apply, (hv₁_eq t htab htc).1, (hv₁_eq t htab htc).2,
      (hv₂_eq t htab htc).1, (hv₂_eq t htab htc).2]
    exact_mod_cast (hpL.2.2.2.1 t htab).symm
  have hW_self (v : (slMaxOp h).domain) (hvc : slMaxConj h v = v) :
      wronskianConjLeft h v v = 0 := by
    rw [wronskianConjLeft_eq, hvc]
    exact tendsto_nhds_unique (tendsto_wronskianLeft h v v)
      (tendsto_const_nhds.congr fun t ↦ (slWronskian_self _ _ t).symm)
  exact ⟨v₁, v₂, ⟨⟨hW12, hW_self v₁ hv₁_c, hW_self v₂ hv₂_c⟩, hv₁_c, hv₂_c⟩, fun x hx hxc ↦
    ⟨(hv₁_eq x hx hxc).1, (hv₁_eq x hx hxc).2, (hv₂_eq x hx hxc).1, (hv₂_eq x hx hxc).2⟩⟩

/-- Construction of a real two-endpoint boundary frame `(v₁, v₂)` from normalized left and right
principal/nonprincipal pairs (`(2.23)` of `main.tex`) in the quasi-regular case. -/
theorem exists_principalBoundaryFrame (h : Hypothesis2_1 a b p q r)
    (hQR : IsQuasiRegular a b p q r) {c d lam₀ : ℝ} (hc : c ∈ openInterval a b)
    (hd : d ∈ openInterval a b) (hcd : c < d) {uL₀ uL₁ uHatL₀ uHatL₁ uR₀ uR₁ uHatR₀ uHatR₁ : ℝ → ℝ}
    (hpL : IsPrincipalNonprincipalPairLeft a b p q r c lam₀ uL₀ uL₁ uHatL₀ uHatL₁)
    (hpR : IsPrincipalNonprincipalPairRight a b p q r d lam₀ uR₀ uR₁ uHatR₀ uHatR₁) :
    ∃ v₁ v₂ : (slMaxOp h).domain, IsRealSLBoundaryFrame h v₁ v₂ ∧
      (∀ x ∈ openInterval a b, x ≤ c →
        slMaxRep0 h v₁ x = (uHatL₀ x : ℂ) ∧ slMaxRep1 h v₁ x = (uHatL₁ x : ℂ) ∧
          slMaxRep0 h v₂ x = (uL₀ x : ℂ) ∧ slMaxRep1 h v₂ x = (uL₁ x : ℂ)) ∧
      (∀ x ∈ openInterval a b, d ≤ x →
        slMaxRep0 h v₁ x = (uHatR₀ x : ℂ) ∧ slMaxRep1 h v₁ x = (uHatR₁ x : ℂ) ∧
          slMaxRep0 h v₂ x = (uR₀ x : ℂ) ∧ slMaxRep1 h v₂ x = (uR₁ x : ℂ)) := by
  obtain ⟨v₁, hv₁_c, hv₁_L, hv₁_R⟩ := sym_real_slMaxOp_of_two_sols h hQR hc hd hcd hpL.2.1 hpR.2.1
  obtain ⟨v₂, hv₂_c, hv₂_L, hv₂_R⟩ := sym_real_slMaxOp_of_two_sols h hQR hc hd hcd hpL.1 hpR.1
  have := rightFilter_neBot h.lt; have := leftFilter_neBot h.lt
  have hWL : wronskianConjLeft h v₁ v₂ = 1 := by
    rw [wronskianConjLeft_eq, hv₁_c]
    refine tendsto_nhds_unique (tendsto_wronskianLeft h v₁ v₂) (tendsto_const_nhds.congr' ?_)
    filter_upwards [openInterval_mem_rightFilter hc.1] with t ht
    have htab : t ∈ openInterval a b := ⟨ht.1, ht.2.trans hc.2⟩
    have htc : t ≤ c := (EReal.coe_lt_coe_iff.mp ht.2).le
    rw [slWronskian_apply, (hv₁_L t htab htc).1, (hv₁_L t htab htc).2,
      (hv₂_L t htab htc).1, (hv₂_L t htab htc).2]
    exact_mod_cast (hpL.2.2.2.1 t htab).symm
  have hWR : wronskianConjRight h v₁ v₂ = 1 := by
    rw [wronskianConjRight_eq, hv₁_c]
    refine tendsto_nhds_unique (tendsto_wronskianRight h v₁ v₂) (tendsto_const_nhds.congr' ?_)
    filter_upwards [openInterval_mem_leftFilter hd.2] with t ht
    have htab : t ∈ openInterval a b := ⟨hd.1.trans ht.1, ht.2⟩
    have hdt : d ≤ t := (EReal.coe_lt_coe_iff.mp ht.1).le
    rw [slWronskian_apply, (hv₁_R t htab hdt).1, (hv₁_R t htab hdt).2,
      (hv₂_R t htab hdt).1, (hv₂_R t htab hdt).2]
    exact_mod_cast (hpR.2.2.2.1 t htab).symm
  have hW_selfL (v : (slMaxOp h).domain) (hvc : slMaxConj h v = v) :
      wronskianConjLeft h v v = 0 := by
    rw [wronskianConjLeft_eq, hvc]
    exact tendsto_nhds_unique (tendsto_wronskianLeft h v v)
      (tendsto_const_nhds.congr fun t ↦ (slWronskian_self _ _ t).symm)
  have hW_selfR (v : (slMaxOp h).domain) (hvc : slMaxConj h v = v) :
      wronskianConjRight h v v = 0 := by
    rw [wronskianConjRight_eq, hvc]
    exact tendsto_nhds_unique (tendsto_wronskianRight h v v)
      (tendsto_const_nhds.congr fun t ↦ (slWronskian_self _ _ t).symm)
  exact ⟨v₁, v₂, ⟨⟨hWL, hWR, hW_selfL v₁ hv₁_c, hW_selfR v₁ hv₁_c,
      hW_selfL v₂ hv₂_c, hW_selfR v₂ hv₂_c⟩, hv₁_c, hv₂_c⟩,
    fun x hx hxc ↦ ⟨(hv₁_L x hx hxc).1, (hv₁_L x hx hxc).2,
      (hv₂_L x hx hxc).1, (hv₂_L x hx hxc).2⟩,
    fun x hx hdx ↦ ⟨(hv₁_R x hx hdx).1, (hv₁_R x hx hdx).2,
      (hv₂_R x hx hdx).1, (hv₂_R x hx hdx).2⟩⟩

private lemma ratio_principal_eq_integral_and_mono (h : Hypothesis2_1 a b p q r) {c lam₀ : ℝ}
    (_hc : c ∈ openInterval a b) {uL₀ uL₁ uHatL₀ uHatL₁ : ℝ → ℝ}
    (hpL : IsPrincipalNonprincipalPairLeft a b p q r c lam₀ uL₀ uL₁ uHatL₀ uHatL₁) :
    (∀ s x, s ∈ openInterval a b → x ∈ openInterval a b → s ≤ x → x ≤ c →
      uL₀ x / uHatL₀ x - uL₀ s / uHatL₀ s = ∫ t in s..x, (p t)⁻¹ * (uHatL₀ t)⁻¹ ^ 2) ∧
    (∀ t x, t ∈ openInterval a b → x ∈ openInterval a b → t ≤ x → x ≤ c →
      |uHatL₀ x / uL₀ x * uL₀ t| ≤ |uHatL₀ t|) := by
  have hderiv_sub : ∀ s x, s ∈ openInterval a b → x ∈ openInterval a b → s ≤ x → x ≤ c →
      uL₀ x / uHatL₀ x - uL₀ s / uHatL₀ s = ∫ t in s..x, (p t)⁻¹ * (uHatL₀ t)⁻¹ ^ 2 := by
    intro s x hs hx hsx hxc
    have hsub := Icc_subset_openInterval hs hx
    have hne : ∀ t ∈ Set.Icc s x, (uHatL₀ t : ℂ) ≠ 0 := fun t ht ↦
      Complex.ofReal_ne_zero.mpr (hpL.2.2.1 t (hsub ht) (ht.2.trans hxc)).2
    have hdu := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun t ↦ (uL₀ t : ℂ)) hsx (integrableOn_inv_p_mul_cont h hpL.1.1.1.2.1 hs hx)).mpr
        fun t ht ↦ by rw [← (hpL.1.1.1.2.2 s t hs (hsub ht) ht.1).2]; abel
    have hduH := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun t ↦ (uHatL₀ t : ℂ)) hsx (integrableOn_inv_p_mul_cont h hpL.2.1.1.1.2.1 hs hx)).mpr
        fun t ht ↦ by rw [← (hpL.2.1.1.1.2.2 s t hs (hsub ht) ht.1).2]; abel
    have hQ_ac : AbsolutelyContinuousOnInterval (fun t ↦ (uL₀ t : ℂ) / (uHatL₀ t : ℂ)) s x :=
      hdu.1.div (K := ℂ) hduH.1 fun t ht ↦ hne t (uIcc_of_le hsx ▸ ht)
    have hder : ∀ᵐ t, t ∈ Set.uIoc s x → HasDerivAt (fun τ ↦ (uL₀ τ : ℂ) / (uHatL₀ τ : ℂ))
        ((((p t)⁻¹ * (uHatL₀ t)⁻¹ ^ 2 : ℝ) : ℂ)) t := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdu.2,
        (ae_restrict_iff' measurableSet_Icc).mp hduH.2] with t ht1 ht2 hmem
      have ht_cc := Ioc_subset_Icc_self (uIoc_of_le hsx ▸ hmem)
      have hne_t := hne t ht_cc
      refine ((ht1 ht_cc).div (ht2 ht_cc) hne_t).congr_deriv ?_
      have hW : (uHatL₀ t : ℂ) * (uL₁ t : ℂ) - (uHatL₁ t : ℂ) * (uL₀ t : ℂ) = 1 := by
        exact_mod_cast hpL.2.2.2.1 t (hsub ht_cc)
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, inv_pow]
      field_simp [hne_t]; linear_combination (p t : ℂ)⁻¹ * hW
    have hibp := hQ_ac.integral_eq_sub_of_ae_hasDerivAt hder
    rw [intervalIntegral.integral_ofReal] at hibp
    exact Complex.ofReal_injective
      (by simpa [Complex.ofReal_sub, Complex.ofReal_div] using hibp.symm)
  refine ⟨hderiv_sub, fun t x ht hx htx hxc ↦ ?_⟩
  have hpos_ratio : ∀ y ∈ openInterval a b, y ≤ c → 0 < uL₀ y / uHatL₀ y := fun y hy hyc ↦ by
    have := rightFilter_neBot h.lt
    have ht0 : Tendsto (fun s ↦ uL₀ s / uHatL₀ s) (rightFilter a) (𝓝 0) :=
      hpL.2.2.2.2.1.tendsto_div_nhds_zero
    have hge : ∀ᶠ s in rightFilter a, 0 ≤ uL₀ y / uHatL₀ y - uL₀ s / uHatL₀ s := by
      filter_upwards [openInterval_mem_rightFilter hy.1] with s hs
      have hs_ab : s ∈ openInterval a b := ⟨hs.1, hs.2.trans hy.2⟩
      have hsy : s ≤ y := (EReal.coe_lt_coe_iff.mp hs.2).le
      rw [hderiv_sub s y hs_ab hy hsy hyc]
      refine intervalIntegral.integral_nonneg_of_ae_restrict hsy ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_openInterval hs_ab hy) h.ae_p_pos] with τ hpτ
      exact mul_nonneg (inv_pos.mpr hpτ).le (sq_nonneg _)
    have h0_le : 0 ≤ uL₀ y / uHatL₀ y - 0 :=
      ge_of_tendsto (tendsto_const_nhds.sub ht0) hge
    have hne0 : uL₀ y / uHatL₀ y ≠ 0 :=
      div_ne_zero (hpL.2.2.1 y hy hyc).1 (hpL.2.2.1 y hy hyc).2
    exact lt_of_le_of_ne (by linarith) hne0.symm
  have hle_tx : uL₀ t / uHatL₀ t ≤ uL₀ x / uHatL₀ x := by
    have hdiff := hderiv_sub t x ht hx htx hxc
    have hint_nn : 0 ≤ ∫ τ in t..x, (p τ)⁻¹ * (uHatL₀ τ)⁻¹ ^ 2 := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict htx ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_openInterval ht hx) h.ae_p_pos] with τ hpτ
      exact mul_nonneg (inv_pos.mpr hpτ).le (sq_nonneg _)
    linarith
  have hrx_pos := hpos_ratio x hx hxc
  have hrt_pos := hpos_ratio t ht (htx.trans hxc)
  have huHat_ne := (hpL.2.2.1 t ht (htx.trans hxc)).2
  have huL_x_ne := (hpL.2.2.1 x hx hxc).1
  have hrew : uHatL₀ x / uL₀ x * uL₀ t =
      ((uL₀ t / uHatL₀ t) / (uL₀ x / uHatL₀ x)) * uHatL₀ t := by
    field_simp [huHat_ne, huL_x_ne, (hpL.2.2.1 x hx hxc).2]
  rw [hrew, abs_mul, abs_of_pos (div_pos hrt_pos hrx_pos)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hrx_pos).mpr hle_tx)

/-- **Left-endpoint asymptotic boundary-value limits (`(2.24)`–`(2.25)`, one-LC version).**
Suppose `τ` is in the limit circle case at `a`, `(u_a(λ₀, ·), û_a(λ₀, ·))` is a normalized
principal/nonprincipal pair on `(a, c]`, and `(v₁, v₂)` agrees with `(û_a, u_a)` on `(a, c]`.
Then for every `g ∈ dom(T_max)`:
1. `bcVal1Left h v₂ g = -W(u_a, g)(a)` and `g(x) / û_a(λ₀, x) → bcVal1Left h v₂ g` as `x ↓ a`;
2. `bcVal2Left h v₁ g = W(û_a, g)(a)` and
   `(g(x) - bcVal1Left h v₂ g · û_a(λ₀, x)) / u_a(λ₀, x) → bcVal2Left h v₁ g` as `x ↓ a`. -/
theorem tendsto_bcValLeft_quotients (h : Hypothesis2_1 a b p q r)
    (hLC : IsLimitCircleAtLeft a b p q r) {c lam₀ : ℝ} (hc : c ∈ openInterval a b)
    {uL₀ uL₁ uHatL₀ uHatL₁ : ℝ → ℝ}
    (hpL : IsPrincipalNonprincipalPairLeft a b p q r c lam₀ uL₀ uL₁ uHatL₀ uHatL₁)
    {v₁ v₂ : (slMaxOp h).domain}
    (hv_eq : ∀ x ∈ openInterval a b, x ≤ c →
      slMaxRep0 h v₁ x = (uHatL₀ x : ℂ) ∧ slMaxRep1 h v₁ x = (uHatL₁ x : ℂ) ∧
        slMaxRep0 h v₂ x = (uL₀ x : ℂ) ∧ slMaxRep1 h v₂ x = (uL₁ x : ℂ))
    (g : (slMaxOp h).domain) :
    Tendsto (fun x ↦ -slWronskian (fun t ↦ (uL₀ t : ℂ)) (fun t ↦ (uL₁ t : ℂ))
        (slMaxRep0 h g) (slMaxRep1 h g) x) (rightFilter a) (𝓝 (bcVal1Left h v₂ g)) ∧
    Tendsto (fun x ↦ slWronskian (fun t ↦ (uHatL₀ t : ℂ)) (fun t ↦ (uHatL₁ t : ℂ))
        (slMaxRep0 h g) (slMaxRep1 h g) x) (rightFilter a) (𝓝 (bcVal2Left h v₁ g)) ∧
    Tendsto (fun x ↦ slMaxRep0 h g x / (uHatL₀ x : ℂ)) (rightFilter a) (𝓝 (bcVal1Left h v₂ g)) ∧
    Tendsto (fun x ↦ (slMaxRep0 h g x - bcVal1Left h v₂ g * (uHatL₀ x : ℂ)) / (uL₀ x : ℂ))
      (rightFilter a) (𝓝 (bcVal2Left h v₁ g)) := by
  let g₀ := slMaxRep0 h g; let g₁ := slMaxRep1 h g
  let W₁ : ℝ → ℂ := fun x ↦ -slWronskian (fun t ↦ (uL₀ t : ℂ)) (fun t ↦ (uL₁ t : ℂ)) g₀ g₁ x
  let W₂ : ℝ → ℂ := fun x ↦ slWronskian (fun t ↦ (uHatL₀ t : ℂ)) (fun t ↦ (uHatL₁ t : ℂ)) g₀ g₁ x
  have hW₁_lim : Tendsto W₁ (rightFilter a) (𝓝 (bcVal1Left h v₂ g)) := by
    rw [bcVal1Left_def]
    refine (tendsto_wronskianLeft h v₂ g).neg.congr' ?_
    filter_upwards [openInterval_mem_rightFilter hc.1] with x hx
    have hx_ab : x ∈ openInterval a b := ⟨hx.1, hx.2.trans hc.2⟩
    have hxc : x ≤ c := (EReal.coe_lt_coe_iff.mp hx.2).le
    obtain ⟨_, _, h20, h21⟩ := hv_eq x hx_ab hxc
    simp only [W₁, g₀, g₁, slWronskian_apply, h20, h21]
  have hW₂_lim : Tendsto W₂ (rightFilter a) (𝓝 (bcVal2Left h v₁ g)) := by
    rw [bcVal2Left_def]
    refine (tendsto_wronskianLeft h v₁ g).congr' ?_
    filter_upwards [openInterval_mem_rightFilter hc.1] with x hx
    have hx_ab : x ∈ openInterval a b := ⟨hx.1, hx.2.trans hc.2⟩
    have hxc : x ≤ c := (EReal.coe_lt_coe_iff.mp hx.2).le
    obtain ⟨h10, h11, _, _⟩ := hv_eq x hx_ab hxc
    simp only [W₂, g₀, g₁, slWronskian_apply, h10, h11]
  have hcramer : ∀ x ∈ openInterval a b,
      g₀ x = W₁ x * (uHatL₀ x : ℂ) + W₂ x * (uL₀ x : ℂ) := fun x hx ↦ by
    have hW : (uHatL₀ x : ℂ) * (uL₁ x : ℂ) - (uHatL₁ x : ℂ) * (uL₀ x : ℂ) = 1 := by
      exact_mod_cast hpL.2.2.2.1 x hx
    dsimp only [W₁, W₂, slWronskian_apply]
    linear_combination -g₀ x * hW
  have hquot1 : Tendsto (fun x ↦ g₀ x / (uHatL₀ x : ℂ)) (rightFilter a)
      (𝓝 (bcVal1Left h v₂ g)) := by
    have hratio0 : Tendsto (fun x : ℝ ↦ (uL₀ x : ℂ) / (uHatL₀ x : ℂ)) (rightFilter a) (𝓝 0) := by
      have h1 := (Complex.continuous_ofReal.tendsto 0).comp hpL.2.2.2.2.1.tendsto_div_nhds_zero
      exact h1.congr fun x ↦ Complex.ofReal_div (uL₀ x) (uHatL₀ x)
    have hcomb := hW₁_lim.add (hW₂_lim.mul hratio0)
    rw [mul_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [openInterval_mem_rightFilter hc.1] with x hx
    have hx_ab : x ∈ openInterval a b := ⟨hx.1, hx.2.trans hc.2⟩
    have huH_ne : (uHatL₀ x : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hpL.2.2.1 x hx_ab (EReal.coe_lt_coe_iff.mp hx.2).le).2
    rw [hcramer x hx_ab]
    field_simp [huH_ne]
  refine ⟨hW₁_lim, hW₂_lim, hquot1, ?_⟩
  obtain ⟨_, hmono_bound⟩ := ratio_principal_eq_integral_and_mono h hc hpL
  let F : ℝ → ℂ := fun t ↦ (lam₀ : ℂ) * g₀ t - (slMaxOp h g : SLHilbert a b r) t
  have huHat_l2 : MemLp (fun t ↦ (uHatL₀ t : ℂ)) 2 (slMeasure a c r) :=
    (memL2NearLeft_iff_memLp h hpL.2.1.1.1.1 hc).mp (hLC (lam₀ : ℂ) _ _ hpL.2.1.1)
  have hg₀_l2 : MemLp g₀ 2 (slMeasure a b r) :=
    (Lp.memLp (g : SLHilbert a b r)).ae_eq (slMaxRep0_ae_eq h g).symm
  have hsub_ac : openInterval a (c : EReal) ⊆ openInterval a b :=
    fun _ hx ↦ ⟨hx.1, hx.2.trans hc.2⟩
  have hhc : Hypothesis2_1 a c p q r := h.mono hc.1 le_rfl hc.2.le
  have hF_l2 : MemLp F 2 (slMeasure a c r) := by
    have hg_ac : MemLp g₀ 2 (slMeasure a c r) := by
      obtain ⟨hm, hi⟩ := (memLp_slMeasure_iff_integrableOn h).mp hg₀_l2
      exact (memLp_slMeasure_iff_integrableOn hhc).mpr ⟨hm.mono_set hsub_ac, hi.mono_set hsub_ac⟩
    have hTg_ac : MemLp (slMaxOp h g : SLHilbert a b r) 2 (slMeasure a c r) := by
      obtain ⟨hm, hi⟩ := (memLp_slMeasure_iff_integrableOn h).mp (Lp.memLp (slMaxOp h g))
      exact (memLp_slMeasure_iff_integrableOn hhc).mpr ⟨hm.mono_set hsub_ac, hi.mono_set hsub_ac⟩
    exact (hg_ac.const_smul (lam₀ : ℂ)).sub hTg_ac
  have hdom_int : IntegrableOn (fun t ↦ r t * |uHatL₀ t| * ‖F t‖) (openInterval a c) volume := by
    have hcs : Integrable (fun t ↦ ‖(uHatL₀ t : ℂ)‖ * ‖F t‖) (slMeasure a c r) :=
      huHat_l2.norm.integrable_mul hF_l2.norm
    have hrm : AEMeasurable (fun t ↦ ENNReal.ofReal (r t))
        (volume.restrict (openInterval a c)) :=
      hhc.aestronglyMeasurable_r.aemeasurable.ennreal_ofReal
    rw [slMeasure_def, integrable_withDensity_iff_integrable_smul₀' hrm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hcs
    refine hcs.congr ?_
    filter_upwards [hhc.ae_r_pos] with t hrt
    rw [smul_eq_mul, ENNReal.toReal_ofReal hrt.le, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  have hrem_tend0 : Tendsto (fun x : ℝ ↦ ∫ t in openInterval a x, r t * |uHatL₀ t| * ‖F t‖)
      (rightFilter a) (𝓝 0) := by
    let Φ : ℝ → ℝ := fun t ↦ r t * |uHatL₀ t| * ‖F t‖
    have hcg : (rightFilter a).IsCountablyGenerated := by
      induction a using EReal.rec with
      | bot => rw [rightFilter_bot]; infer_instance
      | coe a₀ => rw [rightFilter_coe]; infer_instance
      | top =>
        rw [rightFilter_def, show Set.Ioi (⊤ : EReal) = ∅ by ext; simp, nhdsWithin_empty,
          Filter.comap_bot]; infer_instance
    have hcov : AECover (volume.restrict (openInterval a c)) (rightFilter a)
        (fun d ↦ Set.Ioo d c) :=
      { ae_eventually_mem := (ae_restrict_mem (MeasurableSet.openInterval a c)).mono fun t ht ↦ by
          filter_upwards [openInterval_mem_rightFilter ht.1] with d hd
          exact ⟨EReal.coe_lt_coe_iff.mp hd.2, EReal.coe_lt_coe_iff.mp ht.2⟩
        measurableSet := fun _ ↦ measurableSet_Ioo }
    have hlim_Ioo := hcov.integral_tendsto_of_countably_generated hdom_int
    have hsub_lim := (tendsto_const_nhds (x := ∫ t in openInterval a c, Φ t)).sub hlim_Ioo
    rw [sub_self] at hsub_lim
    refine hsub_lim.congr' ?_
    filter_upwards [openInterval_mem_rightFilter hc.1] with x hx
    have hsub_ax : openInterval a (x : EReal) ⊆ openInterval a c :=
      fun _ ht ↦ ⟨ht.1, ht.2.trans hx.2⟩
    have hsub_xc : Set.Ioo x c ⊆ openInterval a c := fun _ ht ↦
      ⟨hx.1.trans (EReal.coe_lt_coe_iff.mpr ht.1), EReal.coe_lt_coe_iff.mpr ht.2⟩
    have hpart : openInterval a (c : EReal) = openInterval a x ∪ (Set.Ioo x c ∪ {x}) := by
      ext t; simp only [mem_openInterval_iff, mem_union, mem_Ioo, mem_singleton_iff]
      constructor
      · rintro ⟨ht1, ht2⟩
        rcases lt_trichotomy t x with hlt | rfl | hgt
        · exact Or.inl ⟨ht1, EReal.coe_lt_coe_iff.mpr hlt⟩
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl ⟨hgt, EReal.coe_lt_coe_iff.mp ht2⟩)
      · rintro (⟨ht1, ht2⟩ | ⟨ht1, ht2⟩ | rfl)
        · exact ⟨ht1, ht2.trans hx.2⟩
        · exact ⟨hx.1.trans (EReal.coe_lt_coe_iff.mpr ht1), EReal.coe_lt_coe_iff.mpr ht2⟩
        · exact hx
    have hdisj1 : Disjoint (openInterval a x) (Set.Ioo x c ∪ {x}) := by
      rw [Set.disjoint_left]; rintro t ⟨_, htx⟩ (⟨hxt, _⟩ | rfl)
      · exact lt_irrefl t ((EReal.coe_lt_coe_iff.mp htx).trans hxt)
      · exact lt_irrefl t (EReal.coe_lt_coe_iff.mp htx)
    have hdisj2 : Disjoint (Set.Ioo x c) {x} :=
      Set.disjoint_singleton_right.mpr fun hm ↦ lt_irrefl x hm.1
    have hΦx : IntegrableOn Φ {x} volume := integrableOn_singleton (hx := by simp)
    have hsplit : ∫ t in openInterval a c, Φ t =
        (∫ t in openInterval a x, Φ t) + ∫ t in Set.Ioo x c, Φ t := by
      rw [hpart, setIntegral_union hdisj1 (measurableSet_Ioo.union (MeasurableSet.singleton x))
          (hdom_int.mono_set hsub_ax) ((hdom_int.mono_set hsub_xc).union hΦx),
        setIntegral_union hdisj2 (MeasurableSet.singleton x) (hdom_int.mono_set hsub_xc) hΦx,
        integral_singleton]
      simp [measureReal_def, Φ]
    rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left hsub_xc, hsplit]
    ring
  have huL_l2 : MemLp (fun t ↦ (uL₀ t : ℂ)) 2 (slMeasure a c r) :=
    (memL2NearLeft_iff_memLp h hpL.1.1.1.1 hc).mp (hLC (lam₀ : ℂ) _ _ hpL.1.1)
  have huL_int : IntegrableOn (fun t ↦ r t * |uL₀ t| * ‖F t‖) (openInterval a c) volume := by
    have hcs : Integrable (fun t ↦ ‖(uL₀ t : ℂ)‖ * ‖F t‖) (slMeasure a c r) :=
      huL_l2.norm.integrable_mul hF_l2.norm
    have hrm : AEMeasurable (fun t ↦ ENNReal.ofReal (r t))
        (volume.restrict (openInterval a c)) :=
      hhc.aestronglyMeasurable_r.aemeasurable.ennreal_ofReal
    rw [slMeasure_def, integrable_withDensity_iff_integrable_smul₀' hrm
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hcs
    refine hcs.congr ?_
    filter_upwards [hhc.ae_r_pos] with t hrt
    rw [smul_eq_mul, ENNReal.toReal_ofReal hrt.le, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  have herr_tend0 : Tendsto (fun x ↦ (W₁ x - bcVal1Left h v₂ g) *
      ((uHatL₀ x : ℂ) / (uL₀ x : ℂ))) (rightFilter a) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hrem_tend0
    filter_upwards [openInterval_mem_rightFilter hc.1] with x hx
    have hx_ab : x ∈ openInterval a b := hsub_ac hx
    have hxc : x ≤ c := (EReal.coe_lt_coe_iff.mp hx.2).le
    have hsub_ax : openInterval a (x : EReal) ⊆ openInterval a c :=
      fun _ ht ↦ ⟨ht.1, ht.2.trans hx.2⟩
    have := rightFilter_neBot hx.1
    have hW_diff : ‖W₁ x - bcVal1Left h v₂ g‖ ≤ ∫ t in openInterval a x, r t * |uL₀ t| * ‖F t‖ := by
      have ht_norm : Tendsto (fun d ↦ ‖W₁ d - W₁ x‖) (rightFilter a)
          (𝓝 ‖bcVal1Left h v₂ g - W₁ x‖) := (hW₁_lim.sub tendsto_const_nhds).norm
      rw [norm_sub_rev] at ht_norm
      refine le_of_tendsto ht_norm ?_
      filter_upwards [openInterval_mem_rightFilter hx.1] with d hd
      have hd_ab : d ∈ openInterval a b := ⟨hd.1, (hd.2.trans hx.2).trans hc.2⟩
      have hdx : d ≤ x := (EReal.coe_lt_coe_iff.mp hd.2).le
      have hlag := slWronskian_sub_eq_integral h hpL.1.1 (isSLQuasiSol_slMaxRep h g) hd_ab hx_ab
      have hWd : W₁ d - W₁ x = ∫ t in d..x, (r t : ℂ) * (uL₀ t : ℂ) * F t := by
        have h1 : W₁ d - W₁ x = slWronskian (fun t ↦ (uL₀ t : ℂ)) (fun t ↦ (uL₁ t : ℂ)) g₀ g₁ x -
            slWronskian (fun t ↦ (uL₀ t : ℂ)) (fun t ↦ (uL₁ t : ℂ)) g₀ g₁ d := by
          dsimp only [W₁]; ring
        rw [h1, hlag]
        exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [F]; ring
      rw [hWd]
      refine (intervalIntegral.norm_integral_le_integral_norm hdx).trans ?_
      rw [intervalIntegral.integral_of_le hdx, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hsub_dx : Set.Ioo d x ⊆ openInterval a x := fun t ht ↦
        ⟨hd.1.trans (EReal.coe_lt_coe_iff.mpr ht.1), EReal.coe_lt_coe_iff.mpr ht.2⟩
      have hcongr_dx : (∫ t in Set.Ioo d x, ‖(r t : ℂ) * (uL₀ t : ℂ) * F t‖) =
          ∫ t in Set.Ioo d x, r t * |uL₀ t| * ‖F t‖ := by
        refine setIntegral_congr_ae measurableSet_Ioo ?_
        filter_upwards [(ae_restrict_iff' (MeasurableSet.openInterval a b)).mp h.ae_r_pos]
          with t hrt ht_oo
        have ht_ab : t ∈ openInterval a b := hsub_ac (hsub_ax (hsub_dx ht_oo))
        rw [norm_mul, norm_mul, Complex.norm_of_nonneg (hrt ht_ab).le,
          Complex.norm_real, Real.norm_eq_abs]
      rw [hcongr_dx]
      exact setIntegral_mono_set (huL_int.mono_set hsub_ax)
        ((ae_restrict_of_ae_restrict_of_subset (hsub_ax.trans hsub_ac) h.ae_r_pos).mono
          fun _ hrt ↦ mul_nonneg (mul_nonneg hrt.le (abs_nonneg _)) (norm_nonneg _))
        hsub_dx.eventuallySubset
    rw [norm_mul, ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    calc |uHatL₀ x / uL₀ x| * ‖W₁ x - bcVal1Left h v₂ g‖
        ≤ |uHatL₀ x / uL₀ x| * ∫ t in openInterval a x, r t * |uL₀ t| * ‖F t‖ :=
          mul_le_mul_of_nonneg_left hW_diff (abs_nonneg _)
      _ = ∫ t in openInterval a x, |uHatL₀ x / uL₀ x| * (r t * |uL₀ t| * ‖F t‖) :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ t in openInterval a x, r t * |uHatL₀ t| * ‖F t‖ := by
          refine integral_mono_ae ((huL_int.mono_set hsub_ax).const_mul _)
            (hdom_int.mono_set hsub_ax) ((ae_restrict_iff' (MeasurableSet.openInterval a x)).mpr ?_)
          filter_upwards [(ae_restrict_iff' (MeasurableSet.openInterval a b)).mp h.ae_r_pos]
            with t hrt ht
          have ht_ab : t ∈ openInterval a b := hsub_ac (hsub_ax ht)
          have htx : t ≤ x := (EReal.coe_lt_coe_iff.mp ht.2).le
          have hmb := hmono_bound t x ht_ab hx_ab htx hxc
          rw [abs_mul] at hmb
          have h1 : |uHatL₀ x / uL₀ x| * (r t * |uL₀ t| * ‖F t‖) =
              r t * (|uHatL₀ x / uL₀ x| * |uL₀ t|) * ‖F t‖ := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmb (hrt ht_ab).le) (norm_nonneg _)
  have hcomb2 := hW₂_lim.add herr_tend0
  rw [add_zero] at hcomb2
  refine hcomb2.congr' ?_
  filter_upwards [openInterval_mem_rightFilter hc.1] with x hx
  have hx_ab : x ∈ openInterval a b := hsub_ac hx
  have huL_ne : (uL₀ x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hpL.2.2.1 x hx_ab (EReal.coe_lt_coe_iff.mp hx.2).le).1
  change W₂ x + (W₁ x - bcVal1Left h v₂ g) * ((uHatL₀ x : ℂ) / (uL₀ x : ℂ)) =
    (g₀ x - bcVal1Left h v₂ g * (uHatL₀ x : ℂ)) / (uL₀ x : ℂ)
  rw [hcramer x hx_ab]
  field_simp [huL_ne]
  ring

/-- Reflection of an element `f ∈ dom(T_max)` under `x ↦ -x` into `dom(T_max(h.reflect))`. -/
theorem exists_slMaxOp_reflect (h : Hypothesis2_1 a b p q r) (f : (slMaxOp h).domain) :
    ∃ f_ref : (slMaxOp h.reflect).domain,
      (f_ref : SLHilbert (-b) (-a) (fun x ↦ r (-x))) = reflectHilbert a b r f ∧
      slMaxOp h.reflect f_ref = reflectHilbert a b r (slMaxOp h f) ∧
      ∀ x ∈ openInterval (-b) (-a),
        slMaxRep0 h.reflect f_ref x = slMaxRep0 h f (-x) ∧
        slMaxRep1 h.reflect f_ref x = -slMaxRep1 h f (-x) := by
  let U := reflectHilbert a b r
  let f_lp := U f
  let Tf_lp := U (slMaxOp h f)
  have hae_f : (fun x ↦ slMaxRep0 h f (-x)) =ᵐ[slMeasure (-b) (-a) (fun x ↦ r (-x))] f_lp :=
    ((measurePreserving_neg_slMeasure a b r).quasiMeasurePreserving.ae_eq_comp
      (slMaxRep0_ae_eq h f)).trans (coeFn_reflectHilbert a b r f).symm
  have hae_Tf : (fun x ↦ (slMaxOp h f : SLHilbert a b r) (-x)) =ᵐ[
      slMeasure (-b) (-a) (fun x ↦ r (-x))] Tf_lp :=
    (coeFn_reflectHilbert a b r (slMaxOp h f)).symm
  have hsol : IsSLQuasiSol (-b) (-a) (fun x ↦ p (-x)) (fun x ↦ q (-x)) (fun x ↦ r (-x))
      (fun x ↦ slMaxRep0 h f (-x)) (fun x ↦ -slMaxRep1 h f (-x)) Tf_lp :=
    (isSLQuasiSol_reflect h (isSLQuasiSol_slMaxRep h f)).congr_rhs h.reflect hae_Tf
  let f_ref : (slMaxOp h.reflect).domain := ⟨f_lp, (mem_slMaxOp_domain_iff h.reflect f_lp).mpr
    ⟨fun x ↦ slMaxRep0 h f (-x), fun x ↦ -slMaxRep1 h f (-x), Tf_lp, hsol, hae_f⟩⟩
  obtain ⟨h0, h1, hTf⟩ := eqOn_slMaxRep_of_isSLQuasiSol (g := f_ref) h.reflect hsol hae_f
  exact ⟨f_ref, rfl, hTf.symm, fun x hx ↦ ⟨(h0 hx).symm, (h1 hx).symm⟩⟩

private lemma tendsto_neg_leftFilter_rightFilter (b : EReal) :
    Tendsto Neg.neg (leftFilter b) (rightFilter (-b)) := by
  induction b using EReal.rec with
  | bot =>
    rw [leftFilter_def, show Set.Iio (⊥ : EReal) = ∅ by ext; simp, nhdsWithin_empty,
      Filter.comap_bot]
    exact tendsto_bot
  | coe b₀ =>
    rw [leftFilter_coe, ← EReal.coe_neg, rightFilter_coe]
    exact continuous_neg.continuousWithinAt.tendsto_nhdsWithin fun _ hx ↦ neg_lt_neg hx
  | top =>
    rw [leftFilter_top, EReal.neg_top, rightFilter_bot]
    exact Filter.tendsto_neg_atTop_atBot

/-- Endpoint reflection reverses the sign between `wronskianLeft h.reflect` and `wronskianRight h`.
-/
theorem wronskianLeft_reflect_eq_neg_wronskianRight (h : Hypothesis2_1 a b p q r)
    (f g : (slMaxOp h).domain) (f_ref g_ref : (slMaxOp h.reflect).domain)
    (hf : ∀ x ∈ openInterval (-b) (-a),
      slMaxRep0 h.reflect f_ref x = slMaxRep0 h f (-x) ∧
      slMaxRep1 h.reflect f_ref x = -slMaxRep1 h f (-x))
    (hg : ∀ x ∈ openInterval (-b) (-a),
      slMaxRep0 h.reflect g_ref x = slMaxRep0 h g (-x) ∧
      slMaxRep1 h.reflect g_ref x = -slMaxRep1 h g (-x)) :
    wronskianLeft h.reflect f_ref g_ref = -wronskianRight h f g := by
  have := leftFilter_neBot h.lt
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  have hten : Tendsto (slWronskian (slMaxRep0 h f) (slMaxRep1 h f) (slMaxRep0 h g) (slMaxRep1 h g))
      (leftFilter b) (𝓝 (-wronskianLeft h.reflect f_ref g_ref)) := by
    refine ((tendsto_wronskianLeft h.reflect f_ref g_ref).comp
      (tendsto_neg_leftFilter_rightFilter b)).neg.congr' ?_
    filter_upwards [openInterval_mem_leftFilter hc.2] with t ht
    have hnt : -t ∈ openInterval (-b) (-a) :=
      neg_mem_openInterval_reflect.mpr ⟨hc.1.trans ht.1, ht.2⟩
    simp only [Function.comp_apply, slWronskian_apply, (hf (-t) hnt).1, (hf (-t) hnt).2,
      (hg (-t) hnt).1, (hg (-t) hnt).2, neg_neg]
    ring
  linear_combination tendsto_nhds_unique (tendsto_wronskianRight h f g) hten

/-- **Right-endpoint asymptotic boundary-value limits (`(2.24)`–`(2.25)`, right-LC version).**
Suppose `τ` is in the limit circle case at `b`, `(u_b(λ₀, ·), û_b(λ₀, ·))` is a normalized
principal/nonprincipal pair on `[d, b)`, and `(v₁, v₂)` agrees with `(û_b, u_b)` on `[d, b)`.
Then for every `g ∈ dom(T_max)`:
1. `bcVal1Right h v₂ g = -W(u_b, g)(b)` and `g(x) / û_b(λ₀, x) → bcVal1Right h v₂ g` as `x ↑ b`;
2. `bcVal2Right h v₁ g = W(û_b, g)(b)` and
   `(g(x) - bcVal1Right h v₂ g · û_b(λ₀, x)) / u_b(λ₀, x) → bcVal2Right h v₁ g` as `x ↑ b`. -/
theorem tendsto_bcValRight_quotients (h : Hypothesis2_1 a b p q r)
    (hLC : IsLimitCircleAtRight a b p q r) {d lam₀ : ℝ} (hd : d ∈ openInterval a b)
    {uR₀ uR₁ uHatR₀ uHatR₁ : ℝ → ℝ}
    (hpR : IsPrincipalNonprincipalPairRight a b p q r d lam₀ uR₀ uR₁ uHatR₀ uHatR₁)
    {v₁ v₂ : (slMaxOp h).domain}
    (hv_eq : ∀ x ∈ openInterval a b, d ≤ x →
      slMaxRep0 h v₁ x = (uHatR₀ x : ℂ) ∧ slMaxRep1 h v₁ x = (uHatR₁ x : ℂ) ∧
        slMaxRep0 h v₂ x = (uR₀ x : ℂ) ∧ slMaxRep1 h v₂ x = (uR₁ x : ℂ))
    (g : (slMaxOp h).domain) :
    Tendsto (fun x ↦ -slWronskian (fun t ↦ (uR₀ t : ℂ)) (fun t ↦ (uR₁ t : ℂ))
        (slMaxRep0 h g) (slMaxRep1 h g) x) (leftFilter b) (𝓝 (bcVal1Right h v₂ g)) ∧
    Tendsto (fun x ↦ slWronskian (fun t ↦ (uHatR₀ t : ℂ)) (fun t ↦ (uHatR₁ t : ℂ))
        (slMaxRep0 h g) (slMaxRep1 h g) x) (leftFilter b) (𝓝 (bcVal2Right h v₁ g)) ∧
    Tendsto (fun x ↦ slMaxRep0 h g x / (uHatR₀ x : ℂ)) (leftFilter b) (𝓝 (bcVal1Right h v₂ g)) ∧
    Tendsto (fun x ↦ (slMaxRep0 h g x - bcVal1Right h v₂ g * (uHatR₀ x : ℂ)) / (uR₀ x : ℂ))
      (leftFilter b) (𝓝 (bcVal2Right h v₁ g)) := by
  obtain ⟨v₁_ref, _, _, hv₁_r⟩ := exists_slMaxOp_reflect h v₁
  obtain ⟨v₂_ref, _, _, hv₂_r⟩ := exists_slMaxOp_reflect h v₂
  obtain ⟨g_ref, _, _, hg_r⟩ := exists_slMaxOp_reflect h g
  have hLC_ref : IsLimitCircleAtLeft (-b) (-a) (fun x ↦ p (-x)) (fun x ↦ q (-x))
      (fun x ↦ r (-x)) := (isLimitCircleAtRight_iff_reflect h).mp hLC
  have hnd : -d ∈ openInterval (-b) (-a) := neg_mem_openInterval_reflect.mpr hd
  have hpL_ref := (isPrincipalNonprincipalPairRight_iff_reflect h d lam₀ uR₀ uR₁ uHatR₀ uHatR₁).mp
    hpR
  have hv_eq_ref : ∀ x ∈ openInterval (-b) (-a), x ≤ -d →
      slMaxRep0 h.reflect (-v₁_ref) x = ((-uHatR₀ (-x) : ℝ) : ℂ) ∧
      slMaxRep1 h.reflect (-v₁_ref) x = (uHatR₁ (-x) : ℂ) ∧
        slMaxRep0 h.reflect v₂_ref x = (uR₀ (-x) : ℂ) ∧
        slMaxRep1 h.reflect v₂_ref x = ((-uR₁ (-x) : ℝ) : ℂ) := fun x hx hxd ↦ by
    have hx_ab : -x ∈ openInterval a b := neg_mem_openInterval hx
    have hdx : d ≤ -x := by linarith
    obtain ⟨e10, e11, e20, e21⟩ := hv_eq (-x) hx_ab hdx
    have hneg_rep := slMaxRep_smul h.reflect (-1 : ℂ) v₁_ref
    have hn0 : slMaxRep0 h.reflect (-v₁_ref) x = -slMaxRep0 h.reflect v₁_ref x := by
      rw [← neg_one_smul ℂ v₁_ref, hneg_rep.1 hx]; simp
    have hn1 : slMaxRep1 h.reflect (-v₁_ref) x = -slMaxRep1 h.reflect v₁_ref x := by
      rw [← neg_one_smul ℂ v₁_ref, hneg_rep.2 hx]; simp
    rw [hn0, hn1, (hv₁_r x hx).1, (hv₁_r x hx).2, (hv₂_r x hx).1, (hv₂_r x hx).2,
      e10, e11, e20, e21]
    push_cast; exact ⟨rfl, neg_neg _, rfl, rfl⟩
  obtain ⟨_, _, hq1, hq2⟩ := tendsto_bcValLeft_quotients h.reflect hLC_ref hnd hpL_ref hv_eq_ref
    g_ref
  have hbc1 : bcVal1Left h.reflect v₂_ref g_ref = -bcVal1Right h v₂ g := by
    rw [bcVal1Left_def, bcVal1Right_def,
      wronskianLeft_reflect_eq_neg_wronskianRight h v₂ g v₂_ref g_ref hv₂_r hg_r, neg_neg]
  have hbc2 : bcVal2Left h.reflect (-v₁_ref) g_ref = bcVal2Right h v₁ g := by
    have hlin : wronskianLeft h.reflect (-v₁_ref) g_ref =
        -wronskianLeft h.reflect v₁_ref g_ref := by
      have := rightFilter_neBot h.reflect.lt
      refine tendsto_nhds_unique (tendsto_wronskianLeft h.reflect (-v₁_ref) g_ref)
        ((tendsto_wronskianLeft h.reflect v₁_ref g_ref).neg.congr' ?_)
      filter_upwards [openInterval_mem_rightFilter hnd.1] with t ht
      have htab : t ∈ openInterval (-b) (-a) := ⟨ht.1, ht.2.trans hnd.2⟩
      have hneg_rep := slMaxRep_smul h.reflect (-1 : ℂ) v₁_ref
      simp only [← neg_one_smul ℂ v₁_ref, slWronskian_apply, hneg_rep.1 htab, hneg_rep.2 htab]
      ring
    rw [bcVal2Left_def, bcVal2Right_def, hlin,
      wronskianLeft_reflect_eq_neg_wronskianRight h v₁ g v₁_ref g_ref hv₁_r hg_r, neg_neg]
  have hW₁_lim : Tendsto (fun x ↦ -slWronskian (fun t ↦ (uR₀ t : ℂ)) (fun t ↦ (uR₁ t : ℂ))
      (slMaxRep0 h g) (slMaxRep1 h g) x) (leftFilter b) (𝓝 (bcVal1Right h v₂ g)) := by
    rw [bcVal1Right_def]
    refine (tendsto_wronskianRight h v₂ g).neg.congr' ?_
    filter_upwards [openInterval_mem_leftFilter hd.2] with x hx
    obtain ⟨_, _, e20, e21⟩ := hv_eq x ⟨hd.1.trans hx.1, hx.2⟩ (EReal.coe_lt_coe_iff.mp hx.1).le
    simp only [slWronskian_apply, e20, e21]
  have hW₂_lim : Tendsto (fun x ↦ slWronskian (fun t ↦ (uHatR₀ t : ℂ)) (fun t ↦ (uHatR₁ t : ℂ))
      (slMaxRep0 h g) (slMaxRep1 h g) x) (leftFilter b) (𝓝 (bcVal2Right h v₁ g)) := by
    rw [bcVal2Right_def]
    refine (tendsto_wronskianRight h v₁ g).congr' ?_
    filter_upwards [openInterval_mem_leftFilter hd.2] with x hx
    obtain ⟨e10, e11, _, _⟩ := hv_eq x ⟨hd.1.trans hx.1, hx.2⟩ (EReal.coe_lt_coe_iff.mp hx.1).le
    simp only [slWronskian_apply, e10, e11]
  have hquot1 : Tendsto (fun x ↦ slMaxRep0 h g x / (uHatR₀ x : ℂ)) (leftFilter b)
      (𝓝 (bcVal1Right h v₂ g)) := by
    have hcomp := (hq1.comp (tendsto_neg_leftFilter_rightFilter b)).neg
    rw [hbc1, neg_neg] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [openInterval_mem_leftFilter hd.2] with x hx
    have hnx : -x ∈ openInterval (-b) (-a) :=
      neg_mem_openInterval_reflect.mpr ⟨hd.1.trans hx.1, hx.2⟩
    simp only [Function.comp_apply, (hg_r (-x) hnx).1, neg_neg, Complex.ofReal_neg, div_neg]
  have hquot2 : Tendsto (fun x ↦ (slMaxRep0 h g x - bcVal1Right h v₂ g * (uHatR₀ x : ℂ)) /
      (uR₀ x : ℂ)) (leftFilter b) (𝓝 (bcVal2Right h v₁ g)) := by
    have hcomp := hq2.comp (tendsto_neg_leftFilter_rightFilter b)
    rw [hbc1, hbc2] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [openInterval_mem_leftFilter hd.2] with x hx
    have hnx : -x ∈ openInterval (-b) (-a) :=
      neg_mem_openInterval_reflect.mpr ⟨hd.1.trans hx.1, hx.2⟩
    simp only [Function.comp_apply, (hg_r (-x) hnx).1, neg_neg, Complex.ofReal_neg]
    congr 1; ring
  exact ⟨hW₁_lim, hW₂_lim, hquot1, hquot2⟩

/-- **Theorem 2.9 (`\lb{t2.13}`, `(2.24)`–`(2.25)`)**: two-endpoint asymptotic quotient
characterizations of `g̃(a), g̃'(a), g̃(b), g̃'(b)` in the quasi-regular semibounded case. -/
theorem tendsto_bcVal_quotients_twoLC (h : Hypothesis2_1 a b p q r)
    (hQR : IsQuasiRegular a b p q r) {c d lam₀ : ℝ} (hc : c ∈ openInterval a b)
    (hd : d ∈ openInterval a b) {uL₀ uL₁ uHatL₀ uHatL₁ uR₀ uR₁ uHatR₀ uHatR₁ : ℝ → ℝ}
    (hpL : IsPrincipalNonprincipalPairLeft a b p q r c lam₀ uL₀ uL₁ uHatL₀ uHatL₁)
    (hpR : IsPrincipalNonprincipalPairRight a b p q r d lam₀ uR₀ uR₁ uHatR₀ uHatR₁)
    {v₁ v₂ : (slMaxOp h).domain}
    (hvL : ∀ x ∈ openInterval a b, x ≤ c →
      slMaxRep0 h v₁ x = (uHatL₀ x : ℂ) ∧ slMaxRep1 h v₁ x = (uHatL₁ x : ℂ) ∧
        slMaxRep0 h v₂ x = (uL₀ x : ℂ) ∧ slMaxRep1 h v₂ x = (uL₁ x : ℂ))
    (hvR : ∀ x ∈ openInterval a b, d ≤ x →
      slMaxRep0 h v₁ x = (uHatR₀ x : ℂ) ∧ slMaxRep1 h v₁ x = (uHatR₁ x : ℂ) ∧
        slMaxRep0 h v₂ x = (uR₀ x : ℂ) ∧ slMaxRep1 h v₂ x = (uR₁ x : ℂ))
    (g : (slMaxOp h).domain) :
    Tendsto (fun x ↦ slMaxRep0 h g x / (uHatL₀ x : ℂ)) (rightFilter a) (𝓝 (bcVal1Left h v₂ g)) ∧
    Tendsto (fun x ↦ (slMaxRep0 h g x - bcVal1Left h v₂ g * (uHatL₀ x : ℂ)) / (uL₀ x : ℂ))
      (rightFilter a) (𝓝 (bcVal2Left h v₁ g)) ∧
    Tendsto (fun x ↦ slMaxRep0 h g x / (uHatR₀ x : ℂ)) (leftFilter b) (𝓝 (bcVal1Right h v₂ g)) ∧
    Tendsto (fun x ↦ (slMaxRep0 h g x - bcVal1Right h v₂ g * (uHatR₀ x : ℂ)) / (uR₀ x : ℂ))
      (leftFilter b) (𝓝 (bcVal2Right h v₁ g)) := by
  obtain ⟨hLC_L, hLC_R⟩ := (isQuasiRegular_iff a b p q r).mp hQR
  obtain ⟨_, _, hL1, hL2⟩ := tendsto_bcValLeft_quotients h hLC_L hc hpL hvL g
  obtain ⟨_, _, hR1, hR2⟩ := tendsto_bcValRight_quotients h hLC_R hd hpR hvR g
  exact ⟨hL1, hL2, hR1, hR2⟩

end PatchedFramesAndQuotients

end Papers.arxiv_2110_15913

end
