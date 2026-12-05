module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shodai Kubota, "Subdifferential
   decomposition of 1D-regularized total variation with nonhomogeneous coefficients",
   arXiv:2104.10417, https://arxiv.org/abs/2104.10417. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10417.Defs
public import TauCeti.Analysis.Sobolev.W1p.ChainRule

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# One-Dimensional Sobolev Calculus on `(-L, L)`

This module provides reusable one-dimensional Sobolev, integration-by-parts, product/quotient,
and truncation (`W1p.posPart`) lemmas on `Ω = (-L, L)` for the canonical carriers `HSpace L`,
`VSpace L`, `V0Space L`, and `W11Space L` introduced in `Papers.arxiv_2104_10417.Defs`.

## Main declarations

* `Papers.arxiv_2104_10417.w1p_value_injective`, `wBeta_eq_of_value_eq`, `phiEps_eq_of_value_eq`:
  uniqueness of `W^{1,p}` representatives for a given value in `L^p` and evaluation formulas for
  `W_β` and `Φ_{α,β}^ε`.
* `Papers.arxiv_2104_10417.inner_hSpace_eq_integral`, `ae_abs_value_le_of_contRep_le`,
  `CoeffHypothesis.ae_alpha_nonneg`, `CoeffHypothesis.exists_ae_beta_bounds`: `L²` inner product and
  almost-everywhere bounds on `(-L, L)` inherited from continuous representatives on `[-L, L]`.
* `Papers.arxiv_2104_10417.integral_value_mul_gradient_eq_neg_of_mem_v0Space`,
  `exists_vSpace_of_weak_ibp`: integration by parts on `(-L, L)` and reconstruction of `H¹₀(-L, L)`
  fluxes from weak variational identities.
* `Papers.arxiv_2104_10417.exists_mul_vSpace`, `exists_div_vSpace_of_pos`, `posPartVSpace`:
  product rule, quotient rule by strictly positive `β ∈ H¹(-L, L)`, and positive-part truncation
  `[u]⁺` in `H¹(-L, L)` and `H¹₀(-L, L)`.

## Source correspondence

* `main.tex`:
  * Section 2 (`\label{ass01}`, `Remark \ref{Rem.W_bt}`, `Remark \ref{lem.op.ap}`):
    `CoeffHypothesis.ae_alpha_nonneg`, `CoeffHypothesis.exists_ae_beta_bounds`,
    `exists_vSpace_of_weak_ibp`.
  * Section 4 (`\eqref{claim4-12}`--`\eqref{claim4-13}`, `Claim #1`--`Claim #3`):
    `exists_mul_vSpace`, `exists_div_vSpace_of_pos`, `posPartVSpace`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_10417

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace Interval Topology

/-! ### Value Uniqueness and Functional Evaluation on `VSpace L` -/

section ValueUniqueness

/-- Two elements of `W^{1,p}(-L, L)` with the same value component are equal. -/
theorem w1p_value_injective {L : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u v : TauCeti.W1p volume (omegaInterval L) p}
    (h : TauCeti.W1p.value u = TauCeti.W1p.value v) : u = v := by
  have hsub0 : TauCeti.W1p.value (u - v) = 0 := by
    rw [← TauCeti.W1p.valueL_apply, map_sub, TauCeti.W1p.valueL_apply,
      TauCeti.W1p.valueL_apply, h, sub_self]
  have hval_ae : TauCeti.W1p.value (u - v) =ᵐ[volume.restrict (omegaInterval L)] 0 := by
    rw [hsub0]
    exact Lp.coeFn_zero ℝ p _
  have hgrad_ae : TauCeti.W1p.gradient (u - v) =ᵐ[volume.restrict (omegaInterval L)] 0 :=
    TauCeti.W1p.gradient_ae_eq_zero_of_value_ae_eq_zero (Omega := omegaInterval L) le_rfl hval_ae
  have hgrad0 : TauCeti.W1p.gradient (u - v) = 0 :=
    Lp.ext (hgrad_ae.trans (Lp.coeFn_zero ℝ p _).symm)
  have hsub0' : TauCeti.W1p.value (u - v) = TauCeti.W1p.value 0 :=
    hsub0.trans (by rw [← TauCeti.W1p.valueL_apply, map_zero])
  have hgrad0' : TauCeti.W1p.gradient (u - v) = TauCeti.W1p.gradient 0 :=
    hgrad0.trans (by rw [← TauCeti.W1p.gradientL_apply, map_zero])
  exact sub_eq_zero.1 (TauCeti.W1p.ext hsub0' hgrad0')

/-- Evaluation formula for `wBeta` when `θ = W1p.value u` with `u : VSpace L`. -/
theorem wBeta_eq_of_value_eq {L : ℝ} (β : VSpace L) {u : VSpace L} {θ : HSpace L}
    (hu : TauCeti.W1p.value u = θ) :
    wBeta β θ = (((1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
      TauCeti.W1p.value β x * (TauCeti.W1p.gradient u x) ^ 2 : ℝ) : EReal) := by
  have hex : ∃ v : VSpace L, TauCeti.W1p.value v = θ := ⟨u, hu⟩
  rw [wBeta_def, dite_eq_left hex]
  have hch : hex.choose = u := w1p_value_injective (hex.choose_spec.trans hu.symm)
  rw [hch]

/-- If `θ` admits no `VSpace L` representative, then `wBeta β θ = ⊤`. -/
theorem wBeta_eq_top_of_not_exists {L : ℝ} (β : VSpace L) {θ : HSpace L}
    (h : ¬ ∃ u : VSpace L, TauCeti.W1p.value u = θ) :
    wBeta β θ = ⊤ := by
  rw [wBeta_def, dite_eq_right h]

/-- Evaluation formula for `phiEps` when `θ = W1p.value u` with `u : VSpace L`. -/
theorem phiEps_eq_of_value_eq {L : ℝ} (α β : VSpace L) (ε : ℝ) {u : VSpace L} {θ : HSpace L}
    (hu : TauCeti.W1p.value u = θ) :
    phiEps α β ε θ = (((∫ x in Ioo (-L) L,
        TauCeti.W1p.value α x * fEps ε (TauCeti.W1p.gradient u x)) +
      (1 / 2 : ℝ) * ∫ x in Ioo (-L) L,
        TauCeti.W1p.value β x * (TauCeti.W1p.gradient u x) ^ 2 : ℝ) : EReal) := by
  have hex : ∃ v : VSpace L, TauCeti.W1p.value v = θ := ⟨u, hu⟩
  rw [phiEps_def, dite_eq_left hex]
  have hch : hex.choose = u := w1p_value_injective (hex.choose_spec.trans hu.symm)
  rw [hch]

/-- If `θ` admits no `VSpace L` representative, then `phiEps α β ε θ = ⊤`. -/
theorem phiEps_eq_top_of_not_exists {L : ℝ} (α β : VSpace L) (ε : ℝ) {θ : HSpace L}
    (h : ¬ ∃ u : VSpace L, TauCeti.W1p.value u = θ) :
    phiEps α β ε θ = ⊤ := by
  rw [phiEps_def, dite_eq_right h]

end ValueUniqueness

/-! ### `L²` Inner Product and Almost-Everywhere Bounds on `(-L, L)` -/

section BoundsAndInner

/-- The `HSpace L` inner product is the integral of the pointwise product on `(-L, L)`. -/
theorem inner_hSpace_eq_integral {L : ℝ} (f g : HSpace L) :
    ⟪f, g⟫_ℝ = ∫ x in Ioo (-L) L, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards with x
  simp [mul_comm]

/-- Pointwise a.e. bound on `W1p.value u` inherited from a supremum bound on `contRep hL u`. -/
theorem ae_abs_value_le_of_contRep_le {L : ℝ} (hL : 0 < L) (u : VSpace L) {M : ℝ}
    (hM : ∀ x : Icc (-L) L, |contRep hL u x| ≤ M) :
    ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |TauCeti.W1p.value u x| ≤ M := by
  have h1 : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.value u x = contRep hL u (projIcc (-L) L (neg_lt_self hL).le x) :=
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL (neg_lt_self hL) u
  filter_upwards [h1] with x hx
  simpa only [hx] using hM (projIcc (-L) L (neg_lt_self hL).le x)

/-- Under `CoeffHypothesis`, `0 ≤ W1p.value α x` almost everywhere on `(-L, L)`. -/
theorem CoeffHypothesis.ae_alpha_nonneg {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) :
    ∀ᵐ x ∂volume.restrict (Ioo (-L) L), 0 ≤ TauCeti.W1p.value α x := by
  have h1 : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.value α x = contRep hL α (projIcc (-L) L (neg_lt_self hL).le x) :=
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL (neg_lt_self hL) α
  filter_upwards [h1] with x hx
  simpa only [hx] using hcoeff.alpha_nonneg (projIcc (-L) L (neg_lt_self hL).le x)

/-- Under `CoeffHypothesis`, `0 ≤ W1p.value α x ≤ αmax` almost everywhere on `(-L, L)`. -/
theorem CoeffHypothesis.exists_ae_alpha_bounds {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) :
    ∃ αmax : ℝ, 0 ≤ αmax ∧ ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      0 ≤ TauCeti.W1p.value α x ∧ TauCeti.W1p.value α x ≤ αmax := by
  obtain ⟨αmax, hαmax_nn, hαmax⟩ := exists_contRep_abs_le hL α
  refine ⟨αmax, hαmax_nn, ?_⟩
  filter_upwards [hcoeff.ae_alpha_nonneg, ae_abs_value_le_of_contRep_le hL α hαmax]
    with x h0 hle
  exact ⟨h0, (abs_le.1 hle).2⟩

/-- Under `CoeffHypothesis`, `0 < βmin ≤ W1p.value β x ≤ βmax` almost everywhere on `(-L, L)`. -/
theorem CoeffHypothesis.exists_ae_beta_bounds {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) :
    ∃ βmin βmax : ℝ, 0 < βmin ∧ βmin ≤ βmax ∧
      ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        βmin ≤ TauCeti.W1p.value β x ∧ TauCeti.W1p.value β x ≤ βmax := by
  obtain ⟨βmin, hβmin_pos, hβmin⟩ := hcoeff.exists_beta_pos_min
  obtain ⟨βmax, _, hβmax⟩ := exists_contRep_abs_le hL β
  have hx0 : (0 : ℝ) ∈ Icc (-L) L := ⟨by linarith, by linarith⟩
  have hmin_le_max : βmin ≤ βmax :=
    (hβmin ⟨0, hx0⟩).trans ((le_abs_self _).trans (hβmax ⟨0, hx0⟩))
  have h1 : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.value β x = contRep hL β (projIcc (-L) L (neg_lt_self hL).le x) :=
    TauCeti.W1p.value_ae_eq_intervalRepresentativeL (neg_lt_self hL) β
  refine ⟨βmin, βmax, hβmin_pos, hmin_le_max, ?_⟩
  filter_upwards [h1] with x hx
  set p := projIcc (-L) L (neg_lt_self hL).le x
  have hb : βmin ≤ contRep hL β p ∧ contRep hL β p ≤ βmax :=
    ⟨hβmin p, (le_abs_self _).trans (hβmax p)⟩
  simpa only [hx] using hb

/-- Helper constructing an `HSpace L` element from an `L²`-integrable function on `(-L, L)`. -/
def toHSpace {L : ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo (-L) L))) : HSpace L :=
  hf.toLp f

/-- Almost-everywhere evaluation of `toHSpace hf`. -/
theorem toHSpace_ae_eq {L : ℝ} {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ioo (-L) L))) :
    toHSpace hf =ᵐ[volume.restrict (Ioo (-L) L)] f :=
  hf.coeFn_toLp

/-- Finite-measure `MemLp` from boundedness and `AEStronglyMeasurable` on `(-L, L)`. -/
theorem memLp_two_of_ae_abs_le {L : ℝ} {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo (-L) L))) (C : ℝ)
    (hC : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |f x| ≤ C) :
    MemLp f 2 (volume.restrict (Ioo (-L) L)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (-L) L)) := ⟨by simp⟩
  refine MemLp.of_bound hf C ?_
  filter_upwards [hC] with x hx
  simpa [Real.norm_eq_abs] using hx

/-- Product of a bounded measurable function and an `L²` function lies in `L²(-L, L)`. -/
theorem memLp_two_bdd_mul {L : ℝ} {a g : ℝ → ℝ}
    (ha : AEStronglyMeasurable a (volume.restrict (Ioo (-L) L))) (M : ℝ)
    (hM : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |a x| ≤ M)
    (hg : MemLp g 2 (volume.restrict (Ioo (-L) L))) :
    MemLp (fun x ↦ a x * g x) 2 (volume.restrict (Ioo (-L) L)) := by
  by_cases hL : (-L) < L
  · have : IsFiniteMeasure (volume.restrict (Ioo (-L) L)) := ⟨by simp⟩
    have hL_pos : 0 < L := by linarith
    have hne : (ae (volume.restrict (Ioo (-L) L))).NeBot :=
      ae_restrict_neBot.2 (by simp [hL_pos])
    obtain ⟨x₀, hx₀⟩ := hM.exists
    have hM0 : 0 ≤ M := (abs_nonneg (a x₀)).trans hx₀
    refine MemLp.of_le (hg.const_mul M) (ha.mul hg.aestronglyMeasurable) ?_
    filter_upwards [hM] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM0]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg (g x))
  · push Not at hL
    have h0 : volume.restrict (Ioo (-L) L) = 0 := by
      simp [Ioo_eq_empty_of_le hL]
    rw [h0]
    exact memLp_measure_zero

end BoundsAndInner

/-! ### Integration by Parts and Weak Derivative Reconstruction on `(-L, L)` -/

section IntegrationByParts

/-- Integration by parts on `(-L, L)` when the second factor `v` lies in `V0Space L`. -/
theorem integral_value_mul_gradient_eq_neg_of_mem_v0Space {L : ℝ} (hL : 0 < L)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u : TauCeti.W1p volume (omegaInterval L) p)
    {v : VSpace L} (hv : v ∈ V0Space L) :
    ∫ x in Ioo (-L) L, TauCeti.W1p.value u x * TauCeti.W1p.gradient v x =
      -∫ x in Ioo (-L) L, TauCeti.W1p.gradient u x * TauCeti.W1p.value v x := by
  have hab : -L < L := neg_lt_self hL
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab u v
  have hv_tr : TauCeti.W1p.intervalTraceL hab v = 0 :=
    (mem_v0Space_iff_bdryTrace_eq_zero hL v).1 hv
  rw [hv_tr] at hibp
  simp only [Prod.snd_zero, Prod.fst_zero, mul_zero, sub_self, zero_sub] at hibp
  have h1 : ∫ x in Ioo (-L) L, TauCeti.W1p.value u x * TauCeti.W1p.gradient v x =
      ∫ x in (-L)..L, TauCeti.W1p.intervalRepresentativeL hab u (projIcc (-L) L hab.le x) *
        TauCeti.W1p.gradient v x := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have h1_ae : ∀ᵐ x, x ∈ Ioo (-L) L →
        TauCeti.W1p.value u x =
          TauCeti.W1p.intervalRepresentativeL hab u (projIcc (-L) L hab.le x) :=
      (ae_restrict_iff' measurableSet_Ioo).1
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u)
    filter_upwards [h1_ae, volume.ae_ne L] with x hx hne2 hxI
    have hxI' : x ∈ Ioo (-L) L := ⟨hxI.1, lt_of_le_of_ne hxI.2 hne2⟩
    rw [hx hxI']
  have h2 : ∫ x in Ioo (-L) L, TauCeti.W1p.gradient u x * TauCeti.W1p.value v x =
      ∫ x in (-L)..L, TauCeti.W1p.gradient u x *
        TauCeti.W1p.intervalRepresentativeL hab v (projIcc (-L) L hab.le x) := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have h2_ae : ∀ᵐ x, x ∈ Ioo (-L) L →
        TauCeti.W1p.value v x =
          TauCeti.W1p.intervalRepresentativeL hab v (projIcc (-L) L hab.le x) :=
      (ae_restrict_iff' measurableSet_Ioo).1
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab v)
    filter_upwards [h2_ae, volume.ae_ne L] with x hx hne2 hxI
    have hxI' : x ∈ Ioo (-L) L := ⟨hxI.1, lt_of_le_of_ne hxI.2 hne2⟩
    rw [hx hxI']
  calc ∫ x in Ioo (-L) L, TauCeti.W1p.value u x * TauCeti.W1p.gradient v x
      = ∫ x in (-L)..L, TauCeti.W1p.intervalRepresentativeL hab u (projIcc (-L) L hab.le x) *
          TauCeti.W1p.gradient v x := h1
    _ = -∫ x in (-L)..L, TauCeti.W1p.gradient u x *
          TauCeti.W1p.intervalRepresentativeL hab v (projIcc (-L) L hab.le x) := hibp
    _ = -∫ x in Ioo (-L) L, TauCeti.W1p.gradient u x * TauCeti.W1p.value v x := by
          rw [← h2]

/-- Reconstruction of a zero-trace Sobolev flux `W ∈ V0Space L` with `W1p.value W = w` and
`W1p.gradient W = -g` from the variational identity `∫ w φ' = ∫ g φ` for all `φ : VSpace L`. -/
theorem exists_vSpace_of_weak_ibp {L : ℝ} (hL : 0 < L) (w g : HSpace L)
    (hibp : ∀ φ : VSpace L,
      ∫ x in Ioo (-L) L, w x * TauCeti.W1p.gradient φ x =
        ∫ x in Ioo (-L) L, g x * TauCeti.W1p.value φ x) :
    ∃ W : VSpace L,
      TauCeti.W1p.value W = w ∧
      TauCeti.W1p.gradient W = -g ∧
      W ∈ V0Space L := by
  have hab : -L < L := neg_lt_self hL
  have hweak_line : TauCeti.HasWeakLineDerivOn volume (omegaInterval L) (w : ℝ → ℝ)
      (fun x ↦ -g x) 1 := by
    have hw_int : IntegrableOn (w : ℝ → ℝ) ((omegaInterval L : Opens ℝ) : Set ℝ) volume :=
      (Lp.memLp w).integrable (by norm_num)
    have hg_int : IntegrableOn (fun x ↦ -g x) ((omegaInterval L : Opens ℝ) : Set ℝ) volume :=
      ((Lp.memLp g).integrable (by norm_num)).neg
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.2
      ⟨inferInstance, hw_int.locallyIntegrableOn, hg_int.locallyIntegrableOn, fun ψ ↦ ?_⟩
    let φ : VSpace L := TauCeti.W1p.ofTestFunctionₗ (mu := volume) (Omega := omegaInterval L)
      (p := 2) ψ
    have hφ_val : TauCeti.W1p.value φ =ᵐ[volume.restrict (Ioo (-L) L)] (ψ : ℝ → ℝ) := by
      rw [TauCeti.W1p.value_ofTestFunctionₗ]
      exact TauCeti.testFunctionLp_apply_ae 2 ψ
    have hφ_grad : TauCeti.W1p.gradient φ =ᵐ[volume.restrict (Ioo (-L) L)]
        fun x ↦ lineDeriv ℝ (ψ : ℝ → ℝ) x 1 := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae 2 ψ] with x hx
      rw [hx, gradient, lineDeriv]
      have h1 : (InnerProductSpace.toDual ℝ ℝ).symm (fderiv ℝ (ψ : ℝ → ℝ) x) =
          fderiv ℝ (ψ : ℝ → ℝ) x 1 := by
        apply (InnerProductSpace.toDual ℝ ℝ).injective
        ext
        simp [InnerProductSpace.toDual_apply_apply]
      rw [h1]
      simp only [smul_eq_mul, mul_one]
      rw [deriv_comp_const_add, add_zero]
      rfl
    have htest := hibp φ
    have hlhs : ∫ x in Ioo (-L) L, w x * TauCeti.W1p.gradient φ x =
        ∫ x, lineDeriv ℝ (ψ : ℝ → ℝ) x 1 • w x := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      have h1 : ∀ᵐ x ∂volume, x ∈ Ioo (-L) L →
          TauCeti.W1p.gradient φ x = lineDeriv ℝ (ψ : ℝ → ℝ) x 1 :=
        (ae_restrict_iff' measurableSet_Ioo).1 hφ_grad
      filter_upwards [h1] with x hx
      by_cases hxI : x ∈ Ioo (-L) L
      · rw [indicator_of_mem hxI, hx hxI, mul_comm, smul_eq_mul]
      · have h0 : lineDeriv ℝ (ψ : ℝ → ℝ) x 1 = 0 :=
          TauCeti.lineDeriv_of_notMem_tsupport (fun ht ↦ hxI (ψ.tsupport_subset ht)) 1
        simp [hxI, h0]
    have hrhs : ∫ x in Ioo (-L) L, g x * TauCeti.W1p.value φ x =
        -∫ x, (ψ : ℝ → ℝ) x • (-g x) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioo, ← MeasureTheory.integral_neg]
      refine integral_congr_ae ?_
      have h2 : ∀ᵐ x ∂volume, x ∈ Ioo (-L) L → TauCeti.W1p.value φ x = (ψ : ℝ → ℝ) x :=
        (ae_restrict_iff' measurableSet_Ioo).1 hφ_val
      filter_upwards [h2] with x hx
      by_cases hxI : x ∈ Ioo (-L) L
      · rw [indicator_of_mem hxI, hx hxI]; simp [smul_eq_mul, mul_comm]
      · have h0 : (ψ : ℝ → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun ht ↦ hxI (ψ.tsupport_subset ht)
        simp [hxI, h0]
    linarith
  have hweak_f : TauCeti.HasWeakFDerivOn volume (omegaInterval L) (w : ℝ → ℝ)
      (fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (-g x)) := by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsmul := hweak_line.smul_direction v
    have heq : (v • fun x : ℝ ↦ -g x) =
        fun x : ℝ ↦ (ContinuousLinearMap.toSpanSingleton ℝ (-g x)) v := by
      ext x; simp
    rw [heq, smul_eq_mul, mul_one] at hsmul
    exact hsmul
  have hg_span : MemLp (fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (-g x)) 2
      (volume.restrict (omegaInterval L)) := by
    have heq : (fun x : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ (-g x)) =
        fun x : ℝ ↦ (-g x) • ContinuousLinearMap.id ℝ ℝ := by
      ext x; simp
    rw [heq]
    refine MemLp.of_le ((Lp.memLp (g : HSpace L)).neg.norm.const_mul 1)
      ((Lp.memLp (g : HSpace L)).neg.aestronglyMeasurable.smul aestronglyMeasurable_const) ?_
    filter_upwards [Lp.coeFn_neg (g : HSpace L)] with _
    simp [norm_smul, ContinuousLinearMap.norm_id]
  obtain ⟨W, hW_val_ae, hW_grad_ae⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    (mu := volume) (Omega := omegaInterval L) (p := 2) (Lp.memLp w) hg_span hweak_f
  have hW_val : TauCeti.W1p.value W = w := Lp.ext hW_val_ae
  have hW_grad : TauCeti.W1p.gradient W = -g := by
    refine Lp.ext (hW_grad_ae.trans ?_)
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_neg g).symm
    filter_upwards with x
    exact (InnerProductSpace.toDual ℝ ℝ).symm_apply_apply (-g x)
  have hbdry_all : ∀ φ : VSpace L,
      (bdryTrace hL W).2 * (bdryTrace hL φ).2 -
        (bdryTrace hL W).1 * (bdryTrace hL φ).1 = 0 := by
    intro φ
    have h1 := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab W φ
    have hlhs : ∫ t in (-L)..L,
        TauCeti.W1p.intervalRepresentativeL hab W (projIcc (-L) L hab.le t) *
          TauCeti.W1p.gradient φ t =
        ∫ x in Ioo (-L) L, w x * TauCeti.W1p.gradient φ x := by
      rw [intervalIntegral.integral_of_le hab.le, ← integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have h1_ae : ∀ᵐ x, x ∈ Ioo (-L) L →
          TauCeti.W1p.value W x =
            TauCeti.W1p.intervalRepresentativeL hab W (projIcc (-L) L hab.le x) :=
        (ae_restrict_iff' measurableSet_Ioo).1
          (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab W)
      have h2_ae : ∀ᵐ x, x ∈ Ioo (-L) L → TauCeti.W1p.value W x = w x :=
        (ae_restrict_iff' measurableSet_Ioo).1 hW_val_ae
      filter_upwards [h1_ae, h2_ae, volume.ae_ne L] with x hx1 hx2 hne2 hx
      have hxI : x ∈ Ioo (-L) L := ⟨hx.1, lt_of_le_of_ne hx.2 hne2⟩
      rw [← hx1 hxI, hx2 hxI]
    have hrhs : ∫ t in (-L)..L,
        TauCeti.W1p.gradient W t *
          TauCeti.W1p.intervalRepresentativeL hab φ (projIcc (-L) L hab.le t) =
        -∫ x in Ioo (-L) L, g x * TauCeti.W1p.value φ x := by
      rw [intervalIntegral.integral_of_le hab.le, ← integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_neg]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have h1_ae : ∀ᵐ x, x ∈ Ioo (-L) L →
          TauCeti.W1p.value φ x =
            TauCeti.W1p.intervalRepresentativeL hab φ (projIcc (-L) L hab.le x) :=
        (ae_restrict_iff' measurableSet_Ioo).1
          (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab φ)
      have h2_ae : ∀ᵐ x, x ∈ Ioo (-L) L →
          TauCeti.W1p.gradient W x =
            (InnerProductSpace.toDual ℝ ℝ).symm (ContinuousLinearMap.toSpanSingleton ℝ (-g x)) :=
        (ae_restrict_iff' measurableSet_Ioo).1 hW_grad_ae
      filter_upwards [h1_ae, h2_ae, volume.ae_ne L] with x hx1 hx2 hne2 hx
      have hxI : x ∈ Ioo (-L) L := ⟨hx.1, lt_of_le_of_ne hx.2 hne2⟩
      have hg_x : TauCeti.W1p.gradient W x = -g x := by
        rw [hx2 hxI]
        exact (InnerProductSpace.toDual ℝ ℝ).symm_apply_apply (-g x)
      rw [← hx1 hxI, hg_x]
      ring
    have h1' : ∫ x in Ioo (-L) L, w x * TauCeti.W1p.gradient φ x =
        (bdryTrace hL W).2 * (bdryTrace hL φ).2 - (bdryTrace hL W).1 * (bdryTrace hL φ).1 -
          (-∫ x in Ioo (-L) L, g x * TauCeti.W1p.value φ x) := by
      rw [← hlhs, ← hrhs]
      exact h1
    have h2' := hibp φ
    linarith
  have : IsFiniteMeasure (volume.restrict (Ioo (-L) L)) := ⟨by simp⟩
  let c1' : TauCeti.W1p volume ⟨Ioo (-L) L, isOpen_Ioo⟩ 2 :=
    TauCeti.W1p.const (mu := volume) (Omega := ⟨Ioo (-L) L, isOpen_Ioo⟩) (p := 2) (1 : ℝ)
  let cx : VSpace L := TauCeti.W1p.intervalCoord (a := -L) (b := L) (p := 2)
  have h1 := hbdry_all c1'
  have h2 := hbdry_all cx
  have htr_const : bdryTrace hL c1' = (1, 1) := by
    change TauCeti.W1p.intervalTraceL hab c1' = (1, 1)
    rw [TauCeti.W1p.intervalTraceL_apply]
    ext <;> simp [c1', TauCeti.W1p.intervalRepresentativeL_const]
  have htr_coord : bdryTrace hL cx = (-L, L) := by
    rw [bdryTrace_def, TauCeti.W1p.intervalTraceL_intervalCoord hab]
  rw [htr_const] at h1
  rw [htr_coord] at h2
  simp only [mul_one] at h1
  have hbdry0 : bdryTrace hL W = 0 := by
    ext
    · simp only [Prod.fst_zero]
      nlinarith
    · simp only [Prod.snd_zero]
      nlinarith
  exact ⟨W, hW_val, hW_grad, (mem_v0Space_iff_bdryTrace_eq_zero hL W).2 hbdry0⟩

end IntegrationByParts

/-! ### Product Rule, Quotient Rule, and Positive-Part Truncation in `VSpace L` -/

section ProductQuotientPosPart

/-- Product of two elements `u, v : VSpace L` belongs to `VSpace L` with the Leibniz rule
`∂_x(u v) = u ∂_x v + ∂_x u v`, and lies in `V0Space L` if either factor lies in `V0Space L`. -/
theorem exists_mul_vSpace {L : ℝ} (hL : 0 < L) (u v : VSpace L) :
    ∃ uv : VSpace L,
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        TauCeti.W1p.value uv x = TauCeti.W1p.value u x * TauCeti.W1p.value v x) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        TauCeti.W1p.gradient uv x =
          TauCeti.W1p.value u x * TauCeti.W1p.gradient v x +
          TauCeti.W1p.gradient u x * TauCeti.W1p.value v x) ∧
      (∀ x : Icc (-L) L, contRep hL uv x = contRep hL u x * contRep hL v x) ∧
      ((u ∈ V0Space L ∨ v ∈ V0Space L) → uv ∈ V0Space L) := by
  have hab : -L < L := neg_lt_self hL
  obtain ⟨Mu, _, hMu⟩ := exists_contRep_abs_le hL u
  obtain ⟨Mv, _, hMv⟩ := exists_contRep_abs_le hL v
  let prodRep : ℝ → ℝ := fun x ↦
    contRep hL u (projIcc (-L) L hab.le x) * contRep hL v (projIcc (-L) L hab.le x)
  let gradFn : ℝ → ℝ := fun x ↦
    TauCeti.W1p.value u x * TauCeti.W1p.gradient v x +
    TauCeti.W1p.gradient u x * TauCeti.W1p.value v x
  have hval_ae : prodRep =ᵐ[volume.restrict (Ioo (-L) L)]
      fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.value v x := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab v] with x hxu hxv
    exact congrArg₂ (· * ·) hxu.symm hxv.symm
  have hgrad_mem : MemLp gradFn 2 (volume.restrict (Ioo (-L) L)) := by
    have h1 : MemLp (fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.gradient v x) 2
        (volume.restrict (Ioo (-L) L)) :=
      memLp_two_bdd_mul (Lp.aestronglyMeasurable (TauCeti.W1p.value u)) Mu
        (ae_abs_value_le_of_contRep_le hL u hMu) (Lp.memLp (TauCeti.W1p.gradient v))
    have h2 : MemLp (fun x ↦ TauCeti.W1p.value v x * TauCeti.W1p.gradient u x) 2
        (volume.restrict (Ioo (-L) L)) :=
      memLp_two_bdd_mul (Lp.aestronglyMeasurable (TauCeti.W1p.value v)) Mv
        (ae_abs_value_le_of_contRep_le hL v hMv) (Lp.memLp (TauCeti.W1p.gradient u))
    have heq : gradFn = fun x ↦
        TauCeti.W1p.value u x * TauCeti.W1p.gradient v x +
        TauCeti.W1p.value v x * TauCeti.W1p.gradient u x := by
      ext x; dsimp only [gradFn]; ring
    rw [heq]
    exact h1.add h2
  have hprod_ac : AbsolutelyContinuousOnInterval prodRep (-L) L :=
    (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u).mul
      (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab v)
  have hda_prod : ∀ᵐ x, x ∈ uIoc (-L) L → HasDerivAt prodRep (gradFn x) x := by
    have h1 : ∀ᵐ x, x ∈ Ioo (-L) L →
        TauCeti.W1p.value u x = contRep hL u (projIcc (-L) L hab.le x) :=
      (ae_restrict_iff' measurableSet_Ioo).1
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u)
    have h2 : ∀ᵐ x, x ∈ Ioo (-L) L →
        TauCeti.W1p.value v x = contRep hL v (projIcc (-L) L hab.le x) :=
      (ae_restrict_iff' measurableSet_Ioo).1
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab v)
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab u,
      TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab v,
      h1, h2, volume.ae_ne L] with x hdu hdv hxu hxv hne2 hx
    rw [uIoc_of_le hab.le] at hx
    have hxI : x ∈ Ioo (-L) L := ⟨hx.1, lt_of_le_of_ne hx.2 hne2⟩
    have hmul_d := (hdu (uIoc_of_le hab.le ▸ hx)).mul (hdv (uIoc_of_le hab.le ▸ hx))
    have heq_g : gradFn x =
        TauCeti.W1p.gradient u x * contRep hL v (projIcc (-L) L hab.le x) +
        contRep hL u (projIcc (-L) L hab.le x) * TauCeti.W1p.gradient v x := by
      dsimp only [gradFn]
      rw [hxu hxI, hxv hxI]
      ring
    rwa [heq_g]
  have hderiv_ae : deriv prodRep =ᵐ[volume.restrict (Ioo (-L) L)] gradFn := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    filter_upwards [hda_prod] with x hdx hxI
    exact (hdx (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hxI)).deriv
  obtain ⟨uv0, huv_val0, huv_grad0⟩ :=
    hprod_ac.exists_w1p_value_gradient_ae_eq (hgrad_mem.ae_eq hderiv_ae.symm)
  let uv : VSpace L := uv0
  have huv_val : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.value uv x = TauCeti.W1p.value u x * TauCeti.W1p.value v x :=
    huv_val0.trans hval_ae
  have huv_grad : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.gradient uv x = gradFn x :=
    huv_grad0.trans hderiv_ae
  have huv_rep : contRep hL uv =
      ⟨fun x : Icc (-L) L ↦ contRep hL u x * contRep hL v x,
        (contRep hL u).continuous.mul (contRep hL v).continuous⟩ := by
    rw [contRep_def]
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hab _ _).2
    exact huv_val0
  have huv_rep_eval : ∀ x : Icc (-L) L, contRep hL uv x = contRep hL u x * contRep hL v x :=
    fun x ↦ congrArg (fun f : C(Icc (-L) L, ℝ) ↦ f x) huv_rep
  refine ⟨uv, huv_val, huv_grad, huv_rep_eval, fun hor ↦ ?_⟩
  rw [mem_v0Space_iff_bdryTrace_eq_zero hL]
  have h1 : contRep hL uv ⟨-L, left_mem_Icc.2 hab.le⟩ = 0 := by
    rw [huv_rep_eval]
    rcases hor with hu0 | hv0
    · have htr := (mem_v0Space_iff_bdryTrace_eq_zero hL u).1 hu0
      rw [bdryTrace_def, TauCeti.W1p.intervalTraceL_apply hab u, ← contRep_def hL] at htr
      have htr1 : contRep hL u ⟨-L, left_mem_Icc.2 hab.le⟩ = 0 :=
        (congrArg Prod.fst htr).trans Prod.fst_zero
      rw [htr1, zero_mul]
    · have htr := (mem_v0Space_iff_bdryTrace_eq_zero hL v).1 hv0
      rw [bdryTrace_def, TauCeti.W1p.intervalTraceL_apply hab v, ← contRep_def hL] at htr
      have htr1 : contRep hL v ⟨-L, left_mem_Icc.2 hab.le⟩ = 0 :=
        (congrArg Prod.fst htr).trans Prod.fst_zero
      rw [htr1, mul_zero]
  have h2 : contRep hL uv ⟨L, right_mem_Icc.2 hab.le⟩ = 0 := by
    rw [huv_rep_eval]
    rcases hor with hu0 | hv0
    · have htr := (mem_v0Space_iff_bdryTrace_eq_zero hL u).1 hu0
      rw [bdryTrace_def, TauCeti.W1p.intervalTraceL_apply hab u, ← contRep_def hL] at htr
      have htr2 : contRep hL u ⟨L, right_mem_Icc.2 hab.le⟩ = 0 :=
        (congrArg Prod.snd htr).trans Prod.snd_zero
      rw [htr2, zero_mul]
    · have htr := (mem_v0Space_iff_bdryTrace_eq_zero hL v).1 hv0
      rw [bdryTrace_def, TauCeti.W1p.intervalTraceL_apply hab v, ← contRep_def hL] at htr
      have htr2 : contRep hL v ⟨L, right_mem_Icc.2 hab.le⟩ = 0 :=
        (congrArg Prod.snd htr).trans Prod.snd_zero
      rw [htr2, mul_zero]
  rw [bdryTrace_def, TauCeti.W1p.intervalTraceL_apply hab uv]
  ext
  · exact h1
  · exact h2

/-- Quotient of `u : VSpace L` by a strictly positive `β : VSpace L` belongs to `VSpace L` with
`∂_x(u / β) = (β ∂_x u - u ∂_x β) / β²`, and lies in `V0Space L` if `u ∈ V0Space L`. -/
theorem exists_div_vSpace_of_pos {L : ℝ} (hL : 0 < L) (u β : VSpace L)
    {βmin : ℝ} (hβmin_pos : 0 < βmin) (hβmin : ∀ x : Icc (-L) L, βmin ≤ contRep hL β x) :
    ∃ q : VSpace L,
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        TauCeti.W1p.value q x = TauCeti.W1p.value u x / TauCeti.W1p.value β x) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        TauCeti.W1p.gradient q x =
          (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x -
            TauCeti.W1p.value u x * TauCeti.W1p.gradient β x) /
          (TauCeti.W1p.value β x) ^ 2) ∧
      (∀ x : Icc (-L) L, contRep hL q x = contRep hL u x / contRep hL β x) ∧
      (u ∈ V0Space L → q ∈ V0Space L) := by
  have hab : -L < L := neg_lt_self hL
  obtain ⟨Mu, hMu0, hMu⟩ := exists_contRep_abs_le hL u
  have hβ_ae_min : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), βmin ≤ TauCeti.W1p.value β x := by
    have h1 : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        TauCeti.W1p.value β x = contRep hL β (projIcc (-L) L hab.le x) :=
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab β
    filter_upwards [h1] with x hx
    simpa only [hx] using hβmin (projIcc (-L) L hab.le x)
  let qRep : ℝ → ℝ := fun x ↦
    contRep hL u (projIcc (-L) L hab.le x) / contRep hL β (projIcc (-L) L hab.le x)
  let gradFn : ℝ → ℝ := fun x ↦
    (TauCeti.W1p.value β x * TauCeti.W1p.gradient u x -
      TauCeti.W1p.value u x * TauCeti.W1p.gradient β x) / (TauCeti.W1p.value β x) ^ 2
  have hval_ae : qRep =ᵐ[volume.restrict (Ioo (-L) L)]
      fun x ↦ TauCeti.W1p.value u x / TauCeti.W1p.value β x := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab β] with x hxu hxv
    exact congrArg₂ (· / ·) hxu.symm hxv.symm
  have hgrad_mem : MemLp gradFn 2 (volume.restrict (Ioo (-L) L)) := by
    have heq : gradFn = fun x ↦
        (TauCeti.W1p.value β x)⁻¹ * TauCeti.W1p.gradient u x -
        (TauCeti.W1p.value u x * ((TauCeti.W1p.value β x) ^ 2)⁻¹) * TauCeti.W1p.gradient β x := by
      ext x
      dsimp only [gradFn]
      field_simp
    rw [heq]
    have hinv_meas : AEStronglyMeasurable (fun x ↦ (TauCeti.W1p.value β x)⁻¹)
        (volume.restrict (Ioo (-L) L)) :=
      (Lp.aestronglyMeasurable (TauCeti.W1p.value β)).aemeasurable.inv.aestronglyMeasurable
    refine MemLp.sub ?_ ?_
    · refine memLp_two_bdd_mul hinv_meas βmin⁻¹ ?_ (Lp.memLp (TauCeti.W1p.gradient u))
      filter_upwards [hβ_ae_min] with x hx
      have hpos : 0 < TauCeti.W1p.value β x := lt_of_lt_of_le hβmin_pos hx
      rw [abs_inv, abs_of_pos hpos]
      exact inv_anti₀ hβmin_pos hx
    · have ha_meas : AEStronglyMeasurable
          (fun x ↦ TauCeti.W1p.value u x * ((TauCeti.W1p.value β x) ^ 2)⁻¹)
          (volume.restrict (Ioo (-L) L)) :=
        (Lp.aestronglyMeasurable (TauCeti.W1p.value u)).mul
          ((Lp.aestronglyMeasurable (TauCeti.W1p.value β)).pow
            2).aemeasurable.inv.aestronglyMeasurable
      refine memLp_two_bdd_mul ha_meas (Mu / βmin ^ 2) ?_ (Lp.memLp (TauCeti.W1p.gradient β))
      filter_upwards [ae_abs_value_le_of_contRep_le hL u hMu, hβ_ae_min] with x hxu hxβ
      have hpos : 0 < TauCeti.W1p.value β x := lt_of_lt_of_le hβmin_pos hxβ
      rw [← div_eq_mul_inv, abs_div, abs_pow, abs_of_pos hpos]
      exact div_le_div₀ hMu0 hxu (sq_pos_of_pos hβmin_pos)
        (sq_le_sq.2 (by rw [abs_of_pos hβmin_pos, abs_of_pos hpos]; exact hxβ))
  have hinv_ac : AbsolutelyContinuousOnInterval
      (fun x ↦ (contRep hL β (projIcc (-L) L hab.le x))⁻¹) (-L) L := by
    have hlip : LipschitzWith (Real.toNNReal (βmin⁻¹ ^ 2)) (fun t : ℝ ↦ (max t βmin)⁻¹) := by
      refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
      have hm1 : βmin ≤ max t₁ βmin := le_max_right _ _
      have hm2 : βmin ≤ max t₂ βmin := le_max_right _ _
      have hp1 : 0 < max t₁ βmin := lt_of_lt_of_le hβmin_pos hm1
      have hp2 : 0 < max t₂ βmin := lt_of_lt_of_le hβmin_pos hm2
      rw [Real.dist_eq, Real.dist_eq, inv_sub_inv hp1.ne' hp2.ne', abs_div,
        abs_of_pos (mul_pos hp1 hp2), div_le_iff₀ (mul_pos hp1 hp2),
        Real.coe_toNNReal _ (sq_nonneg _)]
      have hdiff : |max t₂ βmin - max t₁ βmin| ≤ |t₁ - t₂| := by
        rcases le_total t₁ βmin with h1 | h1 <;> rcases le_total t₂ βmin with h2 | h2
        · rw [max_eq_right h1, max_eq_right h2, sub_self, abs_zero]
          exact abs_nonneg _
        · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (sub_nonneg.2 h2)]
          linarith [le_abs_self (t₂ - t₁), abs_sub_comm t₁ t₂]
        · rw [max_eq_left h1, max_eq_right h2, abs_of_nonpos (sub_nonpos.2 h1)]
          linarith [le_abs_self (t₁ - t₂)]
        · rw [max_eq_left h1, max_eq_left h2, abs_sub_comm]
      have hprod : βmin ^ 2 ≤ max t₁ βmin * max t₂ βmin := by nlinarith
      have hinv_prod : 1 ≤ βmin⁻¹ ^ 2 * (max t₁ βmin * max t₂ βmin) := by
        rw [inv_pow, inv_mul_eq_div, one_le_div (sq_pos_of_pos hβmin_pos)]
        exact hprod
      nlinarith [abs_nonneg (t₁ - t₂)]
    have heq_on : EqOn
        ((fun t : ℝ ↦ (max t βmin)⁻¹) ∘
          (fun x ↦ TauCeti.W1p.intervalRepresentativeL hab β (projIcc (-L) L hab.le x)))
        (fun x ↦ (contRep hL β (projIcc (-L) L hab.le x))⁻¹)
        (uIcc (-L) L) := by
      rw [uIcc_of_le hab.le]
      intro x hx
      have hbx : βmin ≤ TauCeti.W1p.intervalRepresentativeL hab β ⟨x, hx⟩ := hβmin ⟨x, hx⟩
      simp only [Function.comp_apply, projIcc_of_mem hab.le hx, contRep_def, max_eq_left hbx]
    exact (hlip.comp_absolutelyContinuousOnInterval
      (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab β)).congr heq_on
  have hq_ac : AbsolutelyContinuousOnInterval qRep (-L) L := by
    have heq : qRep = fun x ↦ contRep hL u (projIcc (-L) L hab.le x) *
        (contRep hL β (projIcc (-L) L hab.le x))⁻¹ := by
      ext x; dsimp only [qRep]; rw [div_eq_mul_inv]
    rw [heq]
    exact (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL hab u).mul hinv_ac
  have hda_q : ∀ᵐ x, x ∈ uIoc (-L) L → HasDerivAt qRep (gradFn x) x := by
    have h1 : ∀ᵐ x, x ∈ Ioo (-L) L →
        TauCeti.W1p.value u x = contRep hL u (projIcc (-L) L hab.le x) :=
      (ae_restrict_iff' measurableSet_Ioo).1
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u)
    have h2 : ∀ᵐ x, x ∈ Ioo (-L) L →
        TauCeti.W1p.value β x = contRep hL β (projIcc (-L) L hab.le x) :=
      (ae_restrict_iff' measurableSet_Ioo).1
        (TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab β)
    filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab u,
      TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hab β,
      h1, h2, volume.ae_ne L] with x hdu hdβ hxu hxv hne2 hx
    rw [uIoc_of_le hab.le] at hx
    have hxI : x ∈ Ioo (-L) L := ⟨hx.1, lt_of_le_of_ne hx.2 hne2⟩
    set p := projIcc (-L) L hab.le x
    have hβ_pos : 0 < contRep hL β p := lt_of_lt_of_le hβmin_pos (hβmin p)
    have hdiv_d := HasDerivAt.div (hdu (uIoc_of_le hab.le ▸ hx))
      (hdβ (uIoc_of_le hab.le ▸ hx)) hβ_pos.ne'
    have heq_g : gradFn x =
        (TauCeti.W1p.gradient u x * contRep hL β p -
          contRep hL u p * TauCeti.W1p.gradient β x) / (contRep hL β p) ^ 2 := by
      dsimp only [gradFn]
      rw [hxu hxI, hxv hxI]
      ring
    rwa [heq_g]
  have hderiv_ae : deriv qRep =ᵐ[volume.restrict (Ioo (-L) L)] gradFn := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    filter_upwards [hda_q] with x hdx hxI
    exact (hdx (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self hxI)).deriv
  obtain ⟨q0, hq_val0, hq_grad0⟩ :=
    hq_ac.exists_w1p_value_gradient_ae_eq (hgrad_mem.ae_eq hderiv_ae.symm)
  let q : VSpace L := q0
  have hq_val : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.value q x = TauCeti.W1p.value u x / TauCeti.W1p.value β x :=
    hq_val0.trans hval_ae
  have hq_grad : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.gradient q x = gradFn x :=
    hq_grad0.trans hderiv_ae
  have hq_rep : contRep hL q =
      ⟨fun x : Icc (-L) L ↦ contRep hL u x / contRep hL β x,
        (contRep hL u).continuous.div (contRep hL β).continuous fun x ↦
          (lt_of_lt_of_le hβmin_pos (hβmin x)).ne'⟩ := by
    rw [contRep_def]
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hab _ _).2
    exact hq_val0
  have hq_rep_eval : ∀ x : Icc (-L) L, contRep hL q x = contRep hL u x / contRep hL β x :=
    fun x ↦ congrArg (fun f : C(Icc (-L) L, ℝ) ↦ f x) hq_rep
  refine ⟨q, hq_val, hq_grad, hq_rep_eval, fun hu0 ↦ ?_⟩
  rw [mem_v0Space_iff_bdryTrace_eq_zero hL]
  have htr := (mem_v0Space_iff_bdryTrace_eq_zero hL u).1 hu0
  rw [bdryTrace_def, TauCeti.W1p.intervalTraceL_apply hab u, ← contRep_def hL] at htr
  have htr1 : contRep hL u ⟨-L, left_mem_Icc.2 hab.le⟩ = 0 :=
    (congrArg Prod.fst htr).trans Prod.fst_zero
  have htr2 : contRep hL u ⟨L, right_mem_Icc.2 hab.le⟩ = 0 :=
    (congrArg Prod.snd htr).trans Prod.snd_zero
  have h1 : contRep hL q ⟨-L, left_mem_Icc.2 hab.le⟩ = 0 := by
    rw [hq_rep_eval, htr1, zero_div]
  have h2 : contRep hL q ⟨L, right_mem_Icc.2 hab.le⟩ = 0 := by
    rw [hq_rep_eval, htr2, zero_div]
  rw [bdryTrace_def, TauCeti.W1p.intervalTraceL_apply hab q]
  ext
  · exact h1
  · exact h2

/-- Positive-part truncation `u⁺ = TauCeti.W1p.posPart _ u : VSpace L` has continuous
representative `max (contRep u) 0`, weak derivative `1_{u > 0} ∂_x u`, and belongs to `V0Space L`
whenever `contRep u (-L) ≤ 0` and `contRep u L ≤ 0`. -/
def posPartVSpace {L : ℝ} (u : VSpace L) : VSpace L :=
  TauCeti.W1p.posPart (by norm_num) u

/-- Value of `posPartVSpace u` is `max (W1p.value u) 0` almost everywhere on `(-L, L)`. -/
theorem value_posPartVSpace_ae {L : ℝ} (u : VSpace L) :
    ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.value (posPartVSpace u) x = max (TauCeti.W1p.value u x) 0 := by
  rw [posPartVSpace, TauCeti.W1p.value_posPart]
  exact Lp.coeFn_posPart (TauCeti.W1p.value u)

/-- Weak gradient of `posPartVSpace u` is `{x | 0 < W1p.value u x}.indicator (W1p.gradient u)`
almost everywhere on `(-L, L)`. -/
theorem gradient_posPartVSpace_ae {L : ℝ} (u : VSpace L) :
    ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.gradient (posPartVSpace u) x =
        {x | 0 < TauCeti.W1p.value u x}.indicator (TauCeti.W1p.gradient u) x :=
  TauCeti.W1p.gradient_posPart_ae (by norm_num) u

/-- Continuous representative of `posPartVSpace u` is `x ↦ max (contRep hL u x) 0`. -/
theorem contRep_posPartVSpace {L : ℝ} (hL : 0 < L) (u : VSpace L) (x : Icc (-L) L) :
    contRep hL (posPartVSpace u) x = max (contRep hL u x) 0 := by
  have hab : -L < L := neg_lt_self hL
  have hae : ∀ᵐ t ∂volume.restrict (Ioo (-L) L),
      TauCeti.W1p.value (posPartVSpace u) t =
        max (contRep hL u (projIcc (-L) L hab.le t)) 0 := by
    filter_upwards [value_posPartVSpace_ae u,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab u] with t ht1 ht2
    exact ht1.trans (congrArg (fun z : ℝ ↦ max z 0) ht2)
  have hrep : contRep hL (posPartVSpace u) =
      ⟨fun y : Icc (-L) L ↦ max (contRep hL u y) 0,
        (contRep hL u).continuous.max continuous_const⟩ := by
    rw [contRep_def]
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hab _ _).2
    exact hae
  exact congrArg (fun f : C(Icc (-L) L, ℝ) ↦ f x) hrep

/-- If `contRep hL u` is nonpositive at both endpoints `±L`, then `posPartVSpace u ∈ V0Space L`. -/
theorem posPartVSpace_mem_v0Space {L : ℝ} (hL : 0 < L) {u : VSpace L}
    (hleft : contRep hL u ⟨-L, left_mem_Icc.2 (neg_lt_self hL).le⟩ ≤ 0)
    (hright : contRep hL u ⟨L, right_mem_Icc.2 (neg_lt_self hL).le⟩ ≤ 0) :
    posPartVSpace u ∈ V0Space L := by
  have h1 : contRep hL (posPartVSpace u) ⟨-L, left_mem_Icc.2 (neg_lt_self hL).le⟩ = 0 := by
    rw [contRep_posPartVSpace, max_eq_right hleft]
  have h2 : contRep hL (posPartVSpace u) ⟨L, right_mem_Icc.2 (neg_lt_self hL).le⟩ = 0 := by
    rw [contRep_posPartVSpace, max_eq_right hright]
  rw [mem_v0Space_iff_bdryTrace_eq_zero hL, bdryTrace_def,
    TauCeti.W1p.intervalTraceL_apply (neg_lt_self hL) (posPartVSpace u)]
  ext
  · exact h1
  · exact h2

end ProductQuotientPosPart

end Papers.arxiv_2104_10417

end
