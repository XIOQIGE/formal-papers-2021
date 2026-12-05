module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter I. Kogut, Olha P. Kupenko, Günter
   Leugering, "On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and
   Strong Interior Degeneration", arXiv:2103.08260, https://arxiv.org/abs/2103.08260, DOI:
   https://doi.org/10.1002/mma.7811. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08260.EnergySpace
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Weak Interior Degeneration, Flux Spaces `W²_a(Ω)` / `V²_a(Ω)`, and `Theorem 1.2.000`

This module formalizes the weak vs. strong interior degeneration dichotomy (`1/a ∈ L¹(Ω)` vs.
`1/a ∉ L¹(Ω)`), the intermediate spaces `V¹_a(Ω)` (`H¹_a(Ω) ≤ V¹_a(Ω) ≤ W¹_a(Ω)`), the second-order
flux predicate `HasW12Flux` (`a u_x ∈ W^{1,2}(Ω)`) together with the spaces `W²_a(Ω)` (`(1.0ab)`)
and `V²_a(Ω)` (`main.tex:551`), classical differentiability of `leftRep`/`rightRep` when
`a u_x ∈ W^{1,2}(Ω)`, and all claims of `Theorem \ref{Th 1.2.000}` (`main.tex:480-503`):
* `H¹_a(Ω) = W¹_a(Ω)`,
* `W^{1,2}(Ω) ↪ W¹_a(Ω)`,
* `W¹_a(Ω) ↪ W^{1,1}(Ω)` (with quantitative `L¹` estimates `main.tex:476-477`),
* `W¹_a(Ω) ↪↪ L¹(Ω)` compactly,
* continuous embedding of `W¹_a(Ω)` into `C(Ω̄, ℝ)` with absolute continuity on `[c, d]`,
* interior continuity `(1.0a)`, vanishing weighted trace `(1.0aa)`, and flux transmission `(1.0b)`.

## Source correspondence

* `main.tex`:
  * Weak and strong degeneration definitions (lines 467–471).
  * Quantitative `L¹` bounds (lines 475–478).
  * Theorem `\label{Th 1.2.000}` and equations `(1.0a)`, `(1.0aa)`, `(1.0ab)`, `(1.0b)`
    (lines 480–503).
  * Intermediate space `V¹_a(Ω)` and `V²_a(Ω)` (lines 536, 551).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Weak vs. strong degeneration and intermediate spaces `V¹_a(Ω)` -/

namespace DegenerateWeight

variable {D : SpatialDomain} (W : DegenerateWeight D)

/-- Weak interior degeneration in `(0.1b)`: `1/a ∈ L¹(Ω)` (`main.tex:469`). -/
def IsWeakDegeneration : Prop :=
  IntegrableOn (fun x ↦ (W.a x)⁻¹) D.omega

/-- Strong interior degeneration in `(0.1b)`: `1/a ∉ L¹(Ω)` (`main.tex:470`). -/
def IsStrongDegeneration : Prop :=
  ¬ IntegrableOn (fun x ↦ (W.a x)⁻¹) D.omega

lemma isWeakDegeneration_iff :
    W.IsWeakDegeneration ↔ IntegrableOn (fun x ↦ (W.a x)⁻¹) D.omega := by rfl

lemma isStrongDegeneration_iff :
    W.IsStrongDegeneration ↔ ¬ IntegrableOn (fun x ↦ (W.a x)⁻¹) D.omega := by rfl

lemma isWeakDegeneration_or_isStrongDegeneration :
    W.IsWeakDegeneration ∨ W.IsStrongDegeneration := by
  exact em (IntegrableOn (fun x ↦ (W.a x)⁻¹) D.omega)

end DegenerateWeight

/-- Closed intermediate space `V¹_a(Ω)` without boundary conditions satisfying
`H¹_a(Ω) ≤ V¹_a(Ω) ≤ W¹_a(Ω)` (`main.tex:536`). -/
structure V1aSpace (D : SpatialDomain) (W : DegenerateWeight D) where
  /-- Closed submodule of `WeightedH1Jet D W` representing `V¹_a(Ω)`. -/
  submodule : ClosedSubmodule ℝ (WeightedH1Jet D W)
  /-- Lower sandwich bound `H¹_a(Ω) ⊆ V¹_a(Ω)`. -/
  h1a_le : h1aSubmodule D W ≤ submodule
  /-- Upper sandwich bound `V¹_a(Ω) ⊆ W¹_a(Ω)`. -/
  le_w1a : submodule ≤ w1aSubmodule D W

namespace V1aSpace

variable (D : SpatialDomain) (W : DegenerateWeight D)

/-- Minimal intermediate space `V¹_a(Ω) = H¹_a(Ω)`. -/
@[expose] def ofH1a : V1aSpace D W where
  submodule := h1aSubmodule D W
  h1a_le := le_rfl
  le_w1a := h1aSubmodule_le_w1aSubmodule

/-- Maximal intermediate space `V¹_a(Ω) = W¹_a(Ω)`. -/
@[expose] def ofW1a : V1aSpace D W where
  submodule := w1aSubmodule D W
  h1a_le := h1aSubmodule_le_w1aSubmodule
  le_w1a := le_rfl

end V1aSpace

/-! ### Flux regularity `a u_x ∈ W^{1,2}(Ω)` and spaces `W²_a(Ω)`, `V²_a(Ω)` -/

/-- Second-order flux regularity condition `a u_x ∈ W^{1,2}(Ω)` from `(1.0ab)` and `V²_a(Ω)`
(`main.tex:495, 551`). -/
def HasW12Flux (D : SpatialDomain) (W : DegenerateWeight D) (u : WeightedH1Jet D W) : Prop :=
  ∃ F : W1p volume D.omegaOpens 2,
    (W1p.value F : ℝ → ℝ) =ᵐ[volume.restrict D.omega] fun x ↦ W.a x * u.deriv x

lemma hasW12Flux_iff {D : SpatialDomain} {W : DegenerateWeight D} (u : WeightedH1Jet D W) :
    HasW12Flux D W u ↔
      ∃ F : W1p volume D.omegaOpens 2,
        (W1p.value F : ℝ → ℝ) =ᵐ[volume.restrict D.omega] fun x ↦ W.a x * u.deriv x := by
  rfl

namespace HasW12Flux

variable {D : SpatialDomain} {W : DegenerateWeight D} {u v : WeightedH1Jet D W}

lemma zero : HasW12Flux D W 0 := by
  refine ⟨0, ?_⟩
  have h0d : (0 : WeightedH1Jet D W).deriv = 0 :=
    (WeightedH1Jet.derivL_apply (0 : WeightedH1Jet D W)).symm.trans
      (map_zero (WeightedH1Jet.derivL D W))
  rw [h0d]
  have hae0 : ((0 : Lp ℝ 2 (weightedMeasure D W)) : ℝ → ℝ) =ᵐ[volume.restrict D.omega] 0 :=
    (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le (Lp.coeFn_zero ℝ 2 _)
  have hF0 : (W1p.value (0 : W1p volume D.omegaOpens 2) : ℝ → ℝ) =ᵐ[volume.restrict D.omega] 0 := by
    rw [← W1p.valueL_apply, map_zero]
    exact Lp.coeFn_zero ℝ 2 (volume.restrict (D.omegaOpens : Set ℝ))
  filter_upwards [hF0, hae0] with x hx1 hx2
  dsimp only [Pi.zero_apply] at hx1 hx2
  rw [hx1, hx2, mul_zero]

lemma add (hu : HasW12Flux D W u) (hv : HasW12Flux D W v) : HasW12Flux D W (u + v) := by
  rcases hu with ⟨Fu, hFu⟩
  rcases hv with ⟨Fv, hFv⟩
  refine ⟨Fu + Fv, ?_⟩
  have hadd_der : ((u + v).deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
      (u.deriv : ℝ → ℝ) + (v.deriv : ℝ → ℝ) := by
    rw [WeightedH1Jet.deriv_add]
    exact (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le (Lp.coeFn_add _ _)
  filter_upwards [W1p.value_add_ae Fu Fv, hFu, hFv, hadd_der] with x hxF hxu hxv hxd
  simp only [Pi.add_apply] at hxF hxd ⊢
  rw [hxF, hxu, hxv, hxd, mul_add]

lemma smul (c : ℝ) (hu : HasW12Flux D W u) : HasW12Flux D W (c • u) := by
  rcases hu with ⟨Fu, hFu⟩
  refine ⟨c • Fu, ?_⟩
  have hsmul_der : ((c • u).deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
      c • (u.deriv : ℝ → ℝ) := by
    rw [WeightedH1Jet.deriv_smul]
    exact (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le (Lp.coeFn_smul c _)
  filter_upwards [W1p.value_smul_ae c Fu, hFu, hsmul_der] with x hxF hxu hxd
  simp only [Pi.smul_apply, smul_eq_mul] at hxF hxd ⊢
  rw [hxF, hxu, hxd]; ring

lemma neg (hu : HasW12Flux D W u) : HasW12Flux D W (-u) := by
  simpa using hu.smul (-1 : ℝ)

lemma sub (hu : HasW12Flux D W u) (hv : HasW12Flux D W v) : HasW12Flux D W (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

/-- Unique `W^{1,2}(Ω)` element representing the weighted flux `a u_x`. -/
def fluxW1p (hu : HasW12Flux D W u) : W1p volume D.omegaOpens 2 :=
  hu.choose

lemma fluxW1p_value_ae (hu : HasW12Flux D W u) :
    (W1p.value hu.fluxW1p : ℝ → ℝ) =ᵐ[volume.restrict D.omega] fun x ↦ W.a x * u.deriv x := by
  exact hu.choose_spec

lemma fluxW1p_unique (hu : HasW12Flux D W u) {F : W1p volume D.omegaOpens 2}
    (hF : (W1p.value F : ℝ → ℝ) =ᵐ[volume.restrict D.omega] fun x ↦ W.a x * u.deriv x) :
    F = hu.fluxW1p := by
  apply W1p.ext_value
  exact Lp.ext_iff.2 (hF.trans hu.fluxW1p_value_ae.symm)

/-- Weak derivative `(a u_x)_x ∈ L²(Ω)` of the weighted flux. -/
def fluxDeriv (hu : HasW12Flux D W u) : Lp ℝ 2 (volume.restrict D.omega) :=
  W1p.gradient hu.fluxW1p

lemma fluxDeriv_def (hu : HasW12Flux D W u) : hu.fluxDeriv = W1p.gradient hu.fluxW1p := by rfl

/-- Globally continuous extension `x ↦ (a u_x)(projIcc c d x)` of the canonical `C(Ω̄)`
representative of `a u_x ∈ W^{1,2}(Ω)`. -/
def fluxCont (hu : HasW12Flux D W u) (x : ℝ) : ℝ :=
  W1p.intervalRepresentativeL D.c_lt_d hu.fluxW1p (projIcc D.c D.d D.c_le_d x)

lemma fluxCont_def (hu : HasW12Flux D W u) (x : ℝ) :
    hu.fluxCont x =
      W1p.intervalRepresentativeL D.c_lt_d hu.fluxW1p (projIcc D.c D.d D.c_le_d x) := by
  rfl

lemma continuous_fluxCont (hu : HasW12Flux D W u) : Continuous hu.fluxCont := by
  unfold fluxCont
  exact (W1p.intervalRepresentativeL D.c_lt_d hu.fluxW1p).continuous.comp continuous_projIcc

lemma fluxCont_ae_eq (hu : HasW12Flux D W u) :
    hu.fluxCont =ᵐ[volume.restrict D.omega] fun x ↦ W.a x * u.deriv x := by
  have h1 := W1p.value_ae_eq_intervalRepresentativeL D.c_lt_d hu.fluxW1p
  exact h1.symm.trans hu.fluxW1p_value_ae

lemma absolutelyContinuousOnInterval_fluxCont (hu : HasW12Flux D W u) :
    AbsolutelyContinuousOnInterval hu.fluxCont D.c D.d := by
  exact W1p.absolutelyContinuousOnInterval_intervalRepresentativeL D.c_lt_d hu.fluxW1p

lemma ae_hasDerivAt_fluxCont (hu : HasW12Flux D W u) :
    ∀ᵐ t, t ∈ uIoc D.c D.d → HasDerivAt hu.fluxCont (hu.fluxDeriv t) t := by
  exact W1p.ae_hasDerivAt_intervalRepresentativeL D.c_lt_d hu.fluxW1p

lemma integral_fluxDeriv_eq_sub (hu : HasW12Flux D W u) {s t : ℝ}
    (hs : s ∈ D.omegaClosure) (ht : t ∈ D.omegaClosure) :
    ∫ r in s..t, hu.fluxDeriv r = hu.fluxCont t - hu.fluxCont s := by
  have h := W1p.integral_gradient_eq_intervalRepresentativeL_sub D.c_lt_d hu.fluxW1p
    ⟨s, hs⟩ ⟨t, ht⟩
  rw [fluxDeriv_def, fluxCont, fluxCont, projIcc_of_mem D.c_le_d ht, projIcc_of_mem D.c_le_d hs]
  exact h

lemma fluxW1p_add (hu : HasW12Flux D W u) (hv : HasW12Flux D W v) :
    (hu.add hv).fluxW1p = hu.fluxW1p + hv.fluxW1p := by
  symm
  refine (hu.add hv).fluxW1p_unique ?_
  have hadd_der : ((u + v).deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
      (u.deriv : ℝ → ℝ) + (v.deriv : ℝ → ℝ) := by
    rw [WeightedH1Jet.deriv_add]
    exact (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le (Lp.coeFn_add _ _)
  filter_upwards [W1p.value_add_ae hu.fluxW1p hv.fluxW1p, hu.fluxW1p_value_ae,
    hv.fluxW1p_value_ae, hadd_der] with x hxF hxu hxv hxd
  simp only [Pi.add_apply] at hxF hxd ⊢
  rw [hxF, hxu, hxv, hxd, mul_add]

lemma fluxW1p_smul (c : ℝ) (hu : HasW12Flux D W u) :
    (hu.smul c).fluxW1p = c • hu.fluxW1p := by
  symm
  refine (hu.smul c).fluxW1p_unique ?_
  have hsmul_der : ((c • u).deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
      c • (u.deriv : ℝ → ℝ) := by
    rw [WeightedH1Jet.deriv_smul]
    exact (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le (Lp.coeFn_smul c _)
  filter_upwards [W1p.value_smul_ae c hu.fluxW1p, hu.fluxW1p_value_ae, hsmul_der] with x hxF hxu hxd
  simp only [Pi.smul_apply, smul_eq_mul] at hxF hxd ⊢
  rw [hxF, hxu, hxd]; ring

lemma fluxDeriv_add (hu : HasW12Flux D W u) (hv : HasW12Flux D W v) :
    (hu.add hv).fluxDeriv = hu.fluxDeriv + hv.fluxDeriv := by
  change W1p.gradient (hu.add hv).fluxW1p = W1p.gradient hu.fluxW1p + W1p.gradient hv.fluxW1p
  rw [hu.fluxW1p_add hv, W1p.gradient_add]

lemma fluxDeriv_smul (c : ℝ) (hu : HasW12Flux D W u) :
    (hu.smul c).fluxDeriv = c • hu.fluxDeriv := by
  change W1p.gradient (hu.smul c).fluxW1p = c • W1p.gradient hu.fluxW1p
  rw [hu.fluxW1p_smul c, ← W1p.gradientL_apply, ← W1p.gradientL_apply, map_smul]

lemma fluxCont_add (hu : HasW12Flux D W u) (hv : HasW12Flux D W v) (x : ℝ) :
    (hu.add hv).fluxCont x = hu.fluxCont x + hv.fluxCont x := by
  let R := W1p.intervalRepresentativeL (p := 2) D.c_lt_d
  change R (hu.add hv).fluxW1p _ = R hu.fluxW1p _ + R hv.fluxW1p _
  have hF : (hu.add hv).fluxW1p = hu.fluxW1p + hv.fluxW1p := hu.fluxW1p_add hv
  have hm := R.map_add hu.fluxW1p hv.fluxW1p
  rw [hF]
  exact congrArg (fun g : C(Icc D.c D.d, ℝ) ↦ g (projIcc D.c D.d D.c_le_d x)) hm

lemma fluxCont_smul (c : ℝ) (hu : HasW12Flux D W u) (x : ℝ) :
    (hu.smul c).fluxCont x = c * hu.fluxCont x := by
  let R := W1p.intervalRepresentativeL (p := 2) D.c_lt_d
  change R (hu.smul c).fluxW1p _ = c * R hu.fluxW1p _
  have hF : (hu.smul c).fluxW1p = c • hu.fluxW1p := hu.fluxW1p_smul c
  have hm := R.map_smul c hu.fluxW1p
  rw [hF]
  exact congrArg (fun g : C(Icc D.c D.d, ℝ) ↦ g (projIcc D.c D.d D.c_le_d x)) hm

/-- On `Ω₀ = Ω \ {1}`, `u.deriv` agrees a.e. with `fluxCont x / a(x)`. -/
lemma deriv_ae_eq_fluxCont_div (hu : HasW12Flux D W u) :
    (u.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] fun x ↦ hu.fluxCont x / W.a x := by
  filter_upwards [hu.fluxCont_ae_eq, ae_restrict_mem measurableSet_Ioo,
    ae_mono Measure.restrict_le_self (volume.ae_ne (1 : ℝ))] with x hfx hx_om hx1
  have ha : W.a x ≠ 0 := (W.a_pos x (Ioo_subset_Icc_self hx_om) hx1).ne'
  rw [hfx, mul_div_cancel_left₀ _ ha]

/-- Classical formula for `leftRep` on `[c, 1)` when `a u_x ∈ W^{1,2}(Ω)`. -/
lemma leftRep_eq_integral_fluxCont_div (hu_w1a : u ∈ w1aSubmodule D W) (hu : HasW12Flux D W u)
    {x : ℝ} (hx : x ∈ D.omega1) :
    leftRep D W ⟨u, hu_w1a⟩ x =
      traceLeftL D W ⟨u, hu_w1a⟩ + ∫ s in D.c..x, hu.fluxCont s / W.a s := by
  rw [leftRep_def]
  congr 1
  rcases eq_or_lt_of_le hx.1 with hcx | hcx
  · subst hcx; simp
  · rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    exact hu.deriv_ae_eq_fluxCont_div.filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right (hx.2.le.trans D.one_lt_hd.le)) le_rfl))

/-- Classical formula for `rightRep` on `(1, d]` when `a u_x ∈ W^{1,2}(Ω)`. -/
lemma rightRep_eq_integral_fluxCont_div (hu_w1a : u ∈ w1aSubmodule D W) (hu : HasW12Flux D W u)
    {x : ℝ} (hx : x ∈ D.omega2) :
    rightRep D W ⟨u, hu_w1a⟩ x =
      traceRightL D W ⟨u, hu_w1a⟩ - ∫ s in x..D.d, hu.fluxCont s / W.a s := by
  rw [rightRep_def]
  congr 1
  rcases eq_or_lt_of_le hx.2 with rfl | hxd
  · simp
  · rw [intervalIntegral.integral_of_le hx.2, intervalIntegral.integral_of_le hx.2,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    exact hu.deriv_ae_eq_fluxCont_div.filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left (D.hc_lt_one.le.trans hx.1.le)) le_rfl))

/-- Pointwise classical derivative of `leftRep` on `(c, 1)` when `a u_x ∈ W^{1,2}(Ω)`. -/
lemma hasDerivAt_leftRep (hu_w1a : u ∈ w1aSubmodule D W) (hu : HasW12Flux D W u)
    {x : ℝ} (hx : x ∈ Ioo D.c 1) :
    HasDerivAt (leftRep D W ⟨u, hu_w1a⟩) (hu.fluxCont x / W.a x) x := by
  let b : ℝ := (x + 1) / 2
  have hxb : x < b := by dsimp only [b]; linarith [hx.2]
  have hb1 : b < 1 := by dsimp only [b]; linarith [hx.2]
  have hsub_cb : Icc D.c b ⊆ D.omegaClosure \ {1} := fun s hs ↦
    ⟨⟨hs.1, hs.2.trans (hb1.le.trans D.one_lt_hd.le)⟩, fun h ↦ by linarith [h ▸ hs.2, hb1]⟩
  have hg_cont : ContinuousOn (fun s ↦ hu.fluxCont s / W.a s) (Icc D.c b) :=
    hu.continuous_fluxCont.continuousOn.div
      (W.a_continuousOn.mono (hsub_cb.trans sdiff_subset))
      fun s hs ↦ (W.a_pos s (hsub_cb hs).1 (hsub_cb hs).2).ne'
  have hnhds : Icc D.c b ∈ 𝓝 x := Icc_mem_nhds hx.1 hxb
  have hd := (intervalIntegral.integral_hasDerivAt_right
    ((hg_cont.mono (Icc_subset_Icc_right hxb.le)).intervalIntegrable_of_Icc hx.1.le)
    (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (hg_cont.aestronglyMeasurable measurableSet_Icc) hnhds)
    (hg_cont.continuousAt hnhds)).const_add (traceLeftL D W ⟨u, hu_w1a⟩)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hxb] with s hs
  exact hu.leftRep_eq_integral_fluxCont_div hu_w1a ⟨hs.1.le, hs.2.trans hb1⟩

/-- Pointwise classical derivative of `rightRep` on `(1, d)` when `a u_x ∈ W^{1,2}(Ω)`. -/
lemma hasDerivAt_rightRep (hu_w1a : u ∈ w1aSubmodule D W) (hu : HasW12Flux D W u)
    {x : ℝ} (hx : x ∈ Ioo 1 D.d) :
    HasDerivAt (rightRep D W ⟨u, hu_w1a⟩) (hu.fluxCont x / W.a x) x := by
  let a : ℝ := (1 + x) / 2
  have ha1 : 1 < a := by dsimp only [a]; linarith [hx.1]
  have hax : a < x := by dsimp only [a]; linarith [hx.1]
  have hsub_ad : Icc a D.d ⊆ D.omegaClosure \ {1} := fun s hs ↦
    ⟨⟨(D.hc_lt_one.le.trans ha1.le).trans hs.1, hs.2⟩, fun h ↦ by linarith [h ▸ hs.1, ha1]⟩
  have hg_cont : ContinuousOn (fun s ↦ hu.fluxCont s / W.a s) (Icc a D.d) :=
    hu.continuous_fluxCont.continuousOn.div
      (W.a_continuousOn.mono (hsub_ad.trans sdiff_subset))
      fun s hs ↦ (W.a_pos s (hsub_ad hs).1 (hsub_ad hs).2).ne'
  have hnhds : Icc a D.d ∈ 𝓝 x := Icc_mem_nhds hax hx.2
  have hint_dx : IntervalIntegrable (fun s ↦ hu.fluxCont s / W.a s) volume D.d x :=
    ((hg_cont.mono (Icc_subset_Icc_left hax.le)).intervalIntegrable_of_Icc hx.2.le).symm
  have hd := (intervalIntegral.integral_hasDerivAt_right hint_dx
    (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (hg_cont.aestronglyMeasurable measurableSet_Icc) hnhds)
    (hg_cont.continuousAt hnhds)).const_add (traceRightL D W ⟨u, hu_w1a⟩)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hax hx.2] with s hs
  have heq := hu.rightRep_eq_integral_fluxCont_div hu_w1a ⟨ha1.trans hs.1, hs.2.le⟩
  rw [heq, intervalIntegral.integral_symm D.d s, sub_neg_eq_add]

lemma a_mul_deriv_leftRep (hu_w1a : u ∈ w1aSubmodule D W) (hu : HasW12Flux D W u)
    {x : ℝ} (hx : x ∈ Ioo D.c 1) :
    W.a x * deriv (leftRep D W ⟨u, hu_w1a⟩) x = hu.fluxCont x := by
  rw [(hu.hasDerivAt_leftRep hu_w1a hx).deriv]
  have ha : W.a x ≠ 0 :=
    (W.a_pos x ⟨hx.1.le, hx.2.le.trans D.one_lt_hd.le⟩ hx.2.ne).ne'
  exact mul_div_cancel₀ _ ha

lemma a_mul_deriv_rightRep (hu_w1a : u ∈ w1aSubmodule D W) (hu : HasW12Flux D W u)
    {x : ℝ} (hx : x ∈ Ioo 1 D.d) :
    W.a x * deriv (rightRep D W ⟨u, hu_w1a⟩) x = hu.fluxCont x := by
  rw [(hu.hasDerivAt_rightRep hu_w1a hx).deriv]
  have ha : W.a x ≠ 0 :=
    (W.a_pos x ⟨D.hc_lt_one.le.trans hx.1.le, hx.2.le⟩ hx.1.ne').ne'
  exact mul_div_cancel₀ _ ha

end HasW12Flux

/-- Submodule `W²_a(Ω) = { y ∈ W¹_a(Ω) : a y_x ∈ W^{1,2}(Ω) }` from `(1.0ab)` (`main.tex:495`). -/
@[expose] def w2aSubmodule (D : SpatialDomain) (W : DegenerateWeight D) :
    Submodule ℝ (WeightedH1Jet D W) where
  carrier := { u | u ∈ w1aSubmodule D W ∧ HasW12Flux D W u }
  zero_mem' := ⟨(w1aSubmodule D W).zero_mem, HasW12Flux.zero⟩
  add_mem' hu hv := ⟨(w1aSubmodule D W).add_mem hu.1 hv.1, hu.2.add hv.2⟩
  smul_mem' c _ hu := ⟨(w1aSubmodule D W).toSubmodule.smul_mem c hu.1, hu.2.smul c⟩

/-- Submodule `V²_a(Ω) = { y ∈ V¹_a(Ω) : a y_x ∈ W^{1,2}(Ω) }` (`main.tex:551`). -/
@[expose] def v2aSubmodule {D : SpatialDomain} {W : DegenerateWeight D} (V : V1aSpace D W) :
    Submodule ℝ (WeightedH1Jet D W) where
  carrier := { u | u ∈ V.submodule ∧ HasW12Flux D W u }
  zero_mem' := ⟨V.submodule.zero_mem, HasW12Flux.zero⟩
  add_mem' hu hv := ⟨V.submodule.add_mem hu.1 hv.1, hu.2.add hv.2⟩
  smul_mem' c _ hu := ⟨V.submodule.toSubmodule.smul_mem c hu.1, hu.2.smul c⟩

lemma mem_w2aSubmodule_iff {D : SpatialDomain} {W : DegenerateWeight D} (u : WeightedH1Jet D W) :
    u ∈ w2aSubmodule D W ↔ u ∈ w1aSubmodule D W ∧ HasW12Flux D W u := by rfl

lemma mem_v2aSubmodule_iff {D : SpatialDomain} {W : DegenerateWeight D} (V : V1aSpace D W)
    (u : WeightedH1Jet D W) :
    u ∈ v2aSubmodule V ↔ u ∈ V.submodule ∧ HasW12Flux D W u := by rfl

lemma v2aSubmodule_le_w2aSubmodule {D : SpatialDomain} {W : DegenerateWeight D}
    (V : V1aSpace D W) : v2aSubmodule V ≤ w2aSubmodule D W := by
  intro _ hu
  exact ⟨V.le_w1a hu.1, hu.2⟩

/-! ### `Theorem 1.2.000` (Weak interior degeneration `1/a ∈ L¹(Ω)`, `main.tex:473-503`) -/

section WeakDegenerationTheorem

variable {D : SpatialDomain} {W : DegenerateWeight D}

/-- Continuous linear embedding `W^{1,2}(Ω) ↪ W¹_a(Ω)` (`main.tex:483`). -/
def w12ToW1aL (D : SpatialDomain) (W : DegenerateWeight D) :
    W1p volume D.omegaOpens 2 →L[ℝ] W1a D W :=
  (WeightedH1Jet.ofW1pL D W).codRestrict (w1aSubmodule D W).toSubmodule ofW1pL_mem_w1aSubmodule

lemma w12ToW1aL_coe (u : W1p volume D.omegaOpens 2) :
    (w12ToW1aL D W u : WeightedH1Jet D W) = WeightedH1Jet.ofW1pL D W u := by rfl

lemma w12ToW1aL_injective (D : SpatialDomain) (W : DegenerateWeight D) :
    Function.Injective (w12ToW1aL D W) := by
  intro u v huv
  exact WeightedH1Jet.ofW1pL_injective (congrArg (fun w : W1a D W ↦ (w : WeightedH1Jet D W)) huv)

/-- Quantitative `L¹(Ω)` value bound (`main.tex:476`):
`∫_Ω |y| dx ≤ √|Ω| ‖y‖_{L²(Ω)} ≤ √|Ω| ‖y‖_a`. -/
theorem integral_abs_value_le_sqrt_len_mul_norm (y : WeightedH1Jet D W) :
    ∫ x in D.omega, |y.value x| ≤ Real.sqrt (D.d - D.c) * ‖y.value‖ ∧
      Real.sqrt (D.d - D.c) * ‖y.value‖ ≤ Real.sqrt (D.d - D.c) * ‖y‖ := by
  have : IsFiniteMeasure (volume.restrict D.omega) := isFiniteMeasure_restrict_omega D
  have h1 := Lp.integral_norm_le_mul_norm y.value
  have huniv : ((volume.restrict D.omega) univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
      Real.sqrt (D.d - D.c) := by
    rw [Measure.restrict_apply_univ, SpatialDomain.omega_def, Real.volume_Ioo,
      ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.2 D.c_le_d),
      show (1 - 1 / (2 : ℝ)) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [huniv] at h1
  refine ⟨?_, mul_le_mul_of_nonneg_left y.norm_value_le (Real.sqrt_nonneg _)⟩
  simpa only [Real.norm_eq_abs] using h1

/-- Quantitative `L¹(Ω)` derivative bound (`main.tex:477`) under `1/a ∈ L¹(Ω)`:
`∫_Ω |y_x| dx ≤ (∫_Ω a |y_x|² dx)^(1/2) (∫_Ω a⁻¹ dx)^(1/2) ≤ (∫_Ω a⁻¹ dx)^(1/2) ‖y‖_a`. -/
theorem integral_abs_deriv_le_of_weak (hweak : W.IsWeakDegeneration) (y : WeightedH1Jet D W) :
    ∫ x in D.omega, |y.deriv x| ≤
      ‖y.deriv‖ * Real.sqrt (∫ x in D.omega, (W.a x)⁻¹) ∧
      ‖y.deriv‖ * Real.sqrt (∫ x in D.omega, (W.a x)⁻¹) ≤
        Real.sqrt (∫ x in D.omega, (W.a x)⁻¹) * ‖y‖ := by
  have hint_der : IntegrableOn (fun x ↦ |y.deriv x|) D.omega :=
    (y.integrableOn_deriv_of_inv_integrable hweak).norm
  have hint_w : IntegrableOn (fun x ↦ W.a x * (y.deriv x) ^ 2) D.omega := by
    rw [← integrable_weightedMeasure_iff]
    exact (Lp.memLp y.deriv).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp)
  let I₁ : ℝ := ‖y.deriv‖ ^ 2
  let I₂ : ℝ := ∫ x in D.omega, (W.a x)⁻¹
  have hI₁_eq : I₁ = ∫ x in D.omega, W.a x * (y.deriv x) ^ 2 := y.norm_deriv_sq_eq_integral
  obtain ⟨M, hM, hMle⟩ := W.exists_upper_bound
  have hI₂_pos : 0 < I₂ := by
    have hlow : (D.d - D.c) * M⁻¹ ≤ I₂ := by
      have hc_int : ∫ _ in D.omega, M⁻¹ = (D.d - D.c) * M⁻¹ := by
        rw [setIntegral_const, SpatialDomain.omega_def, Real.volume_real_Ioo_of_le D.c_le_d,
          smul_eq_mul]
      rw [← hc_int]
      refine integral_mono_ae (integrableOn_const (by
        rw [SpatialDomain.omega_def, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) hweak ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono Measure.restrict_le_self (volume.ae_ne (1 : ℝ))] with x hx hx1
      exact inv_anti₀ (W.a_pos x (Ioo_subset_Icc_self hx) hx1) (hMle x (Ioo_subset_Icc_self hx))
    exact lt_of_lt_of_le (mul_pos (sub_pos.2 D.c_lt_d) (inv_pos.2 hM)) hlow
  have hforall_eps : ∀ ε > 0, (∫ x in D.omega, |y.deriv x|) ^ 2 ≤ (I₁ + ε) * I₂ := by
    intro ε hε
    have hpos1 : 0 < I₁ + ε := add_pos_of_nonneg_of_pos (sq_nonneg _) hε
    let lam : ℝ := Real.sqrt (I₂ / (I₁ + ε))
    have hlam_pos : 0 < lam := Real.sqrt_pos.2 (div_pos hI₂_pos hpos1)
    have hmono : 2 * ∫ x in D.omega, |y.deriv x| ≤ lam * I₁ + lam⁻¹ * I₂ := by
      rw [← integral_const_mul, hI₁_eq, ← integral_const_mul, ← integral_const_mul,
        ← integral_add (hint_w.const_mul lam) (hweak.const_mul lam⁻¹)]
      refine integral_mono_ae (hint_der.const_mul 2)
        ((hint_w.const_mul lam).add (hweak.const_mul lam⁻¹)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_mono Measure.restrict_le_self (volume.ae_ne (1 : ℝ))] with x hx hx1
      have ha : 0 < W.a x := W.a_pos x (Ioo_subset_Icc_self hx) hx1
      have hlw : 0 < lam * W.a x := mul_pos hlam_pos ha
      have hne : Real.sqrt (lam * W.a x) ≠ 0 := (Real.sqrt_pos.2 hlw).ne'
      have hsq : 0 ≤ (Real.sqrt (lam * W.a x) * |y.deriv x| - (Real.sqrt (lam * W.a x))⁻¹) ^ 2 :=
        sq_nonneg _
      have hexp : (Real.sqrt (lam * W.a x) * |y.deriv x| - (Real.sqrt (lam * W.a x))⁻¹) ^ 2 =
          lam * (W.a x * (y.deriv x) ^ 2) + lam⁻¹ * (W.a x)⁻¹ - 2 * |y.deriv x| := by
        calc
          (Real.sqrt (lam * W.a x) * |y.deriv x| - (Real.sqrt (lam * W.a x))⁻¹) ^ 2
              = (Real.sqrt (lam * W.a x)) ^ 2 * |y.deriv x| ^ 2 +
                ((Real.sqrt (lam * W.a x)) ^ 2)⁻¹ -
                2 * |y.deriv x| * (Real.sqrt (lam * W.a x) * (Real.sqrt (lam * W.a x))⁻¹) := by ring
          _ = (lam * W.a x) * (y.deriv x) ^ 2 + (lam * W.a x)⁻¹ - 2 * |y.deriv x| * 1 := by
                rw [Real.sq_sqrt hlw.le, sq_abs, mul_inv_cancel₀ hne]
          _ = lam * (W.a x * (y.deriv x) ^ 2) + lam⁻¹ * (W.a x)⁻¹ - 2 * |y.deriv x| := by
                rw [mul_inv]; ring
      change 2 * |y.deriv x| ≤ lam * (W.a x * (y.deriv x) ^ 2) + lam⁻¹ * (W.a x)⁻¹
      linarith
    have hprod : lam * (I₁ + ε) + lam⁻¹ * I₂ = 2 * Real.sqrt ((I₁ + ε) * I₂) := by
      dsimp only [lam]
      rw [Real.sqrt_div hI₂_pos.le, inv_div, Real.sqrt_mul hpos1.le]
      have hne1 : Real.sqrt (I₁ + ε) ≠ 0 := (Real.sqrt_pos.2 hpos1).ne'
      have hne2 : Real.sqrt I₂ ≠ 0 := (Real.sqrt_pos.2 hI₂_pos).ne'
      field_simp
      rw [Real.sq_sqrt hpos1.le, Real.sq_sqrt hI₂_pos.le]
      ring
    have hle_sqrt : ∫ x in D.omega, |y.deriv x| ≤ Real.sqrt ((I₁ + ε) * I₂) := by
      linarith [mul_pos hlam_pos hε]
    have hint_nn : 0 ≤ ∫ x in D.omega, |y.deriv x| :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
    have hsq := pow_le_pow_left₀ hint_nn hle_sqrt 2
    rwa [Real.sq_sqrt (mul_nonneg hpos1.le hI₂_pos.le)] at hsq
  have hsq_le : (∫ x in D.omega, |y.deriv x|) ^ 2 ≤ I₁ * I₂ := by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    have h1 := hforall_eps (δ / (2 * I₂)) (div_pos hδ (by positivity))
    have hrw : (I₁ + δ / (2 * I₂)) * I₂ = I₁ * I₂ + δ / 2 := by
      have hne : I₂ ≠ 0 := hI₂_pos.ne'; field_simp
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  have hint_nn : 0 ≤ ∫ x in D.omega, |y.deriv x| :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
  rw [Real.sqrt_sq hint_nn, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  exact ⟨hsqrt, by
    rw [mul_comm _ (Real.sqrt I₂)]
    exact mul_le_mul_of_nonneg_left y.norm_deriv_le (Real.sqrt_nonneg _)⟩

private lemma memLp_one_value (u : WeightedH1Jet D W) :
    MemLp (u.value : ℝ → ℝ) 1 (volume.restrict (D.omegaOpens : Set ℝ)) := by
  have : IsFiniteMeasure (volume.restrict D.omega) := isFiniteMeasure_restrict_omega D
  change MemLp (u.value : ℝ → ℝ) 1 (volume.restrict D.omega)
  exact (memLp_one_iff_integrable.2 ((Lp.memLp u.value).integrable one_le_two))

private lemma memLp_one_deriv_of_weak (hweak : W.IsWeakDegeneration) (u : WeightedH1Jet D W) :
    MemLp (u.deriv : ℝ → ℝ) 1 (volume.restrict (D.omegaOpens : Set ℝ)) :=
  memLp_one_iff_integrable.2 (u.integrableOn_deriv_of_inv_integrable hweak)

private def toGlobalW11Fun (hweak : W.IsWeakDegeneration) (u : W1a D W) :
    W1p volume D.omegaOpens 1 :=
  let u_lp := (memLp_one_value u.1).toLp _
  let g_lp := (memLp_one_deriv_of_weak hweak u.1).toLp _
  have hwd : HasWeakFDerivOn volume D.omegaOpens (u_lp : ℝ → ℝ)
      (fun x ↦ innerSL ℝ (g_lp x)) := by
    refine hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have h0 : HasWeakLineDerivOn volume D.omegaOpens
        (u.1.value : ℝ → ℝ) (u.1.deriv : ℝ → ℝ) 1 :=
      ((hasWeightedWeakDeriv_iff u.1).1 (mem_w1aSubmodule_iff.1 u.2)).2 hweak
    have hv : HasWeakLineDerivOn volume D.omegaOpens
        (u.1.value : ℝ → ℝ) (v • (u.1.deriv : ℝ → ℝ)) v := by
      simpa only [smul_eq_mul, mul_one] using h0.smul_direction v
    refine (hv.congr_ae (MemLp.coeFn_toLp _).symm).congr_ae_deriv ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_one_deriv_of_weak hweak u.1)] with x hx
    rw [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
      hx, mul_comm]
  W1p.mk u_lp g_lp hwd

private lemma toGlobalW11Fun_value_ae (hweak : W.IsWeakDegeneration) (u : W1a D W) :
    (W1p.value (toGlobalW11Fun hweak u) : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
      (u.1.value : ℝ → ℝ) := by
  unfold toGlobalW11Fun
  rw [W1p.value_mk]
  exact MemLp.coeFn_toLp _

private lemma toGlobalW11Fun_gradient_ae (hweak : W.IsWeakDegeneration) (u : W1a D W) :
    (W1p.gradient (toGlobalW11Fun hweak u) : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
      (u.1.deriv : ℝ → ℝ) := by
  unfold toGlobalW11Fun
  rw [W1p.gradient_mk]
  exact MemLp.coeFn_toLp _

/-- Continuous linear embedding `W¹_a(Ω) ↪ W^{1,1}(Ω)` under weak degeneration `1/a ∈ L¹(Ω)`
(`Th 1.2.000`, `main.tex:483`). -/
def toGlobalW11L (hweak : W.IsWeakDegeneration) :
    W1a D W →L[ℝ] W1p volume D.omegaOpens 1 :=
  LinearMap.mkContinuous
    { toFun := toGlobalW11Fun hweak
      map_add' := fun u v ↦ by
        apply W1p.ext_value
        ext1
        have h1 := toGlobalW11Fun_value_ae hweak (u + v)
        have h2 : ((u + v : W1a D W).1.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            (u.1.value : ℝ → ℝ) + (v.1.value : ℝ → ℝ) := by
          have hs : (u + v : W1a D W).1.value = u.1.value + v.1.value :=
            WeightedH1Jet.value_add u.1 v.1
          rw [hs]; exact Lp.coeFn_add _ _
        have h3 : (W1p.value (toGlobalW11Fun hweak u + toGlobalW11Fun hweak v) : ℝ → ℝ) =ᵐ[
            volume.restrict D.omega] (u.1.value : ℝ → ℝ) + (v.1.value : ℝ → ℝ) :=
          (W1p.value_add_ae _ _).trans
            ((toGlobalW11Fun_value_ae hweak u).add (toGlobalW11Fun_value_ae hweak v))
        exact h1.trans (h2.trans h3.symm)
      map_smul' := fun c u ↦ by
        apply W1p.ext_value
        ext1
        have h1 := toGlobalW11Fun_value_ae hweak (c • u)
        have h2 : ((c • u : W1a D W).1.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            c • (u.1.value : ℝ → ℝ) := by
          have hs : (c • u : W1a D W).1.value = c • u.1.value :=
            WeightedH1Jet.value_smul c u.1
          rw [hs]; exact Lp.coeFn_smul c _
        have h3 : (W1p.value (c • toGlobalW11Fun hweak u) : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            c • (u.1.value : ℝ → ℝ) :=
          (W1p.value_smul_ae c _).trans ((toGlobalW11Fun_value_ae hweak u).const_smul c)
        exact h1.trans (h2.trans h3.symm) }
    (Real.sqrt (D.d - D.c) + Real.sqrt (∫ x in D.omega, (W.a x)⁻¹))
    (fun u ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hn1 : ‖W1p.value (toGlobalW11Fun hweak u)‖ ≤ Real.sqrt (D.d - D.c) * ‖u‖ := by
        have h_int := Lp.integral_norm_rpow_eq_norm_rpow one_ne_zero ENNReal.one_ne_top
          (W1p.value (toGlobalW11Fun hweak u))
        simp only [ENNReal.toReal_one, Real.rpow_one] at h_int
        rw [← h_int]
        have hae : (fun x ↦ ‖W1p.value (toGlobalW11Fun hweak u) x‖) =ᵐ[
            volume.restrict D.omega] fun x ↦ |u.1.value x| :=
          (toGlobalW11Fun_value_ae hweak u).mono fun _ hx ↦ by
            dsimp only at hx ⊢; rw [hx, Real.norm_eq_abs]
        change ∫ x in D.omega, ‖W1p.value (toGlobalW11Fun hweak u) x‖ ≤ _
        rw [integral_congr_ae hae]
        have hb := integral_abs_value_le_sqrt_len_mul_norm u.1
        exact hb.1.trans hb.2
      have hn2 : ‖W1p.gradient (toGlobalW11Fun hweak u)‖ ≤
          Real.sqrt (∫ x in D.omega, (W.a x)⁻¹) * ‖u‖ := by
        have h_int := Lp.integral_norm_rpow_eq_norm_rpow one_ne_zero ENNReal.one_ne_top
          (W1p.gradient (toGlobalW11Fun hweak u))
        simp only [ENNReal.toReal_one, Real.rpow_one] at h_int
        rw [← h_int]
        have hae : (fun x ↦ ‖W1p.gradient (toGlobalW11Fun hweak u) x‖) =ᵐ[
            volume.restrict D.omega] fun x ↦ |u.1.deriv x| :=
          (toGlobalW11Fun_gradient_ae hweak u).mono fun _ hx ↦ by
            dsimp only at hx ⊢; rw [hx, Real.norm_eq_abs]
        change ∫ x in D.omega, ‖W1p.gradient (toGlobalW11Fun hweak u) x‖ ≤ _
        rw [integral_congr_ae hae]
        have hb := integral_abs_deriv_le_of_weak hweak u.1
        exact hb.1.trans hb.2
      calc
        ‖toGlobalW11Fun hweak u‖
            ≤ ‖W1p.value (toGlobalW11Fun hweak u)‖ + ‖W1p.gradient (toGlobalW11Fun hweak u)‖ :=
            W1p.norm_le_norm_value_add_norm_gradient (toGlobalW11Fun hweak u)
        _ ≤ Real.sqrt (D.d - D.c) * ‖u‖ + Real.sqrt (∫ x in D.omega, (W.a x)⁻¹) * ‖u‖ :=
            add_le_add hn1 hn2
        _ = (Real.sqrt (D.d - D.c) + Real.sqrt (∫ x in D.omega, (W.a x)⁻¹)) * ‖u‖ :=
            (add_mul _ _ _).symm)

lemma toGlobalW11L_value_ae (hweak : W.IsWeakDegeneration) (u : W1a D W) :
    (W1p.value (toGlobalW11L hweak u) : ℝ → ℝ) =ᵐ[volume.restrict D.omega] (u.1.value : ℝ → ℝ) := by
  exact toGlobalW11Fun_value_ae hweak u

lemma toGlobalW11L_gradient_ae (hweak : W.IsWeakDegeneration) (u : W1a D W) :
    (W1p.gradient (toGlobalW11L hweak u) : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
      (u.1.deriv : ℝ → ℝ) := by
  exact toGlobalW11Fun_gradient_ae hweak u

lemma toGlobalW11L_injective (hweak : W.IsWeakDegeneration) :
    Function.Injective (toGlobalW11L hweak) := by
  intro u v huv
  apply W1a.ext_value
  refine Lp.ext_iff.2 ?_
  have hval : (W1p.value (toGlobalW11L hweak u) : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
      (W1p.value (toGlobalW11L hweak v) : ℝ → ℝ) := by
    rw [huv]
  exact (toGlobalW11L_value_ae hweak u).symm.trans (hval.trans (toGlobalW11L_value_ae hweak v))

/-- Continuous linear embedding `W¹_a(Ω) →L[ℝ] L¹(Ω)` under weak degeneration `1/a ∈ L¹(Ω)`. -/
def w1aToL1L (hweak : W.IsWeakDegeneration) :
    W1a D W →L[ℝ] Lp ℝ 1 (volume.restrict D.omega) :=
  (W1p.valueL (mu := volume) (Omega := D.omegaOpens) (p := 1)).comp (toGlobalW11L hweak)

/-- Compactness of the Sobolev embedding `W¹_a(Ω) ↪↪ L¹(Ω)` under weak degeneration
(`Th 1.2.000`, `main.tex:483`). -/
theorem isCompactOperator_w1aToL1L (hweak : W.IsWeakDegeneration) :
    IsCompactOperator (w1aToL1L hweak) := by
  have hcomp_w11 : IsCompactOperator
      (W1p.valueL (mu := volume) (Omega := D.omegaOpens) (p := 1)) := by
    let Ω : Opens ℝ := ⟨Ioo D.c D.d, isOpen_Ioo⟩
    have hp : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
    let L : (ℝ × ℝ) →L[ℝ] W1p volume Ω 1 := W1p.intervalLiftL (p := 1) D.c D.d
    let T : W1p volume Ω 1 →L[ℝ] ℝ × ℝ := W1p.intervalTraceL (p := 1) D.c_lt_d
    let P : W1p volume Ω 1 →L[ℝ] W1p volume Ω 1 :=
      ContinuousLinearMap.id ℝ (W1p volume Ω 1) - L.comp T
    have hPmem : ∀ u : W1p volume Ω 1, P u ∈ w1p0Submodule volume Ω 1 := by
      intro u
      rw [W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero hp D.c_lt_d]
      simp only [P, L, T, FunLike.coe_sub, Pi.sub_apply,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, map_sub]
      rw [W1p.intervalTraceL_intervalLiftL D.c_lt_d (W1p.intervalTraceL D.c_lt_d u), sub_self]
    let P₀ : W1p volume Ω 1 →L[ℝ] W1p0 volume Ω 1 := P.codRestrict _ hPmem
    have h0 : IsCompactOperator ((W1p0.valueL (mu := volume) (Omega := Ω) (p := 1)).comp P₀) :=
      (W1p0.isCompactOperator_valueL (mu := volume) (Omega := Ω) (p := 1) hp
        (by simpa [Ω] using Metric.isBounded_Ioo D.c D.d)).comp_clm P₀
    have hfin : IsCompactOperator
        ((W1p.valueL (mu := volume) (Omega := Ω) (p := 1)).comp (L.comp T)) :=
      (isCompactOperator_of_locallyCompactSpace_dom T).clm_comp (W1p.valueL.comp L)
    have hsplit : (W1p.valueL (mu := volume) (Omega := Ω) (p := 1) : W1p volume Ω 1 → _) =
        ((W1p0.valueL (mu := volume) (Omega := Ω) (p := 1)).comp P₀) +
          ((W1p.valueL (mu := volume) (Omega := Ω) (p := 1)).comp (L.comp T)) := by
      funext u
      simp only [Pi.add_apply, ContinuousLinearMap.comp_apply, W1p0.valueL_apply, P₀,
        ContinuousLinearMap.coe_codRestrict_apply, P, FunLike.coe_sub, Pi.sub_apply,
        ContinuousLinearMap.id_apply, ← W1p.valueL_apply, map_sub, sub_add_cancel]
    change IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 1))
    rw [hsplit]
    exact h0.add hfin
  rw [w1aToL1L]
  exact hcomp_w11.comp_clm (toGlobalW11L hweak)

/-- Continuous linear embedding of `W¹_a(Ω)` into continuous (and absolutely continuous) functions
on `Ω̄ = [c, d]` under weak degeneration (`Th 1.2.000`, `main.tex:483-484`). -/
def weakGlobalRepL (hweak : W.IsWeakDegeneration) :
    W1a D W →L[ℝ] C(D.omegaClosure, ℝ) :=
  (W1p.intervalRepresentativeL (p := 1) D.c_lt_d).comp (toGlobalW11L hweak)

lemma weakGlobalRepL_injective (hweak : W.IsWeakDegeneration) :
    Function.Injective (weakGlobalRepL hweak) := by
  exact (W1p.intervalRepresentativeL_injective D.c_lt_d).comp (toGlobalW11L_injective hweak)

lemma absolutelyContinuousOnInterval_weakGlobalRepL (hweak : W.IsWeakDegeneration) (u : W1a D W) :
    AbsolutelyContinuousOnInterval
      (fun t ↦ weakGlobalRepL hweak u (projIcc D.c D.d D.c_le_d t)) D.c D.d := by
  exact W1p.absolutelyContinuousOnInterval_intervalRepresentativeL D.c_lt_d (toGlobalW11L hweak u)

lemma integral_deriv_eq_weakGlobalRepL_sub (hweak : W.IsWeakDegeneration) (u : W1a D W)
    {s t : ℝ} (hs : s ∈ D.omegaClosure) (ht : t ∈ D.omegaClosure) :
    ∫ r in s..t, u.1.deriv r = weakGlobalRepL hweak u ⟨t, ht⟩ - weakGlobalRepL hweak u ⟨s, hs⟩ := by
  have h1 := W1p.integral_gradient_eq_intervalRepresentativeL_sub D.c_lt_d (toGlobalW11L hweak u)
    ⟨s, hs⟩ ⟨t, ht⟩
  change ∫ r in s..t, u.1.deriv r =
    W1p.intervalRepresentativeL D.c_lt_d (toGlobalW11L hweak u) ⟨t, ht⟩ -
      W1p.intervalRepresentativeL D.c_lt_d (toGlobalW11L hweak u) ⟨s, hs⟩
  rw [← h1]
  refine intervalIntegral.integral_congr_ae ?_
  have hae := toGlobalW11L_gradient_ae hweak u
  have hsub : uIoc s t ⊆ D.omegaClosure := by
    rw [uIoc]
    exact Ioc_subset_Icc_self.trans (Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2))
  have hae_cc : (u.1.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omegaClosure]
      (W1p.gradient (toGlobalW11L hweak u) : ℝ → ℝ) := by
    rw [SpatialDomain.omegaClosure_def, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact hae.symm
  have hae_ioc := (ae_restrict_iff' measurableSet_uIoc).1
    (hae_cc.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
  exact hae_ioc

/-- Agreement of `leftRep` on `[c, 1)` with `weakGlobalRepL` under `1/a ∈ L¹(Ω)`. -/
lemma leftRep_eq_weakGlobalRepL (hweak : W.IsWeakDegeneration) (u : W1a D W)
    {x : ℝ} (hx : x ∈ D.omega1) :
    leftRep D W u x = weakGlobalRepL hweak u ⟨x, ⟨hx.1, hx.2.le.trans D.one_lt_hd.le⟩⟩ := by
  let b : ℝ := (x + 1) / 2
  have hxb : x < b := by dsimp only [b]; linarith [hx.2]
  have hcb : D.c < b := hx.1.trans_lt hxb
  have hb1 : b < 1 := by dsimp only [b]; linarith [hx.2]
  have hsub_oo : Ioo D.c b ⊆ D.omega := Ioo_subset_Ioo_right (hb1.le.trans D.one_lt_hd.le)
  have hae_oo : leftRep D W u =ᵐ[volume.restrict (Ioo D.c b)]
      fun t ↦ weakGlobalRepL hweak u (projIcc D.c D.d D.c_le_d t) := by
    have h1 := (leftRep_ae_eq_value D W u).filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hb1.le) le_rfl))
    have h2 := ((toGlobalW11L_value_ae hweak u).symm.trans
      (W1p.value_ae_eq_intervalRepresentativeL D.c_lt_d (toGlobalW11L hweak u))).filter_mono
      (ae_mono (Measure.restrict_mono hsub_oo le_rfl))
    exact h1.trans h2
  have hae_cc : leftRep D W u =ᵐ[volume.restrict (Icc D.c b)]
      fun t ↦ weakGlobalRepL hweak u (projIcc D.c D.d D.c_le_d t) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact hae_oo
  have hcl : ContinuousOn (leftRep D W u) (Icc D.c b) :=
    (leftRep_continuousOn D W u).mono fun _ ht ↦ ⟨ht.1, ht.2.trans_lt hb1⟩
  have hcw : ContinuousOn (fun t ↦ weakGlobalRepL hweak u (projIcc D.c D.d D.c_le_d t))
      (Icc D.c b) :=
    ((weakGlobalRepL hweak u).continuous.comp continuous_projIcc).continuousOn
  have heq := Measure.eqOn_Icc_of_ae_eq volume hcb.ne hae_cc hcl hcw ⟨hx.1, hxb.le⟩
  dsimp only at heq
  rwa [projIcc_of_mem D.c_le_d ⟨hx.1, hx.2.le.trans D.one_lt_hd.le⟩] at heq

/-- Agreement of `rightRep` on `(1, d]` with `weakGlobalRepL` under `1/a ∈ L¹(Ω)`. -/
lemma rightRep_eq_weakGlobalRepL (hweak : W.IsWeakDegeneration) (u : W1a D W)
    {x : ℝ} (hx : x ∈ D.omega2) :
    rightRep D W u x = weakGlobalRepL hweak u ⟨x, ⟨D.hc_lt_one.le.trans hx.1.le, hx.2⟩⟩ := by
  let a : ℝ := (1 + x) / 2
  have ha1 : 1 < a := by dsimp only [a]; linarith [hx.1]
  have hax : a < x := by dsimp only [a]; linarith [hx.1]
  have had : a < D.d := hax.trans_le hx.2
  have hsub_oo : Ioo a D.d ⊆ D.omega := Ioo_subset_Ioo_left (D.hc_lt_one.le.trans ha1.le)
  have hae_oo : rightRep D W u =ᵐ[volume.restrict (Ioo a D.d)]
      fun t ↦ weakGlobalRepL hweak u (projIcc D.c D.d D.c_le_d t) := by
    have h1 := (rightRep_ae_eq_value D W u).filter_mono
      (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left ha1.le) le_rfl))
    have h2 := ((toGlobalW11L_value_ae hweak u).symm.trans
      (W1p.value_ae_eq_intervalRepresentativeL D.c_lt_d (toGlobalW11L hweak u))).filter_mono
      (ae_mono (Measure.restrict_mono hsub_oo le_rfl))
    exact h1.trans h2
  have hae_cc : rightRep D W u =ᵐ[volume.restrict (Icc a D.d)]
      fun t ↦ weakGlobalRepL hweak u (projIcc D.c D.d D.c_le_d t) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]; exact hae_oo
  have hcr : ContinuousOn (rightRep D W u) (Icc a D.d) :=
    (rightRep_continuousOn D W u).mono fun _ ht ↦ ⟨ha1.trans_le ht.1, ht.2⟩
  have hcw : ContinuousOn (fun t ↦ weakGlobalRepL hweak u (projIcc D.c D.d D.c_le_d t))
      (Icc a D.d) :=
    ((weakGlobalRepL hweak u).continuous.comp continuous_projIcc).continuousOn
  have heq := Measure.eqOn_Icc_of_ae_eq volume had.ne hae_cc hcr hcw ⟨hax.le, hx.2⟩
  dsimp only at heq
  rwa [projIcc_of_mem D.c_le_d ⟨D.hc_lt_one.le.trans hx.1.le, hx.2⟩] at heq

/-- Identity `H¹_a(Ω) = W¹_a(Ω)` under weak degeneration `1/a ∈ L¹(Ω)` (`Th 1.2.000`,
`main.tex:482`). -/
theorem h1aSubmodule_eq_w1aSubmodule (hweak : W.IsWeakDegeneration) :
    h1aSubmodule D W = w1aSubmodule D W := by
  apply le_antisymm h1aSubmodule_le_w1aSubmodule
  intro u hu
  let uW : W1a D W := ⟨u, hu⟩
  let g : ℝ → ℝ := u.deriv
  let g_n : ℕ → ℝ → ℝ := fun n x ↦ max (-(n : ℝ)) (min (n : ℝ) (g x))
  have hg_meas : AEStronglyMeasurable g (volume.restrict D.omega) :=
    (Lp.memLp u.deriv).aestronglyMeasurable.mono_ac
      (restrict_omega_absolutelyContinuous_weightedMeasure D W)
  have hgn_meas : ∀ n : ℕ, AEStronglyMeasurable (g_n n) (volume.restrict D.omega) := fun n ↦
    (continuous_const.max (continuous_const.min continuous_id)).comp_aestronglyMeasurable hg_meas
  have hgn_bd : ∀ (n : ℕ) (x : ℝ), |g_n n x| ≤ n := fun n x ↦ by
    dsimp only [g_n]
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
  have hgn_le_abs : ∀ (n : ℕ) (x : ℝ), |g_n n x| ≤ |g x| := fun n x ↦ by
    dsimp only [g_n]
    have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hneg_np : -(n : ℝ) ≤ 0 := neg_nonpos.2 hn_nn
    rcases le_total (g x) (-(n : ℝ)) with h1 | h1
    · have hmin : min (n : ℝ) (g x) = g x :=
        min_eq_right (h1.trans (by linarith))
      rw [hmin, max_eq_left h1, abs_of_nonpos hneg_np, abs_of_nonpos (h1.trans hneg_np)]
      linarith
    · rcases le_total (n : ℝ) (g x) with h2 | h2
      · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_nonneg hn_nn,
          abs_of_nonneg (hn_nn.trans h2)]
        exact h2
      · rw [min_eq_right h2, max_eq_right h1]
  have : IsFiniteMeasure (volume.restrict D.omega) := isFiniteMeasure_restrict_omega D
  have hgn_memLp2 : ∀ n : ℕ, MemLp (g_n n) 2 (volume.restrict D.omega) := fun n ↦
    MemLp.of_bound (hgn_meas n) n (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact hgn_bd n x)
  have hgn_int_icc : ∀ n : ℕ, IntervalIntegrable (g_n n) volume D.c D.d := fun n ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le D.c_le_d]
    exact (hgn_memLp2 n).integrable one_le_two
  let u_n : ℕ → ℝ → ℝ := fun n x ↦
    traceLeftL D W uW + ∫ s in D.c..(projIcc D.c D.d D.c_le_d x : ℝ), g_n n s
  have hun_ac : ∀ n : ℕ, AbsolutelyContinuousOnInterval (u_n n) D.c D.d := fun n ↦ by
    have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ traceLeftL D W uW) D.c D.d :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
    have hprim : AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in D.c..t, g_n n s) D.c D.d :=
      (hgn_int_icc n).absolutelyContinuousOnInterval_intervalIntegral'
        (by rw [uIcc_of_le D.c_le_d]; exact left_mem_Icc.2 D.c_le_d)
    refine (hconst.add hprim).congr fun t ht ↦ ?_
    rw [uIcc_of_le D.c_le_d] at ht
    simp [u_n, projIcc_of_mem D.c_le_d ht]
  have hun_deriv_ae : ∀ n : ℕ, deriv (u_n n) =ᵐ[volume.restrict D.omega] g_n n := fun n ↦ by
    have hae := (hgn_int_icc n).ae_hasDerivAt_integral
    rw [EventuallyEq, SpatialDomain.omega_def, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae] with t ht ht_om
    have ht_uicc : t ∈ uIcc D.c D.d := by
      rw [uIcc_of_le D.c_le_d]; exact Ioo_subset_Icc_self ht_om
    have hc_uicc : D.c ∈ uIcc D.c D.d := by
      rw [uIcc_of_le D.c_le_d]; exact left_mem_Icc.2 D.c_le_d
    have hd0 := (ht ht_uicc D.c hc_uicc).const_add (traceLeftL D W uW)
    have hd1 : HasDerivAt (u_n n) (g_n n t) t := by
      refine hd0.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht_om.1 ht_om.2] with s hs
      simp [u_n, projIcc_of_mem D.c_le_d (Ioo_subset_Icc_self hs)]
    exact hd1.deriv
  have hun_w1p : ∀ n : ℕ, ∃ w : W1p volume D.omegaOpens 2,
      (W1p.value w : ℝ → ℝ) =ᵐ[volume.restrict D.omega] u_n n ∧
      (W1p.gradient w : ℝ → ℝ) =ᵐ[volume.restrict D.omega] g_n n := fun n ↦ by
    have hmem_der : MemLp (deriv (u_n n)) 2 (volume.restrict (Ioo D.c D.d)) :=
      (hgn_memLp2 n).ae_eq (hun_deriv_ae n).symm
    obtain ⟨w, hwv, hwg⟩ := (hun_ac n).exists_w1p_value_gradient_ae_eq hmem_der
    exact ⟨w, hwv, hwg.trans (hun_deriv_ae n)⟩
  choose w_n hwn_val hwn_grad using hun_w1p
  have hwn_mem : ∀ n : ℕ, WeightedH1Jet.ofW1pL D W (w_n n) ∈ h1aSubmodule D W :=
    fun n ↦ ofW1pL_mem_h1aSubmodule (w_n n)
  have htend_der : Tendsto
      (fun n : ℕ ↦ ∫ x in D.omega, W.a x * (g_n n x - g x) ^ 2) atTop (𝓝 0) := by
    have hint_dom : IntegrableOn (fun x ↦ 4 * (W.a x * (g x) ^ 2)) D.omega := by
      have hint0 : IntegrableOn (fun x ↦ W.a x * (g x) ^ 2) D.omega := by
        rw [← integrable_weightedMeasure_iff]
        exact (Lp.memLp u.deriv).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp [g])
      exact hint0.const_mul 4
    have h0 : ∫ _ in D.omega, (0 : ℝ) = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ 4 * (W.a x * (g x) ^ 2))
      (fun n ↦ (((W.a_continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioo).mul (((hgn_meas n).sub hg_meas).pow 2)))
      hint_dom (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have ha_nn : 0 ≤ W.a x := W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hx)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha_nn (sq_nonneg _))]
      have hsub_le : |g_n n x - g x| ≤ 2 * |g x| := by
        have htri : |g_n n x - g x| ≤ |g_n n x| + |g x| := abs_sub _ _
        linarith [hgn_le_abs n x]
      have hsq : (g_n n x - g x) ^ 2 ≤ 4 * (g x) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hsub_le 2
        rwa [sq_abs, mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
      calc
        W.a x * (g_n n x - g x) ^ 2 ≤ W.a x * (4 * (g x) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq ha_nn
        _ = 4 * (W.a x * (g x) ^ 2) := by ring
    · refine Eventually.of_forall fun x ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt |g x|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hle : |g x| ≤ n := hN.le.trans (by exact_mod_cast hn)
      rw [abs_le] at hle
      have hgn_eq : g_n n x = g x := by
        dsimp only [g_n]
        rw [min_eq_right hle.2, max_eq_right hle.1]
      simp [hgn_eq]
  have hrep_c : weakGlobalRepL hweak uW ⟨D.c, left_mem_Icc.2 D.c_le_d⟩ = traceLeftL D W uW := by
    have h := leftRep_eq_weakGlobalRepL hweak uW ⟨le_rfl, D.hc_lt_one⟩
    rw [leftRep_c] at h
    exact h.symm
  have hun_sub_le : ∀ (n : ℕ) {x : ℝ} (hx : x ∈ D.omega),
      (u_n n x - weakGlobalRepL hweak uW ⟨x, Ioo_subset_Icc_self hx⟩) ^ 2 ≤
        (∫ s in D.omega, (W.a s)⁻¹) * ∫ s in D.omega, W.a s * (g_n n s - g s) ^ 2 := by
    intro n x hx
    have hx_cl : x ∈ D.omegaClosure := Ioo_subset_Icc_self hx
    have hdiff_eq : u_n n x - weakGlobalRepL hweak uW ⟨x, hx_cl⟩ =
        ∫ s in D.c..x, (g_n n s - g s) := by
      have hint_g : IntervalIntegrable g volume D.c x := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx_cl.1]
        exact (u.integrableOn_deriv_of_inv_integrable hweak).mono_set
          (Ioo_subset_Ioo_right hx_cl.2)
      have hint_gn : IntervalIntegrable (g_n n) volume D.c x := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx_cl.1]
        have hInt : IntegrableOn (g_n n) D.omega := (hgn_memLp2 n).integrable one_le_two
        exact hInt.mono_set (Ioo_subset_Ioo_right hx_cl.2)
      rw [intervalIntegral.integral_sub hint_gn hint_g,
        integral_deriv_eq_weakGlobalRepL_sub hweak uW (left_mem_Icc.2 D.c_le_d) hx_cl, hrep_c]
      dsimp only [u_n]
      rw [projIcc_of_mem D.c_le_d hx_cl]
      ring
    rw [hdiff_eq, intervalIntegral.integral_of_le hx_cl.1, integral_Ioc_eq_integral_Ioo]
    let diffJet : WeightedH1Jet D W :=
      WeightedH1Jet.ofW1pL D W (w_n n) - u
    have hder_ae : (diffJet.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] fun s ↦ g_n n s - g s := by
      have h1 : (diffJet.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
          ((WeightedH1Jet.ofW1pL D W (w_n n)).deriv : ℝ → ℝ) - (u.deriv : ℝ → ℝ) :=
        (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
          (WeightedH1Jet.deriv_sub _ _ ▸ Lp.coeFn_sub _ _)
      have h2 : ((WeightedH1Jet.ofW1pL D W (w_n n)).deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
          g_n n := EventuallyEq.trans
        ((restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
          (WeightedH1Jet.ofW1pL_deriv_ae (D := D) (W := W) (w_n n)))
        (hwn_grad n)
      filter_upwards [h1, h2] with s hs1 hs2
      simp only [Pi.sub_apply] at hs1 ⊢
      rw [hs1, hs2]
    have hsub_oo : Ioo D.c x ⊆ D.omega := Ioo_subset_Ioo_right hx_cl.2
    have habs_le : |∫ s in Ioo D.c x, (g_n n s - g s)| ≤ ∫ s in D.omega, |diffJet.deriv s| := by
      have hInt_gn : IntegrableOn (g_n n) D.omega := (hgn_memLp2 n).integrable one_le_two
      have hint1 : IntegrableOn (fun s ↦ |g_n n s - g s|) D.omega :=
        (hInt_gn.sub (u.integrableOn_deriv_of_inv_integrable hweak)).norm
      calc
        |∫ s in Ioo D.c x, (g_n n s - g s)|
            ≤ ∫ s in Ioo D.c x, |g_n n s - g s| := by
              simpa only [Real.norm_eq_abs] using
                (norm_integral_le_integral_norm (μ := volume.restrict (Ioo D.c x))
                  (fun s ↦ g_n n s - g s))
        _ ≤ ∫ s in D.omega, |g_n n s - g s| :=
            setIntegral_mono_set hint1 (Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Eventually.of_forall hsub_oo)
        _ = ∫ s in D.omega, |diffJet.deriv s| :=
            integral_congr_ae (hder_ae.symm.mono fun _ hs ↦ congrArg abs hs)
    have hcs := (integral_abs_deriv_le_of_weak hweak diffJet).1
    have hle := habs_le.trans hcs
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
    have ha_inv_nn : 0 ≤ ∫ s in D.omega, (W.a s)⁻¹ :=
      setIntegral_nonneg (s := D.omega) isOpen_Ioo.measurableSet fun s hs ↦
        inv_nonneg.2 (W.a_nonneg_omegaClosure (Ioo_subset_Icc_self hs))
    rw [sq_abs, mul_pow, Real.sq_sqrt ha_inv_nn, diffJet.norm_deriv_sq_eq_integral] at hsq
    have hder_sq_eq : ∫ s in D.omega, W.a s * (diffJet.deriv s) ^ 2 =
        ∫ s in D.omega, W.a s * (g_n n s - g s) ^ 2 :=
      integral_congr_ae (hder_ae.mono fun s hs ↦ by dsimp only at hs ⊢; rw [hs])
    rw [hder_sq_eq, mul_comm] at hsq
    exact hsq
  have htend_norm_sq :
      Tendsto (fun n : ℕ ↦ ‖WeightedH1Jet.ofW1pL D W (w_n n) - u‖ ^ 2) atTop (𝓝 0) := by
    let C : ℝ := (D.d - D.c) * (∫ s in D.omega, (W.a s)⁻¹) + 1
    have hbound : ∀ n : ℕ, ‖WeightedH1Jet.ofW1pL D W (w_n n) - u‖ ^ 2 ≤
        C * ∫ s in D.omega, W.a s * (g_n n s - g s) ^ 2 := by
      intro n
      let diffJet : WeightedH1Jet D W := WeightedH1Jet.ofW1pL D W (w_n n) - u
      change ‖diffJet‖ ^ 2 ≤ _
      rw [diffJet.norm_sq_eq_integral]
      have hval_ae : (diffJet.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
          fun x ↦ u_n n x - weakGlobalRepL hweak uW (projIcc D.c D.d D.c_le_d x) := by
        have h1 : (diffJet.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            ((WeightedH1Jet.ofW1pL D W (w_n n)).value : ℝ → ℝ) - (u.value : ℝ → ℝ) :=
          WeightedH1Jet.value_sub _ _ ▸ Lp.coeFn_sub _ _
        have h2 : ((WeightedH1Jet.ofW1pL D W (w_n n)).value : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            u_n n := by
          rw [WeightedH1Jet.ofW1pL_value]; exact hwn_val n
        have h3 : (u.value : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            fun x ↦ weakGlobalRepL hweak uW (projIcc D.c D.d D.c_le_d x) :=
          (toGlobalW11L_value_ae hweak uW).symm.trans
            (W1p.value_ae_eq_intervalRepresentativeL D.c_lt_d (toGlobalW11L hweak uW))
        filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
        simp only [Pi.sub_apply] at hx1 ⊢
        rw [hx1, hx2, hx3]
      have hder_ae : (diffJet.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega] fun x ↦ g_n n x - g x := by
        have h1 : (diffJet.deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            ((WeightedH1Jet.ofW1pL D W (w_n n)).deriv : ℝ → ℝ) - (u.deriv : ℝ → ℝ) :=
          (restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
            (WeightedH1Jet.deriv_sub _ _ ▸ Lp.coeFn_sub _ _)
        have h2 : ((WeightedH1Jet.ofW1pL D W (w_n n)).deriv : ℝ → ℝ) =ᵐ[volume.restrict D.omega]
            g_n n := EventuallyEq.trans
          ((restrict_omega_absolutelyContinuous_weightedMeasure D W).ae_le
            (WeightedH1Jet.ofW1pL_deriv_ae (D := D) (W := W) (w_n n)))
          (hwn_grad n)
        filter_upwards [h1, h2] with x hx1 hx2
        simp only [Pi.sub_apply] at hx1 ⊢
        rw [hx1, hx2]
      have hval_le : ∫ x in D.omega, (diffJet.value x) ^ 2 ≤
          (D.d - D.c) * ((∫ s in D.omega, (W.a s)⁻¹) *
            ∫ s in D.omega, W.a s * (g_n n s - g s) ^ 2) := by
        let K : ℝ := (∫ s in D.omega, (W.a s)⁻¹) * ∫ s in D.omega, W.a s * (g_n n s - g s) ^ 2
        have hconst : ∫ _ in D.omega, K = (D.d - D.c) * K := by
          rw [setIntegral_const, SpatialDomain.omega_def, Real.volume_real_Ioo_of_le D.c_le_d,
            smul_eq_mul]
        rw [← hconst]
        refine integral_mono_ae
          ((Lp.memLp diffJet.value).integrable_sq.congr (Eventually.of_forall fun _ ↦ by simp))
          (integrableOn_const (by
            rw [SpatialDomain.omega_def, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) ?_
        filter_upwards [hval_ae, ae_restrict_mem measurableSet_Ioo] with x hx_eq hx_om
        rw [hx_eq, projIcc_of_mem D.c_le_d (Ioo_subset_Icc_self hx_om)]
        exact hun_sub_le n hx_om
      have hder_eq : ∫ x in D.omega, W.a x * (diffJet.deriv x) ^ 2 =
          ∫ x in D.omega, W.a x * (g_n n x - g x) ^ 2 :=
        integral_congr_ae (hder_ae.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx])
      rw [hder_eq]
      dsimp only [C]
      linarith
    have h0 : Tendsto (fun n : ℕ ↦ C * ∫ s in D.omega, W.a s * (g_n n s - g s) ^ 2)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using htend_der.const_mul C
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ sq_nonneg _) hbound
  have htend : Tendsto (fun n : ℕ ↦ WeightedH1Jet.ofW1pL D W (w_n n)) atTop (𝓝 u) := by
    have hsqrt := Real.sqrt_zero ▸ (Real.continuous_sqrt.tendsto 0).comp htend_norm_sq
    exact tendsto_iff_norm_sub_tendsto_zero.2 (hsqrt.congr fun _ ↦ Real.sqrt_sq (norm_nonneg _))
  exact (h1aSubmodule D W).isClosed.mem_of_tendsto htend (Eventually.of_forall hwn_mem)

/-- Interior continuity `(1.0a)` (`Th 1.2.000`, `main.tex:485-488`): under `1/a ∈ L¹(Ω)`,
every `y ∈ H¹_a(Ω)` satisfies `lim_{x ↗ 1} y(x) = lim_{x ↘ 1} y(x) = y(1)` (finite). -/
theorem tendsto_rep_at_one_of_weak (hweak : W.IsWeakDegeneration)
    {y : WeightedH1Jet D W} (hy : y ∈ h1aSubmodule D W) :
    let yW : W1a D W := ⟨y, h1aSubmodule_le_w1aSubmodule hy⟩
    let L : ℝ := weakGlobalRepL hweak yW ⟨1, D.one_mem_omegaClosure⟩
    Tendsto (leftRep D W yW) (𝓝[<] 1) (𝓝 L) ∧
      Tendsto (rightRep D W yW) (𝓝[>] 1) (𝓝 L) := by
  dsimp only
  let yW : W1a D W := ⟨y, h1aSubmodule_le_w1aSubmodule hy⟩
  let L : ℝ := weakGlobalRepL hweak yW ⟨1, D.one_mem_omegaClosure⟩
  have hcont : Continuous (fun t : ℝ ↦ weakGlobalRepL hweak yW (projIcc D.c D.d D.c_le_d t)) :=
    (weakGlobalRepL hweak yW).continuous.comp continuous_projIcc
  have hL : (fun t : ℝ ↦ weakGlobalRepL hweak yW (projIcc D.c D.d D.c_le_d t)) 1 = L := by
    dsimp only [L]
    rw [projIcc_of_mem D.c_le_d D.one_mem_omegaClosure]
    rfl
  refine ⟨?_, ?_⟩
  · have ht0 : Tendsto (fun t : ℝ ↦ weakGlobalRepL hweak yW (projIcc D.c D.d D.c_le_d t))
        (𝓝[<] 1) (𝓝 L) := hL ▸ (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    refine ht0.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT D.hc_lt_one] with x hx
    rw [leftRep_eq_weakGlobalRepL hweak yW ⟨hx.1.le, hx.2⟩,
      projIcc_of_mem D.c_le_d ⟨hx.1.le, hx.2.le.trans D.one_lt_hd.le⟩]
    rfl
  · have ht0 : Tendsto (fun t : ℝ ↦ weakGlobalRepL hweak yW (projIcc D.c D.d D.c_le_d t))
        (𝓝[>] 1) (𝓝 L) := hL ▸ (hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
    refine ht0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT D.one_lt_hd] with x hx
    rw [rightRep_eq_weakGlobalRepL hweak yW ⟨hx.1, hx.2.le⟩,
      projIcc_of_mem D.c_le_d ⟨D.hc_lt_one.le.trans hx.1.le, hx.2.le⟩]
    rfl

/-- Vanishing weighted trace `(1.0aa)` (`Th 1.2.000`, `main.tex:489-490`): under `1/a ∈ L¹(Ω)`,
`lim_{x ↗ 1} √a(x) y(x) = lim_{x ↘ 1} √a(x) y(x) = 0` for all `y ∈ H¹_a(Ω)`. -/
theorem tendsto_sqrt_a_mul_rep_at_one_of_weak (hweak : W.IsWeakDegeneration)
    {y : WeightedH1Jet D W} (hy : y ∈ h1aSubmodule D W) :
    let yW : W1a D W := ⟨y, h1aSubmodule_le_w1aSubmodule hy⟩
    Tendsto (fun x ↦ Real.sqrt (W.a x) * leftRep D W yW x) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun x ↦ Real.sqrt (W.a x) * rightRep D W yW x) (𝓝[>] 1) (𝓝 0) := by
  dsimp only
  obtain ⟨htL, htR⟩ := tendsto_rep_at_one_of_weak hweak hy
  have ha_cont : ContinuousAt (fun x ↦ Real.sqrt (W.a x)) 1 :=
    Real.continuous_sqrt.continuousAt.comp
      (W.a_continuousOn.continuousAt (Icc_mem_nhds D.hc_lt_one D.one_lt_hd))
  have ha0 : Real.sqrt (W.a 1) = 0 := by rw [W.a_one, Real.sqrt_zero]
  have hsqrtL : Tendsto (fun x ↦ Real.sqrt (W.a x)) (𝓝[<] 1) (𝓝 0) :=
    ha0 ▸ ha_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hsqrtR : Tendsto (fun x ↦ Real.sqrt (W.a x)) (𝓝[>] 1) (𝓝 0) :=
    ha0 ▸ ha_cont.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨by simpa only [zero_mul] using hsqrtL.mul htL,
    by simpa only [zero_mul] using hsqrtR.mul htR⟩

/-- Flux transmission condition `(1.0b)` (`Th 1.2.000`, `main.tex:499-501`): for every
`y ∈ W²_a(Ω)`, `lim_{x ↗ 1} a(x) y'(x) = lim_{x ↘ 1} a(x) y'(x) = L` with `|L| < +∞`
(explicitly `L = ((mem_w2aSubmodule_iff y).1 hy).2.fluxCont 1`). -/
theorem tendsto_flux_at_one_of_mem_w2a {y : WeightedH1Jet D W} (hy : y ∈ w2aSubmodule D W) :
    let hy' := (mem_w2aSubmodule_iff y).1 hy
    let yW : W1a D W := ⟨y, hy'.1⟩
    let L : ℝ := hy'.2.fluxCont 1
    Tendsto (fun x ↦ W.a x * deriv (leftRep D W yW) x) (𝓝[<] 1) (𝓝 L) ∧
      Tendsto (fun x ↦ W.a x * deriv (rightRep D W yW) x) (𝓝[>] 1) (𝓝 L) := by
  dsimp only
  have hy' := (mem_w2aSubmodule_iff y).1 hy
  have hcont := hy'.2.continuous_fluxCont
  refine ⟨?_, ?_⟩
  · refine ((hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT D.hc_lt_one] with x hx
    exact (hy'.2.a_mul_deriv_leftRep hy'.1 hx).symm
  · refine ((hcont.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT D.one_lt_hd] with x hx
    exact (hy'.2.a_mul_deriv_rightRep hy'.1 hx).symm

end WeakDegenerationTheorem

end Papers.arxiv_2103_08260
