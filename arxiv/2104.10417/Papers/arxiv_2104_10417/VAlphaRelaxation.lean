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

public import Papers.arxiv_2104_10417.Functionals

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Sobolev Primitives, Truncation in `H¹₀(-L, L)`, and `V_α|_{H¹} = \widetilde{V}_α`

This module establishes the embedding `H¹(-L, L) → W^{1,1}(-L, L)`, existence of `H¹` primitives,
sequential density and `[-1, 1]`-truncation in `H¹₀(-L, L)`, and the coincidence
`V_α(u) = \widetilde{V}_α(u)` for `u ∈ H¹(-L, L)` (`Remark \ref{Rem.V_alp}`, Fact 3) of
Shodai Kubota, *Subdifferential decomposition of 1D-regularized total variation with
nonhomogeneous coefficients* (`arXiv:2104.10417`).

## Main declarations

* `Papers.arxiv_2104_10417.toW11Space`: canonical embedding `H¹(-L, L) → W^{1,1}(-L, L)`.
* `Papers.arxiv_2104_10417.vTilde_toW11Space`: formula for `\widetilde{V}_α` on `toW11Space u`.
* `Papers.arxiv_2104_10417.exists_vSpace_primitive`: existence of an `H¹(-L, L)` antiderivative
  vanishing at `-L` for any `g : HSpace L`.
* `Papers.arxiv_2104_10417.exists_v0Space_tendsto_hSpace`: sequential density of `H¹₀(-L, L)` in
  `L²(-L, L)`.
* `Papers.arxiv_2104_10417.exists_clamp_v0Space`: `[-1, 1]`-truncation preserving `H¹₀(-L, L)`.
* `Papers.arxiv_2104_10417.vAlpha_eq_vTilde_of_vSpace`: identification
  `V_α(u) = \widetilde{V}_α(u)` for `u : VSpace L` (`Remark \ref{Rem.V_alp}`, Fact 3).

## Source correspondence

* `main.tex`:
  * `Remark \ref{Rem.V_alp}` (Fact 3): `vAlpha_eq_vTilde_of_vSpace`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_10417

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Topology

/-! ### Sobolev Embedding `H¹(-L, L) → W^{1,1}(-L, L)`, Primitives, and Density -/

section PrimitivesAndDensity

/-- Canonical inclusion `H¹(-L, L) → W^{1,1}(-L, L)` on the bounded interval `(-L, L)`. -/
def toW11Space {L : ℝ} (u : VSpace L) : W11Space L :=
  have : IsFiniteMeasure (volume.restrict ((omegaInterval L : Opens ℝ) : Set ℝ)) := ⟨by simp⟩
  TauCeti.W1p.ofExponentLE (by norm_num : (1 : ℝ≥0∞) ≤ 2) u

/-- On `u : VSpace L`, `vTilde α (toW11Space u)` equals `∫ x in Ioo (-L) L, α(x) |∂_x u(x)|`. -/
theorem vTilde_toW11Space {L : ℝ} (α u : VSpace L) :
    vTilde α (toW11Space u) =
      ∫ x in Ioo (-L) L, TauCeti.W1p.value α x * |TauCeti.W1p.gradient u x| := by
  have : IsFiniteMeasure (volume.restrict ((omegaInterval L : Opens ℝ) : Set ℝ)) := ⟨by simp⟩
  rw [vTilde_def]
  refine integral_congr_ae ?_
  filter_upwards [(TauCeti.W1p.coeFn_gradient_ofExponentLE
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) u).eventuallyEq] with x hx
  have hx' : TauCeti.W1p.gradient (toW11Space u) x = TauCeti.W1p.gradient u x := hx
  rw [hx']

/-- Every `g : HSpace L` admits an antiderivative `u : VSpace L` vanishing at `-L` with
`W1p.gradient u = g` and `contRep hL u ⟨L, _⟩ = ∫ x in Ioo (-L) L, g x`. -/
theorem exists_vSpace_primitive {L : ℝ} (hL : 0 < L) (g : HSpace L) :
    ∃ u : VSpace L,
      TauCeti.W1p.gradient u = g ∧
      contRep hL u ⟨-L, left_mem_Icc.2 (neg_lt_self hL).le⟩ = 0 ∧
      contRep hL u ⟨L, right_mem_Icc.2 (neg_lt_self hL).le⟩ = ∫ x in Ioo (-L) L, g x := by
  have hab : -L < L := neg_lt_self hL
  have hg_int : IntegrableOn (g : ℝ → ℝ) (Ioo (-L) L) volume :=
    (Lp.memLp g).integrable (by norm_num)
  let F : ℝ → ℝ := fun t ↦ ∫ s in (-L)..t, g s
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (-L) L, isOpen_Ioo⟩ F (g : ℝ → ℝ) 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left hg_int
  have hF_cont : ContinuousOn F (Icc (-L) L) := by
    rw [← uIcc_of_le hab.le]
    exact intervalIntegral.continuousOn_primitive_interval
      (by rw [uIcc_of_le hab.le]; exact hg_int.congr_set_ae Ioo_ae_eq_Icc.symm)
  have hF_ac : AbsolutelyContinuousOnInterval F (-L) L :=
    hweak.absolutelyContinuousOnInterval hg_int hF_cont EventuallyEq.rfl hab.le
  have hF_da : ∀ᵐ t, t ∈ uIoc (-L) L → HasDerivAt F (g t) t :=
    hweak.ae_hasDerivAt (hF_cont.mono Ioo_subset_Icc_self) EventuallyEq.rfl hab.le
  have hderiv_ae : deriv F =ᵐ[volume.restrict (Ioo (-L) L)] (g : ℝ → ℝ) := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
    filter_upwards [hF_da] with t hdt htI
    exact (hdt (uIoc_of_le hab.le ▸ Ioo_subset_Ioc_self htI)).deriv
  obtain ⟨u0, hu_val, hu_grad⟩ :=
    hF_ac.exists_w1p_value_gradient_ae_eq ((Lp.memLp g).ae_eq hderiv_ae.symm)
  let u : VSpace L := u0
  have hu_grad_eq : TauCeti.W1p.gradient u = g := Lp.ext (hu_grad.trans hderiv_ae)
  let Fc : C(Icc (-L) L, ℝ) := ⟨fun t ↦ F t, hF_cont.domRestrict⟩
  have hrep_eq : contRep hL u = Fc := by
    rw [contRep_def]
    apply (TauCeti.W1p.intervalRepresentativeL_eq_iff hab u0 Fc).2
    filter_upwards [hu_val, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, projIcc_of_mem hab.le (Ioo_subset_Icc_self htI)]
    rfl
  refine ⟨u, hu_grad_eq, ?_, ?_⟩
  · rw [hrep_eq]
    change F (-L) = 0
    dsimp only [F]
    exact intervalIntegral.integral_same
  · rw [hrep_eq]
    change F L = ∫ x in Ioo (-L) L, g x
    dsimp only [F]
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]

/-- `V0Space L` is dense in `HSpace L` via `TauCeti.W1p.value`. -/
theorem exists_v0Space_tendsto_hSpace {L : ℝ} (f : HSpace L) :
    ∃ ψ : ℕ → V0Space L,
      Tendsto (fun n ↦ TauCeti.W1p.value (ψ n).1) atTop (𝓝 f) := by
  have hdense : DenseRange
      (TauCeti.W1p0.valueL (mu := volume) (Omega := omegaInterval L) (p := 2)) :=
    TauCeti.W1p0.denseRange_valueL_two
  obtain ⟨u, hu_range, hu_tendsto⟩ := mem_closure_iff_seq_limit.1 (hdense f)
  choose ψ hψ using hu_range
  refine ⟨ψ, ?_⟩
  have heq : (fun n ↦ TauCeti.W1p.value (ψ n).1) = u := by
    funext n
    rw [← TauCeti.W1p0.valueL_apply, hψ n]
  rw [heq]
  exact hu_tendsto

/-- Clamping `ψ : V0Space L` to `[-1, 1]` via `max (-1) (min 1 ψ)` preserves `V0Space L`. -/
theorem exists_clamp_v0Space {L : ℝ} (hL : 0 < L) (ψ : V0Space L) :
    ∃ ψc : V0Space L,
      (∀ x : Icc (-L) L, contRep hL ψc.1 x = max (-1) (min 1 (contRep hL ψ.1 x))) ∧
      (∀ x : Icc (-L) L, |contRep hL ψc.1 x| ≤ 1) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (-L) L), ∀ r : ℝ, |r| ≤ 1 →
        |TauCeti.W1p.value ψc.1 x - r| ≤ |TauCeti.W1p.value ψ.1 x - r|) := by
  have hab : -L < L := neg_lt_self hL
  have hfin : IsFiniteMeasure (volume.restrict ((omegaInterval L : Opens ℝ) : Set ℝ)) := ⟨by simp⟩
  let c1 : VSpace L :=
    TauCeti.W1p.const (mu := volume) (Omega := omegaInterval L) (p := 2) (1 : ℝ)
  have hc1_rep : ∀ x : Icc (-L) L, contRep hL c1 x = 1 := fun x ↦
    congrArg (fun g : C(Icc (-L) L, ℝ) ↦ g x)
      (TauCeti.W1p.intervalRepresentativeL_const hab (1 : ℝ))
  let p1 : VSpace L := posPartVSpace (ψ.1 + c1)
  let p2 : VSpace L := posPartVSpace ((2 : ℝ) • c1 - p1)
  let ψ0 : VSpace L := c1 - p2
  have hrep_add : ∀ u v : VSpace L, ∀ x : Icc (-L) L,
      contRep hL (u + v) x = contRep hL u x + contRep hL v x := fun u v x ↦
    congrArg (fun g : C(Icc (-L) L, ℝ) ↦ g x)
      (map_add (TauCeti.W1p.intervalRepresentativeL hab) u v)
  have hrep_sub : ∀ u v : VSpace L, ∀ x : Icc (-L) L,
      contRep hL (u - v) x = contRep hL u x - contRep hL v x := fun u v x ↦
    congrArg (fun g : C(Icc (-L) L, ℝ) ↦ g x)
      (map_sub (TauCeti.W1p.intervalRepresentativeL hab) u v)
  have hrep_smul : ∀ (a : ℝ) (u : VSpace L), ∀ x : Icc (-L) L,
      contRep hL (a • u) x = a * contRep hL u x := fun a u x ↦
    congrArg (fun g : C(Icc (-L) L, ℝ) ↦ g x)
      (map_smul (TauCeti.W1p.intervalRepresentativeL hab) a u)
  have hψ0_rep : ∀ x : Icc (-L) L,
      contRep hL ψ0 x = max (-1) (min 1 (contRep hL ψ.1 x)) := by
    intro x
    dsimp only [ψ0, p2, p1]
    rw [hrep_sub, hc1_rep, contRep_posPartVSpace, hrep_sub, hrep_smul, hc1_rep,
      contRep_posPartVSpace, hrep_add, hc1_rep]
    set t := contRep hL ψ.1 x
    clear_value t
    rcases le_total t (-1) with ht1 | ht1
    · have h1 : max (t + 1) 0 = 0 := max_eq_right (by linarith)
      have h2 : max (2 * 1 - max (t + 1) 0) 0 = 2 := by rw [h1]; norm_num
      have h3 : min 1 t = t := min_eq_right (by linarith)
      have h4 : max (-1) t = -1 := max_eq_left ht1
      rw [h2, h3, h4]; norm_num
    · rcases le_total t 1 with ht2 | ht2
      · have h1 : max (t + 1) 0 = t + 1 := max_eq_left (by linarith)
        have h2 : max (2 * 1 - max (t + 1) 0) 0 = 1 - t := by
          rw [h1]
          exact (max_eq_left (by linarith)).trans (by ring)
        have h3 : min 1 t = t := min_eq_right ht2
        have h4 : max (-1) t = t := max_eq_right ht1
        rw [h2, h3, h4]; ring
      · have h1 : max (t + 1) 0 = t + 1 := max_eq_left (by linarith)
        have h2 : max (2 * 1 - max (t + 1) 0) 0 = 0 := by
          rw [h1]; exact max_eq_right (by linarith)
        have h3 : min 1 t = 1 := min_eq_left ht2
        rw [h2, h3]; norm_num
  have hψ0_mem : ψ0 ∈ V0Space L := by
    rw [mem_v0Space_iff_bdryTrace_eq_zero hL]
    have htr := (mem_v0Space_iff_bdryTrace_eq_zero hL ψ.1).1 ψ.2
    rw [bdryTrace_def, TauCeti.W1p.intervalTraceL_apply hab ψ.1, ← contRep_def hL] at htr
    have hL1 : contRep hL ψ.1 ⟨-L, left_mem_Icc.2 hab.le⟩ = 0 :=
      (congrArg Prod.fst htr).trans Prod.fst_zero
    have hL2 : contRep hL ψ.1 ⟨L, right_mem_Icc.2 hab.le⟩ = 0 :=
      (congrArg Prod.snd htr).trans Prod.snd_zero
    rw [bdryTrace_def, TauCeti.W1p.intervalTraceL_apply hab ψ0, ← contRep_def hL]
    ext
    · simp only [Prod.fst_zero]
      rw [hψ0_rep, hL1]; norm_num
    · simp only [Prod.snd_zero]
      rw [hψ0_rep, hL2]; norm_num
  refine ⟨⟨ψ0, hψ0_mem⟩, hψ0_rep, fun x ↦ ?_, ?_⟩
  · rw [hψ0_rep]
    set t := contRep hL ψ.1 x
    rw [abs_le]
    constructor
    · exact le_max_left (-1) _
    · exact max_le (by norm_num) (min_le_left 1 t)
  · filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab ψ0,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab ψ.1,
      ae_restrict_mem measurableSet_Ioo] with x hx0 hxψ hxI r hr
    have hx0' : TauCeti.W1p.value ψ0 x = contRep hL ψ0 (projIcc (-L) L hab.le x) := hx0
    have hxψ' : TauCeti.W1p.value ψ.1 x = contRep hL ψ.1 (projIcc (-L) L hab.le x) := hxψ
    rw [hx0', hxψ', projIcc_of_mem hab.le (Ioo_subset_Icc_self hxI), hψ0_rep]
    set t := contRep hL ψ.1 ⟨x, Ioo_subset_Icc_self hxI⟩
    rcases abs_le.1 hr with ⟨hr1, hr2⟩
    rcases le_total t (-1) with ht1 | ht1
    · have h1 : max (-1) (min 1 t) = -1 := by
        rw [min_eq_right (by linarith), max_eq_left ht1]
      rw [h1, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rcases le_total t 1 with ht2 | ht2
      · have h1 : max (-1) (min 1 t) = t := by
          rw [min_eq_right ht2, max_eq_right ht1]
        rw [h1]
      · have h1 : max (-1) (min 1 t) = 1 := by
          rw [min_eq_left ht2, max_eq_right (by norm_num)]
        rw [h1, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith

end PrimitivesAndDensity

/-! ### Identification of `V_α` on `H¹(-L, L)` (`Remark \ref{Rem.V_alp}`, Fact 3) -/

section VAlphaOnH1

/-- **Identification of `V_α` on `H¹(-L, L)` (`Remark \ref{Rem.V_alp}`, Fact 3)**:
for every `u : VSpace L`, `vAlpha hL α (W1p.value u) = ((vTilde α (toW11Space u) : ℝ) : EReal)`. -/
theorem vAlpha_eq_vTilde_of_vSpace {L : ℝ} {hL : 0 < L} {α β : VSpace L}
    (hcoeff : CoeffHypothesis hL α β) (u : VSpace L) :
    vAlpha hL α (TauCeti.W1p.value u) = ((vTilde α (toW11Space u) : ℝ) : EReal) := by
  have hab : -L < L := neg_lt_self hL
  let vu : HSpace L := TauCeti.W1p.value u
  change vAlpha hL α vu = ((vTilde α (toW11Space u) : ℝ) : EReal)
  obtain ⟨Mα, hMα0, hMα⟩ := exists_contRep_abs_le hL α
  have hα_abs : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |TauCeti.W1p.value α x| ≤ Mα :=
    ae_abs_value_le_of_contRep_le hL α hMα
  have hupper : vAlpha hL α vu ≤ ((vTilde α (toW11Space u) : ℝ) : EReal) := by
    rw [vAlpha_def]
    refine sSup_le ?_
    rintro _ ⟨φ, hφ, rfl⟩
    rw [EReal.coe_le_coe_iff, vTilde_toW11Space]
    have hibp := integral_value_mul_gradient_eq_neg_of_mem_v0Space hL u hφ.1
    have hcomm : ∫ x in Ioo (-L) L, vu x * TauCeti.W1p.gradient φ x =
        -∫ x in Ioo (-L) L, TauCeti.W1p.value φ x * TauCeti.W1p.gradient u x := by
      have heq : ∫ x in Ioo (-L) L, TauCeti.W1p.value φ x * TauCeti.W1p.gradient u x =
          ∫ x in Ioo (-L) L, TauCeti.W1p.gradient u x * TauCeti.W1p.value φ x := by
        refine integral_congr_ae ?_; filter_upwards with x; ring
      change ∫ x in Ioo (-L) L, TauCeti.W1p.value u x * TauCeti.W1p.gradient φ x = _
      linarith
    rw [hcomm, ← MeasureTheory.integral_neg]
    have hφ_abs : ∀ᵐ x ∂volume.restrict (Ioo (-L) L),
        |TauCeti.W1p.value φ x| ≤ TauCeti.W1p.value α x := by
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab φ,
        TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab α,
        ae_restrict_mem measurableSet_Ioo] with x hxφ hxα hxI
      have hxφ' : TauCeti.W1p.value φ x = contRep hL φ (projIcc (-L) L hab.le x) := hxφ
      have hxα' : TauCeti.W1p.value α x = contRep hL α (projIcc (-L) L hab.le x) := hxα
      rw [hxφ', hxα']
      exact hφ.2 _
    have hint_lhs : Integrable (fun x ↦ -(TauCeti.W1p.value φ x * TauCeti.W1p.gradient u x))
        (volume.restrict (Ioo (-L) L)) :=
      ((Lp.memLp (TauCeti.W1p.value φ)).integrable_mul
        (Lp.memLp (TauCeti.W1p.gradient u))).neg
    have hint_rhs : Integrable (fun x ↦ TauCeti.W1p.value α x * |TauCeti.W1p.gradient u x|)
        (volume.restrict (Ioo (-L) L)) :=
      (memLp_two_bdd_mul (Lp.aestronglyMeasurable _) Mα hα_abs
        (Lp.memLp (TauCeti.W1p.gradient u)).norm).integrable (by norm_num)
    refine integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [hφ_abs] with x hx
    calc -(TauCeti.W1p.value φ x * TauCeti.W1p.gradient u x)
        ≤ |TauCeti.W1p.value φ x * TauCeti.W1p.gradient u x| := neg_le_abs _
      _ = |TauCeti.W1p.value φ x| * |TauCeti.W1p.gradient u x| := abs_mul _ _
      _ ≤ TauCeti.W1p.value α x * |TauCeti.W1p.gradient u x| :=
          mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  refine le_antisymm hupper ?_
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (-L) L)) := ⟨by simp⟩
  let sgnGrad : ℝ → ℝ := fun x ↦
    if 0 < TauCeti.W1p.gradient u x then 1
    else if TauCeti.W1p.gradient u x < 0 then -1
    else 0
  have hsgn_meas : AEStronglyMeasurable sgnGrad (volume.restrict (Ioo (-L) L)) := by
    have hm : AEMeasurable (fun x : ℝ ↦ TauCeti.W1p.gradient u x)
        (volume.restrict (Ioo (-L) L)) :=
      (Lp.aestronglyMeasurable (TauCeti.W1p.gradient u)).aemeasurable
    change AEStronglyMeasurable
      ((fun y : ℝ ↦ if 0 < y then (1 : ℝ) else if y < 0 then -1 else 0) ∘
        fun x : ℝ ↦ TauCeti.W1p.gradient u x)
      (volume.restrict (Ioo (-L) L))
    refine (Measurable.comp_aemeasurable ?_ hm).aestronglyMeasurable
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have hsgn_abs : ∀ᵐ x ∂volume.restrict (Ioo (-L) L), |sgnGrad x| ≤ 1 := by
    filter_upwards with x
    dsimp only [sgnGrad]
    split_ifs <;> norm_num
  have hsgn_mul : ∀ x : ℝ, sgnGrad x * TauCeti.W1p.gradient u x = |TauCeti.W1p.gradient u x| := by
    intro x
    dsimp only [sgnGrad]
    split_ifs with h1 h2
    · rw [one_mul, abs_of_pos h1]
    · rw [neg_one_mul, abs_of_neg h2]
    · have h0 : TauCeti.W1p.gradient u x = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
      rw [h0, mul_zero, abs_zero]
  let sgnLp : HSpace L := toHSpace (memLp_two_of_ae_abs_le hsgn_meas 1 hsgn_abs)
  obtain ⟨ψ, hψ_lim⟩ := exists_v0Space_tendsto_hSpace sgnLp
  let C : ℝ := (Mα + 1) * (‖TauCeti.W1p.gradient u‖ + 1)
  have hC_pos : 0 < C := by positivity
  have hlower : ∀ δ > 0,
      ((vTilde α (toW11Space u) - δ : ℝ) : EReal) ≤ vAlpha hL α vu := by
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hψ_lim (δ / C) (div_pos hδ hC_pos)
    obtain ⟨ψc, hψc_rep, hψc_abs1, hψc_lip⟩ := exists_clamp_v0Space hL (ψ N)
    obtain ⟨φ, hφ_val, _, hφ_rep, hφ_v0⟩ := exists_mul_vSpace hL α ψc.1
    have hφ_mem : φ ∈ admissibleTestSet hL α := by
      refine ⟨hφ_v0 (Or.inr ψc.2), fun x ↦ ?_⟩
      rw [hφ_rep x, abs_mul, abs_of_nonneg (hcoeff.alpha_nonneg x)]
      exact mul_le_of_le_one_right (hcoeff.alpha_nonneg x) (hψc_abs1 x)
    have hneg_φ_mem : -φ ∈ admissibleTestSet hL α := by
      refine ⟨Submodule.neg_mem _ hφ_mem.1, fun x ↦ ?_⟩
      have hneg_rep : contRep hL (-φ) x = -contRep hL φ x :=
        congrArg (fun g : C(Icc (-L) L, ℝ) ↦ g x)
          (map_neg (TauCeti.W1p.intervalRepresentativeL hab) φ)
      rw [hneg_rep, abs_neg]
      exact hφ_mem.2 x
    have hle_sup : ((∫ x in Ioo (-L) L,
        vu x * TauCeti.W1p.gradient (-φ) x : ℝ) : EReal) ≤ vAlpha hL α vu := by
      rw [vAlpha_def]
      exact le_sSup (α := EReal) ⟨-φ, hneg_φ_mem, rfl⟩
    have hibp := integral_value_mul_gradient_eq_neg_of_mem_v0Space hL u hφ_mem.1
    have hgrad_neg : (TauCeti.W1p.gradient (-φ) : HSpace L) = -TauCeti.W1p.gradient φ := by
      rw [← TauCeti.W1p.gradientL_apply, map_neg, TauCeti.W1p.gradientL_apply]
    have hint_eq : ∫ x in Ioo (-L) L,
        vu x * TauCeti.W1p.gradient (-φ) x =
        ∫ x in Ioo (-L) L,
          TauCeti.W1p.value α x * TauCeti.W1p.value ψc.1 x * TauCeti.W1p.gradient u x := by
      have h1 : ∫ x in Ioo (-L) L,
          vu x * TauCeti.W1p.gradient (-φ) x =
          -∫ x in Ioo (-L) L, TauCeti.W1p.value u x * TauCeti.W1p.gradient φ x := by
        rw [← MeasureTheory.integral_neg]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_neg (TauCeti.W1p.gradient φ : HSpace L)] with x hx
        have hwx : TauCeti.W1p.gradient (-φ) x = -TauCeti.W1p.gradient φ x := by
          have h1' : (TauCeti.W1p.gradient (-φ) : HSpace L) x =
              (-(TauCeti.W1p.gradient φ : HSpace L)) x :=
            congrArg (fun f : HSpace L ↦ f x) hgrad_neg
          exact h1'.trans hx
        change TauCeti.W1p.value u x * TauCeti.W1p.gradient (-φ) x = _
        rw [hwx]; ring
      rw [h1, hibp, neg_neg]
      refine integral_congr_ae ?_
      filter_upwards [hφ_val] with x hx
      rw [hx]; ring
    have hint1 : Integrable (fun x ↦ TauCeti.W1p.value α x * |TauCeti.W1p.gradient u x|)
        (volume.restrict (Ioo (-L) L)) :=
      (memLp_two_bdd_mul (Lp.aestronglyMeasurable _) Mα hα_abs
        (Lp.memLp (TauCeti.W1p.gradient u)).norm).integrable (by norm_num)
    have hint2 : Integrable (fun x ↦
        TauCeti.W1p.value α x * TauCeti.W1p.value ψc.1 x * TauCeti.W1p.gradient u x)
        (volume.restrict (Ioo (-L) L)) :=
      ((memLp_two_bdd_mul (Lp.aestronglyMeasurable _) Mα hα_abs
        (Lp.memLp (TauCeti.W1p.value ψc.1))).integrable_mul
          (Lp.memLp (TauCeti.W1p.gradient u))).congr
        (ae_of_all _ fun x ↦ rfl)
    let vψN : HSpace L := TauCeti.W1p.value (ψ N).1
    have herr_le : |(∫ x in Ioo (-L) L, TauCeti.W1p.value α x * |TauCeti.W1p.gradient u x|) -
        (∫ x in Ioo (-L) L,
          TauCeti.W1p.value α x * TauCeti.W1p.value ψc.1 x * TauCeti.W1p.gradient u x)| ≤
        Mα * (‖vψN - sgnLp‖ * ‖TauCeti.W1p.gradient u‖) := by
      rw [← integral_sub hint1 hint2]
      have hdom : Integrable (fun x ↦
          Mα * (‖(vψN - sgnLp) x‖ * ‖TauCeti.W1p.gradient u x‖))
          (volume.restrict (Ioo (-L) L)) :=
        (((Lp.memLp (vψN - sgnLp)).norm.integrable_mul
          (Lp.memLp (TauCeti.W1p.gradient u)).norm)).const_mul Mα
      calc |∫ x in Ioo (-L) L, (TauCeti.W1p.value α x * |TauCeti.W1p.gradient u x| -
            TauCeti.W1p.value α x * TauCeti.W1p.value ψc.1 x * TauCeti.W1p.gradient u x)|
          ≤ ∫ x in Ioo (-L) L, |TauCeti.W1p.value α x * |TauCeti.W1p.gradient u x| -
              TauCeti.W1p.value α x * TauCeti.W1p.value ψc.1 x * TauCeti.W1p.gradient u x| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ x in Ioo (-L) L,
              Mα * (‖(vψN - sgnLp) x‖ * ‖TauCeti.W1p.gradient u x‖) := by
            refine integral_mono_ae (hint1.sub hint2).abs hdom ?_
            filter_upwards [hα_abs, hψc_lip, hsgn_abs,
              toHSpace_ae_eq (memLp_two_of_ae_abs_le hsgn_meas 1 hsgn_abs),
              Lp.coeFn_sub vψN sgnLp] with x hxα hlip hs1 hsgn hsub
            have hfac : TauCeti.W1p.value α x * |TauCeti.W1p.gradient u x| -
                TauCeti.W1p.value α x * TauCeti.W1p.value ψc.1 x * TauCeti.W1p.gradient u x =
                TauCeti.W1p.value α x * (sgnGrad x - TauCeti.W1p.value ψc.1 x) *
                  TauCeti.W1p.gradient u x := by
              rw [← hsgn_mul x]; ring
            rw [hfac, abs_mul, abs_mul, abs_sub_comm]
            have hlip' := hlip (sgnGrad x) hs1
            rw [← hsgn] at hlip'
            have hsub' : (vψN - sgnLp) x = TauCeti.W1p.value (ψ N).1 x - sgnLp x := hsub
            rw [hsub', Real.norm_eq_abs, Real.norm_eq_abs, ← hsgn]
            calc |TauCeti.W1p.value α x| * |TauCeti.W1p.value ψc.1 x - sgnLp x| *
                  |TauCeti.W1p.gradient u x|
                ≤ Mα * |TauCeti.W1p.value (ψ N).1 x - sgnLp x| * |TauCeti.W1p.gradient u x| :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul hxα hlip' (abs_nonneg _) hMα0) (abs_nonneg _)
              _ = Mα * (|TauCeti.W1p.value (ψ N).1 x - sgnLp x| *
                    |TauCeti.W1p.gradient u x|) := by ring
        _ = Mα * ∫ x in Ioo (-L) L,
              ‖(vψN - sgnLp) x‖ * ‖TauCeti.W1p.gradient u x‖ :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ Mα * (‖vψN - sgnLp‖ * ‖TauCeti.W1p.gradient u‖) := by
            refine mul_le_mul_of_nonneg_left ?_ hMα0
            let gu : HSpace L := TauCeti.W1p.gradient u
            have hcs := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
              (μ := volume.restrict (Ioo (-L) L))
              (⟨by norm_num, by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
              (by rw [ENNReal.ofReal_ofNat]; exact Lp.memLp (vψN - sgnLp))
              (by rw [ENNReal.ofReal_ofNat]; exact Lp.memLp gu)
            have hn1 : (∫ x in Ioo (-L) L, ‖(vψN - sgnLp) x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
                ‖vψN - sgnLp‖ := by
              have hsq : ∫ x in Ioo (-L) L, ‖(vψN - sgnLp) x‖ ^ (2 : ℝ) = ‖vψN - sgnLp‖ ^ 2 := by
                rw [← real_inner_self_eq_norm_sq, inner_hSpace_eq_integral]
                refine integral_congr_ae ?_
                filter_upwards with x
                rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]
              rw [hsq, ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg _)]
              norm_num
            have hn2 : (∫ x in Ioo (-L) L, ‖gu x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) =
                ‖TauCeti.W1p.gradient u‖ := by
              change (∫ x in Ioo (-L) L, ‖gu x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖gu‖
              have hsq : ∫ x in Ioo (-L) L, ‖gu x‖ ^ (2 : ℝ) = ‖gu‖ ^ 2 := by
                rw [← real_inner_self_eq_norm_sq, inner_hSpace_eq_integral]
                refine integral_congr_ae ?_
                filter_upwards with x
                rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]
              rw [hsq, ← Real.rpow_natCast, Nat.cast_ofNat, ← Real.rpow_mul (norm_nonneg _)]
              norm_num
            rwa [hn1, hn2] at hcs
    have hN' : ‖vψN - sgnLp‖ < δ / C := by
      rw [← dist_eq_norm]
      exact hN N le_rfl
    have hlt_δ : Mα * (‖vψN - sgnLp‖ * ‖TauCeti.W1p.gradient u‖) < δ := by
      have h1 : ‖vψN - sgnLp‖ * ‖TauCeti.W1p.gradient u‖ ≤
          (δ / C) * (‖TauCeti.W1p.gradient u‖ + 1) :=
        mul_le_mul hN'.le (by linarith) (norm_nonneg _) (div_nonneg hδ.le hC_pos.le)
      calc Mα * (‖vψN - sgnLp‖ * ‖TauCeti.W1p.gradient u‖)
          < (Mα + 1) * ((δ / C) * (‖TauCeti.W1p.gradient u‖ + 1)) :=
            mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by linarith) h1 hMα0 (by positivity)
        _ = δ := by
            dsimp only [C]
            field_simp [hC_pos.ne']
    have hdiff_le : vTilde α (toW11Space u) - δ ≤
        ∫ x in Ioo (-L) L, vu x * TauCeti.W1p.gradient (-φ) x := by
      rw [vTilde_toW11Space, hint_eq]
      have habs := abs_sub_le_iff.1 herr_le
      linarith [habs.1]
    exact (EReal.coe_le_coe_iff.2 hdiff_le).trans hle_sup
  have hV_ne_top : vAlpha hL α vu ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hupper
  lift vAlpha hL α vu to ℝ using
    ⟨hV_ne_top, vAlpha_ne_bot hcoeff _⟩ with v hv
  rw [EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have h1 := EReal.coe_le_coe_iff.1 (hlower δ hδ)
  linarith

end VAlphaOnH1

end Papers.arxiv_2104_10417

end
