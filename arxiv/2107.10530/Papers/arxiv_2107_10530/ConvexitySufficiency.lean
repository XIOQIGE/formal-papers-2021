module

/-
Source paper attribution (adapted work):
Diego Berti, Andrea Corli, and Luisa Malaguti, "Diffusion-convection reaction equations with
sign-changing diffusivity and bistable reaction term", arXiv:2107.10530 (v1),
https://arxiv.org/abs/2107.10530. Copyright © 2021 Diego Berti, Andrea Corli, and Luisa
Malaguti. Adapted under Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
This Lean 4 module is an AI-generated formalization adapted from the source preprint; there is no
endorsement by the original authors.
-/

public import Papers.arxiv_2107_10530.Multiplicity
public import Mathlib.Analysis.Convex.Function

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convex Flux Conditions, Strictly Concave Sufficiency Criteria, and Concrete Witnesses

This module formalizes Theorem 2.2 (necessary and sufficient conditions under convex flux `f`),
Theorem 2.3 and Remark 5.3 (explicit difference-quotient sufficiency criteria and speed-interval
consequences under strictly concave flux `f` across `γ < α`, `α = γ`, and `α < γ`), automatic
interior difference-quotient boundedness lemmas, and concrete polynomial / Hölder non-vacuity
witnesses for Berti, Corli, and Malaguti (`arXiv:2107.10530v1`, Sections 2 and 5).

## Main declarations (`namespace Papers.arxiv_2107_10530`)

* **Theorem 2.2 (``)**: `convexSigma`, `convexSigma_def`, `convexSigma_apply`,
  `reactionDiffMax`, `reactionDiffMax_def`, `reactionDiffMax_apply`, `thm_f_convex_nec`,
  `thm_f_convex_suff`, `thm_f_convex`.
* **Automatic boundedness**: `bddAbove_diffQuotient_Dg_gamma_of_differentiableAt`,
  `bddAbove_diffQuotient_Dg_gamma_of_alpha_eq_gamma`, `bddAbove_diffQuotient_Dg_alpha`.
* **Theorem 2.3 & Remark 5.3 (``)**: `th_sufficient_conditions_gt`,
  `th_sufficient_conditions_eq`, `th_sufficient_conditions_lt`, `th_sufficient_conditions`.
* **Non-vacuity witnesses**: `thm_f_convex_suff_witness`, `th_sufficient_conditions_gt_witness`,
  `th_sufficient_conditions_eq_witness`, `th_sufficient_conditions_lt_witness`.

## Formalization notes

None. `BddAbove` on `diffQuotient (fun ρ ↦ D ρ * g ρ) 1` guards `Real.sSup` against returning `0`
when the slope at `1` is unbounded (`+∞` in extended-real arithmetic), while boundedness of the
interior difference quotients at `γ` and `α` holds unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff intervalIntegral

namespace Papers.arxiv_2107_10530

/-! ### 1. Shared Energy, Integral, and Difference-Quotient Helpers -/

section Helpers

private lemma sq_sub_eq_two_integral_of_ode {h q z : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hh : ContinuousOn h (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hz : ContinuousOn z (Icc a b)) (hz_ne : ∀ ρ ∈ Ioo a b, z ρ ≠ 0)
    (hz_ode : ∀ ρ ∈ Ioo a b, HasDerivAt z (h ρ - c - q ρ / z ρ) ρ) :
    z b ^ 2 - z a ^ 2 = 2 * ∫ ρ in a..b, ((h ρ - c) * z ρ - q ρ) := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  have hF_cont : ContinuousOn (fun ρ ↦ z ρ ^ 2) (uIcc a b) := hu ▸ hz.pow 2
  have hf'_cont : ContinuousOn (fun ρ ↦ 2 * ((h ρ - c) * z ρ - q ρ)) (uIcc a b) :=
    hu ▸ continuousOn_const.mul (((hh.sub continuousOn_const).mul hz).sub hq)
  rw [← intervalIntegral.integral_eq_sub_of_hasDeriv_right hF_cont (fun ρ hρ ↦ by
      rw [min_eq_left hab, max_eq_right hab] at hρ
      exact ((hz_ode ρ hρ).pow 2 |>.congr_deriv
        (by field_simp [hz_ne ρ hρ]; ring)).hasDerivWithinAt) hf'_cont.intervalIntegrable,
    intervalIntegral.integral_const_mul]

private lemma integral_ode_zero_endpoints {h q z : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hh : ContinuousOn h (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hz : ContinuousOn z (Icc a b)) (hza : z a = 0) (hzb : z b = 0)
    (hz_ne : ∀ ρ ∈ Ioo a b, z ρ ≠ 0)
    (hz_ode : ∀ ρ ∈ Ioo a b, HasDerivAt z (h ρ - c - q ρ / z ρ) ρ) :
    ∫ ρ in a..b, (h ρ - c) * z ρ = ∫ ρ in a..b, q ρ := by
  have he := sq_sub_eq_two_integral_of_ode hab hh hq hz hz_ne hz_ode
  rw [hzb, hza, zero_pow two_ne_zero, sub_self] at he
  have hsub := intervalIntegral.integral_sub (μ := volume)
    (f := fun ρ ↦ (h ρ - c) * z ρ) (g := q)
    (((hh.sub continuousOn_const).mul hz).intervalIntegrable_of_Icc hab)
    (hq.intervalIntegrable_of_Icc hab)
  linarith

private lemma nonneg_on_Icc_of_Ioo {F : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ F a) (hb : 0 ≤ F b)
    (h : ∀ ρ ∈ Ioo a b, 0 ≤ F ρ) : ∀ ρ ∈ Icc a b, 0 ≤ F ρ := fun ρ hρ ↦ by
  rcases eq_or_lt_of_le hρ.1 with rfl | h1
  · exact ha
  · rcases eq_or_lt_of_le hρ.2 with rfl | h2
    · exact hb
    · exact h ρ ⟨h1, h2⟩

private lemma integral_pos_of_nonneg_of_pos_at {F : ℝ → ℝ} {a b x₀ : ℝ}
    (hF_cont : ContinuousOn F (Icc a b)) (hF_nn : ∀ ρ ∈ Icc a b, 0 ≤ F ρ)
    (hx₀ : x₀ ∈ Ioo a b) (hF_pos : 0 < F x₀) :
    0 < ∫ ρ in a..b, F ρ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hF_cont x₀ (Ioo_subset_Icc_self hx₀)).eventually (Ioi_mem_nhds (half_lt_self hF_pos)))
  let u := max ((a + x₀) / 2) (x₀ - δ / 2)
  let v := min ((x₀ + b) / 2) (x₀ + δ / 2)
  have hau : a ≤ u := (by linarith [hx₀.1] : a ≤ (a + x₀) / 2).trans (le_max_left _ _)
  have hux₀ : u < x₀ := max_lt (by linarith [hx₀.1]) (by linarith)
  have hx₀v : x₀ < v := lt_min (by linarith [hx₀.2]) (by linarith)
  have huv : u < v := hux₀.trans hx₀v
  have hvb : v ≤ b := (min_le_left _ _).trans (by linarith [hx₀.2])
  have hi : ∀ {p q}, p ≤ q → a ≤ p → q ≤ b → IntervalIntegrable F volume p q :=
    fun hpq h1 h2 ↦ (hF_cont.mono (Icc_subset_Icc h1 h2)).intervalIntegrable_of_Icc hpq
  have hi1 := hi hau le_rfl (huv.le.trans hvb)
  have hi2 := hi huv.le hau hvb
  have hi3 := hi hvb (hau.trans huv.le) le_rfl
  have hnn1 : 0 ≤ ∫ ρ in a..u, F ρ := intervalIntegral.integral_nonneg hau
    fun ρ hρ ↦ hF_nn ρ ⟨hρ.1, hρ.2.trans (huv.le.trans hvb)⟩
  have hnn3 : 0 ≤ ∫ ρ in v..b, F ρ := intervalIntegral.integral_nonneg hvb
    fun ρ hρ ↦ hF_nn ρ ⟨(hau.trans huv.le).trans hρ.1, hρ.2⟩
  have hle := intervalIntegral.integral_mono_on huv.le
    (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ F x₀ / 2) volume u v) hi2 fun ρ hρ ↦ by
      have hdist : ρ ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hρ.1, le_max_right ((a + x₀) / 2) (x₀ - δ / 2)],
          by linarith [hρ.2, min_le_right ((x₀ + b) / 2) (x₀ + δ / 2)]⟩
      exact (hball ⟨hdist, ⟨hau.trans hρ.1, hρ.2.trans hvb⟩⟩).le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  linarith [mul_pos (sub_pos.mpr huv) (half_pos hF_pos)]

private lemma integral_sqrt_zero_to {α : ℝ} (hα : 0 ≤ α) :
    ∫ ρ in (0 : ℝ)..α, Real.sqrt ρ = 2 / 3 * α * Real.sqrt α := by
  have hP_cont : ContinuousOn (fun ρ : ℝ ↦ 2 / 3 * ρ * Real.sqrt ρ) (uIcc 0 α) := by
    rw [uIcc_of_le hα]
    exact ((continuous_const.mul continuous_id).mul Real.continuous_sqrt).continuousOn
  have hint := intervalIntegral.integral_eq_sub_of_hasDeriv_right hP_cont
    (fun ρ hρ ↦ by
      rw [min_eq_left hα, max_eq_right hα] at hρ
      have hsq_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ.1
      have hd := ((hasDerivAt_id ρ).const_mul (2 / 3 : ℝ)).mul (Real.hasDerivAt_sqrt hρ.1.ne')
      refine (hd.congr_deriv ?_).hasDerivWithinAt
      simp only [id_eq]; have := Real.mul_self_sqrt hρ.1.le; field_simp [hsq_pos.ne']; nlinarith)
    Real.continuous_sqrt.continuousOn.intervalIntegrable
  simpa using hint

private lemma deriv_f_eq_derivWithin {f : ℝ → ℝ} (hf : IsConvectionFlux f) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) : deriv f x = derivWithin f (Icc 0 1) x :=
  (hf.hasDerivAt hx).deriv

private lemma bddAbove_diffQuotient_of_hasDerivAt {F : ℝ → ℝ} {a b x₀ L : ℝ} {S : Set ℝ}
    (hF_cont : ContinuousOn F (Icc a b)) (hx₀ : x₀ ∈ Icc a b)
    (hd : HasDerivAt F L x₀) (hS : S ⊆ Icc a b \ {x₀}) :
    BddAbove (diffQuotient F x₀ '' S) := by
  let G : ℝ → ℝ := fun x ↦ if x = x₀ then L else diffQuotient F x₀ x
  have hG_cont : ContinuousOn G (Icc a b) := fun x hx ↦ by
    rcases eq_or_ne x x₀ with rfl | hne
    · have hslope := hasDerivAt_iff_tendsto_slope.mp hd
      rw [ContinuousWithinAt]
      have hins : Icc a b = insert x (Icc a b \ {x}) := by
        ext y; simp only [mem_insert_iff, Set.mem_sdiff, mem_singleton_iff]
        exact ⟨fun h ↦ if e : y = x then Or.inl e else Or.inr ⟨h, e⟩,
          by rintro (rfl | ⟨h, _⟩); exacts [hx, h]⟩
      rw [hins, nhdsWithin_insert]
      refine (tendsto_pure_nhds G x).sup ?_
      have hsub : Icc a b \ {x} ⊆ {x}ᶜ := fun _ hy ↦ hy.2
      have ht : Tendsto G (𝓝[Icc a b \ {x}] x) (𝓝 L) :=
        (hslope.mono_left (nhdsWithin_mono x hsub)).congr'
          (eventually_of_mem self_mem_nhdsWithin fun y hy ↦ by
            have hne' : y ≠ x := hy.2
            simp [G, hne', slope_def_field])
      simpa [G] using ht
    · have hcont_q : ContinuousWithinAt (diffQuotient F x₀) (Icc a b) x :=
        ((hF_cont x hx).sub continuousWithinAt_const).div
          (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr hne)
      refine hcont_q.congr_of_eventuallyEq ?_ (by simp [G, hne])
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)] with y hy
      simp [G, hy]
  refine (isCompact_Icc.image_of_continuousOn hG_cont).bddAbove.mono ?_
  rintro _ ⟨x, hxS, rfl⟩
  obtain ⟨hx_mem, hx_ne⟩ := hS hxS
  exact ⟨x, hx_mem, by simp [G, show x ≠ x₀ from hx_ne]⟩

private lemma integral_derivWithin_f_sub {f D g : ℝ → ℝ} {α γ u v : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    ∫ t in u..v, derivWithin f (Icc 0 1) t = f v - f u := by
  have hsub : uIcc u v ⊆ Icc (0 : ℝ) 1 := by rw [uIcc_of_le huv]; exact Icc_subset_Icc hu hv
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right (hs.convection.continuousOn.mono hsub)
    (fun t ht ↦ ?_) ((hs.convection.continuousOn_derivWithin.mono hsub).intervalIntegrable)
  rw [min_eq_left huv, max_eq_right huv] at ht
  exact (hs.convection.hasDerivAt ⟨hu.trans_lt ht.1, ht.2.trans_le hv⟩).hasDerivWithinAt

private lemma integral_negReflFun_derivWithin {f D g : ℝ → ℝ} {α γ b ψ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hb : b ≤ 1) (hψ1 : 1 - b ≤ ψ) (hψ2 : ψ ≤ 1) :
    ∫ t in (1 - b)..ψ, negReflFun (derivWithin f (Icc 0 1)) t = f (1 - ψ) - f b := by
  rw [show (fun t ↦ negReflFun (derivWithin f (Icc 0 1)) t) =
      fun t ↦ -derivWithin f (Icc 0 1) (1 - t) from rfl, intervalIntegral.integral_neg,
    show ∫ t in (1 - b)..ψ, derivWithin f (Icc 0 1) (1 - t) =
      ∫ s in (1 - ψ)..b, derivWithin f (Icc 0 1) s by
      simpa only [sub_sub_cancel] using intervalIntegral.integral_comp_sub_left
        (derivWithin f (Icc 0 1)) (1 : ℝ) (a := 1 - b) (b := ψ),
    integral_derivWithin_f_sub hs (by linarith) (by linarith) hb, neg_sub]

end Helpers

/-! ### 2. Theorem 2.2: Necessary and Sufficient Conditions for Convex Convection Flux -/

section ConvexFlux

/-- Threshold gap parameter `Σ := h(1) - h(0) + 2 √(sup_{[α, 1)} δ(Dg, 1))` appearing in `(2.7)`
(Theorem 2.2). -/
def convexSigma (f D g : ℝ → ℝ) (α : ℝ) : ℝ :=
  derivWithin f (Icc 0 1) 1 - derivWithin f (Icc 0 1) 0 +
    2 * Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1))

theorem convexSigma_def (f D g : ℝ → ℝ) :
    convexSigma f D g = fun α ↦ derivWithin f (Icc 0 1) 1 - derivWithin f (Icc 0 1) 0 +
      2 * Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)) := by rfl

@[simp, grind =]
theorem convexSigma_apply (f D g : ℝ → ℝ) (α : ℝ) :
    convexSigma f D g α = derivWithin f (Icc 0 1) 1 - derivWithin f (Icc 0 1) 0 +
      2 * Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)) := by rfl

/-- Maximum negative reaction-diffusion product `M := max_{ρ ∈ [0, γ]} -D(ρ) g(ρ)` in `(2.7)`
(Theorem 2.2). -/
def reactionDiffMax (D g : ℝ → ℝ) (γ : ℝ) : ℝ :=
  sSup ((fun ρ ↦ -(D ρ * g ρ)) '' Icc 0 γ)

theorem reactionDiffMax_def (D g : ℝ → ℝ) :
    reactionDiffMax D g = fun γ ↦ sSup ((fun ρ ↦ -(D ρ * g ρ)) '' Icc 0 γ) := by rfl

@[simp, grind =]
theorem reactionDiffMax_apply (D g : ℝ → ℝ) (γ : ℝ) :
    reactionDiffMax D g γ = sSup ((fun ρ ↦ -(D ρ * g ρ)) '' Icc 0 γ) := by rfl

/-- **Theorem 2.2, necessity (``, ``,
``)**: if `(f, D, g)` is a sign-changing bistable system, `f` is convex on
`[0, 1]`, and `φ` is a wavefront of speed `c`, then `γ < α`, `c = critSpeedC1 f D g α γ`,
`derivWithin f (Icc 0 1) α < c`, and `0 < ∫ ρ in 0..α, D ρ * g ρ`. -/
theorem thm_f_convex_nec {f D g : ℝ → ℝ} {α γ c : ℝ} {φ : ℝ → ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hf_conv : ConvexOn ℝ (Icc 0 1) f)
    (hwf : IsWavefront f D g c φ) :
    γ < α ∧ c = critSpeedC1 f D g α γ ∧
      derivWithin f (Icc 0 1) α < c ∧ 0 < ∫ ρ in (0 : ℝ)..α, D ρ * g ρ := by
  let h : ℝ → ℝ := derivWithin f (Icc 0 1)
  have hh_mono : MonotoneOn h (Icc 0 1) :=
    hf_conv.monotoneOn_derivWithin (hs.convection.contDiffOn.differentiableOn one_ne_zero)
  have hα := hs.diffusivity.alpha_mem
  have hαγ : γ < α := by
    by_contra hnot
    have hle : α ≤ γ := not_lt.mp hnot
    obtain ⟨_, hc11, h1_le_c, _⟩ := nec_bounds hs hle hwf
    obtain ⟨h1α, hhL, hqL, hqLp⟩ := leftBranchData hs hle
    have hlt_th : ((-h α : ℝ) : EReal) <
        ODE.shootingThreshold (negReflFun fun t ↦ D t * g t) (negReflFun h) (1 - α) 1 := by
      rw [show -h α = negReflFun h (1 - α) by simp [negReflFun_apply]]
      refine ODE.coe_apply_left_lt_shootingThreshold_of_ge h1α hhL hqL hqLp ⟨α, hα.1, fun ψ hψ ↦ ?_⟩
      simp only [negReflFun_apply, sub_sub_cancel, neg_le_neg_iff]
      exact hh_mono ⟨by linarith [hψ.2], by linarith [hψ.1, hα.2]⟩ (Ioo_subset_Icc_self hα)
        (by linarith [hψ.1])
    have hc11_lt : critSpeedC11 f D g α γ < (h α : EReal) := by
      rw [critSpeedC11_apply, max_reflPt_of_le hle,
        show (h α : EReal) = -((-h α : ℝ) : EReal) by simp, EReal.neg_lt_neg_iff]
      exact hlt_th
    exact (EReal.coe_lt_coe_iff.mp (((EReal.coe_le_coe_iff.mpr h1_le_c).trans hc11).trans_lt
      hc11_lt)).not_ge (hh_mono (Ioo_subset_Icc_self hα) (right_mem_Icc.mpr zero_le_one) hα.2.le)
  obtain ⟨z, hz, _⟩ := exists_firstOrderRedSol_of_wavefront_ge hs hαγ.le hwf
  have hc_eq : c = critSpeedC1 f D g α γ := ((prop1_iff_of_speed hs hαγ).mp ⟨z, hz⟩).2.2
  have hsubR : Icc α 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hα.1.le
  have hsubL : Icc (0 : ℝ) α ⊆ Icc 0 1 := Icc_subset_Icc_right hα.2.le
  have hintR_eq := integral_ode_zero_endpoints hα.2.le
    (hs.convection.continuousOn_derivWithin.mono hsubR) ((continuousOn_mul_Dg hs).mono hsubR)
    (hz.1.mono hsubR) hz.2.2.2.2.1 hz.2.2.2.2.2.1 (fun ρ hρ ↦ (hz.2.2.1 ρ hρ).ne')
    (fun ρ hρ ↦ hz.2.2.2.2.2.2 ρ ⟨⟨hα.1.trans hρ.1, hρ.2⟩, hρ.1.ne'⟩)
  have hintR_neg : ∫ ρ in α..1, D ρ * g ρ < 0 := by
    have hpos := integral_pos_of_nonneg_of_pos_at (F := fun ρ ↦ -(D ρ * g ρ))
      ((continuousOn_mul_Dg hs).mono hsubR).neg
      (nonneg_on_Icc_of_Ioo (by simp [hs.diffusivity.apply_alpha]) (by simp [hs.reaction.map_one])
        fun ρ hρ ↦ neg_nonneg.mpr (mul_neg_of_neg_of_pos (hs.diffusivity.neg_right hρ)
          (hs.reaction.pos_right ⟨hαγ.trans hρ.1, hρ.2⟩)).le)
      (x₀ := (α + 1) / 2) ⟨by linarith [hα.2], by linarith [hα.2]⟩
      (neg_pos.mpr (mul_neg_of_neg_of_pos
        (hs.diffusivity.neg_right ⟨by linarith [hα.2], by linarith [hα.2]⟩)
        (hs.reaction.pos_right ⟨by linarith [hα.2], by linarith [hα.2]⟩)))
    rw [intervalIntegral.integral_neg] at hpos; linarith
  have hc_gt_hα : h α < c := by
    by_contra hnot
    have hz_nn := nonneg_on_Icc_of_Ioo (le_of_eq hz.2.2.2.2.1.symm) (le_of_eq hz.2.2.2.2.2.1.symm)
      fun ρ hρ ↦ (hz.2.2.1 ρ hρ).le
    have hnn : 0 ≤ ∫ ρ in α..1, (h ρ - c) * z ρ := intervalIntegral.integral_nonneg hα.2.le
      fun ρ hρ ↦ mul_nonneg
        (by linarith [not_lt.mp hnot, hh_mono (Ioo_subset_Icc_self hα) (hsubR hρ) hρ.1])
        (hz_nn ρ hρ)
    linarith
  have hintL_raw := integral_ode_zero_endpoints hα.1.le
    (hs.convection.continuousOn_derivWithin.mono hsubL) ((continuousOn_mul_Dg hs).mono hsubL)
    (hz.1.mono hsubL) hz.2.2.2.1 hz.2.2.2.2.1 (fun ρ hρ ↦ (hz.2.1 ρ hρ).ne)
    (fun ρ hρ ↦ hz.2.2.2.2.2.2 ρ ⟨⟨hρ.1, hρ.2.trans hα.2⟩, hρ.2.ne⟩)
  have hintL_eq : ∫ ρ in (0 : ℝ)..α, D ρ * g ρ = ∫ ρ in (0 : ℝ)..α, (c - h ρ) * (-z ρ) :=
    hintL_raw.symm.trans (intervalIntegral.integral_congr fun ρ _ ↦ by ring)
  have hz_np := nonneg_on_Icc_of_Ioo (F := fun ρ ↦ -z ρ) (by simp [hz.2.2.2.1])
    (by simp [hz.2.2.2.2.1]) fun ρ hρ ↦ neg_nonneg.mpr (hz.2.1 ρ hρ).le
  have hintL_pos : 0 < ∫ ρ in (0 : ℝ)..α, (c - h ρ) * (-z ρ) :=
    integral_pos_of_nonneg_of_pos_at
      ((continuousOn_const.sub (hs.convection.continuousOn_derivWithin.mono hsubL)).mul
        (hz.1.mono hsubL).neg)
      (fun ρ hρ ↦ mul_nonneg (by linarith [hh_mono (hsubL hρ) (Ioo_subset_Icc_self hα) hρ.2])
        (hz_np ρ hρ))
      (x₀ := α / 2) ⟨half_pos hα.1, half_lt_self hα.1⟩
      (mul_pos (by
        have := hh_mono ⟨(half_pos hα.1).le, (half_lt_self hα.1).le.trans hα.2.le⟩
          (Ioo_subset_Icc_self hα) (half_lt_self hα.1).le
        linarith) (neg_pos.mpr (hz.2.1 (α / 2) ⟨half_pos hα.1, half_lt_self hα.1⟩)))
  exact ⟨hαγ, hc_eq, hc_gt_hα, hintL_eq ▸ hintL_pos⟩

/-- **Theorem 2.2, sufficiency (``, ``)**:
if `(f, D, g)` is a sign-changing bistable system, `f` is convex on `[0, 1]`,
`diffQuotient (D * g) 1` is bounded above on `[α, 1)`, and `(2.7)` holds, then `γ < α`,
`0 < reactionDiffMax D g γ`, and `admissibleSpeedSet f D g = {critSpeedC1 f D g α γ}` is
nonempty. -/
theorem thm_f_convex_suff {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hf_conv : ConvexOn ℝ (Icc 0 1) f)
    (hbdd : BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1))
    (hcond : 2 * α ^ 2 * convexSigma f D g α / 3 *
      (convexSigma f D g α +
        Real.sqrt (convexSigma f D g α ^ 2 + 2 / α * reactionDiffMax D g γ)) ≤
      ∫ ρ in (0 : ℝ)..α, D ρ * g ρ) :
    γ < α ∧ 0 < reactionDiffMax D g γ ∧
      critSpeedC11 f D g α γ < critSpeedC12 f D g α γ ∧
      critSpeedC32 f D g α γ ≤ (critSpeedC1 f D g α γ : EReal) ∧
      admissibleSpeedSet f D g = {critSpeedC1 f D g α γ} ∧
      (admissibleSpeedSet f D g).Nonempty := by
  let h : ℝ → ℝ := derivWithin f (Icc 0 1)
  have hh_mono : MonotoneOn h (Icc 0 1) :=
    hf_conv.monotoneOn_derivWithin (hs.convection.contDiffOn.differentiableOn one_ne_zero)
  have hα := hs.diffusivity.alpha_mem
  have hγ := hs.reaction.gamma_mem
  let M : ℝ := reactionDiffMax D g γ
  let Sq1 : ℝ := sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)
  let Sig : ℝ := convexSigma f D g α
  have hbddM : BddAbove ((fun ρ ↦ -(D ρ * g ρ)) '' Icc 0 γ) :=
    (isCompact_Icc.image_of_continuousOn
      ((continuousOn_mul_Dg hs).neg.mono (Icc_subset_Icc_right hγ.2.le))).bddAbove
  have hM_pos : 0 < M := by
    let ρ₀ : ℝ := min α γ / 2
    have hρ₀_α : ρ₀ ∈ Ioo (0 : ℝ) α :=
      ⟨half_pos (lt_min hα.1 hγ.1), (half_lt_self (lt_min hα.1 hγ.1)).trans_le (min_le_left _ _)⟩
    have hρ₀_γ : ρ₀ ∈ Ioo (0 : ℝ) γ :=
      ⟨half_pos (lt_min hα.1 hγ.1), (half_lt_self (lt_min hα.1 hγ.1)).trans_le (min_le_right _ _)⟩
    exact (neg_pos.mpr (mul_neg_of_pos_of_neg (hs.diffusivity.pos_left hρ₀_α)
      (hs.reaction.neg_left hρ₀_γ))).trans_le
      (le_csSup hbddM (mem_image_of_mem _ (x := ρ₀) (Ioo_subset_Icc_self hρ₀_γ)))
  have hSq1_pos : 0 < Sq1 := by
    let ρ₁ : ℝ := (max α γ + 1) / 2
    have hmax_lt : max α γ < 1 := max_lt hα.2 hγ.2
    have hρ₁_α : ρ₁ ∈ Ioo α 1 :=
      ⟨(le_max_left α γ).trans_lt (by dsimp [ρ₁]; linarith), by dsimp [ρ₁]; linarith⟩
    have hρ₁_γ : ρ₁ ∈ Ioo γ 1 :=
      ⟨(le_max_right α γ).trans_lt (by dsimp [ρ₁]; linarith), by dsimp [ρ₁]; linarith⟩
    have hval_pos : 0 < diffQuotient (fun ρ ↦ D ρ * g ρ) 1 ρ₁ := by
      rw [diffQuotient_apply, hs.reaction.map_one, mul_zero, sub_zero]
      exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (hs.diffusivity.neg_right hρ₁_α)
        (hs.reaction.pos_right hρ₁_γ)) (sub_neg.mpr hρ₁_α.2)
    exact hval_pos.trans_le (le_csSup hbdd (mem_image_of_mem _ (x := ρ₁) ⟨hρ₁_α.1.le, hρ₁_α.2⟩))
  have hh01 : h 0 ≤ h 1 :=
    hh_mono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  have hSig_pos : 0 < Sig := by
    dsimp [Sig]; rw [convexSigma_apply]; linarith [Real.sqrt_pos.mpr hSq1_pos]
  have hint_pos : 0 < ∫ ρ in (0 : ℝ)..α, D ρ * g ρ := by
    have hα_pos : 0 < α := hα.1
    have : 0 < 2 * α ^ 2 * Sig / 3 * (Sig + Real.sqrt (Sig ^ 2 + 2 / α * M)) := by positivity
    linarith
  have hαγ : γ < α := by
    by_contra hnot
    have hle : α ≤ γ := not_lt.mp hnot
    have hnn : 0 ≤ ∫ ρ in (0 : ℝ)..α, -(D ρ * g ρ) := intervalIntegral.integral_nonneg hα.1.le
      (nonneg_on_Icc_of_Ioo (by simp [hs.reaction.map_zero]) (by simp [hs.diffusivity.apply_alpha])
        fun ρ hρ ↦ neg_nonneg.mpr (mul_neg_of_pos_of_neg (hs.diffusivity.pos_left hρ)
          (hs.reaction.neg_left ⟨hρ.1, hρ.2.trans_le hle⟩)).le)
    rw [intervalIntegral.integral_neg] at hnn; linarith
  have hc11_lt_hγ : critSpeedC11 f D g α γ < (h γ : EReal) := by
    obtain ⟨h1γ, hhL, hqL, hqLp⟩ := max_reflPt_of_ge hαγ.le ▸ leftMaxData hs
    rw [critSpeedC11_apply, max_reflPt_of_ge hαγ.le,
      show (h γ : EReal) = -((-h γ : ℝ) : EReal) by simp, EReal.neg_lt_neg_iff,
      show -h γ = negReflFun h (1 - γ) by simp [negReflFun_apply]]
    refine ODE.coe_apply_left_lt_shootingThreshold_of_ge h1γ hhL hqL hqLp ⟨γ, hγ.1, fun ψ hψ ↦ ?_⟩
    simp only [negReflFun_apply, sub_sub_cancel, neg_le_neg_iff]
    exact hh_mono ⟨by linarith [hψ.2], by linarith [hψ.1, hγ.2]⟩ (Ioo_subset_Icc_self hγ)
      (by linarith [hψ.1])
  have hhγ_lt_c12 : (h γ : EReal) < critSpeedC12 f D g α γ := by
    have hsub := Icc_subset_Icc hγ.1.le hα.2.le
    rw [critSpeedC12_apply]
    refine ODE.coe_apply_left_lt_shootingThreshold_of_ge hαγ
      (hs.convection.continuousOn_derivWithin.mono hsub) ((continuousOn_mul_Dg hs).mono hsub)
      (Dg_pos_mid_gt hs) ⟨α - γ, sub_pos.mpr hαγ, fun φ hφ ↦ ?_⟩
    exact hh_mono (Ioo_subset_Icc_self hγ) ⟨hγ.1.le.trans hφ.1.le, by linarith [hφ.2, hα.2]⟩ hφ.1.le
  have hlt12 : critSpeedC11 f D g α γ < critSpeedC12 f D g α γ := hc11_lt_hγ.trans hhγ_lt_c12
  let cbar : ℝ := h 1 + 2 * Real.sqrt Sq1
  have hSig_eq : cbar - h 0 = Sig := by dsimp [cbar, Sig]; rw [convexSigma_apply]; ring
  have hc32_le_cbar : critSpeedC32 f D g α γ ≤ (cbar : EReal) := by
    obtain ⟨h1α, hhR, hqR, hqRp⟩ := rightBranchData hs hαγ.le
    rw [critSpeedC32_apply, min_reflPt_of_ge hαγ.le]
    refine ODE.shootingThreshold_le_of_slope_le h1α hhR hqR hqRp
      (fun ψ hψ ↦ ?_) hSq1_pos.le (fun ψ hψ ↦ ?_)
    · rw [sub_zero, div_le_iff₀ hψ.1]
      have hint := intervalIntegral.integral_mono_on hψ.1.le
        ((hhR.mono (Icc_subset_Icc_right hψ.2)).intervalIntegrable_of_Icc hψ.1.le)
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ h 1) volume 0 ψ)
        fun t ht ↦ hh_mono ⟨by linarith [ht.2, hψ.2, hα.1], by linarith [ht.1]⟩
          (right_mem_Icc.mpr zero_le_one) (by linarith [ht.1])
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint; linarith
    · have hle := le_csSup hbdd
        (mem_image_of_mem _ (x := 1 - ψ) ⟨by linarith [hψ.2], by linarith [hψ.1]⟩)
      rw [diffQuotient_apply, hs.reaction.map_one, mul_zero, sub_zero,
        show 1 - ψ - 1 = -ψ by ring, div_neg] at hle
      simpa [negReflFun_apply, sub_zero, neg_div] using hle
  let c : ℝ := critSpeedC1 f D g α γ
  have hc_gt_cbar : cbar < c := by
    by_contra hnot
    have hc_le : c ≤ cbar := not_lt.mp hnot
    obtain ⟨z, hz⟩ := exists_isProblem1Sol_critSpeedC1 hs hαγ hlt12
    obtain ⟨hz_c, hz_neg, hz0, hzα, hz_ode⟩ := isProblem1Sol_iff.mp hz
    let Δ : ℝ := Sig * Real.sqrt α + Real.sqrt (Sig ^ 2 * α + 2 * M)
    have hα_pos : 0 < α := hα.1
    have hrad_pos : 0 < Sig ^ 2 * α + 2 * M := by positivity
    have hΔ_pos : 0 < Δ := by positivity
    have hΔ_quad : Δ ^ 2 = 2 * Sig * Real.sqrt α * Δ + 2 * M := by
      have h1 : (Δ - Sig * Real.sqrt α) ^ 2 = Sig ^ 2 * α + 2 * M := by
        dsimp [Δ]; rw [add_sub_cancel_left, Real.sq_sqrt hrad_pos.le]
      have h2 : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα_pos.le
      nlinarith
    let y : ℝ → ℝ := fun φ ↦ -Δ * Real.sqrt φ
    have hsubL : Icc (0 : ℝ) α ⊆ Icc 0 1 := Icc_subset_Icc_right hα.2.le
    let G : ℝ → ℝ := fun ρ ↦ 2 * ((h ρ - c) * z ρ - D ρ * g ρ)
    have hG_cont : ContinuousOn G (Icc 0 α) := continuousOn_const.mul
      ((((hs.convection.continuousOn_derivWithin.mono hsubL).sub continuousOn_const).mul hz_c).sub
        ((continuousOn_mul_Dg hs).mono hsubL))
    have hG0 : G 0 = 0 := by simp [G, hz0, hs.reaction.map_zero]
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hG_cont 0 (left_mem_Icc.mpr hα_pos.le)).eventually
        (Iio_mem_nhds (by rw [hG0]; positivity : G 0 < Δ ^ 2 / 2)))
    let δ₀ : ℝ := min (δ / 2) (α / 2)
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hδ_pos) (half_pos hα_pos)
    have hδ₀_lt : δ₀ < α := (min_le_right _ _).trans_lt (half_lt_self hα_pos)
    have hy_lt_near0 : ∀ φ ∈ Ioc 0 δ₀, y φ < z φ := fun φ hφ ↦ by
      have hφ_lt_α : φ < α := hφ.2.trans_lt hδ₀_lt
      have hsub_φ : Icc 0 φ ⊆ Icc 0 α := Icc_subset_Icc_right hφ_lt_α.le
      have henergy := sq_sub_eq_two_integral_of_ode hφ.1.le
        ((hs.convection.continuousOn_derivWithin.mono hsubL).mono hsub_φ)
        (((continuousOn_mul_Dg hs).mono hsubL).mono hsub_φ)
        (hz_c.mono hsub_φ) (fun ρ hρ ↦ (hz_neg ρ ⟨hρ.1, hρ.2.trans hφ_lt_α⟩).ne)
        (fun ρ hρ ↦ hz_ode ρ ⟨hρ.1, hρ.2.trans hφ_lt_α⟩)
      rw [hz0, zero_pow two_ne_zero, sub_zero, ← intervalIntegral.integral_const_mul] at henergy
      have hint_le := intervalIntegral.integral_mono_on hφ.1.le
        ((hG_cont.mono hsub_φ).intervalIntegrable_of_Icc hφ.1.le)
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ Δ ^ 2 / 2) volume 0 φ)
        fun ρ hρ ↦ (hball ⟨by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hρ.1]
          linarith [hρ.2, hφ.2, min_le_left (δ / 2) (α / 2)], hsub_φ hρ⟩).le
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_le
      have hsq_lt : z φ ^ 2 < y φ ^ 2 := by
        have hy_sq : y φ ^ 2 = Δ ^ 2 * φ := by
          dsimp [y]; rw [mul_pow, neg_sq, Real.sq_sqrt hφ.1.le]
        change z φ ^ 2 = ∫ ρ in (0 : ℝ)..φ, G ρ at henergy
        linarith [mul_pos (sq_pos_of_pos hΔ_pos) hφ.1]
      have hz_n : z φ < 0 := hz_neg φ ⟨hφ.1, hφ_lt_α⟩
      have hy_n : y φ < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hΔ_pos) (Real.sqrt_pos.mpr hφ.1)
      nlinarith
    have hy_lt_all : ∀ φ ∈ Ioo 0 α, y φ < z φ := fun φ₁ hφ₁ ↦ by
      rcases le_or_gt φ₁ δ₀ with hle | hgt
      · exact hy_lt_near0 φ₁ ⟨hφ₁.1, hle⟩
      · by_contra hnot_lt
        let v : ℝ → ℝ := fun t ↦ y t - z t
        have hv_cont : ContinuousOn v (Icc δ₀ φ₁) :=
          ((continuous_const.mul Real.continuous_sqrt).continuousOn.mono (subset_univ _)).sub
            (hz_c.mono (Icc_subset_Icc hδ₀_pos.le hφ₁.2.le))
        let S : Set ℝ := Icc δ₀ φ₁ ∩ v ⁻¹' Ici 0
        have hS_bdd : BddBelow S := ⟨δ₀, fun _ ht ↦ ht.1.1⟩
        let tstar : ℝ := sInf S
        have ht_mem : tstar ∈ S :=
          (hv_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
            ⟨φ₁, right_mem_Icc.mpr hgt.le, sub_nonneg.mpr (not_lt.mp hnot_lt)⟩ hS_bdd
        have hv_δ₀ : v δ₀ < 0 := sub_neg.mpr (hy_lt_near0 δ₀ ⟨hδ₀_pos, le_rfl⟩)
        have ht_gt : δ₀ < tstar := lt_of_le_of_ne ht_mem.1.1 fun heq ↦ by
          have : (0 : ℝ) ≤ v δ₀ := heq ▸ ht_mem.2; linarith
        have hlt_before : ∀ t ∈ Ico δ₀ tstar, v t < 0 := fun t ht ↦ by
          by_contra hge
          exact ht.2.not_ge (csInf_le hS_bdd ⟨⟨ht.1, ht.2.le.trans ht_mem.1.2⟩, not_lt.mp hge⟩)
        have hne_nhds : (𝓝[Ico δ₀ tstar] tstar).NeBot := by
          rw [nhdsWithin_Ico_eq_nhdsLT ht_gt]; infer_instance
        have ht_eq : v tstar = 0 := le_antisymm
          (le_of_tendsto ((hv_cont tstar ht_mem.1).mono_left
            (nhdsWithin_mono tstar (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.1.2))))
            (eventually_mem_nhdsWithin.mono fun t ht ↦ (hlt_before t ht).le)) ht_mem.2
        have ht_Ioo : tstar ∈ Ioo 0 α := ⟨hδ₀_pos.trans ht_gt, ht_mem.1.2.trans_lt hφ₁.2⟩
        have hzt_eq : z tstar = -Δ * Real.sqrt tstar := (sub_eq_zero.mp ht_eq : y tstar = _).symm
        have hsq_t : 0 < Real.sqrt tstar := Real.sqrt_pos.mpr ht_Ioo.1
        have hDg_ge : -M ≤ D tstar * g tstar := by
          rcases le_or_gt tstar γ with hle_γ | hgt_γ
          · have h1 : -(D tstar * g tstar) ≤ M :=
              le_csSup hbddM (mem_image_of_mem _ (x := tstar) ⟨ht_Ioo.1.le, hle_γ⟩)
            linarith
          · linarith [Dg_pos_mid_gt hs tstar ⟨hgt_γ, ht_Ioo.2⟩]
        have hhc_ge : -Sig ≤ h tstar - c := by
          have := hh_mono (left_mem_Icc.mpr zero_le_one)
            (hsubL (Ioo_subset_Icc_self ht_Ioo)) ht_Ioo.1.le
          linarith
        have hv_deriv_neg : -Δ / (2 * Real.sqrt tstar) -
            (h tstar - c - D tstar * g tstar / z tstar) < 0 := by
          rw [hzt_eq]
          have hstrict_quad : 2 * Sig * Real.sqrt tstar * Δ + 2 * M < Δ ^ 2 := by
            have := mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt ht_Ioo.1.le ht_Ioo.2)
              (show 0 < 2 * Sig * Δ by positivity)
            linarith
          have hdiv_le : D tstar * g tstar / (-Δ * Real.sqrt tstar) ≤
              M / (Δ * Real.sqrt tstar) := by
            rw [neg_mul, div_neg, ← neg_div]
            exact div_le_div_of_nonneg_right (by linarith) (by positivity)
          have h1 : -Δ / (2 * Real.sqrt tstar) < -Sig - M / (Δ * Real.sqrt tstar) := by
            rw [div_lt_iff₀ (mul_pos zero_lt_two hsq_t),
              show (-Sig - M / (Δ * Real.sqrt tstar)) * (2 * Real.sqrt tstar) =
                -(2 * Sig * Real.sqrt tstar * Δ + 2 * M) / Δ by
                field_simp [hΔ_pos.ne', hsq_t.ne']; ring,
              lt_div_iff₀ hΔ_pos]
            linarith
          linarith
        have hd_v : HasDerivAt v
            (-Δ / (2 * Real.sqrt tstar) - (h tstar - c - D tstar * g tstar / z tstar)) tstar := by
          have hd_y : HasDerivAt y (-Δ / (2 * Real.sqrt tstar)) tstar := by
            simpa [y, div_eq_mul_inv, mul_comm] using
              (Real.hasDerivAt_sqrt ht_Ioo.1.ne').const_mul (-Δ)
          exact hd_y.sub (hz_ode tstar ht_Ioo)
        obtain ⟨t, ht_sl, ht_m⟩ := (((hasDerivAt_iff_tendsto_slope.mp hd_v).mono_left
          (nhdsWithin_mono tstar fun _ (ht : _ ∈ Ico δ₀ tstar) ↦ ht.2.ne)).eventually
          (Iio_mem_nhds hv_deriv_neg) |>.and self_mem_nhdsWithin).exists
        rw [slope_def_field, ht_eq, sub_zero, div_lt_iff_of_neg (sub_neg.mpr ht_m.2),
          zero_mul] at ht_sl
        linarith [hlt_before t ht_m]
    have hint_raw := integral_ode_zero_endpoints hα_pos.le
      (hs.convection.continuousOn_derivWithin.mono hsubL) ((continuousOn_mul_Dg hs).mono hsubL)
      hz_c hz0 hzα (fun ρ hρ ↦ (hz_neg ρ hρ).ne) hz_ode
    have hint_eq : ∫ ρ in (0 : ℝ)..α, D ρ * g ρ = ∫ ρ in (0 : ℝ)..α, (c - h ρ) * (-z ρ) :=
      hint_raw.symm.trans (intervalIntegral.integral_congr fun ρ _ ↦ by ring)
    let W : ℝ → ℝ := fun ρ ↦ Sig * Δ * Real.sqrt ρ - (c - h ρ) * (-z ρ)
    have hW_cont : ContinuousOn W (Icc 0 α) :=
      ((continuous_const.mul Real.continuous_sqrt).continuousOn.mono (subset_univ _)).sub
        ((continuousOn_const.sub (hs.convection.continuousOn_derivWithin.mono hsubL)).mul hz_c.neg)
    have hW_pos : 0 < ∫ ρ in (0 : ℝ)..α, W ρ :=
      integral_pos_of_nonneg_of_pos_at hW_cont
        (nonneg_on_Icc_of_Ioo (by simp [W, hz0])
          (by have : 0 ≤ Sig * Δ * Real.sqrt α := by positivity
              simpa [W, hzα] using this)
          fun ρ hρ ↦ by
            have hh0_le := hh_mono (left_mem_Icc.mpr zero_le_one)
              (hsubL (Ioo_subset_Icc_self hρ)) hρ.1.le
            have hz_np : 0 ≤ -z ρ := neg_nonneg.mpr (hz_neg ρ hρ).le
            have hlt_y : -z ρ < Δ * Real.sqrt ρ := by
              have := hy_lt_all ρ hρ; dsimp [y] at this; linarith
            have h1 := mul_le_mul_of_nonneg_right (by linarith : c - h ρ ≤ Sig) hz_np
            have h2 := mul_le_mul_of_nonneg_left hlt_y.le hSig_pos.le
            dsimp [W]; linarith)
        (x₀ := α / 2) ⟨half_pos hα_pos, half_lt_self hα_pos⟩
        (by
          have hm : α / 2 ∈ Ioo 0 α := ⟨half_pos hα_pos, half_lt_self hα_pos⟩
          have hh0_le := hh_mono (left_mem_Icc.mpr zero_le_one)
            (hsubL (Ioo_subset_Icc_self hm)) hm.1.le
          have hz_np : 0 < -z (α / 2) := neg_pos.mpr (hz_neg (α / 2) hm)
          have hlt_y : -z (α / 2) < Δ * Real.sqrt (α / 2) := by
            have := hy_lt_all (α / 2) hm; dsimp [y] at this; linarith
          have h1 := mul_le_mul_of_nonneg_right (by linarith : c - h (α / 2) ≤ Sig) hz_np.le
          have h2 := mul_lt_mul_of_pos_left hlt_y hSig_pos
          dsimp [W]; linarith)
    have hintW_sub := intervalIntegral.integral_sub (μ := volume)
      (f := fun ρ ↦ Sig * Δ * Real.sqrt ρ) (g := fun ρ ↦ (c - h ρ) * -z ρ)
      (((continuous_const.mul Real.continuous_sqrt).continuousOn.mono
        (subset_univ (Icc 0 α))).intervalIntegrable_of_Icc hα_pos.le)
      (((continuousOn_const.sub (hs.convection.continuousOn_derivWithin.mono hsubL)).mul
        hz_c.neg).intervalIntegrable_of_Icc hα_pos.le)
    have hint_sqrt_val : ∫ ρ in (0 : ℝ)..α, Sig * Δ * Real.sqrt ρ =
        2 * α ^ 2 * Sig / 3 * (Sig + Real.sqrt (Sig ^ 2 + 2 / α * M)) := by
      rw [intervalIntegral.integral_const_mul, integral_sqrt_zero_to hα_pos.le]
      have hrad_eq : Real.sqrt α * Real.sqrt (Sig ^ 2 * α + 2 * M) =
          α * Real.sqrt (Sig ^ 2 + 2 / α * M) := by
        rw [← Real.sqrt_mul hα_pos.le, show α * (Sig ^ 2 * α + 2 * M) =
          α ^ 2 * (Sig ^ 2 + 2 / α * M) by field_simp [hα_pos.ne'],
          Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα_pos.le]
      have hsq_α : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα_pos.le
      dsimp [Δ]
      calc Sig * (Sig * Real.sqrt α + Real.sqrt (Sig ^ 2 * α + 2 * M)) * (2 / 3 * α * Real.sqrt α)
          = 2 * α * Sig / 3 * (Sig * (Real.sqrt α * Real.sqrt α) +
              Real.sqrt α * Real.sqrt (Sig ^ 2 * α + 2 * M)) := by ring
        _ = 2 * α ^ 2 * Sig / 3 * (Sig + Real.sqrt (Sig ^ 2 + 2 / α * M)) := by
            rw [hsq_α, hrad_eq]; ring
    change 0 < ∫ ρ in (0 : ℝ)..α, (Sig * Δ * Real.sqrt ρ - (c - h ρ) * (-z ρ)) at hW_pos
    linarith
  have hc32_le_c1 : critSpeedC32 f D g α γ ≤ (critSpeedC1 f D g α γ : EReal) :=
    hc32_le_cbar.trans (EReal.coe_le_coe_iff.mpr hc_gt_cbar.le)
  have hc1_mem : critSpeedC1 f D g α γ ∈ admissibleSpeedSet f D g :=
    (mem_admissibleSpeedSet_iff_of_gt hs hαγ).mpr ⟨hlt12, hc32_le_c1, rfl⟩
  have hset : admissibleSpeedSet f D g = {critSpeedC1 f D g α γ} := by
    ext s; rw [mem_admissibleSpeedSet_iff_of_gt hs hαγ, mem_singleton_iff]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hlt12, hc32_le_c1, h⟩⟩
  exact ⟨hαγ, hM_pos, hlt12, hc32_le_c1, hset, ⟨_, hc1_mem⟩⟩

/-- **Theorem 2.2 (``)**: combined necessary and sufficient conditions for the
existence of wavefronts when the convection flux `f` is convex on `[0, 1]`. -/
theorem thm_f_convex {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hf_conv : ConvexOn ℝ (Icc 0 1) f) :
    ((admissibleSpeedSet f D g).Nonempty →
      γ < α ∧ 0 < ∫ ρ in (0 : ℝ)..α, D ρ * g ρ) ∧
    (BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1) →
      2 * α ^ 2 * convexSigma f D g α / 3 *
        (convexSigma f D g α +
          Real.sqrt (convexSigma f D g α ^ 2 + 2 / α * reactionDiffMax D g γ)) ≤
        ∫ ρ in (0 : ℝ)..α, D ρ * g ρ →
      (admissibleSpeedSet f D g).Nonempty) :=
  ⟨fun ⟨_, _, hwf⟩ ↦ let h := thm_f_convex_nec hs hf_conv hwf; ⟨h.1, h.2.2.2⟩,
    fun hbdd hcond ↦ (thm_f_convex_suff hs hf_conv hbdd hcond).2.2.2.2.2⟩

end ConvexFlux

/-! ### 3. Automatic Boundedness of Interior Difference Quotients & Theorem 2.3 -/

section ConcaveSufficiency

/-- When `g` is differentiable at `γ`, `diffQuotient (D * g) γ` is automatically bounded above on
`[0, γ)` (Theorem 2.3(a)). -/
theorem bddAbove_diffQuotient_Dg_gamma_of_differentiableAt {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hg_diff : DifferentiableAt ℝ g γ) :
    BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ) := by
  have hγ := hs.reaction.gamma_mem
  have hD_diff : DifferentiableAt ℝ D γ :=
    (hs.diffusivity.contDiffOn.differentiableOn one_ne_zero γ
      (Ioo_subset_Icc_self hγ)).differentiableAt (Icc_mem_nhds hγ.1 hγ.2)
  have hd : HasDerivAt (fun ρ ↦ D ρ * g ρ) (deriv D γ * g γ + D γ * deriv g γ) γ :=
    HasDerivAt.mul hD_diff.hasDerivAt hg_diff.hasDerivAt
  exact bddAbove_diffQuotient_of_hasDerivAt
    ((continuousOn_mul_Dg hs).mono (Icc_subset_Icc_right hγ.2.le))
    (right_mem_Icc.mpr hγ.1.le) hd fun ρ hρ ↦ ⟨⟨hρ.1, hρ.2.le⟩, hρ.2.ne⟩

/-- When `α = γ`, `D * g` has derivative `0` at `γ`, so `diffQuotient (D * g) γ` is automatically
bounded above on `[0, γ)` without any differentiability assumption on `g` (Theorem 2.3(b)). -/
theorem bddAbove_diffQuotient_Dg_gamma_of_alpha_eq_gamma {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α = γ) :
    BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ) := by
  subst hαγ
  have hα := hs.diffusivity.alpha_mem
  exact bddAbove_diffQuotient_of_hasDerivAt
    ((continuousOn_mul_Dg hs).mono (Icc_subset_Icc_right hα.2.le))
    (right_mem_Icc.mpr hα.1.le) (hasDerivAt_Dg_alpha hs) fun ρ hρ ↦ ⟨⟨hρ.1, hρ.2.le⟩, hρ.2.ne⟩

/-- When `α ≤ γ`, `diffQuotient (D * g) α` is automatically bounded above on `[0, γ] \ {α}`
(since `D ∈ C¹([0, 1])` with `D α = 0`, Theorem 2.3(c)). -/
theorem bddAbove_diffQuotient_Dg_alpha {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : α ≤ γ) :
    BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) α '' (Icc 0 γ \ {α})) :=
  bddAbove_diffQuotient_of_hasDerivAt
    ((continuousOn_mul_Dg hs).mono (Icc_subset_Icc_right hs.reaction.gamma_lt_one.le))
    ⟨hs.diffusivity.alpha_pos.le, hαγ⟩ (hasDerivAt_Dg_alpha hs) subset_rfl

private lemma strictConcave_deriv_lt_diffQuotient_gamma {f D g : ℝ → ℝ} {α γ φ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hf_conc : StrictConcaveOn ℝ (Icc 0 1) f)
    (hφ : φ ∈ Ico (0 : ℝ) γ) :
    deriv f γ < diffQuotient f γ φ := by
  have hγ := hs.reaction.gamma_mem
  have hlt := hf_conc.lt_slope_of_hasDerivAt ⟨hφ.1, hφ.2.le.trans hγ.2.le⟩
    (Ioo_subset_Icc_self hγ) hφ.2 (hs.convection.hasDerivAt hγ)
  rwa [← deriv_f_eq_derivWithin hs.convection hγ, slope_comm, ← diffQuotient_eq_slope] at hlt

private lemma strictConcave_diffQuotient_one_le {f : ℝ → ℝ} {a φ : ℝ}
    (hf_conc : StrictConcaveOn ℝ (Icc 0 1) f) (ha : a ∈ Ioo (0 : ℝ) 1) (hφ : φ ∈ Ico a 1) :
    diffQuotient f 1 φ ≤ (f 1 - f a) / (1 - a) := by
  rw [diffQuotient_apply, show (f φ - f 1) / (φ - 1) = (f 1 - f φ) / (1 - φ) by
    rw [show f φ - f 1 = -(f 1 - f φ) by ring, show φ - 1 = -(1 - φ) by ring, neg_div_neg_eq]]
  rcases eq_or_lt_of_le hφ.1 with rfl | hgt
  · exact le_rfl
  · have hadj := hf_conc.slope_anti_adjacent (Ioo_subset_Icc_self ha)
      (right_mem_Icc.mpr zero_le_one) hgt hφ.2
    have hp1 : 0 < 1 - φ := sub_pos.mpr hφ.2
    have hp2 : 0 < φ - a := sub_pos.mpr hgt
    have hp3 : 0 < 1 - a := sub_pos.mpr ha.2
    rw [div_lt_div_iff₀ hp1 hp2] at hadj
    rw [div_le_div_iff₀ hp1 hp3]
    nlinarith

private lemma strictConcave_diffQuotient_alpha_ge {f : ℝ → ℝ} {α γ φ : ℝ}
    (hf_conc : StrictConcaveOn ℝ (Icc 0 1) f) (hα : α ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) 1)
    (hαγ : α < γ) (hφ : φ ∈ Icc 0 γ \ {α}) :
    (f γ - f α) / (γ - α) ≤ diffQuotient f α φ := by
  rw [diffQuotient_apply]
  rcases lt_or_gt_of_ne hφ.2 with hlt | hgt
  · have hadj := hf_conc.slope_anti_adjacent ⟨hφ.1.1, hlt.le.trans hα.2.le⟩
      (Ioo_subset_Icc_self hγ) hlt hαγ
    rw [show (f φ - f α) / (φ - α) = (f α - f φ) / (α - φ) by
      rw [show f φ - f α = -(f α - f φ) by ring, show φ - α = -(α - φ) by ring, neg_div_neg_eq]]
    exact hadj.le
  · rcases eq_or_lt_of_le hφ.1.2 with rfl | hlt_γ
    · exact le_rfl
    · have hadj := hf_conc.slope_anti_adjacent (Ioo_subset_Icc_self hα)
        (Ioo_subset_Icc_self hγ) hgt hlt_γ
      have hp1 : 0 < γ - φ := sub_pos.mpr hlt_γ
      have hp2 : 0 < φ - α := sub_pos.mpr hgt
      have hp3 : 0 < γ - α := sub_pos.mpr hαγ
      rw [div_lt_div_iff₀ hp1 hp2] at hadj
      rw [div_le_div_iff₀ hp3 hp2]
      nlinarith

private lemma pos_sSup_diffQuotient_one {f D g : ℝ → ℝ} {α γ a : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (ha_ge : max α γ ≤ a) (ha_lt : a < 1)
    (hbdd : BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico a 1)) :
    0 < sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico a 1) := by
  let ρ₁ : ℝ := (a + 1) / 2
  have hρ₁_a : a < ρ₁ := by dsimp [ρ₁]; linarith
  have hρ₁_1 : ρ₁ < 1 := by dsimp [ρ₁]; linarith
  have hval : 0 < diffQuotient (fun ρ ↦ D ρ * g ρ) 1 ρ₁ := by
    rw [diffQuotient_apply, hs.reaction.map_one, mul_zero, sub_zero]
    exact div_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos
        (hs.diffusivity.neg_right ⟨((le_max_left α γ).trans ha_ge).trans_lt hρ₁_a, hρ₁_1⟩)
        (hs.reaction.pos_right ⟨((le_max_right α γ).trans ha_ge).trans_lt hρ₁_a, hρ₁_1⟩))
      (sub_neg.mpr hρ₁_1)
  exact hval.trans_le (le_csSup hbdd (mem_image_of_mem _ (x := ρ₁) ⟨hρ₁_a.le, hρ₁_1⟩))

private lemma pos_sSup_diffQuotient_gamma {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hαγ : γ ≤ α)
    (hbdd : BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ)) :
    0 < sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ) := by
  have hγ := hs.reaction.gamma_mem
  let ρ₀ : ℝ := γ / 2
  have hρ₀ : ρ₀ ∈ Ioo (0 : ℝ) γ := ⟨half_pos hγ.1, half_lt_self hγ.1⟩
  have hval : 0 < diffQuotient (fun ρ ↦ D ρ * g ρ) γ ρ₀ := by
    rw [diffQuotient_apply, hs.reaction.map_gamma, mul_zero, sub_zero]
    exact div_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg (hs.diffusivity.pos_left ⟨hρ₀.1, hρ₀.2.trans_le hαγ⟩)
        (hs.reaction.neg_left hρ₀))
      (sub_neg.mpr hρ₀.2)
  exact hval.trans_le (le_csSup hbdd (mem_image_of_mem _ (x := ρ₀) ⟨hρ₀.1.le, hρ₀.2⟩))

private lemma critSpeedC32_le_of_strictConcave {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hf_conc : StrictConcaveOn ℝ (Icc 0 1) f)
    (hbdd1 : BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico (max α γ) 1)) :
    critSpeedC32 f D g α γ ≤
      (((f 1 - f (max α γ)) / (1 - max α γ) +
        2 * Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico (max α γ) 1)) : ℝ) :
        EReal) := by
  let M := max α γ
  have hM_mem : M ∈ Ioo (0 : ℝ) 1 :=
    ⟨hs.diffusivity.alpha_pos.trans_le (le_max_left α γ),
      max_lt hs.diffusivity.alpha_lt_one hs.reaction.gamma_lt_one⟩
  have hmin_eq : min (reflPt α) (reflPt γ) = 1 - M := by
    simp only [reflPt_eq, M]
    rcases le_total α γ with h | h <;> [rw [max_eq_right h, min_eq_right (by linarith)];
      rw [max_eq_left h, min_eq_left (by linarith)]]
  obtain ⟨h0, hhR, hqR, hqRp⟩ := hmin_eq ▸ rightMinData hs
  have hSq1_pos := pos_sSup_diffQuotient_one hs le_rfl hM_mem.2 hbdd1
  rw [critSpeedC32_apply, hmin_eq]
  refine ODE.shootingThreshold_le_of_slope_le h0 hhR hqR hqRp
    (fun ψ hψ ↦ ?_) hSq1_pos.le (fun ψ hψ ↦ ?_)
  · have hφ : 1 - ψ ∈ Ico M 1 := ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
    have hint : ∫ t in (0 : ℝ)..ψ, reflFun (derivWithin f (Icc 0 1)) t = f 1 - f (1 - ψ) := by
      rw [show (fun t ↦ reflFun (derivWithin f (Icc 0 1)) t) =
          fun t ↦ derivWithin f (Icc 0 1) (1 - t) from rfl,
        show ∫ t in (0 : ℝ)..ψ, derivWithin f (Icc 0 1) (1 - t) =
          ∫ s in (1 - ψ)..1, derivWithin f (Icc 0 1) s by
          simpa only [sub_zero] using intervalIntegral.integral_comp_sub_left
            (derivWithin f (Icc 0 1)) (1 : ℝ) (a := 0) (b := ψ),
        integral_derivWithin_f_sub hs (hM_mem.1.le.trans hφ.1) hφ.2.le le_rfl]
    have hle := strictConcave_diffQuotient_one_le hf_conc hM_mem hφ
    rw [diffQuotient_apply, show (f (1 - ψ) - f 1) / (1 - ψ - 1) = (f 1 - f (1 - ψ)) / ψ by
      rw [show f (1 - ψ) - f 1 = -(f 1 - f (1 - ψ)) by ring,
        show 1 - ψ - 1 = -ψ by ring, neg_div_neg_eq]] at hle
    rwa [hint, sub_zero]
  · have hle := le_csSup hbdd1
      (mem_image_of_mem _ (x := 1 - ψ) ⟨by linarith [hψ.2], by linarith [hψ.1]⟩)
    rw [diffQuotient_apply, hs.reaction.map_one, mul_zero, sub_zero,
      show 1 - ψ - 1 = -ψ by ring, div_neg] at hle
    simpa [negReflFun_apply, sub_zero, neg_div] using hle

/-- **Theorem 2.3(a) (``, ``)**:
if `(f, D, g)` is a sign-changing bistable system, `f` is strictly concave on `[0, 1]`, `γ < α`,
`g` is differentiable at `γ` with `0 < deriv g γ`, `diffQuotient (D * g) 1` is bounded above on
`[α, 1)`, and `(2.8)` holds, then `critSpeedC11 < critSpeedC12`, `critSpeedC32 ≤ critSpeedC11`,
and `admissibleSpeedSet f D g = {critSpeedC1 f D g α γ}` is nonempty. -/
theorem th_sufficient_conditions_gt {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hf_conc : StrictConcaveOn ℝ (Icc 0 1) f)
    (hαγ : γ < α) (hg_diff : DifferentiableAt ℝ g γ) (hg_pos : 0 < deriv g γ)
    (hbdd1 : BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1))
    (hcond : 2 * (Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)) +
      Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ))) ≤
      deriv f γ - (f 1 - f α) / (1 - α)) :
    critSpeedC11 f D g α γ < critSpeedC12 f D g α γ ∧
      critSpeedC32 f D g α γ ≤ critSpeedC11 f D g α γ ∧
      critSpeedC32 f D g α γ ≤ (critSpeedC1 f D g α γ : EReal) ∧
      admissibleSpeedSet f D g = {critSpeedC1 f D g α γ} ∧
      (admissibleSpeedSet f D g).Nonempty := by
  have hα := hs.diffusivity.alpha_mem
  have hγ := hs.reaction.gamma_mem
  have hbddγ := bddAbove_diffQuotient_Dg_gamma_of_differentiableAt hs hg_diff
  let Sq1 := sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)
  let Sqγ := sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ)
  have hSqγ_pos : 0 < Sqγ := pos_sSup_diffQuotient_gamma hs hαγ.le hbddγ
  obtain ⟨h1γ, hhL, hqL, hqLp⟩ := max_reflPt_of_ge hαγ.le ▸ leftMaxData hs
  have hc11_ge : ((deriv f γ - 2 * Real.sqrt Sqγ : ℝ) : EReal) ≤ critSpeedC11 f D g α γ := by
    rw [coe_le_critSpeedC11_iff, max_reflPt_of_ge hαγ.le,
      show -(deriv f γ - 2 * Real.sqrt Sqγ) = -deriv f γ + 2 * Real.sqrt Sqγ by ring]
    refine ODE.shootingThreshold_le_of_slope_le h1γ hhL hqL hqLp
      (fun ψ hψ ↦ ?_) hSqγ_pos.le (fun ψ hψ ↦ ?_)
    · have hφ : 1 - ψ ∈ Ico (0 : ℝ) γ := ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
      have hint := integral_negReflFun_derivWithin hs hγ.2.le hψ.1.le hψ.2
      have hgt := (strictConcave_deriv_lt_diffQuotient_gamma hs hf_conc hφ).le
      rw [diffQuotient_apply] at hgt
      rw [hint, show ψ - (1 - γ) = -(1 - ψ - γ) by ring, div_neg]
      exact neg_le_neg hgt
    · have hle := le_csSup hbddγ
        (mem_image_of_mem _ (x := 1 - ψ) ⟨by linarith [hψ.2], by linarith [hψ.1]⟩)
      rw [diffQuotient_apply, hs.reaction.map_gamma, mul_zero, sub_zero] at hle
      rwa [negReflFun_apply, show ψ - (1 - γ) = -(1 - ψ - γ) by ring, div_neg, neg_div, neg_neg]
  have hc32_le : critSpeedC32 f D g α γ ≤
      (((f 1 - f α) / (1 - α) + 2 * Real.sqrt Sq1 : ℝ) : EReal) := by
    simpa only [max_eq_left hαγ.le] using critSpeedC32_le_of_strictConcave hs hf_conc
      (by rwa [max_eq_left hαγ.le])
  have hc32_le_c11 : critSpeedC32 f D g α γ ≤ critSpeedC11 f D g α γ :=
    (hc32_le.trans (EReal.coe_le_coe_iff.mpr (by linarith))).trans hc11_ge
  have hDγ_pos : 0 < D γ := hs.diffusivity.pos_left ⟨hγ.1, hαγ⟩
  have hD_diff : DifferentiableAt ℝ D γ :=
    (hs.diffusivity.contDiffOn.differentiableOn one_ne_zero γ
      (Ioo_subset_Icc_self hγ)).differentiableAt (Icc_mem_nhds hγ.1 hγ.2)
  have hd_Dg : HasDerivAt (fun φ ↦ D φ * g φ) (D γ * deriv g γ) γ := by
    have hd0 : HasDerivAt (fun φ ↦ D φ * g φ) (deriv D γ * g γ + D γ * deriv g γ) γ :=
      HasDerivAt.mul hD_diff.hasDerivAt hg_diff.hasDerivAt
    rwa [hs.reaction.map_gamma, mul_zero, zero_add] at hd0
  let a := D γ * deriv g γ
  have ha_pos : 0 < a := mul_pos hDγ_pos hg_pos
  have hc11_ub : critSpeedC11 f D g α γ ≤
      ((derivWithin f (Icc 0 1) γ - 2 * Real.sqrt a : ℝ) : EReal) := by
    rw [critSpeedC11_apply, max_reflPt_of_ge hαγ.le, EReal.neg_le, ← EReal.coe_neg,
      show -(derivWithin f (Icc 0 1) γ - 2 * Real.sqrt a) =
        negReflFun (derivWithin f (Icc 0 1)) (1 - γ) + 2 * Real.sqrt a by
        simp [negReflFun_apply]; ring]
    have hd_refl : HasDerivWithinAt (negReflFun fun φ ↦ D φ * g φ) a (Ici (1 - γ)) (1 - γ) :=
      (((hd_Dg.comp_of_eq (1 - γ) ((hasDerivAt_id' (1 - γ)).const_sub 1)
        (sub_sub_cancel 1 γ).symm).neg.congr_deriv (by dsimp [a]; ring)).hasDerivWithinAt).congr
        (fun _ _ ↦ by simp [negReflFun_apply]) (by simp [negReflFun_apply])
    exact ODE.hasDerivWithinAt_lower_bound_le_shootingThreshold h1γ hhL hqL hqLp
      (by simp [negReflFun_apply, hs.reaction.map_gamma]) hd_refl
  have hsub_mid := Icc_subset_Icc hγ.1.le hα.2.le
  have hc12_lb : ((derivWithin f (Icc 0 1) γ + 2 * Real.sqrt a : ℝ) : EReal) ≤
      critSpeedC12 f D g α γ := by
    rw [critSpeedC12_apply]
    exact ODE.hasDerivWithinAt_lower_bound_le_shootingThreshold hαγ
      (hs.convection.continuousOn_derivWithin.mono hsub_mid)
      ((continuousOn_mul_Dg hs).mono hsub_mid) (Dg_pos_mid_gt hs)
      (by simp [hs.reaction.map_gamma]) hd_Dg.hasDerivWithinAt
  have hlt12 : critSpeedC11 f D g α γ < critSpeedC12 f D g α γ :=
    (hc11_ub.trans_lt (EReal.coe_lt_coe_iff.mpr
      (by linarith [Real.sqrt_pos.mpr ha_pos]))).trans_le hc12_lb
  have hc32_le_c1 : critSpeedC32 f D g α γ ≤ (critSpeedC1 f D g α γ : EReal) :=
    hc32_le_c11.trans (critSpeedC1_between hs hαγ hlt12).1.le
  have hc1_mem : critSpeedC1 f D g α γ ∈ admissibleSpeedSet f D g :=
    (mem_admissibleSpeedSet_iff_of_gt hs hαγ).mpr ⟨hlt12, hc32_le_c1, rfl⟩
  have hset : admissibleSpeedSet f D g = {critSpeedC1 f D g α γ} := by
    ext s; rw [mem_admissibleSpeedSet_iff_of_gt hs hαγ, mem_singleton_iff]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hlt12, hc32_le_c1, h⟩⟩
  exact ⟨hlt12, hc32_le_c11, hc32_le_c1, hset, ⟨_, hc1_mem⟩⟩

/-- **Theorem 2.3(b) and Remark 5.3 (``)**:
if `(f, D, g)` is a sign-changing bistable system, `f` is strictly concave on `[0, 1]`, `α = γ`,
`(2.3)` (`IsIntegrableSteepAtGamma g γ`) holds, `diffQuotient (D * g) 1` is bounded above on
`[α, 1)`, and `(2.8)` holds, then `critSpeedC32 < critSpeedC11` strictly, and
`admissibleSpeedSet f D g` is a non-degenerate closed interval `Icc c₁ c₂` with `c₁ < c₂`. -/
theorem th_sufficient_conditions_eq {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hf_conc : StrictConcaveOn ℝ (Icc 0 1) f)
    (hαγ : α = γ) (hsteep : IsIntegrableSteepAtGamma g γ)
    (hbdd1 : BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1))
    (hcond : 2 * (Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)) +
      Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ))) ≤
      deriv f γ - (f 1 - f α) / (1 - α)) :
    critSpeedC32 f D g α γ < critSpeedC11 f D g α γ ∧
      (admissibleSpeedSet f D g).Nonempty ∧
      ∃ c₁ c₂ : ℝ, c₁ < c₂ ∧ admissibleSpeedSet f D g = Icc c₁ c₂ := by
  have hγ := hs.reaction.gamma_mem
  have hbddγ := bddAbove_diffQuotient_Dg_gamma_of_alpha_eq_gamma hs hαγ
  let Sq1 := sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)
  let Sqγ := sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ)
  have hSqγ_pos : 0 < Sqγ := pos_sSup_diffQuotient_gamma hs hαγ.ge hbddγ
  have hc32_le : critSpeedC32 f D g α γ ≤
      (((f 1 - f α) / (1 - α) + 2 * Real.sqrt Sq1 : ℝ) : EReal) := by
    simpa only [max_eq_left hαγ.ge] using critSpeedC32_le_of_strictConcave hs hf_conc
      (by rwa [max_eq_left hαγ.ge])
  obtain ⟨h1γ, hhL, hqL, hqLp⟩ := max_reflPt_of_ge hαγ.ge ▸ leftMaxData hs
  have hd_zero : HasDerivWithinAt (negReflFun fun φ ↦ D φ * g φ) 0 (Ici (1 - γ)) (1 - γ) := by
    have hdα := hasDerivAt_Dg_alpha hs
    rw [hαγ, hs.reaction.map_gamma, mul_zero] at hdα
    exact (((hdα.comp_of_eq (1 - γ) ((hasDerivAt_id' (1 - γ)).const_sub 1)
      (sub_sub_cancel 1 γ).symm).neg.congr_deriv (by ring)).hasDerivWithinAt).congr
      (fun _ _ ↦ by simp [negReflFun_apply]) (by simp [negReflFun_apply])
  let qext : ℝ → ℝ := fun ψ ↦
    if ψ = 1 - γ then 0 else negReflFun (fun φ ↦ D φ * g φ) ψ / (ψ - (1 - γ))
  have hqext_sSup : sSup (qext '' Icc (1 - γ) 1) = Sqγ := by
    have hle_pt : ∀ ψ ∈ Icc (1 - γ) 1, qext ψ ≤ Sqγ := fun ψ hψ ↦ by
      rcases eq_or_lt_of_le hψ.1 with rfl | hgt
      · simp [qext, hSqγ_pos.le]
      · dsimp [qext]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne']
        have hle := le_csSup hbddγ
          (mem_image_of_mem _ (x := 1 - ψ) ⟨by linarith [hψ.2], by linarith [hgt]⟩)
        rw [diffQuotient_apply, hs.reaction.map_gamma, mul_zero, sub_zero] at hle
        rwa [show ψ - (1 - γ) = -(1 - ψ - γ) by ring, div_neg, neg_div, neg_neg]
    refine le_antisymm
      (csSup_le ⟨0, 1 - γ, left_mem_Icc.mpr h1γ.le, by simp [qext]⟩
        fun _ ⟨ψ, hψ, heq⟩ ↦ heq ▸ hle_pt ψ hψ)
      (csSup_le ⟨diffQuotient (fun ρ ↦ D ρ * g ρ) γ 0,
        mem_image_of_mem _ (x := 0) ⟨le_rfl, hγ.1⟩⟩ fun _ ⟨φ, hφ, heq⟩ ↦ ?_)
    subst heq
    have hψ_mem : 1 - φ ∈ Icc (1 - γ) 1 := ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    have hne : 1 - φ ≠ 1 - γ := by linarith [hφ.2]
    have heq_val : qext (1 - φ) = diffQuotient (fun ρ ↦ D ρ * g ρ) γ φ := by
      dsimp [qext]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        hs.reaction.map_gamma, mul_zero, sub_zero, sub_sub_cancel,
        show 1 - φ - (1 - γ) = -(φ - γ) by ring, div_neg, neg_div, neg_neg]
    rw [← heq_val]
    exact le_csSup ⟨Sqγ, fun _ ⟨ψ, hψ, hq⟩ ↦ hq ▸ hle_pt ψ hψ⟩
      (mem_image_of_mem _ (x := 1 - φ) hψ_mem)
  have hc11_gt : ((deriv f γ - 2 * Real.sqrt Sqγ : ℝ) : EReal) < critSpeedC11 f D g α γ := by
    rw [critSpeedC11_apply, max_reflPt_of_ge hαγ.ge,
      show ((deriv f γ - 2 * Real.sqrt Sqγ : ℝ) : EReal) =
        -(((-deriv f γ + 2 * Real.sqrt Sqγ : ℝ) : EReal)) by rw [← EReal.coe_neg]; congr 1; ring,
      EReal.neg_lt_neg_iff, ← hqext_sSup]
    refine ODE.shootingThreshold_lt_of_left_slope_lt_sSup h1γ hhL hqL hqLp
      (by simp [negReflFun_apply, hs.reaction.map_gamma]) hd_zero (fun ψ hψ ↦ ?_)
      (hqext_sSup ▸ hSqγ_pos)
    have hφ : 1 - ψ ∈ Ico (0 : ℝ) γ := ⟨by linarith [hψ.2], by linarith [hψ.1]⟩
    have hint := integral_negReflFun_derivWithin hs hγ.2.le hψ.1.le hψ.2
    have hgt := (strictConcave_deriv_lt_diffQuotient_gamma hs hf_conc hφ).le
    rw [diffQuotient_apply] at hgt
    rw [hint, show ψ - (1 - γ) = -(1 - ψ - γ) by ring, div_neg]
    exact neg_le_neg hgt
  have hlt : critSpeedC32 f D g α γ < critSpeedC11 f D g α γ :=
    (hc32_le.trans (EReal.coe_le_coe_iff.mpr (by linarith))).trans_lt hc11_gt
  obtain ⟨h11_bot, h11_top⟩ := prop2_c11_finite hs hαγ
  have h32_top : critSpeedC32 f D g α γ ≠ ⊤ := (hlt.trans_le (lt_top_iff_ne_top.mpr h11_top).le).ne
  lift critSpeedC32 f D g α γ to ℝ using ⟨h32_top, critSpeedC32_ne_bot hs⟩ with c₁ hc₁
  lift critSpeedC11 f D g α γ to ℝ using ⟨h11_top, h11_bot⟩ with c₂ hc₂
  have hc₁₂ : c₁ < c₂ := EReal.coe_lt_coe_iff.mp hlt
  have hset_er := ((th_multiplicity_eq hs hαγ).2.2.2.2 hsteep).1
  have hset_Icc : admissibleSpeedSet f D g = Icc c₁ c₂ := by
    rw [hset_er, ← hc₁, ← hc₂]; ext c; simp [EReal.coe_le_coe_iff]
  exact ⟨hlt, hset_Icc ▸ nonempty_Icc.mpr hc₁₂.le, c₁, c₂, hc₁₂, hset_Icc⟩

/-- **Theorem 2.3(c) and Remark 5.3 (``,
``)**:
if `(f, D, g)` is a sign-changing bistable system, `f` is strictly concave on `[0, 1]`, `α < γ`,
`diffQuotient (D * g) 1` is bounded above on `[γ, 1)`, and `(2.9)` holds, then
`critSpeedC32 < min critSpeedC11 critSpeedC31`, `interior (admissibleSpeedSet f D g)` is nonempty,
every `c` with `critSpeedC32 < c < min critSpeedC11 critSpeedC31` admits the negative-slope family
`{φ_μ}_{μ ∈ [minSlopeAtGamma f D g α γ c, 0)}`, and if `(2.3)` (`IsIntegrableSteepAtGamma g γ`)
holds then `critSpeedC32` is also a finite admissible speed admitting zero-slope profiles `φ₀`. -/
theorem th_sufficient_conditions_lt {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hf_conc : StrictConcaveOn ℝ (Icc 0 1) f)
    (hαγ : α < γ)
    (hbdd1 : BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico γ 1))
    (hcond : 2 * (Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico γ 1)) +
      Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) α '' (Icc 0 γ \ {α})))) <
      deriv f γ - (f 1 - f γ) / (1 - γ)) :
    critSpeedC32 f D g α γ < min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ) ∧
      (interior (admissibleSpeedSet f D g)).Nonempty ∧
      (admissibleSpeedSet f D g).Nonempty ∧
      (∀ c : ℝ, critSpeedC32 f D g α γ < (c : EReal) →
        (c : EReal) < min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ) →
        minSlopeAtGamma f D g α γ c < 0 ∧
          ∀ μ ∈ Ico (minSlopeAtGamma f D g α γ c) 0,
            ∃ φ_μ : ℝ → ℝ, IsWavefront f D g c φ_μ ∧
              (∃! ξ_γ : ℝ, φ_μ ξ_γ = γ) ∧
              ∀ ξ_γ : ℝ, φ_μ ξ_γ = γ → HasDerivAt φ_μ μ ξ_γ) ∧
      (IsIntegrableSteepAtGamma g γ →
        ∃ c₃₂ : ℝ, critSpeedC32 f D g α γ = (c₃₂ : EReal) ∧
          c₃₂ ∈ admissibleSpeedSet f D g ∧
          ∃ φ₀ : ℝ → ℝ, IsWavefront f D g c₃₂ φ₀ ∧ IsZeroSlopeAtGamma γ φ₀) := by
  have hα := hs.diffusivity.alpha_mem
  have hγ := hs.reaction.gamma_mem
  have hbddα := bddAbove_diffQuotient_Dg_alpha hs hαγ.le
  let Sq1 := sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico γ 1)
  let Sqα := sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) α '' (Icc 0 γ \ {α}))
  have hSqα_pos : 0 < Sqα := by
    let ρ₀ := α / 2
    have hρ₀ : ρ₀ ∈ Ioo (0 : ℝ) α := ⟨half_pos hα.1, half_lt_self hα.1⟩
    have hval : 0 < diffQuotient (fun ρ ↦ D ρ * g ρ) α ρ₀ := by
      rw [diffQuotient_apply, hs.diffusivity.apply_alpha, zero_mul, sub_zero]
      exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (hs.diffusivity.pos_left hρ₀)
        (hs.reaction.neg_left ⟨hρ₀.1, hρ₀.2.trans hαγ⟩)) (sub_neg.mpr hρ₀.2)
    exact hval.trans_le (le_csSup hbddα
      (mem_image_of_mem _ (x := ρ₀) ⟨⟨hρ₀.1.le, (hρ₀.2.trans hαγ).le⟩, hρ₀.2.ne⟩))
  have hc32_le : critSpeedC32 f D g α γ ≤
      (((f 1 - f γ) / (1 - γ) + 2 * Real.sqrt Sq1 : ℝ) : EReal) := by
    simpa only [max_eq_right hαγ.le] using critSpeedC32_le_of_strictConcave hs hf_conc
      (by rwa [max_eq_right hαγ.le])
  have hsec_gt : deriv f γ < (f γ - f α) / (γ - α) := by
    have hlt := hf_conc.lt_slope_of_hasDerivAt (Ioo_subset_Icc_self hα)
      (Ioo_subset_Icc_self hγ) hαγ (hs.convection.hasDerivAt hγ)
    rwa [← deriv_f_eq_derivWithin hs.convection hγ, slope_def_field] at hlt
  obtain ⟨h1α, hhL, hqL, hqLp⟩ := leftBranchData hs hαγ.le
  have hc11_ge : (((f γ - f α) / (γ - α) - 2 * Real.sqrt Sqα : ℝ) : EReal) ≤
      critSpeedC11 f D g α γ := by
    rw [coe_le_critSpeedC11_iff, max_reflPt_of_le hαγ.le,
      show -((f γ - f α) / (γ - α) - 2 * Real.sqrt Sqα) =
        -(f γ - f α) / (γ - α) + 2 * Real.sqrt Sqα by ring]
    refine ODE.shootingThreshold_le_of_slope_le h1α hhL hqL hqLp
      (fun ψ hψ ↦ ?_) hSqα_pos.le (fun ψ hψ ↦ ?_)
    · have hφ : 1 - ψ ∈ Icc 0 γ \ {α} :=
        ⟨⟨by linarith [hψ.2], by linarith [hψ.1, hαγ]⟩, by simp; linarith [hψ.1]⟩
      have hint := integral_negReflFun_derivWithin hs hα.2.le hψ.1.le hψ.2
      have hge := strictConcave_diffQuotient_alpha_ge hf_conc hα hγ hαγ hφ
      rw [diffQuotient_apply] at hge
      rw [hint, show ψ - (1 - α) = -(1 - ψ - α) by ring, div_neg, neg_div]
      exact neg_le_neg hge
    · have hφ : 1 - ψ ∈ Icc 0 γ \ {α} :=
        ⟨⟨by linarith [hψ.2], by linarith [hψ.1, hαγ]⟩, by simp; linarith [hψ.1]⟩
      have hle := le_csSup hbddα (mem_image_of_mem _ (x := 1 - ψ) hφ)
      rw [diffQuotient_apply, hs.diffusivity.apply_alpha, zero_mul, sub_zero] at hle
      rwa [negReflFun_apply, show ψ - (1 - α) = -(1 - ψ - α) by ring, div_neg, neg_div, neg_neg]
  have hsub_mid := Icc_subset_Icc hα.1.le hγ.2.le
  have hc31_ge : (((f γ - f α) / (γ - α) - 2 * Real.sqrt Sqα : ℝ) : EReal) ≤
      critSpeedC31 f D g α γ := by
    rw [coe_le_critSpeedC31_iff,
      show -((f γ - f α) / (γ - α) - 2 * Real.sqrt Sqα) =
        -(f γ - f α) / (γ - α) + 2 * Real.sqrt Sqα by ring]
    refine ODE.shootingThreshold_le_of_slope_le hαγ
      (hs.convection.continuousOn_derivWithin.mono hsub_mid).neg
      ((continuousOn_mul_Dg hs).mono hsub_mid) (Dg_pos_mid_lt hs)
      (fun φ hφ ↦ ?_) hSqα_pos.le (fun φ hφ ↦ ?_)
    · have hm : φ ∈ Icc 0 γ \ {α} := ⟨⟨hα.1.le.trans hφ.1.le, hφ.2⟩, hφ.1.ne'⟩
      have hint : ∫ t in α..φ, (-derivWithin f (Icc 0 1)) t = -(f φ - f α) := by
        change ∫ t in α..φ, -derivWithin f (Icc 0 1) t = -(f φ - f α)
        rw [intervalIntegral.integral_neg,
          integral_derivWithin_f_sub hs hα.1.le hφ.1.le (hφ.2.trans hγ.2.le)]
      have hge := strictConcave_diffQuotient_alpha_ge hf_conc hα hγ hαγ hm
      rw [diffQuotient_apply] at hge
      rw [hint, neg_div, neg_div]
      exact neg_le_neg hge
    · have hm : φ ∈ Icc 0 γ \ {α} := ⟨⟨hα.1.le.trans hφ.1.le, hφ.2⟩, hφ.1.ne'⟩
      have hle := le_csSup hbddα (mem_image_of_mem _ (x := φ) hm)
      rwa [diffQuotient_apply, hs.diffusivity.apply_alpha, zero_mul, sub_zero] at hle
  have hlt_min : critSpeedC32 f D g α γ < min (critSpeedC11 f D g α γ) (critSpeedC31 f D g α γ) :=
    (hc32_le.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))).trans_le (le_min hc11_ge hc31_ge)
  obtain ⟨_, _, hint_eq, hfam, hcl⟩ := th_multiplicity_lt hs hαγ
  obtain ⟨c₀, hc₀_lo, hc₀_hi⟩ := exists_coe_between_of_lt hlt_min
  have hc₀_int : c₀ ∈ interior (admissibleSpeedSet f D g) := by rw [hint_eq]; exact ⟨hc₀_lo, hc₀_hi⟩
  refine ⟨hlt_min, ⟨c₀, hc₀_int⟩, ⟨c₀, interior_subset hc₀_int⟩, fun c hlo hhi ↦ ?_, fun hst ↦ ?_⟩
  · have hc_int : c ∈ interior (admissibleSpeedSet f D g) := by rw [hint_eq]; exact ⟨hlo, hhi⟩
    obtain ⟨hmin_neg, hμ_fam, _⟩ := hfam c hc_int
    exact ⟨hmin_neg, fun μ hμ ↦ let ⟨φ_μ, hw, hu, hd, _⟩ := hμ_fam μ hμ; ⟨φ_μ, hw, hu, hd⟩⟩
  · have h32_top : critSpeedC32 f D g α γ ≠ ⊤ := (hc32_le.trans_lt (EReal.coe_lt_top _)).ne
    lift critSpeedC32 f D g α γ to ℝ using ⟨h32_top, critSpeedC32_ne_bot hs⟩ with c₃₂ hc₃₂
    have hmem_c32 : c₃₂ ∈ admissibleSpeedSet f D g := by
      rw [(hcl hst).1]; exact ⟨le_rfl, hlt_min.le⟩
    obtain ⟨φ₀, hwf₀, hz₀, _⟩ := (hcl hst).2.2 c₃₂ hmem_c32
    exact ⟨c₃₂, rfl, hmem_c32, φ₀, hwf₀, hz₀⟩

/-- **Theorem 2.3 (``)**: combined wavefront existence theorem for
strictly concave convection flux `f` across `(a)` `γ < α`, `(b)` `α = γ`, and `(c)` `α < γ`. -/
theorem th_sufficient_conditions {f D g : ℝ → ℝ} {α γ : ℝ}
    (hs : IsSignChangingBistableSystem f D g α γ) (hf_conc : StrictConcaveOn ℝ (Icc 0 1) f) :
    ((γ < α ∧ DifferentiableAt ℝ g γ ∧ 0 < deriv g γ ∧
        BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1) ∧
        2 * (Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)) +
          Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ))) ≤
          deriv f γ - (f 1 - f α) / (1 - α)) ∨
      (α = γ ∧ IsIntegrableSteepAtGamma g γ ∧
        BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1) ∧
        2 * (Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)) +
          Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ))) ≤
          deriv f γ - (f 1 - f α) / (1 - α)) ∨
      (α < γ ∧ BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico γ 1) ∧
        2 * (Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico γ 1)) +
          Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) α '' (Icc 0 γ \ {α})))) <
          deriv f γ - (f 1 - f γ) / (1 - γ))) →
    (admissibleSpeedSet f D g).Nonempty := by
  rintro (⟨hαγ, hgd, hgp, hb1, hc1⟩ | ⟨hαγ, hst, hb1, hc1⟩ | ⟨hαγ, hb1, hc2⟩)
  · exact (th_sufficient_conditions_gt hs hf_conc hαγ hgd hgp hb1 hc1).2.2.2.2
  · exact (th_sufficient_conditions_eq hs hf_conc hαγ hst hb1 hc1).2.1
  · exact (th_sufficient_conditions_lt hs hf_conc hαγ hb1 hc2).2.2.1

end ConcaveSufficiency

/-! ### 4. Concrete Polynomial and Hölder Non-Vacuity Witnesses -/

section ConcreteWitnesses

private lemma mul_le_one_of_Icc {a b : ℝ} (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_mul ha1 hb1 hb0 zero_le_one).trans_eq (one_mul 1)

private lemma two_mul_sqrt_add_le_four {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    2 * (Real.sqrt a + Real.sqrt b) ≤ 4 := by
  linarith [(Real.sqrt_le_sqrt ha).trans_eq Real.sqrt_one,
    (Real.sqrt_le_sqrt hb).trans_eq Real.sqrt_one]

private lemma isConvectionFlux_const_mul_sq (K : ℝ) :
    IsConvectionFlux (fun ρ ↦ K * ρ ^ 2) :=
  isConvectionFlux_iff.mpr ⟨(contDiff_const.mul (contDiff_id.pow 2)).contDiffOn, by simp⟩

private lemma convexOn_pos_mul_sq {K : ℝ} (hK : 0 ≤ K) :
    ConvexOn ℝ (Icc 0 1) (fun ρ ↦ K * ρ ^ 2) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hident : a * (K * x ^ 2) + b * (K * y ^ 2) - K * (a * x + b * y) ^ 2 =
      K * a * b * (x - y) ^ 2 := by
    calc a * (K * x ^ 2) + b * (K * y ^ 2) - K * (a * x + b * y) ^ 2
        = K * ((a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2) := by rw [hab]; ring
      _ = K * a * b * (x - y) ^ 2 := by ring
  have : 0 ≤ K * a * b * (x - y) ^ 2 := by positivity
  linarith

private lemma strictConcaveOn_neg_mul_sq {K : ℝ} (hK : 0 < K) :
    StrictConcaveOn ℝ (Icc 0 1) (fun ρ ↦ -K * ρ ^ 2) := by
  refine ⟨convex_Icc 0 1, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hident : -K * (a * x + b * y) ^ 2 - (a * (-K * x ^ 2) + b * (-K * y ^ 2)) =
      K * a * b * (x - y) ^ 2 := by
    calc -K * (a * x + b * y) ^ 2 - (a * (-K * x ^ 2) + b * (-K * y ^ 2))
        = K * ((a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2) := by rw [hab]; ring
      _ = K * a * b * (x - y) ^ 2 := by ring
  linarith [mul_pos (mul_pos (mul_pos hK ha) hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))]

private lemma isSignChangingDiffusivity_linear {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    IsSignChangingDiffusivity (fun ρ ↦ α - ρ) α :=
  isSignChangingDiffusivity_iff.mpr ⟨hα, (contDiff_const.sub contDiff_id).contDiffOn,
    fun _ h ↦ by linarith [h.2], fun _ h ↦ by linarith [h.1]⟩

private lemma isBistableReaction_cubic {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    IsBistableReaction (fun ρ ↦ ρ * (ρ - γ) * (1 - ρ)) γ :=
  isBistableReaction_iff.mpr ⟨hγ,
    (((continuous_id.mul (continuous_id.sub continuous_const)).mul
      (continuous_const.sub continuous_id))).continuousOn,
    fun _ h ↦ mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h.1 (by linarith [h.2]))
      (by linarith [h.2, hγ.2]),
    fun _ h ↦ mul_pos (mul_pos (hγ.1.trans h.1) (by linarith [h.1])) (by linarith [h.2]),
    by ring, by ring, by ring⟩

private lemma hasDerivAt_const_mul_sq (K x : ℝ) :
    HasDerivAt (fun ρ ↦ K * ρ ^ 2) (2 * K * x) x :=
  (((hasDerivAt_id' x).pow 2).const_mul K).congr_deriv (by ring)

private lemma deriv_const_mul_sq (K x : ℝ) : deriv (fun ρ ↦ K * ρ ^ 2) x = 2 * K * x :=
  (hasDerivAt_const_mul_sq K x).deriv

private lemma derivWithin_const_mul_sq (K : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    derivWithin (fun ρ ↦ K * ρ ^ 2) (Icc 0 1) x = 2 * K * x :=
  (hasDerivAt_const_mul_sq K x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx)

private lemma cubic_Dg_diffQuotient_one_bdd {α γ a : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (_hγ : 0 < γ) (ha_ge : max α γ ≤ a) (ha_lt : a < 1) :
    BddAbove (diffQuotient (fun ρ ↦ (α - ρ) * (ρ * (ρ - γ) * (1 - ρ))) 1 '' Ico a 1) ∧
      sSup (diffQuotient (fun ρ ↦ (α - ρ) * (ρ * (ρ - γ) * (1 - ρ))) 1 '' Ico a 1) ≤ 1 - α := by
  have hpt : ∀ ρ ∈ Ico a 1,
      diffQuotient (fun t ↦ (α - t) * (t * (t - γ) * (1 - t))) 1 ρ ≤ 1 - α := fun ρ hρ ↦ by
    have hne : ρ - 1 ≠ 0 := (sub_neg.mpr hρ.2).ne
    rw [show diffQuotient (fun t ↦ (α - t) * (t * (t - γ) * (1 - t))) 1 ρ =
      (ρ - α) * (ρ * (ρ - γ)) by
      rw [diffQuotient_apply]; simp only [sub_self, mul_zero, sub_zero]; rw [div_eq_iff hne]; ring]
    have hα_le : α ≤ ρ := (le_max_left α γ).trans (ha_ge.trans hρ.1)
    have hγ_le : γ ≤ ρ := (le_max_right α γ).trans (ha_ge.trans hρ.1)
    exact (mul_le_mul (by linarith [hρ.2])
      (mul_le_one_of_Icc hρ.2.le (sub_nonneg.mpr hγ_le) (by linarith [hρ.2, _hγ]))
      (mul_nonneg (hα.1.le.trans hα_le) (sub_nonneg.mpr hγ_le)) (by linarith [hα.2])).trans_eq
      (mul_one _)
  exact ⟨⟨1 - α, fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ hpt ρ hρ⟩,
    csSup_le ⟨_, mem_image_of_mem _ (x := a) ⟨le_rfl, ha_lt⟩⟩ fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ hpt ρ hρ⟩

private lemma isSignChangingBistableSystem_quad_linear_cubic (K : ℝ) {α γ : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    IsSignChangingBistableSystem (fun ρ ↦ K * ρ ^ 2) (fun ρ ↦ α - ρ)
      (fun ρ ↦ ρ * (ρ - γ) * (1 - ρ)) α γ :=
  ⟨isConvectionFlux_const_mul_sq K, isSignChangingDiffusivity_linear hα,
    isBistableReaction_cubic hγ⟩

/-- Concrete polynomial witness instantiating `thm_f_convex_suff` with strictly convex non-zero
flux `f(ρ) = ρ² / 10000`, `D(ρ) = 9999/10000 - ρ`, and `g(ρ) = ρ (ρ - 1/10000) (1 - ρ)`. -/
theorem thm_f_convex_suff_witness :
    let α : ℝ := 9999 / 10000; let γ : ℝ := 1 / 10000
    let f : ℝ → ℝ := fun ρ ↦ (1 / 10000 : ℝ) * ρ ^ 2
    let D : ℝ → ℝ := fun ρ ↦ α - ρ; let g : ℝ → ℝ := fun ρ ↦ ρ * (ρ - γ) * (1 - ρ)
    IsSignChangingBistableSystem f D g α γ ∧ ConvexOn ℝ (Icc 0 1) f ∧
      admissibleSpeedSet f D g = {critSpeedC1 f D g α γ} ∧
      (admissibleSpeedSet f D g).Nonempty := by
  intro α γ f D g
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  have hγ : γ ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num [γ], by norm_num [γ]⟩
  have hs := isSignChangingBistableSystem_quad_linear_cubic (1 / 10000) hα hγ
  have hf_conv : ConvexOn ℝ (Icc 0 1) f := convexOn_pos_mul_sq (by norm_num)
  obtain ⟨hbdd, hSq1_le⟩ :=
    cubic_Dg_diffQuotient_one_bdd hα hγ.1 (max_le le_rfl (by norm_num [α, γ])) hα.2
  have hd0 : derivWithin f (Icc 0 1) 0 = 0 := by
    rw [derivWithin_const_mul_sq _ (left_mem_Icc.mpr zero_le_one)]; ring
  have hd1 : derivWithin f (Icc 0 1) 1 = 2 / 10000 := by
    rw [derivWithin_const_mul_sq _ (right_mem_Icc.mpr zero_le_one)]; norm_num
  have hSig_le : convexSigma f D g α ≤ 1 / 40 := by
    rw [convexSigma_apply, hd1, hd0]
    linarith [(Real.sqrt_le_sqrt (hSq1_le.trans (by norm_num [α] : 1 - α ≤ (1 / 100) ^ 2))).trans_eq
      (Real.sqrt_sq (by norm_num))]
  have hSig_nn : 0 ≤ convexSigma f D g α := by rw [convexSigma_apply, hd1, hd0]; positivity
  have hM_le : reactionDiffMax D g γ ≤ 1 / 100000000 := by
    rw [reactionDiffMax_apply]
    refine csSup_le ⟨0, 0, left_mem_Icc.mpr hγ.1.le, by simp [g]⟩ fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ ?_
    dsimp only; rw [show -(D ρ * g ρ) = ((α - ρ) * (1 - ρ)) * (ρ * (γ - ρ)) by dsimp [D, g]; ring]
    have h1 : (α - ρ) * (1 - ρ) ≤ 1 := by
      have ha1 : α - ρ ≤ 1 := by linarith [hρ.1, hα.2]
      have h1ρ0 : 0 ≤ 1 - ρ := by linarith [hρ.2, hγ.2]
      have h1ρ1 : 1 - ρ ≤ 1 := by linarith [hρ.1]
      exact (mul_le_mul ha1 h1ρ1 h1ρ0 zero_le_one).trans_eq (one_mul 1)
    have h2 := (mul_le_mul hρ.2 (by linarith [hρ.1] : γ - ρ ≤ γ) (sub_nonneg.mpr hρ.2)
      hγ.1.le).trans_eq (by norm_num [γ] : γ * γ = 1 / 100000000)
    exact (mul_le_mul h1 h2 (mul_nonneg hρ.1 (sub_nonneg.mpr hρ.2))
      zero_le_one).trans_eq (one_mul _)
  let P : ℝ → ℝ := fun ρ ↦
    ρ ^ 5 / 5 - (1 + α + γ) * ρ ^ 4 / 4 + (α + γ + α * γ) * ρ ^ 3 / 3 - α * γ * ρ ^ 2 / 2
  have hint_eq : ∫ ρ in (0 : ℝ)..α, D ρ * g ρ = P α - P 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
      (by fun_prop : Continuous P).continuousOn (fun ρ _ ↦ ?_)
      (((continuousOn_mul_Dg hs).mono
        (by rw [uIcc_of_le hα.1.le]; exact Icc_subset_Icc_right hα.2.le)).intervalIntegrable)
    exact ((((((hasDerivAt_id ρ).pow 5).div_const 5).sub
      ((((hasDerivAt_id ρ).pow 4).const_mul (1 + α + γ)).div_const 4)).add
      ((((hasDerivAt_id ρ).pow 3).const_mul (α + γ + α * γ)).div_const 3)).sub
      ((((hasDerivAt_id ρ).pow 2).const_mul (α * γ)).div_const 2) |>.congr_deriv
      (by dsimp [D, g]; ring)).hasDerivWithinAt
  have hcond : 2 * α ^ 2 * convexSigma f D g α / 3 * (convexSigma f D g α +
      Real.sqrt (convexSigma f D g α ^ 2 + 2 / α * reactionDiffMax D g γ)) ≤
      ∫ ρ in (0 : ℝ)..α, D ρ * g ρ := by
    have hrad_le :
        Real.sqrt (convexSigma f D g α ^ 2 + 2 / α * reactionDiffMax D g γ) ≤ 1 / 30 := by
      have hsq := pow_le_pow_left₀ hSig_nn hSig_le 2
      have h2 : 2 / α * reactionDiffMax D g γ ≤ 2 / α * (1 / 100000000) :=
        mul_le_mul_of_nonneg_left hM_le (by positivity)
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 30))
      dsimp [α] at h2; linarith
    have hf1 : 2 * α ^ 2 * convexSigma f D g α / 3 ≤ 2 * α ^ 2 * (1 / 40) / 3 := by
      have : 0 ≤ 2 * α ^ 2 / 3 := by positivity
      nlinarith
    have hlhs := (mul_le_mul hf1 (by linarith [hrad_le] : convexSigma f D g α +
      Real.sqrt (convexSigma f D g α ^ 2 + 2 / α * reactionDiffMax D g γ) ≤ 1 / 40 + 1 / 30)
      (by positivity) (by dsimp [α]; norm_num)).trans (by norm_num [α] : _ ≤ (1 / 1000 : ℝ))
    exact hlhs.trans (by rw [hint_eq]; norm_num [P, α, γ])
  obtain ⟨_, _, _, _, hset, hne⟩ := thm_f_convex_suff hs hf_conv hbdd hcond
  exact ⟨hs, hf_conv, hset, hne⟩

/-- Concrete polynomial witness instantiating `th_sufficient_conditions_gt` (Theorem 2.3(a),
`γ < α`) with `f(ρ) = -10 ρ²`, `D(ρ) = 2/3 - ρ`, and `g(ρ) = ρ (ρ - 1/3) (1 - ρ)`. -/
theorem th_sufficient_conditions_gt_witness :
    let α : ℝ := 2 / 3; let γ : ℝ := 1 / 3; let f : ℝ → ℝ := fun ρ ↦ -10 * ρ ^ 2
    let D : ℝ → ℝ := fun ρ ↦ α - ρ; let g : ℝ → ℝ := fun ρ ↦ ρ * (ρ - γ) * (1 - ρ)
    IsSignChangingBistableSystem f D g α γ ∧ StrictConcaveOn ℝ (Icc 0 1) f ∧
      admissibleSpeedSet f D g = {critSpeedC1 f D g α γ} ∧
      (admissibleSpeedSet f D g).Nonempty := by
  intro α γ f D g
  have hs := isSignChangingBistableSystem_quad_linear_cubic (-10)
    (α := α) (γ := γ) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hf_conc : StrictConcaveOn ℝ (Icc 0 1) f :=
    by simpa [f] using strictConcaveOn_neg_mul_sq (K := 10) (by norm_num)
  obtain ⟨hbdd1, hSq1_le⟩ := cubic_Dg_diffQuotient_one_bdd hs.diffusivity.alpha_mem
    hs.reaction.gamma_pos (max_le le_rfl (by norm_num [α, γ])) hs.diffusivity.alpha_lt_one
  have hgd : HasDerivAt g (2 / 9) γ :=
    ((((hasDerivAt_id γ).mul ((hasDerivAt_id γ).sub_const γ)).mul
      ((hasDerivAt_const γ 1).sub (hasDerivAt_id γ)))).congr_deriv (by norm_num [γ])
  have hSqγ_le : sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ) ≤ 1 := by
    refine csSup_le ⟨_, mem_image_of_mem _ (x := 0) ⟨le_rfl, hs.reaction.gamma_pos⟩⟩
      fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ ?_
    have hne : ρ - γ ≠ 0 := (sub_neg.mpr hρ.2).ne
    rw [show diffQuotient (fun t ↦ D t * g t) γ ρ = (α - ρ) * (ρ * (1 - ρ)) by
      rw [diffQuotient_apply]; dsimp [D, g]; simp only [sub_self, mul_zero, zero_mul, sub_zero]
      rw [div_eq_iff hne]; ring]
    exact mul_le_one_of_Icc (by linarith [hρ.1, hs.diffusivity.alpha_lt_one])
      (mul_nonneg hρ.1 (by linarith [hρ.2, hs.reaction.gamma_mem.2]))
      (mul_le_one_of_Icc (hρ.2.le.trans hs.reaction.gamma_mem.2.le)
        (by linarith [hρ.2, hs.reaction.gamma_mem.2]) (by linarith [hρ.1]))
  have hcond : 2 * (Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)) +
      Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ))) ≤
      deriv f γ - (f 1 - f α) / (1 - α) := by
    have h4 := two_mul_sqrt_add_le_four (hSq1_le.trans (by norm_num [α])) hSqγ_le
    have hrhs : deriv f γ - (f 1 - f α) / (1 - α) = 10 := by
      rw [show f = fun ρ ↦ (-10 : ℝ) * ρ ^ 2 from rfl, deriv_const_mul_sq]; norm_num [f, α, γ]
    linarith
  obtain ⟨_, _, _, hset, hne⟩ := th_sufficient_conditions_gt hs hf_conc (by norm_num [α, γ])
    hgd.differentiableAt (by rw [hgd.deriv]; norm_num) hbdd1 hcond
  exact ⟨hs, hf_conc, hset, hne⟩

/-- Concrete Hölder witness instantiating `th_sufficient_conditions_eq` (Theorem 2.3(b), `α = γ`)
with `f(ρ) = -10 ρ²`, `D(ρ) = 1/2 - ρ`, and `g(ρ) = ρ (1 - ρ) sgn(ρ - 1/2) √|ρ - 1/2|`. -/
theorem th_sufficient_conditions_eq_witness :
    let α : ℝ := 1 / 2; let γ : ℝ := 1 / 2; let f : ℝ → ℝ := fun ρ ↦ -10 * ρ ^ 2
    let D : ℝ → ℝ := fun ρ ↦ α - ρ
    let g : ℝ → ℝ := fun ρ ↦
      ρ * (1 - ρ) * (if ρ ≤ γ then -Real.sqrt (γ - ρ) else Real.sqrt (ρ - γ))
    IsSignChangingBistableSystem f D g α γ ∧ StrictConcaveOn ℝ (Icc 0 1) f ∧
      IsIntegrableSteepAtGamma g γ ∧
      ∃ c₁ c₂ : ℝ, c₁ < c₂ ∧ admissibleSpeedSet f D g = Icc c₁ c₂ := by
  intro α γ f D g
  have hα : α ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num [α], by norm_num [α]⟩
  let s : ℝ → ℝ := fun ρ ↦ if ρ ≤ γ then -Real.sqrt (γ - ρ) else Real.sqrt (ρ - γ)
  have hs_cont : Continuous s := Continuous.if_le
    (continuous_neg.comp (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)))
    (Real.continuous_sqrt.comp (continuous_id.sub continuous_const))
    continuous_id continuous_const (fun x hx ↦ by simp [hx])
  have hg_bist : IsBistableReaction g γ := isBistableReaction_iff.mpr ⟨hα,
    ((continuous_id.mul (continuous_const.sub continuous_id)).mul hs_cont).continuousOn,
    fun ρ hρ ↦ by
      dsimp [g]; split_ifs with hle
      · exact mul_neg_of_pos_of_neg (mul_pos hρ.1 (by dsimp [γ] at hρ; linarith [hρ.2]))
          (neg_lt_zero.mpr (Real.sqrt_pos.mpr (sub_pos.mpr hρ.2)))
      · exact absurd hρ.2.le hle,
    fun ρ hρ ↦ by
      dsimp [g]; split_ifs with hle
      · exact absurd hρ.1 (not_lt.mpr hle)
      · exact mul_pos (mul_pos (hα.1.trans hρ.1) (sub_pos.mpr hρ.2))
          (Real.sqrt_pos.mpr (sub_pos.mpr hρ.1)),
    by norm_num [g, γ], by simp [g], by norm_num [g, γ]⟩
  have hs_sys : IsSignChangingBistableSystem f D g α γ :=
    ⟨isConvectionFlux_const_mul_sq _, isSignChangingDiffusivity_linear hα, hg_bist⟩
  have hf_conc : StrictConcaveOn ℝ (Icc 0 1) f :=
    by simpa [f] using strictConcaveOn_neg_mul_sq (K := 10) (by norm_num)
  have hsteep : IsIntegrableSteepAtGamma g γ := by
    refine isIntegrableSteepAtGamma_iff.mpr ⟨1 / 16, by norm_num, 1 / 2, by norm_num, 1 / 4,
      by norm_num, fun φ hφ ↦ ?_⟩
    have habs_s : |s φ| = |φ - γ| ^ (1 / 2 : ℝ) := by
      dsimp [s]; split_ifs with hle
      · rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonpos (sub_nonpos.mpr hle),
          neg_sub, Real.sqrt_eq_rpow]
      · rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (sub_pos.mpr (not_le.mp hle)),
          Real.sqrt_eq_rpow]
    have hquad : 1 / 16 ≤ φ * (1 - φ) := by dsimp [γ] at hφ; nlinarith [hφ.1, hφ.2]
    change 1 / 16 * |φ - γ| ^ (1 / 2 : ℝ) ≤ |(φ * (1 - φ)) * s φ|
    rw [abs_mul, abs_of_nonneg (show 0 ≤ φ * (1 - φ) by linarith), habs_s]
    exact mul_le_mul_of_nonneg_right hquad (Real.rpow_nonneg (abs_nonneg _) _)
  have hpt1 : ∀ ρ ∈ Ico α 1, diffQuotient (fun t ↦ D t * g t) 1 ρ ≤ 1 := fun ρ hρ ↦ by
    rcases eq_or_lt_of_le hρ.1 with rfl | hgt
    · rw [diffQuotient_apply]; simp [D, g]
    · have hne : ρ - 1 ≠ 0 := (sub_neg.mpr hρ.2).ne
      rw [show diffQuotient (fun t ↦ D t * g t) 1 ρ = ((ρ - α) * ρ) * Real.sqrt (ρ - γ) by
        rw [diffQuotient_apply]; dsimp [D, g]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (show γ < ρ from hgt)),
          ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num [γ] : ¬(1 : ℝ) ≤ γ)]
        simp only [sub_self, mul_zero, zero_mul, sub_zero]; rw [div_eq_iff hne]; ring]
      exact mul_le_one_of_Icc
        (mul_le_one_of_Icc (by dsimp [α] at hgt ⊢; linarith [hρ.2]) (hα.1.le.trans hgt.le) hρ.2.le)
        (Real.sqrt_nonneg _)
        ((Real.sqrt_le_sqrt (by dsimp [γ] at hgt ⊢; linarith [hρ.2])).trans_eq Real.sqrt_one)
  have hbdd1 : BddAbove (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1) :=
    ⟨1, fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ hpt1 ρ hρ⟩
  have hSq1_le : sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1) ≤ 1 :=
    csSup_le ⟨_, mem_image_of_mem _ (x := α) ⟨le_rfl, hα.2⟩⟩ fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ hpt1 ρ hρ
  have hSqγ_le : sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ) ≤ 1 := by
    refine csSup_le ⟨_, mem_image_of_mem _ (x := 0) ⟨le_rfl, hα.1⟩⟩ fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ ?_
    have hne : ρ - γ ≠ 0 := (sub_neg.mpr hρ.2).ne
    rw [show diffQuotient (fun t ↦ D t * g t) γ ρ = (ρ * (1 - ρ)) * Real.sqrt (γ - ρ) by
      rw [diffQuotient_apply]; dsimp [D, g]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hρ.2.le h, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      simp only [sub_self, Real.sqrt_zero, neg_zero, mul_zero, sub_zero]
      have hαeq : α = γ := rfl; rw [hαeq, div_eq_iff hne]; ring]
    exact mul_le_one_of_Icc
      (mul_le_one_of_Icc (hρ.2.le.trans hα.2.le) (by linarith [hρ.2, hα.2]) (by linarith [hρ.1]))
      (Real.sqrt_nonneg _)
      ((Real.sqrt_le_sqrt (by dsimp [γ]; linarith [hρ.1])).trans_eq Real.sqrt_one)
  have hcond : 2 * (Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico α 1)) +
      Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) γ '' Ico 0 γ))) ≤
      deriv f γ - (f 1 - f α) / (1 - α) := by
    have h4 := two_mul_sqrt_add_le_four hSq1_le hSqγ_le
    have hrhs : deriv f γ - (f 1 - f α) / (1 - α) = 5 := by
      rw [show f = fun ρ ↦ (-10 : ℝ) * ρ ^ 2 from rfl, deriv_const_mul_sq]; norm_num [f, α, γ]
    linarith
  obtain ⟨_, _, c₁, c₂, hc₁₂, hset⟩ :=
    th_sufficient_conditions_eq hs_sys hf_conc rfl hsteep hbdd1 hcond
  exact ⟨hs_sys, hf_conc, hsteep, c₁, c₂, hc₁₂, hset⟩

/-- Concrete polynomial witness instantiating `th_sufficient_conditions_lt` (Theorem 2.3(c),
`α < γ`) with `f(ρ) = -15 ρ²`, `D(ρ) = 1/3 - ρ`, and `g(ρ) = ρ (ρ - 2/3) (1 - ρ)`. -/
theorem th_sufficient_conditions_lt_witness :
    let α : ℝ := 1 / 3; let γ : ℝ := 2 / 3; let f : ℝ → ℝ := fun ρ ↦ -15 * ρ ^ 2
    let D : ℝ → ℝ := fun ρ ↦ α - ρ; let g : ℝ → ℝ := fun ρ ↦ ρ * (ρ - γ) * (1 - ρ)
    IsSignChangingBistableSystem f D g α γ ∧ StrictConcaveOn ℝ (Icc 0 1) f ∧
      (interior (admissibleSpeedSet f D g)).Nonempty ∧
      (admissibleSpeedSet f D g).Nonempty := by
  intro α γ f D g
  have hs := isSignChangingBistableSystem_quad_linear_cubic (-15)
    (α := α) (γ := γ) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  have hf_conc : StrictConcaveOn ℝ (Icc 0 1) f :=
    by simpa [f] using strictConcaveOn_neg_mul_sq (K := 15) (by norm_num)
  obtain ⟨hbdd1, hSq1_le⟩ := cubic_Dg_diffQuotient_one_bdd hs.diffusivity.alpha_mem
    hs.reaction.gamma_pos (max_le (by norm_num [α, γ]) le_rfl) hs.reaction.gamma_mem.2
  have hSqα_le : sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) α '' (Icc 0 γ \ {α})) ≤ 1 := by
    refine csSup_le ⟨_, mem_image_of_mem _ (x := 0)
        ⟨⟨le_rfl, hs.reaction.gamma_pos.le⟩, hs.diffusivity.alpha_pos.ne⟩⟩
      fun _ ⟨ρ, hρ, h⟩ ↦ h ▸ ?_
    have hne : ρ - α ≠ 0 := sub_ne_zero.mpr hρ.2
    rw [show diffQuotient (fun t ↦ D t * g t) α ρ = (ρ * (γ - ρ)) * (1 - ρ) by
      rw [diffQuotient_apply]; dsimp [D, g]; simp only [sub_self, zero_mul, sub_zero]
      rw [div_eq_iff hne]; ring]
    exact mul_le_one_of_Icc
      (mul_le_one_of_Icc (hρ.1.2.trans hs.reaction.gamma_mem.2.le) (sub_nonneg.mpr hρ.1.2)
        (by linarith [hρ.1.1, hs.reaction.gamma_mem.2]))
      (by linarith [hρ.1.2, hs.reaction.gamma_mem.2]) (by linarith [hρ.1.1])
  have hcond : 2 * (Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) 1 '' Ico γ 1)) +
      Real.sqrt (sSup (diffQuotient (fun ρ ↦ D ρ * g ρ) α '' (Icc 0 γ \ {α})))) <
      deriv f γ - (f 1 - f γ) / (1 - γ) := by
    have h4 := two_mul_sqrt_add_le_four (hSq1_le.trans (by norm_num [α])) hSqα_le
    have hrhs : deriv f γ - (f 1 - f γ) / (1 - γ) = 5 := by
      rw [show f = fun ρ ↦ (-15 : ℝ) * ρ ^ 2 from rfl, deriv_const_mul_sq]; norm_num [f, α, γ]
    linarith
  obtain ⟨_, hint, hne, _, _⟩ :=
    th_sufficient_conditions_lt hs hf_conc (by norm_num [α, γ]) hbdd1 hcond
  exact ⟨hs, hf_conc, hint, hne⟩

end ConcreteWitnesses

end Papers.arxiv_2107_10530

end
