module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Casey Rodriguez, "Longitudinal shock waves
   in a class of semi-infinite stretch-limited elastic strings", arXiv:2102.07600,
   https://arxiv.org/abs/2102.07600. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07600.PiecewiseConstant
public import Papers.arxiv_2102_07600.WellPosedness

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuation Criterion, Blow-Up Counterexample, and `L^∞` Instability

Repaired continuation criterion for classical shock solutions past a finite time `T < T(ζ)`,
a genuine counterexample showing that the hypothesis `T < T(ζ)` is indispensable when `ζ > 0`,
and the `L^∞` instability construction demonstrating that arbitrarily small `L^∞` perturbations
of piecewise-constant stretched motions with `ζ > 0` nucleate a second inextensible segment at
a strictly earlier maximal existence time `T_+ = (N₁ - (τ + ε)) / ζ < T(ζ)`.

## Main declarations

- `Papers.arxiv_2102_07600.continuation_domain_and_barChi`,
  `Papers.arxiv_2102_07600.tendsto_σ_nhdsLT_sSup`,
  `Papers.arxiv_2102_07600.continuation_criterion`,
  `Papers.arxiv_2102_07600.continuation_criterion_of_bddAbove`: domain inclusion, `barChi`
  representation, monotone left-limit convergence, and repaired continuation criterion with unique
  extension past `T < p.finalTime`.
- `Papers.arxiv_2102_07600.continuation_criterion_counterexample`: genuine counterexample to
  the un-repaired continuation criterion at `T = p.finalTime` when `ζ > 0`.
- `Papers.arxiv_2102_07600.linfty_instability_second_inextensible_segment`: smooth compactly
  supported `L^∞`-small perturbation of any piecewise-constant stretched motion with `ζ > 0`
  producing a maximal classical shock solution with `T_+ = (N₁ - (τ + ε)) / ζ < T(ζ)` and
  `∂_s χ(s, t) = ζ t + τ + ε` on `[2 R + t, 3 R - t]`.

## Source correspondence

- Continuation criterion: `LongMotionSLStrings2.tex`, Section 3.2,
  Proposition 3.4 (`p:cont_criterion`, `eq:ext_assumption`).
- `L^∞` instability of piecewise-constant stretched motions when `ζ > 0`: Section 4.2.

## Formalization Notes

- In Proposition 3.4 (`p:cont_criterion`), continuation past a finite time `T`
  additionally requires `T < T(ζ)` when `ζ > 0`. At `T = T(ζ)`, the counterexample
  `continuation_criterion_counterexample` satisfies all stated hypotheses of Proposition
  3.4 yet admits no extension past `T(ζ)`.
-/

open Filter Set Topology

namespace Papers.arxiv_2102_07600

public section

/-! ### 1. Continuation Criterion (Proposition 3.4) -/

/-- For any classical shock solution `(χ, N, σ)` on `[0, T)`, its extensible region is contained in
the characteristic domain `charDomain σ₀ (Ici 0)` and `χ` coincides with the global d'Alembert
extension `barChi χ₀ χ₁ σ₀` on the extensible region. -/
theorem continuation_domain_and_barChi {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ : ℝ}
    {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ) :
    extensibleRegion σ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T} ⊆ charDomain σ₀ (Set.Ici 0) ∧
      ∀ q ∈ extensibleRegion σ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T},
        χ q = barChi χ₀ χ₁ σ₀ q := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, t⟩ hq
    rw [mem_extensibleRegion] at hq
    exact hsol.mem_charDomain hq.1.1 hq.1.2 hq.2
  · rintro ⟨s, t⟩ hq
    rw [mem_extensibleRegion] at hq
    exact hsol.eq_barChi hq.1.1 hq.1.2 hq.2

/-- If the shock front `σ` of a classical shock solution on `[0, T)` is bounded above on `[0, T)`,
then `σ(t)` converges as `t → T⁻` to `sSup (σ '' Set.Ico 0 T)`. -/
theorem tendsto_σ_nhdsLT_sSup {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ (T : WithTop ℝ) χ N σ)
    (hbdd : BddAbove (σ '' Set.Ico 0 T)) :
    Filter.Tendsto σ (𝓝[<] T) (𝓝 (sSup (σ '' Set.Ico 0 T))) := by
  have hT_pos : 0 < T := WithTop.coe_pos.mp hsol.pos
  have hne : (σ '' Set.Ico 0 T).Nonempty := ⟨σ 0, 0, ⟨le_rfl, hT_pos⟩, rfl⟩
  have hmono : MonotoneOn σ (Set.Ico 0 T) := by
    intro t₁ ht₁ t₂ ht₂ hle
    exact hsol.σ_strictMonoOn.monotoneOn
      ⟨ht₁.1, WithTop.coe_lt_coe.mpr ht₁.2⟩
      ⟨ht₂.1, WithTop.coe_lt_coe.mpr ht₂.2⟩ hle
  set L : ℝ := sSup (σ '' Set.Ico 0 T)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, ⟨t₁, ht₁, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self L hε)
  filter_upwards [Ioo_mem_nhdsLT ht₁.2] with t ht
  have ht_Ico : t ∈ Set.Ico 0 T := ⟨le_trans ht₁.1 ht.1.le, ht.2⟩
  have hle_L : σ t ≤ L := le_csSup hbdd ⟨t, ht_Ico, rfl⟩
  have hge_t₁ : σ t₁ ≤ σ t := hmono ht₁ ht_Ico ht.1.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Proposition 3.4 (`p:cont_criterion`, `LongMotionSLStrings2.tex:1097-1115`), repaired
continuation criterion: if `(χ, N, σ)` is a classical shock solution on `[0, T)` with
`T < p.finalTime` such that `σ(t) → σ_T` as `t → T⁻`, the extensible-side tension
`∂_s barChi(s, T)` stays strictly in `(η, N₁)` on `[σ_T, ∞)`, and the Lax entropy shock speed
condition holds at `(σ_T, T)`, then `(χ, N, σ)` extends uniquely to a classical shock solution
on `[0, T_bar]` for some `T_bar > T`. -/
theorem continuation_criterion {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T σ_T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀)
    (hT_lt : (T : WithTop ℝ) < p.finalTime)
    (hsol : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ (T : WithTop ℝ) χ N σ)
    (hσ_lim : Filter.Tendsto σ (𝓝[<] T) (𝓝 σ_T))
    (hbounds_T : ∀ s ∈ Set.Ici σ_T,
      p.η < fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, T) (1, 0) ∧
        fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, T) (1, 0) < p.N₁)
    (hspeed : 1 < fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_T, T) (0, 1) /
      (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_T, T) (1, 0))) :
    ∃ T_bar : ℝ, T < T_bar ∧ ∃ χ' N' : ℝ × ℝ → ℝ, ∃ σ' : ℝ → ℝ,
      IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T_bar χ' N' σ' ∧
        Set.EqOn σ' σ (Set.Ico 0 T) ∧
        Set.EqOn χ' χ (Set.Ici 0 ×ˢ Set.Ico 0 T) ∧
        Set.EqOn N' N (Set.Ici 0 ×ˢ Set.Ico 0 T) ∧
        ∀ (χ'' N'' : ℝ × ℝ → ℝ) (σ'' : ℝ → ℝ),
          IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T_bar χ'' N'' σ'' →
            Set.EqOn σ'' σ' (Set.Icc 0 T_bar) ∧
              Set.EqOn χ'' χ' (Set.Ici 0 ×ˢ Set.Icc 0 T_bar) ∧
              Set.EqOn N'' N' (Set.Ici 0 ×ˢ Set.Icc 0 T_bar) := by
  obtain ⟨T_bar, hT_bar, χ', N', σ', hsol', hσ_eq, hχ_eq, hN_eq⟩ :=
    extend_shockSolutionOn_at_time hdata.hχ₀'_lim hdata.hχ₁'_lim hT_lt hsol hσ_lim hbounds_T
      hspeed
  exact ⟨T_bar, hT_bar, χ', N', σ', hsol', hσ_eq, hχ_eq, hN_eq,
    fun χ'' N'' σ'' hsol'' ↦ shockSolutionOn_unique hsol'' hsol'⟩

/-- Bounded-front form of Proposition 3.4 (`p:cont_criterion`,
`LongMotionSLStrings2.tex:1097-1115`): when `σ` is bounded above on `[0, T)`, its left limit
`σ_T = sSup (σ '' Set.Ico 0 T)` exists automatically, and the continuation hypotheses at `σ_T`
yield a unique extension past `T < p.finalTime`. -/
theorem continuation_criterion_of_bddAbove {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ} {σ₀ T : ℝ}
    {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀)
    (hT_lt : (T : WithTop ℝ) < p.finalTime)
    (hsol : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ (T : WithTop ℝ) χ N σ)
    (hbdd : BddAbove (σ '' Set.Ico 0 T))
    (hbounds_T : ∀ s ∈ Set.Ici (sSup (σ '' Set.Ico 0 T)),
      p.η < fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, T) (1, 0) ∧
        fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, T) (1, 0) < p.N₁)
    (hspeed : 1 < fderiv ℝ (barChi χ₀ χ₁ σ₀) (sSup (σ '' Set.Ico 0 T), T) (0, 1) /
      (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (sSup (σ '' Set.Ico 0 T), T) (1, 0))) :
    ∃ T_bar : ℝ, T < T_bar ∧ ∃ χ' N' : ℝ × ℝ → ℝ, ∃ σ' : ℝ → ℝ,
      IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T_bar χ' N' σ' ∧
        Set.EqOn σ' σ (Set.Ico 0 T) ∧
        Set.EqOn χ' χ (Set.Ici 0 ×ˢ Set.Ico 0 T) ∧
        Set.EqOn N' N (Set.Ici 0 ×ˢ Set.Ico 0 T) ∧
        ∀ (χ'' N'' : ℝ × ℝ → ℝ) (σ'' : ℝ → ℝ),
          IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T_bar χ'' N'' σ'' →
            Set.EqOn σ'' σ' (Set.Icc 0 T_bar) ∧
              Set.EqOn χ'' χ' (Set.Ici 0 ×ˢ Set.Icc 0 T_bar) ∧
              Set.EqOn N'' N' (Set.Ici 0 ×ˢ Set.Icc 0 T_bar) :=
  continuation_criterion hdata hT_lt hsol (tendsto_σ_nhdsLT_sSup hsol hbdd) hbounds_T hspeed

/-! ### 2. Counterexample to Un-repaired Proposition 3.4 at `T = T(ζ)` -/

private noncomputable def ceChi1Ext (s : ℝ) : ℝ :=
  s - 3 / 2 + 2 / s

private theorem ce_isShockFrontInitialData :
    IsShockFrontInitialData StringParams.examplePosZeta
      (simpleInitialChi0 StringParams.examplePosZeta 1)
      (simpleInitialChi1 1 ceChi1Ext)
      (simpleInitialN0 StringParams.examplePosZeta 1 ceChi1Ext) 1 := by
  apply simpleInitialData_isShockFrontInitialData StringParams.examplePosZeta one_pos
  · have hinv : ContDiffOn ℝ 1 (fun s : ℝ ↦ (2 : ℝ) / s) (Set.Ici 1) :=
      contDiffOn_const.div contDiffOn_id fun s hs ↦ by
        rw [Set.mem_Ici] at hs
        linarith
    exact ((contDiffOn_id.sub contDiffOn_const).add hinv)
  · have hd : ∀ s ∈ Set.Ici (1 : ℝ),
        derivWithin ceChi1Ext (Set.Ici 1) s = 1 - 2 / s ^ 2 := by
      intro s hs
      have hs0 : s ≠ 0 := by rw [Set.mem_Ici] at hs; linarith
      have h1 : HasDerivAt (fun x : ℝ ↦ x - 3 / 2) 1 s := (hasDerivAt_id s).sub_const (3 / 2 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) / x) (-(2 / s ^ 2)) s := by
        have hi := (hasDerivAt_inv hs0).const_mul (2 : ℝ)
        refine (hi.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by ring)).congr_deriv ?_
        ring
      have hsum : HasDerivAt ceChi1Ext (1 - 2 / s ^ 2) s :=
        ((h1.fun_add h2).congr_deriv (by ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      exact hsum.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 1 s hs)
    have hlim : Filter.Tendsto (fun s : ℝ ↦ 1 - 2 / s ^ 2) Filter.atTop (nhds 1) := by
      have hsq : Filter.Tendsto (fun s : ℝ ↦ s ^ 2) Filter.atTop Filter.atTop :=
        tendsto_pow_atTop (by norm_num)
      have hdiv : Filter.Tendsto (fun s : ℝ ↦ (2 : ℝ) / s ^ 2) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hsq
      simpa using tendsto_const_nhds.sub hdiv
    rw [StringParams.examplePosZeta_ζ]
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
    exact (hd s hs).symm
  · simp [ceChi1Ext]
    norm_num

private theorem ce_barChi_eq {s t : ℝ} (ht : 0 ≤ t) (hst : 1 ≤ s - t) :
    barChi (simpleInitialChi0 StringParams.examplePosZeta 1)
        (simpleInitialChi1 1 ceChi1Ext) 1 (s, t) =
      s + 1 + t * (s - 3 / 2) + Real.log ((s + t) / (s - t)) := by
  have hplus : 1 ≤ s + t := by linarith
  have hchi0 : ∀ x : ℝ, 1 ≤ x → simpleInitialChi0 StringParams.examplePosZeta 1 x = x + 1 := by
    intro x hx
    rw [simpleInitialChi0_def]
    split_ifs with hle
    · have : x = 1 := le_antisymm hle hx
      subst this
      norm_num
    · simp only [StringParams.examplePosZeta_N₁, StringParams.examplePosZeta_τ]
      ring
  have hcongr : Set.EqOn (simpleInitialChi1 1 ceChi1Ext) ceChi1Ext (Set.uIcc (s - t) (s + t)) := by
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    rw [simpleInitialChi1_def]
    simp [not_lt.mpr (le_trans hst hy.1)]
  rw [barChi_eq_on_charDomain _ _ ht hst, hchi0 (s + t) hplus, hchi0 (s - t) hst,
    intervalIntegral.integral_congr hcongr]
  let F : ℝ → ℝ := fun y ↦ y ^ 2 / 2 - (3 / 2) * y + 2 * Real.log y
  have hF : ∀ y ∈ Set.uIcc (s - t) (s + t), HasDerivAt F (ceChi1Ext y) y := by
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    have hy0 : y ≠ 0 := by linarith [hy.1]
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) y y := by
      have hp := ((hasDerivAt_id' y).pow 2).div_const (2 : ℝ)
      exact hp.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ ↦ (3 / 2 : ℝ) * x) (3 / 2) y := by
      simpa using (hasDerivAt_id' y).const_mul (3 / 2 : ℝ)
    have h3 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) * Real.log x) (2 / y) y := by
      exact ((Real.hasDerivAt_log hy0).const_mul (2 : ℝ)).congr_deriv (by ring)
    simpa [F, ceChi1Ext] using (h1.fun_sub h2).fun_add h3
  have hcont : ContinuousOn ceChi1Ext (Set.uIcc (s - t) (s + t)) := by
    have hinv : ContinuousOn (fun y : ℝ ↦ (2 : ℝ) / y) (Set.uIcc (s - t) (s + t)) :=
      continuousOn_const.div continuousOn_id fun y hy ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hy
        linarith [hy.1]
    exact (continuousOn_id.sub continuousOn_const).add hinv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont.intervalIntegrable]
  have hlog : Real.log ((s + t) / (s - t)) = Real.log (s + t) - Real.log (s - t) :=
    Real.log_div (by linarith) (by linarith)
  dsimp only [F]
  rw [hlog]
  ring

private theorem ce_barChi_partialS {s t : ℝ} (ht : 0 ≤ t) (hst : 1 ≤ s - t) :
    fderiv ℝ (barChi (simpleInitialChi0 StringParams.examplePosZeta 1)
        (simpleInitialChi1 1 ceChi1Ext) 1) (s, t) (1, 0) =
      1 + t - 2 * t / (s ^ 2 - t ^ 2) := by
  have hdata := ce_isShockFrontInitialData
  have hplus : 1 ≤ s + t := by linarith
  have hchi0_d : ∀ x : ℝ, 1 ≤ x →
      derivWithin (simpleInitialChi0 StringParams.examplePosZeta 1) (Set.Ici 1) x = 1 := by
    intro x hx
    have hN := hdata.hN₀_eq x hx
    rw [simpleInitialN0_def] at hN
    simp only [not_lt.mpr hx, ite_false, StringParams.examplePosZeta_τ] at hN
    exact hN.symm
  rw [fderiv_barChi_one_zero hdata.hχ₀_smooth hdata.hχ₁_smooth ht hst,
    hchi0_d (s + t) hplus, hchi0_d (s - t) hst,
    simpleInitialChi1_def, simpleInitialChi1_def]
  simp only [not_lt.mpr hplus, not_lt.mpr hst, ite_false, ceChi1Ext]
  have hne1 : s + t ≠ 0 := by linarith
  have hne2 : s - t ≠ 0 := by linarith
  have hne3 : s ^ 2 - t ^ 2 ≠ 0 := by
    have hfac : s ^ 2 - t ^ 2 = (s + t) * (s - t) := by ring
    rw [hfac]
    exact mul_ne_zero hne1 hne2
  field_simp [hne1, hne2, hne3]
  ring

private theorem ce_barChi_partialT {s t : ℝ} (ht : 0 ≤ t) (hst : 1 ≤ s - t) :
    fderiv ℝ (barChi (simpleInitialChi0 StringParams.examplePosZeta 1)
        (simpleInitialChi1 1 ceChi1Ext) 1) (s, t) (0, 1) =
      s - 3 / 2 + 2 * s / (s ^ 2 - t ^ 2) := by
  have hdata := ce_isShockFrontInitialData
  have hplus : 1 ≤ s + t := by linarith
  have hchi0_d : ∀ x : ℝ, 1 ≤ x →
      derivWithin (simpleInitialChi0 StringParams.examplePosZeta 1) (Set.Ici 1) x = 1 := by
    intro x hx
    have hN := hdata.hN₀_eq x hx
    rw [simpleInitialN0_def] at hN
    simp only [not_lt.mpr hx, ite_false, StringParams.examplePosZeta_τ] at hN
    exact hN.symm
  rw [fderiv_barChi_zero_one hdata.hχ₀_smooth hdata.hχ₁_smooth ht hst,
    hchi0_d (s + t) hplus, hchi0_d (s - t) hst,
    simpleInitialChi1_def, simpleInitialChi1_def]
  simp only [not_lt.mpr hplus, not_lt.mpr hst, ite_false, ceChi1Ext]
  have hne1 : s + t ≠ 0 := by linarith
  have hne2 : s - t ≠ 0 := by linarith
  have hne3 : s ^ 2 - t ^ 2 ≠ 0 := by
    have hfac : s ^ 2 - t ^ 2 = (s + t) * (s - t) := by ring
    rw [hfac]
    exact mul_ne_zero hne1 hne2
  field_simp [hne1, hne2, hne3]
  ring

private theorem ce_barChi_bounds_and_speed {s t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hst : 1 ≤ s - t) :
    ((1 / 2 : ℝ) < fderiv ℝ (barChi (simpleInitialChi0 StringParams.examplePosZeta 1)
        (simpleInitialChi1 1 ceChi1Ext) 1) (s, t) (1, 0) ∧
      fderiv ℝ (barChi (simpleInitialChi0 StringParams.examplePosZeta 1)
        (simpleInitialChi1 1 ceChi1Ext) 1) (s, t) (1, 0) < 2) ∧
    1 < fderiv ℝ (barChi (simpleInitialChi0 StringParams.examplePosZeta 1)
        (simpleInitialChi1 1 ceChi1Ext) 1) (s, t) (0, 1) /
      (2 - fderiv ℝ (barChi (simpleInitialChi0 StringParams.examplePosZeta 1)
        (simpleInitialChi1 1 ceChi1Ext) 1) (s, t) (1, 0)) := by
  rw [ce_barChi_partialS ht0 hst, ce_barChi_partialT ht0 hst]
  have hden_ge : 1 + 2 * t ≤ s ^ 2 - t ^ 2 := by
    have hfac : s ^ 2 - t ^ 2 = (s - t) * (s + t) := by ring
    rw [hfac]
    nlinarith
  have hden_pos : 0 < s ^ 2 - t ^ 2 := by linarith
  have hlow : (1 / 2 : ℝ) < 1 + t - 2 * t / (s ^ 2 - t ^ 2) := by
    have h1 : 2 * t / (s ^ 2 - t ^ 2) ≤ 2 * t / (1 + 2 * t) := by
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simp
      · exact div_le_div_of_nonneg_left (by linarith) (by linarith) hden_ge
    have h2 : 2 * t / (1 + 2 * t) < 1 / 2 + t := by
      rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + 2 * t)]
      nlinarith
    linarith
  have hhigh : 1 + t - 2 * t / (s ^ 2 - t ^ 2) < 2 := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · norm_num
    · have hpos : 0 < 2 * t / (s ^ 2 - t ^ 2) := div_pos (by linarith) hden_pos
      linarith
  refine ⟨⟨hlow, hhigh⟩, ?_⟩
  rw [one_lt_div (sub_pos.mpr hhigh)]
  have hsum_pos : 0 < s + t := by linarith
  have hident : (s - 3 / 2 + 2 * s / (s ^ 2 - t ^ 2)) - (2 - (1 + t - 2 * t / (s ^ 2 - t ^ 2))) =
      ((s + t - 5 / 4) ^ 2 + 7 / 16) / (s + t) := by
    have hne1 : s + t ≠ 0 := hsum_pos.ne'
    have hne2 : s - t ≠ 0 := by linarith
    have hne3 : s ^ 2 - t ^ 2 ≠ 0 := hden_pos.ne'
    field_simp [hne1, hne2, hne3]
    ring
  have hpos_rhs : 0 < ((s + t - 5 / 4) ^ 2 + 7 / 16) / (s + t) :=
    div_pos (by nlinarith [sq_nonneg (s + t - 5 / 4)]) hsum_pos
  linarith

private theorem ce_σ_lt_five {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOnIco StringParams.examplePosZeta
      (simpleInitialChi0 StringParams.examplePosZeta 1)
      (simpleInitialChi1 1 ceChi1Ext)
      (simpleInitialN0 StringParams.examplePosZeta 1 ceChi1Ext) 1 T χ N σ)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : (t : WithTop ℝ) < T) :
    σ t < 5 := by
  have hT_le : T ≤ (1 : WithTop ℝ) := by
    have h := hsol.le_finalTime
    rw [StringParams.finalTime_of_ζ_pos StringParams.examplePosZeta (by norm_num),
      StringParams.blowupTime_def] at h
    norm_num [StringParams.examplePosZeta_N₁, StringParams.examplePosZeta_τ,
      StringParams.examplePosZeta_ζ] at h
    exact h
  have ht_lt1 : t < 1 := WithTop.coe_lt_coe.mp (lt_of_lt_of_le htT hT_le)
  have hdata := ce_isShockFrontInitialData
  let F := barChi (simpleInitialChi0 StringParams.examplePosZeta 1)
    (simpleInitialChi1 1 ceChi1Ext) 1
  have hF_diff : Differentiable ℝ F :=
    (contDiff_barChi hdata.hχ₀_smooth hdata.hχ₁_smooth).differentiable two_ne_zero
  let g : ℝ → ℝ := fun s ↦ 2 * s - F (s, t)
  have hg_deriv : ∀ s ∈ Set.Ici (1 + t),
      HasDerivAt g (2 - fderiv ℝ F (s, t) (1, 0)) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) * x) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    have hline : HasDerivAt (fun x : ℝ ↦ (x, t)) ((1 : ℝ), (0 : ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
    have h2 : HasDerivAt (fun x : ℝ ↦ F (x, t)) (fderiv ℝ F (s, t) (1, 0)) s := by
      simpa [Function.comp_def] using (hF_diff (s, t)).hasFDerivAt.comp_hasDerivAt s hline
    exact h1.sub h2
  have hg_mono : StrictMonoOn g (Set.Ici (1 + t)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici (1 + t))
    · exact fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [Set.mem_Ioi] at hs
      rw [(hg_deriv s hs.le).deriv]
      have hst : 1 ≤ s - t := by linarith
      have hb := (ce_barChi_bounds_and_speed ht0 ht_lt1.le hst).1.2
      linarith
  have hσ_ge : 1 + t ≤ σ t := by linarith [hsol.σ_sub_t_ge ht0 htT]
  have hg_at_σ : g (σ t) = 0 := by
    obtain ⟨T', _, htT', _, hsub⟩ := hsol.exists_restrict ht0 htT
    have hq : (σ t, t) ∈ extensibleRegion σ (Set.Icc 0 T') :=
      mem_extensibleRegion.mpr ⟨⟨ht0, htT'⟩, le_rfl⟩
    have hf : F (σ t, t) = 2 * σ t := by
      dsimp only [F]
      rw [← hsub.eqOn_barChi hq, hsub.hχ_front t ⟨ht0, htT'⟩]
      simp
    dsimp only [g]
    linarith
  have hg_five : 0 < g 5 := by
    dsimp only [g, F]
    rw [ce_barChi_eq ht0 (by linarith)]
    have hfrac_pos : 0 < (5 + t) / (5 - t) := div_pos (by linarith) (by linarith)
    have hfrac_le : (5 + t) / (5 - t) ≤ 3 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have hlog_le : Real.log ((5 + t) / (5 - t)) ≤ Real.log (3 / 2) :=
      Real.log_le_log hfrac_pos hfrac_le
    have hlog_lt : Real.log (3 / 2) < 1 / 2 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
        (by norm_num : (3 / 2 : ℝ) ≠ 1)
      linarith
    linarith
  by_contra hge
  push Not at hge
  have h5_mem : (5 : ℝ) ∈ Set.Ici (1 + t) := by rw [Set.mem_Ici]; linarith
  have hσ_mem : σ t ∈ Set.Ici (1 + t) := hσ_ge
  rcases eq_or_lt_of_le hge with heq | hlt
  · rw [heq] at hg_five
    linarith
  · have := hg_mono h5_mem hσ_mem hlt
    linarith

/-- Counterexample showing that the continuation hypothesis `T < p.finalTime` is necessary when
`ζ > 0`: there exist standing parameters with `ζ > 0`, classical shock front initial data, and a
classical shock solution on `[0, T)` with `T = p.finalTime` whose shock front has a finite limit
`σ_T = lim_{t → T⁻} σ(t)` and satisfies both the strict extensible-side tension bounds
`η < ∂_s barChi(s, T) < N₁` on `[σ_T, ∞)` and the Lax entropy speed condition at `(σ_T, T)`, yet
admits no extension to any `[0, T_bar]` with `T < T_bar`. -/
theorem continuation_criterion_counterexample :
    ∃ (p : StringParams) (χ₀ χ₁ N₀ : ℝ → ℝ) (σ₀ T σ_T : ℝ)
      (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ),
      0 < p.ζ ∧ (T : WithTop ℝ) = p.finalTime ∧
      IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀ ∧
      IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ (T : WithTop ℝ) χ N σ ∧
      Filter.Tendsto σ (𝓝[<] T) (𝓝 σ_T) ∧
      (∀ s ∈ Set.Ici σ_T,
        p.η < fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, T) (1, 0) ∧
          fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, T) (1, 0) < p.N₁) ∧
      1 < fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_T, T) (0, 1) /
        (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (σ_T, T) (1, 0)) ∧
      ¬ ∃ T_bar : ℝ, T < T_bar ∧ ∃ χ' N' : ℝ × ℝ → ℝ, ∃ σ' : ℝ → ℝ,
        IsShockSolutionOn p χ₀ χ₁ N₀ σ₀ T_bar χ' N' σ' := by
  let p := StringParams.examplePosZeta
  let χ₀ := simpleInitialChi0 p 1
  let χ₁ := simpleInitialChi1 1 ceChi1Ext
  let N₀ := simpleInitialN0 p 1 ceChi1Ext
  have hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ 1 := ce_isShockFrontInitialData
  have hζ_pos : 0 < p.ζ := by simp [p]
  have hfinal : ((1 : ℝ) : WithTop ℝ) = p.finalTime := by
    rw [p.finalTime_of_ζ_pos hζ_pos, StringParams.blowupTime_def]
    norm_num [p]
  have hfinal' : (1 : WithTop ℝ) = p.finalTime := by simpa using hfinal
  obtain ⟨T_plus, hT_pos, hT_le, χ, N, σ, hmax⟩ := maximal_shock_solution_exists hdata
  have hT_le' : T_plus ≤ (1 : WithTop ℝ) := hfinal' ▸ hT_le
  have hT_eq : T_plus = (1 : WithTop ℝ) := by
    apply le_antisymm hT_le'
    by_contra hlt
    push Not at hlt
    cases T_plus with
    | top => exact not_lt_of_ge (le_top : (1 : WithTop ℝ) ≤ ⊤) hlt
    | coe Tr =>
      have hTr_pos : 0 < Tr := WithTop.coe_pos.mp hT_pos
      have hTr_lt : Tr < 1 := WithTop.coe_lt_coe.mp hlt
      have hbdd : BddAbove (σ '' Set.Ico 0 Tr) := by
        refine ⟨5, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        exact (ce_σ_lt_five hmax.isShockSolutionOnIco ht.1 (WithTop.coe_lt_coe.mpr ht.2)).le
      have hlim := tendsto_σ_nhdsLT_sSup hmax.isShockSolutionOnIco hbdd
      set σ_Tr : ℝ := sSup (σ '' Set.Ico 0 Tr)
      have hσ_Tr_ge : 1 + Tr ≤ σ_Tr := by
        have hlin : Filter.Tendsto (fun t : ℝ ↦ 1 + t) (𝓝[<] Tr) (𝓝 (1 + Tr)) :=
          (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto_of_tendsto hlin hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hTr_pos] with t ht
        linarith [hmax.isShockSolutionOnIco.σ_sub_t_ge ht.1.le (WithTop.coe_lt_coe.mpr ht.2)]
      obtain ⟨T_bar, hT_bar_gt, χ', N', σ', hsol', _, _, _, _⟩ :=
        continuation_criterion_of_bddAbove hdata (hfinal' ▸ hlt) hmax.isShockSolutionOnIco hbdd
          (fun s hs ↦ by
            rw [Set.mem_Ici] at hs
            have hb :=
              (ce_barChi_bounds_and_speed hTr_pos.le hTr_lt.le (by linarith : 1 ≤ s - Tr)).1
            simpa [p, χ₀, χ₁] using hb)
          (by
            have hb :=
              (ce_barChi_bounds_and_speed hTr_pos.le hTr_lt.le (by linarith : 1 ≤ σ_Tr - Tr)).2
            simpa [p, χ₀, χ₁] using hb)
      have hle_max := hmax.le_of_isShockSolutionOnIco hsol'.toIco
      rw [WithTop.coe_le_coe] at hle_max
      linarith
  have hico1 : IsShockSolutionOnIco p χ₀ χ₁ N₀ 1 (1 : WithTop ℝ) χ N σ :=
    hT_eq ▸ hmax.isShockSolutionOnIco
  have hbdd1 : BddAbove (σ '' Set.Ico 0 1) := by
    refine ⟨5, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (ce_σ_lt_five hico1 ht.1 (WithTop.coe_lt_coe.mpr ht.2)).le
  set σ_T : ℝ := sSup (σ '' Set.Ico 0 1)
  have hlim1 : Filter.Tendsto σ (𝓝[<] (1 : ℝ)) (𝓝 σ_T) := tendsto_σ_nhdsLT_sSup hico1 hbdd1
  have hσ_T_ge : (2 : ℝ) ≤ σ_T := by
    have hlin : Filter.Tendsto (fun t : ℝ ↦ 1 + t) (𝓝[<] (1 : ℝ)) (𝓝 (1 + 1)) :=
      (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hle := le_of_tendsto_of_tendsto hlin hlim1 (by
      filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      linarith [hico1.σ_sub_t_ge ht.1.le (WithTop.coe_lt_coe.mpr ht.2)])
    linarith
  refine ⟨p, χ₀, χ₁, N₀, 1, 1, σ_T, χ, N, σ, hζ_pos, hfinal, hdata, hico1, hlim1,
    fun s hs ↦ by
      rw [Set.mem_Ici] at hs
      have hb := (ce_barChi_bounds_and_speed zero_le_one le_rfl (by linarith : 1 ≤ s - 1)).1
      simpa [p, χ₀, χ₁] using hb,
    by
      have hb := (ce_barChi_bounds_and_speed zero_le_one le_rfl (by linarith : 1 ≤ σ_T - 1)).2
      simpa [p, χ₀, χ₁] using hb,
    ?_⟩
  rintro ⟨T_bar, hT_bar_gt, χ', N', σ', hsol'⟩
  have hle := hsol'.le_finalTime
  rw [← hfinal, WithTop.coe_le_coe] at hle
  linarith

/-! ### 3. `L^∞` Instability of Piecewise-Constant Stretched Motions (Section 4.2) -/

private noncomputable def bumpProfile (R : ℝ) (hR : 0 < R) :
    ContDiffBump ((5 / 2 : ℝ) * R) where
  rIn := R / 2
  rOut := (3 / 2 : ℝ) * R
  rIn_pos := half_pos hR
  rIn_lt_rOut := by linarith

private theorem bumpProfile_eq_one {R s : ℝ} (hR : 0 < R) (hs : s ∈ Set.Icc (2 * R) (3 * R)) :
    bumpProfile R hR s = 1 := by
  apply (bumpProfile R hR).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  change -(R / 2) ≤ s - (5 / 2) * R ∧ s - (5 / 2) * R ≤ R / 2
  constructor <;> linarith [hs.1, hs.2]

private theorem bumpProfile_eq_zero_of_le {R s : ℝ} (hR : 0 < R) (hs : s ≤ R) :
    bumpProfile R hR s = 0 := by
  apply (bumpProfile R hR).zero_of_le_dist
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  change (3 / 2 : ℝ) * R ≤ -(s - (5 / 2 : ℝ) * R)
  linarith

private theorem bumpProfile_eq_zero_of_ge {R s : ℝ} (hR : 0 < R) (hs : 4 * R ≤ s) :
    bumpProfile R hR s = 0 := by
  apply (bumpProfile R hR).zero_of_le_dist
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  change (3 / 2 : ℝ) * R ≤ s - (5 / 2 : ℝ) * R
  linarith

private theorem bumpProfile_integral_le {σ₀ R x : ℝ} (hR : 0 < R) (hσR : σ₀ ≤ R) (hRx : R ≤ x) :
    ∫ u in σ₀..x, bumpProfile R hR u ≤ x - R := by
  let b := bumpProfile R hR
  have hcont : Continuous (fun u : ℝ ↦ b u) := b.continuous
  have hsplit : ∫ u in σ₀..x, b u = (∫ u in σ₀..R, b u) + ∫ u in R..x, b u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable σ₀ R) (hcont.intervalIntegrable R x)).symm
  have hzero : ∫ u in σ₀..R, b u = 0 := by
    have hcongr : Set.EqOn (fun u : ℝ ↦ b u) (fun _ ↦ 0) (Set.uIcc σ₀ R) := by
      intro u hu
      rw [Set.uIcc_of_le hσR] at hu
      exact bumpProfile_eq_zero_of_le hR hu.2
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have hle : ∫ u in R..x, b u ≤ ∫ _ in R..x, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hRx (hcont.intervalIntegrable R x)
      intervalIntegrable_const fun u _ ↦ b.le_one
  rw [hsplit, hzero, zero_add]
  simpa [intervalIntegral.integral_const, smul_eq_mul] using hle

private theorem partialS_extensibleRegion_ico_eq_barChi {p : StringParams} {χ₀ χ₁ N₀ : ℝ → ℝ}
    {σ₀ : ℝ} {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ}
    (hsol : IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ)
    {s t : ℝ} (ht0 : 0 ≤ t) (htT : (t : WithTop ℝ) < T) (hs : σ t ≤ s) :
    partialS (extensibleRegion σ {τ : ℝ | 0 ≤ τ ∧ (τ : WithTop ℝ) < T}) χ (s, t) =
      fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) := by
  obtain ⟨T', ht_lt, hT'_pos, hT'_lt⟩ : ∃ T' : ℝ, t < T' ∧ 0 < T' ∧ (T' : WithTop ℝ) < T := by
    cases T with
    | top => exact ⟨t + 1, by linarith, by linarith, WithTop.coe_lt_top _⟩
    | coe Tr =>
      have hlt : t < Tr := WithTop.coe_lt_coe.mp htT
      exact ⟨(t + Tr) / 2, by linarith, by linarith, WithTop.coe_lt_coe.mpr (by linarith)⟩
  let E_ico := extensibleRegion σ {τ : ℝ | 0 ≤ τ ∧ (τ : WithTop ℝ) < T}
  let E' := extensibleRegion σ (Set.Icc 0 T')
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Iio T'
  have hU_nhds : U ∈ 𝓝 (s, t) := (isOpen_univ.prod isOpen_Iio).mem_nhds ⟨trivial, ht_lt⟩
  have hloc : E_ico ∩ U = E' ∩ U := by
    ext ⟨x, τ⟩
    simp only [Set.mem_inter_iff, mem_extensibleRegion, Set.mem_ofPred_eq,
      Set.mem_prod, Set.mem_univ, Set.mem_Iio, true_and, U, E_ico, E']
    constructor
    · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩
      exact ⟨⟨⟨h1, h4.le⟩, h3⟩, h4⟩
    · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩
      exact ⟨⟨⟨h1, lt_trans (WithTop.coe_lt_coe.mpr h4) hT'_lt⟩, h3⟩, h4⟩
  have hS_eq : partialS E_ico χ (s, t) = partialS E' χ (s, t) := by
    rw [partialS_def, partialS_def, ← fderivWithin_inter hU_nhds, hloc,
      fderivWithin_inter hU_nhds]
  rw [hS_eq]
  exact hsol.partialS_eq_barChi hT'_pos hT'_lt ⟨ht0, ht_lt.le⟩ hs

/-- `L^∞` instability of piecewise-constant stretched motions when `ζ > 0`: for any `p` with
`ζ > 0`, any `(σ₀, σ₁) ∈ (0, ∞) × (1, ∞)`, any `ε ∈ (0, N₁ - τ)`, and any sufficiently large `R`,
there exists classical shock front initial data `(χ₀, χ₁, N₀)` within `L^∞` distance `≤ ε` of the
piecewise-constant stretched data whose maximal classical shock solution exists only up to
`T_+ = (N₁ - (τ + ε)) / ζ < T(ζ)` and satisfies `∂_s χ(s, t) = ζ t + τ + ε` on
`[2 R + t, 3 R - t]` for all `t ∈ [0, T_+)`, launching a second inextensible segment before
`T(ζ)`. -/
theorem linfty_instability_second_inextensible_segment (p : StringParams) (hζ : 0 < p.ζ)
    {σ₀ σ₁ ε R : ℝ} (hσ₀ : 0 < σ₀) (hσ₁ : 1 < σ₁) (hε_pos : 0 < ε) (hε_lt : ε < p.N₁ - p.τ)
    (hR : max σ₀ (max (2 * ((p.N₁ - (p.τ + ε)) / p.ζ) + 1)
      (σ₀ + σ₁ * (p.N₁ - p.τ) * ((p.N₁ - (p.τ + ε)) / p.ζ) / ε + 1)) < R) :
    ∃ χ₀ χ₁ N₀ : ℝ → ℝ,
      IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀ ∧
      (∀ s ∈ Set.Ici σ₀, p.τ ≤ derivWithin χ₀ (Set.Ici σ₀) s ∧
        derivWithin χ₀ (Set.Ici σ₀) s ≤ p.τ + ε) ∧
      (∀ s ∈ Set.Icc σ₀ R ∪ Set.Ici (4 * R), derivWithin χ₀ (Set.Ici σ₀) s = p.τ) ∧
      (∀ s ∈ Set.Icc (2 * R) (3 * R), derivWithin χ₀ (Set.Ici σ₀) s = p.τ + ε) ∧
      (∀ s ∈ Set.Ici σ₀, χ₁ s = p.ζ * (s - σ₀) + σ₁ * (p.N₁ - p.τ)) ∧
      (sSup ((fun s ↦ |derivWithin χ₀ (Set.Ici σ₀) s - p.τ|) '' Set.Ici σ₀) +
        sSup ((fun s ↦ |χ₁ s - (p.ζ * (s - σ₀) + σ₁ * (p.N₁ - p.τ))|) '' Set.Ici σ₀) ≤ ε) ∧
      ∃ (T_plus : WithTop ℝ) (χ N : ℝ × ℝ → ℝ) (σ : ℝ → ℝ),
        IsMaximalShockSolution p χ₀ χ₁ N₀ σ₀ T_plus χ N σ ∧
        T_plus = (((p.N₁ - (p.τ + ε)) / p.ζ : ℝ) : WithTop ℝ) ∧
        T_plus < p.finalTime ∧
        ∀ t ∈ Set.Ico 0 ((p.N₁ - (p.τ + ε)) / p.ζ),
          ∀ s ∈ Set.Icc (2 * R + t) (3 * R - t),
            (s, t) ∈ extensibleRegion σ {τ : ℝ | 0 ≤ τ ∧ (τ : WithTop ℝ) < T_plus} ∧
            partialS (extensibleRegion σ {τ : ℝ | 0 ≤ τ ∧ (τ : WithTop ℝ) < T_plus}) χ (s, t) =
              p.ζ * t + p.τ + ε := by
  set T_new : ℝ := (p.N₁ - (p.τ + ε)) / p.ζ
  have hT_new_pos : 0 < T_new := div_pos (by linarith) hζ
  have hT_new_lt_blowup : T_new < p.blowupTime := by
    rw [StringParams.blowupTime_def]
    exact div_lt_div_of_pos_right (by linarith) hζ
  have hT_new_lt_final : (T_new : WithTop ℝ) < p.finalTime :=
    (p.lt_finalTime_iff_of_ζ_pos hζ T_new).mpr hT_new_lt_blowup
  have hσ₀_lt_R : σ₀ < R := lt_of_le_of_lt (le_max_left _ _) hR
  have hR_pos : 0 < R := lt_trans hσ₀ hσ₀_lt_R
  have hR_gt_2T : 2 * T_new + 1 < R :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hR
  have hR_gt_front : σ₀ + σ₁ * (p.N₁ - p.τ) * T_new / ε + 1 < R :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hR
  let b := bumpProfile R hR_pos
  let g : ℝ → ℝ := fun s ↦ p.τ + ε * b s
  let χ₀_ext : ℝ → ℝ := fun s ↦ p.N₁ * σ₀ + ∫ u in σ₀..s, g u
  let χ₀ : ℝ → ℝ := fun s ↦ if s ≤ σ₀ then p.N₁ * s else χ₀_ext s
  let χ₁_ext : ℝ → ℝ := fun s ↦ p.ζ * (s - σ₀) + σ₁ * (p.N₁ - p.τ)
  let χ₁ : ℝ → ℝ := simpleInitialChi1 σ₀ χ₁_ext
  let N₀ : ℝ → ℝ := fun s ↦ if s < σ₀ then p.τ + σ₁ ^ 2 * (p.N₁ - p.τ) else g s
  have hg_c1 : ContDiff ℝ 1 g := contDiff_const.add (contDiff_const.mul (b.contDiff (n := 1)))
  have hg_cont : Continuous g := hg_c1.continuous
  have hg_bounds : ∀ s : ℝ, p.τ ≤ g s ∧ g s ≤ p.τ + ε := fun s ↦ by
    dsimp only [g]
    exact ⟨by nlinarith [b.nonneg (x := s)], by nlinarith [b.le_one (x := s)]⟩
  have hg_at_σ₀ : g σ₀ = p.τ := by
    dsimp only [g]
    rw [bumpProfile_eq_zero_of_le hR_pos hσ₀_lt_R.le]
    ring
  have hχ₀_ext_hasDeriv : ∀ s : ℝ, HasDerivAt χ₀_ext (g s) s := fun s ↦ by
    have h := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable σ₀ s)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
    simpa [χ₀_ext] using h.const_add (p.N₁ * σ₀)
  have hχ₀_ext_c2 : ContDiff ℝ 2 χ₀_ext := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun s ↦ (hχ₀_ext_hasDeriv s).differentiableAt, by simp, ?_⟩
    have hdeq : deriv χ₀_ext = g := funext fun s ↦ (hχ₀_ext_hasDeriv s).deriv
    rw [hdeq]
    exact hg_c1
  have hχ₀_eq_ext : Set.EqOn χ₀ χ₀_ext (Set.Ici σ₀) := by
    intro s hs
    dsimp only [χ₀]
    split_ifs with hle
    · have : s = σ₀ := le_antisymm hle hs
      subst this
      simp [χ₀_ext]
    · rfl
  have hχ₀_deriv : ∀ s ∈ Set.Ici σ₀, derivWithin χ₀ (Set.Ici σ₀) s = g s := fun s hs ↦ by
    rw [derivWithin_congr hχ₀_eq_ext (hχ₀_eq_ext hs)]
    exact (hχ₀_ext_hasDeriv s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici σ₀ s hs)
  have hχ₁_eq_ext : Set.EqOn χ₁ χ₁_ext (Set.Ici σ₀) := fun s hs ↦ by
    dsimp only [χ₁]
    rw [simpleInitialChi1_def]
    simp [not_lt.mpr hs]
  have hN₀_eq_g : Set.EqOn N₀ g (Set.Ici σ₀) := fun s hs ↦ by
    dsimp only [N₀]
    simp [not_lt.mpr hs]
  have hspeed0 : initialShockSpeed p χ₀ χ₁ σ₀ = σ₁ := by
    rw [initialShockSpeed_def, hχ₀_deriv σ₀ Set.self_mem_Ici, hg_at_σ₀,
      hχ₁_eq_ext Set.self_mem_Ici]
    dsimp only [χ₁_ext]
    have hne : p.N₁ - p.τ ≠ 0 := (sub_pos.mpr p.hτ_lt_N₁).ne'
    field_simp [hne]
    ring
  have hdata : IsShockFrontInitialData p χ₀ χ₁ N₀ σ₀ := by
    refine
      { hσ₀_pos := hσ₀
        hχ₀_cont := by
          have hcont_all : Continuous χ₀ := by
            refine Continuous.if_le (continuous_const.mul continuous_id) hχ₀_ext_c2.continuous
              continuous_id continuous_const fun s hs ↦ ?_
            simp [χ₀_ext, hs]
          exact hcont_all.continuousOn
        hχ₀_smooth := hχ₀_ext_c2.contDiffOn.congr hχ₀_eq_ext
        hχ₁_smooth := ((contDiff_const.mul (contDiff_id.sub contDiff_const)).add
          contDiff_const).contDiffOn.congr hχ₁_eq_ext
        hN₀_smooth := hg_c1.contDiffOn.congr hN₀_eq_g
        hN₀_eq := fun s hs ↦ by rw [hN₀_eq_g hs, hχ₀_deriv s hs]
        hN₀_bounds := fun s hs ↦ by
          rw [hN₀_eq_g hs]
          exact ⟨lt_of_lt_of_le p.hη_lt_τ (hg_bounds s).1,
            lt_of_le_of_lt (hg_bounds s).2 (by linarith)⟩
        hχ₀'_lim := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop (4 * R)] with s hs
          have hs_ge : σ₀ ≤ s := by linarith
          rw [hχ₀_deriv s hs_ge]
          dsimp only [g]
          rw [bumpProfile_eq_zero_of_ge hR_pos hs]
          ring
        hχ₁'_lim := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop σ₀] with s hs
          rw [derivWithin_congr hχ₁_eq_ext (hχ₁_eq_ext hs)]
          have hd : HasDerivAt χ₁_ext p.ζ s := by
            simpa [χ₁_ext] using (((hasDerivAt_id s).sub_const σ₀).const_mul p.ζ).add_const
              (σ₁ * (p.N₁ - p.τ))
          exact (hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici σ₀ s hs)).symm
        hχ₀_at_σ₀ := by simp [χ₀]
        hσ₁_gt_one := by rwa [hspeed0]
        hχ₀_inext := fun s hs ↦ by simp [χ₀, hs.2]
        hχ₁_inext := fun s hs ↦ by simp [χ₁, simpleInitialChi1_def, hs.2]
        hN₀_inext := fun s hs ↦ by
          rw [hspeed0, hN₀_eq_g Set.self_mem_Ici, hg_at_σ₀]
          simp [N₀, hs.2] }
  have hpS_formula : ∀ {s t : ℝ}, 0 ≤ t → σ₀ ≤ s - t →
      fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) = (1 / 2 : ℝ) * (g (s + t) + g (s - t)) + p.ζ * t :=
    fun {s t} ht hst ↦ by
      have hplus : σ₀ ≤ s + t := by linarith
      rw [fderiv_barChi_one_zero hdata.hχ₀_smooth hdata.hχ₁_smooth ht hst,
        hχ₀_deriv (s + t) hplus, hχ₀_deriv (s - t) hst,
        hχ₁_eq_ext hplus, hχ₁_eq_ext hst]
      dsimp only [χ₁_ext]
      ring
  have hpT_formula : ∀ {s t : ℝ}, 0 ≤ t → σ₀ ≤ s - t →
      fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) =
        (1 / 2 : ℝ) * (g (s + t) - g (s - t)) + p.ζ * (s - σ₀) + σ₁ * (p.N₁ - p.τ) :=
    fun {s t} ht hst ↦ by
      have hplus : σ₀ ≤ s + t := by linarith
      rw [fderiv_barChi_zero_one hdata.hχ₀_smooth hdata.hχ₁_smooth ht hst,
        hχ₀_deriv (s + t) hplus, hχ₀_deriv (s - t) hst,
        hχ₁_eq_ext hplus, hχ₁_eq_ext hst]
      dsimp only [χ₁_ext]
      ring
  have hbar_bounds_speed : ∀ {s t : ℝ}, 0 ≤ t → t < T_new → σ₀ ≤ s - t →
      (p.η < fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) ∧
        fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0) < p.N₁) ∧
      1 < fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (0, 1) /
        (p.N₁ - fderiv ℝ (barChi χ₀ χ₁ σ₀) (s, t) (1, 0)) := by
    intro s t ht0 ht_lt hst
    rw [hpS_formula ht0 hst, hpT_formula ht0 hst]
    have hζt : p.ζ * t < p.N₁ - (p.τ + ε) := by
      have := (lt_div_iff₀ hζ).mp ht_lt
      linarith
    have hlow : p.η < (1 / 2 : ℝ) * (g (s + t) + g (s - t)) + p.ζ * t := by
      have : 0 ≤ p.ζ * t := mul_nonneg hζ.le ht0
      linarith [p.hη_lt_τ, (hg_bounds (s + t)).1, (hg_bounds (s - t)).1]
    have hhigh : (1 / 2 : ℝ) * (g (s + t) + g (s - t)) + p.ζ * t < p.N₁ := by
      linarith [(hg_bounds (s + t)).2, (hg_bounds (s - t)).2]
    refine ⟨⟨hlow, hhigh⟩, ?_⟩
    rw [one_lt_div (sub_pos.mpr hhigh)]
    have hpos1 : 0 ≤ p.ζ * (s + t - σ₀) := mul_nonneg hζ.le (by linarith)
    have hpos2 : p.N₁ - p.τ < σ₁ * (p.N₁ - p.τ) := by
      nlinarith [p.hτ_lt_N₁]
    linarith [(hg_bounds (s + t)).1]
  have hbar_exact : ∀ {s t : ℝ}, 0 ≤ t → σ₀ ≤ s - t →
      p.N₁ * s - barChi χ₀ χ₁ σ₀ (s, t) =
        (p.N₁ - (p.ζ * t + p.τ)) * (s - σ₀) - σ₁ * (p.N₁ - p.τ) * t -
          (ε / 2) * ((∫ u in σ₀..(s + t), b u) + ∫ u in σ₀..(s - t), b u) := by
    intro s t ht0 hst
    have hplus : σ₀ ≤ s + t := by linarith
    have hχ₀_split : ∀ x : ℝ, σ₀ ≤ x →
        χ₀ x = p.N₁ * σ₀ + p.τ * (x - σ₀) + ε * ∫ u in σ₀..x, b u := by
      intro x hx
      rw [hχ₀_eq_ext hx]
      dsimp only [χ₀_ext, g]
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((b.continuous.intervalIntegrable σ₀ x).const_mul ε),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hcongr : Set.EqOn χ₁ χ₁_ext (Set.uIcc (s - t) (s + t)) := by
      intro y hy
      rw [Set.uIcc_of_le (by linarith)] at hy
      exact hχ₁_eq_ext (le_trans hst hy.1)
    have hint1 : ∫ y in (s - t)..(s + t), χ₁_ext y =
        2 * t * (p.ζ * (s - σ₀) + σ₁ * (p.N₁ - p.τ)) := by
      let F : ℝ → ℝ := fun y ↦ (p.ζ / 2) * (y - σ₀) ^ 2 + σ₁ * (p.N₁ - p.τ) * y
      have hF : ∀ y ∈ Set.uIcc (s - t) (s + t), HasDerivAt F (χ₁_ext y) y := by
        intro y _
        have h1 : HasDerivAt (fun r : ℝ ↦ (p.ζ / 2) * (r - σ₀) ^ 2) (p.ζ * (y - σ₀)) y := by
          have hp := (((hasDerivAt_id' y).sub_const σ₀).pow 2).const_mul (p.ζ / 2)
          exact hp.congr_deriv (by ring)
        have h2 : HasDerivAt (fun r : ℝ ↦ σ₁ * (p.N₁ - p.τ) * r) (σ₁ * (p.N₁ - p.τ)) y := by
          simpa using (hasDerivAt_id' y).const_mul (σ₁ * (p.N₁ - p.τ))
        exact (h1.fun_add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hc : Continuous χ₁_ext :=
        (continuous_const.mul (continuous_id.sub continuous_const)).add continuous_const
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hc.intervalIntegrable _ _)]
      dsimp only [F]
      ring
    rw [barChi_eq_on_charDomain χ₀ χ₁ ht0 hst, hχ₀_split (s + t) hplus, hχ₀_split (s - t) hst,
      intervalIntegral.integral_congr hcongr, hint1]
    ring
  have hσ_lt_front : ∀ {T : WithTop ℝ} {χ N : ℝ × ℝ → ℝ} {σ : ℝ → ℝ},
      IsShockSolutionOnIco p χ₀ χ₁ N₀ σ₀ T χ N σ →
      ∀ {t : ℝ}, 0 ≤ t → (t : WithTop ℝ) < T → t < T_new → σ t < 2 * R + t := by
    intro T χ N σ hsol t ht0 htT ht_lt
    let F := barChi χ₀ χ₁ σ₀
    have hF_diff : Differentiable ℝ F :=
      (contDiff_barChi hdata.hχ₀_smooth hdata.hχ₁_smooth).differentiable two_ne_zero
    let hfun : ℝ → ℝ := fun s ↦ p.N₁ * s - F (s, t)
    have hh_deriv : ∀ s ∈ Set.Ici (σ₀ + t),
        HasDerivAt hfun (p.N₁ - fderiv ℝ F (s, t) (1, 0)) s := by
      intro s _
      have h1 : HasDerivAt (fun x : ℝ ↦ p.N₁ * x) p.N₁ s := by
        simpa using (hasDerivAt_id s).const_mul p.N₁
      have hline : HasDerivAt (fun x : ℝ ↦ (x, t)) ((1 : ℝ), (0 : ℝ)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
      have h2 : HasDerivAt (fun x : ℝ ↦ F (x, t)) (fderiv ℝ F (s, t) (1, 0)) s := by
        simpa [Function.comp_def] using (hF_diff (s, t)).hasFDerivAt.comp_hasDerivAt s hline
      exact h1.sub h2
    have hh_mono : StrictMonoOn hfun (Set.Ici (σ₀ + t)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici (σ₀ + t))
      · exact fun s hs ↦ (hh_deriv s hs).continuousAt.continuousWithinAt
      · intro s hs
        rw [interior_Ici] at hs
        rw [Set.mem_Ioi] at hs
        rw [(hh_deriv s hs.le).deriv]
        have hst : σ₀ ≤ s - t := by linarith
        have hb := (hbar_bounds_speed ht0 ht_lt hst).1.2
        linarith
    have hσ_ge : σ₀ + t ≤ σ t := by linarith [hsol.σ_sub_t_ge ht0 htT]
    have hh_at_σ : hfun (σ t) = 0 := by
      obtain ⟨T', _, htT', _, hsub⟩ := hsol.exists_restrict ht0 htT
      have hq : (σ t, t) ∈ extensibleRegion σ (Set.Icc 0 T') :=
        mem_extensibleRegion.mpr ⟨⟨ht0, htT'⟩, le_rfl⟩
      have hf : F (σ t, t) = p.N₁ * σ t := by
        dsimp only [F]
        rw [← hsub.eqOn_barChi hq, hsub.hχ_front t ⟨ht0, htT'⟩]
      dsimp only [hfun]
      linarith
    have hh_pos : 0 < hfun (2 * R + t) := by
      dsimp only [hfun, F]
      rw [hbar_exact ht0 (by linarith)]
      have hi1 : ∫ u in σ₀..(2 * R + t + t), b u ≤ 2 * R + t + t - R :=
        bumpProfile_integral_le hR_pos hσ₀_lt_R.le (by linarith)
      have hi2 : ∫ u in σ₀..(2 * R + t - t), b u ≤ 2 * R + t - t - R :=
        bumpProfile_integral_le hR_pos hσ₀_lt_R.le (by linarith)
      have hcoeff : ε < p.N₁ - (p.ζ * t + p.τ) := by
        have := (lt_div_iff₀ hζ).mp ht_lt
        linarith
      have hprod : ε * (2 * R + t - σ₀) < (p.N₁ - (p.ζ * t + p.τ)) * (2 * R + t - σ₀) :=
        mul_lt_mul_of_pos_right hcoeff (by linarith)
      have hterm2 : σ₁ * (p.N₁ - p.τ) * t ≤ σ₁ * (p.N₁ - p.τ) * T_new :=
        mul_le_mul_of_nonneg_left ht_lt.le (by nlinarith [p.hτ_lt_N₁])
      have hR_mul : σ₁ * (p.N₁ - p.τ) * T_new < ε * (R - σ₀) := by
        have h1 : σ₁ * (p.N₁ - p.τ) * T_new / ε < R - σ₀ := by linarith
        have := (div_lt_iff₀ hε_pos).mp h1
        linarith
      nlinarith
    by_contra hge
    push Not at hge
    have h2R_mem : 2 * R + t ∈ Set.Ici (σ₀ + t) := by rw [Set.mem_Ici]; linarith
    rcases eq_or_lt_of_le hge with heq | hlt
    · rw [heq] at hh_pos
      linarith
    · have := hh_mono h2R_mem hσ_ge hlt
      linarith
  obtain ⟨T_plus, hT_pos, _, χ, N, σ, hmax⟩ := maximal_shock_solution_exists hdata
  have hT_ge : (T_new : WithTop ℝ) ≤ T_plus := by
    by_contra hlt
    push Not at hlt
    cases T_plus with
    | top => exact not_lt_of_ge (le_top : (T_new : WithTop ℝ) ≤ ⊤) hlt
    | coe Tr =>
      have hTr_pos : 0 < Tr := WithTop.coe_pos.mp hT_pos
      have hTr_lt : Tr < T_new := WithTop.coe_lt_coe.mp hlt
      have hbdd : BddAbove (σ '' Set.Ico 0 Tr) := by
        refine ⟨2 * R + T_new, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        have hlt_f := hσ_lt_front hmax.isShockSolutionOnIco ht.1 (WithTop.coe_lt_coe.mpr ht.2)
          (lt_trans ht.2 hTr_lt)
        linarith [ht.2]
      have hlim := tendsto_σ_nhdsLT_sSup hmax.isShockSolutionOnIco hbdd
      set σ_Tr : ℝ := sSup (σ '' Set.Ico 0 Tr)
      have hσ_Tr_ge : σ₀ + Tr ≤ σ_Tr := by
        have hlin : Filter.Tendsto (fun t : ℝ ↦ σ₀ + t) (𝓝[<] Tr) (𝓝 (σ₀ + Tr)) :=
          (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto_of_tendsto hlin hlim ?_
        filter_upwards [Ioo_mem_nhdsLT hTr_pos] with t ht
        linarith [hmax.isShockSolutionOnIco.σ_sub_t_ge ht.1.le (WithTop.coe_lt_coe.mpr ht.2)]
      obtain ⟨T_bar, hT_bar_gt, χ', N', σ', hsol', _, _, _, _⟩ :=
        continuation_criterion_of_bddAbove hdata
          (lt_trans hlt hT_new_lt_final) hmax.isShockSolutionOnIco hbdd
          (fun s hs ↦ (hbar_bounds_speed hTr_pos.le hTr_lt
            (by rw [Set.mem_Ici] at hs; linarith)).1)
          (hbar_bounds_speed hTr_pos.le hTr_lt (by linarith)).2
      have hle_max := hmax.le_of_isShockSolutionOnIco hsol'.toIco
      rw [WithTop.coe_le_coe] at hle_max
      linarith
  have hT_le : T_plus ≤ (T_new : WithTop ℝ) := by
    by_contra hgt
    push Not at hgt
    have hsol_new := hmax.isShockSolutionOnIco.on_Icc hT_new_pos hgt
    have hσ_new_le : σ T_new ≤ 2 * R + T_new := by
      have hnhds : 𝓝[<] T_new ≤ 𝓝[Set.Icc 0 T_new] T_new :=
        nhdsWithin_le_of_mem (Filter.mem_of_superset (Ioo_mem_nhdsLT hT_new_pos)
          fun t ht ↦ ⟨ht.1.le, ht.2.le⟩)
      have hlim_σ : Filter.Tendsto σ (𝓝[<] T_new) (𝓝 (σ T_new)) :=
        (hsol_new.hσ_smooth.continuousOn.continuousWithinAt
          ⟨hT_new_pos.le, le_rfl⟩).tendsto.mono_left hnhds
      have hlim_r : Filter.Tendsto (fun t : ℝ ↦ 2 * R + t) (𝓝[<] T_new) (𝓝 (2 * R + T_new)) :=
        (continuous_const.add continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto hlim_σ hlim_r ?_
      filter_upwards [Ioo_mem_nhdsLT hT_new_pos] with t ht
      exact (hσ_lt_front hmax.isShockSolutionOnIco ht.1.le
        (lt_trans (WithTop.coe_lt_coe.mpr ht.2) hgt) ht.2).le
    have hq : (2 * R + T_new, T_new) ∈ extensibleRegion σ (Set.Icc 0 T_new) :=
      mem_extensibleRegion.mpr ⟨⟨hT_new_pos.le, le_rfl⟩, hσ_new_le⟩
    have hlt_N₁ : fderiv ℝ (barChi χ₀ χ₁ σ₀) (2 * R + T_new, T_new) (1, 0) < p.N₁ := by
      rw [← hsol_new.partialS_eq_barChi hq, ← hsol_new.hN_eq (2 * R + T_new, T_new) hq]
      exact (hsol_new.hN_bounds (2 * R + T_new, T_new) hq).2
    have heq_N₁ : fderiv ℝ (barChi χ₀ χ₁ σ₀) (2 * R + T_new, T_new) (1, 0) = p.N₁ := by
      rw [hpS_formula hT_new_pos.le (by linarith)]
      have hg1 : g (2 * R + T_new + T_new) = p.τ + ε := by
        dsimp only [g]
        rw [bumpProfile_eq_one hR_pos ⟨by linarith, by linarith⟩, mul_one]
      have hg2 : g (2 * R + T_new - T_new) = p.τ + ε := by
        dsimp only [g]
        rw [bumpProfile_eq_one hR_pos ⟨by linarith, by linarith⟩, mul_one]
      rw [hg1, hg2]
      have hζT : p.ζ * T_new = p.N₁ - (p.τ + ε) := mul_div_cancel₀ _ hζ.ne'
      linarith
    linarith
  have hT_eq : T_plus = (T_new : WithTop ℝ) := le_antisymm hT_le hT_ge
  refine ⟨χ₀, χ₁, N₀, hdata, ?_, ?_, ?_, ?_, ?_, T_plus, χ, N, σ, hmax, hT_eq,
    hT_eq ▸ hT_new_lt_final, ?_⟩
  · intro s hs
    rw [hχ₀_deriv s hs]
    exact hg_bounds s
  · intro s hs
    rcases hs with hs1 | hs2
    · rw [hχ₀_deriv s hs1.1]
      dsimp only [g]
      rw [bumpProfile_eq_zero_of_le hR_pos hs1.2]
      ring
    · rw [Set.mem_Ici] at hs2
      rw [hχ₀_deriv s (Set.mem_Ici.mpr (by linarith))]
      dsimp only [g]
      rw [bumpProfile_eq_zero_of_ge hR_pos hs2]
      ring
  · intro s hs
    rw [hχ₀_deriv s (Set.mem_Ici.mpr (by linarith [hs.1]))]
    dsimp only [g]
    rw [bumpProfile_eq_one hR_pos hs, mul_one]
  · intro s hs
    exact hχ₁_eq_ext hs
  · have hsup1 : sSup ((fun s ↦ |derivWithin χ₀ (Set.Ici σ₀) s - p.τ|) '' Set.Ici σ₀) ≤ ε := by
      refine csSup_le ⟨|derivWithin χ₀ (Set.Ici σ₀) σ₀ - p.τ|, σ₀, Set.self_mem_Ici, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      dsimp only
      rw [hχ₀_deriv s hs, abs_le]
      exact ⟨by linarith [(hg_bounds s).1], by linarith [(hg_bounds s).2]⟩
    have hsup2 : sSup ((fun s ↦ |χ₁ s - (p.ζ * (s - σ₀) + σ₁ * (p.N₁ - p.τ))|) ''
        Set.Ici σ₀) ≤ 0 := by
      refine csSup_le ⟨|χ₁ σ₀ - (p.ζ * (σ₀ - σ₀) + σ₁ * (p.N₁ - p.τ))|, σ₀,
        Set.self_mem_Ici, rfl⟩ ?_
      rintro _ ⟨s, hs, rfl⟩
      dsimp only
      rw [hχ₁_eq_ext hs]
      simp [χ₁_ext]
    linarith
  · intro t ht s hs
    have htT : (t : WithTop ℝ) < T_plus := hT_eq ▸ WithTop.coe_lt_coe.mpr ht.2
    have hσ_lt : σ t < 2 * R + t := hσ_lt_front hmax.isShockSolutionOnIco ht.1 htT ht.2
    have hmem : (s, t) ∈ extensibleRegion σ {τ : ℝ | 0 ≤ τ ∧ (τ : WithTop ℝ) < T_plus} := by
      rw [mem_extensibleRegion]
      exact ⟨⟨ht.1, htT⟩, le_trans hσ_lt.le hs.1⟩
    refine ⟨hmem, ?_⟩
    rw [partialS_extensibleRegion_ico_eq_barChi hmax.isShockSolutionOnIco ht.1 htT
      (le_trans hσ_lt.le hs.1), hpS_formula ht.1 (by linarith [hs.1])]
    have hg1 : g (s + t) = p.τ + ε := by
      dsimp only [g]
      rw [bumpProfile_eq_one hR_pos ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩, mul_one]
    have hg2 : g (s - t) = p.τ + ε := by
      dsimp only [g]
      rw [bumpProfile_eq_one hR_pos ⟨by linarith [hs.1], by linarith [hs.2, ht.1]⟩, mul_one]
    rw [hg1, hg2]
    ring

end

end Papers.arxiv_2102_07600
