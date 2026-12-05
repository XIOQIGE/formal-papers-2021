module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2101_05532.PoincareCharts
public import Papers.arxiv_2101_05532.Qualitative

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Subcritical Bregman / Horn--Jackson Lyapunov Function and Analytic Helpers

Analytic inverse-reparametrization tools, scalar relative-entropy divergence `klDiv`, and the
three-species Horn--Jackson Lyapunov function `ReactionRates.subcriticalLyapunov` with its exact
dissipation inequality along first-quadrant trajectories for $k_0 < k_2 e_T$.

## Main declarations

* `Papers.arxiv_2101_05532.klDiv`, `klDiv_nonneg`, `klDiv_eq_zero_iff`.
* `Papers.arxiv_2101_05532.ReactionRates.subcriticalLyapunov`,
  `hasDerivAt_subcriticalLyapunov`, `subcriticalLyapunov_deriv_le`.

## Source correspondence

* `openMM1.tex` §6, Proposition `` (lines 719--721) and Appendix B proof
  (lines 1023--1025): Bregman-Lyapunov dissipation foundation for global convergence to $P_0$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Filter Function MeasureTheory Metric ODE Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### 1. Analytic Helpers and Scalar Bregman Divergence -/

lemma hd_fst {x : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt x v t) :
    HasDerivAt (fun u ↦ (x u).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

lemma hd_snd {x : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt x v t) :
    HasDerivAt (fun u ↦ (x u).2) v.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h

lemma exists_inv_global {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hpos : ∀ x, 0 < f' x) (hbot : Tendsto f atBot atBot) (htop : Tendsto f atTop atTop) :
    ∃ g : ℝ → ℝ, StrictMono g ∧ (∀ y, f (g y) = y) ∧ (∀ x, g (f x) = x) ∧
      Tendsto g atBot atBot ∧ Tendsto g atTop atTop ∧ ∀ y, HasDerivAt g (f' (g y))⁻¹ y := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hmono : StrictMono f := strictMono_of_deriv_pos fun x ↦ (hd x).deriv ▸ hpos x
  have hsurj : Surjective f := fun y ↦ by
    obtain ⟨a, ha⟩ := (tendsto_atBot.mp hbot y).exists
    obtain ⟨b, hb⟩ := (tendsto_atTop.mp htop y).exists
    obtain ⟨x, _, hfx⟩ := intermediate_value_Icc ((min_le_left a b).trans (le_max_left a b))
      hcont.continuousOn ⟨(hmono.monotone (min_le_left a b)).trans ha,
        hb.trans (hmono.monotone (le_max_right a b))⟩
    exact ⟨x, hfx⟩
  let g : ℝ → ℝ := fun y ↦ Classical.choose (hsurj y)
  have hfg : ∀ y, f (g y) = y := fun y ↦ Classical.choose_spec (hsurj y)
  have hgf : ∀ x, g (f x) = x := fun x ↦ hmono.injective (hfg (f x))
  have hgm : StrictMono g := fun y₁ y₂ hy ↦ by
    by_contra hle; exact not_le_of_gt hy (hfg y₁ ▸ hfg y₂ ▸ hmono.monotone (not_lt.mp hle))
  refine ⟨g, hgm, hfg, hgf,
    tendsto_atBot.mpr fun B ↦ eventually_atBot.mpr ⟨f B, fun _ h ↦ hgf B ▸ hgm.monotone h⟩,
    tendsto_atTop.mpr fun B ↦ eventually_atTop.mpr ⟨f B, fun _ h ↦ hgf B ▸ hgm.monotone h⟩,
    fun y ↦ ?_⟩
  have hcy : ContinuousAt g y := Metric.continuousAt_iff.mpr fun ε hε ↦ by
    let l := f (g y - ε / 2); let r := f (g y + ε / 2)
    have hfl : l < y := (hmono (sub_lt_self (g y) (half_pos hε))).trans_eq (hfg y)
    have hfr : y < r := (hfg y).symm.trans_lt (hmono (lt_add_of_pos_right (g y) (half_pos hε)))
    refine ⟨min (y - l) (r - y), lt_min (sub_pos.mpr hfl) (sub_pos.mpr hfr), fun z hz ↦ ?_⟩
    rw [Real.dist_eq] at hz ⊢
    have hzl : l < z := by linarith [(abs_lt.mp hz).1, min_le_left (y - l) (r - y)]
    have hzr : z < r := by linarith [(abs_lt.mp hz).2, min_le_right (y - l) (r - y)]
    have hgl : g y - ε / 2 < g z := by simpa [l, hgf] using hgm hzl
    have hgr : g z < g y + ε / 2 := by simpa [r, hgf] using hgm hzr
    rw [abs_lt]; exact ⟨by linarith, by linarith⟩
  exact HasDerivAt.of_local_left_inverse hcy (hd (g y)) (hpos (g y)).ne' (.of_forall hfg)

lemma exists_inv_Iic {f f' : ℝ → ℝ} {T : ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hneg : ∀ t ≤ T, f' t < 0) (hbot : Tendsto f atBot atTop) :
    ∃ g : ℝ → ℝ, (∀ s ≥ f T, g s ≤ T ∧ f (g s) = s) ∧
      (∀ s > f T, g s < T ∧ HasDerivAt g (f' (g s))⁻¹ s) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hd x).continuousAt
  have hanti : StrictAntiOn f (Iic T) := strictAntiOn_of_deriv_neg (convex_Iic T)
    hc.continuousOn fun t ht ↦ (hd t).deriv ▸ hneg t (interior_subset ht)
  have hsurj : ∀ s ≥ f T, ∃ t ≤ T, f t = s := fun s hs ↦ by
    obtain ⟨b, hb⟩ := eventually_atBot.mp (tendsto_atTop.mp hbot s)
    let a := min b T
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (min_le_right b T) hc.continuousOn
      ⟨hs, hb a (min_le_left b T)⟩
    exact ⟨t, ht.2, hft⟩
  let g : ℝ → ℝ := fun s ↦ if h : f T ≤ s then Classical.choose (hsurj s h) else T
  have hmem : ∀ s ≥ f T, g s ≤ T ∧ f (g s) = s := fun s hs ↦ by
    simpa [g, hs] using Classical.choose_spec (hsurj s hs)
  refine ⟨g, hmem, fun s hs ↦ ?_⟩
  have hgs_le := (hmem s hs.le).1
  have hgs : g s < T := lt_of_le_of_ne hgs_le fun heq ↦ by
    have hfs := (hmem s hs.le).2; rw [heq] at hfs; linarith
  have hcy : ContinuousAt g s := Metric.continuousAt_iff.mpr fun ε hε ↦ by
    let δ := min (ε / 2) ((T - g s) / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hgs))
    have hgt : g s + δ ≤ T := by linarith [min_le_right (ε / 2) ((T - g s) / 2)]
    let l := f (g s + δ); let u := f (g s - δ)
    have hfl : l < s :=
      (hanti hgs_le hgt (lt_add_of_pos_right _ hδ)).trans_eq (hmem s hs.le).2
    have hfu : s < u := (hmem s hs.le).2.symm.trans_lt
      (hanti (show g s - δ ≤ T by linarith) hgs_le (sub_lt_self _ hδ))
    refine ⟨min (min (s - l) (u - s)) (s - f T),
      lt_min (lt_min (sub_pos.mpr hfl) (sub_pos.mpr hfu)) (sub_pos.mpr hs), fun z hz ↦ ?_⟩
    rw [Real.dist_eq] at hz ⊢
    have hzm := abs_lt.mp hz
    have hzs : f T ≤ z := by linarith [min_le_right (min (s - l) (u - s)) (s - f T)]
    have hzl : l < z := by
      linarith [min_le_left (min (s - l) (u - s)) (s - f T), min_le_left (s - l) (u - s)]
    have hzu : z < u := by
      linarith [min_le_left (min (s - l) (u - s)) (s - f T), min_le_right (s - l) (u - s)]
    have hgl : g s - δ < g z := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt'
      · exact ne_of_lt hzu ((hmem z hzs).2.symm.trans (congrArg f heq))
      · exact not_lt_of_ge
          ((hmem z hzs).2 ▸ (hanti (hmem z hzs).1 (show g s - δ ≤ T by linarith) hlt').le) hzu
    have hgr : g z < g s + δ := by
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt'
      · exact ne_of_gt hzl ((hmem z hzs).2.symm.trans (congrArg f heq.symm))
      · exact not_lt_of_ge ((hmem z hzs).2 ▸ (hanti hgt (hmem z hzs).1 hlt').le) hzl
    rw [abs_lt]; exact ⟨by linarith [min_le_left (ε / 2) ((T - g s) / 2)],
      by linarith [min_le_left (ε / 2) ((T - g s) / 2)]⟩
  have hev : ∀ᶠ z in 𝓝 s, f (g z) = z :=
    Filter.eventually_of_mem (Ioi_mem_nhds hs) fun z hz ↦ (hmem z hz.le).2
  exact ⟨hgs, HasDerivAt.of_local_left_inverse hcy (hd (g s)) (hneg (g s) hgs_le).ne hev⟩

lemma exists_arc_time_reparam {p : ℝ → ℝ × ℝ} (hp : Continuous p) :
    let d := fun t : ℝ ↦ Real.sqrt (1 + (p t).1 ^ 2 + (p t).2 ^ 2)
    let σ := fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, d u
    (∀ t, 1 ≤ d t) ∧ (∀ t, HasDerivAt σ (d t) t) ∧
      ∃ τ : ℝ → ℝ, StrictMono τ ∧ (∀ s, σ (τ s) = s) ∧ (∀ t, τ (σ t) = t) ∧
        Tendsto τ atBot atBot ∧ Tendsto τ atTop atTop ∧
        ∀ s, HasDerivAt τ (d (τ s))⁻¹ s := by
  intro d σ
  have hd_c : Continuous d :=
    ((continuous_const.add (hp.fst.pow 2)).add (hp.snd.pow 2)).sqrt
  have hd1 : ∀ t, 1 ≤ d t := fun t ↦
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (p t).1, sq_nonneg (p t).2])
  have hσd : ∀ t, HasDerivAt σ (d t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hd_c.intervalIntegrable 0 t)
      (hd_c.stronglyMeasurableAtFilter volume (𝓝 t)) hd_c.continuousAt
  have hσb : Tendsto σ atBot atBot := tendsto_atBot.mpr fun B ↦
    eventually_atBot.mpr ⟨min 0 B, fun t ht ↦ by
      have hm := intervalIntegral.integral_mono_on (μ := volume) (ht.trans (min_le_left 0 B))
        intervalIntegrable_const (hd_c.intervalIntegrable t 0) fun u _ ↦ hd1 u
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, zero_sub] at hm
      have hsym : σ t = -∫ u in t..(0 : ℝ), d u := intervalIntegral.integral_symm t 0
      linarith [ht.trans (min_le_right 0 B)]⟩
  have hσt : Tendsto σ atTop atTop := tendsto_atTop.mpr fun B ↦
    eventually_atTop.mpr ⟨max 0 B, fun t ht ↦ by
      have hm := intervalIntegral.integral_mono_on (μ := volume) ((le_max_left 0 B).trans ht)
        intervalIntegrable_const (hd_c.intervalIntegrable 0 t) fun u _ ↦ hd1 u
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hm
      exact ((le_max_right 0 B).trans ht).trans hm⟩
  exact ⟨hd1, hσd, exists_inv_global hσd (fun t ↦ zero_lt_one.trans_le (hd1 t)) hσb hσt⟩

lemma tendsto_sInf_of_antitoneOn {g : ℝ → ℝ} {a : ℝ} (hanti : AntitoneOn g (Ici a))
    (hbdd : BddBelow (g '' Ici a)) : Tendsto g atTop (𝓝 (sInf (g '' Ici a))) :=
  Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨y, hy_mem, hT⟩ := exists_lt_of_csInf_lt (⟨g a, a, le_rfl, rfl⟩ : (g '' Ici a).Nonempty)
      (lt_add_of_pos_right (sInf (g '' Ici a)) hε)
    obtain ⟨T, hTa, rfl⟩ := hy_mem
    refine ⟨max a T, fun t ht ↦ ?_⟩
    have hta : a ≤ t := (le_max_left a T).trans ht
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd ⟨t, hta, rfl⟩))]
    linarith [hanti hTa hta ((le_max_right a T).trans ht)]

lemma nonpos_of_tendsto_zero_atBot {B B' : ℝ → ℝ} {T : ℝ}
    (hd : ∀ t ≤ T, HasDerivAt B (B' t) t) (hle : ∀ t ≤ T, 0 < B t → B' t ≤ 0)
    (hlim : Tendsto B atBot (𝓝 0)) : ∀ t ≤ T, B t ≤ 0 := fun t₀ ht₀ ↦ by
  by_contra hpos; push Not at hpos
  let g : ℝ → ℝ := fun τ ↦ B (t₀ - max τ 0)
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun τ ↦
    ((hd (t₀ - max τ 0) (by linarith [le_max_right τ 0])).continuousAt).comp
      (f := fun u : ℝ ↦ t₀ - max u 0)
      (continuous_const.sub (continuous_id.max continuous_const)).continuousAt
  have hgd : ∀ τ ≥ 0, HasDerivAt (fun u ↦ B (t₀ - u)) (-B' (t₀ - τ)) τ := fun τ hτ ↦ by
    simpa [Function.comp_def] using
      (hd (t₀ - τ) (by linarith)).comp τ ((hasDerivAt_const τ t₀).sub (hasDerivAt_id τ))
  have hsub_bot : Tendsto (fun τ : ℝ ↦ t₀ - τ) atTop atBot :=
    tendsto_atBot.mpr fun M ↦ eventually_atTop.mpr ⟨t₀ - M, fun τ hτ ↦ by linarith⟩
  have hg_lim : Tendsto g atTop (𝓝 0) :=
    (hlim.comp hsub_bot).congr' ((eventually_ge_atTop (0 : ℝ)).mono fun τ hτ ↦ by
      simp [g, max_eq_left hτ])
  obtain ⟨τ₂, hτ₂⟩ := Metric.tendsto_atTop.mp hg_lim (B t₀ / 2) (half_pos hpos)
  let T₂ := max 1 τ₂
  have hT₂_pos : 0 < T₂ := zero_lt_one.trans_le (le_max_left _ _)
  have hgT₂ : g T₂ ≤ B t₀ / 2 := by
    have h := hτ₂ T₂ (le_max_right _ _); rw [Real.dist_eq, sub_zero] at h
    linarith [(abs_lt.mp h).2]
  let E := {τ ∈ Icc 0 T₂ | g τ ≤ B t₀ / 2}
  have hE_cl : IsClosed E := isClosed_Icc.inter (isClosed_le hg_cont continuous_const)
  have hmem : sInf E ∈ E := hE_cl.csInf_mem ⟨T₂, ⟨hT₂_pos.le, le_rfl⟩, hgT₂⟩ ⟨0, fun _ h ↦ h.1.1⟩
  set τ₁ := sInf E
  have hτ₁_pos : 0 < τ₁ := lt_of_le_of_ne hmem.1.1 fun heq ↦ by
    have h0 : g 0 ≤ B t₀ / 2 := heq ▸ hmem.2; simp [g] at h0; linarith
  have hanti := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun u ↦ -B (t₀ - u))
    (V' := fun u ↦ B' (t₀ - u)) (lam := 0) (a := 0) (b := τ₁)
    (fun u hu ↦ (hgd u hu.1).neg.continuousAt.continuousWithinAt)
    (fun u hu ↦ ((hgd u hu.1).neg.congr_deriv (neg_neg _)).hasDerivWithinAt)
    (fun u hu ↦ by
      have huE : u ∉ E := fun h ↦ not_le_of_gt hu.2 (csInf_le ⟨0, fun _ h' ↦ h'.1.1⟩ h)
      have hgu : B t₀ / 2 < g u := not_le.mp fun hle' ↦ huE ⟨⟨hu.1, hu.2.le.trans hmem.1.2⟩, hle'⟩
      have hgu' : B t₀ / 2 < B (t₀ - u) := by simpa [g, max_eq_left hu.1] using hgu
      simpa using hle (t₀ - u) (by linarith [hu.1]) (by linarith)) ⟨hτ₁_pos.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, sub_zero, neg_le_neg_iff] at hanti
  have hτ₁_eq : g τ₁ = B (t₀ - τ₁) := by simp [g, max_eq_left hτ₁_pos.le]
  linarith [hmem.2]

/-- Scalar relative-entropy (Bregman) divergence $D(a \,\|\, b) = a \log(a / b) - a + b$. -/
noncomputable def klDiv (a b : ℝ) : ℝ := a * Real.log (a / b) - a + b

theorem klDiv_def (a b : ℝ) : klDiv a b = a * Real.log (a / b) - a + b := by rfl

@[simp, grind =]
theorem klDiv_self {a : ℝ} (ha : a ≠ 0) : klDiv a a = 0 := by simp [klDiv_def, ha]

theorem klDiv_eq_mul_klDiv_one {a b : ℝ} (hb : b ≠ 0) : klDiv a b = b * klDiv (a / b) 1 := by
  rw [klDiv_def, klDiv_def, div_one]; field_simp [hb]

/-- Nonnegativity $D(a \,\|\, b) \ge 0$ for strictly positive $a, b > 0$. -/
theorem klDiv_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ klDiv a b := by
  rw [klDiv_eq_mul_klDiv_one hb.ne']
  have hq : 0 < a / b := div_pos ha hb
  have hm := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hq)) hq.le
  rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hq.ne', mul_one] at hm
  exact mul_nonneg hb.le (by rw [klDiv_def, div_one]; linarith)

/-- Strict definiteness $D(a \,\|\, b) = 0 \iff a = b$ for $a, b > 0$. -/
theorem klDiv_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : klDiv a b = 0 ↔ a = b := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ klDiv_self ha.ne'⟩
  by_contra hne
  have hq : 0 < a / b := div_pos ha hb
  have hq1 : a / b ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hb.ne').mp h1)
  have hm := mul_lt_mul_of_pos_left
    (Real.log_lt_sub_one_of_pos (inv_pos.mpr hq) (inv_ne_one.mpr hq1)) hq
  rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hq.ne', mul_one] at hm
  have hpos : 0 < klDiv a b := by
    rw [klDiv_eq_mul_klDiv_one hb.ne', klDiv_def, div_one]; exact mul_pos hb (by linarith)
  linarith

lemma klDiv_one_upper {x B : ℝ} (hx : 0 < x) (hle : klDiv x 1 ≤ B) :
    x ≤ max (Real.exp 2) B := by
  by_cases h : x ≤ Real.exp 2
  · exact h.trans (le_max_left _ _)
  · have hlog : 2 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 2) (not_le.mp h).le
    exact ((show x ≤ klDiv x 1 by rw [klDiv_def, div_one]; nlinarith).trans hle).trans
      (le_max_right _ _)

private lemma sq_sub_one_le_klDiv_one {x B : ℝ} (hx : 0 < x) (hxB : x ≤ B) (hB1 : 1 ≤ B) :
    (x - 1) ^ 2 ≤ 2 * B * klDiv x 1 := by
  have hB : 0 < B := zero_lt_one.trans_le hB1
  let φ : ℝ → ℝ := fun u ↦ klDiv u 1 - (u - 1) ^ 2 / (2 * B)
  have hφ1 : φ 1 = 0 := by simp [φ, klDiv_def]
  have hd : ∀ u > 0, HasDerivAt φ (Real.log u - (u - 1) / B) u := fun u hu ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ v * Real.log v - v + 1) (Real.log u) u :=
      ((((hasDerivAt_id u).mul (Real.hasDerivAt_log hu.ne')).sub (hasDerivAt_id u)).add_const 1
        ).congr_deriv (by simp [hu.ne'])
    have h2 : HasDerivAt (fun v : ℝ ↦ (v - 1) ^ 2 / (2 * B)) ((u - 1) / B) u :=
      ((((hasDerivAt_id u).sub_const 1).pow 2).div_const (2 * B)).congr_deriv
        (by simp only [id_eq]; field_simp [hB.ne']; ring)
    rw [show φ = fun v : ℝ ↦ (v * Real.log v - v + 1) - (v - 1) ^ 2 / (2 * B) from
      funext fun v ↦ by simp [φ, klDiv_def]]
    exact h1.sub h2
  have hφ_ge : 0 ≤ φ x := by
    rcases le_total x 1 with hx1 | hx1
    · have hanti : AntitoneOn φ (Icc x 1) := antitoneOn_of_deriv_nonpos (convex_Icc x 1)
        (fun u hu ↦ (hd u (lt_of_lt_of_le hx hu.1)).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hd u (lt_trans hx (by rw [interior_Icc] at hu; exact hu.1)
          )).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          rw [interior_Icc] at hu; rw [(hd u (lt_trans hx hu.1)).deriv]
          have hlog := Real.log_le_sub_one_of_pos (lt_trans hx hu.1)
          have hle : u - 1 ≤ (u - 1) / B := by rw [le_div_iff₀ hB]; nlinarith [hu.2]
          linarith
      linarith [hanti ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1]
    · have hmono : MonotoneOn φ (Icc 1 x) := monotoneOn_of_deriv_nonneg (convex_Icc 1 x)
        (fun u hu ↦ (hd u (lt_of_lt_of_le zero_lt_one hu.1)).continuousAt.continuousWithinAt)
        (fun u hu ↦ (hd u (lt_trans zero_lt_one (by rw [interior_Icc] at hu; exact hu.1)
          )).differentiableAt.differentiableWithinAt)
        fun u hu ↦ by
          rw [interior_Icc] at hu
          have hup : 0 < u := lt_trans zero_lt_one hu.1
          rw [(hd u hup).deriv]
          have hlog : (u - 1) / u ≤ Real.log u := by
            have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hup)
            rw [Real.log_inv] at h1
            have : 1 - u⁻¹ = (u - 1) / u := by field_simp [hup.ne']
            linarith
          have hle : (u - 1) / B ≤ (u - 1) / u :=
            div_le_div_of_nonneg_left (by linarith [hu.1]) hup (hu.2.le.trans hxB)
          linarith
      linarith [hmono ⟨le_rfl, hx1⟩ ⟨hx1, le_rfl⟩ hx1]
  have hm := mul_le_mul_of_nonneg_left hφ_ge (by positivity : (0 : ℝ) ≤ 2 * B)
  dsimp [φ] at hm
  have hdiv : 2 * B * ((x - 1) ^ 2 / (2 * B)) = (x - 1) ^ 2 := by field_simp [hB.ne']
  linarith

lemma tendsto_one_of_klDiv_one_tendsto_zero {f : ℝ → ℝ} {T₁ B : ℝ}
    (hf_pos : ∀ t ≥ T₁, 0 < f t) (hf_ub : ∀ t ≥ T₁, f t ≤ B)
    (hkl : Tendsto (fun t ↦ klDiv (f t) 1) atTop (𝓝 0)) : Tendsto f atTop (𝓝 1) := by
  let B' := max 1 B
  have hsq : Tendsto (fun t ↦ (f t - 1) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hkl.const_mul (2 * B')) (.of_forall fun _ ↦ sq_nonneg _)
      ((eventually_ge_atTop T₁).mono fun t ht ↦
        sq_sub_one_le_klDiv_one (hf_pos t ht) ((hf_ub t ht).trans (le_max_right _ _))
          (le_max_left _ _))
  have habs : Tendsto (fun t ↦ ‖f t - 1‖) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.norm_eq_abs, Real.sqrt_sq_eq_abs] using
      (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr habs).add_const (1 : ℝ)

/-! ### 2. Three-Species Horn--Jackson Lyapunov Function -/

namespace ReactionRates

lemma subcritical_pos {r : ReactionRates} (hr : r.IsNonneg) (hgen : r.IsGeneric)
    (hcap : r.k0 < r.k2 * r.eT) :
    0 < r.k1 ∧ 0 < r.k2 ∧ 0 < r.eT ∧ 0 < r.km1 + r.k2 ∧
      0 ≤ r.stationaryPt.1 ∧ 0 ≤ r.stationaryPt.2 ∧ 0 < r.eT - r.stationaryPt.2 := by
  rw [isNonneg_iff] at hr; rw [isGeneric_iff] at hgen
  rcases hr with ⟨hk0, _, hk1, hk2, hkm1⟩
  have hk1p : 0 < r.k1 := lt_of_le_of_ne hk1 hgen.1.symm
  have hk2p : 0 < r.k2 := lt_of_le_of_ne hk2 hgen.2.1.symm
  have heTp : 0 < r.eT := by nlinarith
  have hsump : 0 < r.km1 + r.k2 := by linarith
  exact ⟨hk1p, hk2p, heTp, hsump,
    by rw [stationaryPt_fst]
       exact div_nonneg (mul_nonneg hsump.le hk0) (mul_pos hk1p (sub_pos.mpr hcap)).le,
    by rw [stationaryPt_snd]; exact div_nonneg hk0 hk2p.le,
    by rw [stationaryPt_snd, sub_pos, div_lt_iff₀ hk2p]; linarith⟩

lemma hasDerivAt_centralProj_of_sphere (r : ReactionRates)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hS : ∀ t, γ t ∈ poincareSphere) (h2 : ∀ t, 0 < γ t 2)
    (hd : ∀ t, HasDerivAt γ (r.sphereField (γ t)) t) (t : ℝ) :
    HasDerivAt (fun u ↦ centralProj (γ u)) ((γ t 2) • r.field (centralProj (γ t))) t :=
  (r.hasDerivWithinAt_centralProj_of_sphereField (J := univ) (fun u _ ↦ hS u)
    (fun u _ ↦ (h2 u).ne') (fun u _ ↦ (hd u).hasDerivWithinAt) (mem_univ t)).hasDerivAt univ_mem

/-- Three-species Bregman / Horn--Jackson Lyapunov function
$V(s, c) = \widehat{s}\,D(s/\widehat{s} \,\|\, 1) + \widehat{c}\,D(c/\widehat{c} \,\|\, 1)
+ (e_T - \widehat{c})\,D((e_T - c)/(e_T - \widehat{c}) \,\|\, 1)$
around $P_0 = (\widehat{s}, \widehat{c})$. -/
noncomputable def subcriticalLyapunov (r : ReactionRates) (x : ℝ × ℝ) : ℝ :=
  r.stationaryPt.1 * klDiv (x.1 / r.stationaryPt.1) 1 +
    r.stationaryPt.2 * klDiv (x.2 / r.stationaryPt.2) 1 +
    (r.eT - r.stationaryPt.2) * klDiv ((r.eT - x.2) / (r.eT - r.stationaryPt.2)) 1

theorem subcriticalLyapunov_def (r : ReactionRates) (x : ℝ × ℝ) :
    r.subcriticalLyapunov x =
      r.stationaryPt.1 * klDiv (x.1 / r.stationaryPt.1) 1 +
        r.stationaryPt.2 * klDiv (x.2 / r.stationaryPt.2) 1 +
        (r.eT - r.stationaryPt.2) * klDiv ((r.eT - x.2) / (r.eT - r.stationaryPt.2)) 1 := by rfl

@[simp, grind =]
theorem subcriticalLyapunov_apply (r : ReactionRates) (s c : ℝ) :
    r.subcriticalLyapunov (s, c) =
      r.stationaryPt.1 * klDiv (s / r.stationaryPt.1) 1 +
        r.stationaryPt.2 * klDiv (c / r.stationaryPt.2) 1 +
        (r.eT - r.stationaryPt.2) * klDiv ((r.eT - c) / (r.eT - r.stationaryPt.2)) 1 := by rfl

/-- Exact Horn--Jackson / Bregman time-derivative identity for `subcriticalLyapunov` along any
differentiable trajectory in $\{s > 0,\; 0 < c < e_T\}$ when $0 < k_0 < k_2 e_T$. -/
theorem hasDerivAt_subcriticalLyapunov {r : ReactionRates} (hr : r.IsNonneg) (hgen : r.IsGeneric)
    (hcap : r.k0 < r.k2 * r.eT) (hk0 : 0 < r.k0) {x : ℝ → ℝ × ℝ} {t : ℝ}
    (hx : HasDerivAt x (r.field (x t)) t) (hs : 0 < (x t).1) (hc : 0 < (x t).2)
    (hce : (x t).2 < r.eT) :
    let sStar := r.stationaryPt.1; let cStar := r.stationaryPt.2; let eStar := r.eT - cStar
    let u := (x t).1 / sStar; let v := (x t).2 / cStar; let w := (r.eT - (x t).2) / eStar
    HasDerivAt (fun τ ↦ r.subcriticalLyapunov (x τ))
      (-(r.km1 * cStar) * (klDiv (u * w) v + klDiv v (u * w)) -
        r.k0 * (klDiv 1 (u * w) + klDiv (u * w) v + klDiv v 1) +
        r.k0 * (v - 1) * Real.log w) t := by
  obtain ⟨hk1, hk2, _, hsum, _, _, heStar⟩ := r.subcritical_pos hr hgen hcap
  intro sStar cStar eStar u v w
  have hsStar : 0 < sStar := by
    dsimp [sStar]; rw [stationaryPt_fst]
    exact div_pos (mul_pos hsum hk0) (mul_pos hk1 (sub_pos.mpr hcap))
  have hcStar : 0 < cStar := by dsimp [cStar]; rw [stationaryPt_snd]; exact div_pos hk0 hk2
  have hu : 0 < u := div_pos hs hsStar
  have hv : 0 < v := div_pos hc hcStar
  have hw : 0 < w := div_pos (sub_pos.mpr hce) heStar
  have hd_term : ∀ (a : ℝ) (f : ℝ → ℝ) (f' : ℝ), 0 < a → 0 < f t → HasDerivAt f f' t →
      HasDerivAt (fun τ ↦ a * klDiv (f τ / a) 1) (f' * Real.log (f t / a)) t := by
    intro a f f' ha hft hdf
    have hq : 0 < f t / a := div_pos hft ha
    have hdiv : HasDerivAt (fun τ ↦ f τ / a) (f' / a) t := hdf.div_const a
    have hkl : HasDerivAt (fun τ ↦ (f τ / a) * Real.log (f τ / a) - f τ / a + 1)
        ((f' / a) * Real.log (f t / a)) t :=
      ((((hdiv.mul (hdiv.log hq.ne')).sub hdiv).add_const 1).congr_deriv
        (by field_simp [hq.ne', ha.ne', hft.ne']; ring))
    rw [show (fun τ ↦ a * klDiv (f τ / a) 1) =
        fun τ ↦ a * ((f τ / a) * Real.log (f τ / a) - f τ / a + 1) from
      funext fun τ ↦ by simp [klDiv_def]]
    exact (hkl.const_mul a).congr_deriv (by field_simp [ha.ne'])
  have hxs : HasDerivAt (fun τ ↦ (x τ).1) (r.sDot (x t).1 (x t).2) t := by
    simpa [field_apply] using hd_fst hx
  have hxc : HasDerivAt (fun τ ↦ (x τ).2) (r.cDot (x t).1 (x t).2) t := by
    simpa [field_apply] using hd_snd hx
  have hxe : HasDerivAt (fun τ ↦ r.eT - (x τ).2) (-r.cDot (x t).1 (x t).2) t :=
    ((hasDerivAt_const t r.eT).sub hxc).congr_deriv (by ring)
  have hd1 := hd_term sStar (fun τ ↦ (x τ).1) (r.sDot (x t).1 (x t).2) hsStar hs hxs
  have hd2 := hd_term cStar (fun τ ↦ (x τ).2) (r.cDot (x t).1 (x t).2) hcStar hc hxc
  have hd3 := hd_term eStar (fun τ ↦ r.eT - (x τ).2) (-r.cDot (x t).1 (x t).2) heStar
    (sub_pos.mpr hce) hxe
  rw [show (fun τ ↦ r.subcriticalLyapunov (x τ)) = fun τ ↦
      (sStar * klDiv ((x τ).1 / sStar) 1 + cStar * klDiv ((x τ).2 / cStar) 1) +
        eStar * klDiv ((r.eT - (x τ).2) / eStar) 1 from
    funext fun τ ↦ r.subcriticalLyapunov_def (x τ)]
  refine ((hd1.add hd2).add hd3).congr_deriv ?_
  have hstat := mem_stationarySet_iff_k2_mul.mp (by
    rw [stationarySet_eq_singleton_of_isGeneric hgen]; exact mem_singleton _)
  have hk2c : r.k2 * cStar = r.k0 := hstat.1
  have hk1es : r.k1 * eStar * sStar = (r.km1 + r.k2) * cStar := hstat.2
  have hs_eq : (x t).1 = sStar * u := (mul_div_cancel₀ _ hsStar.ne').symm
  have hc_eq : (x t).2 = cStar * v := (mul_div_cancel₀ _ hcStar.ne').symm
  have he_eq : r.eT - (x t).2 = eStar * w := (mul_div_cancel₀ _ heStar.ne').symm
  have hs1 : r.k1 * (eStar * w) * (sStar * u) = (r.km1 + r.k2) * cStar * (u * w) := by
    calc r.k1 * (eStar * w) * (sStar * u) = (r.k1 * eStar * sStar) * (u * w) := by ring
      _ = (r.km1 + r.k2) * cStar * (u * w) := by rw [hk1es]
  have hsDot : r.sDot (x t).1 (x t).2 = r.k0 * (1 - u * w) + r.km1 * cStar * (v - u * w) := by
    rw [sDot_apply, he_eq, hs_eq, hc_eq, hs1, ← hk2c]; ring
  have hcDot : r.cDot (x t).1 (x t).2 = (r.km1 * cStar + r.k0) * (u * w - v) := by
    rw [cDot_apply, he_eq, hs_eq, hc_eq, hs1, ← hk2c]; ring
  have huw : 0 < u * w := mul_pos hu hw
  simp only [klDiv_def, Real.log_div huw.ne' hv.ne', Real.log_div hv.ne' huw.ne',
    Real.log_div one_ne_zero huw.ne', Real.log_div hv.ne' one_ne_zero,
    Real.log_mul hu.ne' hw.ne', Real.log_one]
  change r.sDot (x t).1 (x t).2 * Real.log u + r.cDot (x t).1 (x t).2 * Real.log v +
      -r.cDot (x t).1 (x t).2 * Real.log w = _
  rw [hsDot, hcDot]; ring

/-- Nonpositive dissipation inequality
$\frac{d}{dt} V(s, c) \le -k_0 (D(1 \,\|\, u w) + D(v \,\|\, 1)) \le 0$
along planar trajectories in $\{s > 0,\; 0 < c < e_T\}$. -/
theorem subcriticalLyapunov_deriv_le {r : ReactionRates} (hr : r.IsNonneg) (hgen : r.IsGeneric)
    (hcap : r.k0 < r.k2 * r.eT) (hk0 : 0 < r.k0) {s c : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hce : c < r.eT) :
    let sStar := r.stationaryPt.1; let cStar := r.stationaryPt.2; let eStar := r.eT - cStar
    let u := s / sStar; let v := c / cStar; let w := (r.eT - c) / eStar
    (-(r.km1 * cStar) * (klDiv (u * w) v + klDiv v (u * w)) -
        r.k0 * (klDiv 1 (u * w) + klDiv (u * w) v + klDiv v 1) +
        r.k0 * (v - 1) * Real.log w ≤
      -r.k0 * (klDiv 1 (u * w) + klDiv v 1)) := by
  obtain ⟨hk1, hk2, _, hsum, _, _, heStar⟩ := r.subcritical_pos hr hgen hcap
  have hkm1 : 0 ≤ r.km1 := (isNonneg_iff.mp hr).2.2.2.2
  intro sStar cStar eStar u v w
  have hsStar : 0 < sStar := by
    dsimp [sStar]; rw [stationaryPt_fst]
    exact div_pos (mul_pos hsum hk0) (mul_pos hk1 (sub_pos.mpr hcap))
  have hcStar : 0 < cStar := by dsimp [cStar]; rw [stationaryPt_snd]; exact div_pos hk0 hk2
  have huw : 0 < u * w := mul_pos (div_pos hs hsStar) (div_pos (sub_pos.mpr hce) heStar)
  have hv : 0 < v := div_pos hc hcStar
  have hw : 0 < w := div_pos (sub_pos.mpr hce) heStar
  have hrel : eStar * (w - 1) = -cStar * (v - 1) := by
    dsimp [eStar, w, v]
    rw [mul_sub, mul_one, mul_div_cancel₀ _ heStar.ne', neg_mul, mul_sub, mul_one,
      mul_div_cancel₀ _ hcStar.ne']; ring
  have hcross : (v - 1) * Real.log w ≤ 0 := by
    rcases le_or_gt 1 v with hv1 | hv1
    · have hw1 : w ≤ 1 := by
        have : eStar * (w - 1) ≤ 0 := by rw [hrel]; nlinarith [sub_nonneg.mpr hv1]
        linarith [nonpos_of_mul_nonpos_right this heStar]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hv1) (Real.log_nonpos hw.le hw1)
    · have hw1 : 1 ≤ w := by
        have : 0 < eStar * (w - 1) := by rw [hrel]; nlinarith [sub_neg.mpr hv1]
        linarith [pos_of_mul_pos_right this heStar.le]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv1.le) (Real.log_nonneg hw1)
  nlinarith [klDiv_nonneg huw hv, klDiv_nonneg hv huw, mul_nonneg hkm1 hcStar.le]


end ReactionRates

end Papers.arxiv_2101_05532
