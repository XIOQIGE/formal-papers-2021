module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Beryl Musundi, "An Immuno-epidemiological Model Linking Between-host and Within-host Dynamics of
Cholera", arXiv:2105.12675 (2021-05-26), https://arxiv.org/abs/2105.12675. Original paper
copyright (c) 2021 Beryl Musundi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 /
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2105_12675.BetweenHostRenewal

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Global Asymptotic Stability of the Between-Host Cholera Endemic Equilibrium

This module formalizes the global stability proof in Section 3.5 (Theorem 4) of Beryl Musundi's
immuno-epidemiological cholera paper (`arXiv:2105.12675v1`) via the Meehan--Calsina--Trawicki
(2019) Volterra Lyapunov functional:

1. **Volterra--Goh Lyapunov functional**: `Cholera.volterraPhi`, `Cholera.renewalTailKernel`, and
   `Cholera.volterraLyapunov` establish nonnegativity and the exact dissipation identity
   `Cholera.hasDerivAt_volterraLyapunov`.
2. **Global convergence for the Volterra renewal system**: `Cholera.tendsto_endemic_of_renewal_sol`
   proves convergence $(S(t), F(t)) \to (S^*, F^*)$ via Lyapunov dissipation and Barbalat's lemma.
3. **Global asymptotic stability of the cholera system (Theorem 4)**:
   `Cholera.betweenHost_boundedBacteria_global_stability` proves convergence of
   $(S(t), I(t, \omega), V(t), B(t, a))$ to $(S^*_{\bar{a}}, I^*_{\bar{a}}, V^*_{\bar{a}},
   B^*_{\bar{a}})$ in the permanent-immunity regime (`ρ = 0`) when $1 < \mathcal{R}_0(\bar{a})$.

## Main declarations

- `Cholera.volterraPhi`, `Cholera.volterraPhi_one`, `Cholera.volterraPhi_nonneg`,
  `Cholera.volterraPhi_eq_zero_iff`, `Cholera.hasDerivAt_volterraPhi`
- `Cholera.renewalTailKernel`, `Cholera.renewalTailKernel_self`,
  `Cholera.renewalTailKernel_nonneg`
- `Cholera.volterraLyapunov`, `Cholera.volterraLyapunov_nonneg`,
  `Cholera.hasDerivAt_volterraLyapunov`, `Cholera.hasDerivAt_volterraLyapunov_le_zero`
- `Cholera.tendsto_endemic_of_renewal_sol`
- `Cholera.betweenHost_boundedBacteria_global_stability`

## Source correspondence

- Source paper: Beryl Musundi, *An Immuno-epidemiological Model Linking Between-host and
  Within-host Dynamics of Cholera*, `arXiv:2105.12675v1`, Section 3.5.
- Meehan--Calsina--Trawicki (2019) Volterra Lyapunov functional and global stability Theorem 4:
  `Cholera.volterraPhi`, `Cholera.renewalTailKernel`, `Cholera.volterraLyapunov`,
  `Cholera.hasDerivAt_volterraLyapunov`, `Cholera.tendsto_endemic_of_renewal_sol`,
  `Cholera.betweenHost_boundedBacteria_global_stability`.

## Formalization Notes

- In `arXiv:2105.12675v1` (`template.tex`, lines 585--598), Theorem 4 is proved via the Volterra
  renewal reduction of `Cholera.forceOfInfection_eq_renewal_integral` (`BetweenHostRenewal.lean`),
  where truncating bacterial age at $\bar{a} < \infty$ sets the threshold at
  $1 < \mathcal{R}_0(\bar{a})$ (`Cholera.renewalReproductionNumber`).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ENNReal Topology

namespace Papers.arxiv_2105_12675.Cholera

noncomputable section

private lemma continuousOn_shift_sub' {H : ℝ → ℝ} {s t : Set ℝ} (c : ℝ)
    (hH : ContinuousOn H t) (hmap : ∀ x ∈ s, c - x ∈ t) :
    ContinuousOn (fun x ↦ H (c - x)) s :=
  hH.comp (Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ ↦ c - x)) hmap

private lemma uniformContinuousOn_of_lip {f : ℝ → ℝ} {s : Set ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ s, ∀ y ∈ s, |f x - f y| ≤ L * |x - y|) : UniformContinuousOn f s := by
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  refine ⟨ε / (L + 1), div_pos hε (by positivity), fun x hx y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  calc |f x - f y| ≤ L * |x - y| := hlip x hx y hy
    _ ≤ (L + 1) * |x - y| := by nlinarith [abs_nonneg (x - y)]
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hxy (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma tendsto_sub_const_atTop {g : ℝ → ℝ} {L : ℝ} (c : ℝ)
    (hg : Tendsto g atTop (𝓝 L)) : Tendsto (fun t ↦ g (t - c)) atTop (𝓝 L) :=
  (hg.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -c)))).congr fun t ↦ by
    simp only [Function.comp_apply, id_eq, sub_eq_add_neg]

private lemma intervalIntegrable_piece_mul' {A h : ℝ → ℝ} {τ₁ τBar : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₁Bar : τ₁ ≤ τBar)
    (hA_cont : ContinuousOn A (Icc 0 τ₁)) (hA_supp : ∀ s ∈ Ioc τ₁ τBar, A s = 0)
    (hh_cont : ContinuousOn h (Icc 0 τBar)) :
    IntervalIntegrable (fun τ ↦ A τ * h τ) volume 0 τBar := by
  have hi1 : IntervalIntegrable (fun τ ↦ A τ * h τ) volume 0 τ₁ := by
    have hc : ContinuousOn (fun τ ↦ A τ * h τ) (uIcc 0 τ₁) := by
      rw [uIcc_of_le hτ₁]; exact hA_cont.mul (hh_cont.mono (Icc_subset_Icc_right hτ₁Bar))
    exact hc.intervalIntegrable
  have hi2 : IntervalIntegrable (fun τ ↦ A τ * h τ) volume τ₁ τBar :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr fun τ hτ ↦ by
      rw [uIoc_of_le hτ₁Bar] at hτ; rw [hA_supp τ hτ, zero_mul]
  exact hi1.trans hi2

private lemma integral_piece_eq' {A h : ℝ → ℝ} {τ₁ τBar : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₁Bar : τ₁ ≤ τBar)
    (hA_cont : ContinuousOn A (Icc 0 τ₁)) (hA_supp : ∀ s ∈ Ioc τ₁ τBar, A s = 0)
    (hh_cont : ContinuousOn h (Icc 0 τBar)) :
    (∫ τ in (0 : ℝ)..τBar, A τ * h τ) = ∫ τ in (0 : ℝ)..τ₁, A τ * h τ := by
  have hi := intervalIntegrable_piece_mul' hτ₁ hτ₁Bar hA_cont hA_supp hh_cont
  have h0B : (0 : ℝ) ≤ τBar := hτ₁.trans hτ₁Bar
  have hsub1 : uIcc 0 τ₁ ⊆ uIcc 0 τBar := by
    rw [uIcc_of_le hτ₁, uIcc_of_le h0B]; exact Icc_subset_Icc_right hτ₁Bar
  have hsub2 : uIcc τ₁ τBar ⊆ uIcc 0 τBar := by
    rw [uIcc_of_le hτ₁Bar, uIcc_of_le h0B]; exact Icc_subset_Icc_left hτ₁
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set hsub1) (hi.mono_set hsub2),
    intervalIntegral.integral_of_le hτ₁Bar,
    setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ by rw [hA_supp τ hτ, zero_mul], add_zero]

/-! ## 1. Volterra Lyapunov Functional and Exact Dissipation Identity -/

/-- Standard Volterra--Goh Lyapunov kernel $\Phi(x) = x - 1 - \ln x$ for $x > 0$. -/
def volterraPhi (x : ℝ) : ℝ := x - 1 - Real.log x

/-- At `x = 1`, `volterraPhi 1 = 0`. -/
@[simp, grind =]
theorem volterraPhi_one : volterraPhi 1 = 0 := by simp [volterraPhi]

/-- Nonnegativity `0 ≤ volterraPhi x` for `0 < x`. -/
theorem volterraPhi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ volterraPhi x := by
  dsimp only [volterraPhi]; linarith [Real.log_le_sub_one_of_pos hx]

/-- Strict minimum characterization: for `0 < x`, `volterraPhi x = 0 ↔ x = 1`. -/
theorem volterraPhi_eq_zero_iff {x : ℝ} (hx : 0 < x) : volterraPhi x = 0 ↔ x = 1 := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ by rw [h1, volterraPhi_one]⟩
  by_contra hne
  have hlt := Real.log_lt_sub_one_of_pos hx hne
  dsimp only [volterraPhi] at h0; linarith

/-- Derivative of `volterraPhi` at `x > 0`: `HasDerivAt volterraPhi (1 - x⁻¹) x`. -/
theorem hasDerivAt_volterraPhi {x : ℝ} (hx : 0 < x) :
    HasDerivAt volterraPhi (1 - x⁻¹) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ y - 1 - Real.log y) (1 - x⁻¹) x :=
    ((hasDerivAt_id x).sub_const 1).sub (Real.hasDerivAt_log hx.ne')
  exact hd.congr_deriv (by ring)

/-- Cumulative tail kernel $\alpha(\tau) = \int_\tau^{\bar{\tau}} A(s)\,\mathrm{d}s$. -/
def renewalTailKernel (A : ℝ → ℝ) (τBar τ : ℝ) : ℝ := ∫ s in τ..τBar, A s

/-- At `τ = τBar`, `renewalTailKernel A τBar τBar = 0`. -/
@[simp, grind =]
theorem renewalTailKernel_self (A : ℝ → ℝ) (τBar : ℝ) :
    renewalTailKernel A τBar τBar = 0 := by simp [renewalTailKernel]

/-- Nonnegativity of `renewalTailKernel A τBar τ` for `τ ≤ τBar` when `A ≥ 0` on `[τ, τBar]`. -/
theorem renewalTailKernel_nonneg {A : ℝ → ℝ} {τBar τ : ℝ} (hτ : τ ≤ τBar)
    (hA : ∀ s ∈ Icc τ τBar, 0 ≤ A s) : 0 ≤ renewalTailKernel A τBar τ :=
  intervalIntegral.integral_nonneg hτ hA

/-- Meehan--Calsina--Trawicki (2019) Volterra Lyapunov functional. -/
def volterraLyapunov (A : ℝ → ℝ) (τBar SStar FStar : ℝ) (S F : ℝ → ℝ) (t : ℝ) : ℝ :=
  SStar * volterraPhi (S t / SStar) +
    SStar ^ 2 * FStar * ∫ τ in (0 : ℝ)..τBar,
      renewalTailKernel A τBar τ * volterraPhi (S (t - τ) * F (t - τ) / (SStar * FStar))

/-- Nonnegativity of `volterraLyapunov` along positive states on `[t - τBar, t]`. -/
theorem volterraLyapunov_nonneg {A : ℝ → ℝ} {τBar SStar FStar : ℝ} {S F : ℝ → ℝ} {t : ℝ}
    (hτ : 0 ≤ τBar) (hSStar : 0 < SStar) (hFStar : 0 < FStar)
    (hA : ∀ s ∈ Icc 0 τBar, 0 ≤ A s)
    (hpos : ∀ u ∈ Icc (t - τBar) t, 0 < S u ∧ 0 < F u) :
    0 ≤ volterraLyapunov A τBar SStar FStar S F t := by
  dsimp only [volterraLyapunov]
  have h1 : 0 ≤ SStar * volterraPhi (S t / SStar) :=
    mul_nonneg hSStar.le (volterraPhi_nonneg (div_pos (hpos t ⟨by linarith, le_rfl⟩).1 hSStar))
  have h2 : 0 ≤ ∫ τ in (0 : ℝ)..τBar,
      renewalTailKernel A τBar τ * volterraPhi (S (t - τ) * F (t - τ) / (SStar * FStar)) := by
    refine intervalIntegral.integral_nonneg hτ fun τ hτ_mem ↦ ?_
    have hu : t - τ ∈ Icc (t - τBar) t := ⟨by linarith [hτ_mem.2], by linarith [hτ_mem.1]⟩
    exact mul_nonneg (renewalTailKernel_nonneg hτ_mem.2 fun s hs ↦ hA s ⟨hτ_mem.1.trans hs.1, hs.2⟩)
      (volterraPhi_nonneg (div_pos (mul_pos (hpos _ hu).1 (hpos _ hu).2) (mul_pos hSStar hFStar)))
  exact add_nonneg h1 (mul_nonneg (mul_nonneg (sq_nonneg SStar) hFStar.le) h2)

private lemma continuousOn_tail_of_continuousOn {A : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hA_cont : ContinuousOn A (Icc a b)) : ContinuousOn (renewalTailKernel A b) (Icc a b) := by
  have hI : IntegrableOn A (uIcc a b) := by rw [uIcc_of_le hab]; exact hA_cont.integrableOn_Icc
  have hp := intervalIntegral.continuousOn_primitive_interval hI
  rw [uIcc_of_le hab] at hp
  have hint : IntervalIntegrable A volume a b := by
    have hc : ContinuousOn A (uIcc a b) := by rw [uIcc_of_le hab]; exact hA_cont
    exact hc.intervalIntegrable
  refine ((continuousOn_const (c := ∫ s in a..b, A s)).sub hp).congr fun τ hτ ↦ ?_
  dsimp only [renewalTailKernel]
  have hsub1 : uIcc a τ ⊆ uIcc a b := by
    rw [uIcc_of_le hτ.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hτ.2
  have hsub2 : uIcc τ b ⊆ uIcc a b := by
    rw [uIcc_of_le hτ.2, uIcc_of_le hab]; exact Icc_subset_Icc_left hτ.1
  exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
    (hint.mono_set hsub1) (hint.mono_set hsub2))

private lemma hasDerivAt_conv_antideriv_cont {A g : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (hA_cont : ContinuousOn A (Icc a b)) (hg_cont : ContinuousOn g (Icc (t - b - 1) (t - a + 1))) :
    HasDerivAt (fun x ↦ ∫ τ in a..b, renewalTailKernel A b τ * g (x - τ))
      (renewalTailKernel A b a * g (t - a) - ∫ τ in a..b, A τ * g (t - τ)) t := by
  let Aglob : ℝ → ℝ := fun r ↦ A (max a (min b r))
  have hAglob_cont : Continuous Aglob :=
    hA_cont.comp_continuous (by fun_prop) fun _ ↦ ⟨le_max_left a _, max_le hab (min_le_left b _)⟩
  have hAglob_eq : ∀ r ∈ Icc a b, Aglob r = A r := fun r hr ↦ by
    dsimp only [Aglob]; rw [min_eq_right hr.2, max_eq_right hr.1]
  let αglob : ℝ → ℝ := fun s ↦ ∫ r in s..b, Aglob r
  have hαglob_deriv : ∀ s : ℝ, HasDerivAt αglob (-Aglob s) s := fun s ↦ by
    have heq : αglob = fun y ↦ -∫ r in b..y, Aglob r := by ext y; exact integral_symm b y
    rw [heq]
    exact (integral_hasDerivAt_right (hAglob_cont.intervalIntegrable b s)
      (hAglob_cont.stronglyMeasurableAtFilter _ _) hAglob_cont.continuousAt).neg
  have hαglob_eq : ∀ s ∈ Icc a b, αglob s = renewalTailKernel A b s := fun s hs ↦ by
    dsimp only [renewalTailKernel]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hs.2] at hr; exact hAglob_eq r ⟨hs.1.trans hr.1, hr.2⟩
  let gglob : ℝ → ℝ := fun u ↦ g (max (t - b - 1) (min (t - a + 1) u))
  have hgglob_cont : Continuous gglob :=
    hg_cont.comp_continuous (by fun_prop)
      fun _ ↦ ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hgglob_eq : ∀ u ∈ Icc (t - b - 1) (t - a + 1), gglob u = g u := fun u hu ↦ by
    dsimp only [gglob]; rw [min_eq_right hu.2, max_eq_right hu.1]
  let F : ℝ → ℝ → ℝ := fun u x ↦ αglob (x - u) * gglob u
  let Ft : ℝ → ℝ → ℝ := fun u x ↦ -Aglob (x - u) * gglob u
  have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn
    (F := F) (Ft := Ft) (r := fun x ↦ x - b) (s := fun x ↦ x - a)
    (A := t - b - 1) (B := t - a + 1) (δ := 1) (t₀ := t) zero_lt_one
    (((continuous_iff_continuousAt.mpr fun s ↦ (hαglob_deriv s).continuousAt).comp
      (continuous_snd.sub continuous_fst)).mul (hgglob_cont.comp continuous_fst)).continuousOn
    (((hAglob_cont.comp (continuous_snd.sub continuous_fst)).neg).mul
      (hgglob_cont.comp continuous_fst)).continuousOn
    (fun u _ x _ ↦ by
      have hd1 : HasDerivAt (fun y ↦ αglob (y - u)) (-Aglob (x - u)) x := by
        simpa only [Function.comp_def, id_eq, mul_one] using
          (hαglob_deriv (x - u)).comp x ((hasDerivAt_id x).sub_const u)
      simpa only [F, Ft] using hd1.mul_const (gglob u))
    (Filter.eventually_of_mem (Icc_mem_nhds (by linarith : t - 1 < t) (lt_add_one t)) fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    (Filter.eventually_of_mem (Icc_mem_nhds (by linarith : t - 1 < t) (lt_add_one t)) fun x hx ↦
      ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    ((hasDerivAt_id t).sub_const b) ((hasDerivAt_id t).sub_const a)
  have hfn_ev : (fun x ↦ ∫ τ in a..b, renewalTailKernel A b τ * g (x - τ)) =ᶠ[𝓝 t]
      (fun x ↦ ∫ u in (x - b)..(x - a), F u x) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhds (sub_one_lt t) (lt_add_one t)) fun x hx ↦ ?_
    dsimp only
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ renewalTailKernel A b (x - u) * g u) x (a := a) (b := b)
    simp only [sub_sub_cancel] at hcomp; rw [hcomp]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by linarith)] at hu; dsimp only [F]
    rw [hαglob_eq (x - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩,
      hgglob_eq u ⟨by linarith [hx.1, hu.1], by linarith [hx.2, hu.2]⟩]
  refine (hleib.congr_of_eventuallyEq hfn_ev).congr_deriv ?_
  have hcomp_int : (∫ u in (t - b)..(t - a), Ft u t) = -∫ τ in a..b, A τ * g (t - τ) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u ↦ -A (t - u) * g u) t (a := a) (b := b)
    simp only [sub_sub_cancel] at hcomp
    have hcongr : EqOn (fun u ↦ Ft u t) (fun u ↦ -A (t - u) * g u)
        (uIcc (t - b) (t - a)) := fun u hu ↦ by
      rw [uIcc_of_le (by linarith)] at hu; dsimp only [Ft]
      rw [hAglob_eq (t - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩,
        hgglob_eq u ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    rw [intervalIntegral.integral_congr hcongr, ← hcomp, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  dsimp only [F]
  rw [show t - (t - a) = a by ring, show t - (t - b) = b by ring,
    hαglob_eq a ⟨le_rfl, hab⟩, hgglob_eq (t - a) ⟨by linarith, by linarith⟩,
    show αglob b = 0 by simp [αglob], hcomp_int]
  ring

private lemma hasDerivAt_volterraLyapunov_split {A₁ A₂ S F : ℝ → ℝ}
    {τ₁ τBar r μ₁ SStar FStar t : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₁Bar : τ₁ ≤ τBar) (hSStar : 0 < SStar) (hFStar : 0 < FStar)
    (hA₁_cont : ContinuousOn A₁ (Icc 0 τ₁)) (hA₁_supp : ∀ s ∈ Ioc τ₁ τBar, A₁ s = 0)
    (hA₂_cont : ContinuousOn A₂ (Icc 0 τBar))
    (hS_cont : ContinuousOn S (Icc (t - τBar - 1) (t + 1)))
    (hF_cont : ContinuousOn F (Icc (t - τBar - 1) (t + 1)))
    (hpos : ∀ u ∈ Icc (t - τBar - 1) (t + 1), 0 < S u ∧ 0 < F u)
    (hS_deriv : HasDerivAt S (r - μ₁ * S t - S t * F t) t)
    (hF_eq : F t = ∫ τ in (0 : ℝ)..τBar, (A₁ τ + A₂ τ) * S (t - τ) * F (t - τ))
    (hnorm : SStar * ∫ τ in (0 : ℝ)..τBar, (A₁ τ + A₂ τ) = 1)
    (hr : r = μ₁ * SStar + SStar * FStar) :
    HasDerivAt (volterraLyapunov (fun s ↦ A₁ s + A₂ s) τBar SStar FStar S F)
      (-μ₁ * (S t - SStar) ^ 2 / S t - SStar * FStar * volterraPhi (SStar / S t) -
        SStar ^ 2 * FStar * ∫ τ in (0 : ℝ)..τBar,
          (A₁ τ + A₂ τ) * volterraPhi (S (t - τ) * F (t - τ) / (SStar * F t))) t := by
  let A : ℝ → ℝ := fun s ↦ A₁ s + A₂ s
  let g : ℝ → ℝ := fun u ↦ volterraPhi (S u * F u / (SStar * FStar))
  have ht_mem : t ∈ Icc (t - τBar - 1) (t + 1) := ⟨by linarith [hτ₁.trans hτ₁Bar], by linarith⟩
  have hSt_pos : 0 < S t := (hpos t ht_mem).1
  have hFt_pos : 0 < F t := (hpos t ht_mem).2
  have hSF_div_cont : ContinuousOn (fun u ↦ S u * F u / (SStar * FStar))
      (Icc (t - τBar - 1) (t + 1)) :=
    (hS_cont.mul hF_cont).div_const (SStar * FStar)
  have hg_cont : ContinuousOn g (Icc (t - τBar - 1) (t + 1)) := fun u hu ↦
    (hasDerivAt_volterraPhi (div_pos (mul_pos (hpos u hu).1 (hpos u hu).2)
      (mul_pos hSStar hFStar))).continuousAt.comp_continuousWithinAt
      (f := fun u ↦ S u * F u / (SStar * FStar)) (hSF_div_cont u hu)
  have hA₁_int : IntervalIntegrable A₁ volume 0 τBar := by
    simpa only [mul_one] using intervalIntegrable_piece_mul' (h := fun _ ↦ 1) hτ₁ hτ₁Bar
      hA₁_cont hA₁_supp continuousOn_const
  have hA₂_int : IntervalIntegrable A₂ volume 0 τBar := by
    have hc : ContinuousOn A₂ (uIcc 0 τBar) := by rw [uIcc_of_le (hτ₁.trans hτ₁Bar)]; exact hA₂_cont
    exact hc.intervalIntegrable
  have htail_supp : ∀ τ ∈ Ioc τ₁ τBar, renewalTailKernel A₁ τ₁ τ = 0 := fun τ hτ ↦ by
    dsimp only [renewalTailKernel]
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hτ.1.le]
    exact neg_eq_zero.mpr (setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦
      hA₁_supp s ⟨hs.1, hs.2.trans hτ.2⟩)
  have htail_split : ∀ τ ∈ Icc 0 τBar,
      renewalTailKernel A τBar τ = renewalTailKernel A₁ τ₁ τ + renewalTailKernel A₂ τBar τ := by
    intro τ hτ
    have h0B : (0 : ℝ) ≤ τBar := hτ₁.trans hτ₁Bar
    have hsubB : uIcc τ τBar ⊆ uIcc 0 τBar := by
      rw [uIcc_of_le hτ.2, uIcc_of_le h0B]; exact Icc_subset_Icc_left hτ.1
    dsimp only [renewalTailKernel]
    rw [intervalIntegral.integral_add (hA₁_int.mono_set hsubB) (hA₂_int.mono_set hsubB)]
    congr 1
    by_cases hle : τ ≤ τ₁
    · have hsub1 : uIcc τ τ₁ ⊆ uIcc 0 τBar := by
        rw [uIcc_of_le hle, uIcc_of_le h0B]; exact Icc_subset_Icc hτ.1 hτ₁Bar
      have hsub2 : uIcc τ₁ τBar ⊆ uIcc 0 τBar := by
        rw [uIcc_of_le hτ₁Bar, uIcc_of_le h0B]; exact Icc_subset_Icc_left hτ₁
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hA₁_int.mono_set hsub1) (hA₁_int.mono_set hsub2),
        intervalIntegral.integral_of_le hτ₁Bar,
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ hA₁_supp s hs, add_zero]
    · rw [not_le] at hle
      rw [intervalIntegral.integral_of_le hτ.2,
        setIntegral_eq_zero_of_forall_eq_zero fun (s : ℝ) (hs : s ∈ Ioc τ τBar) ↦
          hA₁_supp s ⟨hle.trans hs.1, hs.2⟩]
      simpa [renewalTailKernel] using (htail_supp τ ⟨hle, hτ.2⟩).symm
  have hgx_cont : ∀ x ∈ Ioo (t - 1) (t + 1), ContinuousOn (fun τ ↦ g (x - τ)) (Icc 0 τBar) :=
    fun x hx ↦ continuousOn_shift_sub' x hg_cont
      fun τ hτ ↦ ⟨by linarith [hx.1, hτ.2], by linarith [hx.2, hτ.1]⟩
  have hgt_cont : ContinuousOn (fun τ ↦ g (t - τ)) (Icc 0 τBar) :=
    hgx_cont t ⟨sub_one_lt t, lt_add_one t⟩
  have hconv1 : HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..τBar, renewalTailKernel A₁ τ₁ τ * g (x - τ))
      (renewalTailKernel A₁ τ₁ 0 * g t - ∫ τ in (0 : ℝ)..τBar, A₁ τ * g (t - τ)) t := by
    have hev : (fun x ↦ ∫ τ in (0 : ℝ)..τBar, renewalTailKernel A₁ τ₁ τ * g (x - τ)) =ᶠ[𝓝 t]
        (fun x ↦ ∫ τ in (0 : ℝ)..τ₁, renewalTailKernel A₁ τ₁ τ * g (x - τ)) :=
      Filter.eventually_of_mem (Ioo_mem_nhds (sub_one_lt t) (lt_add_one t)) fun x hx ↦
        integral_piece_eq' hτ₁ hτ₁Bar (continuousOn_tail_of_continuousOn hτ₁ hA₁_cont) htail_supp
          (hgx_cont x hx)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    rw [integral_piece_eq' hτ₁ hτ₁Bar hA₁_cont hA₁_supp hgt_cont]
    have hg1 : ContinuousOn g (Icc (t - τ₁ - 1) (t - 0 + 1)) :=
      hg_cont.mono (Icc_subset_Icc (by linarith [hτ₁Bar]) (by linarith))
    simpa only [sub_zero] using hasDerivAt_conv_antideriv_cont hτ₁ hA₁_cont hg1
  have hconv2 : HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..τBar, renewalTailKernel A₂ τBar τ * g (x - τ))
      (renewalTailKernel A₂ τBar 0 * g t - ∫ τ in (0 : ℝ)..τBar, A₂ τ * g (t - τ)) t := by
    have hg2 : ContinuousOn g (Icc (t - τBar - 1) (t - 0 + 1)) := by
      simpa only [sub_zero] using hg_cont
    simpa only [sub_zero] using hasDerivAt_conv_antideriv_cont (hτ₁.trans hτ₁Bar) hA₂_cont hg2
  have hV1 : HasDerivAt (fun x ↦ SStar * volterraPhi (S x / SStar))
      ((1 - SStar / S t) * (r - μ₁ * S t - S t * F t)) t := by
    refine (((hasDerivAt_volterraPhi (div_pos hSt_pos hSStar)).comp t
      (hS_deriv.div_const SStar)).const_mul SStar).congr_deriv ?_
    have h1 : S t ≠ 0 := hSt_pos.ne'; have h2 : SStar ≠ 0 := hSStar.ne'
    field_simp [h1, h2]
  have hi_split : ∀ h : ℝ → ℝ, ContinuousOn h (Icc 0 τBar) →
      IntervalIntegrable (fun τ ↦ A τ * h τ) volume 0 τBar := fun h hh ↦
    ((intervalIntegrable_piece_mul' hτ₁ hτ₁Bar hA₁_cont hA₁_supp hh).add
      (by have hc : ContinuousOn (fun τ ↦ A₂ τ * h τ) (uIcc 0 τBar) := by
            rw [uIcc_of_le (hτ₁.trans hτ₁Bar)]; exact hA₂_cont.mul hh
          exact hc.intervalIntegrable)).congr fun _ _ ↦ by dsimp only [A]; ring
  have hV2 : HasDerivAt
      (fun x ↦ SStar ^ 2 * FStar * ∫ τ in (0 : ℝ)..τBar, renewalTailKernel A τBar τ * g (x - τ))
      (SStar ^ 2 * FStar * ((∫ τ in (0 : ℝ)..τBar, A τ) * g t -
        ∫ τ in (0 : ℝ)..τBar, A τ * g (t - τ))) t := by
    have hev_fn :
        (fun x ↦ SStar ^ 2 * FStar *
          ∫ τ in (0 : ℝ)..τBar, renewalTailKernel A τBar τ * g (x - τ)) =ᶠ[𝓝 t]
        (fun x ↦ SStar ^ 2 * FStar *
          ((∫ τ in (0 : ℝ)..τBar, renewalTailKernel A₁ τ₁ τ * g (x - τ)) +
            ∫ τ in (0 : ℝ)..τBar, renewalTailKernel A₂ τBar τ * g (x - τ))) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (sub_one_lt t) (lt_add_one t)) fun x hx ↦ ?_
      dsimp only; congr 1
      have hi1 := intervalIntegrable_piece_mul' hτ₁ hτ₁Bar
        (continuousOn_tail_of_continuousOn hτ₁ hA₁_cont) htail_supp (hgx_cont x hx)
      have hi2 : IntervalIntegrable (fun τ ↦ renewalTailKernel A₂ τBar τ * g (x - τ))
          volume 0 τBar := by
        have hc : ContinuousOn (fun τ ↦ renewalTailKernel A₂ τBar τ * g (x - τ)) (uIcc 0 τBar) := by
          rw [uIcc_of_le (hτ₁.trans hτ₁Bar)]
          exact (continuousOn_tail_of_continuousOn (hτ₁.trans hτ₁Bar) hA₂_cont).mul (hgx_cont x hx)
        exact hc.intervalIntegrable
      exact (intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le (hτ₁.trans hτ₁Bar)] at hτ; rw [htail_split τ hτ, add_mul]).trans
        (intervalIntegral.integral_add hi1 hi2)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev_fn
    refine ((hconv1.add hconv2).const_mul (SStar ^ 2 * FStar)).congr_deriv ?_
    have hi2 : IntervalIntegrable (fun τ ↦ A₂ τ * g (t - τ)) volume 0 τBar := by
      have hc : ContinuousOn (fun τ ↦ A₂ τ * g (t - τ)) (uIcc 0 τBar) := by
        rw [uIcc_of_le (hτ₁.trans hτ₁Bar)]; exact hA₂_cont.mul hgt_cont
      exact hc.intervalIntegrable
    have hA_int : (∫ τ in (0 : ℝ)..τBar, A τ * g (t - τ)) =
        (∫ τ in (0 : ℝ)..τBar, A₁ τ * g (t - τ)) + ∫ τ in (0 : ℝ)..τBar, A₂ τ * g (t - τ) :=
      (intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [A]; ring).trans
        (intervalIntegral.integral_add
          (intervalIntegrable_piece_mul' hτ₁ hτ₁Bar hA₁_cont hA₁_supp hgt_cont) hi2)
    have htail0 : renewalTailKernel A₁ τ₁ 0 + renewalTailKernel A₂ τBar 0 =
        ∫ τ in (0 : ℝ)..τBar, A τ := by
      simpa only [renewalTailKernel] using (htail_split 0 ⟨le_rfl, hτ₁.trans hτ₁Bar⟩).symm
    rw [hA_int, ← htail0]; ring
  unfold volterraLyapunov
  refine (hV1.add hV2).congr_deriv ?_
  have hSFt_cont : ContinuousOn (fun τ ↦ S (t - τ) * F (t - τ) / (SStar * F t)) (Icc 0 τBar) :=
    continuousOn_shift_sub' t ((hS_cont.mul hF_cont).div_const (SStar * F t)) fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hg2t_cont : ContinuousOn (fun τ ↦ volterraPhi (S (t - τ) * F (t - τ) / (SStar * F t)))
      (Icc 0 τBar) := by
    intro τ hτ
    have hu : t - τ ∈ Icc (t - τBar - 1) (t + 1) := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hpos_val : 0 < S (t - τ) * F (t - τ) / (SStar * F t) :=
      div_pos (mul_pos (hpos (t - τ) hu).1 (hpos (t - τ) hu).2) (mul_pos hSStar hFt_pos)
    have hphi_cont : ContinuousAt volterraPhi (S (t - τ) * F (t - τ) / (SStar * F t)) :=
      (hasDerivAt_volterraPhi hpos_val).continuousAt
    exact hphi_cont.comp_continuousWithinAt
      (f := fun τ ↦ S (t - τ) * F (t - τ) / (SStar * F t)) (hSFt_cont τ hτ)
  have hHt_cont : ContinuousOn (fun τ ↦ S (t - τ) * F (t - τ)) (Icc 0 τBar) :=
    continuousOn_shift_sub' t (hS_cont.mul hF_cont) fun τ hτ ↦
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
  have hint_diff :
      (∫ τ in (0 : ℝ)..τBar, A τ * g (t - τ)) -
        (∫ τ in (0 : ℝ)..τBar, A τ * volterraPhi (S (t - τ) * F (t - τ) / (SStar * F t))) =
      F t / (SStar * FStar) - F t / (SStar * F t) -
        (∫ τ in (0 : ℝ)..τBar, A τ) * Real.log (F t / FStar) := by
    rw [← intervalIntegral.integral_sub (hi_split _ hgt_cont) (hi_split _ hg2t_cont)]
    have hcongr : EqOn (fun τ ↦ A τ * g (t - τ) -
          A τ * volterraPhi (S (t - τ) * F (t - τ) / (SStar * F t)))
        (fun τ ↦ (A τ * (S (t - τ) * F (t - τ))) / (SStar * FStar) -
          (A τ * (S (t - τ) * F (t - τ))) / (SStar * F t) -
          A τ * Real.log (F t / FStar)) (uIcc 0 τBar) := fun τ hτ ↦ by
      rw [uIcc_of_le (hτ₁.trans hτ₁Bar)] at hτ
      have hu : t - τ ∈ Icc (t - τBar - 1) (t + 1) := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have hH_pos : 0 < S (t - τ) * F (t - τ) := mul_pos (hpos _ hu).1 (hpos _ hu).2
      dsimp only [g, volterraPhi]
      rw [Real.log_div hH_pos.ne' (mul_pos hSStar hFStar).ne',
        Real.log_div hH_pos.ne' (mul_pos hSStar hFt_pos).ne',
        Real.log_mul hSStar.ne' hFStar.ne', Real.log_mul hSStar.ne' hFt_pos.ne',
        Real.log_div hFt_pos.ne' hFStar.ne']
      ring
    have hi_H := hi_split _ hHt_cont
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_sub ((hi_H.div_const _).sub (hi_H.div_const _))
        ((hA₁_int.add hA₂_int).mul_const _),
      intervalIntegral.integral_sub (hi_H.div_const _) (hi_H.div_const _),
      intervalIntegral.integral_div, intervalIntegral.integral_div,
      intervalIntegral.integral_mul_const]
    have hFeq' : (∫ τ in (0 : ℝ)..τBar, A τ * (S (t - τ) * F (t - τ))) = F t := by
      rw [hF_eq]; exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [A]; ring
    rw [hFeq']
  have hgt_exp : g t = (S t * F t) / (SStar * FStar) - 1 -
      Real.log (S t / SStar) - Real.log (F t / FStar) := by
    dsimp only [g, volterraPhi]
    rw [show S t * F t / (SStar * FStar) = (S t / SStar) * (F t / FStar) by ring,
      Real.log_mul (div_pos hSt_pos hSStar).ne' (div_pos hFt_pos hFStar).ne']
    ring
  have hphi_inv : volterraPhi (SStar / S t) = SStar / S t - 1 + Real.log (S t / SStar) := by
    dsimp only [volterraPhi]
    rw [show SStar / S t = (S t / SStar)⁻¹ by field_simp [hSt_pos.ne', hSStar.ne'], Real.log_inv]
    ring
  have hSt_ne : S t ≠ 0 := hSt_pos.ne'; have hFt_ne : F t ≠ 0 := hFt_pos.ne'
  have hSS_ne : SStar ≠ 0 := hSStar.ne'; have hFS_ne : FStar ≠ 0 := hFStar.ne'
  have hnorm' : SStar * ∫ τ in (0 : ℝ)..τBar, A τ = 1 := hnorm
  have hsplit_term : (∫ τ in (0 : ℝ)..τBar, A τ) * g t - ∫ τ in (0 : ℝ)..τBar, A τ * g (t - τ) =
      (∫ τ in (0 : ℝ)..τBar, A τ) * g t -
        ((∫ τ in (0 : ℝ)..τBar, A τ * g (t - τ)) -
          ∫ τ in (0 : ℝ)..τBar, A τ * volterraPhi (S (t - τ) * F (t - τ) / (SStar * F t))) -
        ∫ τ in (0 : ℝ)..τBar, A τ * volterraPhi (S (t - τ) * F (t - τ) / (SStar * F t)) := by ring
  rw [hsplit_term, hint_diff, hgt_exp, hr, hphi_inv]
  have hmain : SStar ^ 2 * FStar * ((∫ τ in (0 : ℝ)..τBar, A τ) *
      (S t * F t / (SStar * FStar) - 1 - Real.log (S t / SStar) - Real.log (F t / FStar)) -
      (F t / (SStar * FStar) - F t / (SStar * F t) -
        (∫ τ in (0 : ℝ)..τBar, A τ) * Real.log (F t / FStar))) =
      (SStar * ∫ τ in (0 : ℝ)..τBar, A τ) *
        (S t * F t - SStar * FStar - SStar * FStar * Real.log (S t / SStar)) -
        SStar * F t + SStar * FStar := by
    field_simp [hSS_ne, hFS_ne, hFt_ne]; ring
  have h1st : (1 - SStar / S t) * (μ₁ * SStar + SStar * FStar - μ₁ * S t - S t * F t) +
      (1 * (S t * F t - SStar * FStar - SStar * FStar * Real.log (S t / SStar)) -
        SStar * F t + SStar * FStar) =
      -μ₁ * (S t - SStar) ^ 2 / S t -
        SStar * FStar * (SStar / S t - 1 + Real.log (S t / SStar)) := by
    apply mul_right_cancel₀ hSt_ne
    calc ((1 - SStar / S t) * (μ₁ * SStar + SStar * FStar - μ₁ * S t - S t * F t) +
          (1 * (S t * F t - SStar * FStar - SStar * FStar * Real.log (S t / SStar)) -
            SStar * F t + SStar * FStar)) * S t
        = (S t - SStar) * (μ₁ * SStar + SStar * FStar - μ₁ * S t - S t * F t) +
            S t * (S t * F t - SStar * FStar - SStar * FStar * Real.log (S t / SStar) -
              SStar * F t + SStar * FStar) := by field_simp [hSt_ne]
      _ = (-μ₁ * (S t - SStar) ^ 2 / S t -
            SStar * FStar * (SStar / S t - 1 + Real.log (S t / SStar))) * S t := by
          field_simp [hSt_ne]; ring
  calc (1 - SStar / S t) * (μ₁ * SStar + SStar * FStar - μ₁ * S t - S t * F t) +
        SStar ^ 2 * FStar * ((∫ τ in (0 : ℝ)..τBar, A τ) *
          (S t * F t / (SStar * FStar) - 1 - Real.log (S t / SStar) - Real.log (F t / FStar)) -
          (F t / (SStar * FStar) - F t / (SStar * F t) -
            (∫ τ in (0 : ℝ)..τBar, A τ) * Real.log (F t / FStar)) -
          ∫ τ in (0 : ℝ)..τBar, A τ * volterraPhi (S (t - τ) * F (t - τ) / (SStar * F t)))
      = ((1 - SStar / S t) * (μ₁ * SStar + SStar * FStar - μ₁ * S t - S t * F t) +
          (1 * (S t * F t - SStar * FStar - SStar * FStar * Real.log (S t / SStar)) -
            SStar * F t + SStar * FStar)) -
          SStar ^ 2 * FStar * ∫ τ in (0 : ℝ)..τBar,
            A τ * volterraPhi (S (t - τ) * F (t - τ) / (SStar * F t)) := by
          rw [mul_sub (SStar ^ 2 * FStar), hmain, hnorm']; ring
    _ = -μ₁ * (S t - SStar) ^ 2 / S t -
          SStar * FStar * (SStar / S t - 1 + Real.log (S t / SStar)) -
          SStar ^ 2 * FStar * ∫ τ in (0 : ℝ)..τBar,
            A τ * volterraPhi (S (t - τ) * F (t - τ) / (SStar * F t)) := by rw [h1st]

/-- **Exact Volterra Lyapunov dissipation identity (Meehan--Calsina--Trawicki 2019)**: along a
positive solution of $S'(t) = r - \mu_1 S(t) - S(t) F(t)$,
$F(t) = \int_0^{\bar{\tau}} A(\tau) S(t-\tau) F(t-\tau)\,\mathrm{d}\tau$ with
$S^* \int_0^{\bar{\tau}} A(\tau)\,\mathrm{d}\tau = 1$ and $r = \mu_1 S^* + S^* F^*$. -/
theorem hasDerivAt_volterraLyapunov {A S F : ℝ → ℝ} {τBar r μ₁ SStar FStar t : ℝ}
    (hτ : 0 ≤ τBar) (hSStar : 0 < SStar) (hFStar : 0 < FStar)
    (hA_cont : ContinuousOn A (Icc 0 τBar))
    (hS_cont : ContinuousOn S (Icc (t - τBar - 1) (t + 1)))
    (hF_cont : ContinuousOn F (Icc (t - τBar - 1) (t + 1)))
    (hpos : ∀ u ∈ Icc (t - τBar - 1) (t + 1), 0 < S u ∧ 0 < F u)
    (hS_deriv : HasDerivAt S (r - μ₁ * S t - S t * F t) t)
    (hF_eq : F t = ∫ τ in (0 : ℝ)..τBar, A τ * S (t - τ) * F (t - τ))
    (hnorm : SStar * ∫ τ in (0 : ℝ)..τBar, A τ = 1)
    (hr : r = μ₁ * SStar + SStar * FStar) :
    HasDerivAt (volterraLyapunov A τBar SStar FStar S F)
      (-μ₁ * (S t - SStar) ^ 2 / S t - SStar * FStar * volterraPhi (SStar / S t) -
        SStar ^ 2 * FStar * ∫ τ in (0 : ℝ)..τBar,
          A τ * volterraPhi (S (t - τ) * F (t - τ) / (SStar * F t))) t := by
  simpa only [zero_add] using hasDerivAt_volterraLyapunov_split (A₁ := fun _ ↦ 0) (A₂ := A)
    (τ₁ := 0) le_rfl hτ hSStar hFStar continuousOn_const (fun _ _ ↦ rfl) hA_cont
    hS_cont hF_cont hpos hS_deriv (by simpa only [zero_add] using hF_eq)
    (by simpa only [zero_add] using hnorm) hr

/-- Nonpositivity of the Volterra Lyapunov derivative when `0 ≤ μ₁` and `0 ≤ A` on `[0, τBar]`. -/
theorem hasDerivAt_volterraLyapunov_le_zero {A S F : ℝ → ℝ} {τBar μ₁ SStar FStar t : ℝ}
    (hτ : 0 ≤ τBar) (hμ₁ : 0 ≤ μ₁) (hSStar : 0 < SStar) (hFStar : 0 < FStar)
    (hA_nn : ∀ τ ∈ Icc 0 τBar, 0 ≤ A τ)
    (hpos : ∀ u ∈ Icc (t - τBar) t, 0 < S u ∧ 0 < F u) :
    -μ₁ * (S t - SStar) ^ 2 / S t - SStar * FStar * volterraPhi (SStar / S t) -
      SStar ^ 2 * FStar * ∫ τ in (0 : ℝ)..τBar,
        A τ * volterraPhi (S (t - τ) * F (t - τ) / (SStar * F t)) ≤ 0 := by
  have hSt_pos : 0 < S t := (hpos t ⟨by linarith, le_rfl⟩).1
  have hFt_pos : 0 < F t := (hpos t ⟨by linarith, le_rfl⟩).2
  have h1 : 0 ≤ μ₁ * (S t - SStar) ^ 2 / S t := div_nonneg (mul_nonneg hμ₁ (sq_nonneg _)) hSt_pos.le
  have h2 : 0 ≤ SStar * FStar * volterraPhi (SStar / S t) :=
    mul_nonneg (mul_nonneg hSStar.le hFStar.le) (volterraPhi_nonneg (div_pos hSStar hSt_pos))
  have h3 : 0 ≤ SStar ^ 2 * FStar * ∫ τ in (0 : ℝ)..τBar,
      A τ * volterraPhi (S (t - τ) * F (t - τ) / (SStar * F t)) :=
    mul_nonneg (mul_nonneg (sq_nonneg SStar) hFStar.le)
      (intervalIntegral.integral_nonneg hτ fun τ hτ_mem ↦
        mul_nonneg (hA_nn τ hτ_mem) (volterraPhi_nonneg (div_pos
        (mul_pos (hpos _ ⟨by linarith [hτ_mem.2], by linarith [hτ_mem.1]⟩).1
          (hpos _ ⟨by linarith [hτ_mem.2], by linarith [hτ_mem.1]⟩).2)
        (mul_pos hSStar hFt_pos))))
  linarith [show -μ₁ * (S t - SStar) ^ 2 / S t = -(μ₁ * (S t - SStar) ^ 2 / S t) by ring]

/-! ## 2. Global Convergence for the Volterra Renewal System -/

private lemma uniformContinuousOn_conv_piece {A H : ℝ → ℝ} {a b t₀ : ℝ} (hab : a ≤ b)
    (hA_cont : ContinuousOn A (Icc a b)) (hH_cont : ContinuousOn H (Ici (t₀ - b)))
    {MH : ℝ} (hMH : ∀ u ≥ t₀ - b, ‖H u‖ ≤ MH) :
    UniformContinuousOn (fun t ↦ ∫ τ in a..b, A τ * H (t - τ)) (Ici t₀) := by
  obtain ⟨τ₀, _, hτ₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab⟩
    (continuous_norm.comp_continuousOn hA_cont)
  let MA := ‖A τ₀‖
  have hMA : ∀ τ ∈ Icc a b, ‖A τ‖ ≤ MA := fun τ hτ ↦ isMaxOn_iff.mp hτ₀ τ hτ
  have hMH_nn : 0 ≤ MH := (norm_nonneg (H (t₀ - b))).trans (hMH (t₀ - b) le_rfl)
  have hMA_nn : 0 ≤ MA := norm_nonneg _
  rw [Metric.uniformContinuousOn_iff]; intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hA_cont)
    (ε / (3 * (b - a + 1) * (MH + 1))) (div_pos hε (by positivity))
  let δ₂ : ℝ := ε / (3 * (MA + 1) * (MH + 1))
  have hM1 : 0 < (MA + 1) * (MH + 1) := by positivity
  refine ⟨min δ₁ (min δ₂ (b - a + 1)), lt_min hδ₁_pos (lt_min (by positivity) (by linarith)),
    fun x hx y hy hxy ↦ ?_⟩
  have hord : ∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ ≤ t₂ → t₂ - t₁ < min δ₁ (min δ₂ (b - a + 1)) →
      ‖(∫ τ in a..b, A τ * H (t₂ - τ)) - ∫ τ in a..b, A τ * H (t₁ - τ)‖ < ε := by
    intro t₁ t₂ ht₁ hle hdt
    have hdt2 : t₂ - t₁ < δ₂ := hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    rcases le_total (b - a) (t₂ - t₁) with hbig | hsmall
    · have hb_each : ∀ t ≥ t₀, ‖∫ τ in a..b, A τ * H (t - τ)‖ ≤ MA * MH * (b - a) := fun t ht ↦ by
        calc ‖∫ τ in a..b, A τ * H (t - τ)‖
            ≤ (MA * MH) * |b - a| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
                rw [uIoc_of_le hab] at hτ; rw [norm_mul]
                exact mul_le_mul (hMA τ (Ioc_subset_Icc_self hτ))
                  (hMH (t - τ) (by linarith [hτ.2])) (norm_nonneg _) (norm_nonneg _)
          _ = MA * MH * (b - a) := by rw [abs_of_nonneg (sub_nonneg.mpr hab)]
      have hba_lt : MA * MH * (b - a) < ε / 3 := by
        calc MA * MH * (b - a) ≤ (MA + 1) * (MH + 1) * (t₂ - t₁) := by
              nlinarith [sub_nonneg.mpr hab]
          _ < (MA + 1) * (MH + 1) * δ₂ := mul_lt_mul_of_pos_left hdt2 hM1
          _ = ε / 3 := by dsimp [δ₂]; field_simp [hM1.ne']
      calc ‖(∫ τ in a..b, A τ * H (t₂ - τ)) - ∫ τ in a..b, A τ * H (t₁ - τ)‖
          ≤ ‖∫ τ in a..b, A τ * H (t₂ - τ)‖ + ‖∫ τ in a..b, A τ * H (t₁ - τ)‖ := norm_sub_le _ _
        _ < ε := by linarith [hb_each t₂ (ht₁.trans hle), hb_each t₁ ht₁]
    · have hrew : ∀ t ≥ t₀,
          (∫ τ in a..b, A τ * H (t - τ)) = ∫ u in (t - b)..(t - a), A (t - u) * H u := by
        intro t _
        have hcomp := intervalIntegral.integral_comp_sub_left
          (fun u ↦ A (t - u) * H u) t (a := a) (b := b)
        simp only [sub_sub_cancel] at hcomp; exact hcomp
      rw [hrew t₂ (ht₁.trans hle), hrew t₁ ht₁]
      have hint_uv : ∀ t ≥ t₀, ∀ u v, u ∈ Icc (t - b) (t - a) → v ∈ Icc (t - b) (t - a) →
          IntervalIntegrable (fun r ↦ A (t - r) * H r) volume u v := fun t ht u v hu hv ↦ by
        have hsub : uIcc u v ⊆ Icc (t - b) (t - a) := uIcc_subset_Icc hu hv
        exact ((continuousOn_shift_sub' t hA_cont fun r hr ↦
          ⟨by linarith [(hsub hr).2], by linarith [(hsub hr).1]⟩).mul
          (hH_cont.mono fun r hr ↦ show t₀ - b ≤ r by linarith [(hsub hr).1])).intervalIntegrable
      have h2a := intervalIntegral.integral_add_adjacent_intervals
        (hint_uv t₂ (ht₁.trans hle) (t₂ - b) (t₁ - a)
          ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩)
        (hint_uv t₂ (ht₁.trans hle) (t₁ - a) (t₂ - a)
          ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩)
      have h1a := intervalIntegral.integral_add_adjacent_intervals
        (hint_uv t₁ ht₁ (t₁ - b) (t₂ - b) ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩)
        (hint_uv t₁ ht₁ (t₂ - b) (t₁ - a) ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩)
      have hdiff := intervalIntegral.integral_sub
        (hint_uv t₂ (ht₁.trans hle) (t₂ - b) (t₁ - a)
          ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩)
        (hint_uv t₁ ht₁ (t₂ - b) (t₁ - a) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩)
      have hb_end : ∀ t s c, t₀ ≤ t → s ∈ Icc (t - b) (t - a) → c ∈ Icc (t - b) (t - a) →
          s ≤ c → c - s = t₂ - t₁ → ‖∫ u in s..c, A (t - u) * H u‖ < ε / 3 := by
        intro t s c ht hs hc hsc hlen
        calc ‖∫ u in s..c, A (t - u) * H u‖
            ≤ (MA * MH) * |c - s| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
                rw [uIoc_of_le hsc] at hu; rw [norm_mul]
                exact mul_le_mul (hMA _ ⟨by linarith [hu.2, hc.2], by linarith [hu.1, hs.1]⟩)
                  (hMH u (by linarith [hu.1, hs.1])) (norm_nonneg _) (norm_nonneg _)
          _ = MA * MH * (t₂ - t₁) := by rw [hlen, abs_of_nonneg (sub_nonneg.mpr hle)]
          _ ≤ (MA + 1) * (MH + 1) * (t₂ - t₁) := by nlinarith [sub_nonneg.mpr hle]
          _ < (MA + 1) * (MH + 1) * δ₂ := mul_lt_mul_of_pos_left hdt2 hM1
          _ = ε / 3 := by dsimp [δ₂]; field_simp [hM1.ne']
      have hb1 := hb_end t₂ (t₁ - a) (t₂ - a) (ht₁.trans hle)
        ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith) (by ring)
      have hb2 := hb_end t₁ (t₁ - b) (t₂ - b) ht₁
        ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith) (by ring)
      let η := ε / (3 * (b - a + 1) * (MH + 1))
      have hb3 : ‖∫ u in (t₂ - b)..(t₁ - a), (A (t₂ - u) - A (t₁ - u)) * H u‖ < ε / 3 := by
        have hlen : |(t₁ - a) - (t₂ - b)| ≤ b - a := by
          rw [abs_of_nonneg (by linarith)]; linarith
        calc ‖∫ u in (t₂ - b)..(t₁ - a), (A (t₂ - u) - A (t₁ - u)) * H u‖
            ≤ (η * MH) * |(t₁ - a) - (t₂ - b)| :=
              intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
                rw [uIoc_of_le (by linarith)] at hu
                have hd_dist : dist (t₂ - u) (t₁ - u) < δ₁ := by
                  rw [Real.dist_eq, show (t₂ - u) - (t₁ - u) = t₂ - t₁ by ring,
                    abs_of_nonneg (sub_nonneg.mpr hle)]
                  exact hdt.trans_le (min_le_left _ _)
                rw [norm_mul]
                exact mul_le_mul
                  (Real.dist_eq (A (t₂ - u)) (A (t₁ - u)) ▸ hδ₁ (t₂ - u)
                    ⟨by linarith [hu.2], by linarith [hu.1]⟩ (t₁ - u)
                    ⟨by linarith [hu.2], by linarith [hu.1]⟩ hd_dist).le
                  (hMH u (by linarith [hu.1])) (norm_nonneg _) (by positivity)
          _ ≤ (η * MH) * (b - a) := mul_le_mul_of_nonneg_left hlen (by positivity)
          _ ≤ (η * (MH + 1)) * (b - a) := by
              have hη : 0 ≤ η := by positivity
              nlinarith [sub_nonneg.mpr hab]
          _ < (η * (MH + 1)) * (b - a + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
          _ = ε / 3 := by dsimp [η]; field_simp [(by positivity : 3 * (b - a + 1) * (MH + 1) ≠ 0)]
      have hsplit : (∫ u in (t₂ - b)..(t₂ - a), A (t₂ - u) * H u) -
          (∫ u in (t₁ - b)..(t₁ - a), A (t₁ - u) * H u) =
          (∫ u in (t₁ - a)..(t₂ - a), A (t₂ - u) * H u) -
          (∫ u in (t₁ - b)..(t₂ - b), A (t₁ - u) * H u) +
          ∫ u in (t₂ - b)..(t₁ - a), (A (t₂ - u) - A (t₁ - u)) * H u := by
        rw [← h2a, ← h1a, ← intervalIntegral.integral_congr
          (fun _ _ ↦ by ring : EqOn (fun u ↦ A (t₂ - u) * H u - A (t₁ - u) * H u)
            (fun u ↦ (A (t₂ - u) - A (t₁ - u)) * H u) (uIcc (t₂ - b) (t₁ - a))), hdiff]
        ring
      rw [hsplit]
      linarith [norm_add_le
        ((∫ u in (t₁ - a)..(t₂ - a), A (t₂ - u) * H u) -
          ∫ u in (t₁ - b)..(t₂ - b), A (t₁ - u) * H u)
        (∫ u in (t₂ - b)..(t₁ - a), (A (t₂ - u) - A (t₁ - u)) * H u),
        norm_sub_le (∫ u in (t₁ - a)..(t₂ - a), A (t₂ - u) * H u)
          (∫ u in (t₁ - b)..(t₂ - b), A (t₁ - u) * H u)]
  rcases le_total x y with hle | hle
  · rw [dist_comm, dist_eq_norm]
    exact hord x y hx hle
      (by rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hxy)
  · rw [dist_eq_norm]
    exact hord y x hy hle (by rwa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at hxy)

private lemma tendsto_zero_of_integrableOn_of_uniformContinuousOn {u : ℝ → ℝ} {a : ℝ}
    (hu_int : IntegrableOn u (Ici a) volume) (hu_uc : UniformContinuousOn u (Ici a)) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp hu_uc (ε / 2) (half_pos hε)
  have htail : Tendsto (fun n : ℕ ↦ ∫ x in Ici (max a (n : ℝ)), ‖u x‖) atTop (𝓝 0) := by
    have hL := tendsto_setIntegral_of_antitone (fun _ ↦ measurableSet_Ici)
      (fun m n hmn ↦ Ici_subset_Ici.mpr (max_le_max_left a (Nat.cast_le.mpr hmn)))
      ⟨0, (hu_int.mono_set (Ici_subset_Ici.mpr (le_max_left a _))).norm⟩
    have hinter : (⋂ n : ℕ, Ici (max a (n : ℝ))) = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt x
      have hx' : max a (n : ℝ) ≤ x := mem_iInter.mp hx n
      linarith [le_max_right a (n : ℝ)]
    simpa [hinter] using hL
  obtain ⟨N, hN⟩ := (tendsto_order.1 htail).2 (ε * δ / 4) (by positivity) |>.exists
  refine ⟨max a (N : ℝ), fun t ht ↦ ?_⟩
  by_contra hnot
  have hge : ε ≤ ‖u t‖ := not_lt.mp (by simpa [dist_zero_right] using hnot)
  have hsub : Icc t (t + δ / 2) ⊆ Ici (max a (N : ℝ)) := fun _ hs ↦ ht.trans hs.1
  have hsub_a : Icc t (t + δ / 2) ⊆ Ici a := hsub.trans (Ici_subset_Ici.mpr (le_max_left a _))
  have hlb : ∀ s ∈ Icc t (t + δ / 2), ε / 2 ≤ ‖u s‖ := fun s hs ↦ by
    have hclose : ‖u s - u t‖ < ε / 2 := by
      simpa [dist_eq_norm] using huc s (hsub_a hs) t ((le_max_left a _).trans ht)
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2])
    have htri : ‖u t‖ ≤ ‖u s‖ + ‖u s - u t‖ := by
      have h1 : ‖u t‖ ≤ ‖u s‖ + ‖u t - u s‖ := by
        simpa [add_sub_cancel] using norm_add_le (u s) (u t - u s)
      rwa [norm_sub_rev] at h1
    linarith
  have hle_int : ε * δ / 4 ≤ ∫ s in Icc t (t + δ / 2), ‖u s‖ := by
    have hmono := setIntegral_mono_on (integrableOn_const (by simp)) (hu_int.mono_set hsub_a).norm
      measurableSet_Icc hlb
    have hval : ∫ _ in Icc t (t + δ / 2), (ε / 2) = ε * δ / 4 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
        add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity)]; ring
    linarith
  have hint_le := setIntegral_mono_set (hu_int.mono_set (Ici_subset_Ici.mpr (le_max_left a _))).norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hsub.eventuallySubset
  linarith

private lemma tendsto_deriv_zero_of_tendsto_of_uniformContinuousOn {S S' : ℝ → ℝ}
    {t₁ L : ℝ} (hS_lim : Tendsto S atTop (𝓝 L))
    (hS_deriv : ∀ t ≥ t₁, HasDerivWithinAt S (S' t) (Ici t₁) t)
    (hS'_uc : UniformContinuousOn S' (Ici t₁)) :
    Tendsto S' atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, huc⟩ := Metric.uniformContinuousOn_iff.mp hS'_uc (ε / 2) (half_pos hε)
  let η : ℝ := min δ 1
  have hη_pos : 0 < η := lt_min hδ_pos zero_lt_one
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hS_lim (ε * η / 4) (by positivity)
  refine ⟨max t₁ T, fun t ht ↦ ?_⟩
  have ht1 : t₁ ≤ t := (le_max_left t₁ T).trans ht
  have htT : T ≤ t := (le_max_right t₁ T).trans ht
  have hsub : Icc t (t + η) ⊆ Ici t₁ := fun _ hs ↦ ht1.trans hs.1
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope S S' (by linarith)
    (fun s hs ↦ ((hS_deriv s (hsub hs)).continuousWithinAt).mono hsub)
    (fun s hs ↦ (hS_deriv s (ht1.trans hs.1.le)).hasDerivAt (Ici_mem_nhds (ht1.trans_lt hs.1)))
  have hS'_close : |S' t - S' c| < ε / 2 := by
    simpa [Real.dist_eq, abs_sub_comm] using huc c (hsub (Ioo_subset_Icc_self hc_mem)) t ht1
      (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hc_mem.1.le)]
          have hc_lt : c - t < η := by linarith [hc_mem.2]
          exact hc_lt.trans_le (min_le_left δ 1))
  have hS_close1 : |S t - L| < ε * η / 4 := by simpa [Real.dist_eq] using hT t htT
  have hS_close2 : |S (t + η) - L| < ε * η / 4 := by
    simpa [Real.dist_eq] using hT (t + η) (by linarith)
  have hslope_le : |S' c| ≤ ε / 2 := by
    have hmul : S' c * η = S (t + η) - S t := by
      have := congrArg (fun x ↦ x * η) hc_eq
      rwa [add_sub_cancel_left, div_mul_cancel₀ _ hη_pos.ne'] at this
    have habs_mul : |S' c| * η < (ε / 2) * η := by
      have hsub_tri : |S (t + η) - S t| ≤ |S (t + η) - L| + |S t - L| := by
        have h1 := abs_sub_le (S (t + η)) L (S t)
        rwa [abs_sub_comm L (S t)] at h1
      calc |S' c| * η = |S' c * η| := by rw [abs_mul, abs_of_pos hη_pos]
        _ = |S (t + η) - S t| := by rw [hmul]
        _ ≤ |S (t + η) - L| + |S t - L| := hsub_tri
        _ < (ε / 2) * η := by linarith
    exact (lt_of_mul_lt_mul_right habs_mul hη_pos.le).le
  rw [Real.dist_eq, sub_zero]
  have htri : |S' t| ≤ |S' t - S' c| + |S' c| := by
    simpa [sub_add_cancel] using abs_add_le (S' t - S' c) (S' c)
  linarith

private lemma tendsto_endemic_of_renewal_sol_split {A₁ A₂ S F : ℝ → ℝ}
    {τ₁ τBar r μ₁ SStar FStar t₀ : ℝ}
    (hτ₁ : 0 ≤ τ₁) (hτ₁Bar : τ₁ ≤ τBar) (hμ₁ : 0 < μ₁) (hSStar : 0 < SStar) (hFStar : 0 < FStar)
    (hA₁_cont : ContinuousOn A₁ (Icc 0 τ₁)) (hA₁_supp : ∀ s ∈ Ioc τ₁ τBar, A₁ s = 0)
    (hA₂_cont : ContinuousOn A₂ (Icc 0 τBar)) (hA_nn : ∀ τ ∈ Icc 0 τBar, 0 ≤ A₁ τ + A₂ τ)
    (hnorm : SStar * ∫ τ in (0 : ℝ)..τBar, (A₁ τ + A₂ τ) = 1)
    (hr : r = μ₁ * SStar + SStar * FStar)
    (hS_cont : ContinuousOn S (Ici (t₀ - τBar))) (hF_cont : ContinuousOn F (Ici (t₀ - τBar)))
    (hS_deriv : ∀ t ≥ t₀, HasDerivWithinAt S (r - μ₁ * S t - S t * F t) (Ici t₀) t)
    (hF_eq : ∀ t ≥ t₀, F t = ∫ τ in (0 : ℝ)..τBar, (A₁ τ + A₂ τ) * S (t - τ) * F (t - τ))
    (hbdd : ∃ m M : ℝ, 0 < m ∧ ∀ t ≥ t₀ - τBar, m ≤ S t ∧ S t ≤ M ∧ m ≤ F t ∧ F t ≤ M) :
    Tendsto S atTop (𝓝 SStar) ∧ Tendsto F atTop (𝓝 FStar) := by
  obtain ⟨m, M, hm_pos, hbounds⟩ := hbdd
  have hM_pos : 0 < M := by
    have hb0 := hbounds (t₀ - τBar) le_rfl
    exact lt_of_lt_of_le hm_pos (hb0.1.trans hb0.2.1)
  let A : ℝ → ℝ := fun τ ↦ A₁ τ + A₂ τ
  let S' : ℝ → ℝ := fun t ↦ r - μ₁ * S t - S t * F t
  let t₁ : ℝ := t₀ + τBar + 1
  have ht₀_t₁ : t₀ < t₁ := by dsimp [t₁]; linarith [hτ₁.trans hτ₁Bar]
  have hS_deriv_at : ∀ t > t₀, HasDerivAt S (S' t) t := fun t ht ↦
    (hS_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht)
  let D : ℝ → ℝ := fun t ↦
    μ₁ * (S t - SStar) ^ 2 / S t + SStar * FStar * volterraPhi (SStar / S t) +
      SStar ^ 2 * FStar * ∫ τ in (0 : ℝ)..τBar,
        A τ * volterraPhi (S (t - τ) * F (t - τ) / (SStar * F t))
  have hV_deriv : ∀ t ≥ t₁, HasDerivAt (volterraLyapunov A τBar SStar FStar S F) (-D t) t := by
    intro t ht
    have hgt : t₀ < t := lt_of_lt_of_le ht₀_t₁ ht
    have hsub : Icc (t - τBar - 1) (t + 1) ⊆ Ici (t₀ - τBar) := fun _ hu ↦
      show t₀ - τBar ≤ _ by dsimp [t₁] at ht; linarith [hu.1, ht, hτ₁.trans hτ₁Bar]
    refine (hasDerivAt_volterraLyapunov_split hτ₁ hτ₁Bar hSStar hFStar hA₁_cont hA₁_supp hA₂_cont
      (hS_cont.mono hsub) (hF_cont.mono hsub)
      (fun u hu ↦ ⟨lt_of_lt_of_le hm_pos (hbounds u (hsub hu)).1,
        lt_of_lt_of_le hm_pos (hbounds u (hsub hu)).2.2.1⟩)
      (hS_deriv_at t hgt) (hF_eq t hgt.le) hnorm hr).congr_deriv ?_
    dsimp only [D]; ring
  have hD_nn : ∀ t ≥ t₁, 0 ≤ D t := fun t ht ↦ by
    have hgt : t₀ < t := lt_of_lt_of_le ht₀_t₁ ht
    have hle0 := hasDerivAt_volterraLyapunov_le_zero (hτ₁.trans hτ₁Bar) hμ₁.le hSStar hFStar hA_nn
      (fun u hu ↦ ⟨lt_of_lt_of_le hm_pos (hbounds u (by linarith [hu.1])).1,
        lt_of_lt_of_le hm_pos (hbounds u (by linarith [hu.1])).2.2.1⟩)
    dsimp only [D, A] at hle0 ⊢
    linarith [show -μ₁ * (S t - SStar) ^ 2 / S t = -(μ₁ * (S t - SStar) ^ 2 / S t) by ring]
  have hV_nn : ∀ t ≥ t₁, 0 ≤ volterraLyapunov A τBar SStar FStar S F t := fun t ht ↦ by
    have hgt : t₀ < t := lt_of_lt_of_le ht₀_t₁ ht
    exact volterraLyapunov_nonneg (hτ₁.trans hτ₁Bar) hSStar hFStar hA_nn
      (fun u hu ↦ ⟨lt_of_lt_of_le hm_pos (hbounds u (by linarith [hu.1])).1,
        lt_of_lt_of_le hm_pos (hbounds u (by linarith [hu.1])).2.2.1⟩)
  have hD_cont_Icc : ∀ b : ℝ, t₁ ≤ b → ContinuousOn D (Icc t₁ b) := by
    intro b hb
    have hsub_t₁ : Icc t₁ b ⊆ Ici (t₀ - τBar) := fun u hu ↦
      show t₀ - τBar ≤ u by dsimp [t₁] at hu; linarith [hu.1, hτ₁.trans hτ₁Bar]
    have hS1 : ContinuousOn S (Icc t₁ b) := hS_cont.mono hsub_t₁
    have hF1 : ContinuousOn F (Icc t₁ b) := hF_cont.mono hsub_t₁
    have hS1_pos : ∀ u ∈ Icc t₁ b, 0 < S u := fun u hu ↦
      lt_of_lt_of_le hm_pos (hbounds u (hsub_t₁ hu)).1
    have hF1_pos : ∀ u ∈ Icc t₁ b, 0 < F u := fun u hu ↦
      lt_of_lt_of_le hm_pos (hbounds u (hsub_t₁ hu)).2.2.1
    have ht1 : ContinuousOn (fun u ↦ μ₁ * (S u - SStar) ^ 2 / S u) (Icc t₁ b) :=
      (continuousOn_const.mul ((hS1.sub continuousOn_const).pow 2)).div hS1
        fun u hu ↦ (hS1_pos u hu).ne'
    have ht2 : ContinuousOn (fun u ↦ SStar * FStar * volterraPhi (SStar / S u)) (Icc t₁ b) :=
      continuousOn_const.mul fun u hu ↦
        (hasDerivAt_volterraPhi
          (div_pos hSStar (hS1_pos u hu))).continuousAt.comp_continuousWithinAt
          (f := fun u ↦ SStar / S u)
          ((continuousOn_const.div hS1 fun v hv ↦ (hS1_pos v hv).ne') u hu)
    let Φ : ℝ → ℝ → ℝ := fun τ u ↦ volterraPhi (S (u - τ) * F (u - τ) / (SStar * F u))
    have hΦ_cont : ContinuousOn (Function.uncurry Φ) (Icc 0 τBar ×ˢ Icc t₁ b) := by
      have hsub_prod : ∀ p ∈ Icc (0 : ℝ) τBar ×ˢ Icc t₁ b, p.2 - p.1 ∈ Ici (t₀ - τBar) := fun p hp ↦
        show t₀ - τBar ≤ p.2 - p.1 by dsimp [t₁] at hp; linarith [hp.1.2, hp.2.1]
      have harg : ContinuousOn (fun p : ℝ × ℝ ↦ S (p.2 - p.1) * F (p.2 - p.1) / (SStar * F p.2))
          (Icc 0 τBar ×ˢ Icc t₁ b) :=
        ((hS_cont.comp (continuous_snd.sub continuous_fst).continuousOn hsub_prod).mul
          (hF_cont.comp (continuous_snd.sub continuous_fst).continuousOn hsub_prod)).div
          (continuousOn_const.mul (hF1.comp continuous_snd.continuousOn fun _ hp ↦ hp.2))
          fun p hp ↦ (mul_pos hSStar (hF1_pos p.2 hp.2)).ne'
      intro p hp
      have hp_pos : 0 < S (p.2 - p.1) * F (p.2 - p.1) / (SStar * F p.2) :=
        div_pos (mul_pos (lt_of_lt_of_le hm_pos (hbounds _ (hsub_prod p hp)).1)
          (lt_of_lt_of_le hm_pos (hbounds _ (hsub_prod p hp)).2.2.1))
          (mul_pos hSStar (hF1_pos p.2 hp.2))
      exact (hasDerivAt_volterraPhi hp_pos).continuousAt.comp_continuousWithinAt
        (f := fun p : ℝ × ℝ ↦ S (p.2 - p.1) * F (p.2 - p.1) / (SStar * F p.2)) (harg p hp)
    have hI1 : ContinuousOn (fun u ↦ ∫ τ in (0 : ℝ)..τ₁, A₁ τ * Φ τ u) (Icc t₁ b) :=
      intervalIntegral.continuousOn_integral_of_continuousOn
        ((hA₁_cont.comp continuous_fst.continuousOn
            fun (_ : ℝ × ℝ) (hp : _ ∈ Icc (0 : ℝ) τ₁ ×ˢ Icc t₁ b) ↦ hp.1).mul
          (hΦ_cont.mono (Set.prod_mono (Icc_subset_Icc_right hτ₁Bar) Subset.rfl)))
        continuousOn_const continuousOn_const
        (fun _ _ ↦ ⟨le_rfl, hτ₁⟩) (fun _ _ ↦ ⟨hτ₁, le_rfl⟩)
    have hI2 : ContinuousOn (fun u ↦ ∫ τ in (0 : ℝ)..τBar, A₂ τ * Φ τ u) (Icc t₁ b) :=
      intervalIntegral.continuousOn_integral_of_continuousOn
        ((hA₂_cont.comp continuous_fst.continuousOn
            fun (_ : ℝ × ℝ) (hp : _ ∈ Icc (0 : ℝ) τBar ×ˢ Icc t₁ b) ↦ hp.1).mul hΦ_cont)
        continuousOn_const continuousOn_const
        (fun _ _ ↦ ⟨le_rfl, hτ₁.trans hτ₁Bar⟩) (fun _ _ ↦ ⟨hτ₁.trans hτ₁Bar, le_rfl⟩)
    have hIeq : EqOn D (fun u ↦ μ₁ * (S u - SStar) ^ 2 / S u +
        SStar * FStar * volterraPhi (SStar / S u) +
        SStar ^ 2 * FStar * ((∫ τ in (0 : ℝ)..τ₁, A₁ τ * Φ τ u) +
          ∫ τ in (0 : ℝ)..τBar, A₂ τ * Φ τ u)) (Icc t₁ b) := fun u hu ↦ by
      have hφ_u : ContinuousOn (fun τ ↦ Φ τ u) (Icc 0 τBar) :=
        hΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun τ hτ ↦ ⟨hτ, hu⟩
      have hi1 := intervalIntegrable_piece_mul' hτ₁ hτ₁Bar hA₁_cont hA₁_supp hφ_u
      have hi2 : IntervalIntegrable (fun τ ↦ A₂ τ * Φ τ u) volume 0 τBar := by
        have hc : ContinuousOn (fun τ ↦ A₂ τ * Φ τ u) (uIcc 0 τBar) := by
          rw [uIcc_of_le (hτ₁.trans hτ₁Bar)]; exact hA₂_cont.mul hφ_u
        exact hc.intervalIntegrable
      dsimp only [D, A, Φ]
      rw [intervalIntegral.integral_congr (fun _ _ ↦ by ring :
            EqOn (fun τ ↦ (A₁ τ + A₂ τ) * Φ τ u)
              (fun τ ↦ A₁ τ * Φ τ u + A₂ τ * Φ τ u) (uIcc 0 τBar)),
        intervalIntegral.integral_add hi1 hi2,
        integral_piece_eq' hτ₁ hτ₁Bar hA₁_cont hA₁_supp hφ_u]
    exact ((ht1.add ht2).add (continuousOn_const.mul (hI1.add hI2))).congr hIeq
  have hsq_int : IntegrableOn (fun t ↦ (S t - SStar) ^ 2) (Ici t₁) volume := by
    have hint_D : IntegrableOn D (Ici t₁) volume := by
      refine IntegrableOn.congr_set_ae ?_ Ioi_ae_eq_Ici.symm
      refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (f := D) (μ := volume)
        (I := volterraLyapunov A τBar SStar FStar S F t₁) (a := t₁) (b := fun x ↦ x)
        (fun b ↦ ?_) tendsto_id
        (Filter.eventually_atTop.mpr ⟨t₁, fun b hb ↦ ?_⟩)
      · rcases le_total t₁ b with hb | hb
        · exact ((hD_cont_Icc b hb).integrableOn_Icc).mono_set Ioc_subset_Icc_self
        · rw [Ioc_eq_empty (not_lt.mpr hb)]; exact integrableOn_empty
      · have hD_int_b : IntervalIntegrable D volume t₁ b := by
          have hc : ContinuousOn D (uIcc t₁ b) := by
            rw [uIcc_of_le hb]; exact hD_cont_Icc b hb
          exact hc.intervalIntegrable
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb
          (fun t ht ↦ (hV_deriv t ht.1).continuousAt.continuousWithinAt)
          (fun t ht ↦ hV_deriv t ht.1.le) hD_int_b.neg
        rw [intervalIntegral.integral_neg] at hftc
        rw [intervalIntegral.integral_congr (g := D) fun t ht ↦ by
          rw [uIcc_of_le hb] at ht; exact Real.norm_of_nonneg (hD_nn t ht.1)]
        linarith [hV_nn b hb]
    have hsq_cont : ContinuousOn (fun t ↦ (S t - SStar) ^ 2) (Ici t₁) :=
      ((hS_cont.mono (Ici_subset_Ici.mpr (by dsimp only [t₁]; linarith [hτ₁.trans hτ₁Bar]))).sub
        continuousOn_const).pow 2
    refine (hint_D.const_mul (M / μ₁)).mono'
      (hsq_cont.aestronglyMeasurable measurableSet_Ici) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    simp only [mem_Ici] at ht
    have hgt : t₀ < t := lt_of_lt_of_le ht₀_t₁ ht
    have hb_t := hbounds t (by linarith [hτ₁.trans hτ₁Bar])
    have hSt_pos : 0 < S t := lt_of_lt_of_le hm_pos hb_t.1
    have hquad_le_D : μ₁ * (S t - SStar) ^ 2 / S t ≤ D t := by
      have h3 : 0 ≤ SStar ^ 2 * FStar * ∫ τ in (0 : ℝ)..τBar,
          A τ * volterraPhi (S (t - τ) * F (t - τ) / (SStar * F t)) :=
        mul_nonneg (mul_nonneg (sq_nonneg SStar) hFStar.le)
          (intervalIntegral.integral_nonneg (hτ₁.trans hτ₁Bar) fun τ hτ_mem ↦
            mul_nonneg (hA_nn τ hτ_mem) (volterraPhi_nonneg (div_pos
              (mul_pos (lt_of_lt_of_le hm_pos (hbounds (t - τ) (by linarith [hτ_mem.2])).1)
                (lt_of_lt_of_le hm_pos (hbounds (t - τ) (by linarith [hτ_mem.2])).2.2.1))
              (mul_pos hSStar (lt_of_lt_of_le hm_pos hb_t.2.2.1)))))
      have h2 := mul_nonneg (mul_nonneg hSStar.le hFStar.le)
        (volterraPhi_nonneg (div_pos hSStar hSt_pos))
      dsimp only [D]; linarith
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc (S t - SStar) ^ 2 ≤ (M / μ₁) * (μ₁ * (S t - SStar) ^ 2 / S t) := by
          rw [show (M / μ₁) * (μ₁ * (S t - SStar) ^ 2 / S t) = (S t - SStar) ^ 2 * (M / S t) by
            field_simp [hμ₁.ne', hSt_pos.ne']]
          exact le_mul_of_one_le_right (sq_nonneg _) ((one_le_div hSt_pos).mpr hb_t.2.1)
      _ ≤ (M / μ₁) * D t := mul_le_mul_of_nonneg_left hquad_le_D (div_nonneg hM_pos.le hμ₁.le)
  have hS_lip : ∀ x ∈ Ici t₁, ∀ y ∈ Ici t₁, |S x - S y| ≤ (|r| + μ₁ * M + M ^ 2) * |x - y| := by
    have hord : ∀ a b : ℝ, t₁ ≤ a → a ≤ b → |S b - S a| ≤ (|r| + μ₁ * M + M ^ 2) * (b - a) := by
      intro a b ha hab
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := S) (f' := S') (s := Icc a b) (C := |r| + μ₁ * M + M ^ 2)
        (fun u hu ↦ (hS_deriv_at u (lt_of_lt_of_le ht₀_t₁ (ha.trans hu.1))).hasDerivWithinAt)
        (fun u hu ↦ by
          have hb := hbounds u (by dsimp [t₁] at ha; linarith [ha, hu.1, hτ₁.trans hτ₁Bar])
          dsimp only [S']; rw [Real.norm_eq_abs]
          have htri : |r - μ₁ * S u - S u * F u| ≤ |r| + |μ₁ * S u| + |S u * F u| := by
            linarith [abs_sub (r - μ₁ * S u) (S u * F u), abs_sub r (μ₁ * S u)]
          rw [abs_mul, abs_of_pos hμ₁, abs_of_nonneg (hm_pos.le.trans hb.1),
            abs_mul, abs_of_nonneg (hm_pos.le.trans hb.1),
            abs_of_nonneg (hm_pos.le.trans hb.2.2.1)] at htri
          have h1 : μ₁ * S u ≤ μ₁ * M := mul_le_mul_of_nonneg_left hb.2.1 hμ₁.le
          have h2 : S u * F u ≤ M ^ 2 := by
            rw [sq]; exact mul_le_mul hb.2.1 hb.2.2.2 (hm_pos.le.trans hb.2.2.1) hM_pos.le
          linarith)
        (convex_Icc a b) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hmvt
    intro x hx y hy; simp only [mem_Ici] at hx hy
    rcases le_total x y with hle | hle
    · rw [abs_sub_comm, abs_sub_comm (a := x) (b := y), abs_of_nonneg (sub_nonneg.mpr hle)]
      exact hord x y hx hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; exact hord y x hy hle
  have hS_uc : UniformContinuousOn S (Ici t₁) :=
    uniformContinuousOn_of_lip (by positivity) hS_lip
  have hsq_uc : UniformContinuousOn (fun t ↦ (S t - SStar) ^ 2) (Ici t₁) :=
    uniformContinuousOn_of_lip (L := 2 * (M + SStar) * (|r| + μ₁ * M + M ^ 2))
      (by positivity) fun x hx y hy ↦ by
      simp only [mem_Ici] at hx hy
      have hx_bd := hbounds x (by dsimp [t₁] at hx; linarith [hτ₁.trans hτ₁Bar])
      have hy_bd := hbounds y (by dsimp [t₁] at hy; linarith [hτ₁.trans hτ₁Bar])
      rw [show (S x - SStar) ^ 2 - (S y - SStar) ^ 2 =
        (S x + S y - 2 * SStar) * (S x - S y) by ring, abs_mul]
      have hsum : |S x + S y - 2 * SStar| ≤ 2 * (M + SStar) :=
        abs_le.mpr ⟨by linarith [hm_pos.le.trans hx_bd.1, hm_pos.le.trans hy_bd.1],
          by linarith [hx_bd.2.1, hy_bd.2.1]⟩
      have h2MS : (0 : ℝ) ≤ 2 * (M + SStar) := by positivity
      calc |S x + S y - 2 * SStar| * |S x - S y|
          ≤ (2 * (M + SStar)) * |S x - S y| := mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
        _ ≤ (2 * (M + SStar)) * ((|r| + μ₁ * M + M ^ 2) * |x - y|) :=
            mul_le_mul_of_nonneg_left (hS_lip x hx y hy) h2MS
        _ = (2 * (M + SStar) * (|r| + μ₁ * M + M ^ 2)) * |x - y| := by ring
  have hsq_lim := tendsto_zero_of_integrableOn_of_uniformContinuousOn hsq_int hsq_uc
  have hS_lim : Tendsto S atTop (𝓝 SStar) := by
    rw [Metric.tendsto_atTop] at hsq_lim ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hsq_lim (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun t ht ↦ ?_⟩
    have hlt := hN t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
    rw [Real.dist_eq]; nlinarith [abs_nonneg (S t - SStar), sq_abs (S t - SStar)]
  let H : ℝ → ℝ := fun u ↦ S u * F u
  have hH_cont : ContinuousOn H (Ici (t₁ - τBar)) :=
    (hS_cont.mul hF_cont).mono fun u hu ↦
      show t₀ - τBar ≤ u by simp only [mem_Ici] at hu; dsimp [t₁] at hu; linarith
  have hH_bd : ∀ u ≥ t₁ - τBar, ‖H u‖ ≤ M ^ 2 := fun u hu ↦ by
    have hb := hbounds u (by dsimp [t₁] at hu; linarith)
    dsimp only [H]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hm_pos.le.trans hb.1),
      abs_of_nonneg (hm_pos.le.trans hb.2.2.1)]
    exact (mul_le_mul hb.2.1 hb.2.2.2 (hm_pos.le.trans hb.2.2.1) hM_pos.le).trans_eq (sq M).symm
  have hF_uc : UniformContinuousOn F (Ici t₁) := by
    have huc1 := uniformContinuousOn_conv_piece (t₀ := t₁) hτ₁ hA₁_cont
      (hH_cont.mono fun u hu ↦ show t₁ - τBar ≤ u by simp only [mem_Ici] at hu; linarith)
      (fun u hu ↦ hH_bd u (by linarith))
    have huc2 := uniformContinuousOn_conv_piece (t₀ := t₁) (hτ₁.trans hτ₁Bar) hA₂_cont hH_cont hH_bd
    have heq : EqOn F (fun t ↦ (∫ τ in (0 : ℝ)..τ₁, A₁ τ * H (t - τ)) +
        ∫ τ in (0 : ℝ)..τBar, A₂ τ * H (t - τ)) (Ici t₁) := fun t ht ↦ by
      simp only [mem_Ici] at ht
      have hgt : t₀ ≤ t := (lt_of_lt_of_le ht₀_t₁ ht).le
      have hHt : ContinuousOn (fun τ ↦ H (t - τ)) (Icc 0 τBar) :=
        continuousOn_shift_sub' t hH_cont fun τ hτ ↦ show t₁ - τBar ≤ t - τ by linarith [hτ.2]
      have hi1 := intervalIntegrable_piece_mul' hτ₁ hτ₁Bar hA₁_cont hA₁_supp hHt
      have hi2 : IntervalIntegrable (fun τ ↦ A₂ τ * H (t - τ)) volume 0 τBar := by
        have hc : ContinuousOn (fun τ ↦ A₂ τ * H (t - τ)) (uIcc 0 τBar) := by
          rw [uIcc_of_le (hτ₁.trans hτ₁Bar)]; exact hA₂_cont.mul hHt
        exact hc.intervalIntegrable
      dsimp only
      rw [hF_eq t hgt, intervalIntegral.integral_congr (fun _ _ ↦ by dsimp only [H]; ring :
        EqOn (fun τ ↦ (A₁ τ + A₂ τ) * S (t - τ) * F (t - τ))
          (fun τ ↦ A₁ τ * H (t - τ) + A₂ τ * H (t - τ)) (uIcc 0 τBar)),
        intervalIntegral.integral_add hi1 hi2,
        integral_piece_eq' hτ₁ hτ₁Bar hA₁_cont hA₁_supp hHt]
    rw [Metric.uniformContinuousOn_iff] at huc1 huc2 ⊢; intro ε hε
    obtain ⟨δ₁, hδ₁_pos, h1⟩ := huc1 (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂_pos, h2⟩ := huc2 (ε / 2) (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx y hy hxy ↦ ?_⟩
    rw [heq hx, heq hy, Real.dist_eq]
    have hd1 : |(∫ τ in (0 : ℝ)..τ₁, A₁ τ * H (x - τ)) -
        ∫ τ in (0 : ℝ)..τ₁, A₁ τ * H (y - τ)| < ε / 2 := by
      simpa [Real.dist_eq] using h1 x hx y hy (hxy.trans_le (min_le_left _ _))
    have hd2 : |(∫ τ in (0 : ℝ)..τBar, A₂ τ * H (x - τ)) -
        ∫ τ in (0 : ℝ)..τBar, A₂ τ * H (y - τ)| < ε / 2 := by
      simpa [Real.dist_eq] using h2 x hx y hy (hxy.trans_le (min_le_right _ _))
    have hsp : ((∫ τ in (0 : ℝ)..τ₁, A₁ τ * H (x - τ)) + ∫ τ in (0 : ℝ)..τBar, A₂ τ * H (x - τ)) -
        ((∫ τ in (0 : ℝ)..τ₁, A₁ τ * H (y - τ)) + ∫ τ in (0 : ℝ)..τBar, A₂ τ * H (y - τ)) =
        ((∫ τ in (0 : ℝ)..τ₁, A₁ τ * H (x - τ)) - ∫ τ in (0 : ℝ)..τ₁, A₁ τ * H (y - τ)) +
        ((∫ τ in (0 : ℝ)..τBar, A₂ τ * H (x - τ)) - ∫ τ in (0 : ℝ)..τBar, A₂ τ * H (y - τ)) := by
      ring
    rw [hsp]; linarith [abs_add_le
      ((∫ τ in (0 : ℝ)..τ₁, A₁ τ * H (x - τ)) - ∫ τ in (0 : ℝ)..τ₁, A₁ τ * H (y - τ))
      ((∫ τ in (0 : ℝ)..τBar, A₂ τ * H (x - τ)) - ∫ τ in (0 : ℝ)..τBar, A₂ τ * H (y - τ))]
  have hS'_uc : UniformContinuousOn S' (Ici t₁) := by
    rw [Metric.uniformContinuousOn_iff] at hS_uc hF_uc ⊢; intro ε hε
    let C := μ₁ + 2 * M + 1
    obtain ⟨δ₁, hδ₁_pos, h1⟩ := hS_uc (ε / (2 * C)) (div_pos hε (by positivity))
    obtain ⟨δ₂, hδ₂_pos, h2⟩ := hF_uc (ε / (2 * C)) (div_pos hε (by positivity))
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun x hx y hy hxy ↦ ?_⟩
    simp only [mem_Ici] at hx hy
    have hx_bd := hbounds x (by dsimp [t₁] at hx; linarith [hτ₁.trans hτ₁Bar])
    have hy_bd := hbounds y (by dsimp [t₁] at hy; linarith [hτ₁.trans hτ₁Bar])
    dsimp only [S']; rw [Real.dist_eq,
      show (r - μ₁ * S x - S x * F x) - (r - μ₁ * S y - S y * F y) =
        -(μ₁ + F y) * (S x - S y) - S x * (F x - F y) by ring]
    have h1_le : |-(μ₁ + F y) * (S x - S y)| ≤ C * |S x - S y| := by
      rw [abs_mul, abs_neg, abs_of_pos (by linarith [hm_pos.le.trans hy_bd.2.2.1])]
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [hy_bd.2.2.2]) (abs_nonneg _)
    have h2_le : |S x * (F x - F y)| ≤ C * |F x - F y| := by
      rw [abs_mul, abs_of_nonneg (hm_pos.le.trans hx_bd.1)]
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [hx_bd.2.1]) (abs_nonneg _)
    have hdx : |S x - S y| < ε / (2 * C) := by
      simpa [Real.dist_eq] using h1 x hx y hy (hxy.trans_le (min_le_left _ _))
    have hdy : |F x - F y| < ε / (2 * C) := by
      simpa [Real.dist_eq] using h2 x hx y hy (hxy.trans_le (min_le_right _ _))
    calc |-(μ₁ + F y) * (S x - S y) - S x * (F x - F y)|
        ≤ C * |S x - S y| + C * |F x - F y| := (abs_sub _ _).trans (add_le_add h1_le h2_le)
      _ < C * (ε / (2 * C)) + C * (ε / (2 * C)) :=
          add_lt_add (mul_lt_mul_of_pos_left hdx (by positivity))
            (mul_lt_mul_of_pos_left hdy (by positivity))
      _ = ε := by dsimp [C]; field_simp [(by positivity : μ₁ + 2 * M + 1 ≠ 0)]; ring
  have hS'_lim := tendsto_deriv_zero_of_tendsto_of_uniformContinuousOn hS_lim
    (fun t ht ↦ (hS_deriv_at t (lt_of_lt_of_le ht₀_t₁ ht)).hasDerivWithinAt) hS'_uc
  have hSF_lim : Tendsto (fun t ↦ S t * F t) atTop (𝓝 (SStar * FStar)) := by
    rw [show (fun t ↦ S t * F t) = (fun t ↦ r - μ₁ * S t - S' t) by ext t; dsimp only [S']; ring]
    have hlim' := (tendsto_const_nhds (x := r).sub (hS_lim.const_mul μ₁)).sub hS'_lim
    rwa [show r - μ₁ * SStar - 0 = SStar * FStar by linarith] at hlim'
  have hF_lim : Tendsto F atTop (𝓝 FStar) := by
    have hdiv := hSF_lim.div hS_lim hSStar.ne'
    rw [mul_div_cancel_left₀ FStar hSStar.ne'] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop t₁] with t ht
    have hgt : t₀ < t := lt_of_lt_of_le ht₀_t₁ ht
    exact mul_div_cancel_left₀ (F t)
      (lt_of_lt_of_le hm_pos (hbounds t (by linarith [hτ₁.trans hτ₁Bar])).1).ne'
  exact ⟨hS_lim, hF_lim⟩

/-- **Global asymptotic stability for the Volterra renewal system
(Meehan--Calsina--Trawicki 2019)**: along any bounded positive solution `(S, F)`, `S t → SStar`
and `F t → FStar` as `t → ∞`. -/
theorem tendsto_endemic_of_renewal_sol {A S F : ℝ → ℝ} {τBar r μ₁ SStar FStar t₀ : ℝ}
    (hτ : 0 ≤ τBar) (hμ₁ : 0 < μ₁) (hSStar : 0 < SStar) (hFStar : 0 < FStar)
    (hA_cont : ContinuousOn A (Icc 0 τBar)) (hA_nn : ∀ τ ∈ Icc 0 τBar, 0 ≤ A τ)
    (hnorm : SStar * ∫ τ in (0 : ℝ)..τBar, A τ = 1) (hr : r = μ₁ * SStar + SStar * FStar)
    (hS_cont : ContinuousOn S (Ici (t₀ - τBar))) (hF_cont : ContinuousOn F (Ici (t₀ - τBar)))
    (hS_deriv : ∀ t ≥ t₀, HasDerivWithinAt S (r - μ₁ * S t - S t * F t) (Ici t₀) t)
    (hF_eq : ∀ t ≥ t₀, F t = ∫ τ in (0 : ℝ)..τBar, A τ * S (t - τ) * F (t - τ))
    (hbdd : ∃ m M : ℝ, 0 < m ∧ ∀ t ≥ t₀ - τBar, m ≤ S t ∧ S t ≤ M ∧ m ≤ F t ∧ F t ≤ M) :
    Tendsto S atTop (𝓝 SStar) ∧ Tendsto F atTop (𝓝 FStar) :=
  tendsto_endemic_of_renewal_sol_split (A₁ := fun _ ↦ 0) (A₂ := A) (τ₁ := 0)
    le_rfl hτ hμ₁ hSStar hFStar continuousOn_const (fun _ _ ↦ rfl) hA_cont
    (fun τ hτ_mem ↦ by simpa only [zero_add] using hA_nn τ hτ_mem)
    (by simpa only [zero_add] using hnorm) hr hS_cont hF_cont hS_deriv
    (fun t ht ↦ by simpa only [zero_add] using hF_eq t ht) hbdd

/-! ## 3. Global Stability of the Age-Bounded No-Waning Cholera System (Theorem 4) -/

private lemma tendsto_linear_ode_of_tendsto {V f : ℝ → ℝ} {μ L : ℝ} (hμ : 0 < μ)
    (hV_cont : ContinuousOn V (Ici 0))
    (hV_ode : ∀ t ≥ (0 : ℝ), HasDerivWithinAt V (f t - μ * V t) (Ici 0) t)
    (hf_cont : ContinuousOn f (Ici 0)) (hf_lim : Tendsto f atTop (𝓝 L)) :
    Tendsto V atTop (𝓝 (L / μ)) := by
  have hexp_cont : Continuous (fun s : ℝ ↦ Real.exp (μ * s)) := by fun_prop
  have hif : ∀ t ≥ (0 : ℝ),
      V t = V 0 * Real.exp (-μ * t) +
        Real.exp (-μ * t) * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * f s := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (hexp_cont.continuousOn.mul (hV_cont.mono Icc_subset_Ici_self))
      (fun s hs ↦ by
        have h1 : HasDerivAt (fun y ↦ Real.exp (μ * y)) (μ * Real.exp (μ * s)) s :=
          ((Real.hasDerivAt_exp (μ * s)).comp s ((hasDerivAt_id s).const_mul μ)).congr_deriv
            (by ring)
        have h2 : HasDerivAt V (f s - μ * V s) s :=
          (hV_ode s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
        exact h1.mul h2)
      (by have hc : ContinuousOn (fun s ↦ μ * Real.exp (μ * s) * V s +
              Real.exp (μ * s) * (f s - μ * V s)) (uIcc 0 t) := by
            rw [uIcc_of_le ht]
            exact ((hexp_cont.continuousOn.const_mul μ).mul (hV_cont.mono Icc_subset_Ici_self)).add
              (hexp_cont.continuousOn.mul ((hf_cont.mono Icc_subset_Ici_self).sub
                ((hV_cont.mono Icc_subset_Ici_self).const_mul μ)))
          exact hc.intervalIntegrable)
    have hftc_eq : (∫ y in (0 : ℝ)..t,
        (μ * Real.exp (μ * y) * V y + Real.exp (μ * y) * (f y - μ * V y))) =
        ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * f s :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    simp only [Pi.mul_apply, mul_zero, Real.exp_zero, one_mul] at hftc
    rw [hftc_eq] at hftc
    have hmul := congrArg (fun x ↦ Real.exp (-μ * t) * x)
      (by linarith : Real.exp (μ * t) * V t = V 0 + ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * f s)
    rw [← mul_assoc, ← Real.exp_add, show -μ * t + μ * t = 0 by ring, Real.exp_zero, one_mul,
      mul_add, mul_comm (Real.exp (-μ * t)) (V 0)] at hmul
    exact hmul
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hf_lim (ε * μ / 4) (by positivity)
  let T₁ := max T₀ 0
  let C₁ := ∫ s in (0 : ℝ)..T₁, Real.exp (μ * s) * |f s - L|
  have hexp1 : Tendsto (fun t : ℝ ↦ Real.exp (-μ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ))
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp
    (hexp1.const_mul (|V 0| + |L| / μ + |C₁| + 1)) (ε / 2) (half_pos hε)
  refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
  have ht1 : T₁ ≤ t := (le_max_left T₁ T₂).trans ht
  have ht_nn : 0 ≤ t := (le_max_right T₀ 0).trans ht1
  have hiL : IntervalIntegrable (fun s ↦ Real.exp (μ * s) * L) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hL_int : (∫ s in (0 : ℝ)..t, Real.exp (μ * s) * L) = (L / μ) * (Real.exp (μ * t) - 1) := by
    have hd : ∀ s ∈ uIcc 0 t,
        HasDerivAt (fun y ↦ (L / μ) * Real.exp (μ * y)) (Real.exp (μ * s) * L) s := fun s _ ↦
      (((Real.hasDerivAt_exp (μ * s)).comp s ((hasDerivAt_id s).const_mul μ)).const_mul
        (L / μ)).congr_deriv (by simp; field_simp [hμ.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hiL]
    simp only [mul_zero, Real.exp_zero]; ring
  have hdiff_eq : V t - L / μ =
      (V 0 - L / μ) * Real.exp (-μ * t) +
        Real.exp (-μ * t) * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * (f s - L) := by
    rw [hif t ht_nn]
    have hsub_int : (∫ s in (0 : ℝ)..t, Real.exp (μ * s) * f s) -
        (∫ s in (0 : ℝ)..t, Real.exp (μ * s) * L) =
        ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * (f s - L) := by
      have hi_f : IntervalIntegrable (fun s ↦ Real.exp (μ * s) * f s) volume 0 t := by
        have hc : ContinuousOn (fun s ↦ Real.exp (μ * s) * f s) (uIcc 0 t) := by
          rw [uIcc_of_le ht_nn]; exact hexp_cont.continuousOn.mul (hf_cont.mono Icc_subset_Ici_self)
        exact hc.intervalIntegrable
      rw [← intervalIntegral.integral_sub hi_f hiL]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hL_int] at hsub_int
    have hexp_c : Real.exp (-μ * t) * ((L / μ) * (Real.exp (μ * t) - 1)) =
        L / μ - (L / μ) * Real.exp (-μ * t) := by
      calc Real.exp (-μ * t) * ((L / μ) * (Real.exp (μ * t) - 1))
          = (L / μ) * (Real.exp (-μ * t) * Real.exp (μ * t)) -
              (L / μ) * Real.exp (-μ * t) := by ring
        _ = L / μ - (L / μ) * Real.exp (-μ * t) := by
            rw [← Real.exp_add, show -μ * t + μ * t = 0 by ring, Real.exp_zero, mul_one]
    linarith [show Real.exp (-μ * t) * (∫ s in (0 : ℝ)..t, Real.exp (μ * s) * f s) =
      Real.exp (-μ * t) * ((L / μ) * (Real.exp (μ * t) - 1) +
        ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * (f s - L)) by rw [← hsub_int]; ring]
  have hint_tail : |∫ s in (0 : ℝ)..t, Real.exp (μ * s) * (f s - L)| ≤
      |C₁| + (ε / 4) * Real.exp (μ * t) := by
    have hi_abs : IntervalIntegrable (fun s ↦ Real.exp (μ * s) * |f s - L|) volume 0 t := by
      have hc : ContinuousOn (fun s ↦ Real.exp (μ * s) * |f s - L|) (uIcc 0 t) := by
        rw [uIcc_of_le ht_nn]
        exact hexp_cont.continuousOn.mul
          ((hf_cont.mono Icc_subset_Ici_self).sub continuousOn_const).abs
      exact hc.intervalIntegrable
    have hnorm_le : |∫ s in (0 : ℝ)..t, Real.exp (μ * s) * (f s - L)| ≤
        ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * |f s - L| := by
      rw [← Real.norm_eq_abs]
      exact (intervalIntegral.norm_integral_le_integral_norm ht_nn).trans_eq
        (intervalIntegral.integral_congr fun _ _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)])
    have h0T1 : (0 : ℝ) ≤ T₁ := le_max_right T₀ 0
    have hsub1 : uIcc 0 T₁ ⊆ uIcc 0 t := by
      rw [uIcc_of_le h0T1, uIcc_of_le ht_nn]; exact Icc_subset_Icc_right ht1
    have hsub2 : uIcc T₁ t ⊆ uIcc 0 t := by
      rw [uIcc_of_le ht1, uIcc_of_le ht_nn]; exact Icc_subset_Icc_left h0T1
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi_abs.mono_set hsub1) (hi_abs.mono_set hsub2)] at hnorm_le
    have htail_le : (∫ s in T₁..t, Real.exp (μ * s) * |f s - L|) ≤
        ∫ s in T₁..t, Real.exp (μ * s) * (ε * μ / 4) :=
      intervalIntegral.integral_mono_on ht1 (hi_abs.mono_set hsub2)
        (Continuous.intervalIntegrable (by fun_prop) T₁ t) fun s hs ↦
        mul_le_mul_of_nonneg_left
          (Real.dist_eq (f s) L ▸ hT₀ s ((le_max_left T₀ 0).trans hs.1)).le (Real.exp_pos _).le
    have htail_val : (∫ s in T₁..t, Real.exp (μ * s) * (ε * μ / 4)) =
        (ε / 4) * (Real.exp (μ * t) - Real.exp (μ * T₁)) := by
      have hd : ∀ s ∈ uIcc T₁ t,
          HasDerivAt (fun y ↦ (ε / 4) * Real.exp (μ * y)) (Real.exp (μ * s) * (ε * μ / 4)) s :=
        fun s _ ↦ (((Real.hasDerivAt_exp (μ * s)).comp s ((hasDerivAt_id s).const_mul μ)).const_mul
          (ε / 4)).congr_deriv (by simp; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) T₁ t)]
      ring
    have hC1_le : C₁ ≤ |C₁| := le_abs_self C₁
    have hexp_pos : 0 < Real.exp (μ * T₁) := Real.exp_pos _
    dsimp only [C₁] at hC1_le
    linarith [show (ε / 4) * (Real.exp (μ * t) - Real.exp (μ * T₁)) ≤ (ε / 4) * Real.exp (μ * t) by
      nlinarith]
  have hfirst_lt : (|V 0| + |L| / μ + |C₁| + 1) * Real.exp (-μ * t) < ε / 2 := by
    have hlt := hT₂ t ((le_max_right T₁ T₂).trans ht)
    rw [Real.dist_eq, mul_zero, sub_zero,
      abs_of_pos (mul_pos (by positivity) (Real.exp_pos _))] at hlt
    exact hlt
  rw [Real.dist_eq, hdiff_eq]
  have htri : |(V 0 - L / μ) * Real.exp (-μ * t) +
      Real.exp (-μ * t) * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * (f s - L)| ≤
      (|V 0| + |L| / μ) * Real.exp (-μ * t) +
        Real.exp (-μ * t) * |∫ s in (0 : ℝ)..t, Real.exp (μ * s) * (f s - L)| := by
    calc |(V 0 - L / μ) * Real.exp (-μ * t) +
            Real.exp (-μ * t) * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * (f s - L)|
        ≤ |(V 0 - L / μ) * Real.exp (-μ * t)| +
            |Real.exp (-μ * t) * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * (f s - L)| := abs_add_le _ _
      _ = |V 0 - L / μ| * Real.exp (-μ * t) +
            Real.exp (-μ * t) * |∫ s in (0 : ℝ)..t, Real.exp (μ * s) * (f s - L)| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ (|V 0| + |L| / μ) * Real.exp (-μ * t) +
            Real.exp (-μ * t) * |∫ s in (0 : ℝ)..t, Real.exp (μ * s) * (f s - L)| := by
          gcongr; exact (abs_sub _ _).trans_eq (by rw [abs_div, abs_of_pos hμ])
  have hexp_id : Real.exp (-μ * t) * ((ε / 4) * Real.exp (μ * t)) = ε / 4 := by
    calc Real.exp (-μ * t) * ((ε / 4) * Real.exp (μ * t))
        = (ε / 4) * (Real.exp (-μ * t) * Real.exp (μ * t)) := by ring
      _ = ε / 4 := by rw [← Real.exp_add, show -μ * t + μ * t = 0 by ring, Real.exp_zero, mul_one]
  calc |(V 0 - L / μ) * Real.exp (-μ * t) +
          Real.exp (-μ * t) * ∫ s in (0 : ℝ)..t, Real.exp (μ * s) * (f s - L)|
      ≤ (|V 0| + |L| / μ) * Real.exp (-μ * t) +
          Real.exp (-μ * t) * (|C₁| + (ε / 4) * Real.exp (μ * t)) :=
        htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint_tail (Real.exp_pos _).le))
    _ ≤ (|V 0| + |L| / μ + |C₁| + 1) * Real.exp (-μ * t) + ε / 4 := by
        nlinarith [Real.exp_pos (-μ * t)]
    _ < ε := by linarith

/-- **Global asymptotic stability of the endemic equilibrium (Theorem 4)**: for `q.IsNoWaning`,
`0 < aBar`, and `1 < renewalReproductionNumber q aBar`, every bounded positive solution
`(S, I, V, B)` converges as `t → ∞` to `(S*_ā, I*_ā, V*_ā, B*_ā)`. -/
theorem betweenHost_boundedBacteria_global_stability {q : BetweenHostParams}
    (hq : q.IsAdmissible) (hnw : q.IsNoWaning) {aBar : ℝ} (ha : 0 < aBar)
    (hR : 1 < renewalReproductionNumber q aBar)
    {φ S V : ℝ → ℝ} {I B : ℝ → ℝ → ℝ} {B₀ : ℝ → ℝ}
    (hS_cont : ContinuousOn S (Ici 0)) (hV_cont : ContinuousOn V (Ici 0))
    (hF_cont : ContinuousOn
      (fun t ↦ betweenHostForce q (I t) (∫ a in (0 : ℝ)..aBar, B t a)) (Ici 0))
    (hS_ode : ∀ t ≥ (0 : ℝ), HasDerivWithinAt S
      (q.r - q.μ₁ * S t - S t * betweenHostForce q (I t) (∫ a in (0 : ℝ)..aBar, B t a)) (Ici 0) t)
    (hV_ode : ∀ t ≥ (0 : ℝ),
      HasDerivWithinAt V (q.g q.ω₀ * I t q.ω₀ - (q.ρ + q.μ₃) * V t) (Ici 0) t)
    (hI_mild : ∀ t ≥ (0 : ℝ), ∀ ω ∈ Icc 0 q.ω₀,
      I t ω = charDensity q φ
        (fun s ↦ S s * betweenHostForce q (I s) (∫ a in (0 : ℝ)..aBar, B s a)) t ω)
    (hB_mild : ∀ t ≥ (0 : ℝ), ∀ a ∈ Icc 0 aBar, B t a = bacteriaAgeDensity q B₀ I t a)
    (hbdd : ∃ m M : ℝ, 0 < m ∧ ∀ t ≥ (0 : ℝ),
      m ≤ S t ∧ S t ≤ M ∧
      m ≤ betweenHostForce q (I t) (∫ a in (0 : ℝ)..aBar, B t a) ∧
      betweenHostForce q (I t) (∫ a in (0 : ℝ)..aBar, B t a) ≤ M) :
    let SStar := q.r / (q.μ₁ * renewalReproductionNumber q aBar)
    let FStar := q.μ₁ * (renewalReproductionNumber q aBar - 1)
    Tendsto S atTop (𝓝 SStar) ∧
      (∀ ω ∈ Icc 0 q.ω₀, Tendsto (fun t ↦ I t ω) atTop (𝓝 (SStar * FStar * survivalKernel q ω))) ∧
      Tendsto V atTop (𝓝 (q.g q.ω₀ * SStar * FStar * survivalKernel q q.ω₀ / q.μ₃)) ∧
      (∀ a ∈ Icc 0 aBar, Tendsto (fun t ↦ B t a) atTop
        (𝓝 (Real.exp (-q.σ * a) *
          ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * (SStar * FStar * survivalKernel q ω)))) := by
  dsimp only
  let τBar := maxTransitAge q + aBar
  let R := renewalReproductionNumber q aBar
  let SStar := q.r / (q.μ₁ * R)
  let FStar := q.μ₁ * (R - 1)
  let F : ℝ → ℝ := fun t ↦ betweenHostForce q (I t) (∫ a in (0 : ℝ)..aBar, B t a)
  have hG₀ : 0 < maxTransitAge q := maxTransitAge_pos hq
  have hR_pos : 0 < R := lt_trans zero_lt_one hR
  have hSStar : 0 < SStar := div_pos hq.r_pos (mul_pos hq.μ₁_pos hR_pos)
  have hFStar : 0 < FStar := mul_pos hq.μ₁_pos (sub_pos.mpr hR)
  have hnorm : SStar * ∫ τ in (0 : ℝ)..τBar,
      (renewalKernelDirect q τ + renewalKernelEnv q aBar τ) = 1 := by
    have hR_def : R = (q.r / q.μ₁) * ∫ τ in (0 : ℝ)..τBar,
        (renewalKernelDirect q τ + renewalKernelEnv q aBar τ) := rfl
    dsimp only [SStar]; rw [hR_def]
    have hA_ne : (∫ τ in (0 : ℝ)..τBar,
        (renewalKernelDirect q τ + renewalKernelEnv q aBar τ)) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hR_def; linarith
    have hr_ne : q.r ≠ 0 := hq.r_pos.ne'; have hμ₁_ne : q.μ₁ ≠ 0 := hq.μ₁_pos.ne'
    field_simp [hr_ne, hμ₁_ne, hA_ne]
  have hr : q.r = q.μ₁ * SStar + SStar * FStar := by
    dsimp only [SStar, FStar]
    have h1 : q.μ₁ ≠ 0 := hq.μ₁_pos.ne'; have h2 : R ≠ 0 := hR_pos.ne'
    field_simp [h1, h2]; ring
  have hF_renewal : ∀ t ≥ τBar + 1, F t =
      ∫ τ in (0 : ℝ)..τBar,
        (renewalKernelDirect q τ + renewalKernelEnv q aBar τ) * S (t - τ) * F (t - τ) := by
    intro t ht
    have ht_ge : maxTransitAge q + aBar + 1 ≤ t := by dsimp [τBar] at ht; exact ht
    have hB_eq : (∫ a in (0 : ℝ)..aBar, B t a) =
        ∫ a in (0 : ℝ)..aBar, bacteriaAgeDensity q B₀ I t a :=
      intervalIntegral.integral_congr fun a ha_mem ↦ by
        rw [uIcc_of_le ha.le] at ha_mem
        have ha_le : a ≤ t := ha_mem.2.trans (by linarith)
        exact hB_mild t (by linarith) a ha_mem
    dsimp only [F, τBar]
    rw [betweenHostForce_def, hB_eq, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    simp_rw [← mul_assoc, ← renewalKernel_apply]
    exact forceOfInfection_eq_renewal_integral (aBar := aBar) (t := t) (F := F) hq ha
      (by linarith [ht_ge]) hS_cont hF_cont hI_mild
  obtain ⟨hS_lim, hF_lim⟩ := tendsto_endemic_of_renewal_sol_split
    (A₁ := renewalKernelDirect q) (A₂ := renewalKernelEnv q aBar)
    (τ₁ := maxTransitAge q) (τBar := τBar) (t₀ := τBar + 1)
    hG₀.le (by dsimp [τBar]; linarith) hq.μ₁_pos hSStar hFStar
    (continuousOn_renewalKernelDirect hq)
    (fun s hs ↦ renewalKernelDirect_eq_zero_of_notMem fun hm ↦ not_lt_of_ge hm.2 hs.1)
    (continuousOn_renewalKernelEnv hq ha.le)
    (fun τ _ ↦ renewalKernel_nonneg hq ha.le τ)
    hnorm hr
    (hS_cont.mono fun u hu ↦ show 0 ≤ u by simp only [mem_Ici] at hu; dsimp [τBar] at hu; linarith)
    (hF_cont.mono fun u hu ↦ show 0 ≤ u by simp only [mem_Ici] at hu; dsimp [τBar] at hu; linarith)
    (fun t ht ↦ (hS_ode t (by dsimp [τBar] at ht; linarith)).mono fun u hu ↦
      show 0 ≤ u by simp only [mem_Ici] at hu; dsimp [τBar] at hu; linarith)
    hF_renewal
    (by obtain ⟨m, M, hm, hb⟩ := hbdd
        exact ⟨m, M, hm, fun t ht ↦ hb t (by dsimp [τBar] at ht; linarith)⟩)
  have hH_lim : Tendsto (fun t ↦ S t * F t) atTop (𝓝 (SStar * FStar)) := hS_lim.mul hF_lim
  have hI_lim : ∀ ω ∈ Icc 0 q.ω₀,
      Tendsto (fun t ↦ I t ω) atTop (𝓝 (SStar * FStar * survivalKernel q ω)) := by
    intro ω hω
    refine ((tendsto_sub_const_atTop (charAge q ω) hH_lim).mul_const
      (survivalKernel q ω)).congr' ?_
    filter_upwards [eventually_ge_atTop (maxTransitAge q)] with t ht
    rw [hI_mild t (hG₀.le.trans ht) ω hω,
      charDensity_of_le ((mapsTo_charAge hq hω).2.trans ht)]
  let T₀ : ℝ := maxTransitAge q + 1
  let fV : ℝ → ℝ := fun s ↦ q.g q.ω₀ * I (s + T₀) q.ω₀
  have hω₀ : q.ω₀ ∈ Icc 0 q.ω₀ := ⟨hq.ω₀_pos.le, le_rfl⟩
  have hfV_eq : ∀ s ≥ (0 : ℝ),
      fV s = q.g q.ω₀ * (S (s + T₀ - maxTransitAge q) * F (s + T₀ - maxTransitAge q) *
        survivalKernel q q.ω₀) := by
    intro s hs
    have hGe : charAge q q.ω₀ ≤ s + T₀ := by rw [← maxTransitAge_def]; dsimp [T₀]; linarith
    dsimp only [fV]
    rw [hI_mild (s + T₀) (by dsimp [T₀]; linarith) q.ω₀ hω₀, charDensity_of_le hGe,
      ← maxTransitAge_def]
  have hfV_cont : ContinuousOn fV (Ici 0) := by
    have hmap : MapsTo (fun s ↦ s + T₀ - maxTransitAge q) (Ici 0) (Ici 0) := fun s hs ↦
      show 0 ≤ s + T₀ - maxTransitAge q by simp only [mem_Ici] at hs; dsimp [T₀]; linarith
    have hc : ContinuousOn
        (fun s ↦ q.g q.ω₀ * (S (s + T₀ - maxTransitAge q) * F (s + T₀ - maxTransitAge q) *
          survivalKernel q q.ω₀)) (Ici 0) :=
      continuousOn_const.mul
        (((hS_cont.comp (Continuous.continuousOn (by fun_prop)) hmap).mul
          (hF_cont.comp (Continuous.continuousOn (by fun_prop)) hmap)).mul continuousOn_const)
    exact hc.congr fun s hs ↦ by simpa only [fV] using hfV_eq s hs
  have hfV_lim : Tendsto fV atTop (𝓝 (q.g q.ω₀ * (SStar * FStar * survivalKernel q q.ω₀))) :=
    (tendsto_const_nhds.mul (hI_lim q.ω₀ hω₀)).comp (tendsto_id.atTop_add tendsto_const_nhds)
  have hV_shift_lim := tendsto_linear_ode_of_tendsto hq.μ₃_pos
    (hV_cont.comp (Continuous.continuousOn (by fun_prop)) fun s hs ↦
      show 0 ≤ s + T₀ by simp only [mem_Ici] at hs; dsimp [T₀]; linarith)
    (fun s hs ↦ by
      have hd := (hV_ode (s + T₀) (by dsimp [T₀]; linarith)).comp s
        (by simpa using (hasDerivWithinAt_id s (Ici 0)).add_const T₀)
        (fun u hu ↦ show u + T₀ ∈ Ici 0 by simp only [mem_Ici] at hu ⊢; dsimp [T₀]; linarith)
      rw [BetweenHostParams.isNoWaning_iff.mp hnw, zero_add] at hd
      simpa only [Function.comp_def, mul_one, fV] using hd)
    hfV_cont hfV_lim
  have hV_lim : Tendsto V atTop (𝓝 (q.g q.ω₀ * SStar * FStar * survivalKernel q q.ω₀ / q.μ₃)) := by
    have hcomp := tendsto_sub_const_atTop T₀ hV_shift_lim
    rw [show q.g q.ω₀ * (SStar * FStar * survivalKernel q q.ω₀) / q.μ₃ =
      q.g q.ω₀ * SStar * FStar * survivalKernel q q.ω₀ / q.μ₃ by ring] at hcomp
    exact hcomp.congr fun t ↦ by simp only [Function.comp_def, sub_add_cancel]
  have hB_lim : ∀ a ∈ Icc 0 aBar, Tendsto (fun t ↦ B t a) atTop
      (𝓝 (Real.exp (-q.σ * a) *
        ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * (SStar * FStar * survivalKernel q ω))) := by
    intro a ha_mem
    let W : ℝ := ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω
    have hW_nn : 0 ≤ W := intervalIntegral.integral_nonneg hq.ω₀_pos.le fun ω hω ↦
      mul_nonneg (mul_nonneg (hq.ξ_nonneg hω) (hq.P_nonneg hω)) (survivalKernel_pos hq hω).le
    have hlim_int : Tendsto (fun t ↦ ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I (t - a) ω)
        atTop (𝓝 (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * (SStar * FStar * survivalKernel q ω))) := by
      have htarget : (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * (SStar * FStar * survivalKernel q ω)) =
          SStar * FStar * W := by
        rw [intervalIntegral.integral_congr (fun _ _ ↦ by ring :
          EqOn (fun ω ↦ q.ξ ω * q.P ω * (SStar * FStar * survivalKernel q ω))
            (fun ω ↦ (SStar * FStar) * (q.ξ ω * q.P ω * survivalKernel q ω)) (uIcc 0 q.ω₀)),
          intervalIntegral.integral_const_mul]
      rw [htarget, Metric.tendsto_atTop]; intro ε hε
      obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hH_lim (ε / (2 * (W + 1)))
        (div_pos hε (by positivity))
      refine ⟨max T 0 + a + maxTransitAge q, fun t ht ↦ ?_⟩
      have hta_ge : maxTransitAge q ≤ t - a := by linarith [le_max_right T 0]
      have hta_T : T + maxTransitAge q ≤ t - a := by linarith [le_max_left T 0]
      have hker_cont : ContinuousOn (fun ω ↦ q.ξ ω * q.P ω * survivalKernel q ω) (uIcc 0 q.ω₀) := by
        rw [uIcc_of_le hq.ω₀_pos.le]
        exact (hq.ξ_cont.mul hq.P_cont).mul (continuousOn_survivalKernel hq)
      have harg_cont : ContinuousOn (fun ω ↦ S (t - a - charAge q ω) * F (t - a - charAge q ω))
          (uIcc 0 q.ω₀) :=
        (hS_cont.mul hF_cont).comp
          (Continuous.continuousOn (by fun_prop) |>.sub
            ((continuousOn_charAge hq).mono (by rw [uIcc_of_le hq.ω₀_pos.le])))
          fun ω hω ↦ show 0 ≤ (t - a) - charAge q ω by
            rw [uIcc_of_le hq.ω₀_pos.le] at hω
            have := (mapsTo_charAge hq hω).2; linarith
      have hdiff_eq : (∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * I (t - a) ω) - SStar * FStar * W =
          ∫ ω in (0 : ℝ)..q.ω₀,
            q.ξ ω * q.P ω * survivalKernel q ω *
              (S (t - a - charAge q ω) * F (t - a - charAge q ω) - SStar * FStar) := by
        have hcongr : EqOn (fun ω ↦ q.ξ ω * q.P ω * I (t - a) ω)
            (fun ω ↦ q.ξ ω * q.P ω * survivalKernel q ω *
              (S (t - a - charAge q ω) * F (t - a - charAge q ω))) (uIcc 0 q.ω₀) := fun ω hω ↦ by
          rw [uIcc_of_le hq.ω₀_pos.le] at hω; dsimp only
          rw [hI_mild (t - a) (hG₀.le.trans hta_ge) ω hω,
            charDensity_of_le ((mapsTo_charAge hq hω).2.trans hta_ge)]
          ring
        rw [intervalIntegral.integral_congr hcongr,
          show SStar * FStar * W = ∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω *
            (SStar * FStar) by rw [intervalIntegral.integral_mul_const]; dsimp only [W]; ring,
          ← intervalIntegral.integral_sub
            (f := fun ω ↦ q.ξ ω * q.P ω * survivalKernel q ω *
              (S (t - a - charAge q ω) * F (t - a - charAge q ω)))
            (g := fun ω ↦ q.ξ ω * q.P ω * survivalKernel q ω * (SStar * FStar))
            (hker_cont.mul harg_cont).intervalIntegrable
            (hker_cont.mul continuousOn_const).intervalIntegrable]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [Real.dist_eq, hdiff_eq, ← Real.norm_eq_abs]
      have hle_int : ‖∫ ω in (0 : ℝ)..q.ω₀,
            q.ξ ω * q.P ω * survivalKernel q ω *
              (S (t - a - charAge q ω) * F (t - a - charAge q ω) - SStar * FStar)‖ ≤
          ∫ ω in (0 : ℝ)..q.ω₀,
            q.ξ ω * q.P ω * survivalKernel q ω * (ε / (2 * (W + 1))) := by
        refine (intervalIntegral.norm_integral_le_integral_norm hq.ω₀_pos.le).trans
          (intervalIntegral.integral_mono_on hq.ω₀_pos.le
            (hker_cont.mul (harg_cont.sub continuousOn_const)).norm.intervalIntegrable
            (hker_cont.mul continuousOn_const).intervalIntegrable fun ω hω ↦ ?_)
        have hker_nn : 0 ≤ q.ξ ω * q.P ω * survivalKernel q ω :=
          mul_nonneg (mul_nonneg (hq.ξ_nonneg hω) (hq.P_nonneg hω)) (survivalKernel_pos hq hω).le
        have hu_ge : T ≤ t - a - charAge q ω := by have := (mapsTo_charAge hq hω).2; linarith
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hker_nn]
        exact mul_le_mul_of_nonneg_left (Real.dist_eq _ _ ▸ hT _ hu_ge).le hker_nn
      rw [intervalIntegral.integral_mul_const] at hle_int
      calc ‖∫ ω in (0 : ℝ)..q.ω₀, q.ξ ω * q.P ω * survivalKernel q ω *
              (S (t - a - charAge q ω) * F (t - a - charAge q ω) - SStar * FStar)‖
          ≤ W * (ε / (2 * (W + 1))) := hle_int
        _ ≤ (W + 1) * (ε / (2 * (W + 1))) := by
            dsimp only [W]; nlinarith [show 0 ≤ ε / (2 * (W + 1)) by positivity]
        _ = ε / 2 := by field_simp [(by positivity : W + 1 ≠ 0)]
        _ < ε := half_lt_self hε
    refine (tendsto_const_nhds.mul hlim_int).congr' ?_
    filter_upwards [eventually_ge_atTop a] with t ht
    rw [hB_mild t (ha_mem.1.trans ht) a ha_mem, bacteriaAgeDensity_of_le ht]
  exact ⟨hS_lim, hI_lim, hV_lim, hB_lim⟩

end

end Papers.arxiv_2105_12675.Cholera

end
