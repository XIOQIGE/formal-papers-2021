module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael K.-H. Kiessling, Eric Ling, A.
   Shadi Tahvildar-Zadeh, "On the discrete Dirac spectrum of a point electron in the
   zero-gravity Kerr–Newman spacetime", arXiv:2112.00073, https://arxiv.org/abs/2112.00073, DOI:
   https://doi.org/10.1063/5.0084471. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic

import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting

/-!
# 1D Asymptotic Stable and Unstable Manifolds for Cylinder Flows

This module establishes existence of 1D unstable and stable asymptotic trajectories for
nonautonomous scalar ODEs `y'(τ) = g(x(τ), y(τ))` approaching hyperbolic or saddle-node
boundary equilibria `(x₀, s₀)` with transverse sign `∂_y g(x₀, s₀) ≠ 0`, via the
Lyapunov–Perron integral operator on `Set.Iic T →ᵇ ℝ` and global continuation via
`ODE.nonautFlowGlobal`.

## Main declarations

* `exists_unstable_orbit_of_deriv_neg`: existence of an orbit `y'(τ) = g(x(τ), y(τ))` with
  `y(τ) → s₀` as `τ → -∞` when `∂_y g(x₀, s₀) < 0`.
* `exists_stable_orbit_of_deriv_pos`: existence of an orbit `y'(τ) = g(x(τ), y(τ))` with
  `y(τ) → s₁` as `τ → +∞` when `∂_y g(x₁, s₁) > 0` (via time reversal).

## Source correspondence

* `Draft3.tex` (`arXiv:2112.00073`), Sections 3.1, 3.4, and 3.5:
  unique unstable/stable manifolds `W^-_μ` and `W^+_μ` at boundary saddle points `S^±_μ`
  (covering both the hyperbolic `Θ`-system and the degenerate saddle-node `Ω`-system).
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology

namespace Papers.arxiv_2112_00073

noncomputable section

private def clampInterval (δ w : ℝ) : ℝ :=
  max (-δ) (min δ w)

private lemma abs_clampInterval_le {δ : ℝ} (hδ : 0 ≤ δ) (w : ℝ) :
    |clampInterval δ w| ≤ δ := by
  dsimp [clampInterval]
  rw [abs_le]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

private lemma clampInterval_eq_self {δ w : ℝ} (hw : |w| ≤ δ) :
    clampInterval δ w = w := by
  rcases abs_le.mp hw with ⟨hlo, hhi⟩
  dsimp [clampInterval]
  rw [min_eq_right hhi, max_eq_right hlo]

private lemma abs_clampInterval_sub_le (δ w₁ w₂ : ℝ) :
    |clampInterval δ w₁ - clampInterval δ w₂| ≤ |w₁ - w₂| := by
  dsimp [clampInterval]
  have h1 : |min δ w₁ - min δ w₂| ≤ |w₁ - w₂| := by
    rcases le_total w₁ δ with h₁ | h₁ <;> rcases le_total w₂ δ with h₂ | h₂
    · rw [min_eq_right h₁, min_eq_right h₂]
    · rw [min_eq_right h₁, min_eq_left h₂]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [min_eq_left h₁, min_eq_right h₂]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_left h₁, min_eq_left h₂, sub_self, abs_zero]
      exact abs_nonneg _
  have h2 : |max (-δ) (min δ w₁) - max (-δ) (min δ w₂)| ≤ |min δ w₁ - min δ w₂| := by
    set a := min δ w₁
    set b := min δ w₂
    rcases le_total (-δ) a with ha | ha <;> rcases le_total (-δ) b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_right hb]
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]
      exact abs_nonneg _
  exact h2.trans h1

private lemma tail_integrableOn {lam M T : ℝ} (hlam : 0 < lam) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_bd : ∀ s ≤ T, |ψ s| ≤ M) {τ : ℝ} (hτ : τ ≤ T) :
    IntegrableOn (fun s ↦ Real.exp (lam * s) * ψ s) (Set.Iic τ) := by
  have hM : 0 ≤ M := (abs_nonneg (ψ τ)).trans (hψ_bd τ hτ)
  refine ((integrableOn_exp_mul_Iic hlam τ).const_mul M).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      hψ_cont).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Iic]
  refine Eventually.of_forall fun s hs ↦ ?_
  have hsT : s ≤ T := (mem_Iic.mp hs).trans hτ
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm M]
  exact mul_le_mul_of_nonneg_left (hψ_bd s hsT) (Real.exp_pos _).le

private lemma tail_integral_split {lam M T : ℝ} (hlam : 0 < lam) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_bd : ∀ s ≤ T, |ψ s| ≤ M) {τ : ℝ} (hτ : τ ≤ T) :
    (∫ s in Set.Iic τ, Real.exp (lam * s) * ψ s) =
      (∫ s in Set.Iic T, Real.exp (lam * s) * ψ s) +
        ∫ s in T..τ, Real.exp (lam * s) * ψ s := by
  have hdisj : Disjoint (Set.Iic τ) (Set.Ioc τ T) := Iic_disjoint_Ioc le_rfl
  have hunion : Set.Iic τ ∪ Set.Ioc τ T = Set.Iic T := Iic_union_Ioc_eq_Iic hτ
  have hi1 := tail_integrableOn hlam hψ_cont hψ_bd hτ
  have hi2 : IntegrableOn (fun s ↦ Real.exp (lam * s) * ψ s) (Set.Ioc τ T) :=
    (tail_integrableOn hlam hψ_cont hψ_bd le_rfl).mono_set Ioc_subset_Iic_self
  have hu := setIntegral_union hdisj measurableSet_Ioc hi1 hi2
  rw [hunion, ← intervalIntegral.integral_of_le hτ] at hu
  have hsym := intervalIntegral.integral_symm (μ := volume) (f := fun s ↦ Real.exp (lam * s) * ψ s)
    τ T
  linarith

private lemma tail_hasDerivAt {lam M T : ℝ} (hlam : 0 < lam) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_bd : ∀ s ≤ T, |ψ s| ≤ M) {τ : ℝ} (hτ : τ < T) :
    HasDerivAt (fun t ↦ Real.exp (-lam * t) *
        ∫ s in Set.Iic (min t T), Real.exp (lam * s) * ψ s)
      (-lam * (Real.exp (-lam * τ) * ∫ s in Set.Iic τ, Real.exp (lam * s) * ψ s) + ψ τ) τ := by
  let C : ℝ := ∫ s in Set.Iic T, Real.exp (lam * s) * ψ s
  let G : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * (C + ∫ s in T..t, Real.exp (lam * s) * ψ s)
  have hfc : Continuous (fun s ↦ Real.exp (lam * s) * ψ s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hψ_cont
  have hd_int : HasDerivAt (fun t ↦ C + ∫ s in T..t, Real.exp (lam * s) * ψ s)
      (Real.exp (lam * τ) * ψ τ) τ := by
    simpa using (hfc.integral_hasStrictDerivAt T τ).hasDerivAt.const_add C
  have hd_arg : HasDerivAt (fun t : ℝ ↦ -lam * t) (-lam) τ := by
    simpa using (hasDerivAt_id τ).const_mul (-lam)
  have hd_exp : HasDerivAt (fun t ↦ Real.exp (-lam * t)) (-lam * Real.exp (-lam * τ)) τ :=
    hd_arg.exp.congr_deriv (by ring)
  have hd_G : HasDerivAt G
      ((-lam * Real.exp (-lam * τ)) * (C + ∫ s in T..τ, Real.exp (lam * s) * ψ s) +
        Real.exp (-lam * τ) * (Real.exp (lam * τ) * ψ τ)) τ :=
    hd_exp.mul hd_int
  have heq_G : G =ᶠ[𝓝 τ] fun t ↦ Real.exp (-lam * t) *
      ∫ s in Set.Iic (min t T), Real.exp (lam * s) * ψ s := by
    filter_upwards [Iio_mem_nhds hτ] with t ht
    have htle : t ≤ T := ht.le
    dsimp only [G]
    rw [min_eq_left htle, tail_integral_split hlam hψ_cont hψ_bd htle]
  have hd' := hd_G.congr_of_eventuallyEq heq_G.symm
  refine hd'.congr_deriv ?_
  have hsplit := tail_integral_split hlam hψ_cont hψ_bd hτ.le
  rw [← hsplit]
  have hexp_cancel : Real.exp (-lam * τ) * Real.exp (lam * τ) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    -lam * Real.exp (-lam * τ) * (∫ s in Set.Iic τ, Real.exp (lam * s) * ψ s) +
        Real.exp (-lam * τ) * (Real.exp (lam * τ) * ψ τ)
        = -lam * (Real.exp (-lam * τ) * ∫ s in Set.Iic τ, Real.exp (lam * s) * ψ s) +
          (Real.exp (-lam * τ) * Real.exp (lam * τ)) * ψ τ := by ring
    _ = _ := by rw [hexp_cancel, one_mul]

private lemma tail_continuous_ext {lam M T : ℝ} (hlam : 0 < lam) {ψ : ℝ → ℝ}
    (hψ_cont : Continuous ψ) (hψ_bd : ∀ s ≤ T, |ψ s| ≤ M) :
    Continuous (fun t ↦ Real.exp (-lam * t) *
      ∫ s in Set.Iic (min t T), Real.exp (lam * s) * ψ s) := by
  let C : ℝ := ∫ s in Set.Iic T, Real.exp (lam * s) * ψ s
  let G : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * (C + ∫ s in T..t, Real.exp (lam * s) * ψ s)
  have hfc : Continuous (fun s ↦ Real.exp (lam * s) * ψ s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hψ_cont
  have hG_cont : Continuous G := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul ?_
    exact continuous_const.add (continuous_iff_continuousAt.mpr fun t ↦
      (hfc.integral_hasStrictDerivAt T t).hasDerivAt.continuousAt)
  have heq : (fun t ↦ Real.exp (-lam * t) *
      ∫ s in Set.Iic (min t T), Real.exp (lam * s) * ψ s) =
      fun t ↦ G (min t T) * Real.exp (-lam * (t - min t T)) := by
    ext t
    have hm : min t T ≤ T := min_le_right t T
    dsimp only [G]
    rw [← tail_integral_split hlam hψ_cont hψ_bd hm]
    have hexp :
        Real.exp (-lam * min t T) * Real.exp (-lam * (t - min t T)) = Real.exp (-lam * t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (-lam * t) * ∫ s in Set.Iic (min t T), Real.exp (lam * s) * ψ s
          = (Real.exp (-lam * min t T) * Real.exp (-lam * (t - min t T))) *
              ∫ s in Set.Iic (min t T), Real.exp (lam * s) * ψ s := by rw [hexp]
      _ = _ := by ring
  rw [heq]
  exact (hG_cont.comp (continuous_id.min continuous_const)).mul
    (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub
      (continuous_id.min continuous_const))))

private lemma tail_integral_bound {lam B T : ℝ} (hlam : 0 < lam) (_hB : 0 ≤ B)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_bd : ∀ s ≤ T, |ψ s| ≤ B) {τ : ℝ} (hτ : τ ≤ T) :
    |Real.exp (-lam * τ) * ∫ s in Set.Iic τ, Real.exp (lam * s) * ψ s| ≤ B / lam := by
  have hint := tail_integrableOn hlam hψ_cont hψ_bd hτ
  have hi_exp := (integrableOn_exp_mul_Iic hlam τ).const_mul B
  have hnorm_le : ‖∫ s in Set.Iic τ, Real.exp (lam * s) * ψ s‖ ≤
      ∫ s in Set.Iic τ, B * Real.exp (lam * s) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine integral_mono_ae hint.norm hi_exp ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
    have hsT : s ≤ T := (mem_Iic.mp hs).trans hτ
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hψ_bd s hsT) (Real.exp_pos _).le
  have hexp_int : (∫ s in Set.Iic τ, B * Real.exp (lam * s)) = B * (Real.exp (lam * τ) / lam) := by
    rw [integral_const_mul, integral_exp_mul_Iic hlam τ]
  rw [Real.norm_eq_abs] at hnorm_le
  rw [hexp_int] at hnorm_le
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_mul : Real.exp (-lam * τ) * (B * (Real.exp (lam * τ) / lam)) = B / lam := by
    have h1 : Real.exp (-lam * τ) * Real.exp (lam * τ) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      Real.exp (-lam * τ) * (B * (Real.exp (lam * τ) / lam))
          = (Real.exp (-lam * τ) * Real.exp (lam * τ)) * (B / lam) := by ring
      _ = B / lam := by rw [h1, one_mul]
  calc
    Real.exp (-lam * τ) * |∫ s in Set.Iic τ, Real.exp (lam * s) * ψ s|
        ≤ Real.exp (-lam * τ) * (B * (Real.exp (lam * τ) / lam)) :=
          mul_le_mul_of_nonneg_left hnorm_le (Real.exp_pos _).le
    _ = B / lam := hexp_mul

/-- Existence of a 1D unstable asymptotic orbit `y'(τ) = g(x(τ), y(τ))` with `y(τ) → s₀` as
`τ → -∞`, given `x(τ) → x₀`, equilibrium `g(x₀, s₀) = 0`, transverse contraction
`∂_y g(x₀, s₀) < 0`, and uniform vertical Lipschitz constant along `x(τ)`. -/
theorem exists_unstable_orbit_of_deriv_neg {g : ℝ → ℝ → ℝ} {xFlow : ℝ → ℝ} {x₀ s₀ : ℝ}
    (hx_cont : Continuous xFlow) (hx_bot : Tendsto xFlow atBot (𝓝 x₀))
    (hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2))
    (hg_diff : ∀ x y : ℝ, DifferentiableAt ℝ (g x) y)
    (hg_dy_cont : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (g p.1) p.2) (x₀, s₀))
    (hg_lip : ∃ K : ℝ, ∀ τ y₁ y₂ : ℝ, |g (xFlow τ) y₁ - g (xFlow τ) y₂| ≤ K * |y₁ - y₂|)
    (hg_zero : g x₀ s₀ = 0) (hg_neg : deriv (g x₀) s₀ < 0) :
    ∃ y : ℝ → ℝ, (∀ τ : ℝ, HasDerivAt y (g (xFlow τ) (y τ)) τ) ∧ Tendsto y atBot (𝓝 s₀) := by
  set lam : ℝ := -deriv (g x₀) s₀
  have hlam : 0 < lam := neg_pos.mpr hg_neg
  let h : ℝ → ℝ → ℝ := fun x w ↦ g x (s₀ + w) + lam * w
  have hh_cont : Continuous (fun p : ℝ × ℝ ↦ h p.1 p.2) :=
    (hg_cont.comp (continuous_fst.prodMk (continuous_const.add continuous_snd))).add
      (continuous_const.mul continuous_snd)
  have hh_zero : h x₀ 0 = 0 := by simp [h, hg_zero]
  have hh_deriv : ∀ x w : ℝ, HasDerivAt (h x) (deriv (g x) (s₀ + w) + lam) w := fun x w ↦ by
    have hcomp : HasDerivAt (fun y ↦ g x (s₀ + y)) (deriv (g x) (s₀ + w) * (0 + 1)) w :=
      (hg_diff x (s₀ + w)).hasDerivAt.comp w ((hasDerivAt_const w s₀).add (hasDerivAt_id w))
    exact (hcomp.fun_add ((hasDerivAt_id w).const_mul lam)).congr_deriv (by ring)
  have hh_dy : ∀ x w : ℝ, deriv (h x) w = deriv (g x) (s₀ + w) + lam := fun x w ↦
    (hh_deriv x w).deriv
  have hh_dy_cont : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (h p.1) p.2) (x₀, 0) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (h p.1) p.2) =
        fun p : ℝ × ℝ ↦ deriv (g p.1) (s₀ + p.2) + lam := by
      ext p; exact hh_dy p.1 p.2
    rw [heq]
    have hadd : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1, s₀ + p.2)) (x₀, 0) :=
      (continuous_fst.continuousAt).prodMk
        (continuousAt_const.add continuous_snd.continuousAt)
    have h0 : (x₀, s₀ + (0 : ℝ)) = (x₀, s₀) := by simp
    have hcomp : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (g p.1) (s₀ + p.2)) (x₀, 0) :=
      ContinuousAt.comp (g := fun p : ℝ × ℝ ↦ deriv (g p.1) p.2) (h0 ▸ hg_dy_cont) hadd
    exact hcomp.add continuousAt_const
  have hh_dy_zero : deriv (h x₀) 0 = 0 := by
    rw [hh_dy, add_zero]; dsimp [lam]; ring
  obtain ⟨ρ₁, hρ₁, hdy_ball⟩ := Metric.continuousAt_iff.mp hh_dy_cont (lam / 3) (by positivity)
  set δ₀ : ℝ := ρ₁ / 2
  set η₁ : ℝ := ρ₁ / 2
  have hδ₀ : 0 < δ₀ := half_pos hρ₁
  have hη₁ : 0 < η₁ := half_pos hρ₁
  have hh_dy_bd : ∀ x w : ℝ, |x - x₀| ≤ η₁ → |w| ≤ δ₀ → |deriv (h x) w| ≤ lam / 3 := by
    intro x w hx hw
    have hdist : dist (x, w) (x₀, (0 : ℝ)) < ρ₁ := by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt (hx.trans_lt (by dsimp only [η₁]; linarith))
        (hw.trans_lt (by dsimp only [δ₀]; linarith))
    have hlt := hdy_ball hdist
    rw [hh_dy_zero, Real.dist_eq, sub_zero] at hlt
    exact hlt.le
  have hh_x0_cont : ContinuousAt (fun x ↦ h x 0) x₀ :=
    hh_cont.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
  obtain ⟨η₂, hη₂, hx0_ball⟩ :=
    Metric.continuousAt_iff.mp hh_x0_cont ((lam / 3) * δ₀) (by positivity)
  set η : ℝ := min η₁ η₂ / 2
  have hη : 0 < η := by positivity
  obtain ⟨T, hT⟩ := eventually_atBot.mp
    (hx_bot.eventually (Metric.closedBall_mem_nhds x₀ hη))
  have hh_lip_s : ∀ s ≤ T, ∀ w₁ w₂ : ℝ, |w₁| ≤ δ₀ → |w₂| ≤ δ₀ →
      |h (xFlow s) w₁ - h (xFlow s) w₂| ≤ (lam / 3) * |w₁ - w₂| := by
    intro s hs w₁ w₂ hw₁ hw₂
    have hx_le : |xFlow s - x₀| ≤ η₁ := by
      have h1 : dist (xFlow s) x₀ ≤ η := hT s hs
      rw [Real.dist_eq] at h1
      exact h1.trans (by dsimp only [η]; linarith [min_le_left η₁ η₂])
    have hdiff : ∀ w ∈ Set.Icc (-δ₀) δ₀, DifferentiableAt ℝ (h (xFlow s)) w := fun w _ ↦
      (hh_deriv (xFlow s) w).differentiableAt
    have hbd : ∀ w ∈ Set.Icc (-δ₀) δ₀, ‖deriv (h (xFlow s)) w‖ ≤ lam / 3 := fun w hw ↦ by
      rw [Real.norm_eq_abs]
      exact hh_dy_bd (xFlow s) w hx_le (abs_le.mpr hw)
    simpa only [Real.norm_eq_abs] using
      (convex_Icc (-δ₀) δ₀).norm_image_sub_le_of_norm_deriv_le hdiff hbd
        (abs_le.mp hw₂) (abs_le.mp hw₁)
  have hh_0_bd : ∀ s ≤ T, |h (xFlow s) 0| ≤ (lam / 3) * δ₀ := by
    intro s hs
    have h1 : dist (xFlow s) x₀ ≤ η := hT s hs
    rw [Real.dist_eq] at h1
    have hlt := hx0_ball (by
      rw [Real.dist_eq]
      exact h1.trans_lt (by dsimp only [η]; linarith [min_le_right η₁ η₂]))
    rw [hh_zero, Real.dist_eq, sub_zero] at hlt
    exact hlt.le
  have hh_tot_bd : ∀ s ≤ T, ∀ w : ℝ, |w| ≤ δ₀ →
      |h (xFlow s) w| ≤ (2 * lam / 3) * δ₀ := by
    intro s hs w hw
    have h1 := hh_lip_s s hs w 0 hw (by rw [abs_zero]; exact hδ₀.le)
    rw [sub_zero] at h1
    have h2 := hh_0_bd s hs
    have hlam3 : 0 ≤ lam / 3 := by positivity
    calc
      |h (xFlow s) w| = |(h (xFlow s) w - h (xFlow s) 0) + h (xFlow s) 0| := by ring_nf
      _ ≤ |h (xFlow s) w - h (xFlow s) 0| + |h (xFlow s) 0| := abs_add_le _ _
      _ ≤ (lam / 3) * |w| + (lam / 3) * δ₀ := add_le_add h1 h2
      _ ≤ (lam / 3) * δ₀ + (lam / 3) * δ₀ := by gcongr
      _ = (2 * lam / 3) * δ₀ := by ring
  let ψ : BoundedContinuousFunction (Set.Iic T) ℝ → ℝ → ℝ := fun u s ↦
    h (xFlow s) (clampInterval δ₀ (u ⟨min s T, min_le_right s T⟩))
  have hψ_cont : ∀ u : BoundedContinuousFunction (Set.Iic T) ℝ, Continuous (ψ u) := fun u ↦ by
    refine hh_cont.comp (hx_cont.prodMk ?_)
    have hcl : Continuous (clampInterval δ₀) :=
      continuous_const.max (continuous_const.min continuous_id)
    have hsub : Continuous (fun s : ℝ ↦ (⟨min s T, min_le_right s T⟩ : Set.Iic T)) :=
      Continuous.subtype_mk (continuous_id.min continuous_const) _
    exact hcl.comp (u.continuous.comp hsub)
  have hψ_bd : ∀ u : BoundedContinuousFunction (Set.Iic T) ℝ,
      ∀ s ≤ T, |ψ u s| ≤ (2 * lam / 3) * δ₀ :=
    fun u s hs ↦ hh_tot_bd s hs _ (abs_clampInterval_le hδ₀.le _)
  let Φ : BoundedContinuousFunction (Set.Iic T) ℝ → BoundedContinuousFunction (Set.Iic T) ℝ :=
    fun u ↦ BoundedContinuousFunction.mkOfBound
      (⟨fun t : Set.Iic T ↦
          Real.exp (-lam * (t : ℝ)) * ∫ s in Set.Iic (t : ℝ), Real.exp (lam * s) * ψ u s,
        by
          have hc := (tail_continuous_ext hlam (hψ_cont u) (hψ_bd u)).comp
            (continuous_subtype_val : Continuous (Subtype.val : Set.Iic T → ℝ))
          refine hc.congr fun t ↦ ?_
          dsimp only [Function.comp_apply]
          rw [min_eq_left (mem_Iic.mp t.2)]⟩ : C(Set.Iic T, ℝ))
      (2 * ((2 / 3) * δ₀))
      (fun t₁ t₂ ↦ by
        rw [Real.dist_eq]
        have h1 := tail_integral_bound hlam (by positivity) (hψ_cont u) (hψ_bd u) t₁.2
        have h2 := tail_integral_bound hlam (by positivity) (hψ_cont u) (hψ_bd u) t₂.2
        have heq_div : (2 * lam / 3) * δ₀ / lam = (2 / 3) * δ₀ := by
          field_simp [hlam.ne']
        rw [heq_div] at h1 h2
        dsimp only [ContinuousMap.coe_mk]
        calc
          |(Real.exp (-lam * (t₁ : ℝ)) * ∫ s in Set.Iic (t₁ : ℝ), Real.exp (lam * s) * ψ u s) -
              Real.exp (-lam * (t₂ : ℝ)) * ∫ s in Set.Iic (t₂ : ℝ), Real.exp (lam * s) * ψ u s|
              ≤ |Real.exp (-lam * (t₁ : ℝ)) *
                    ∫ s in Set.Iic (t₁ : ℝ), Real.exp (lam * s) * ψ u s| +
                  |Real.exp (-lam * (t₂ : ℝ)) *
                    ∫ s in Set.Iic (t₂ : ℝ), Real.exp (lam * s) * ψ u s| := abs_sub _ _
          _ ≤ (2 / 3) * δ₀ + (2 / 3) * δ₀ := add_le_add h1 h2
          _ = 2 * ((2 / 3) * δ₀) := by ring)
  have hΦ_apply : ∀ u (t : Set.Iic T),
      Φ u t = Real.exp (-lam * (t : ℝ)) * ∫ s in Set.Iic (t : ℝ), Real.exp (lam * s) * ψ u s :=
    fun u t ↦ rfl
  have hΦ_norm : ∀ u : BoundedContinuousFunction (Set.Iic T) ℝ, ‖Φ u‖ ≤ (2 / 3) * δ₀ := fun u ↦ by
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro t
    rw [Real.norm_eq_abs, hΦ_apply]
    have h1 := tail_integral_bound hlam (by positivity) (hψ_cont u) (hψ_bd u) t.2
    have heq_div : (2 * lam / 3) * δ₀ / lam = (2 / 3) * δ₀ := by
      field_simp [hlam.ne']
    rwa [heq_div] at h1
  let K_contr : NNReal := ⟨1 / 3, by norm_num⟩
  have hK_lt : K_contr < 1 := by
    change (1 / 3 : ℝ) < 1
    norm_num
  have hΦ_lip : ContractingWith K_contr Φ := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    simp only [dist_eq_norm]
    have hK_coe : (K_contr : ℝ) = 1 / 3 := rfl
    rw [hK_coe]
    have hcoeff : (0 : ℝ) ≤ (1 / 3) * ‖u₁ - u₂‖ := by positivity
    refine (BoundedContinuousFunction.norm_le hcoeff).mpr fun t ↦ ?_
    rw [FunLike.coe_sub, Pi.sub_apply, hΦ_apply, hΦ_apply, Real.norm_eq_abs]
    have hi1 := tail_integrableOn hlam (hψ_cont u₁) (hψ_bd u₁) t.2
    have hi2 := tail_integrableOn hlam (hψ_cont u₂) (hψ_bd u₂) t.2
    rw [← mul_sub, ← integral_sub hi1 hi2]
    have hdiff_sub : ∀ s : ℝ, Real.exp (lam * s) * ψ u₁ s - Real.exp (lam * s) * ψ u₂ s =
        Real.exp (lam * s) * (ψ u₁ s - ψ u₂ s) := fun s ↦ by ring
    have hsub_bd : ∀ s ≤ T, |ψ u₁ s - ψ u₂ s| ≤ (lam / 3) * ‖u₁ - u₂‖ := by
      intro s hs
      dsimp only [ψ]
      have hc1 := abs_clampInterval_le hδ₀.le (u₁ ⟨min s T, min_le_right s T⟩)
      have hc2 := abs_clampInterval_le hδ₀.le (u₂ ⟨min s T, min_le_right s T⟩)
      refine (hh_lip_s s hs _ _ hc1 hc2).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (abs_clampInterval_sub_le δ₀ _ _).trans ?_
      simpa [Real.norm_eq_abs] using (u₁ - u₂).norm_coe_le_norm ⟨min s T, min_le_right s T⟩
    have h_int_bd := tail_integral_bound hlam (by positivity)
      ((hψ_cont u₁).sub (hψ_cont u₂)) hsub_bd t.2
    have hcong : (∫ s in Set.Iic (t : ℝ), Real.exp (lam * s) * ψ u₁ s -
        Real.exp (lam * s) * ψ u₂ s) =
        ∫ s in Set.Iic (t : ℝ), Real.exp (lam * s) * (ψ u₁ s - ψ u₂ s) := by
      congr 1 with s; exact hdiff_sub s
    rw [hcong]
    refine h_int_bd.trans_eq ?_
    field_simp [hlam.ne']
  obtain ⟨u, hu_fix, -⟩ := hΦ_lip.exists_fixedPoint 0 (edist_ne_top 0 (Φ 0))
  have hu_norm : ‖u‖ ≤ (2 / 3) * δ₀ := by
    rw [← hu_fix.eq]
    exact hΦ_norm u
  have hu_le_δ : ∀ t : Set.Iic T, |u t| ≤ δ₀ := fun t ↦ by
    have h1 : |u t| ≤ ‖u‖ := by
      simpa [Real.norm_eq_abs] using u.norm_coe_le_norm t
    linarith [hu_norm, hδ₀]
  let uExt : ℝ → ℝ := fun τ ↦ u ⟨min τ T, min_le_right τ T⟩
  have huExt_cont : Continuous uExt :=
    u.continuous.comp (Continuous.subtype_mk (continuous_id.min continuous_const) _)
  have huExt_le_δ : ∀ τ : ℝ, |uExt τ| ≤ δ₀ := fun τ ↦ hu_le_δ _
  have hu_eq : ∀ t : Set.Iic T,
      u t = Real.exp (-lam * (t : ℝ)) * ∫ s in Set.Iic (t : ℝ),
        Real.exp (lam * s) * h (xFlow s) (uExt s) := by
    intro t
    have hfix := DFunLike.congr_fun hu_fix.eq.symm t
    rw [hΦ_apply] at hfix
    refine hfix.trans ?_
    congr 2
    ext s
    dsimp only [ψ, uExt]
    rw [clampInterval_eq_self (hu_le_δ _)]
  have hu_tendsto : ∀ n : ℕ, ∃ S ≤ T, ∀ τ ≤ S, |uExt τ| ≤ (1 / 2 : ℝ) ^ n * δ₀ := by
    intro n
    induction n with
    | zero =>
      refine ⟨T, le_rfl, fun τ _ ↦ ?_⟩
      simpa using huExt_le_δ τ
    | succ n ih =>
      obtain ⟨S, hST, hS⟩ := ih
      set r : ℝ := (1 / 2 : ℝ) ^ n * δ₀
      have hr : 0 < r := by positivity
      obtain ⟨η₃, hη₃, hx0_ball₃⟩ :=
        Metric.continuousAt_iff.mp hh_x0_cont ((lam / 12) * r) (by positivity)
      obtain ⟨S₁, hS₁⟩ := eventually_atBot.mp
        (hx_bot.eventually (Metric.ball_mem_nhds x₀ hη₃))
      refine ⟨min S S₁, (min_le_left S S₁).trans hST, fun τ hτ ↦ ?_⟩
      have hτT : τ ≤ T := hτ.trans ((min_le_left S S₁).trans hST)
      have hτS₁ : τ ≤ S₁ := hτ.trans (min_le_right S S₁)
      have hτS : τ ≤ S := hτ.trans (min_le_left S S₁)
      have h_sub_bd : ∀ s ≤ τ, |h (xFlow s) (uExt s)| ≤ (5 * lam / 12) * r := by
        intro s hsτ
        have hsT : s ≤ T := hsτ.trans hτT
        have hsS : s ≤ S := hsτ.trans hτS
        have hsS₁ : s ≤ S₁ := hsτ.trans hτS₁
        have hus : |uExt s| ≤ r := hS s hsS
        have husδ : |uExt s| ≤ δ₀ := huExt_le_δ s
        have hlip := hh_lip_s s hsT _ 0 husδ (by rw [abs_zero]; exact hδ₀.le)
        rw [sub_zero] at hlip
        have h0lt := hx0_ball₃ (hS₁ s hsS₁)
        rw [hh_zero, Real.dist_eq, sub_zero] at h0lt
        have h1 : |h (xFlow s) (uExt s) - h (xFlow s) 0| ≤ (lam / 3) * r :=
          hlip.trans (mul_le_mul_of_nonneg_left hus (by positivity))
        calc
          |h (xFlow s) (uExt s)|
              = |(h (xFlow s) (uExt s) - h (xFlow s) 0) + h (xFlow s) 0| := by ring_nf
          _ ≤ |h (xFlow s) (uExt s) - h (xFlow s) 0| + |h (xFlow s) 0| := abs_add_le _ _
          _ ≤ (lam / 3) * r + (lam / 12) * r := add_le_add h1 h0lt.le
          _ = (5 * lam / 12) * r := by ring
      have hc_cont : Continuous (fun s ↦ h (xFlow s) (uExt s)) :=
        hh_cont.comp (hx_cont.prodMk huExt_cont)
      have hbd_tau := tail_integral_bound hlam (by positivity) hc_cont h_sub_bd le_rfl
      have heq_u := hu_eq ⟨τ, hτT⟩
      have huExt_τ : uExt τ = u ⟨τ, hτT⟩ := by
        dsimp only [uExt]
        congr 1; ext; exact min_eq_left hτT
      rw [← huExt_τ] at heq_u
      rw [← heq_u] at hbd_tau
      refine hbd_tau.trans ?_
      have h5 : (5 * lam / 12) * r / lam = (5 / 12 : ℝ) * r := by field_simp [hlam.ne']
      rw [h5, pow_succ']
      dsimp only [r]
      linarith
  let y_tail : ℝ → ℝ := fun t ↦ s₀ + uExt t
  have hy_tail_cont : Continuous y_tail := continuous_const.add huExt_cont
  have hy_tail_deriv : ∀ τ < T, HasDerivAt y_tail (g (xFlow τ) (y_tail τ)) τ := by
    intro τ hτ
    have hmin_eq : (fun t ↦ s₀ + Real.exp (-lam * t) *
        ∫ s in Set.Iic (min t T), Real.exp (lam * s) * ψ u s) =ᶠ[𝓝 τ] y_tail := by
      filter_upwards [Iio_mem_nhds hτ] with t ht
      have htle : t ≤ T := ht.le
      dsimp only [y_tail, uExt]
      congr 1
      have hpt : (⟨min t T, min_le_right t T⟩ : Set.Iic T) = ⟨t, htle⟩ := by
        ext; exact min_eq_left htle
      rw [hpt, hu_eq ⟨t, htle⟩, min_eq_left htle]
      congr 2
      ext s
      dsimp only [ψ, uExt]
      rw [clampInterval_eq_self (hu_le_δ _)]
    have h_int_deriv := tail_hasDerivAt hlam (hψ_cont u) (hψ_bd u) hτ
    have hd_sum := (h_int_deriv.const_add s₀).congr_of_eventuallyEq hmin_eq.symm
    refine hd_sum.congr_deriv ?_
    have h_back : Real.exp (-lam * τ) * ∫ s in Set.Iic τ, Real.exp (lam * s) * ψ u s =
        u ⟨τ, hτ.le⟩ := by
      have h_eq := hu_eq ⟨τ, hτ.le⟩
      rw [h_eq]
      congr 2
      ext s
      dsimp only [ψ, uExt]
      rw [clampInterval_eq_self (hu_le_δ _)]
    rw [h_back]
    dsimp only [ψ, y_tail, uExt]
    have hpt : (⟨min τ T, min_le_right τ T⟩ : Set.Iic T) = ⟨τ, hτ.le⟩ := by
      ext; exact min_eq_left hτ.le
    rw [hpt, clampInterval_eq_self (hu_le_δ _)]
    dsimp only [h]
    ring
  obtain ⟨K, hK_lip⟩ := hg_lip
  let F : ℝ → ℝ → ℝ := fun τ y ↦ g (xFlow τ) y
  have hF_cont : Continuous (Function.uncurry F) :=
    hg_cont.comp ((hx_cont.comp continuous_fst).prodMk continuous_snd)
  have hF_lip : ∀ τ y₁ y₂ : ℝ, ‖F τ y₁ - F τ y₂‖ ≤ K * ‖y₁ - y₂‖ := fun τ y₁ y₂ ↦ by
    simpa only [Real.norm_eq_abs] using hK_lip τ y₁ y₂
  let y : ℝ → ℝ := ODE.nonautFlowGlobal F T (y_tail T)
  refine ⟨y, fun τ ↦ ODE.hasDerivAt_nonautFlowGlobal hF_cont hF_lip T (y_tail T) τ, ?_⟩
  have hy_eq_tail : ∀ t ≤ T, y t = y_tail t := by
    intro t ht
    have h1 := ODE.nonautFlowGlobal_eq_nonautFlow (a := t) (b := T) (K := K)
      (ht₀ := ⟨ht, le_rfl⟩) (ht := ⟨le_rfl, ht⟩) hF_cont.continuousOn (fun τ _ ↦ hF_lip τ)
      (y_tail T)
    have h2 := ODE.eq_nonautFlow_of_hasDerivAt (a := t) (b := T) (t₀ := T) (K := K)
      ⟨ht, le_rfl⟩ hF_cont.continuousOn (fun τ _ ↦ hF_lip τ) hy_tail_cont.continuousOn rfl
      (fun τ hτ ↦ hy_tail_deriv τ hτ.2) ⟨le_rfl, ht⟩
    change ODE.nonautFlowGlobal F T (y_tail T) t = y_tail t
    rw [h1, ← h2]
  have hy_tail_tendsto : Tendsto y_tail atBot (𝓝 s₀) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hδ₀) (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨S, _, hS⟩ := hu_tendsto n
    rw [eventually_atBot]
    refine ⟨S, fun τ hτ ↦ ?_⟩
    rw [Real.dist_eq]
    dsimp only [y_tail]
    rw [add_sub_cancel_left]
    have h_bd := hS τ hτ
    have hlt : (1 / 2 : ℝ) ^ n * δ₀ < ε := by
      calc
        (1 / 2 : ℝ) ^ n * δ₀ < (ε / δ₀) * δ₀ := mul_lt_mul_of_pos_right hn hδ₀
        _ = ε := div_mul_cancel₀ ε hδ₀.ne'
    exact h_bd.trans_lt hlt
  refine hy_tail_tendsto.congr' ?_
  filter_upwards [eventually_le_atBot T] with t ht
  exact (hy_eq_tail t ht).symm

/-- Existence of a 1D stable asymptotic orbit `y'(τ) = g(x(τ), y(τ))` with `y(τ) → s₁` as
`τ → +∞`, given `x(τ) → x₁`, equilibrium `g(x₁, s₁) = 0`, transverse expansion
`∂_y g(x₁, s₁) > 0`, and uniform vertical Lipschitz constant along `x(τ)`. -/
theorem exists_stable_orbit_of_deriv_pos {g : ℝ → ℝ → ℝ} {xFlow : ℝ → ℝ} {x₁ s₁ : ℝ}
    (hx_cont : Continuous xFlow) (hx_top : Tendsto xFlow atTop (𝓝 x₁))
    (hg_cont : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2))
    (hg_diff : ∀ x y : ℝ, DifferentiableAt ℝ (g x) y)
    (hg_dy_cont : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (g p.1) p.2) (x₁, s₁))
    (hg_lip : ∃ K : ℝ, ∀ τ y₁ y₂ : ℝ, |g (xFlow τ) y₁ - g (xFlow τ) y₂| ≤ K * |y₁ - y₂|)
    (hg_zero : g x₁ s₁ = 0) (hg_pos : 0 < deriv (g x₁) s₁) :
    ∃ y : ℝ → ℝ, (∀ τ : ℝ, HasDerivAt y (g (xFlow τ) (y τ)) τ) ∧ Tendsto y atTop (𝓝 s₁) := by
  let gRev : ℝ → ℝ → ℝ := fun x y ↦ -g x y
  let xRev : ℝ → ℝ := fun τ ↦ xFlow (-τ)
  have hxRev_cont : Continuous xRev := hx_cont.comp continuous_neg
  have hxRev_bot : Tendsto xRev atBot (𝓝 x₁) := hx_top.comp tendsto_neg_atBot_atTop
  have hgRev_cont : Continuous (fun p : ℝ × ℝ ↦ gRev p.1 p.2) := hg_cont.neg
  have hgRev_diff : ∀ x y : ℝ, DifferentiableAt ℝ (gRev x) y := fun x y ↦ (hg_diff x y).neg
  have hgRev_dy_cont : ContinuousAt (fun p : ℝ × ℝ ↦ deriv (gRev p.1) p.2) (x₁, s₁) := by
    have heq : (fun p : ℝ × ℝ ↦ deriv (gRev p.1) p.2) =
        fun p : ℝ × ℝ ↦ -deriv (g p.1) p.2 := by
      ext p; exact (hg_diff p.1 p.2).hasDerivAt.neg.deriv
    rw [heq]
    exact hg_dy_cont.neg
  have hgRev_lip : ∃ K : ℝ, ∀ τ y₁ y₂ : ℝ,
      |gRev (xRev τ) y₁ - gRev (xRev τ) y₂| ≤ K * |y₁ - y₂| := by
    obtain ⟨K, hK⟩ := hg_lip
    refine ⟨K, fun τ y₁ y₂ ↦ ?_⟩
    dsimp only [gRev, xRev]
    rw [neg_sub_neg, abs_sub_comm (g (xFlow (-τ)) y₂)]
    exact hK (-τ) y₁ y₂
  have hgRev_zero : gRev x₁ s₁ = 0 := by simp [gRev, hg_zero]
  have hgRev_neg : deriv (gRev x₁) s₁ < 0 := by
    have hderiv : deriv (gRev x₁) s₁ = -deriv (g x₁) s₁ :=
      (hg_diff x₁ s₁).hasDerivAt.neg.deriv
    rw [hderiv]
    exact neg_lt_zero.mpr hg_pos
  obtain ⟨yRev, hyRev_d, hyRev_bot⟩ := exists_unstable_orbit_of_deriv_neg
    hxRev_cont hxRev_bot hgRev_cont hgRev_diff hgRev_dy_cont hgRev_lip hgRev_zero hgRev_neg
  refine ⟨fun τ ↦ yRev (-τ), fun τ ↦ ?_, hyRev_bot.comp tendsto_neg_atTop_atBot⟩
  have hc := (hyRev_d (-τ)).comp τ (hasDerivAt_neg τ)
  refine hc.congr_deriv ?_
  dsimp only [gRev, xRev]
  rw [neg_neg]
  ring

end

end Papers.arxiv_2112_00073
