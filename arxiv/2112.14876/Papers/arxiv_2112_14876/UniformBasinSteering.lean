module

public import Papers.arxiv_2112_14876.StochasticExtinction

import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Uniform Finite-Horizon Basin Steering for the Stochastic SIRS Model

This module establishes the deterministic flow estimates, single-jump negative-shock contraction,
and uniform finite-horizon steering lemma `exists_uniform_basin_steering` used in
`UniformBasinExtinction.lean` to prove almost-sure extinction (`Theorem 6`, `\label{Exit-thr}`)
without jump-drift monotonicity.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set Topology
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2112_14876

/-! ### 1. Deterministic Flow Bounds Along `sirFlowWith` -/

section DeterministicSteeringBounds

private lemma totalPop_nonneg_of_mem_nonnegOrthant3 {y : Fin 3 → ℝ} (hy : y ∈ nonnegOrthant3) :
    0 ≤ totalPop y := by
  rw [totalPop_def]
  linarith [hy 0, hy 1, hy 2]

private lemma one_add_eps_mul_pos_steering {Z : Type*} {ε : Z → ℝ} {B M s : ℝ}
    (hB_nn : 0 ≤ B) (hBM : B * M < 1) (hε_bd : ∀ u, |ε u| ≤ B)
    (hs0 : 0 ≤ s) (hsM : s ≤ M) (u : Z) :
    0 < 1 + ε u * s ∧ 1 + ε u * s ≤ 1 + B * M := by
  have hεu := abs_le.mp (hε_bd u)
  have hmul_lo : -(B * M) ≤ ε u * s := by nlinarith
  have hmul_hi : ε u * s ≤ B * M := mul_le_mul hεu.2 hsM hs0 hB_nn
  exact ⟨by linarith, by linarith⟩

private lemma antitoneOn_of_hasDerivWithinAt_nonpos {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hcont : ContinuousOn f (Icc a b))
    (hderiv : ∀ s ∈ interior (Icc a b), HasDerivWithinAt f (f' s) (interior (Icc a b)) s)
    (hnonpos : ∀ s ∈ interior (Icc a b), f' s ≤ 0) :
    f b ≤ f a := by
  have hneg_cont : ContinuousOn (fun s ↦ -f s) (Icc a b) := hcont.neg
  have hneg_deriv : ∀ s ∈ interior (Icc a b),
      HasDerivWithinAt (fun r ↦ -f r) (-f' s) (interior (Icc a b)) s :=
    fun s hs ↦ (hderiv s hs).neg
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hneg_cont hneg_deriv
    fun s hs ↦ neg_nonneg.mpr (hnonpos s hs)
  have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  linarith

private lemma sirFlowWith_zero_ge_aff {p : SIRParams} (hp : p.IsPos) (ξEff : ℝ)
    {y : Fin 3 → ℝ} (hy_nn : y ∈ nonnegOrthant3) {M₀ : ℝ} (hM₀ : p.θ / p.η ≤ M₀)
    (hyM : totalPop y ≤ M₀) {t : ℝ} (ht : 0 ≤ t) :
    let K_S := |ξEff| * M₀ + p.η
    (p.θ / K_S) * (1 - Real.exp (-K_S * t)) + y 0 * Real.exp (-K_S * t) ≤
      sirFlowWith p ξEff y t 0 := by
  intro K_S
  have hθ := hp.θ_pos; have hη := hp.η_pos; have hγ := hp.γ_pos; have hρ := hp.ρ_pos
  have hM₀_nn : 0 ≤ M₀ := (totalPop_nonneg_of_mem_nonnegOrthant3 hy_nn).trans hyM
  have hKS_pos : 0 < K_S := by dsimp only [K_S]; positivity
  let X := sirFlowWith p ξEff y
  let w : ℝ → ℝ := fun s ↦ Real.exp (K_S * s) * (X s 0 - p.θ / K_S)
  let proj0 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 0
  have hcont_X : ContinuousOn X (Ici 0) :=
    continuousOn_sirFlowWith ξEff hθ.le hη hγ.le hρ.le hy_nn
  have hcont_w : ContinuousOn w (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (((proj0.continuous.comp_continuousOn hcont_X).mono Icc_subset_Ici_self).sub
        continuousOn_const)
  have hw_deriv : ∀ s ∈ interior (Icc 0 t),
      HasDerivWithinAt w
        (Real.exp (K_S * s) * ((K_S - p.η - ξEff * X s 1) * X s 0 + p.ρ * X s 2))
        (interior (Icc 0 t)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hd0 := proj0.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_sirFlowWith ξEff hθ.le hη hγ.le hρ.le hy_nn hs.1.le)
    change HasDerivAt (fun r ↦ X r 0) (sirFieldWith p ξEff (X s) 0) s at hd0
    rw [sirFieldWith_zero] at hd0
    have hexp : HasDerivAt (fun r ↦ Real.exp (K_S * r)) (Real.exp (K_S * s) * K_S) s :=
      (((hasDerivAt_id s).const_mul K_S).congr_deriv (by ring)).exp
    refine ((hexp.mul (hd0.sub_const (p.θ / K_S))).congr_deriv ?_).hasDerivWithinAt
    have hθ_cancel : K_S * (p.θ / K_S) = p.θ := mul_div_cancel₀ _ hKS_pos.ne'
    calc
      Real.exp (K_S * s) * K_S * (X s 0 - p.θ / K_S) +
          Real.exp (K_S * s) * (p.θ - ξEff * X s 0 * X s 1 - p.η * X s 0 + p.ρ * X s 2)
        = Real.exp (K_S * s) *
            ((K_S - p.η - ξEff * X s 1) * X s 0 + p.ρ * X s 2 +
              (p.θ - K_S * (p.θ / K_S))) := by ring
      _ = Real.exp (K_S * s) * ((K_S - p.η - ξEff * X s 1) * X s 0 + p.ρ * X s 2) := by
          rw [hθ_cancel, sub_self, add_zero]
  have hw_nn : ∀ s ∈ interior (Icc 0 t),
      0 ≤ Real.exp (K_S * s) * ((K_S - p.η - ξEff * X s 1) * X s 0 + p.ρ * X s 2) := by
    intro s hs
    rw [interior_Icc] at hs
    have hXs_nn := sirFlowWith_mem_nonnegOrthant3 ξEff hθ.le hη hγ.le hρ.le hy_nn hs.1.le
    have hX1_le' : X s 1 ≤ M₀ :=
      (coord_le_totalPop_of_mem_nonnegOrthant3 hXs_nn 1).trans
        ((totalPop_sirFlowWith_le ξEff hθ.le hη hγ.le hρ.le hy_nn hs.1.le).trans (max_le hyM hM₀))
    have hξ_le : ξEff * X s 1 ≤ |ξEff| * M₀ :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg (hXs_nn 1)]
        exact mul_le_mul_of_nonneg_left hX1_le' (abs_nonneg _))
    have hcoeff_nn : 0 ≤ K_S - p.η - ξEff * X s 1 := by
      dsimp only [K_S]
      linarith
    exact mul_nonneg (Real.exp_pos _).le
      (add_nonneg (mul_nonneg hcoeff_nn (hXs_nn 0)) (mul_nonneg hρ.le (hXs_nn 2)))
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hcont_w hw_deriv hw_nn
  have hw0t : w 0 ≤ w t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [w] at hw0t
  have hX0 : X 0 = y := sirFlowWith_zero p ξEff y
  rw [mul_zero, Real.exp_zero, one_mul, hX0] at hw0t
  have hmul := mul_le_mul_of_nonneg_left hw0t (Real.exp_pos (-K_S * t)).le
  have hcancel : Real.exp (-K_S * t) * (Real.exp (K_S * t) * (X t 0 - p.θ / K_S)) =
      X t 0 - p.θ / K_S := by
    rw [← mul_assoc, ← Real.exp_add, show -K_S * t + K_S * t = 0 by ring, Real.exp_zero, one_mul]
  change (p.θ / K_S) * (1 - Real.exp (-K_S * t)) + y 0 * Real.exp (-K_S * t) ≤ X t 0
  linarith

private lemma exp_neg_mul_le_div {a N d t : ℝ} (ha : 0 < a) (hN : 0 < N) (hd : 0 < d)
    (ht : Real.log (N / d) / a ≤ t) :
    Real.exp (-a * t) ≤ d / N := by
  have hmul : Real.log (N / d) ≤ a * t := by
    have h1 := (div_le_iff₀ ha).mp ht
    linarith
  have hinv : (Real.exp (a * t))⁻¹ ≤ (N / d)⁻¹ :=
    inv_anti₀ (div_pos hN hd)
      ((Real.exp_log (div_pos hN hd)).symm.trans_le (Real.exp_le_exp.mpr hmul))
  rw [inv_div] at hinv
  rw [show -a * t = -(a * t) by ring, Real.exp_neg]
  exact hinv

private lemma sirFlowWith_zero_ge_floor_of_log_two_div_le {p : SIRParams} (hp : p.IsPos)
    (ξEff : ℝ) {y : Fin 3 → ℝ} (hy_nn : y ∈ nonnegOrthant3) {M₀ : ℝ} (hM₀ : p.θ / p.η ≤ M₀)
    (hyM : totalPop y ≤ M₀) {t : ℝ} (ht : Real.log 2 / (|ξEff| * M₀ + p.η) ≤ t) :
    p.θ / (2 * (|ξEff| * M₀ + p.η)) ≤ sirFlowWith p ξEff y t 0 := by
  have hθ := hp.θ_pos; have hη := hp.η_pos
  have hM₀_nn : 0 ≤ M₀ := (totalPop_nonneg_of_mem_nonnegOrthant3 hy_nn).trans hyM
  let K_S := |ξEff| * M₀ + p.η
  have hKS_pos : 0 < K_S := by dsimp only [K_S]; positivity
  have ht_nn : 0 ≤ t := (div_nonneg (Real.log_nonneg (by norm_num)) hKS_pos.le).trans ht
  have haff := sirFlowWith_zero_ge_aff hp ξEff hy_nn hM₀ hyM ht_nn
  dsimp only at haff
  have hexp_le : Real.exp (-K_S * t) ≤ 1 / 2 :=
    exp_neg_mul_le_div hKS_pos zero_lt_two zero_lt_one (by simpa only [div_one] using ht)
  have h1 : p.θ / (2 * K_S) ≤ (p.θ / K_S) * (1 - Real.exp (-K_S * t)) := by
    have heq : p.θ / (2 * K_S) = (p.θ / K_S) * (1 / 2) := by
      rw [div_mul_div_comm, mul_one, mul_comm K_S 2]
    rw [heq]
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hθ.le hKS_pos.le)
  have h2 : 0 ≤ y 0 * Real.exp (-K_S * t) := mul_nonneg (hy_nn 0) (Real.exp_pos _).le
  linarith

private lemma sirFlowWith_zero_ge_floor_of_ge {p : SIRParams} (hp : p.IsPos)
    (ξEff : ℝ) {y : Fin 3 → ℝ} (hy_nn : y ∈ nonnegOrthant3) {M₀ : ℝ} (hM₀ : p.θ / p.η ≤ M₀)
    (hyM : totalPop y ≤ M₀) (hy0 : p.θ / (2 * (|ξEff| * M₀ + p.η)) ≤ y 0)
    {t : ℝ} (ht : 0 ≤ t) :
    p.θ / (2 * (|ξEff| * M₀ + p.η)) ≤ sirFlowWith p ξEff y t 0 := by
  have hθ := hp.θ_pos; have hη := hp.η_pos
  have hM₀_nn : 0 ≤ M₀ := (totalPop_nonneg_of_mem_nonnegOrthant3 hy_nn).trans hyM
  let K_S := |ξEff| * M₀ + p.η
  have hKS_pos : 0 < K_S := by dsimp only [K_S]; positivity
  let s_floor := p.θ / (2 * K_S)
  have haff := sirFlowWith_zero_ge_aff hp ξEff hy_nn hM₀ hyM ht
  dsimp only at haff
  have hexp_le1 : Real.exp (-K_S * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have h1 : s_floor * (1 - Real.exp (-K_S * t)) ≤ (p.θ / K_S) * (1 - Real.exp (-K_S * t)) := by
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hexp_le1)
    dsimp only [s_floor]
    have h2eq : p.θ / K_S = 2 * (p.θ / (2 * K_S)) := by field_simp [hKS_pos.ne']
    linarith [div_pos hθ (show 0 < 2 * K_S by positivity)]
  have h2 : s_floor * Real.exp (-K_S * t) ≤ y 0 * Real.exp (-K_S * t) :=
    mul_le_mul_of_nonneg_right hy0 (Real.exp_pos _).le
  have hsum : s_floor * (1 - Real.exp (-K_S * t)) + s_floor * Real.exp (-K_S * t) = s_floor := by
    ring
  linarith

private lemma sirFlowWith_one_le_exp_of_bound {p : SIRParams} (hp : p.IsPos) (ξEff : ℝ)
    {y : Fin 3 → ℝ} (hy_nn : y ∈ nonnegOrthant3) {t B_rate : ℝ} (ht : 0 ≤ t)
    (hB : ∀ s ∈ Icc 0 t, ξEff * sirFlowWith p ξEff y s 0 - (p.η + p.γ) ≤ B_rate) :
    sirFlowWith p ξEff y t 1 ≤ y 1 * Real.exp (B_rate * t) := by
  have hθ := hp.θ_pos; have hη := hp.η_pos; have hγ := hp.γ_pos; have hρ := hp.ρ_pos
  let X := sirFlowWith p ξEff y
  let w : ℝ → ℝ := fun s ↦ Real.exp (-B_rate * s) * X s 1
  let proj1 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 1
  have hcont_X : ContinuousOn X (Ici 0) :=
    continuousOn_sirFlowWith ξEff hθ.le hη hγ.le hρ.le hy_nn
  have hcont_w : ContinuousOn w (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((proj1.continuous.comp_continuousOn hcont_X).mono Icc_subset_Ici_self)
  have hw_deriv : ∀ s ∈ interior (Icc 0 t),
      HasDerivWithinAt w
        (Real.exp (-B_rate * s) * ((ξEff * X s 0 - (p.η + p.γ) - B_rate) * X s 1))
        (interior (Icc 0 t)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hd1 := proj1.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_sirFlowWith ξEff hθ.le hη hγ.le hρ.le hy_nn hs.1.le)
    change HasDerivAt (fun r ↦ X r 1) (sirFieldWith p ξEff (X s) 1) s at hd1
    rw [sirFieldWith_one] at hd1
    have hexp :
        HasDerivAt (fun r ↦ Real.exp (-B_rate * r)) (Real.exp (-B_rate * s) * (-B_rate)) s :=
      (((hasDerivAt_id s).const_mul (-B_rate)).congr_deriv (by ring)).exp
    refine ((hexp.mul hd1).congr_deriv ?_).hasDerivWithinAt
    ring
  have hw_nonpos : ∀ s ∈ interior (Icc 0 t),
      Real.exp (-B_rate * s) * ((ξEff * X s 0 - (p.η + p.γ) - B_rate) * X s 1) ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    have hXs_nn := sirFlowWith_mem_nonnegOrthant3 ξEff hθ.le hη hγ.le hρ.le hy_nn hs.1.le
    have hsub : ξEff * X s 0 - (p.η + p.γ) - B_rate ≤ 0 :=
      sub_nonpos.mpr (hB s ⟨hs.1.le, hs.2.le⟩)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonpos_of_nonneg hsub (hXs_nn 1))
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos ht hcont_w hw_deriv hw_nonpos
  dsimp only [w] at hanti
  have hX0 : X 0 = y := sirFlowWith_zero p ξEff y
  rw [mul_zero, Real.exp_zero, one_mul, hX0] at hanti
  have hmul := mul_le_mul_of_nonneg_left hanti (Real.exp_pos (B_rate * t)).le
  have hcancel : Real.exp (B_rate * t) * (Real.exp (-B_rate * t) * X t 1) =
      X t 1 := by
    rw [← mul_assoc, ← Real.exp_add,
      show B_rate * t + -B_rate * t = 0 by ring, Real.exp_zero, one_mul]
  change X t 1 ≤ y 1 * Real.exp (B_rate * t)
  linarith

private lemma sirFlowWith_two_le_of_infected_le {p : SIRParams} (hp : p.IsPos) (ξEff : ℝ)
    {y : Fin 3 → ℝ} (hy_nn : y ∈ nonnegOrthant3) {t I_cap : ℝ} (ht : 0 ≤ t)
    (hI : ∀ s ∈ Icc 0 t, sirFlowWith p ξEff y s 1 ≤ I_cap) :
    sirFlowWith p ξEff y t 2 ≤
      y 2 * Real.exp (-(p.η + p.ρ) * t) + p.γ * I_cap / (p.η + p.ρ) := by
  have hθ := hp.θ_pos; have hη := hp.η_pos; have hγ := hp.γ_pos; have hρ := hp.ρ_pos
  let α := p.η + p.ρ
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  let X := sirFlowWith p ξEff y
  let w : ℝ → ℝ := fun s ↦ Real.exp (α * s) * (X s 2 - p.γ * I_cap / α)
  let proj2 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) 2
  have hcont_X : ContinuousOn X (Ici 0) :=
    continuousOn_sirFlowWith ξEff hθ.le hη hγ.le hρ.le hy_nn
  have hcont_w : ContinuousOn w (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (((proj2.continuous.comp_continuousOn hcont_X).mono Icc_subset_Ici_self).sub
        continuousOn_const)
  have hw_deriv : ∀ s ∈ interior (Icc 0 t),
      HasDerivWithinAt w (Real.exp (α * s) * (p.γ * (X s 1 - I_cap)))
        (interior (Icc 0 t)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hd2 := proj2.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_sirFlowWith ξEff hθ.le hη hγ.le hρ.le hy_nn hs.1.le)
    change HasDerivAt (fun r ↦ X r 2) (sirFieldWith p ξEff (X s) 2) s at hd2
    rw [sirFieldWith_two] at hd2
    have hexp : HasDerivAt (fun r ↦ Real.exp (α * r)) (Real.exp (α * s) * α) s :=
      (((hasDerivAt_id s).const_mul α).congr_deriv (by ring)).exp
    refine ((hexp.mul (hd2.sub_const (p.γ * I_cap / α))).congr_deriv ?_).hasDerivWithinAt
    have hα_cancel : α * (p.γ * I_cap / α) = p.γ * I_cap := mul_div_cancel₀ _ hα_pos.ne'
    calc
      Real.exp (α * s) * α * (X s 2 - p.γ * I_cap / α) +
          Real.exp (α * s) * (p.γ * X s 1 - (p.η + p.ρ) * X s 2)
        = Real.exp (α * s) *
            (p.γ * (X s 1 - I_cap) + (p.γ * I_cap - α * (p.γ * I_cap / α))) := by
          dsimp only [α]; ring
      _ = Real.exp (α * s) * (p.γ * (X s 1 - I_cap)) := by
          rw [hα_cancel, sub_self, add_zero]
  have hw_nonpos : ∀ s ∈ interior (Icc 0 t),
      Real.exp (α * s) * (p.γ * (X s 1 - I_cap)) ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos hγ.le (sub_nonpos.mpr (hI s ⟨hs.1.le, hs.2.le⟩)))
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos ht hcont_w hw_deriv hw_nonpos
  dsimp only [w] at hanti
  have hX0 : X 0 = y := sirFlowWith_zero p ξEff y
  rw [mul_zero, Real.exp_zero, one_mul, hX0] at hanti
  have hmul := mul_le_mul_of_nonneg_left hanti (Real.exp_pos (-α * t)).le
  have hcancel : Real.exp (-α * t) * (Real.exp (α * t) * (X t 2 - p.γ * I_cap / α)) =
      X t 2 - p.γ * I_cap / α := by
    rw [← mul_assoc, ← Real.exp_add, show -α * t + α * t = 0 by ring, Real.exp_zero, one_mul]
  have hrhs : Real.exp (-α * t) * (y 2 - p.γ * I_cap / α) =
      y 2 * Real.exp (-α * t) - (p.γ * I_cap / α) * Real.exp (-α * t) := by ring
  have hpos_term : 0 ≤ (p.γ * I_cap / α) * Real.exp (-α * t) := by
    have hI0 := hI 0 ⟨le_rfl, ht⟩
    rw [sirFlowWith_zero] at hI0
    have hI_nn : 0 ≤ I_cap := (hy_nn 1).trans hI0
    positivity
  change X t 2 ≤ y 2 * Real.exp (-α * t) + p.γ * I_cap / α
  linarith

end DeterministicSteeringBounds

/-! ### 2. Pathwise Zero-Jump and Single-Jump Slab Controls -/

section SlabControls

private lemma safeFlow_eq_sirFlowWith {p : SIRParams} {ξEff : ℝ} {x : Fin 3 → ℝ} {t : ℝ}
    (hx : x ∈ nonnegOrthant3) (ht : 0 ≤ t) :
    safeFlow p ξEff x t = sirFlowWith p ξEff x t := by
  classical
  change (if x ∈ nonnegOrthant3 then sirFlowWith p ξEff x (max t 0) else x) = _
  rw [ite_eq_left hx, max_eq_left ht]

private lemma shiftJumpMeasure_Ioc_prod {Z : Type*} [MeasurableSpace Z]
    (a b : ℝ≥0) {B : Set Z} (hB : MeasurableSet B) (μ : Measure (ℝ≥0 × Z)) :
    shiftJumpMeasure a μ (Ioc 0 b ×ˢ B) = μ (Ioc a (a + b) ×ˢ B) := by
  have hm_pair : Measurable (fun q : ℝ≥0 × Z ↦ (q.1 - a, q.2)) :=
    (measurable_fst.sub measurable_const).prodMk measurable_snd
  have hpre : (fun q : ℝ≥0 × Z ↦ (q.1 - a, q.2)) ⁻¹' (Ioc 0 b ×ˢ B) ∩
      (Ioi a ×ˢ Set.univ) = Ioc a (a + b) ×ˢ B := by
    ext q
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioi,
      Set.mem_univ, and_true]
    constructor
    · rintro ⟨⟨⟨_, h1⟩, hB'⟩, h2⟩
      exact ⟨⟨h2, tsub_le_iff_left.mp h1⟩, hB'⟩
    · rintro ⟨⟨h1, h2⟩, hB'⟩
      exact ⟨⟨⟨tsub_pos_of_lt h1, tsub_le_iff_left.mpr h2⟩, hB'⟩, h1⟩
  rw [shiftJumpMeasure_def, Measure.map_apply hm_pair (measurableSet_Ioc.prod hB),
    Measure.restrict_apply (hm_pair (measurableSet_Ioc.prod hB)), hpre]

private lemma IsSimpleJumpMeasure.sirJumpSol_zero_jump {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} {ν : Measure Z} {ε : Z → ℝ}
    {y : Fin 3 → ℝ} (hy : y ∈ nonnegOrthant3) {μ : Measure (ℝ≥0 × Z)}
    (hμ : IsSimpleJumpMeasure μ) {T : ℝ≥0} (hzero : μ (Ioc 0 T ×ˢ Set.univ) = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    sirJumpSol p ν ε μ y t = sirFlowWith p (effRate p ν ε) y t := by
  have hcnt_T : jumpCount μ T = 0 := by
    have h0 : (μ.map Prod.fst) (Iic T) = 0 := by
      have hunion : ({0} : Set ℝ≥0) ∪ Ioc 0 T = Iic T := by
        ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc, Set.mem_Iic]
        constructor
        · rintro (rfl | h); exacts [zero_le, h.2]
        · intro h; exact (eq_or_lt_of_le (zero_le : 0 ≤ x)).imp Eq.symm fun hx ↦ ⟨hx, h⟩
      have hsing : (μ.map Prod.fst) {0} = 0 := by
        rw [Measure.map_apply measurable_fst (measurableSet_singleton 0)]
        simpa [show Prod.fst ⁻¹' {(0 : ℝ≥0)} = ({0} ×ˢ Set.univ : Set (ℝ≥0 × Z)) by
          ext q; simp] using hμ.1
      have hioc : (μ.map Prod.fst) (Ioc 0 T) = 0 := by
        rw [Measure.map_apply measurable_fst measurableSet_Ioc]
        simpa [show Prod.fst ⁻¹' Ioc 0 T = Ioc 0 T ×ˢ Set.univ by ext q; simp] using hzero
      rw [← hunion, measure_union (by rw [Set.disjoint_singleton_left]; simp) measurableSet_Ioc,
        hsing, hioc, zero_add]
    have hc := hμ.jumpCount_eq_self T
    rw [h0] at hc
    exact_mod_cast hc
  have htnn_le : t.toNNReal ≤ T := by
    rw [← Real.toNNReal_coe (r := T)]
    exact Real.toNNReal_le_toNNReal ht.2
  have hcnt_t : jumpCount μ t.toNNReal = 0 := by
    have : IsLocallyFiniteMeasure (μ.map Prod.fst) := hμ.2.1
    have hle_m := measure_mono (μ := μ.map Prod.fst) (Iic_subset_Iic.mpr htnn_le)
    rw [← hμ.jumpCount_eq_self, ← hμ.jumpCount_eq_self, hcnt_T] at hle_m
    have hle_c : jumpCount μ t.toNNReal ≤ 0 := by exact_mod_cast hle_m
    omega
  rw [sirJumpSol_def]
  change safeFlow p (effRate p ν ε) (jumpStateSeq p ν ε y μ (jumpCount μ t.toNNReal))
    (t - prevJumpTime μ (jumpCount μ t.toNNReal)) = _
  rw [hcnt_t, jumpStateSeq_zero, prevJumpTime_zero, sub_zero,
    safeFlow_eq_sirFlowWith hy ht.1]

private lemma IsSimpleJumpMeasure.sirJumpSol_single_jump {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsPos) {ν : Measure Z}
    {ε : Z → ℝ} {M₀ : ℝ} (hM₀ : p.θ / p.η ≤ M₀) (hbound : HasJumpPositivityBound ε M₀)
    {μ : Measure (ℝ≥0 × Z)} (hμ : IsSimpleJumpMeasure μ) {Δt : ℝ≥0}
    {A_neg : Set Z} (hA_meas : MeasurableSet A_neg) {c_neg : ℝ} (hc_neg : 0 < c_neg)
    (hA_le : ∀ u ∈ A_neg, ε u ≤ -c_neg)
    (h1_neg : μ (Ioc 0 Δt ×ˢ A_neg) = 1) (h0_pos : μ (Ioc 0 Δt ×ˢ A_negᶜ) = 0)
    {y : Fin 3 → ℝ} (hy : y ∈ posOrthant3) (hyM : totalPop y ≤ M₀)
    (hy0_floor : p.θ / (2 * (|effRate p ν ε| * M₀ + p.η)) ≤ y 0)
    (hstep_shrink :
      (1 - c_neg * (p.θ / (2 * (|effRate p ν ε| * M₀ + p.η)))) *
        Real.exp ((|effRate p ν ε| * M₀ + p.η + p.γ) * (Δt : ℝ)) ≤
      1 - c_neg * (p.θ / (2 * (|effRate p ν ε| * M₀ + p.η))) / 2) :
    let z := sirJumpSol p ν ε μ y (Δt : ℝ)
    z ∈ posOrthant3 ∧
    totalPop z = p.θ / p.η + (totalPop y - p.θ / p.η) * Real.exp (-p.η * (Δt : ℝ)) ∧
    p.θ / (2 * (|effRate p ν ε| * M₀ + p.η)) ≤ z 0 ∧
    z 1 ≤ (1 - c_neg * (p.θ / (2 * (|effRate p ν ε| * M₀ + p.η))) / 2) * y 1 := by
  intro z
  have hθ := hp.θ_pos; have hη := hp.η_pos; have hγ := hp.γ_pos; have hρ := hp.ρ_pos
  obtain ⟨hε, B, hB_nn, hBM, hε_bd⟩ := hbound
  have hy_nn := posOrthant3_subset_nonnegOrthant3 hy
  have hMy_le : max (totalPop y) (p.θ / p.η) ≤ M₀ := max_le hyM hM₀
  have huniv_one : μ (Ioc 0 Δt ×ˢ Set.univ) = 1 := by
    have hunion : (Ioc 0 Δt ×ˢ A_neg) ∪ (Ioc 0 Δt ×ˢ A_negᶜ) = Ioc 0 Δt ×ˢ Set.univ := by
      rw [← Set.prod_union, Set.union_compl_self]
    have hdisj : Disjoint (Ioc 0 Δt ×ˢ A_neg) (Ioc 0 Δt ×ˢ A_negᶜ) :=
      Set.disjoint_prod.mpr (Or.inr disjoint_compl_right)
    rw [← hunion, measure_union hdisj (measurableSet_Ioc.prod hA_meas.compl), h1_neg, h0_pos,
      add_zero]
  have hcnt_eq : jumpCount μ Δt = 1 := by
    have h1 : (μ.map Prod.fst) (Iic Δt) = 1 := by
      have hunion : ({0} : Set ℝ≥0) ∪ Ioc 0 Δt = Iic Δt := by
        ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc, Set.mem_Iic]
        constructor
        · rintro (rfl | h); exacts [zero_le, h.2]
        · intro h; exact (eq_or_lt_of_le (zero_le : 0 ≤ x)).imp Eq.symm fun hx ↦ ⟨hx, h⟩
      have hsing : (μ.map Prod.fst) {0} = 0 := by
        rw [Measure.map_apply measurable_fst (measurableSet_singleton 0)]
        simpa [show Prod.fst ⁻¹' {(0 : ℝ≥0)} = ({0} ×ˢ Set.univ : Set (ℝ≥0 × Z)) by
          ext q; simp] using hμ.1
      have hioc : (μ.map Prod.fst) (Ioc 0 Δt) = 1 := by
        rw [Measure.map_apply measurable_fst measurableSet_Ioc]
        simpa [show Prod.fst ⁻¹' Ioc 0 Δt = Ioc 0 Δt ×ˢ Set.univ by ext q; simp] using huniv_one
      rw [← hunion, measure_union (by rw [Set.disjoint_singleton_left]; simp) measurableSet_Ioc,
        hsing, hioc, zero_add]
    have hc := hμ.jumpCount_eq_self Δt
    rw [h1] at hc
    exact_mod_cast hc
  have ht0_le_nn : jumpTimeNN μ 0 ≤ Δt := (hμ.jumpTimeNN_le_iff 0 Δt).mpr (by omega)
  have ht0_fin : jumpTimeNN μ 0 < ∞ := ht0_le_nn.trans_lt (by simp)
  have ht0_pos : 0 < jumpTime μ 0 := by
    rw [jumpTime_def]
    exact ENNReal.toReal_pos (hμ.jumpTimeNN_pos 0).ne' ht0_fin.ne
  have ht0_le : jumpTime μ 0 ≤ (Δt : ℝ) := by
    rw [jumpTime_def, ← ENNReal.coe_toNNReal_eq_toReal]
    have hnn : (jumpTimeNN μ 0).toNNReal ≤ Δt := by
      rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal ht0_fin.ne]
      exact ht0_le_nn
    exact_mod_cast hnn
  have hdec := hμ.restrict_Ioc_eq_sum_dirac Δt
  rw [hcnt_eq, Finset.range_one, Finset.sum_singleton] at hdec
  have hmark0 : ∃ u₁ ∈ A_neg, jumpMark μ 0 = some u₁ := by
    cases hmk : jumpMark μ 0 with
    | none =>
      rw [hmk, Option.elim_none] at hdec
      have h0 : μ (Ioc 0 Δt ×ˢ A_neg) = 0 := by
        have hsub : Ioc 0 Δt ×ˢ A_neg ⊆ Ioc 0 Δt ×ˢ Set.univ :=
          Set.prod_mono Subset.rfl (subset_univ _)
        have hres : (μ.restrict (Ioc 0 Δt ×ˢ Set.univ)) (Ioc 0 Δt ×ˢ A_neg) = 0 := by
          rw [hdec]; simp
        rwa [Measure.restrict_apply (measurableSet_Ioc.prod hA_meas),
          Set.inter_eq_left.mpr hsub] at hres
      rw [h0] at h1_neg
      exact absurd h1_neg zero_ne_one
    | some u₁ =>
      rw [hmk, Option.elim_some] at hdec
      refine ⟨u₁, ?_, rfl⟩
      have hres : (μ.restrict (Ioc 0 Δt ×ˢ Set.univ)) (Ioc 0 Δt ×ˢ A_neg) = 1 := by
        rw [Measure.restrict_apply (measurableSet_Ioc.prod hA_meas),
          Set.inter_eq_left.mpr (Set.prod_mono Subset.rfl (subset_univ _)), h1_neg]
      rw [hdec, Measure.dirac_apply' _ (measurableSet_Ioc.prod hA_meas)] at hres
      by_contra hnot
      have hnot_prod : ((jumpTimeNN μ 0).toNNReal, u₁) ∉ Ioc 0 Δt ×ˢ A_neg :=
        fun hmem ↦ hnot hmem.2
      rw [Set.indicator_of_notMem hnot_prod] at hres
      exact zero_ne_one hres
  obtain ⟨u₁, hu₁_neg, hmk0⟩ := hmark0
  let τ₁ := jumpTime μ 0
  let xMinus := sirFlowWith p (effRate p ν ε) y τ₁
  let xPlus := jumpUpdate ε u₁ xMinus
  have hz_eq : z = sirFlowWith p (effRate p ν ε) xPlus ((Δt : ℝ) - τ₁) := by
    dsimp only [z]
    rw [sirJumpSol_def]
    have hnn : (Δt : ℝ).toNNReal = Δt := Real.toNNReal_coe
    change safeFlow p (effRate p ν ε) (jumpStateSeq p ν ε y μ (jumpCount μ (Δt : ℝ).toNNReal))
      ((Δt : ℝ) - prevJumpTime μ (jumpCount μ (Δt : ℝ).toNNReal)) = _
    rw [hnn, hcnt_eq, prevJumpTime_succ, jumpStateSeq_succ, jumpStateSeq_zero,
      prevJumpTime_zero, sub_zero, hmk0, Option.elim_some,
      safeFlow_eq_sirFlowWith hy_nn ht0_pos.le]
    have hxMinus_nn := sirFlowWith_mem_nonnegOrthant3 (effRate p ν ε) hθ.le hη hγ.le hρ.le
      hy_nn ht0_pos.le
    have hxMinus_M := (totalPop_sirFlowWith_le (effRate p ν ε) hθ.le hη hγ.le hρ.le
      hy_nn ht0_pos.le).trans hMy_le
    have hxPlus_nn := jumpUpdate_mem_nonnegOrthant3 hB_nn hBM hε_bd hxMinus_nn hxMinus_M u₁
    exact safeFlow_eq_sirFlowWith hxPlus_nn (sub_nonneg.mpr ht0_le)
  have hxMinus_pos : xMinus ∈ posOrthant3 :=
    sirFlowWith_mem_posOrthant3 (effRate p ν ε) hθ.le hη hγ.le hρ.le hy ht0_pos.le
  have hxMinus_nn := posOrthant3_subset_nonnegOrthant3 hxMinus_pos
  have hxMinus_tot : totalPop xMinus =
      p.θ / p.η + (totalPop y - p.θ / p.η) * Real.exp (-p.η * τ₁) :=
    totalPop_sirFlowWith_eq (effRate p ν ε) hθ.le hη hγ.le hρ.le hy_nn ht0_pos.le
  have hxMinus_M : totalPop xMinus ≤ M₀ :=
    (totalPop_sirFlowWith_le (effRate p ν ε) hθ.le hη hγ.le hρ.le hy_nn ht0_pos.le).trans hMy_le
  have hxPlus_pos : xPlus ∈ posOrthant3 :=
    jumpUpdate_mem_posOrthant3 hB_nn hBM hε_bd hxMinus_pos hxMinus_M u₁
  have hxPlus_nn := posOrthant3_subset_nonnegOrthant3 hxPlus_pos
  have hxPlus_tot : totalPop xPlus = totalPop xMinus := totalPop_jumpUpdate ε u₁ xMinus
  have hxPlus_M : totalPop xPlus ≤ M₀ := hxPlus_tot ▸ hxMinus_M
  let K_S := |effRate p ν ε| * M₀ + p.η
  let L_I := |effRate p ν ε| * M₀ + p.η + p.γ
  let s_floor := p.θ / (2 * K_S)
  have hxMinus0_ge : s_floor ≤ xMinus 0 :=
    sirFlowWith_zero_ge_floor_of_ge hp (effRate p ν ε) hy_nn hM₀ hyM hy0_floor ht0_pos.le
  have hxPlus0_ge : s_floor ≤ xPlus 0 := by
    have hεu₁ : ε u₁ ≤ -c_neg := hA_le u₁ hu₁_neg
    have hprod_nonpos : ε u₁ * xMinus 0 * xMinus 1 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hxMinus_nn 0)) (hxMinus_nn 1)
    change s_floor ≤ xMinus 0 - ε u₁ * xMinus 0 * xMinus 1
    linarith
  have hxMinus1_le : xMinus 1 ≤ y 1 * Real.exp (L_I * τ₁) := by
    refine sirFlowWith_one_le_exp_of_bound hp (effRate p ν ε) hy_nn ht0_pos.le fun s hs ↦ ?_
    have hXs_nn := sirFlowWith_mem_nonnegOrthant3 (effRate p ν ε) hθ.le hη hγ.le hρ.le hy_nn hs.1
    have hXs_M := (totalPop_sirFlowWith_le (effRate p ν ε) hθ.le hη hγ.le hρ.le hy_nn hs.1).trans
      hMy_le
    have hXs0_M : sirFlowWith p (effRate p ν ε) y s 0 ≤ M₀ :=
      (coord_le_totalPop_of_mem_nonnegOrthant3 hXs_nn 0).trans hXs_M
    have hmul_le : effRate p ν ε * sirFlowWith p (effRate p ν ε) y s 0 ≤ |effRate p ν ε| * M₀ :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg (hXs_nn 0)]
        exact mul_le_mul_of_nonneg_left hXs0_M (abs_nonneg _))
    dsimp only [L_I]
    linarith
  have hxPlus1_le : xPlus 1 ≤ (1 - c_neg * s_floor) * xMinus 1 := by
    have hεu₁ : ε u₁ ≤ -c_neg := hA_le u₁ hu₁_neg
    have h1_le : 1 + ε u₁ * xMinus 0 ≤ 1 - c_neg * s_floor := by
      have hm1 : ε u₁ * xMinus 0 ≤ (-c_neg) * xMinus 0 :=
        mul_le_mul_of_nonneg_right hεu₁ (hxMinus_nn 0)
      have hm2 : c_neg * s_floor ≤ c_neg * xMinus 0 :=
        mul_le_mul_of_nonneg_left hxMinus0_ge hc_neg.le
      linarith
    change xMinus 1 + ε u₁ * xMinus 0 * xMinus 1 ≤ (1 - c_neg * s_floor) * xMinus 1
    rw [show xMinus 1 + ε u₁ * xMinus 0 * xMinus 1 = (1 + ε u₁ * xMinus 0) * xMinus 1 by ring]
    exact mul_le_mul_of_nonneg_right h1_le (hxMinus_nn 1)
  have h1_c_pos : 0 < 1 - c_neg * s_floor := by
    have hεu₁ : ε u₁ ≤ -c_neg := hA_le u₁ hu₁_neg
    have hpos := one_add_eps_mul_pos_steering hB_nn hBM hε_bd (hxMinus_nn 0)
      ((coord_le_totalPop_of_mem_nonnegOrthant3 hxMinus_nn 0).trans hxMinus_M) u₁
    have hm1 : ε u₁ * xMinus 0 ≤ (-c_neg) * xMinus 0 :=
      mul_le_mul_of_nonneg_right hεu₁ (hxMinus_nn 0)
    have hm2 : c_neg * s_floor ≤ c_neg * xMinus 0 :=
      mul_le_mul_of_nonneg_left hxMinus0_ge hc_neg.le
    linarith
  have hz1_le_exp : z 1 ≤ xPlus 1 * Real.exp (L_I * ((Δt : ℝ) - τ₁)) := by
    rw [hz_eq]
    refine sirFlowWith_one_le_exp_of_bound hp (effRate p ν ε) hxPlus_nn (sub_nonneg.mpr ht0_le)
      fun s hs ↦ ?_
    have hXs_nn := sirFlowWith_mem_nonnegOrthant3 (effRate p ν ε) hθ.le hη hγ.le hρ.le
      hxPlus_nn hs.1
    have hXs_M := (totalPop_sirFlowWith_le (effRate p ν ε) hθ.le hη hγ.le hρ.le hxPlus_nn
      hs.1).trans (max_le hxPlus_M hM₀)
    have hXs0_M : sirFlowWith p (effRate p ν ε) xPlus s 0 ≤ M₀ :=
      (coord_le_totalPop_of_mem_nonnegOrthant3 hXs_nn 0).trans hXs_M
    have hmul_le :
        effRate p ν ε * sirFlowWith p (effRate p ν ε) xPlus s 0 ≤ |effRate p ν ε| * M₀ :=
      (le_abs_self _).trans (by
        rw [abs_mul, abs_of_nonneg (hXs_nn 0)]
        exact mul_le_mul_of_nonneg_left hXs0_M (abs_nonneg _))
    dsimp only [L_I]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hz_eq]
    exact sirFlowWith_mem_posOrthant3 (effRate p ν ε) hθ.le hη hγ.le hρ.le hxPlus_pos
      (sub_nonneg.mpr ht0_le)
  · rw [hz_eq, totalPop_sirFlowWith_eq (effRate p ν ε) hθ.le hη hγ.le hρ.le hxPlus_nn
      (sub_nonneg.mpr ht0_le), hxPlus_tot, hxMinus_tot]
    have hexp_prod : Real.exp (-p.η * τ₁) * Real.exp (-p.η * ((Δt : ℝ) - τ₁)) =
        Real.exp (-p.η * (Δt : ℝ)) := by
      rw [← Real.exp_add]
      congr 1; ring
    calc
      p.θ / p.η +
          (p.θ / p.η + (totalPop y - p.θ / p.η) * Real.exp (-p.η * τ₁) - p.θ / p.η) *
            Real.exp (-p.η * ((Δt : ℝ) - τ₁))
        = p.θ / p.η +
            (totalPop y - p.θ / p.η) *
              (Real.exp (-p.η * τ₁) * Real.exp (-p.η * ((Δt : ℝ) - τ₁))) := by ring
      _ = p.θ / p.η + (totalPop y - p.θ / p.η) * Real.exp (-p.η * (Δt : ℝ)) := by
          rw [hexp_prod]
  · rw [hz_eq]
    exact sirFlowWith_zero_ge_floor_of_ge hp (effRate p ν ε) hxPlus_nn hM₀ hxPlus_M hxPlus0_ge
      (sub_nonneg.mpr ht0_le)
  · have hexp_add : Real.exp (L_I * τ₁) * Real.exp (L_I * ((Δt : ℝ) - τ₁)) =
        Real.exp (L_I * (Δt : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      z 1 ≤ xPlus 1 * Real.exp (L_I * ((Δt : ℝ) - τ₁)) := hz1_le_exp
      _ ≤ ((1 - c_neg * s_floor) * xMinus 1) * Real.exp (L_I * ((Δt : ℝ) - τ₁)) :=
          mul_le_mul_of_nonneg_right hxPlus1_le (Real.exp_pos _).le
      _ ≤ ((1 - c_neg * s_floor) * (y 1 * Real.exp (L_I * τ₁))) *
            Real.exp (L_I * ((Δt : ℝ) - τ₁)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hxMinus1_le h1_c_pos.le) (Real.exp_pos _).le
      _ = ((1 - c_neg * s_floor) * Real.exp (L_I * (Δt : ℝ))) * y 1 := by
          calc
            ((1 - c_neg * s_floor) * (y 1 * Real.exp (L_I * τ₁))) *
                Real.exp (L_I * ((Δt : ℝ) - τ₁))
              = ((1 - c_neg * s_floor) *
                  (Real.exp (L_I * τ₁) * Real.exp (L_I * ((Δt : ℝ) - τ₁)))) * y 1 := by ring
            _ = ((1 - c_neg * s_floor) * Real.exp (L_I * (Δt : ℝ))) * y 1 := by rw [hexp_add]
      _ ≤ (1 - c_neg * s_floor / 2) * y 1 :=
          mul_le_mul_of_nonneg_right hstep_shrink (hy_nn 1)

end SlabControls

/-! ### 3. Uniform Finite-Horizon Basin Steering -/

section UniformSteering

private lemma exists_steering_of_ae_nonneg {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsPos) {ν : Measure Z} [IsFiniteMeasure ν]
    {ε : Z → ℝ} (x₀ : Fin 3 → ℝ)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    (hsub : stochRepro p ν ε < 1) (hneg_null : ν {u : Z | ε u < 0} = 0)
    {δ_S δ_I δ_R : ℝ} (hδS : 0 < δ_S) (hδI : 0 < δ_I) (hδR : 0 < δ_R) :
    ∃ (T_steer : ℝ≥0) (p_steer : ℝ) (E_steer_set : Set (Measure (ℝ≥0 × Z))),
      0 < T_steer ∧ 0 < p_steer ∧
      MeasurableSet E_steer_set ∧
      (∀ μ, μ.restrict (Ioc 0 T_steer ×ˢ Set.univ) ∈ E_steer_set ↔ μ ∈ E_steer_set) ∧
      (∀ {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)},
        IsPoissonRandomMeasure P Prm (nnvolume.prod ν) →
          P {ω | Prm ω ∈ E_steer_set} = ENNReal.ofReal p_steer) ∧
      ∀ μ, IsSimpleJumpMeasure μ → μ ∈ E_steer_set →
        ∀ y ∈ posOrthant3, totalPop y ≤ max (totalPop x₀) (p.θ / p.η) →
          let z := sirJumpSol p ν ε μ y (T_steer : ℝ)
          z ∈ posOrthant3 ∧ totalPop z ≤ max (totalPop x₀) (p.θ / p.η) ∧
            |totalPop z - p.θ / p.η| ≤ δ_S ∧ z 1 ≤ δ_I ∧ z 2 ≤ δ_R := by
  have hθ := hp.θ_pos; have hη := hp.η_pos; have hγ := hp.γ_pos; have hρ := hp.ρ_pos
  have hηγ : 0 < p.η + p.γ := by linarith
  have hηρ : 0 < p.η + p.ρ := by linarith
  let M₀ := max (totalPop x₀) (p.θ / p.η)
  have hM₀ : p.θ / p.η ≤ M₀ := le_max_right _ _
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (div_pos hθ hη) hM₀
  obtain ⟨hε, B, hB_nn, hBM, hε_bd⟩ := hbound
  let ξEff := effRate p ν ε
  have hae_nn : ∀ᵐ u ∂ν, 0 ≤ ε u := by
    rw [ae_iff]
    simpa only [not_le] using hneg_null
  let r₀ := (p.η + p.γ) * (stochRepro p ν ε - 1)
  have hr₀_neg : r₀ < 0 := mul_neg_of_pos_of_neg hηγ (sub_neg.mpr hsub)
  have hr_dfe_le : ξEff * (p.θ / p.η) - (p.η + p.γ) ≤ r₀ := by
    have hint_eps : Integrable ε ν :=
      Integrable.of_bound hε.aestronglyMeasurable B
        (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs]; exact hε_bd u)
    have hint_log : Integrable (fun u ↦ Real.log (1 + ε u * (p.θ / p.η))) ν := by
      let C_log := max |Real.log (1 - B * M₀)| |Real.log (1 + B * M₀)|
      refine Integrable.of_bound
        ((measurable_const.add (hε.mul_const (p.θ / p.η))).log).aestronglyMeasurable C_log
        (ae_of_all _ fun u ↦ ?_)
      have hpos := one_add_eps_mul_pos_steering hB_nn hBM hε_bd
        (div_nonneg hθ.le hη.le) hM₀ u
      have hεu := abs_le.mp (hε_bd u)
      have hlo : -(B * M₀) ≤ ε u * (p.θ / p.η) := by nlinarith [div_nonneg hθ.le hη.le, hM₀]
      have hlog_lo : Real.log (1 - B * M₀) ≤ Real.log (1 + ε u * (p.θ / p.η)) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog_hi : Real.log (1 + ε u * (p.θ / p.η)) ≤ Real.log (1 + B * M₀) :=
        Real.log_le_log hpos.1 hpos.2
      rw [Real.norm_eq_abs, abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : -C_log ≤ -|Real.log (1 - B * M₀)| := neg_le_neg (le_max_left _ _)
        linarith [neg_abs_le (Real.log (1 - B * M₀))]
      · have h2 : |Real.log (1 + B * M₀)| ≤ C_log := le_max_right _ _
        linarith [le_abs_self (Real.log (1 + B * M₀))]
    have hlog_nn : 0 ≤ ∫ u, Real.log (1 + ε u * (p.θ / p.η)) ∂ν :=
      integral_nonneg_of_ae (hae_nn.mono fun u hu ↦
        Real.log_nonneg (by nlinarith [div_nonneg hθ.le hη.le]))
    have hphi_eq : paperPhi p ν ε =
        (∫ u, Real.log (1 + ε u * (p.θ / p.η)) ∂ν) - (∫ u, ε u ∂ν) * (p.θ / p.η) := by
      rw [paperPhi_def, jumpLogDrift_def, integral_sub hint_log (hint_eps.mul_const _),
        integral_mul_const]
    have hr₀_eq : r₀ = p.ξ * (p.θ / p.η) - (p.η + p.γ) + paperPhi p ν ε := by
      dsimp only [r₀]
      rw [stochRepro_def, SIRParams.basicRepro_def]
      field_simp [hη.ne', hηγ.ne']
      ring
    dsimp only [ξEff]
    rw [effRate_def, hr₀_eq, hphi_eq]
    linarith
  let r_det := max (-(p.η + p.γ)) (ξEff * (p.θ / p.η) - (p.η + p.γ))
  have hr_det_neg : r_det < 0 := max_lt (by linarith) (hr_dfe_le.trans_lt hr₀_neg)
  let δ_pop := min δ_S ((-r_det) / (2 * (|ξEff| + 1)))
  have hδ_pop_pos : 0 < δ_pop := lt_min hδS (div_pos (by linarith) (by positivity))
  let N_pop := max (M₀ + p.θ / p.η + 1) (δ_pop + 1)
  have hN_pop_pos : 0 < N_pop := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let T₁_r : ℝ := Real.log (N_pop / δ_pop) / p.η + 1
  have hT₁_pos : 0 < T₁_r := by
    have hnum : 1 ≤ N_pop / δ_pop := by
      rw [one_le_div hδ_pop_pos]
      exact (by linarith : δ_pop ≤ δ_pop + 1).trans (le_max_right _ _)
    have hlog_nn : 0 ≤ Real.log (N_pop / δ_pop) := Real.log_nonneg hnum
    positivity
  let I_small := min δ_I ((p.η + p.ρ) * δ_R / (2 * p.γ))
  have hI_small_pos : 0 < I_small := lt_min hδI (div_pos (by positivity) (by positivity))
  let rate_dec := (-r_det) / 2
  have hrate_pos : 0 < rate_dec := by dsimp only [rate_dec]; linarith
  let N_I := max (M₀ + 1) (I_small + 1)
  have hN_I_pos : 0 < N_I := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let T₂_r : ℝ := Real.log (N_I / I_small) / rate_dec + 1
  have hT₂_pos : 0 < T₂_r := by
    have hnum : 1 ≤ N_I / I_small := by
      rw [one_le_div hI_small_pos]
      exact (by linarith : I_small ≤ I_small + 1).trans (le_max_right _ _)
    have hlog_nn : 0 ≤ Real.log (N_I / I_small) := Real.log_nonneg hnum
    positivity
  let N_R := max (M₀ + 1) (δ_R / 2 + 1)
  have hN_R_pos : 0 < N_R := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let T₃_r : ℝ := Real.log (N_R / (δ_R / 2)) / (p.η + p.ρ) + 1
  have hT₃_pos : 0 < T₃_r := by
    have hnum : 1 ≤ N_R / (δ_R / 2) := by
      rw [one_le_div (half_pos hδR)]
      exact (by linarith : δ_R / 2 ≤ δ_R / 2 + 1).trans (le_max_right _ _)
    have hlog_nn : 0 ≤ Real.log (N_R / (δ_R / 2)) := Real.log_nonneg hnum
    positivity
  let T_steer : ℝ≥0 := (T₁_r + T₂_r + T₃_r).toNNReal
  have hT_steer_coe : (T_steer : ℝ) = T₁_r + T₂_r + T₃_r :=
    Real.coe_toNNReal _ (by positivity)
  have hT_steer_pos : 0 < T_steer := by
    rw [← NNReal.coe_pos, hT_steer_coe]; positivity
  let lam_box : ℝ≥0 := T_steer * (ν Set.univ).toNNReal
  let p_steer : ℝ := Real.exp (-(lam_box : ℝ))
  have hp_steer_pos : 0 < p_steer := Real.exp_pos _
  let E_steer_set : Set (Measure (ℝ≥0 × Z)) := {μ | μ (Ioc 0 T_steer ×ˢ Set.univ) = 0}
  have hE_meas : MeasurableSet E_steer_set :=
    (Measure.measurable_coe (measurableSet_Ioc.prod MeasurableSet.univ)) (measurableSet_singleton 0)
  have hE_rest : ∀ μ, μ.restrict (Ioc 0 T_steer ×ˢ Set.univ) ∈ E_steer_set ↔ μ ∈ E_steer_set := by
    intro μ
    simp only [E_steer_set, Set.mem_ofPred_eq, Measure.restrict_apply_self]
  have hP_E : ∀ {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)},
      IsPoissonRandomMeasure P Prm (nnvolume.prod ν) →
        P {ω | Prm ω ∈ E_steer_set} = ENNReal.ofReal p_steer := by
    intro P Prm hPrm
    have : IsProbabilityMeasure P := hPrm.isProbabilityMeasure
    have hfin_box : (nnvolume.prod ν) (Ioc 0 T_steer ×ˢ Set.univ) < ∞ := by
      rw [Measure.prod_prod, nnvolume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν Set.univ)
    have hlaw := hPrm.hasLaw (measurableSet_Ioc.prod MeasurableSet.univ) hfin_box
    have hbox_nn : ((nnvolume.prod ν) (Ioc 0 T_steer ×ˢ Set.univ)).toNNReal = lam_box := by
      rw [Measure.prod_prod, nnvolume_Ioc, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe, tsub_zero]
    rw [hbox_nn] at hlaw
    have hm_ev : Measurable (fun ω ↦ Prm ω (Ioc 0 T_steer ×ˢ Set.univ)) :=
      (Measure.measurable_coe (measurableSet_Ioc.prod MeasurableSet.univ)).comp hPrm.measurable
    have hpre : {ω | Prm ω ∈ E_steer_set} =
        (fun ω ↦ Prm ω (Ioc 0 T_steer ×ˢ Set.univ)) ⁻¹' {0} := rfl
    rw [hpre, ← Measure.map_apply hm_ev (measurableSet_singleton 0), hlaw.map_eq,
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
    have hpre0 : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by ext n; simp
    rw [hpre0, poissonMeasure_singleton]
    simp [p_steer]
  refine ⟨T_steer, p_steer, E_steer_set, hT_steer_pos, hp_steer_pos, hE_meas, hE_rest, hP_E, ?_⟩
  intro μ hμ hμ_in y hy hyM
  have hy_nn := posOrthant3_subset_nonnegOrthant3 hy
  have h0_box : μ (Ioc 0 T_steer ×ˢ Set.univ) = 0 := hμ_in
  let z := sirJumpSol p ν ε μ y (T_steer : ℝ)
  have hz_flow : z = sirFlowWith p ξEff y (T_steer : ℝ) :=
    hμ.sirJumpSol_zero_jump hy_nn h0_box ⟨T_steer.coe_nonneg, le_rfl⟩
  have hpop_t (t : ℝ) (ht : T₁_r ≤ t) :
      |totalPop (sirFlowWith p ξEff y t) - p.θ / p.η| ≤ δ_pop := by
    have ht_nn : 0 ≤ t := hT₁_pos.le.trans ht
    rw [totalPop_sirFlowWith_eq ξEff hθ.le hη hγ.le hρ.le hy_nn ht_nn,
      show p.θ / p.η + (totalPop y - p.θ / p.η) * Real.exp (-p.η * t) - p.θ / p.η =
        (totalPop y - p.θ / p.η) * Real.exp (-p.η * t) by ring,
      abs_mul, abs_of_pos (Real.exp_pos _)]
    have hdiff_le : |totalPop y - p.θ / p.η| ≤ N_pop := by
      have h1 := abs_sub (totalPop y) (p.θ / p.η)
      rw [abs_of_nonneg (totalPop_nonneg_of_mem_nonnegOrthant3 hy_nn),
        abs_of_pos (div_pos hθ hη)] at h1
      have h2 : |totalPop y - p.θ / p.η| ≤ M₀ + p.θ / p.η + 1 := by linarith
      exact h2.trans (le_max_left _ _)
    have hexp_le : Real.exp (-p.η * t) ≤ δ_pop / N_pop :=
      exp_neg_mul_le_div hη hN_pop_pos hδ_pop_pos (by dsimp only [T₁_r] at ht; linarith)
    calc
      |totalPop y - p.θ / p.η| * Real.exp (-p.η * t)
        ≤ N_pop * (δ_pop / N_pop) :=
            mul_le_mul hdiff_le hexp_le (Real.exp_pos _).le hN_pop_pos.le
      _ = δ_pop := mul_div_cancel₀ _ hN_pop_pos.ne'
  have hδ_mul : |ξEff| * δ_pop ≤ (-r_det) / 2 := by
    have h1 : δ_pop ≤ (-r_det) / (2 * (|ξEff| + 1)) := min_le_right _ _
    have h2 : |ξEff| * ((-r_det) / (2 * (|ξEff| + 1))) ≤ (-r_det) / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      nlinarith [abs_nonneg ξEff, hr_det_neg]
    nlinarith [abs_nonneg ξEff]
  have hrate_after_T₁ (w : Fin 3 → ℝ) (hw_nn : w ∈ nonnegOrthant3)
      (hw_pop : |totalPop w - p.θ / p.η| ≤ δ_pop) :
      ξEff * w 0 - (p.η + p.γ) ≤ -rate_dec := by
    have hw0_le : w 0 ≤ p.θ / p.η + δ_pop := by
      rw [abs_le] at hw_pop
      linarith [coord_le_totalPop_of_mem_nonnegOrthant3 hw_nn 0]
    rcases le_or_gt (w 0) (p.θ / p.η) with hle_dfe | hgt_dfe
    · have h_aff : ξEff * w 0 - (p.η + p.γ) ≤ r_det := by
        by_cases hξ_nn : 0 ≤ ξEff
        · linarith [mul_le_mul_of_nonneg_left hle_dfe hξ_nn,
            (le_max_right (-(p.η + p.γ)) (ξEff * (p.θ / p.η) - (p.η + p.γ)))]
        · push Not at hξ_nn
          linarith [mul_nonpos_of_nonpos_of_nonneg hξ_nn.le (hw_nn 0),
            (le_max_left (-(p.η + p.γ)) (ξEff * (p.θ / p.η) - (p.η + p.γ)))]
      dsimp only [rate_dec]
      linarith
    · have hmul : ξEff * (w 0 - p.θ / p.η) ≤ |ξEff| * δ_pop :=
        (le_abs_self _).trans (by
          rw [abs_mul, abs_of_pos (sub_pos.mpr hgt_dfe)]
          exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
      have hr_right : ξEff * (p.θ / p.η) - (p.η + p.γ) ≤ r_det := le_max_right _ _
      dsimp only [rate_dec]
      linarith
  let x₁ := sirFlowWith p ξEff y T₁_r
  have hx₁_nn := sirFlowWith_mem_nonnegOrthant3 ξEff hθ.le hη hγ.le hρ.le hy_nn hT₁_pos.le
  have hx₁_M := (totalPop_sirFlowWith_le ξEff hθ.le hη hγ.le hρ.le hy_nn hT₁_pos.le).trans
    (max_le hyM hM₀)
  have hsplit_12 : sirFlowWith p ξEff y (T₁_r + T₂_r) = sirFlowWith p ξEff x₁ T₂_r :=
    (sirFlowWith_add ξEff hθ.le hη hγ.le hρ.le hy_nn hT₁_pos.le hT₂_pos.le).symm
  have hx₂_I : sirFlowWith p ξEff y (T₁_r + T₂_r) 1 ≤ I_small := by
    rw [hsplit_12]
    have hbound_rate : ∀ s ∈ Icc 0 T₂_r,
        ξEff * sirFlowWith p ξEff x₁ s 0 - (p.η + p.γ) ≤ -rate_dec := by
      intro s hs
      have hadd_s := (sirFlowWith_add ξEff hθ.le hη hγ.le hρ.le hy_nn hT₁_pos.le hs.1).symm
      refine hrate_after_T₁ _
        (sirFlowWith_mem_nonnegOrthant3 ξEff hθ.le hη hγ.le hρ.le hx₁_nn hs.1) ?_
      have hp1 := hpop_t (T₁_r + s) (by linarith [hs.1])
      rwa [hadd_s] at hp1
    have hexp_I := sirFlowWith_one_le_exp_of_bound hp ξEff hx₁_nn hT₂_pos.le hbound_rate
    have hx₁_1_le : x₁ 1 ≤ N_I := by
      have hc1 := (coord_le_totalPop_of_mem_nonnegOrthant3 hx₁_nn 1).trans hx₁_M
      exact (by linarith : x₁ 1 ≤ M₀ + 1).trans (le_max_left _ _)
    have hexp_le : Real.exp (-rate_dec * T₂_r) ≤ I_small / N_I :=
      exp_neg_mul_le_div hrate_pos hN_I_pos hI_small_pos (by dsimp only [T₂_r]; linarith)
    calc
      sirFlowWith p ξEff x₁ T₂_r 1 ≤ x₁ 1 * Real.exp (-rate_dec * T₂_r) := hexp_I
      _ ≤ N_I * (I_small / N_I) :=
          mul_le_mul hx₁_1_le hexp_le (Real.exp_pos _).le hN_I_pos.le
      _ = I_small := mul_div_cancel₀ _ hN_I_pos.ne'
  have hT12_nn : 0 ≤ T₁_r + T₂_r := add_nonneg hT₁_pos.le hT₂_pos.le
  let x₂ := sirFlowWith p ξEff y (T₁_r + T₂_r)
  have hx₂_nn : x₂ ∈ nonnegOrthant3 :=
    sirFlowWith_mem_nonnegOrthant3 ξEff hθ.le hη hγ.le hρ.le hy_nn hT12_nn
  have hx₂_M : totalPop x₂ ≤ M₀ :=
    (totalPop_sirFlowWith_le ξEff hθ.le hη hγ.le hρ.le hy_nn hT12_nn).trans
      (max_le hyM hM₀)
  have hsplit_23 : z = sirFlowWith p ξEff x₂ T₃_r := by
    rw [hz_flow, hT_steer_coe]
    exact (sirFlowWith_add ξEff hθ.le hη hγ.le hρ.le hy_nn hT12_nn hT₃_pos.le).symm
  have hx₂_I_stay : ∀ s ∈ Icc 0 T₃_r, sirFlowWith p ξEff x₂ s 1 ≤ I_small := by
    intro s hs
    have hbound_s : ∀ r ∈ Icc 0 s,
        ξEff * sirFlowWith p ξEff x₂ r 0 - (p.η + p.γ) ≤ -rate_dec := by
      intro r hr
      have hadd_r := (sirFlowWith_add ξEff hθ.le hη hγ.le hρ.le hy_nn hT12_nn hr.1).symm
      refine hrate_after_T₁ _
        (sirFlowWith_mem_nonnegOrthant3 ξEff hθ.le hη hγ.le hρ.le hx₂_nn hr.1) ?_
      have hp1 := hpop_t ((T₁_r + T₂_r) + r) (by linarith [hT₂_pos, hr.1])
      rwa [hadd_r] at hp1
    have hexp_s := sirFlowWith_one_le_exp_of_bound hp ξEff hx₂_nn hs.1 hbound_s
    have hexp_le1 : Real.exp (-rate_dec * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
    exact hexp_s.trans ((mul_le_of_le_one_right (hx₂_nn 1) hexp_le1).trans hx₂_I)
  have hz_R : z 2 ≤ δ_R := by
    rw [hsplit_23]
    have hR := sirFlowWith_two_le_of_infected_le hp ξEff hx₂_nn hT₃_pos.le hx₂_I_stay
    have hx₂_2_le : x₂ 2 ≤ N_R := by
      have hc2 := (coord_le_totalPop_of_mem_nonnegOrthant3 hx₂_nn 2).trans hx₂_M
      exact (by linarith : x₂ 2 ≤ M₀ + 1).trans (le_max_left _ _)
    have hexp_le : Real.exp (-(p.η + p.ρ) * T₃_r) ≤ (δ_R / 2) / N_R :=
      exp_neg_mul_le_div hηρ hN_R_pos (half_pos hδR) (by dsimp only [T₃_r]; linarith)
    have hterm1 : x₂ 2 * Real.exp (-(p.η + p.ρ) * T₃_r) ≤ δ_R / 2 := by
      calc
        x₂ 2 * Real.exp (-(p.η + p.ρ) * T₃_r)
          ≤ N_R * ((δ_R / 2) / N_R) :=
            mul_le_mul hx₂_2_le hexp_le (Real.exp_pos _).le hN_R_pos.le
        _ = δ_R / 2 := mul_div_cancel₀ _ hN_R_pos.ne'
    have hterm2 : p.γ * I_small / (p.η + p.ρ) ≤ δ_R / 2 := by
      have hI_le : I_small ≤ (p.η + p.ρ) * δ_R / (2 * p.γ) := min_le_right _ _
      rw [div_le_iff₀ hηρ]
      have h1 : p.γ * I_small ≤ p.γ * ((p.η + p.ρ) * δ_R / (2 * p.γ)) :=
        mul_le_mul_of_nonneg_left hI_le hγ.le
      have h2 : p.γ * ((p.η + p.ρ) * δ_R / (2 * p.γ)) = (δ_R / 2) * (p.η + p.ρ) := by
        field_simp [hγ.ne']
      linarith
    linarith
  change z ∈ posOrthant3 ∧ totalPop z ≤ max (totalPop x₀) (p.θ / p.η) ∧
    |totalPop z - p.θ / p.η| ≤ δ_S ∧ z 1 ≤ δ_I ∧ z 2 ≤ δ_R
  refine ⟨?_, ?_, ?_, ?_, hz_R⟩
  · rw [hz_flow]
    exact sirFlowWith_mem_posOrthant3 ξEff hθ.le hη hγ.le hρ.le hy T_steer.coe_nonneg
  · rw [hz_flow]
    exact (totalPop_sirFlowWith_le ξEff hθ.le hη hγ.le hρ.le hy_nn T_steer.coe_nonneg).trans
      (max_le hyM hM₀)
  · rw [hz_flow]
    exact (hpop_t (T_steer : ℝ) (by rw [hT_steer_coe]; linarith)).trans (min_le_left _ _)
  · rw [hsplit_23]
    exact (hx₂_I_stay T₃_r ⟨hT₃_pos.le, le_rfl⟩).trans (min_le_left _ _)

/-- **Uniform finite-horizon basin steering**: whenever `stochRepro p ν ε < 1`, for any target
basin radii `δ_S, δ_I, δ_R > 0`, there exist a deterministic horizon `T_steer > 0`, a
deterministic positive probability `p_steer > 0`, and a measurable Giry-space event `E_steer_set`
determined by `μ.restrict (Ioc 0 T_steer ×ˢ Set.univ)` with probability `ENNReal.ofReal p_steer`
under every Poisson random measure of intensity `nnvolume.prod ν`, such that on
`IsSimpleJumpMeasure μ ∧ μ ∈ E_steer_set`, every trajectory starting in `posOrthant3` with
`totalPop y ≤ max (totalPop x₀) (p.θ / p.η)` enters the basin
`|totalPop - p.θ / p.η| ≤ δ_S`, `I ≤ δ_I`, `R ≤ δ_R` at time `T_steer`. -/
theorem exists_uniform_basin_steering {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    [StandardBorelSpace Z] {p : SIRParams} (hp : p.IsPos) {ν : Measure Z} [IsFiniteMeasure ν]
    {ε : Z → ℝ} (x₀ : Fin 3 → ℝ)
    (hbound : HasJumpPositivityBound ε (max (totalPop x₀) (p.θ / p.η)))
    (hsub : stochRepro p ν ε < 1) {δ_S δ_I δ_R : ℝ} (hδS : 0 < δ_S) (hδI : 0 < δ_I)
    (hδR : 0 < δ_R) :
    ∃ (T_steer : ℝ≥0) (p_steer : ℝ) (E_steer_set : Set (Measure (ℝ≥0 × Z))),
      0 < T_steer ∧ 0 < p_steer ∧
      MeasurableSet E_steer_set ∧
      (∀ μ, μ.restrict (Ioc 0 T_steer ×ˢ Set.univ) ∈ E_steer_set ↔ μ ∈ E_steer_set) ∧
      (∀ {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)},
        IsPoissonRandomMeasure P Prm (nnvolume.prod ν) →
          P {ω | Prm ω ∈ E_steer_set} = ENNReal.ofReal p_steer) ∧
      ∀ μ, IsSimpleJumpMeasure μ → μ ∈ E_steer_set →
        ∀ y ∈ posOrthant3, totalPop y ≤ max (totalPop x₀) (p.θ / p.η) →
          let z := sirJumpSol p ν ε μ y (T_steer : ℝ)
          z ∈ posOrthant3 ∧ totalPop z ≤ max (totalPop x₀) (p.θ / p.η) ∧
            |totalPop z - p.θ / p.η| ≤ δ_S ∧ z 1 ≤ δ_I ∧ z 2 ≤ δ_R := by
  by_cases hneg_null : ν {u : Z | ε u < 0} = 0
  · exact exists_steering_of_ae_nonneg hp x₀ hbound hsub hneg_null hδS hδI hδR
  · have hθ := hp.θ_pos; have hη := hp.η_pos; have hγ := hp.γ_pos; have hρ := hp.ρ_pos
    have hηρ : 0 < p.η + p.ρ := by linarith
    let M₀ := max (totalPop x₀) (p.θ / p.η)
    have hM₀ : p.θ / p.η ≤ M₀ := le_max_right _ _
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (div_pos hθ hη) hM₀
    obtain ⟨hε, B, hB_nn, hBM, hε_bd⟩ := hbound
    let ξEff := effRate p ν ε
    let L_I := |ξEff| * M₀ + p.η + p.γ
    have hLI_pos : 0 < L_I := by dsimp only [L_I]; positivity
    have hex_c : ∃ n : ℕ, 0 < ν {u : Z | ε u ≤ -(1 / ((n : ℝ) + 1))} := by
      by_contra! hall
      have hall0 : ∀ n : ℕ, ν {u : Z | ε u ≤ -(1 / ((n : ℝ) + 1))} = 0 :=
        fun n ↦ le_antisymm (hall n) bot_le
      have hsub_u : {u : Z | ε u < 0} ⊆ ⋃ n : ℕ, {u : Z | ε u ≤ -(1 / ((n : ℝ) + 1))} := by
        intro u hu
        rw [Set.mem_ofPred_eq] at hu
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hu)
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        rw [Set.mem_ofPred_eq]
        linarith
      have htsum : (∑' n : ℕ, ν {u : Z | ε u ≤ -(1 / ((n : ℝ) + 1))}) = 0 := by
        simp_rw [hall0, tsum_zero]
      have h0 : ν {u : Z | ε u < 0} = 0 :=
        le_antisymm ((measure_mono hsub_u).trans ((measure_iUnion_le _).trans htsum.le)) bot_le
      exact hneg_null h0
    obtain ⟨n_neg, hn_neg⟩ := hex_c
    let c_neg : ℝ := 1 / ((n_neg : ℝ) + 1)
    have hc_neg_pos : 0 < c_neg := by dsimp only [c_neg]; positivity
    let A_neg : Set Z := {u : Z | ε u ≤ -c_neg}
    have hA_meas : MeasurableSet A_neg := hε measurableSet_Iic
    have hA_pos : 0 < ν A_neg := hn_neg
    let K_S := |ξEff| * M₀ + p.η
    have hKS_pos : 0 < K_S := by dsimp only [K_S]; positivity
    let s_floor := p.θ / (2 * K_S)
    have hs_floor_pos : 0 < s_floor := by dsimp only [s_floor]; positivity
    have hcs_pos : 0 < c_neg * s_floor := mul_pos hc_neg_pos hs_floor_pos
    have hcs_lt1 : c_neg * s_floor < 1 := by
      have hne : A_neg.Nonempty := nonempty_of_measure_ne_zero hA_pos.ne'
      obtain ⟨u₀, hu₀⟩ := hne
      have hεu₀ : ε u₀ ≤ -c_neg := hu₀
      have hs_le_M₀ : s_floor ≤ M₀ := by
        have h1 : s_floor ≤ p.θ / p.η := by
          dsimp only [s_floor, K_S]
          rw [div_le_div_iff₀ (by positivity) hη]
          nlinarith [mul_nonneg (abs_nonneg ξEff) hM₀_pos.le]
        exact h1.trans hM₀
      have hpos := one_add_eps_mul_pos_steering hB_nn hBM hε_bd hs_floor_pos.le hs_le_M₀ u₀
      have hm1 : ε u₀ * s_floor ≤ (-c_neg) * s_floor :=
        mul_le_mul_of_nonneg_right hεu₀ hs_floor_pos.le
      linarith
    let I_small := min δ_I ((p.η + p.ρ) * δ_R / (2 * p.γ))
    have hI_small_pos : 0 < I_small := lt_min hδI (div_pos (by positivity) (by positivity))
    -- Phase 1 duration `T₁`
    let N_pop2 := max (M₀ + p.θ / p.η + 1) (δ_S / 2 + 1)
    have hN_pop2_pos : 0 < N_pop2 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let T_pop_r : ℝ := Real.log (N_pop2 / (δ_S / 2)) / p.η + 1
    have hT_pop_pos : 0 < T_pop_r := by
      have hnum : 1 ≤ N_pop2 / (δ_S / 2) := by
        rw [one_le_div (half_pos hδS)]
        exact (by linarith : δ_S / 2 ≤ δ_S / 2 + 1).trans (le_max_right _ _)
      have hlog_nn : 0 ≤ Real.log (N_pop2 / (δ_S / 2)) := Real.log_nonneg hnum
      positivity
    let T_fl_r : ℝ := Real.log 2 / K_S + 1
    have hT_fl_pos : 0 < T_fl_r := by
      have hlog_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    let T₁ : ℝ≥0 := (max T_pop_r T_fl_r).toNNReal
    have hT₁_coe : (T₁ : ℝ) = max T_pop_r T_fl_r :=
      Real.coe_toNNReal _ (le_max_of_le_left hT_pop_pos.le)
    have hT₁_pos : 0 < T₁ := by
      rw [← NNReal.coe_pos, hT₁_coe]
      exact lt_of_lt_of_le hT_pop_pos (le_max_left _ _)
    -- Phase 3 duration `T₃` and target `I_tiny`
    let N_R2 := max (M₀ + 1) (δ_R / 2 + 1)
    have hN_R2_pos : 0 < N_R2 := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    let T₃_r : ℝ := Real.log (N_R2 / (δ_R / 2)) / (p.η + p.ρ) + 1
    have hT₃_r_pos : 0 < T₃_r := by
      have hnum : 1 ≤ N_R2 / (δ_R / 2) := by
        rw [one_le_div (half_pos hδR)]
        exact (by linarith : δ_R / 2 ≤ δ_R / 2 + 1).trans (le_max_right _ _)
      have hlog_nn : 0 ≤ Real.log (N_R2 / (δ_R / 2)) := Real.log_nonneg hnum
      positivity
    let T₃ : ℝ≥0 := T₃_r.toNNReal
    have hT₃_coe : (T₃ : ℝ) = T₃_r := Real.coe_toNNReal _ hT₃_r_pos.le
    have hT₃_pos : 0 < T₃ := by rw [← NNReal.coe_pos, hT₃_coe]; exact hT₃_r_pos
    let I_tiny := I_small * Real.exp (-(L_I * (T₃ : ℝ)))
    have hI_tiny_pos : 0 < I_tiny := by positivity
    -- Phase 2 step size `Δt` and step count `K`
    let q_step : ℝ := 1 - c_neg * s_floor / 2
    have hq_pos : 0 < q_step := by dsimp only [q_step]; linarith
    have hq_lt1 : q_step < 1 := by dsimp only [q_step]; linarith
    let ratio_step : ℝ := q_step / (1 - c_neg * s_floor)
    have hratio_gt1 : 1 < ratio_step := by
      dsimp only [ratio_step, q_step]
      rw [one_lt_div (by linarith)]
      linarith
    let Δt_r : ℝ := Real.log ratio_step / (2 * L_I)
    have hΔt_r_pos : 0 < Δt_r := div_pos (Real.log_pos hratio_gt1) (by positivity)
    let Δt : ℝ≥0 := Δt_r.toNNReal
    have hΔt_coe : (Δt : ℝ) = Δt_r := Real.coe_toNNReal _ hΔt_r_pos.le
    have hΔt_pos : 0 < Δt := by rw [← NNReal.coe_pos, hΔt_coe]; exact hΔt_r_pos
    have hstep_shrink : (1 - c_neg * s_floor) * Real.exp (L_I * (Δt : ℝ)) ≤ q_step := by
      have hexp_le : Real.exp (L_I * (Δt : ℝ)) ≤ ratio_step := by
        have hmul : L_I * (Δt : ℝ) ≤ Real.log ratio_step := by
          rw [hΔt_coe]
          dsimp only [Δt_r]
          have hlog_pos : 0 < Real.log ratio_step := Real.log_pos hratio_gt1
          calc
            L_I * (Real.log ratio_step / (2 * L_I)) = Real.log ratio_step / 2 := by
              field_simp [hLI_pos.ne']
            _ ≤ Real.log ratio_step := by linarith
        calc
          Real.exp (L_I * (Δt : ℝ)) ≤ Real.exp (Real.log ratio_step) := Real.exp_le_exp.mpr hmul
          _ = ratio_step := Real.exp_log (zero_lt_one.trans hratio_gt1)
      have hmul := mul_le_mul_of_nonneg_left hexp_le (by linarith : 0 ≤ 1 - c_neg * s_floor)
      have hcancel : (1 - c_neg * s_floor) * ratio_step = q_step := by
        dsimp only [ratio_step]
        exact mul_div_cancel₀ _ (by linarith)
      linarith
    have hpow_lim : Tendsto (fun k : ℕ ↦ (M₀ + 1) * q_step ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := M₀ + 1)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt1)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hpow_lim.eventually (Iic_mem_nhds hI_tiny_pos))
    have hK_bound : (M₀ + 1) * q_step ^ K ≤ I_tiny := hK K le_rfl
    -- Build `2 * K + 2` pairwise disjoint measurable slabs
    let t_pt (j : ℕ) : ℝ≥0 := T₁ + (j : ℝ≥0) * Δt
    let T_steer : ℝ≥0 := t_pt K + T₃
    have hT_steer_pos : 0 < T_steer := by
      dsimp only [T_steer, t_pt]
      exact lt_of_lt_of_le hT₁_pos (le_self_add.trans le_self_add)
    let S_slab : Fin (2 * K + 2) → Set (ℝ≥0 × Z) := fun idx ↦
      if idx.1 = 0 then Ioc 0 T₁ ×ˢ Set.univ
      else if idx.1 = 2 * K + 1 then Ioc (t_pt K) T_steer ×ˢ Set.univ
      else if (idx.1 - 1) % 2 = 0 then
        Ioc (t_pt ((idx.1 - 1) / 2)) (t_pt ((idx.1 - 1) / 2 + 1)) ×ˢ A_neg
      else
        Ioc (t_pt ((idx.1 - 1) / 2)) (t_pt ((idx.1 - 1) / 2 + 1)) ×ˢ A_negᶜ
    let m_slab : Fin (2 * K + 2) → ℕ := fun idx ↦
      if idx.1 = 0 then 0
      else if idx.1 = 2 * K + 1 then 0
      else if (idx.1 - 1) % 2 = 0 then 1
      else 0
    have hS_meas : ∀ idx, MeasurableSet (S_slab idx) := by
      intro idx
      dsimp only [S_slab]
      split_ifs
      · exact measurableSet_Ioc.prod MeasurableSet.univ
      · exact measurableSet_Ioc.prod MeasurableSet.univ
      · exact measurableSet_Ioc.prod hA_meas
      · exact measurableSet_Ioc.prod hA_meas.compl
    have hS_fin : ∀ idx, (nnvolume.prod ν) (S_slab idx) < ∞ := by
      intro idx
      dsimp only [S_slab]
      split_ifs
      · rw [Measure.prod_prod, nnvolume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν Set.univ)
      · rw [Measure.prod_prod, nnvolume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν Set.univ)
      · rw [Measure.prod_prod, nnvolume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν A_neg)
      · rw [Measure.prod_prod, nnvolume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν A_negᶜ)
    have ht_pt_mono : Monotone t_pt := by
      intro a b hab
      dsimp only [t_pt]
      gcongr
    have hT₁_le_t_pt : ∀ j : ℕ, T₁ ≤ t_pt j := fun j ↦ by dsimp only [t_pt]; exact le_self_add
    have hS_disj : Pairwise (Function.onFun Disjoint S_slab) := by
      have hsym : ∀ a b : Fin (2 * K + 2), a.1 < b.1 → Disjoint (S_slab a) (S_slab b) := by
        intro a b hlt
        have hb0 : b.1 ≠ 0 := by omega
        have ha_last : a.1 ≠ 2 * K + 1 := by omega
        dsimp only [S_slab]
        rw [ite_eq_right hb0, ite_eq_right ha_last]
        by_cases ha0 : a.1 = 0
        · rw [ite_eq_left ha0]
          by_cases hb_last : b.1 = 2 * K + 1
          · rw [ite_eq_left hb_last]
            exact Set.disjoint_prod.mpr (Or.inl (Set.Ioc_disjoint_Ioc_of_le (hT₁_le_t_pt K)))
          · rw [ite_eq_right hb_last]
            split_ifs
            · exact Set.disjoint_prod.mpr (Or.inl (Set.Ioc_disjoint_Ioc_of_le (hT₁_le_t_pt _)))
            · exact Set.disjoint_prod.mpr (Or.inl (Set.Ioc_disjoint_Ioc_of_le (hT₁_le_t_pt _)))
        · rw [ite_eq_right ha0]
          by_cases hb_last : b.1 = 2 * K + 1
          · rw [ite_eq_left hb_last]
            have haj_le : (a.1 - 1) / 2 + 1 ≤ K := by omega
            split_ifs <;>
              exact Set.disjoint_prod.mpr (Or.inl (Set.Ioc_disjoint_Ioc_of_le (ht_pt_mono haj_le)))
          · rw [ite_eq_right hb_last]
            by_cases hj_eq : (a.1 - 1) / 2 = (b.1 - 1) / 2
            · have hm_a : (a.1 - 1) % 2 = 0 := by omega
              have hm_b : (b.1 - 1) % 2 ≠ 0 := by omega
              rw [ite_eq_left hm_a, ite_eq_right hm_b, hj_eq]
              exact Set.disjoint_prod.mpr (Or.inr disjoint_compl_right)
            · have haj_le : (a.1 - 1) / 2 + 1 ≤ (b.1 - 1) / 2 := by omega
              split_ifs <;>
                exact Set.disjoint_prod.mpr
                  (Or.inl (Set.Ioc_disjoint_Ioc_of_le (ht_pt_mono haj_le)))
      intro a b hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hsym a b hlt
      · exact (hsym b a hgt).symm
    let r_slab (idx : Fin (2 * K + 2)) : ℝ≥0 := ((nnvolume.prod ν) (S_slab idx)).toNNReal
    let p_slab (idx : Fin (2 * K + 2)) : ℝ :=
      Real.exp (-(r_slab idx : ℝ)) * ((r_slab idx : ℝ) ^ (m_slab idx)) /
        (((m_slab idx).factorial : ℕ) : ℝ)
    have hp_slab_pos : ∀ idx, 0 < p_slab idx := by
      intro idx
      dsimp only [p_slab, m_slab]
      split_ifs with h0 hlast hm
      · simp [Real.exp_pos]
      · simp [Real.exp_pos]
      · have hr_pos : 0 < r_slab idx := by
          dsimp only [r_slab, S_slab]
          rw [ite_eq_right h0, ite_eq_right hlast, ite_eq_left hm, Measure.prod_prod, nnvolume_Ioc,
            ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
          have hgap_pos : 0 < t_pt ((idx.1 - 1) / 2 + 1) - t_pt ((idx.1 - 1) / 2) := by
            dsimp only [t_pt]
            rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc, add_tsub_cancel_left]
            exact hΔt_pos
          have hν_pos : 0 < (ν A_neg).toNNReal :=
            ENNReal.toNNReal_pos hA_pos.ne' (measure_ne_top ν A_neg)
          exact mul_pos hgap_pos hν_pos
        simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
        exact mul_pos (Real.exp_pos _) hr_pos
      · simp [Real.exp_pos]
    let p_steer : ℝ := ∏ idx : Fin (2 * K + 2), p_slab idx
    have hp_steer_pos : 0 < p_steer := Finset.prod_pos fun idx _ ↦ hp_slab_pos idx
    let E_steer_set : Set (Measure (ℝ≥0 × Z)) :=
      ⋂ idx : Fin (2 * K + 2), {μ | μ (S_slab idx) = (m_slab idx : ℝ≥0∞)}
    have hE_meas : MeasurableSet E_steer_set :=
      MeasurableSet.iInter fun idx ↦
        (Measure.measurable_coe (hS_meas idx)) (measurableSet_singleton _)
    have hS_sub : ∀ idx, S_slab idx ⊆ Ioc 0 T_steer ×ˢ Set.univ := by
      intro idx
      dsimp only [S_slab]
      split_ifs with h0 hlast hm
      · exact Set.prod_mono (Ioc_subset_Ioc_right ((hT₁_le_t_pt K).trans le_self_add)) Subset.rfl
      · exact Set.prod_mono (Ioc_subset_Ioc_left zero_le) Subset.rfl
      · have hj_le : (idx.1 - 1) / 2 + 1 ≤ K := by omega
        exact Set.prod_mono
          (Ioc_subset_Ioc zero_le ((ht_pt_mono hj_le).trans le_self_add)) (subset_univ _)
      · have hj_le : (idx.1 - 1) / 2 + 1 ≤ K := by omega
        exact Set.prod_mono
          (Ioc_subset_Ioc zero_le ((ht_pt_mono hj_le).trans le_self_add)) (subset_univ _)
    have hE_rest :
        ∀ μ, μ.restrict (Ioc 0 T_steer ×ˢ Set.univ) ∈ E_steer_set ↔ μ ∈ E_steer_set := by
      intro μ
      simp only [E_steer_set, Set.mem_iInter, Set.mem_ofPred_eq]
      refine forall_congr' fun idx ↦ ?_
      rw [Measure.restrict_apply (hS_meas idx), Set.inter_eq_left.mpr (hS_sub idx)]
    have hP_E : ∀ {P : Measure Ω} {Prm : Ω → Measure (ℝ≥0 × Z)},
        IsPoissonRandomMeasure P Prm (nnvolume.prod ν) →
          P {ω | Prm ω ∈ E_steer_set} = ENNReal.ofReal p_steer := by
      intro P Prm hPrm
      have : IsProbabilityMeasure P := hPrm.isProbabilityMeasure
      have hind_slabs := hPrm.iIndepFun hS_meas hS_fin hS_disj
      have hmeas_comap : ∀ idx : Fin (2 * K + 2),
          MeasurableSet[(inferInstance : MeasurableSpace ℝ≥0∞).comap
            (fun ω ↦ Prm ω (S_slab idx))]
            ((fun ω ↦ Prm ω (S_slab idx)) ⁻¹' {(m_slab idx : ℝ≥0∞)}) :=
        fun idx ↦ ⟨{(m_slab idx : ℝ≥0∞)}, measurableSet_singleton _, rfl⟩
      have hprod_meas := hind_slabs.meas_iInter hmeas_comap
      have heq_set : {ω | Prm ω ∈ E_steer_set} =
          ⋂ idx : Fin (2 * K + 2), (fun ω ↦ Prm ω (S_slab idx)) ⁻¹' {(m_slab idx : ℝ≥0∞)} := by
        ext ω; simp [E_steer_set]
      rw [heq_set, hprod_meas]
      have hterm_eq : ∀ idx : Fin (2 * K + 2),
          P ((fun ω ↦ Prm ω (S_slab idx)) ⁻¹' {(m_slab idx : ℝ≥0∞)}) =
            ENNReal.ofReal (p_slab idx) := by
        intro idx
        have hlaw := hPrm.hasLaw (hS_meas idx) (hS_fin idx)
        have hm_ev : Measurable (fun ω ↦ Prm ω (S_slab idx)) :=
          (Measure.measurable_coe (hS_meas idx)).comp hPrm.measurable
        rw [← Measure.map_apply hm_ev (measurableSet_singleton _), hlaw.map_eq,
          Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
        have hpre_m : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {(m_slab idx : ℝ≥0∞)} = {m_slab idx} := by
          ext n; simp
        rw [hpre_m, poissonMeasure_singleton]
      simp_rw [hterm_eq]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun idx _ ↦ (hp_slab_pos idx).le)]
    refine ⟨T_steer, p_steer, E_steer_set, hT_steer_pos, hp_steer_pos, hE_meas, hE_rest, hP_E, ?_⟩
    intro μ hμ hμ_in y hy hyM
    have hy_nn := posOrthant3_subset_nonnegOrthant3 hy
    -- Extract the individual slab count equations from `hμ_in`
    have hslab_eq : ∀ idx : Fin (2 * K + 2), μ (S_slab idx) = (m_slab idx : ℝ≥0∞) := by
      simpa [E_steer_set] using hμ_in
    have h0_phase1 : μ (Ioc 0 T₁ ×ˢ Set.univ) = 0 := by
      have h := hslab_eq ⟨0, by omega⟩
      dsimp only [S_slab, m_slab] at h
      simpa using h
    have h0_phase3 : μ (Ioc (t_pt K) T_steer ×ˢ Set.univ) = 0 := by
      have h := hslab_eq ⟨2 * K + 1, by omega⟩
      dsimp only [S_slab, m_slab] at h
      have hne0 : (2 * K + 1 : ℕ) ≠ 0 := by omega
      rw [ite_eq_right hne0, ite_eq_left rfl, ite_eq_right hne0, ite_eq_left rfl] at h
      simpa using h
    have h1_phase2 : ∀ j < K, μ (Ioc (t_pt j) (t_pt (j + 1)) ×ˢ A_neg) = 1 := by
      intro j hj
      have h := hslab_eq ⟨1 + 2 * j, by omega⟩
      dsimp only [S_slab, m_slab] at h
      have hne0 : 1 + 2 * j ≠ 0 := by omega
      have hnel : 1 + 2 * j ≠ 2 * K + 1 := by omega
      have hdiv : ((1 + 2 * j) - 1) / 2 = j := by omega
      have hmod : ((1 + 2 * j) - 1) % 2 = 0 := by omega
      rw [ite_eq_right hne0, ite_eq_right hnel, ite_eq_left hmod,
        ite_eq_right hne0, ite_eq_right hnel, ite_eq_left hmod, hdiv] at h
      simpa using h
    have h0_phase2 : ∀ j < K, μ (Ioc (t_pt j) (t_pt (j + 1)) ×ˢ A_negᶜ) = 0 := by
      intro j hj
      have h := hslab_eq ⟨1 + 2 * j + 1, by omega⟩
      dsimp only [S_slab, m_slab] at h
      have hne0 : 1 + 2 * j + 1 ≠ 0 := by omega
      have hnel : 1 + 2 * j + 1 ≠ 2 * K + 1 := by omega
      have hdiv : ((1 + 2 * j + 1) - 1) / 2 = j := by omega
      have hmod : ((1 + 2 * j + 1) - 1) % 2 ≠ 0 := by omega
      rw [ite_eq_right hne0, ite_eq_right hnel, ite_eq_right hmod,
        ite_eq_right hne0, ite_eq_right hnel, ite_eq_right hmod, hdiv] at h
      simpa using h
    -- Phase 1 outcome at `T₁`
    let x₁ := sirJumpSol p ν ε μ y (T₁ : ℝ)
    have hx₁_flow : x₁ = sirFlowWith p ξEff y (T₁ : ℝ) :=
      hμ.sirJumpSol_zero_jump hy_nn h0_phase1 ⟨T₁.coe_nonneg, le_rfl⟩
    have hx₁_pos : x₁ ∈ posOrthant3 := by
      rw [hx₁_flow]; exact sirFlowWith_mem_posOrthant3 ξEff hθ.le hη hγ.le hρ.le hy T₁.coe_nonneg
    have hx₁_nn := posOrthant3_subset_nonnegOrthant3 hx₁_pos
    have hx₁_M : totalPop x₁ ≤ M₀ := by
      rw [hx₁_flow]
      exact (totalPop_sirFlowWith_le ξEff hθ.le hη hγ.le hρ.le hy_nn T₁.coe_nonneg).trans
        (max_le hyM hM₀)
    have hx₁_pop : |totalPop x₁ - p.θ / p.η| ≤ δ_S / 2 := by
      rw [hx₁_flow, totalPop_sirFlowWith_eq ξEff hθ.le hη hγ.le hρ.le hy_nn T₁.coe_nonneg,
        show p.θ / p.η + (totalPop y - p.θ / p.η) * Real.exp (-p.η * (T₁ : ℝ)) - p.θ / p.η =
          (totalPop y - p.θ / p.η) * Real.exp (-p.η * (T₁ : ℝ)) by ring,
        abs_mul, abs_of_pos (Real.exp_pos _)]
      have hdiff_le : |totalPop y - p.θ / p.η| ≤ N_pop2 := by
        have h1 := abs_sub (totalPop y) (p.θ / p.η)
        rw [abs_of_nonneg (totalPop_nonneg_of_mem_nonnegOrthant3 hy_nn),
          abs_of_pos (div_pos hθ hη)] at h1
        have h2 : |totalPop y - p.θ / p.η| ≤ M₀ + p.θ / p.η + 1 := by linarith
        exact h2.trans (le_max_left _ _)
      have hT_ge : T_pop_r ≤ (T₁ : ℝ) := by rw [hT₁_coe]; exact le_max_left _ _
      have hexp_le : Real.exp (-p.η * (T₁ : ℝ)) ≤ (δ_S / 2) / N_pop2 :=
        exp_neg_mul_le_div hη hN_pop2_pos (half_pos hδS)
          (by dsimp only [T_pop_r] at hT_ge; linarith)
      calc
        |totalPop y - p.θ / p.η| * Real.exp (-p.η * (T₁ : ℝ))
          ≤ N_pop2 * ((δ_S / 2) / N_pop2) :=
              mul_le_mul hdiff_le hexp_le (Real.exp_pos _).le hN_pop2_pos.le
        _ = δ_S / 2 := mul_div_cancel₀ _ hN_pop2_pos.ne'
    have hx₁_0_ge : s_floor ≤ x₁ 0 := by
      rw [hx₁_flow]
      refine sirFlowWith_zero_ge_floor_of_log_two_div_le hp ξEff hy_nn hM₀ hyM ?_
      have hT_ge : T_fl_r ≤ (T₁ : ℝ) := by rw [hT₁_coe]; exact le_max_right _ _
      dsimp only [T_fl_r, K_S] at hT_ge ⊢
      linarith
    -- Phase 2 induction over `j ≤ K`
    have hexp_Δt_le1 : Real.exp (-p.η * (Δt : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) Δt.coe_nonneg)
    have hMy_le : max (totalPop y) (p.θ / p.η) ≤ M₀ := max_le hyM hM₀
    have hbound_y : HasJumpPositivityBound ε (max (totalPop y) (p.θ / p.η)) :=
      ⟨hε, B, hB_nn, (mul_le_mul_of_nonneg_left hMy_le hB_nn).trans_lt hBM, hε_bd⟩
    have hbound_M₀ : HasJumpPositivityBound ε M₀ := ⟨hε, B, hB_nn, hBM, hε_bd⟩
    have hphase2 : ∀ j ≤ K,
        let xj := sirJumpSol p ν ε μ y (t_pt j : ℝ)
        xj ∈ posOrthant3 ∧ totalPop xj ≤ M₀ ∧ |totalPop xj - p.θ / p.η| ≤ δ_S / 2 ∧
          s_floor ≤ xj 0 ∧ xj 1 ≤ (M₀ + 1) * q_step ^ j := by
      intro j hj
      induction j with
      | zero =>
        have ht0 : t_pt 0 = T₁ := by simp [t_pt]
        rw [ht0, pow_zero, mul_one]
        refine ⟨hx₁_pos, hx₁_M, hx₁_pop, hx₁_0_ge, ?_⟩
        have hc1 := (coord_le_totalPop_of_mem_nonnegOrthant3 hx₁_nn 1).trans hx₁_M
        linarith
      | succ j ih =>
        obtain ⟨hxj_pos, hxj_M, hxj_pop, hxj_0, hxj_1⟩ := ih (Nat.le_of_succ_le hj)
        have ht_succ : t_pt (j + 1) = t_pt j + Δt := by
          dsimp only [t_pt]; push_cast; ring
        have hadd := hμ.sirJumpSol_add hp.isNonneg (ν := ν) (ε := ε) hy_nn hbound_y (t_pt j)
          Δt.coe_nonneg
        have hpt_add : ((t_pt j + Δt : ℝ≥0) : ℝ) = (t_pt j : ℝ) + (Δt : ℝ) := by push_cast; ring
        have hμ_shift := hμ.isSimpleJumpMeasure_shiftJumpMeasure (t_pt j)
        have h1_s : shiftJumpMeasure (t_pt j) μ (Ioc 0 Δt ×ˢ A_neg) = 1 := by
          rw [shiftJumpMeasure_Ioc_prod _ _ hA_meas, ← ht_succ]
          exact h1_phase2 j (Nat.lt_of_succ_le hj)
        have h0_s : shiftJumpMeasure (t_pt j) μ (Ioc 0 Δt ×ˢ A_negᶜ) = 0 := by
          rw [shiftJumpMeasure_Ioc_prod _ _ hA_meas.compl, ← ht_succ]
          exact h0_phase2 j (Nat.lt_of_succ_le hj)
        set wj := sirJumpSol p ν ε μ y (t_pt j : ℝ)
        have hstep := hμ_shift.sirJumpSol_single_jump hp hM₀ hbound_M₀ hA_meas
          hc_neg_pos (fun _ hu ↦ hu) h1_s h0_s hxj_pos hxj_M hxj_0 hstep_shrink
        set wj1 := sirJumpSol p ν ε (shiftJumpMeasure (t_pt j) μ) wj (Δt : ℝ)
        have hpop_wj1 : totalPop wj1 =
            p.θ / p.η + (totalPop wj - p.θ / p.η) * Real.exp (-p.η * (Δt : ℝ)) := hstep.2.1
        have hwj1_M : totalPop wj1 ≤ M₀ := by
          rw [hpop_wj1]
          rcases le_or_gt (totalPop wj) (p.θ / p.η) with hle_p | hgt_p
          · have hm_nonpos :=
              mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_p)
                (Real.exp_pos (-p.η * (Δt : ℝ))).le
            linarith
          · have hm_le := mul_le_of_le_one_right (sub_pos.mpr hgt_p).le hexp_Δt_le1
            linarith
        have hwj1_pop : |totalPop wj1 - p.θ / p.η| ≤ δ_S / 2 := by
          have hsub_eq : totalPop wj1 - p.θ / p.η =
              (totalPop wj - p.θ / p.η) * Real.exp (-p.η * (Δt : ℝ)) := by linarith [hpop_wj1]
          rw [hsub_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact (mul_le_of_le_one_right (abs_nonneg _) hexp_Δt_le1).trans hxj_pop
        have hwj1_1 : wj1 1 ≤ (M₀ + 1) * q_step ^ (j + 1) := by
          calc
            wj1 1 ≤ q_step * wj 1 := hstep.2.2.2
            _ ≤ q_step * ((M₀ + 1) * q_step ^ j) := mul_le_mul_of_nonneg_left hxj_1 hq_pos.le
            _ = (M₀ + 1) * q_step ^ (j + 1) := by rw [pow_succ]; ring
        have heq_wj1 : sirJumpSol p ν ε μ y (t_pt (j + 1) : ℝ) = wj1 := by
          rw [ht_succ, hpt_add, hadd]
        dsimp only
        rw [heq_wj1]
        exact ⟨hstep.1, hwj1_M, hwj1_pop, hstep.2.2.1, hwj1_1⟩
    obtain ⟨hxK_pos, hxK_M, hxK_pop, _, hxK_1⟩ := hphase2 K le_rfl
    have hxK_nn := posOrthant3_subset_nonnegOrthant3 hxK_pos
    have hxK_1_tiny : sirJumpSol p ν ε μ y (t_pt K : ℝ) 1 ≤ I_tiny :=
      hxK_1.trans hK_bound
    -- Phase 3 outcome at `T_steer = t_pt K + T₃`
    let xK := sirJumpSol p ν ε μ y (t_pt K : ℝ)
    let z := sirJumpSol p ν ε μ y (T_steer : ℝ)
    have hadd_K := hμ.sirJumpSol_add hp.isNonneg (ν := ν) (ε := ε) hy_nn hbound_y (t_pt K)
      T₃.coe_nonneg
    have hT_steer_add : (T_steer : ℝ) = (t_pt K : ℝ) + (T₃ : ℝ) := by
      dsimp only [T_steer]; push_cast; ring
    have hμ_shift_K := hμ.isSimpleJumpMeasure_shiftJumpMeasure (t_pt K)
    have h0_sK : shiftJumpMeasure (t_pt K) μ (Ioc 0 T₃ ×ˢ Set.univ) = 0 := by
      rw [shiftJumpMeasure_Ioc_prod _ _ MeasurableSet.univ]
      exact h0_phase3
    have hz_flow_K : z = sirFlowWith p ξEff xK (T₃ : ℝ) := by
      dsimp only [z]
      rw [hT_steer_add, hadd_K]
      exact hμ_shift_K.sirJumpSol_zero_jump hxK_nn h0_sK ⟨T₃.coe_nonneg, le_rfl⟩
    have hz_I_stay : ∀ s ∈ Icc 0 (T₃ : ℝ), sirFlowWith p ξEff xK s 1 ≤ I_small := by
      intro s hs
      have hbound_s : ∀ r ∈ Icc 0 s,
          ξEff * sirFlowWith p ξEff xK r 0 - (p.η + p.γ) ≤ L_I := by
        intro r hr
        have hXr_nn := sirFlowWith_mem_nonnegOrthant3 ξEff hθ.le hη hγ.le hρ.le hxK_nn hr.1
        have hXr_M := (totalPop_sirFlowWith_le ξEff hθ.le hη hγ.le hρ.le hxK_nn hr.1).trans
          (max_le hxK_M hM₀)
        have hXr0_M : sirFlowWith p ξEff xK r 0 ≤ M₀ :=
          (coord_le_totalPop_of_mem_nonnegOrthant3 hXr_nn 0).trans hXr_M
        have hmul : ξEff * sirFlowWith p ξEff xK r 0 ≤ |ξEff| * M₀ :=
          (le_abs_self _).trans (by
            rw [abs_mul, abs_of_nonneg (hXr_nn 0)]
            exact mul_le_mul_of_nonneg_left hXr0_M (abs_nonneg _))
        dsimp only [L_I]
        linarith
      have hexp_s := sirFlowWith_one_le_exp_of_bound hp ξEff hxK_nn hs.1 hbound_s
      have hexp_le_T₃ : Real.exp (L_I * s) ≤ Real.exp (L_I * (T₃ : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hLI_pos.le)
      calc
        sirFlowWith p ξEff xK s 1 ≤ xK 1 * Real.exp (L_I * s) := hexp_s
        _ ≤ I_tiny * Real.exp (L_I * (T₃ : ℝ)) :=
            mul_le_mul hxK_1_tiny hexp_le_T₃ (Real.exp_pos _).le hI_tiny_pos.le
        _ = I_small := by
            dsimp only [I_tiny]
            rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have hz_R : z 2 ≤ δ_R := by
      rw [hz_flow_K]
      have hR := sirFlowWith_two_le_of_infected_le hp ξEff hxK_nn T₃.coe_nonneg hz_I_stay
      have hxK_2_le : xK 2 ≤ N_R2 := by
        have hc2 := (coord_le_totalPop_of_mem_nonnegOrthant3 hxK_nn 2).trans hxK_M
        exact (by linarith : xK 2 ≤ M₀ + 1).trans (le_max_left _ _)
      have hexp_le : Real.exp (-(p.η + p.ρ) * (T₃ : ℝ)) ≤ (δ_R / 2) / N_R2 :=
        exp_neg_mul_le_div hηρ hN_R2_pos (half_pos hδR)
          (by rw [hT₃_coe]; dsimp only [T₃_r]; linarith)
      have hterm1 : xK 2 * Real.exp (-(p.η + p.ρ) * (T₃ : ℝ)) ≤ δ_R / 2 := by
        calc
          xK 2 * Real.exp (-(p.η + p.ρ) * (T₃ : ℝ))
            ≤ N_R2 * ((δ_R / 2) / N_R2) :=
              mul_le_mul hxK_2_le hexp_le (Real.exp_pos _).le hN_R2_pos.le
          _ = δ_R / 2 := mul_div_cancel₀ _ hN_R2_pos.ne'
      have hterm2 : p.γ * I_small / (p.η + p.ρ) ≤ δ_R / 2 := by
        have hI_le : I_small ≤ (p.η + p.ρ) * δ_R / (2 * p.γ) := min_le_right _ _
        rw [div_le_iff₀ hηρ]
        have h1 : p.γ * I_small ≤ p.γ * ((p.η + p.ρ) * δ_R / (2 * p.γ)) :=
          mul_le_mul_of_nonneg_left hI_le hγ.le
        have h2 : p.γ * ((p.η + p.ρ) * δ_R / (2 * p.γ)) = (δ_R / 2) * (p.η + p.ρ) := by
          field_simp [hγ.ne']
        linarith
      linarith
    change z ∈ posOrthant3 ∧ totalPop z ≤ max (totalPop x₀) (p.θ / p.η) ∧
      |totalPop z - p.θ / p.η| ≤ δ_S ∧ z 1 ≤ δ_I ∧ z 2 ≤ δ_R
    refine ⟨?_, ?_, ?_, ?_, hz_R⟩
    · rw [hz_flow_K]
      exact sirFlowWith_mem_posOrthant3 ξEff hθ.le hη hγ.le hρ.le hxK_pos T₃.coe_nonneg
    · rw [hz_flow_K]
      exact (totalPop_sirFlowWith_le ξEff hθ.le hη hγ.le hρ.le hxK_nn T₃.coe_nonneg).trans
        (max_le hxK_M hM₀)
    · rw [hz_flow_K, totalPop_sirFlowWith_eq ξEff hθ.le hη hγ.le hρ.le hxK_nn T₃.coe_nonneg,
        show p.θ / p.η + (totalPop xK - p.θ / p.η) * Real.exp (-p.η * (T₃ : ℝ)) - p.θ / p.η =
          (totalPop xK - p.θ / p.η) * Real.exp (-p.η * (T₃ : ℝ)) by ring,
        abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexp1 : Real.exp (-p.η * (T₃ : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [T₃.coe_nonneg])
      exact (mul_le_of_le_one_right (abs_nonneg _) hexp1).trans
        (hxK_pop.trans (half_le_self hδS.le))
    · rw [hz_flow_K]
      exact (hz_I_stay (T₃ : ℝ) ⟨T₃.coe_nonneg, le_rfl⟩).trans (min_le_left _ _)

end UniformSteering

end Papers.arxiv_2112_14876
