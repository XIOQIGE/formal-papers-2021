/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaime Angulo Pava, Ramón G. Plaza,
   "Instability theory of kink and anti-kink profiles for the sine-Gordon equation on Josephson
   tricrystal boundaries", arXiv:2104.09911, https://arxiv.org/abs/2104.09911. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Papers.arxiv_2104_09911.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Stationary Kink Profiles and Real-Analytic Shift Map `\eqref{arct}`

Formalization of the stationary kink soliton family from Section 1 and Subsection 3.1.2 of
Angulo Pava & Plaza (`arXiv:2104.09911`):

1. **Trig/arctan identities and scalar kink component** `\eqref{tricry1u}` (`kinkComponent`,
   `kinkComponentDeriv`, `kinkComponentSecondDeriv`) solving `-c² φ'' + sin φ = 0`, together
   with `H²(0, ∞)` regularity (`kinkComponentH2`, `kinkComponentDerivH2`).
2. **Real-analytic kink shift map** `λ ↦ b₁(λ)` on `(-∞, -∑ c_j)` solving `\eqref{arct}` via
   the strictly increasing factor `kinkShiftRatio y = ((1 + y²) / y) arctan y`, proving
   `tricrystalKinkH2 hc lam ∈ D(T_λ)` and all three profile regimes 1)–3) (bump, tail, critical).
3. **Uniform `L^∞` potential bound**: `abs_cos_kinkComponent_sub_le`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2104_09911

open TauCeti (W1p Wkp)
open TauCeti.W1p (halfLineOpens)
open TauCeti.Wkp (halfLineH2Deriv halfLineH2DerivL halfLineH2SecondDeriv halfLineH2SecondDerivL
  halfLineH2Val halfLineH2ValueL ofHalfLineH2ContDiff)

/-! ### 1. Sine-Gordon `4 arctan` Identities and Scalar Kink Components -/

/-- Exact identity `sin (4 arctan u) = 4 u (1 - u²) / (1 + u²)²`. -/
theorem sin_four_arctan (u : ℝ) :
    Real.sin (4 * Real.arctan u) = 4 * u * (1 - u ^ 2) / (1 + u ^ 2) ^ 2 := by
  set θ := Real.arctan u
  have hcos : Real.cos θ ≠ 0 := (Real.cos_arctan_pos u).ne'
  have hc2 : Real.cos θ ^ 2 = 1 / (1 + u ^ 2) := Real.cos_sq_arctan u
  have hs2 : Real.sin θ ^ 2 = u ^ 2 / (1 + u ^ 2) := Real.sin_sq_arctan u
  have hsc : Real.sin θ * Real.cos θ = u / (1 + u ^ 2) := by
    calc Real.sin θ * Real.cos θ
        = Real.tan θ * Real.cos θ ^ 2 := by rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]
      _ = u * (1 / (1 + u ^ 2)) := by rw [Real.tan_arctan, hc2]
      _ = u / (1 + u ^ 2) := by ring
  have h4 : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
  rw [h4, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul']
  rw [show 2 * (2 * Real.sin θ * Real.cos θ) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) =
      4 * (Real.sin θ * Real.cos θ) * (Real.cos θ ^ 2 - Real.sin θ ^ 2) by ring]
  rw [hsc, hc2, hs2]
  have hden : 1 + u ^ 2 ≠ 0 := by positivity
  field_simp [hden]

/-- Exact identity `cos (4 arctan u) = 1 - 8 u² / (1 + u²)²`. -/
theorem cos_four_arctan (u : ℝ) :
    Real.cos (4 * Real.arctan u) = 1 - 8 * u ^ 2 / (1 + u ^ 2) ^ 2 := by
  set θ := Real.arctan u
  have hcos : Real.cos θ ≠ 0 := (Real.cos_arctan_pos u).ne'
  have hc2 : Real.cos θ ^ 2 = 1 / (1 + u ^ 2) := Real.cos_sq_arctan u
  have hsc : Real.sin θ * Real.cos θ = u / (1 + u ^ 2) := by
    calc Real.sin θ * Real.cos θ
        = Real.tan θ * Real.cos θ ^ 2 := by rw [Real.tan_eq_sin_div_cos]; field_simp [hcos]
      _ = u / (1 + u ^ 2) := by rw [Real.tan_arctan, hc2]; ring
  have h4 : (4 : ℝ) * θ = 2 * (2 * θ) := by ring
  rw [h4, Real.cos_two_mul_eq_one_sub, Real.sin_two_mul,
    show 2 * Real.sin θ * Real.cos θ = 2 * (Real.sin θ * Real.cos θ) by ring, hsc]
  have hden : 1 + u ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

/-- Scalar sine-Gordon kink profile `φ(x) = 4 arctan (exp (-(x - b) / c))` (`\eqref{tricry1u}`).
-/
@[expose] def kinkComponent (c b x : ℝ) : ℝ :=
  4 * Real.arctan (Real.exp (-(x - b) / c))

/-- Equational unfolding of `kinkComponent`. -/
theorem kinkComponent_def (c b x : ℝ) :
    kinkComponent c b x = 4 * Real.arctan (Real.exp (-(x - b) / c)) := by
  rw [kinkComponent]

/-- First spatial derivative `φ'(x) = -(4 / c) e^{-(x-b)/c} / (1 + e^{-2(x-b)/c})`. -/
@[expose] def kinkComponentDeriv (c b x : ℝ) : ℝ :=
  -(4 / c) * Real.exp (-(x - b) / c) / (1 + (Real.exp (-(x - b) / c)) ^ 2)

/-- Equational unfolding of `kinkComponentDeriv`. -/
theorem kinkComponentDeriv_def (c b x : ℝ) :
    kinkComponentDeriv c b x =
      -(4 / c) * Real.exp (-(x - b) / c) / (1 + (Real.exp (-(x - b) / c)) ^ 2) := by
  rw [kinkComponentDeriv]

/-- Second spatial derivative `φ''(x) = sin(φ(x)) / c²`. -/
@[expose] def kinkComponentSecondDeriv (c b x : ℝ) : ℝ :=
  Real.sin (kinkComponent c b x) / c ^ 2

/-- Equational unfolding of `kinkComponentSecondDeriv`. -/
theorem kinkComponentSecondDeriv_def (c b x : ℝ) :
    kinkComponentSecondDeriv c b x = Real.sin (kinkComponent c b x) / c ^ 2 := by
  rw [kinkComponentSecondDeriv]

theorem kinkComponentSecondDeriv_eq (c b x : ℝ) :
    kinkComponentSecondDeriv c b x =
      4 * Real.exp (-(x - b) / c) * (1 - (Real.exp (-(x - b) / c)) ^ 2) /
        (c ^ 2 * (1 + (Real.exp (-(x - b) / c)) ^ 2) ^ 2) := by
  rw [kinkComponentSecondDeriv, kinkComponent, sin_four_arctan, div_div, mul_comm _ (c ^ 2)]

theorem kinkComponent_pos (c b x : ℝ) : 0 < kinkComponent c b x := by
  rw [kinkComponent]
  exact mul_pos (by norm_num) (Real.arctan_pos.mpr (Real.exp_pos _))

theorem kinkComponent_lt_two_pi (c b x : ℝ) : kinkComponent c b x < 2 * Real.pi := by
  rw [kinkComponent]
  linarith [Real.arctan_lt_pi_div_two (Real.exp (-(x - b) / c))]

theorem kinkComponentDeriv_neg {c : ℝ} (hc : 0 < c) (b x : ℝ) :
    kinkComponentDeriv c b x < 0 := by
  rw [kinkComponentDeriv]
  have h1 : 0 < (4 / c) * Real.exp (-(x - b) / c) := by positivity
  have h2 : 0 < 1 + (Real.exp (-(x - b) / c)) ^ 2 := by positivity
  rw [show -(4 / c) * Real.exp (-(x - b) / c) / (1 + (Real.exp (-(x - b) / c)) ^ 2) =
      -((4 / c) * Real.exp (-(x - b) / c) / (1 + (Real.exp (-(x - b) / c)) ^ 2)) by ring]
  exact neg_lt_zero.mpr (div_pos h1 h2)

theorem mul_kinkComponentDeriv_zero {c : ℝ} (hc : c ≠ 0) (b : ℝ) :
    c * kinkComponentDeriv c b 0 =
      -4 * Real.exp (b / c) / (1 + (Real.exp (b / c)) ^ 2) := by
  rw [kinkComponentDeriv, zero_sub, neg_neg]
  field_simp [hc]

theorem hasDerivAt_kinkComponent (c b x : ℝ) :
    HasDerivAt (kinkComponent c b) (kinkComponentDeriv c b x) x := by
  unfold kinkComponent kinkComponentDeriv
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t - b) / c))
      (-(1 / c) * Real.exp (-(x - b) / c)) x := by
    have hl : HasDerivAt (fun t : ℝ ↦ -(t - b) / c) (-(1 / c)) x := by
      have h := (((hasDerivAt_id x).sub_const b).neg).div_const c
      exact h.congr_deriv (by simp; ring)
    exact (hl.exp).congr_deriv (by ring)
  exact ((hexp.arctan).const_mul 4).congr_deriv (by ring)

theorem hasDerivAt_kinkComponentDeriv {c : ℝ} (hc : c ≠ 0) (b x : ℝ) :
    HasDerivAt (kinkComponentDeriv c b) (kinkComponentSecondDeriv c b x) x := by
  have heq : kinkComponentDeriv c b = fun t ↦
      -(4 / c) * (Real.exp (-(t - b) / c) / (1 + (Real.exp (-(t - b) / c)) ^ 2)) := by
    ext t; rw [kinkComponentDeriv]; ring
  rw [heq]
  set E : ℝ → ℝ := fun t ↦ Real.exp (-(t - b) / c)
  have hE : HasDerivAt E (-(1 / c) * E x) x := by
    have hl : HasDerivAt (fun t : ℝ ↦ -(t - b) / c) (-(1 / c)) x := by
      have h := (((hasDerivAt_id x).sub_const b).neg).div_const c
      exact h.congr_deriv (by simp; ring)
    exact (hl.exp).congr_deriv (by ring)
  have hden : 1 + E x ^ 2 ≠ 0 := by positivity
  have hq := hE.div ((hE.pow 2).const_add 1) hden
  refine (hq.const_mul (-(4 / c))).congr_deriv ?_
  dsimp only [E] at hden ⊢
  rw [kinkComponentSecondDeriv_eq]
  simp only [Pi.pow_apply]
  field_simp [hc, hden]
  ring

theorem hasDerivAt_kinkComponentSecondDeriv {c : ℝ} (_hc : c ≠ 0) (b x : ℝ) :
    HasDerivAt (kinkComponentSecondDeriv c b)
      (Real.cos (kinkComponent c b x) * kinkComponentDeriv c b x / c ^ 2) x := by
  unfold kinkComponentSecondDeriv
  exact (((hasDerivAt_kinkComponent c b x).sin).div_const (c ^ 2)).congr_deriv (by ring)

/-- Every kink component `φ(x) = 4 arctan(exp(-(x-b)/c))` solves `-c² φ'' + sin φ = 0`. -/
theorem kinkComponent_ode {c : ℝ} (hc : c ≠ 0) (b x : ℝ) :
    -(c ^ 2) * kinkComponentSecondDeriv c b x + Real.sin (kinkComponent c b x) = 0 := by
  rw [kinkComponentSecondDeriv]
  field_simp [hc]
  ring

theorem continuous_kinkComponent (c b : ℝ) : Continuous (kinkComponent c b) :=
  continuous_const.mul (Real.continuous_arctan.comp
    (Real.continuous_exp.comp (((continuous_id.sub continuous_const).neg).div_const c)))

theorem continuous_kinkComponentDeriv (c b : ℝ) : Continuous (kinkComponentDeriv c b) := by
  unfold kinkComponentDeriv
  have hE : Continuous fun x : ℝ ↦ Real.exp (-(x - b) / c) :=
    Real.continuous_exp.comp (((continuous_id.sub continuous_const).neg).div_const c)
  exact (continuous_const.mul hE).div (continuous_const.add (hE.pow 2)) fun x ↦ by positivity

theorem continuous_kinkComponentSecondDeriv (c b : ℝ) :
    Continuous (kinkComponentSecondDeriv c b) :=
  (Real.continuous_sin.comp (continuous_kinkComponent c b)).div_const _

lemma memLp_two_Ioi_of_le_const_mul_exp {f : ℝ → ℝ} {C a : ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (ha : 0 < a) (_hC : 0 ≤ C) (hle : ∀ x : ℝ, |f x| ≤ C * Real.exp (-a * x)) :
    MemLp f 2 (volume.restrict (Ioi 0)) := by
  have hint_exp : IntegrableOn (fun x : ℝ ↦ C ^ 2 * Real.exp (-(2 * a) * x)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -(2 * a) < 0) 0).const_mul (C ^ 2)
  rw [memLp_two_iff_integrable_sq hf]
  refine hint_exp.mono' (hf.pow 2) ((ae_restrict_mem measurableSet_Ioi).mono fun x _ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  calc |f x| ^ 2 ≤ (C * Real.exp (-a * x)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hle x) 2
    _ = C ^ 2 * Real.exp (-(2 * a) * x) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 1; ring_nf

lemma abs_kinkComponent_le {c : ℝ} (_hc : 0 < c) (b x : ℝ) :
    |kinkComponent c b x| ≤ 4 * Real.exp (b / c) * Real.exp (-(1 / c) * x) := by
  have hE : 0 < Real.exp (-(x - b) / c) := Real.exp_pos _
  rw [kinkComponent, abs_of_pos (mul_pos (by norm_num) (Real.arctan_pos.mpr hE))]
  have h1 : Real.arctan (Real.exp (-(x - b) / c)) ≤ Real.exp (-(x - b) / c) :=
    (Real.arctan_lt_self hE).le
  have h2 : Real.exp (-(x - b) / c) = Real.exp (b / c) * Real.exp (-(1 / c) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  nlinarith [h1, h2]

lemma abs_kinkComponentDeriv_le {c : ℝ} (hc : 0 < c) (b x : ℝ) :
    |kinkComponentDeriv c b x| ≤ (4 / c) * Real.exp (b / c) * Real.exp (-(1 / c) * x) := by
  have hE : 0 < Real.exp (-(x - b) / c) := Real.exp_pos _
  have h1 : 1 ≤ 1 + (Real.exp (-(x - b) / c)) ^ 2 := by
    linarith [sq_nonneg (Real.exp (-(x - b) / c))]
  rw [kinkComponentDeriv, abs_div, abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) hc),
    abs_of_pos hE, abs_of_pos (by positivity : 0 < 1 + (Real.exp (-(x - b) / c)) ^ 2)]
  have hdiv := div_le_self (by positivity : 0 ≤ (4 / c) * Real.exp (-(x - b) / c)) h1
  have h2 : Real.exp (-(x - b) / c) = Real.exp (b / c) * Real.exp (-(1 / c) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc (4 / c) * Real.exp (-(x - b) / c) / (1 + (Real.exp (-(x - b) / c)) ^ 2)
      ≤ (4 / c) * Real.exp (-(x - b) / c) := hdiv
    _ = (4 / c) * (Real.exp (b / c) * Real.exp (-(1 / c) * x)) := by rw [h2]
    _ = (4 / c) * Real.exp (b / c) * Real.exp (-(1 / c) * x) := by ring

lemma abs_kinkComponentSecondDeriv_le {c : ℝ} (hc : 0 < c) (b x : ℝ) :
    |kinkComponentSecondDeriv c b x| ≤
      (4 / c ^ 2) * Real.exp (b / c) * Real.exp (-(1 / c) * x) := by
  rw [kinkComponentSecondDeriv, abs_div, abs_of_pos (sq_pos_of_pos hc)]
  have hs := (Real.abs_sin_le_abs (x := kinkComponent c b x)).trans (abs_kinkComponent_le hc b x)
  calc |Real.sin (kinkComponent c b x)| / c ^ 2
      ≤ (4 * Real.exp (b / c) * Real.exp (-(1 / c) * x)) / c ^ 2 :=
        div_le_div_of_nonneg_right hs (sq_nonneg c)
    _ = (4 / c ^ 2) * Real.exp (b / c) * Real.exp (-(1 / c) * x) := by ring

theorem memLp_kinkComponent {c : ℝ} (hc : 0 < c) (b : ℝ) :
    MemLp (kinkComponent c b) 2 (volume.restrict (Ioi 0)) :=
  memLp_two_Ioi_of_le_const_mul_exp
    (continuous_kinkComponent c b).aestronglyMeasurable (by positivity)
    (by positivity) (abs_kinkComponent_le hc b)

theorem memLp_kinkComponentDeriv {c : ℝ} (hc : 0 < c) (b : ℝ) :
    MemLp (kinkComponentDeriv c b) 2 (volume.restrict (Ioi 0)) :=
  memLp_two_Ioi_of_le_const_mul_exp
    (continuous_kinkComponentDeriv c b).aestronglyMeasurable (by positivity)
    (by positivity) (abs_kinkComponentDeriv_le hc b)

theorem memLp_kinkComponentSecondDeriv {c : ℝ} (hc : 0 < c) (b : ℝ) :
    MemLp (kinkComponentSecondDeriv c b) 2 (volume.restrict (Ioi 0)) :=
  memLp_two_Ioi_of_le_const_mul_exp
    (continuous_kinkComponentSecondDeriv c b).aestronglyMeasurable (by positivity)
    (by positivity) (abs_kinkComponentSecondDeriv_le hc b)

/-- Scalar kink component `φ_j ∈ H²(0, ∞)`. -/
def kinkComponentH2 {c : ℝ} (hc : 0 < c) (b : ℝ) : HalfLineH2 :=
  ofHalfLineH2ContDiff
    (continuous_kinkComponent c b).continuousOn
    (continuous_kinkComponentDeriv c b).continuousOn
    (memLp_kinkComponent hc b)
    (memLp_kinkComponentDeriv hc b)
    (memLp_kinkComponentSecondDeriv hc b)
    (fun s t _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_kinkComponent c b r)
      ((continuous_kinkComponentDeriv c b).intervalIntegrable s t)).symm)
    (fun s t _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_kinkComponentDeriv hc.ne' b r)
      ((continuous_kinkComponentSecondDeriv c b).intervalIntegrable s t)).symm)

theorem halfLineH2Val_kinkComponentH2 {c : ℝ} (hc : 0 < c) (b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    halfLineH2Val (kinkComponentH2 hc b) x = kinkComponent c b x :=
  TauCeti.Wkp.halfLineH2Val_ofHalfLineH2ContDiff _ _ _ _ _ _ _ hx

theorem halfLineH2Deriv_kinkComponentH2 {c : ℝ} (hc : 0 < c) (b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    halfLineH2Deriv (kinkComponentH2 hc b) x = kinkComponentDeriv c b x :=
  TauCeti.Wkp.halfLineH2Deriv_ofHalfLineH2ContDiff _ _ _ _ _ _ _ hx

theorem halfLineH2SecondDeriv_kinkComponentH2_ae {c : ℝ} (hc : 0 < c) (b : ℝ) :
    halfLineH2SecondDeriv (kinkComponentH2 hc b) =ᵐ[volume.restrict (Ioi 0)]
      kinkComponentSecondDeriv c b :=
  TauCeti.Wkp.halfLineH2SecondDeriv_ofHalfLineH2ContDiff_ae _ _ _ _ _ _ _

/-- First derivative of a scalar kink component `φ_j'` also belongs to `H²(0, ∞)`. -/
def kinkComponentDerivH2 {c : ℝ} (hc : 0 < c) (b : ℝ) : HalfLineH2 :=
  let f3 : ℝ → ℝ := fun x ↦ Real.cos (kinkComponent c b x) * kinkComponentDeriv c b x / c ^ 2
  have hf3_lp : MemLp f3 2 (volume.restrict (Ioi 0)) := by
    have hm : AEStronglyMeasurable f3 (volume.restrict (Ioi 0)) :=
      (((Real.continuous_cos.comp (continuous_kinkComponent c b)).mul
        (continuous_kinkComponentDeriv c b)).div_const _).aestronglyMeasurable
    refine memLp_two_Ioi_of_le_const_mul_exp (C := (4 / c ^ 3) * Real.exp (b / c)) (a := 1 / c)
      hm (by positivity) (by positivity) fun x ↦ ?_
    dsimp only [f3]
    rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hc)]
    calc |Real.cos (kinkComponent c b x)| * |kinkComponentDeriv c b x| / c ^ 2
        ≤ 1 * ((4 / c) * Real.exp (b / c) * Real.exp (-(1 / c) * x)) / c ^ 2 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact abs_kinkComponentDeriv_le hc b x
      _ = (4 / c ^ 3) * Real.exp (b / c) * Real.exp (-(1 / c) * x) := by ring
  ofHalfLineH2ContDiff
    (continuous_kinkComponentDeriv c b).continuousOn
    (continuous_kinkComponentSecondDeriv c b).continuousOn
    (memLp_kinkComponentDeriv hc b)
    (memLp_kinkComponentSecondDeriv hc b)
    hf3_lp
    (fun s t _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_kinkComponentDeriv hc.ne' b r)
      ((continuous_kinkComponentSecondDeriv c b).intervalIntegrable s t)).symm)
    (fun s t _ _ ↦ (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hasDerivAt_kinkComponentSecondDeriv hc.ne' b r)
      ((((Real.continuous_cos.comp (continuous_kinkComponent c b)).mul
        (continuous_kinkComponentDeriv c b)).div_const _).intervalIntegrable s t)).symm)

theorem halfLineH2Val_kinkComponentDerivH2 {c : ℝ} (hc : 0 < c) (b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    halfLineH2Val (kinkComponentDerivH2 hc b) x = kinkComponentDeriv c b x :=
  TauCeti.Wkp.halfLineH2Val_ofHalfLineH2ContDiff _ _ _ _ _ _ _ hx

theorem halfLineH2Deriv_kinkComponentDerivH2 {c : ℝ} (hc : 0 < c) (b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    halfLineH2Deriv (kinkComponentDerivH2 hc b) x = kinkComponentSecondDeriv c b x :=
  TauCeti.Wkp.halfLineH2Deriv_ofHalfLineH2ContDiff _ _ _ _ _ _ _ hx

theorem halfLineH2SecondDeriv_kinkComponentDerivH2_ae {c : ℝ} (hc : 0 < c) (b : ℝ) :
    halfLineH2SecondDeriv (kinkComponentDerivH2 hc b) =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ Real.cos (kinkComponent c b x) * kinkComponentDeriv c b x / c ^ 2 :=
  TauCeti.Wkp.halfLineH2SecondDeriv_ofHalfLineH2ContDiff_ae _ _ _ _ _ _ _

/-! ### 2. Kink Shift Map `\eqref{arct}`, Regimes 1)–3), and Analyticity -/

/-- Dimensionless shift factor `k(y) = ((1 + y²) / y) arctan y` appearing in `\eqref{arct}`. -/
@[expose] def kinkShiftRatio (y : ℝ) : ℝ :=
  ((1 + y ^ 2) / y) * Real.arctan y

/-- Equational unfolding of `kinkShiftRatio`. -/
theorem kinkShiftRatio_def (y : ℝ) :
    kinkShiftRatio y = ((1 + y ^ 2) / y) * Real.arctan y := by
  rw [kinkShiftRatio]

theorem kinkShiftRatio_one : kinkShiftRatio 1 = Real.pi / 2 := by
  rw [kinkShiftRatio, one_pow, show (1 + 1 : ℝ) / 1 = 2 by ring, Real.arctan_one]
  ring

theorem hasDerivAt_kinkShiftRatio {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt kinkShiftRatio (1 / y + ((y ^ 2 - 1) / y ^ 2) * Real.arctan y) y := by
  unfold kinkShiftRatio
  have h1 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) / t) ((y ^ 2 - 1) / y ^ 2) y := by
    have hq := (((hasDerivAt_id y).pow 2).const_add 1).div (hasDerivAt_id y) hy
    exact hq.congr_deriv (by simp; ring)
  exact (h1.mul (Real.hasDerivAt_arctan y)).congr_deriv (by field_simp [hy]; ring)

theorem kinkShiftRatio_deriv_pos {y : ℝ} (hy : 0 < y) :
    0 < 1 / y + ((y ^ 2 - 1) / y ^ 2) * Real.arctan y := by
  have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy
  have hnum : 0 < y + (y ^ 2 - 1) * Real.arctan y := by
    rcases lt_or_ge y 1 with hy1 | hy1
    · have hart : (1 - y ^ 2) * Real.arctan y < (1 - y ^ 2) * y :=
        mul_lt_mul_of_pos_left (Real.arctan_lt_self hy) (by nlinarith)
      have hy3 : 0 < y ^ 3 := pow_pos hy 3
      linarith
    · have hge : 0 ≤ (y ^ 2 - 1) * Real.arctan y :=
        mul_nonneg (by nlinarith) (Real.arctan_nonneg.mpr hy.le)
      linarith
  rw [show 1 / y + ((y ^ 2 - 1) / y ^ 2) * Real.arctan y =
      (y + (y ^ 2 - 1) * Real.arctan y) / y ^ 2 by field_simp [hy.ne']]
  exact div_pos hnum hy2

theorem strictMonoOn_kinkShiftRatio : StrictMonoOn kinkShiftRatio (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · exact ((continuousOn_const.add (continuousOn_id.pow 2)).div continuousOn_id
      (fun _ hy ↦ (mem_Ioi.mp hy).ne')).mul Real.continuous_arctan.continuousOn
  · intro y hy
    rw [interior_Ioi, mem_Ioi] at hy
    rw [(hasDerivAt_kinkShiftRatio hy.ne').deriv]
    exact kinkShiftRatio_deriv_pos hy

theorem one_lt_kinkShiftRatio {y : ℝ} (hy : 0 < y) : 1 < kinkShiftRatio y := by
  rcases lt_or_ge y 1 with hy1 | hy1
  · let g : ℝ → ℝ := fun t ↦ Real.arctan t - t / (1 + t ^ 2)
    have hg_mono : StrictMonoOn g (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by
        exact Real.continuous_arctan.continuousOn.sub
          (continuousOn_id.div (continuousOn_const.add (continuousOn_id.pow 2))
            fun t _ ↦ by positivity)) fun t ht ↦ ?_
      rw [interior_Ici, mem_Ioi] at ht
      have hden : 1 + t ^ 2 ≠ 0 := by positivity
      have hqt := (hasDerivAt_id t).div (((hasDerivAt_id t).pow 2).const_add 1) hden
      have hd : HasDerivAt g (2 * t ^ 2 / (1 + t ^ 2) ^ 2) t := by
        refine ((Real.hasDerivAt_arctan t).sub hqt).congr_deriv ?_
        simp only [Pi.pow_apply, id_eq]
        field_simp [hden]
        ring
      rw [hd.deriv]
      positivity
    have hlt : y / (1 + y ^ 2) < Real.arctan y :=
      sub_pos.mp (by simpa [g] using hg_mono (mem_Ici.mpr le_rfl) hy.le hy)
    calc (1 : ℝ) = ((1 + y ^ 2) / y) * (y / (1 + y ^ 2)) := by field_simp [hy.ne']
      _ < ((1 + y ^ 2) / y) * Real.arctan y :=
        mul_lt_mul_of_pos_left hlt (div_pos (by positivity) hy)
  · have hpi4 : Real.pi / 4 ≤ Real.arctan y := Real.arctan_one ▸ Real.arctan_mono hy1
    have h2 : 2 ≤ (1 + y ^ 2) / y := by
      rw [le_div_iff₀ hy]; nlinarith [sq_nonneg (y - 1)]
    have hcalc : (1 : ℝ) < 2 * (Real.pi / 4) := by linarith [Real.pi_gt_three]
    have hprod : 2 * (Real.pi / 4) ≤ ((1 + y ^ 2) / y) * Real.arctan y :=
      mul_le_mul h2 hpi4 (by positivity) (by positivity)
    rw [kinkShiftRatio]
    linarith

theorem tendsto_kinkShiftRatio_zero : Tendsto kinkShiftRatio (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun y : ℝ ↦ 1 + y ^ 2) (𝓝[>] 0) (𝓝 1) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    simpa using (show Continuous fun y : ℝ ↦ 1 + y ^ 2 by fun_prop).tendsto 0
  have h2 : Tendsto (fun y : ℝ ↦ Real.arctan y / y) (𝓝[>] 0) (𝓝 1) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_arctan 0)
    rw [show (1 : ℝ) / (1 + 0 ^ 2) = 1 by norm_num] at hs
    have hs' : Tendsto (fun y : ℝ ↦ Real.arctan y / y) (𝓝[≠] 0) (𝓝 1) :=
      hs.congr fun y ↦ by simp [slope_def_field]
    exact hs'.mono_left (nhdsWithin_mono 0 fun y hy ↦ ne_of_gt hy)
  have hmul : Tendsto (fun y : ℝ ↦ (1 + y ^ 2) * (Real.arctan y / y)) (𝓝[>] 0) (𝓝 (1 * 1)) :=
    h1.mul h2
  rw [one_mul] at hmul
  exact hmul.congr fun y ↦ by rw [kinkShiftRatio]; ring

theorem tendsto_kinkShiftRatio_atTop : Tendsto kinkShiftRatio atTop atTop := by
  have hge : ∀ᶠ y in atTop, y * (Real.pi / 4) ≤ kinkShiftRatio y := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have h1 : Real.pi / 4 ≤ Real.arctan y := Real.arctan_one ▸ Real.arctan_mono hy
    have h2 : y ≤ (1 + y ^ 2) / y := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    exact mul_le_mul h2 h1 (by positivity) (by linarith)
  refine tendsto_atTop_mono' atTop hge ?_
  exact tendsto_id.atTop_mul_const (by positivity : 0 < Real.pi / 4)

private lemma exists_unique_kinkShiftRatio_eq {u : ℝ} (hu : 1 < u) :
    ∃! y : ℝ, 0 < y ∧ kinkShiftRatio y = u := by
  obtain ⟨y₁, hy₁_lt, hy₁⟩ :=
    ((tendsto_kinkShiftRatio_zero.eventually (Iio_mem_nhds hu)).and self_mem_nhdsWithin).exists
  obtain ⟨y₂, hy₂_gt, hy₂_ge⟩ :=
    ((tendsto_kinkShiftRatio_atTop.eventually (eventually_gt_atTop u)).and
      (eventually_ge_atTop (y₁ + 1))).exists
  have hcont : ContinuousOn kinkShiftRatio (Icc y₁ y₂) :=
    (((continuousOn_const.add (continuousOn_id.pow 2)) : ContinuousOn (fun x : ℝ ↦ 1 + x ^ 2)
      (Icc y₁ y₂)).div continuousOn_id
      (fun _ hx ↦ (lt_of_lt_of_le (mem_Ioi.mp hy₁) hx.1).ne')).mul
      Real.continuous_arctan.continuousOn
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc (by linarith : y₁ ≤ y₂) hcont
    ⟨hy₁_lt.le, hy₂_gt.le⟩
  have hy_pos : 0 < y := lt_of_lt_of_le (mem_Ioi.mp hy₁) hy_mem.1
  refine ⟨y, ⟨hy_pos, hy_eq⟩, fun y' ⟨hy'_pos, hy'_eq⟩ ↦ ?_⟩
  exact strictMonoOn_kinkShiftRatio.injOn hy'_pos hy_pos (hy'_eq.trans hy_eq.symm)

/-- Smooth inverse `y(u) > 0` of `kinkShiftRatio` on `(1, ∞)`. -/
def invKinkShift (u : ℝ) : ℝ :=
  if hu : 1 < u then Classical.choose (exists_unique_kinkShiftRatio_eq hu).exists else 1

theorem invKinkShift_pos {u : ℝ} (hu : 1 < u) : 0 < invKinkShift u := by
  rw [invKinkShift, dite_eq_left hu]
  exact (Classical.choose_spec (exists_unique_kinkShiftRatio_eq hu).exists).1

theorem kinkShiftRatio_invKinkShift {u : ℝ} (hu : 1 < u) :
    kinkShiftRatio (invKinkShift u) = u := by
  rw [invKinkShift, dite_eq_left hu]
  exact (Classical.choose_spec (exists_unique_kinkShiftRatio_eq hu).exists).2

theorem invKinkShift_kinkShiftRatio {y : ℝ} (hy : 0 < y) :
    invKinkShift (kinkShiftRatio y) = y :=
  (exists_unique_kinkShiftRatio_eq (one_lt_kinkShiftRatio hy)).unique
    ⟨invKinkShift_pos (one_lt_kinkShiftRatio hy),
      kinkShiftRatio_invKinkShift (one_lt_kinkShiftRatio hy)⟩
    ⟨hy, rfl⟩

theorem invKinkShift_pi_div_two : invKinkShift (Real.pi / 2) = 1 := by
  simpa only [kinkShiftRatio_one] using invKinkShift_kinkShiftRatio one_pos

theorem strictMonoOn_invKinkShift : StrictMonoOn invKinkShift (Ioi 1) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  by_contra hle
  push Not at hle
  have hmono := strictMonoOn_kinkShiftRatio.monotoneOn
    (invKinkShift_pos hu₂) (invKinkShift_pos hu₁) hle
  rw [kinkShiftRatio_invKinkShift hu₂, kinkShiftRatio_invKinkShift hu₁] at hmono
  linarith

theorem analyticAt_kinkShiftRatio {y : ℝ} (hy : y ≠ 0) : AnalyticAt ℝ kinkShiftRatio y := by
  have harc : AnalyticAt ℝ Real.arctan y := (Real.contDiff_arctan (n := ω).contDiffAt).analyticAt
  have hnum : AnalyticAt ℝ (fun t : ℝ ↦ 1 + t ^ 2) y :=
    analyticAt_const.add (analyticAt_id.pow 2)
  exact (hnum.div analyticAt_id hy).mul harc

theorem analyticAt_invKinkShift {u : ℝ} (hu : 1 < u) : AnalyticAt ℝ invKinkShift u := by
  set y := invKinkShift u
  have hy : 0 < y := invKinkShift_pos hu
  have hf : AnalyticAt ℝ kinkShiftRatio y := analyticAt_kinkShiftRatio hy.ne'
  have hderiv : deriv kinkShiftRatio y ≠ 0 := by
    rw [(hasDerivAt_kinkShiftRatio hy.ne').deriv]
    exact (kinkShiftRatio_deriv_pos hy).ne'
  set g := hf.hasStrictDerivAt.localInverse kinkShiftRatio (deriv kinkShiftRatio y) y hderiv
  have hfu : kinkShiftRatio y = u := kinkShiftRatio_invKinkShift hu
  have hg_an : AnalyticAt ℝ g u := by
    convert hf.analyticAt_localInverse hderiv
    exact hfu.symm
  have hg_inv : ∀ᶠ v in 𝓝 u, kinkShiftRatio (g v) = v := by
    have hr := hf.hasStrictDerivAt.eventually_right_inverse hderiv
    rwa [hfu] at hr
  have hg_cont : ContinuousAt g u := hg_an.continuousAt
  have hgu : g u = y := by
    have hl := (hf.hasStrictDerivAt.eventually_left_inverse hderiv).self_of_nhds
    simpa only [g, hfu] using hl
  have hg_pos : ∀ᶠ v in 𝓝 u, 0 < g v := by
    rw [← hgu] at hy
    exact hg_cont.tendsto.eventually (Ioi_mem_nhds hy)
  have hu_mem : ∀ᶠ v in 𝓝 u, 1 < v := Ioi_mem_nhds hu
  have hev : ∀ᶠ v in 𝓝 u, g v = invKinkShift v := by
    filter_upwards [hu_mem, hg_pos, hg_inv] with v hv1 hgv hrg
    exact strictMonoOn_kinkShiftRatio.injOn hgv (invKinkShift_pos hv1)
      (hrg.trans (kinkShiftRatio_invKinkShift hv1).symm)
  exact hg_an.congr hev

/-- The real-analytic kink shift coordinate `y(λ) = exp(b₁(λ) / c₁)` solving `\eqref{arct}` for
`λ < -∑ c_j`. -/
def kinkShiftY (c : Fin 3 → ℝ) (lam : ℝ) : ℝ :=
  invKinkShift (-lam / (c 0 + c 1 + c 2))

/-- Equational unfolding of `kinkShiftY`. -/
theorem kinkShiftY_def (c : Fin 3 → ℝ) (lam : ℝ) :
    kinkShiftY c lam = invKinkShift (-lam / (c 0 + c 1 + c 2)) := by
  rw [kinkShiftY]

/-- The real-analytic kink shift vector `b_j(λ) = c_j log(y(λ))` (`\eqref{arct}`). -/
def kinkShiftB (c : Fin 3 → ℝ) (lam : ℝ) (j : Fin 3) : ℝ :=
  c j * Real.log (kinkShiftY c lam)

/-- Equational unfolding of `kinkShiftB`. -/
theorem kinkShiftB_def (c : Fin 3 → ℝ) (lam : ℝ) (j : Fin 3) :
    kinkShiftB c lam j = c j * Real.log (kinkShiftY c lam) := by
  rw [kinkShiftB]

theorem kinkShiftY_pos {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam : lam < -(∑ j : Fin 3, c j)) : 0 < kinkShiftY c lam := by
  have hsum : 0 < c 0 + c 1 + c 2 := by linarith [hc 0, hc 1, hc 2]
  have hlt : 1 < -lam / (c 0 + c 1 + c 2) := by
    rw [Fin.sum_univ_three] at hlam
    rw [lt_div_iff₀ hsum]; linarith
  exact invKinkShift_pos hlt

/-- Exact `\eqref{arct}` equation `((1+y²)/y) arctan(y) ∑ c_j = -λ`. -/
theorem kinkShift_eq {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam : lam < -(∑ j : Fin 3, c j)) :
    kinkShiftRatio (kinkShiftY c lam) * (∑ j : Fin 3, c j) = -lam := by
  have hsum : 0 < c 0 + c 1 + c 2 := by linarith [hc 0, hc 1, hc 2]
  have hlt : 1 < -lam / (c 0 + c 1 + c 2) := by
    rw [Fin.sum_univ_three] at hlam
    rw [lt_div_iff₀ hsum]; linarith
  rw [kinkShiftY, kinkShiftRatio_invKinkShift hlt, Fin.sum_univ_three]
  field_simp [hsum.ne']

theorem analyticAt_kinkShiftB {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam : lam < -(∑ j : Fin 3, c j)) (j : Fin 3) :
    AnalyticAt ℝ (fun l ↦ kinkShiftB c l j) lam := by
  have hsum : 0 < c 0 + c 1 + c 2 := by linarith [hc 0, hc 1, hc 2]
  have hlt : 1 < -lam / (c 0 + c 1 + c 2) := by
    rw [Fin.sum_univ_three] at hlam
    rw [lt_div_iff₀ hsum]; linarith
  have haff : AnalyticAt ℝ (fun l : ℝ ↦ -l / (c 0 + c 1 + c 2)) lam :=
    analyticAt_id.neg.div analyticAt_const hsum.ne'
  have hy : AnalyticAt ℝ (kinkShiftY c) lam :=
    (analyticAt_invKinkShift hlt).comp (f := fun l : ℝ ↦ -l / (c 0 + c 1 + c 2)) haff
  have hlog : AnalyticAt ℝ (fun l ↦ Real.log (kinkShiftY c l)) lam :=
    (analyticAt_log (kinkShiftY_pos hc hlam)).comp hy
  exact analyticAt_const.mul hlog

/-- Kink profile vector `Π_λ(x)` on the tricrystal junction (`\eqref{tricry1u}`), in `H²(Y)`. -/
def tricrystalKinkH2 {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (lam : ℝ) : TricrystalH2 :=
  WithLp.toLp 2 fun j ↦ kinkComponentH2 (hc j) (kinkShiftB c lam j)

/-- Component evaluation of `tricrystalKinkH2`. -/
theorem tricrystalKinkH2_apply {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (lam : ℝ) (j : Fin 3) :
    tricrystalKinkH2 hc lam j = kinkComponentH2 (hc j) (kinkShiftB c lam j) := by
  rw [tricrystalKinkH2]

theorem tricrystalKinkH2_mem_deltaPrimeDom {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam : lam < -(∑ j : Fin 3, c j)) :
    tricrystalH2ToL2CLM (tricrystalKinkH2 hc lam) ∈ tricrystalDeltaPrimeDom c lam := by
  rw [mem_tricrystalDeltaPrimeDom_iff]
  refine ⟨tricrystalKinkH2 hc lam, ?_, rfl⟩
  have hE : ∀ j : Fin 3,
      Real.exp (kinkShiftB c lam j / c j) = kinkShiftY c lam := fun j ↦ by
    rw [kinkShiftB, mul_div_cancel_left₀ _ (hc j).ne', Real.exp_log (kinkShiftY_pos hc hlam)]
  have hderiv : ∀ j : Fin 3,
      c j * halfLineH2Deriv (tricrystalKinkH2 hc lam j) 0 =
        -4 * kinkShiftY c lam / (1 + (kinkShiftY c lam) ^ 2) := fun j ↦ by
    change c j * halfLineH2Deriv (kinkComponentH2 (hc j) (kinkShiftB c lam j)) 0 = _
    rw [halfLineH2Deriv_kinkComponentH2 _ _ le_rfl, mul_kinkComponentDeriv_zero (hc j).ne', hE j]
  have hval : ∀ j : Fin 3,
      halfLineH2Val (tricrystalKinkH2 hc lam j) 0 = 4 * Real.arctan (kinkShiftY c lam) :=
    fun j ↦ by
      change halfLineH2Val (kinkComponentH2 (hc j) (kinkShiftB c lam j)) 0 = _
      rw [halfLineH2Val_kinkComponentH2 _ _ le_rfl, kinkComponent, zero_sub, neg_neg, hE j]
  refine ⟨by rw [hderiv 0, hderiv 1], by rw [hderiv 1, hderiv 2], ?_⟩
  simp_rw [hval, ← Finset.sum_mul, hderiv 0]
  have hy_pos : 0 < kinkShiftY c lam := kinkShiftY_pos hc hlam
  have hden : 1 + (kinkShiftY c lam) ^ 2 ≠ 0 := by positivity
  have hEq := kinkShift_eq hc hlam
  rw [kinkShiftRatio] at hEq
  calc (∑ j : Fin 3, c j) * (4 * Real.arctan (kinkShiftY c lam))
      = 4 * (kinkShiftY c lam / (1 + (kinkShiftY c lam) ^ 2)) *
          ((((1 + (kinkShiftY c lam) ^ 2) / kinkShiftY c lam) *
            Real.arctan (kinkShiftY c lam)) * ∑ j : Fin 3, c j) := by
          field_simp [hy_pos.ne', hden]
    _ = lam * (-4 * kinkShiftY c lam / (1 + (kinkShiftY c lam) ^ 2)) := by
          rw [hEq]; ring

/-- Kink parameter regimes 1)–3) from Subsection 3.1.2. -/
theorem tricrystalKink_regime_bump {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam : lam < -(Real.pi / 2) * ∑ j : Fin 3, c j) (j : Fin 3) :
    0 < kinkShiftB c lam j ∧
      Real.pi < kinkComponent (c j) (kinkShiftB c lam j) 0 ∧
      kinkComponent (c j) (kinkShiftB c lam j) 0 < 2 * Real.pi ∧
      kinkComponentSecondDeriv (c j) (kinkShiftB c lam j) (kinkShiftB c lam j) = 0 ∧
      kinkComponentSecondDeriv (c j) (kinkShiftB c lam j) 0 < 0 := by
  have hsum : 0 < c 0 + c 1 + c 2 := by linarith [hc 0, hc 1, hc 2]
  have hpi2 : Real.pi / 2 < -lam / (c 0 + c 1 + c 2) := by
    rw [Fin.sum_univ_three] at hlam
    rw [lt_div_iff₀ hsum]; linarith
  have h3 : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hy_gt1 : 1 < kinkShiftY c lam := by
    rw [← invKinkShift_pi_div_two]
    exact strictMonoOn_invKinkShift (mem_Ioi.mpr h3) (mem_Ioi.mpr (h3.trans hpi2)) hpi2
  have hb_pos : 0 < kinkShiftB c lam j :=
    mul_pos (hc j) (Real.log_pos hy_gt1)
  have hE0 : Real.exp (-(0 - kinkShiftB c lam j) / c j) = kinkShiftY c lam := by
    rw [zero_sub, neg_neg, kinkShiftB, mul_div_cancel_left₀ _ (hc j).ne',
      Real.exp_log (lt_trans one_pos hy_gt1)]
  have hcj := hc j
  refine ⟨hb_pos, ?_, kinkComponent_lt_two_pi _ _ _, ?_, ?_⟩
  · rw [kinkComponent, hE0]
    have hlt := Real.arctan_strictMono hy_gt1
    rw [Real.arctan_one] at hlt
    linarith
  · rw [kinkComponentSecondDeriv_eq]
    simp [sub_self, Real.exp_zero]
  · rw [kinkComponentSecondDeriv_eq, hE0]
    have hden : 0 < (c j) ^ 2 * (1 + (kinkShiftY c lam) ^ 2) ^ 2 := by positivity
    exact div_neg_of_neg_of_pos (by nlinarith) hden

theorem tricrystalKink_regime_tail {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam1 : -(Real.pi / 2) * ∑ j : Fin 3, c j < lam) (hlam2 : lam < -(∑ j : Fin 3, c j))
    (j : Fin 3) :
    kinkShiftB c lam j < 0 ∧
      (∀ x ≥ 0, kinkComponent (c j) (kinkShiftB c lam j) x < Real.pi ∧
        0 < kinkComponentSecondDeriv (c j) (kinkShiftB c lam j) x) := by
  have hsum : 0 < c 0 + c 1 + c 2 := by linarith [hc 0, hc 1, hc 2]
  have hlt1 : 1 < -lam / (c 0 + c 1 + c 2) := by
    rw [Fin.sum_univ_three] at hlam2
    rw [lt_div_iff₀ hsum]; linarith
  have hlt2 : -lam / (c 0 + c 1 + c 2) < Real.pi / 2 := by
    rw [Fin.sum_univ_three] at hlam1
    rw [div_lt_iff₀ hsum]; linarith
  have h3 : 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hy_lt1 : kinkShiftY c lam < 1 := by
    rw [← invKinkShift_pi_div_two]
    exact strictMonoOn_invKinkShift hlt1 h3 hlt2
  have hy_pos : 0 < kinkShiftY c lam := invKinkShift_pos hlt1
  have hb_neg : kinkShiftB c lam j < 0 :=
    mul_neg_of_pos_of_neg (hc j) (Real.log_neg hy_pos hy_lt1)
  have hcj := hc j
  refine ⟨hb_neg, fun x hx ↦ ?_⟩
  have hE_lt1 : Real.exp (-(x - kinkShiftB c lam j) / c j) < 1 := by
    rw [Real.exp_lt_one_iff, div_neg_iff]
    exact Or.inr ⟨by linarith, hcj⟩
  refine ⟨?_, ?_⟩
  · rw [kinkComponent]
    have hlt := Real.arctan_strictMono hE_lt1
    rw [Real.arctan_one] at hlt
    linarith
  · rw [kinkComponentSecondDeriv_eq]
    have hE_pos : 0 < Real.exp (-(x - kinkShiftB c lam j) / c j) := Real.exp_pos _
    exact div_pos (by nlinarith) (by positivity)

theorem tricrystalKink_regime_zero {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) (j : Fin 3) :
    kinkShiftB c (-(Real.pi / 2) * ∑ i : Fin 3, c i) j = 0 ∧
      kinkComponent (c j) (kinkShiftB c (-(Real.pi / 2) * ∑ i : Fin 3, c i) j) 0 = Real.pi ∧
      kinkComponentSecondDeriv (c j) (kinkShiftB c (-(Real.pi / 2) * ∑ i : Fin 3, c i) j) 0 = 0 ∧
      ∀ x > 0, 0 <
        kinkComponentSecondDeriv (c j) (kinkShiftB c (-(Real.pi / 2) * ∑ i : Fin 3, c i) j) x := by
  have hsum : c 0 + c 1 + c 2 ≠ 0 := by linarith [hc 0, hc 1, hc 2]
  have hy1 : kinkShiftY c (-(Real.pi / 2) * ∑ i : Fin 3, c i) = 1 := by
    rw [kinkShiftY, Fin.sum_univ_three,
      show -(-(Real.pi / 2) * (c 0 + c 1 + c 2)) / (c 0 + c 1 + c 2) =
        Real.pi / 2 by field_simp [hsum], invKinkShift_pi_div_two]
  have hb0 : kinkShiftB c (-(Real.pi / 2) * ∑ i : Fin 3, c i) j = 0 := by
    rw [kinkShiftB, hy1, Real.log_one, mul_zero]
  have hcj := hc j
  refine ⟨hb0, ?_, ?_, fun x hx ↦ ?_⟩
  · rw [hb0, kinkComponent]
    norm_num [Real.arctan_one]
    ring
  · rw [hb0, kinkComponentSecondDeriv_eq]
    simp [sub_self, Real.exp_zero]
  · rw [hb0, kinkComponentSecondDeriv_eq]
    have hE_pos : 0 < Real.exp (-(x - 0) / c j) := Real.exp_pos _
    have hE_lt1 : Real.exp (-(x - 0) / c j) < 1 := by
      rw [Real.exp_lt_one_iff, sub_zero, div_neg_iff]
      exact Or.inr ⟨by linarith, hcj⟩
    exact div_pos (by nlinarith) (by positivity)

/-- Uniform `L^∞` Lipschitz estimate for `a ↦ cos(kinkComponent c a x)`. -/
theorem abs_cos_kinkComponent_sub_le {c : ℝ} (hc : 0 < c) (a₁ a₀ x : ℝ) :
    |Real.cos (kinkComponent c a₁ x) - Real.cos (kinkComponent c a₀ x)| ≤
      (2 / c) * |a₁ - a₀| := by
  let g : ℝ → ℝ := fun a ↦ Real.cos (kinkComponent c a x)
  have hg : ∀ a : ℝ, HasDerivAt g (-Real.sin (kinkComponent c a x) *
      ((4 / c) * Real.exp (-(x - a) / c) / (1 + (Real.exp (-(x - a) / c)) ^ 2))) a := fun a ↦ by
    have hE : HasDerivAt (fun t : ℝ ↦ Real.exp (-(x - t) / c))
        ((1 / c) * Real.exp (-(x - a) / c)) a := by
      have hl : HasDerivAt (fun t : ℝ ↦ -(x - t) / c) (1 / c) a := by
        have h := ((hasDerivAt_id a).const_sub x).neg.div_const c
        exact h.congr_deriv (by simp)
      exact (hl.exp).congr_deriv (by ring)
    have h1 := ((hE.arctan).const_mul 4).cos
    refine h1.congr_deriv ?_
    change -Real.sin (kinkComponent c a x) * _ = _
    ring
  have hbound : ∀ a : ℝ, ‖-Real.sin (kinkComponent c a x) *
      ((4 / c) * Real.exp (-(x - a) / c) / (1 + (Real.exp (-(x - a) / c)) ^ 2))‖ ≤ 2 / c :=
    fun a ↦ by
      set E := Real.exp (-(x - a) / c)
      have hE_pos : 0 < E := Real.exp_pos _
      rw [Real.norm_eq_abs, abs_mul, abs_neg]
      have hfac_nn : 0 ≤ (4 / c) * E / (1 + E ^ 2) := by positivity
      rw [abs_of_nonneg hfac_nn]
      have h2E : 2 * E ≤ 1 + E ^ 2 := by nlinarith [sq_nonneg (E - 1)]
      have hfrac : (4 / c) * E / (1 + E ^ 2) ≤ 2 / c := by
        rw [div_le_div_iff₀ (by positivity) hc]
        nlinarith [div_mul_cancel₀ (4 : ℝ) hc.ne']
      calc |Real.sin (kinkComponent c a x)| * ((4 / c) * E / (1 + E ^ 2))
          ≤ 1 * (2 / c) := mul_le_mul (Real.abs_sin_le_one _) hfrac hfac_nn zero_le_one
        _ = 2 / c := one_mul _
  simpa only [g, Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun a _ ↦ (hg a).differentiableAt)
      (fun a _ ↦ (hg a).deriv ▸ hbound a) convex_univ (mem_univ a₀) (mem_univ a₁)

/-! ### 4. Parameter Analyticity, `C¹` Regularity in `H²(Y)`, ODE, and Witness -/

private lemma analyticAt_kinkComponent_shift (c b₀ x : ℝ) :
    AnalyticAt ℝ (fun b ↦ kinkComponent c b x) b₀ := by
  have hexp : AnalyticAt ℝ (fun b : ℝ ↦ Real.exp (-(x - b) / c)) b₀ :=
    (Real.contDiff_exp (n := ω).contDiffAt).analyticAt.comp
      (((analyticAt_const.sub analyticAt_id).neg).mul analyticAt_const)
  have harc : AnalyticAt ℝ Real.arctan (Real.exp (-(x - b₀) / c)) :=
    (Real.contDiff_arctan (n := ω).contDiffAt).analyticAt
  exact analyticAt_const.mul (harc.fun_comp (f := fun b ↦ Real.exp (-(x - b) / c)) hexp)

private lemma analyticAt_kinkComponentDeriv_shift (c b₀ x : ℝ) :
    AnalyticAt ℝ (fun b ↦ kinkComponentDeriv c b x) b₀ := by
  have hexp : AnalyticAt ℝ (fun b : ℝ ↦ Real.exp (-(x - b) / c)) b₀ :=
    (Real.contDiff_exp (n := ω).contDiffAt).analyticAt.comp
      (((analyticAt_const.sub analyticAt_id).neg).mul analyticAt_const)
  have hden : 1 + (Real.exp (-(x - b₀) / c)) ^ 2 ≠ 0 := by positivity
  exact (analyticAt_const.mul hexp).div (analyticAt_const.add (hexp.pow 2)) hden

private lemma analyticAt_kinkComponentSecondDeriv_shift (c b₀ x : ℝ) :
    AnalyticAt ℝ (fun b ↦ kinkComponentSecondDeriv c b x) b₀ := by
  have hsin : AnalyticAt ℝ Real.sin (kinkComponent c b₀ x) :=
    (Real.contDiff_sin (n := ω).contDiffAt).analyticAt
  exact (hsin.fun_comp (f := fun b ↦ kinkComponent c b x)
    (analyticAt_kinkComponent_shift c b₀ x)).mul analyticAt_const

/-- Real-analyticity in `λ < -∑ c_j` of `λ ↦ φ_j(x; λ)` at each spatial point `x`. -/
theorem analyticAt_kinkComponent_param {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam : lam < -(∑ j : Fin 3, c j)) (j : Fin 3) (x : ℝ) :
    AnalyticAt ℝ (fun l ↦ kinkComponent (c j) (kinkShiftB c l j) x) lam :=
  (analyticAt_kinkComponent_shift (c j) (kinkShiftB c lam j) x).fun_comp
    (f := fun l ↦ kinkShiftB c l j) (analyticAt_kinkShiftB hc hlam j)

/-- Real-analyticity in `λ < -∑ c_j` of `λ ↦ φ_j'(x; λ)` at each spatial point `x`. -/
theorem analyticAt_kinkComponentDeriv_param {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam : lam < -(∑ j : Fin 3, c j)) (j : Fin 3) (x : ℝ) :
    AnalyticAt ℝ (fun l ↦ kinkComponentDeriv (c j) (kinkShiftB c l j) x) lam :=
  (analyticAt_kinkComponentDeriv_shift (c j) (kinkShiftB c lam j) x).fun_comp
    (f := fun l ↦ kinkShiftB c l j) (analyticAt_kinkShiftB hc hlam j)

/-- Real-analyticity in `λ < -∑ c_j` of `λ ↦ φ_j''(x; λ)` at each spatial point `x`. -/
theorem analyticAt_kinkComponentSecondDeriv_param {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam : lam < -(∑ j : Fin 3, c j)) (j : Fin 3) (x : ℝ) :
    AnalyticAt ℝ (fun l ↦ kinkComponentSecondDeriv (c j) (kinkShiftB c l j) x) lam :=
  (analyticAt_kinkComponentSecondDeriv_shift (c j) (kinkShiftB c lam j) x).fun_comp
    (f := fun l ↦ kinkShiftB c l j) (analyticAt_kinkShiftB hc hlam j)

private def kinkComponentThirdDeriv (c b x : ℝ) : ℝ :=
  Real.cos (kinkComponent c b x) * kinkComponentDeriv c b x / c ^ 2

private def kinkComponentFourthDeriv (c b x : ℝ) : ℝ :=
  (-Real.sin (kinkComponent c b x) * kinkComponentDeriv c b x ^ 2 +
    Real.cos (kinkComponent c b x) * kinkComponentSecondDeriv c b x) / c ^ 2

private lemma hasDerivAt_kinkComponent_shift (c b₀ x : ℝ) :
    HasDerivAt (fun b ↦ kinkComponent c b x) (-kinkComponentDeriv c b₀ x) b₀ := by
  have hE : HasDerivAt (fun b : ℝ ↦ Real.exp (-(x - b) / c))
      ((1 / c) * Real.exp (-(x - b₀) / c)) b₀ := by
    have hl : HasDerivAt (fun b : ℝ ↦ -(x - b) / c) (1 / c) b₀ := by
      have h := ((hasDerivAt_id b₀).const_sub x).neg.div_const c
      exact h.congr_deriv (by simp)
    exact (hl.exp).congr_deriv (by ring)
  refine ((hE.arctan).const_mul 4).congr_deriv ?_
  unfold kinkComponentDeriv
  ring

private lemma hasDerivAt_kinkComponentDeriv_shift {c : ℝ} (hc : c ≠ 0) (b₀ x : ℝ) :
    HasDerivAt (fun b ↦ kinkComponentDeriv c b x) (-kinkComponentSecondDeriv c b₀ x) b₀ := by
  have heq : (fun b ↦ kinkComponentDeriv c b x) = fun b ↦
      -(4 / c) * (Real.exp (-(x - b) / c) / (1 + (Real.exp (-(x - b) / c)) ^ 2)) := by
    ext b; rw [kinkComponentDeriv]; ring
  rw [heq]
  set E : ℝ → ℝ := fun b ↦ Real.exp (-(x - b) / c)
  have hE : HasDerivAt E ((1 / c) * E b₀) b₀ := by
    have hl : HasDerivAt (fun b : ℝ ↦ -(x - b) / c) (1 / c) b₀ := by
      have h := ((hasDerivAt_id b₀).const_sub x).neg.div_const c
      exact h.congr_deriv (by simp)
    exact (hl.exp).congr_deriv (by ring)
  have hden : 1 + E b₀ ^ 2 ≠ 0 := by positivity
  have hq := hE.div ((hE.pow 2).const_add 1) hden
  refine (hq.const_mul (-(4 / c))).congr_deriv ?_
  dsimp only [E] at hden ⊢
  rw [kinkComponentSecondDeriv_eq]
  simp only [Pi.pow_apply]
  field_simp [hc, hden]
  ring

private lemma hasDerivAt_kinkComponentSecondDeriv_shift {c : ℝ} (_hc : c ≠ 0) (b₀ x : ℝ) :
    HasDerivAt (fun b ↦ kinkComponentSecondDeriv c b x)
      (-kinkComponentThirdDeriv c b₀ x) b₀ := by
  unfold kinkComponentSecondDeriv kinkComponentThirdDeriv
  exact (((hasDerivAt_kinkComponent_shift c b₀ x).sin).div_const (c ^ 2)).congr_deriv (by ring)

private lemma hasDerivAt_kinkComponentThirdDeriv_shift {c : ℝ} (hc : c ≠ 0) (b₀ x : ℝ) :
    HasDerivAt (fun b ↦ kinkComponentThirdDeriv c b x)
      (-kinkComponentFourthDeriv c b₀ x) b₀ := by
  unfold kinkComponentThirdDeriv kinkComponentFourthDeriv
  have h1 := ((hasDerivAt_kinkComponent_shift c b₀ x).cos).mul
    (hasDerivAt_kinkComponentDeriv_shift hc b₀ x)
  exact (h1.div_const (c ^ 2)).congr_deriv (by ring)

private lemma abs_kinkComponentDeriv_le_two_div {c : ℝ} (hc : 0 < c) (b x : ℝ) :
    |kinkComponentDeriv c b x| ≤ 2 / c := by
  set E := Real.exp (-(x - b) / c)
  have hE_pos : 0 < E := Real.exp_pos _
  rw [kinkComponentDeriv, abs_div, abs_mul, abs_neg, abs_of_pos (div_pos (by norm_num) hc),
    abs_of_pos hE_pos, abs_of_pos (by positivity : 0 < 1 + E ^ 2)]
  have h2E : 2 * E ≤ 1 + E ^ 2 := by nlinarith [sq_nonneg (E - 1)]
  rw [div_le_div_iff₀ (by positivity) hc]
  nlinarith [div_mul_cancel₀ (4 : ℝ) hc.ne']

private lemma abs_kinkComponentThirdDeriv_le {c : ℝ} (hc : 0 < c) (b x : ℝ) :
    |kinkComponentThirdDeriv c b x| ≤
      (4 / c ^ 3) * Real.exp (b / c) * Real.exp (-(1 / c) * x) := by
  unfold kinkComponentThirdDeriv
  rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hc)]
  calc |Real.cos (kinkComponent c b x)| * |kinkComponentDeriv c b x| / c ^ 2
      ≤ 1 * ((4 / c) * Real.exp (b / c) * Real.exp (-(1 / c) * x)) / c ^ 2 := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact abs_kinkComponentDeriv_le hc b x
    _ = (4 / c ^ 3) * Real.exp (b / c) * Real.exp (-(1 / c) * x) := by ring

private lemma abs_kinkComponentFourthDeriv_le {c : ℝ} (hc : 0 < c) (b x : ℝ) :
    |kinkComponentFourthDeriv c b x| ≤
      (12 / c ^ 4) * Real.exp (b / c) * Real.exp (-(1 / c) * x) := by
  unfold kinkComponentFourthDeriv
  rw [abs_div, abs_of_pos (sq_pos_of_pos hc)]
  have hsq : |kinkComponentDeriv c b x| ^ 2 ≤
      (8 / c ^ 2) * Real.exp (b / c) * Real.exp (-(1 / c) * x) := by
    calc |kinkComponentDeriv c b x| ^ 2
        = |kinkComponentDeriv c b x| * |kinkComponentDeriv c b x| := sq _
      _ ≤ (2 / c) * ((4 / c) * Real.exp (b / c) * Real.exp (-(1 / c) * x)) :=
          mul_le_mul (abs_kinkComponentDeriv_le_two_div hc b x)
            (abs_kinkComponentDeriv_le hc b x) (abs_nonneg _) (by positivity)
      _ = (8 / c ^ 2) * Real.exp (b / c) * Real.exp (-(1 / c) * x) := by ring
  have hnum : |-Real.sin (kinkComponent c b x) * kinkComponentDeriv c b x ^ 2 +
      Real.cos (kinkComponent c b x) * kinkComponentSecondDeriv c b x| ≤
      (12 / c ^ 2) * Real.exp (b / c) * Real.exp (-(1 / c) * x) := by
    calc |-Real.sin (kinkComponent c b x) * kinkComponentDeriv c b x ^ 2 +
          Real.cos (kinkComponent c b x) * kinkComponentSecondDeriv c b x|
        ≤ |-Real.sin (kinkComponent c b x) * kinkComponentDeriv c b x ^ 2| +
            |Real.cos (kinkComponent c b x) * kinkComponentSecondDeriv c b x| :=
          abs_add_le _ _
      _ = |Real.sin (kinkComponent c b x)| * |kinkComponentDeriv c b x| ^ 2 +
            |Real.cos (kinkComponent c b x)| * |kinkComponentSecondDeriv c b x| := by
          rw [abs_mul, abs_neg, abs_mul, abs_pow]
      _ ≤ 1 * ((8 / c ^ 2) * Real.exp (b / c) * Real.exp (-(1 / c) * x)) +
            1 * ((4 / c ^ 2) * Real.exp (b / c) * Real.exp (-(1 / c) * x)) := by
          gcongr
          · exact Real.abs_sin_le_one _
          · exact Real.abs_cos_le_one _
          · exact abs_kinkComponentSecondDeriv_le hc b x
      _ = (12 / c ^ 2) * Real.exp (b / c) * Real.exp (-(1 / c) * x) := by ring
  calc |-Real.sin (kinkComponent c b x) * kinkComponentDeriv c b x ^ 2 +
        Real.cos (kinkComponent c b x) * kinkComponentSecondDeriv c b x| / c ^ 2
      ≤ ((12 / c ^ 2) * Real.exp (b / c) * Real.exp (-(1 / c) * x)) / c ^ 2 :=
        div_le_div_of_nonneg_right hnum (sq_nonneg c)
    _ = (12 / c ^ 4) * Real.exp (b / c) * Real.exp (-(1 / c) * x) := by ring

private lemma abs_sub_le_of_mvt_Icc {f f' : ℝ → ℝ} {b₀ K : ℝ} (_hK : 0 ≤ K)
    (hf' : ∀ b, HasDerivAt f (f' b) b)
    (hbound : ∀ b ∈ Icc (b₀ - 1) (b₀ + 1), |f' b| ≤ K)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    |f (b₀ + s) - f b₀| ≤ K * |s| := by
  have hb₀ : b₀ ∈ Icc (b₀ - 1) (b₀ + 1) := ⟨by linarith, by linarith⟩
  have hbs : b₀ + s ∈ Icc (b₀ - 1) (b₀ + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simpa only [Real.norm_eq_abs, add_sub_cancel_left] using
    Convex.norm_image_sub_le_of_norm_deriv_le (fun b _ ↦ (hf' b).differentiableAt)
      (fun b hb ↦ (hf' b).deriv ▸ hbound b hb) (convex_Icc (b₀ - 1) (b₀ + 1)) hb₀ hbs

private lemma abs_taylor_rem_le {f f' f'' : ℝ → ℝ} {b₀ K : ℝ} (hK : 0 ≤ K)
    (hf' : ∀ b, HasDerivAt f (f' b) b)
    (hf'' : ∀ b, HasDerivAt f' (f'' b) b)
    (hbound : ∀ b ∈ Icc (b₀ - 1) (b₀ + 1), |f'' b| ≤ K)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    |f (b₀ + s) - f b₀ - s * f' b₀| ≤ K * s ^ 2 := by
  let r : ℝ → ℝ := fun t ↦ f (b₀ + t) - f b₀ - t * f' b₀
  have hr_deriv : ∀ t : ℝ, HasDerivAt r (f' (b₀ + t) - f' b₀) t := fun t ↦ by
    have h1 := (hf' (b₀ + t)).comp t ((hasDerivAt_id t).const_add b₀)
    have h2 := (h1.sub_const (f b₀)).sub ((hasDerivAt_id t).mul_const (f' b₀))
    exact h2.congr_deriv (by simp)
  have hsub : uIcc 0 s ⊆ Icc (-1 : ℝ) 1 :=
    uIcc_subset_Icc ⟨by linarith, by linarith⟩ hs
  have hr_bound : ∀ t ∈ uIcc 0 s, ‖deriv r t‖ ≤ K * |s| := fun t ht ↦ by
    rw [(hr_deriv t).deriv, Real.norm_eq_abs]
    have ht_le : |t| ≤ |s| := by
      rcases le_total 0 s with hs0 | hs0
      · rw [uIcc_of_le hs0] at ht
        rw [abs_of_nonneg ht.1, abs_of_nonneg hs0]
        exact ht.2
      · rw [uIcc_of_ge hs0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos hs0]
        linarith [ht.1]
    calc |f' (b₀ + t) - f' b₀| ≤ K * |t| := abs_sub_le_of_mvt_Icc hK hf'' hbound (hsub ht)
      _ ≤ K * |s| := mul_le_mul_of_nonneg_left ht_le hK
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hr_deriv t).differentiableAt) hr_bound (convex_uIcc 0 s)
    left_mem_uIcc right_mem_uIcc
  have hr0 : r 0 = 0 := by simp [r]
  rw [hr0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
  calc |r s| ≤ K * |s| * |s| := hmv
    _ = K * (|s| * |s|) := by ring
    _ = K * s ^ 2 := by rw [← sq, sq_abs]

private lemma norm_lp_sq_le_of_ae_le_exp (g : Lp ℝ 2 (volume.restrict (Ioi (0 : ℝ))))
    {C a : ℝ} (ha : 0 < a) (_hC : 0 ≤ C)
    (hle : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), |g x| ≤ C * Real.exp (-a * x)) :
    ‖g‖ ^ 2 ≤ C ^ 2 * ∫ x in Ioi (0 : ℝ), Real.exp (-(2 * a) * x) := by
  have hint_exp : IntegrableOn (fun x : ℝ ↦ C ^ 2 * Real.exp (-(2 * a) * x)) (Ioi 0) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -(2 * a) < 0) 0).const_mul (C ^ 2)
  have hgn : ‖g‖ ^ 2 = ∫ x in Ioi (0 : ℝ), g x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, ← sq]
  rw [hgn, ← integral_const_mul]
  refine integral_mono_ae (MemLp.integrable_sq (Lp.memLp g)) hint_exp (hle.mono fun x hx ↦ ?_)
  calc g x ^ 2 = |g x| ^ 2 := (sq_abs _).symm
    _ ≤ (C * Real.exp (-a * x)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
    _ = C ^ 2 * Real.exp (-(2 * a) * x) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 1; ring_nf

private lemma hasDerivAt_kinkComponentH2 {c : ℝ} (hc : 0 < c) (b₀ : ℝ) :
    HasDerivAt (kinkComponentH2 hc) (-kinkComponentDerivH2 hc b₀) b₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
  set M := Real.exp ((b₀ + 1) / c)
  have hM_pos : 0 < M := Real.exp_pos _
  have hM_le : ∀ b ∈ Icc (b₀ - 1) (b₀ + 1), Real.exp (b / c) ≤ M := fun b hb ↦
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hb.2 hc.le)
  set I0 : ℝ := ∫ x in Ioi (0 : ℝ), Real.exp (-(2 * (1 / c)) * x)
  have hI0_nonneg : 0 ≤ I0 := integral_nonneg fun _ ↦ Real.exp_nonneg _
  set Ctot : ℝ := (((4 / c ^ 2) * M) ^ 2 + ((4 / c ^ 3) * M) ^ 2 + ((12 / c ^ 4) * M) ^ 2) * I0
  have hCtot_nonneg : 0 ≤ Ctot := by positivity
  let Δ : ℝ → HalfLineH2 := fun s ↦
    kinkComponentH2 hc (b₀ + s) - kinkComponentH2 hc b₀ - s • (-kinkComponentDerivH2 hc b₀)
  have hΔ_norm : ∀ s ∈ Icc (-1 : ℝ) 1, ‖Δ s‖ ≤ Real.sqrt Ctot * |s| ^ 2 := fun s hs ↦ by
    have hval_ae : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
        |(halfLineH2ValueL (Δ s) : ℝ → ℝ) x| ≤
          ((4 / c ^ 2) * M * s ^ 2) * Real.exp (-(1 / c) * x) := by
      have hae1 : (halfLineH2ValueL (Δ s) : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)]
          halfLineH2Val (Δ s) := by
        rw [TauCeti.Wkp.halfLineH2ValueL_apply]
        exact W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L (Δ s))
      filter_upwards [hae1, ae_restrict_mem measurableSet_Ioi] with x hx hx0
      have hx_nn : 0 ≤ x := (mem_Ioi.mp hx0).le
      rw [hx]
      have hpt : halfLineH2Val (Δ s) x =
          kinkComponent c (b₀ + s) x - kinkComponent c b₀ x - s * (-kinkComponentDeriv c b₀ x) := by
        dsimp only [Δ]
        rw [TauCeti.Wkp.halfLineH2Val_sub, TauCeti.Wkp.halfLineH2Val_sub,
          TauCeti.Wkp.halfLineH2Val_smul, TauCeti.Wkp.halfLineH2Val_neg,
          halfLineH2Val_kinkComponentH2 _ _ hx_nn,
          halfLineH2Val_kinkComponentH2 _ _ hx_nn,
          halfLineH2Val_kinkComponentDerivH2 _ _ hx_nn]
      rw [hpt]
      have hrem := abs_taylor_rem_le
        (K := (4 / c ^ 2) * M * Real.exp (-(1 / c) * x)) (by positivity)
        (fun b ↦ hasDerivAt_kinkComponent_shift c b x)
        (fun b ↦ (hasDerivAt_kinkComponentDeriv_shift hc.ne' b x).neg)
        (fun b hb ↦ by
          rw [abs_neg, abs_neg]
          calc |kinkComponentSecondDeriv c b x|
              ≤ (4 / c ^ 2) * Real.exp (b / c) * Real.exp (-(1 / c) * x) :=
                abs_kinkComponentSecondDeriv_le hc b x
            _ ≤ (4 / c ^ 2) * M * Real.exp (-(1 / c) * x) := by
                have := hM_le b hb; gcongr)
        hs
      calc |kinkComponent c (b₀ + s) x - kinkComponent c b₀ x - s * (-kinkComponentDeriv c b₀ x)|
          ≤ (4 / c ^ 2) * M * Real.exp (-(1 / c) * x) * s ^ 2 := hrem
        _ = ((4 / c ^ 2) * M * s ^ 2) * Real.exp (-(1 / c) * x) := by ring
    have hder_ae : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
        |(halfLineH2DerivL (Δ s) : ℝ → ℝ) x| ≤
          ((4 / c ^ 3) * M * s ^ 2) * Real.exp (-(1 / c) * x) := by
      filter_upwards [TauCeti.Wkp.gradient_ae_eq_halfLineH2Deriv (Δ s),
        ae_restrict_mem measurableSet_Ioi] with x hx hx0
      have hx_nn : 0 ≤ x := (mem_Ioi.mp hx0).le
      rw [hx]
      have hpt : halfLineH2Deriv (Δ s) x =
          kinkComponentDeriv c (b₀ + s) x - kinkComponentDeriv c b₀ x -
            s * (-kinkComponentSecondDeriv c b₀ x) := by
        dsimp only [Δ]
        rw [TauCeti.Wkp.halfLineH2Deriv_sub, TauCeti.Wkp.halfLineH2Deriv_sub,
          TauCeti.Wkp.halfLineH2Deriv_smul, TauCeti.Wkp.halfLineH2Deriv_neg,
          halfLineH2Deriv_kinkComponentH2 _ _ hx_nn,
          halfLineH2Deriv_kinkComponentH2 _ _ hx_nn,
          halfLineH2Deriv_kinkComponentDerivH2 _ _ hx_nn]
      rw [hpt]
      have hrem := abs_taylor_rem_le
        (K := (4 / c ^ 3) * M * Real.exp (-(1 / c) * x)) (by positivity)
        (fun b ↦ hasDerivAt_kinkComponentDeriv_shift hc.ne' b x)
        (fun b ↦ (hasDerivAt_kinkComponentSecondDeriv_shift hc.ne' b x).neg)
        (fun b hb ↦ by
          rw [abs_neg, abs_neg]
          calc |kinkComponentThirdDeriv c b x|
              ≤ (4 / c ^ 3) * Real.exp (b / c) * Real.exp (-(1 / c) * x) :=
                abs_kinkComponentThirdDeriv_le hc b x
            _ ≤ (4 / c ^ 3) * M * Real.exp (-(1 / c) * x) := by
                have := hM_le b hb; gcongr)
        hs
      calc |kinkComponentDeriv c (b₀ + s) x - kinkComponentDeriv c b₀ x -
              s * (-kinkComponentSecondDeriv c b₀ x)|
          ≤ (4 / c ^ 3) * M * Real.exp (-(1 / c) * x) * s ^ 2 := hrem
        _ = ((4 / c ^ 3) * M * s ^ 2) * Real.exp (-(1 / c) * x) := by ring
    have hsec_ae : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
        |(halfLineH2SecondDerivL (Δ s) : ℝ → ℝ) x| ≤
          ((12 / c ^ 4) * M * s ^ 2) * Real.exp (-(1 / c) * x) := by
      have hlin : halfLineH2SecondDerivL (Δ s) =
          halfLineH2SecondDerivL (kinkComponentH2 hc (b₀ + s)) -
            halfLineH2SecondDerivL (kinkComponentH2 hc b₀) -
            s • (-halfLineH2SecondDerivL (kinkComponentDerivH2 hc b₀)) := by
        dsimp only [Δ]
        rw [map_sub, map_sub, map_smul, map_neg]
      have hcoe1 := Lp.coeFn_sub
        (halfLineH2SecondDerivL (kinkComponentH2 hc (b₀ + s)) -
          halfLineH2SecondDerivL (kinkComponentH2 hc b₀))
        (s • (-halfLineH2SecondDerivL (kinkComponentDerivH2 hc b₀)))
      have hcoe2 := Lp.coeFn_sub
        (halfLineH2SecondDerivL (kinkComponentH2 hc (b₀ + s)))
        (halfLineH2SecondDerivL (kinkComponentH2 hc b₀))
      have hcoe3 := Lp.coeFn_smul s (-halfLineH2SecondDerivL (kinkComponentDerivH2 hc b₀))
      have hcoe4 := Lp.coeFn_neg (halfLineH2SecondDerivL (kinkComponentDerivH2 hc b₀))
      filter_upwards [hcoe1, hcoe2, hcoe3, hcoe4,
        halfLineH2SecondDeriv_kinkComponentH2_ae hc (b₀ + s),
        halfLineH2SecondDeriv_kinkComponentH2_ae hc b₀,
        halfLineH2SecondDeriv_kinkComponentDerivH2_ae hc b₀] with x hc1 hc2 hc3 hc4 hs1 hs2 hs3
      have hpt : (halfLineH2SecondDerivL (Δ s) : ℝ → ℝ) x =
          kinkComponentSecondDeriv c (b₀ + s) x - kinkComponentSecondDeriv c b₀ x -
            s * (-kinkComponentThirdDeriv c b₀ x) := by
        rw [hlin, hc1, Pi.sub_apply, hc2, Pi.sub_apply, hc3, Pi.smul_apply, hc4, Pi.neg_apply,
          smul_eq_mul]
        change halfLineH2SecondDeriv (kinkComponentH2 hc (b₀ + s)) x -
          halfLineH2SecondDeriv (kinkComponentH2 hc b₀) x -
          s * (-halfLineH2SecondDeriv (kinkComponentDerivH2 hc b₀) x) = _
        rw [hs1, hs2, hs3]
        rfl
      rw [hpt]
      have hrem := abs_taylor_rem_le
        (K := (12 / c ^ 4) * M * Real.exp (-(1 / c) * x)) (by positivity)
        (fun b ↦ hasDerivAt_kinkComponentSecondDeriv_shift hc.ne' b x)
        (fun b ↦ (hasDerivAt_kinkComponentThirdDeriv_shift hc.ne' b x).neg)
        (fun b hb ↦ by
          rw [abs_neg, abs_neg]
          calc |kinkComponentFourthDeriv c b x|
              ≤ (12 / c ^ 4) * Real.exp (b / c) * Real.exp (-(1 / c) * x) :=
                abs_kinkComponentFourthDeriv_le hc b x
            _ ≤ (12 / c ^ 4) * M * Real.exp (-(1 / c) * x) := by
                have := hM_le b hb; gcongr)
        hs
      calc |kinkComponentSecondDeriv c (b₀ + s) x - kinkComponentSecondDeriv c b₀ x -
              s * (-kinkComponentThirdDeriv c b₀ x)|
          ≤ (12 / c ^ 4) * M * Real.exp (-(1 / c) * x) * s ^ 2 := hrem
        _ = ((12 / c ^ 4) * M * s ^ 2) * Real.exp (-(1 / c) * x) := by ring
    have hn1 := norm_lp_sq_le_of_ae_le_exp (halfLineH2ValueL (Δ s))
      (by positivity) (by positivity) hval_ae
    have hn2 := norm_lp_sq_le_of_ae_le_exp (halfLineH2DerivL (Δ s))
      (by positivity) (by positivity) hder_ae
    have hn3 := norm_lp_sq_le_of_ae_le_exp (halfLineH2SecondDerivL (Δ s))
      (by positivity) (by positivity) hsec_ae
    have hsq : ‖Δ s‖ ^ 2 ≤ (Real.sqrt Ctot * s ^ 2) ^ 2 := by
      rw [TauCeti.Wkp.norm_sq_halfLineH2_eq, mul_pow, Real.sq_sqrt hCtot_nonneg]
      calc ‖halfLineH2ValueL (Δ s)‖ ^ 2 + ‖halfLineH2DerivL (Δ s)‖ ^ 2 +
            ‖halfLineH2SecondDerivL (Δ s)‖ ^ 2
          ≤ ((4 / c ^ 2) * M * s ^ 2) ^ 2 * I0 +
              ((4 / c ^ 3) * M * s ^ 2) ^ 2 * I0 +
              ((12 / c ^ 4) * M * s ^ 2) ^ 2 * I0 := add_le_add (add_le_add hn1 hn2) hn3
        _ = Ctot * (s ^ 2) ^ 2 := by dsimp only [Ctot]; ring
    simpa only [sq_abs] using (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have htend : Tendsto (fun s : ℝ ↦ Real.sqrt Ctot * |s|) (𝓝[≠] 0) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ ↦ Real.sqrt Ctot * |s|) (𝓝 0) (𝓝 (Real.sqrt Ctot * |0|)) :=
      (continuous_const.mul continuous_abs).tendsto 0
    rw [abs_zero, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero_norm' ?_ htend
  have hmem : Icc (-1 : ℝ) 1 ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [hmem, self_mem_nhdsWithin] with s hs hs0
  have hslope : s⁻¹ • (kinkComponentH2 hc (b₀ + s) - kinkComponentH2 hc b₀) -
      (-kinkComponentDerivH2 hc b₀) = s⁻¹ • Δ s := by
    simp only [Δ, smul_sub, smul_smul, inv_mul_cancel₀ hs0, one_smul]
  rw [hslope]
  simp only [norm_smul, Real.norm_eq_abs, abs_inv]
  rw [abs_of_nonneg (by positivity)]
  have hs_pos : 0 < |s| := abs_pos.mpr hs0
  calc |s|⁻¹ * ‖Δ s‖ ≤ |s|⁻¹ * (Real.sqrt Ctot * |s| ^ 2) :=
        mul_le_mul_of_nonneg_left (hΔ_norm s hs) (inv_nonneg.mpr hs_pos.le)
    _ = Real.sqrt Ctot * |s| := by
        rw [sq]; field_simp [hs_pos.ne']

private lemma continuous_kinkComponentDerivH2 {c : ℝ} (hc : 0 < c) :
    Continuous (kinkComponentDerivH2 hc) := by
  rw [continuous_iff_continuousAt]
  intro b₀
  rw [Metric.continuousAt_iff]
  set M := Real.exp ((b₀ + 1) / c)
  have hM_pos : 0 < M := Real.exp_pos _
  have hM_le : ∀ b ∈ Icc (b₀ - 1) (b₀ + 1), Real.exp (b / c) ≤ M := fun b hb ↦
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hb.2 hc.le)
  set I0 : ℝ := ∫ x in Ioi (0 : ℝ), Real.exp (-(2 * (1 / c)) * x)
  have hI0_nonneg : 0 ≤ I0 := integral_nonneg fun _ ↦ Real.exp_nonneg _
  set Ctot : ℝ := (((4 / c ^ 2) * M) ^ 2 + ((4 / c ^ 3) * M) ^ 2 + ((12 / c ^ 4) * M) ^ 2) * I0
  have hCtot_nonneg : 0 ≤ Ctot := by positivity
  let K : ℝ := Real.sqrt Ctot + 1
  have hK_pos : 0 < K := by positivity
  intro ε hε
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK_pos), fun {b} hb ↦ ?_⟩
  rw [Real.dist_eq] at hb
  have hb_lt1 : |b - b₀| < 1 := lt_of_lt_of_le hb (min_le_left _ _)
  have hb_lt2 : |b - b₀| < ε / K := lt_of_lt_of_le hb (min_le_right _ _)
  set s := b - b₀
  have hs : s ∈ Icc (-1 : ℝ) 1 := abs_le.mp hb_lt1.le
  have hbs : b₀ + s = b := add_sub_cancel b₀ b
  let D : HalfLineH2 := kinkComponentDerivH2 hc (b₀ + s) - kinkComponentDerivH2 hc b₀
  have hval_ae : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      |(halfLineH2ValueL D : ℝ → ℝ) x| ≤
        ((4 / c ^ 2) * M * |s|) * Real.exp (-(1 / c) * x) := by
    have hae1 : (halfLineH2ValueL D : ℝ → ℝ) =ᵐ[volume.restrict (Ioi 0)] halfLineH2Val D := by
      rw [TauCeti.Wkp.halfLineH2ValueL_apply]
      exact W1p.value_ae_eq_halfLineEval (TauCeti.Wkp.halfLineH2ToH1L D)
    filter_upwards [hae1, ae_restrict_mem measurableSet_Ioi] with x hx hx0
    have hx_nn : 0 ≤ x := (mem_Ioi.mp hx0).le
    rw [hx]
    have hpt : halfLineH2Val D x =
        kinkComponentDeriv c (b₀ + s) x - kinkComponentDeriv c b₀ x := by
      dsimp only [D]
      rw [TauCeti.Wkp.halfLineH2Val_sub, halfLineH2Val_kinkComponentDerivH2 _ _ hx_nn,
        halfLineH2Val_kinkComponentDerivH2 _ _ hx_nn]
    rw [hpt]
    have hmvt := abs_sub_le_of_mvt_Icc
      (K := (4 / c ^ 2) * M * Real.exp (-(1 / c) * x)) (by positivity)
      (fun t ↦ hasDerivAt_kinkComponentDeriv_shift hc.ne' t x)
      (fun t ht ↦ by
        rw [abs_neg]
        calc |kinkComponentSecondDeriv c t x|
            ≤ (4 / c ^ 2) * Real.exp (t / c) * Real.exp (-(1 / c) * x) :=
              abs_kinkComponentSecondDeriv_le hc t x
          _ ≤ (4 / c ^ 2) * M * Real.exp (-(1 / c) * x) := by
              have := hM_le t ht; gcongr)
      hs
    calc |kinkComponentDeriv c (b₀ + s) x - kinkComponentDeriv c b₀ x|
        ≤ (4 / c ^ 2) * M * Real.exp (-(1 / c) * x) * |s| := hmvt
      _ = ((4 / c ^ 2) * M * |s|) * Real.exp (-(1 / c) * x) := by ring
  have hder_ae : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      |(halfLineH2DerivL D : ℝ → ℝ) x| ≤
        ((4 / c ^ 3) * M * |s|) * Real.exp (-(1 / c) * x) := by
    filter_upwards [TauCeti.Wkp.gradient_ae_eq_halfLineH2Deriv D,
      ae_restrict_mem measurableSet_Ioi] with x hx hx0
    have hx_nn : 0 ≤ x := (mem_Ioi.mp hx0).le
    rw [hx]
    have hpt : halfLineH2Deriv D x =
        kinkComponentSecondDeriv c (b₀ + s) x - kinkComponentSecondDeriv c b₀ x := by
      dsimp only [D]
      rw [TauCeti.Wkp.halfLineH2Deriv_sub, halfLineH2Deriv_kinkComponentDerivH2 _ _ hx_nn,
        halfLineH2Deriv_kinkComponentDerivH2 _ _ hx_nn]
    rw [hpt]
    have hmvt := abs_sub_le_of_mvt_Icc
      (K := (4 / c ^ 3) * M * Real.exp (-(1 / c) * x)) (by positivity)
      (fun t ↦ hasDerivAt_kinkComponentSecondDeriv_shift hc.ne' t x)
      (fun t ht ↦ by
        rw [abs_neg]
        calc |kinkComponentThirdDeriv c t x|
            ≤ (4 / c ^ 3) * Real.exp (t / c) * Real.exp (-(1 / c) * x) :=
              abs_kinkComponentThirdDeriv_le hc t x
          _ ≤ (4 / c ^ 3) * M * Real.exp (-(1 / c) * x) := by
              have := hM_le t ht; gcongr)
      hs
    calc |kinkComponentSecondDeriv c (b₀ + s) x - kinkComponentSecondDeriv c b₀ x|
        ≤ (4 / c ^ 3) * M * Real.exp (-(1 / c) * x) * |s| := hmvt
      _ = ((4 / c ^ 3) * M * |s|) * Real.exp (-(1 / c) * x) := by ring
  have hsec_ae : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
      |(halfLineH2SecondDerivL D : ℝ → ℝ) x| ≤
        ((12 / c ^ 4) * M * |s|) * Real.exp (-(1 / c) * x) := by
    have hlin : halfLineH2SecondDerivL D =
        halfLineH2SecondDerivL (kinkComponentDerivH2 hc (b₀ + s)) -
          halfLineH2SecondDerivL (kinkComponentDerivH2 hc b₀) :=
      map_sub _ _ _
    have hcoe := Lp.coeFn_sub
      (halfLineH2SecondDerivL (kinkComponentDerivH2 hc (b₀ + s)))
      (halfLineH2SecondDerivL (kinkComponentDerivH2 hc b₀))
    filter_upwards [hcoe,
      halfLineH2SecondDeriv_kinkComponentDerivH2_ae hc (b₀ + s),
      halfLineH2SecondDeriv_kinkComponentDerivH2_ae hc b₀] with x hc1 hs1 hs2
    have hpt : (halfLineH2SecondDerivL D : ℝ → ℝ) x =
        kinkComponentThirdDeriv c (b₀ + s) x - kinkComponentThirdDeriv c b₀ x := by
      rw [hlin, hc1, Pi.sub_apply]
      change halfLineH2SecondDeriv (kinkComponentDerivH2 hc (b₀ + s)) x -
        halfLineH2SecondDeriv (kinkComponentDerivH2 hc b₀) x = _
      rw [hs1, hs2]
      rfl
    rw [hpt]
    have hmvt := abs_sub_le_of_mvt_Icc
      (K := (12 / c ^ 4) * M * Real.exp (-(1 / c) * x)) (by positivity)
      (fun t ↦ hasDerivAt_kinkComponentThirdDeriv_shift hc.ne' t x)
      (fun t ht ↦ by
        rw [abs_neg]
        calc |kinkComponentFourthDeriv c t x|
            ≤ (12 / c ^ 4) * Real.exp (t / c) * Real.exp (-(1 / c) * x) :=
              abs_kinkComponentFourthDeriv_le hc t x
          _ ≤ (12 / c ^ 4) * M * Real.exp (-(1 / c) * x) := by
              have := hM_le t ht; gcongr)
      hs
    calc |kinkComponentThirdDeriv c (b₀ + s) x - kinkComponentThirdDeriv c b₀ x|
        ≤ (12 / c ^ 4) * M * Real.exp (-(1 / c) * x) * |s| := hmvt
      _ = ((12 / c ^ 4) * M * |s|) * Real.exp (-(1 / c) * x) := by ring
  have hn1 := norm_lp_sq_le_of_ae_le_exp (halfLineH2ValueL D)
    (by positivity) (by positivity) hval_ae
  have hn2 := norm_lp_sq_le_of_ae_le_exp (halfLineH2DerivL D)
    (by positivity) (by positivity) hder_ae
  have hn3 := norm_lp_sq_le_of_ae_le_exp (halfLineH2SecondDerivL D)
    (by positivity) (by positivity) hsec_ae
  have hsq : ‖D‖ ^ 2 ≤ (Real.sqrt Ctot * |s|) ^ 2 := by
    rw [TauCeti.Wkp.norm_sq_halfLineH2_eq, mul_pow, Real.sq_sqrt hCtot_nonneg, sq_abs]
    calc ‖halfLineH2ValueL D‖ ^ 2 + ‖halfLineH2DerivL D‖ ^ 2 +
          ‖halfLineH2SecondDerivL D‖ ^ 2
        ≤ ((4 / c ^ 2) * M * |s|) ^ 2 * I0 +
            ((4 / c ^ 3) * M * |s|) ^ 2 * I0 +
            ((12 / c ^ 4) * M * |s|) ^ 2 * I0 := add_le_add (add_le_add hn1 hn2) hn3
      _ = Ctot * s ^ 2 := by dsimp only [Ctot]; simp only [mul_pow, sq_abs]; ring
  have hD_le : ‖D‖ ≤ Real.sqrt Ctot * |s| :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  rw [dist_eq_norm, ← hbs]
  calc ‖D‖ ≤ Real.sqrt Ctot * |s| := hD_le
    _ ≤ K * |s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg s)
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hb_lt2 hK_pos
    _ = ε := mul_div_cancel₀ ε hK_pos.ne'

/-- The shift-parameterized kink profile `b ↦ φ(· - b) ∈ H²(0, ∞)` is `C¹` with derivative
`-kinkComponentDerivH2 hc b`. -/
theorem contDiff_kinkComponentH2 {c : ℝ} (hc : 0 < c) : ContDiff ℝ 1 (kinkComponentH2 hc) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun b ↦ (hasDerivAt_kinkComponentH2 hc b).differentiableAt, ?_⟩
  have hderiv : deriv (kinkComponentH2 hc) = fun b ↦ -kinkComponentDerivH2 hc b := by
    ext b; exact (hasDerivAt_kinkComponentH2 hc b).deriv
  rw [hderiv]
  exact (continuous_kinkComponentDerivH2 hc).neg

/-- The tricrystal kink soliton family `λ ↦ Π_λ ∈ H²(Y)` is `C¹` on `(-∞, -∑ c_j)`. -/
theorem contDiffOn_tricrystalKinkH2 {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) :
    ContDiffOn ℝ 1 (tricrystalKinkH2 hc) (Iio (-(∑ j : Fin 3, c j))) := by
  intro lam hlam
  have hcomp : ContDiffAt ℝ 1
      (fun l (j : Fin 3) ↦ kinkComponentH2 (hc j) (kinkShiftB c l j)) lam :=
    contDiffAt_pi.mpr fun j ↦
      (contDiff_kinkComponentH2 (hc j)).contDiffAt.comp lam
        (analyticAt_kinkShiftB hc hlam j).contDiffAt
  have hlp : ContDiffAt ℝ 1
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ HalfLineH2)).symm ∘
        fun l (j : Fin 3) ↦ kinkComponentH2 (hc j) (kinkShiftB c l j)) lam :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ HalfLineH2)).symm.contDiff.contDiffAt.comp
      lam hcomp
  exact hlp.contDiffWithinAt

/-- Each tricrystal kink profile `Π_λ` belongs to `D(T_λ)` and solves the stationary sine-Gordon
ODE `u_j'' = sin(u_j) / c_j²` almost everywhere on `(0, ∞)`. -/
theorem tricrystalKinkH2_eq_stationary_ode {c : Fin 3 → ℝ} (hc : ∀ j, 0 < c j) {lam : ℝ}
    (hlam : lam < -(∑ j : Fin 3, c j)) (j : Fin 3) :
    tricrystalH2ToL2CLM (tricrystalKinkH2 hc lam) ∈ tricrystalDeltaPrimeDom c lam ∧
      halfLineH2SecondDeriv (tricrystalKinkH2 hc lam j) =ᵐ[volume.restrict (Ioi 0)]
        fun x ↦ Real.sin (halfLineH2Val (tricrystalKinkH2 hc lam j) x) / c j ^ 2 := by
  refine ⟨tricrystalKinkH2_mem_deltaPrimeDom hc hlam, ?_⟩
  rw [tricrystalKinkH2_apply]
  filter_upwards [halfLineH2SecondDeriv_kinkComponentH2_ae (hc j) (kinkShiftB c lam j),
    ae_restrict_mem measurableSet_Ioi] with x hx hx0
  have hx_nn : 0 ≤ x := (mem_Ioi.mp hx0).le
  rw [hx, kinkComponentSecondDeriv, halfLineH2Val_kinkComponentH2 (hc j) (kinkShiftB c lam j) hx_nn]

/-- Unconditional non-degenerate witness showing that the tricrystal kink soliton family
is non-trivial and lies in `D(T_λ)` for `c = (1, 2, 3)` and `λ = -7`. -/
theorem tricrystalKinkProfile_nonempty_witness :
    ∃ (c : Fin 3 → ℝ) (lam : ℝ) (hc : ∀ j, 0 < c j),
      lam < -(∑ j : Fin 3, c j) ∧
        tricrystalKinkH2 hc lam ≠ 0 ∧
        tricrystalH2ToL2CLM (tricrystalKinkH2 hc lam) ∈ tricrystalDeltaPrimeDom c lam := by
  refine ⟨![1, 2, 3], -7, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> norm_num
  · simp [Fin.sum_univ_three]
    norm_num
  · intro h0
    have hc : ∀ j, 0 < (![1, 2, 3] : Fin 3 → ℝ) j := fun j ↦ by fin_cases j <;> norm_num
    have hval0 : halfLineH2Val (tricrystalKinkH2 hc (-7) 0) 0 = 0 := by
      rw [h0, PiLp.zero_apply, TauCeti.Wkp.halfLineH2Val_zero]
    have hpos : 0 < halfLineH2Val (tricrystalKinkH2 hc (-7) 0) 0 := by
      rw [tricrystalKinkH2_apply, halfLineH2Val_kinkComponentH2 (hc 0) _ le_rfl]
      exact kinkComponent_pos _ _ _
    linarith
  · have hc : ∀ j, 0 < (![1, 2, 3] : Fin 3 → ℝ) j := fun j ↦ by fin_cases j <;> norm_num
    have hlam : (-7 : ℝ) < -(∑ j : Fin 3, (![1, 2, 3] : Fin 3 → ℝ) j) := by
      simp [Fin.sum_univ_three]
      norm_num
    exact tricrystalKinkH2_mem_deltaPrimeDom hc hlam

end Papers.arxiv_2104_09911

end
