module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumon Koga, Miroslav Krstic, "State
   Estimation of the Stefan PDE: A Tutorial on Design and Applications to Polar Ice and
   Batteries", arXiv:2111.11617 (v1), https://arxiv.org/abs/2111.11617. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Backstepping.BesselKernel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2111_11617.BatteryNegativeObserver
public import Papers.arxiv_2111_11617.BatteryObserverStability
public import Papers.arxiv_2111_11617.BatteryPositiveObserverModel
public import Papers.arxiv_2111_11617.BatteryPositiveTarget
public import Papers.arxiv_2111_11617.BatterySPMModel
public import Papers.arxiv_2111_11617.SeaIceObserverStability
public import Papers.arxiv_2111_11617.SeaIcePlantAndKernels
public import Papers.arxiv_2111_11617.SeaIceTargetSystem
public import Papers.arxiv_2111_11617.StefanObserverModel
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.PDE.Backstepping.EnergyEstimates
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact

/-!
# Formalization Notes and Counterexamples (`arXiv:2111.11617v1`)

Formalizes standard-Lean-axiom disproofs, counterexamples, and non-vacuity witnesses for the
eight verified source discrepancies in Koga and Krstic (`arXiv:2111.11617v1`).

## Main declarations

* `Papers.arxiv_2111_11617.stefanObserverGainP1Prose_ne_exact`: counterexample to the prose
  repeat of `p₁` (`root.tex:438`).
* `Papers.arxiv_2111_11617.printed_agmon_l2_counterexample`: counterexample to the printed
  `L²` Agmon inequality `w(0,t)² ≤ 4 s_r ‖w‖²` (`root.tex:525`).
* `Papers.arxiv_2111_11617.seaIceGainP4_lt_exact`,
  `Papers.arxiv_2111_11617.seaIceGainP4_fails_p4cond`: literal `p₄` gain discrepancy
  (`root.tex:849` vs `961`).
* `Papers.arxiv_2111_11617.seaIcePerturbationFLit_fails_fcond`: failure of the literal
  printed perturbation `f` to satisfy `\eqref{Ch7:fcond}` (`root.tex:987` vs `965`).
* `Papers.arxiv_2111_11617.seaIceLyapunovLit_fails_V1dot`: explicit closed-form eigenmode
  disproving `\eqref{Ch7:V1dot}` for `seaIceLyapunovLit` when `Dᵢ ≠ 1` (`root.tex:999` vs
  `1003`).
* `Papers.arxiv_2111_11617.not_hasDerivAt_besselI_one_eq_besselI_two_div`: disproof of
  `d I₁(z)/dz = I₂(z)/z` at `z = 1` (`root.tex:1494`).
* `Papers.arxiv_2111_11617.batteryGainPLit_fails_Pcond`,
  `Papers.arxiv_2111_11617.batteryGainQLit_fails_Qcond`: failure of literal printed battery
  gains `\eqref{Ch8:Pgain}`–`\eqref{Ch8:Qgain}` (`root.tex:1352-1357` vs `1478-1479 & 1487`).
* `Papers.arxiv_2111_11617.neg_volAvg_discrepancy_persists_of_mass_conservation`,
  `Papers.arxiv_2111_11617.neg_volAvg_discrepancy_persists_of_coupled_observer`,
  `Papers.arxiv_2111_11617.exists_nontrivial_neg_volAvg_discrepancy_witness`: persistence of
  nonzero negative-electrode volumetric-average error when `n̂_Li(0) ≠ n_Li(0)` (`root.tex:1570`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology PDE.Backstepping

namespace Papers.arxiv_2111_11617

/-! ### 1. Stefan Observer Gain Prose Discrepancy (`root.tex:438`) -/

/-- `root.tex:438`: the prose repeat `stefanObserverGainP1Prose` has the wrong sign factor
`(x - s)` and wrong denominator power `z` instead of `z ^ 2`, making it strictly negative at
`(1, 1, 1, 2)` whereas `stefanObserverGainP1` is strictly positive. -/
theorem stefanObserverGainP1Prose_ne_exact :
    stefanObserverGainP1Prose 1 1 1 2 ≠ stefanObserverGainP1 1 1 1 2 := by
  have harg : (0 : ℝ) < 2 ^ 2 - (1 - 2) ^ 2 := by norm_num
  have hz : (0 : ℝ) < Real.sqrt ((1 / 1) * (2 ^ 2 - (1 - 2) ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos (div_pos one_pos one_pos) harg)
  have hI2 : 0 < Real.besselI 2 (Real.sqrt ((1 / 1) * (2 ^ 2 - (1 - 2) ^ 2))) :=
    Real.besselI_pos (by norm_num) hz
  have hprose : stefanObserverGainP1Prose 1 1 1 2 < 0 := by
    rw [stefanObserverGainP1Prose_def]
    have hcoeff : (1 ^ 2 / 1 : ℝ) * 2 * (1 - 2) < 0 := by norm_num
    exact mul_neg_of_neg_of_pos hcoeff (div_pos hI2 hz)
  have hexact : 0 < stefanObserverGainP1 1 1 1 2 := by
    rw [stefanObserverGainP1_eq_besselI one_pos one_pos harg]
    have hcoeff : (0 : ℝ) < 1 * 2 * (2 - 1) := by norm_num
    exact mul_pos hcoeff (div_pos hI2 harg)
  exact (hprose.trans hexact).ne

/-! ### 2. Printed `L²` Agmon Inequality Counterexample (`root.tex:525`) -/

/-- `root.tex:525`: counterexample to the printed `L²` inequality `w(0,t)² ≤ 4 s_r ‖w‖²` on
`[0, 1]` with `s = s_r = 1` and `w(x) = (1 - x)²`: `w(0)² = 1 > 4/5 = 4 * 1 * ∫₀¹ w(x)² dx`,
while `w(0)² = 1 ≤ 4/3 = 1 * ∫₀¹ w'(x)² dx` holds by `agmon_left_end_of_right_zero`. -/
theorem printed_agmon_l2_counterexample :
    let w : ℝ → ℝ := fun x ↦ (1 - x) ^ 2
    let wx : ℝ → ℝ := fun x ↦ -2 * (1 - x)
    ContinuousOn w (Set.Icc 0 1) ∧ ContinuousOn wx (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt w (wx x) x) ∧ w 1 = 0 ∧
      ∫ x in (0 : ℝ)..1, w x ^ 2 = 1 / 5 ∧
      ∫ x in (0 : ℝ)..1, wx x ^ 2 = 4 / 3 ∧
      4 * (1 : ℝ) * (∫ x in (0 : ℝ)..1, w x ^ 2) < w 0 ^ 2 ∧
      w 0 ^ 2 ≤ (1 : ℝ) * ∫ x in (0 : ℝ)..1, wx x ^ 2 := by
  intro w wx
  have hw_cont : ContinuousOn w (Set.Icc 0 1) :=
    ((continuous_const.sub continuous_id).pow 2).continuousOn
  have hwx_cont : ContinuousOn wx (Set.Icc 0 1) :=
    (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
  have hd : ∀ x : ℝ, HasDerivAt w (wx x) x := fun x ↦ by
    have h1 : HasDerivAt (fun ξ : ℝ ↦ 1 - ξ) (-1) x := by
      simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
    exact (h1.pow 2).congr_deriv (by dsimp only [wx]; ring)
  have hw1 : w 1 = 0 := by simp [w]
  have hint_w : ∫ x in (0 : ℝ)..1, w x ^ 2 = 1 / 5 := by
    have hF : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun ξ : ℝ ↦ -(1 - ξ) ^ 5 / 5) (w x ^ 2) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun ξ : ℝ ↦ 1 - ξ) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
      exact ((h1.pow 5).neg.div_const 5).congr_deriv (by dsimp only [w]; ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((hw_cont.pow 2).intervalIntegrable_of_Icc zero_le_one)
    linarith [show (-(1 - (1 : ℝ)) ^ 5 / 5) - (-(1 - (0 : ℝ)) ^ 5 / 5) = 1 / 5 by norm_num]
  have hint_wx : ∫ x in (0 : ℝ)..1, wx x ^ 2 = 4 / 3 := by
    have hG : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun ξ : ℝ ↦ -(4 / 3 : ℝ) * (1 - ξ) ^ 3) (wx x ^ 2) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun ξ : ℝ ↦ 1 - ξ) (-1) x := by
        simpa using (hasDerivAt_id' x).const_sub (1 : ℝ)
      exact ((h1.pow 3).const_mul (-(4 / 3 : ℝ))).congr_deriv (by dsimp only [wx]; ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      ((hwx_cont.pow 2).intervalIntegrable_of_Icc zero_le_one)
    linarith [show -(4 / 3 : ℝ) * (1 - 1) ^ 3 - (-(4 / 3 : ℝ) * (1 - 0) ^ 3) = 4 / 3 by
      norm_num]
  have hag := agmon_left_end_of_right_zero (a := 0) (b := 1) zero_le_one hw_cont hwx_cont
    (fun x _ ↦ hd x) hw1
  rw [sub_zero] at hag
  exact ⟨hw_cont, hwx_cont, fun x _ ↦ hd x, hw1, hint_w, hint_wx,
    by rw [hint_w]; norm_num [w], hag⟩

/-! ### 3. Sea-Ice Scalar Gain `p₄` Discrepancy (`root.tex:849` vs `961`) -/

/-- `root.tex:849` vs `961`: for positive `Dᵢ`, `λ`, and `H(t)`, the literal printed scalar
observer gain `seaIceGainP4` is strictly smaller than `seaIceGainP4Exact`. -/
theorem seaIceGainP4_lt_exact {Di β lam c ε Ht : ℝ}
    (hDi : 0 < Di) (hlam : 0 < lam) (hHt : 0 < Ht) :
    seaIceGainP4 Di β lam c ε Ht < seaIceGainP4Exact Di β lam c ε Ht := by
  have hres := seaIceGainP4_sub_exact Di β lam c ε Ht
  have hneg : -(lam ^ 2 * Ht ^ 2) / (16 * Di) < 0 :=
    div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  linarith

/-- `root.tex:849` vs `961`: the literal printed scalar observer gain `seaIceGainP4` fails
`\eqref{Ch7:p4cond}` whenever `0 < Dᵢ`, `β ≠ 0`, `0 < λ`, and `0 < H(t)`. -/
theorem seaIceGainP4_fails_p4cond {Di β lam c ε Ht : ℝ}
    (hDi : 0 < Di) (hβ : β ≠ 0) (hlam : 0 < lam) (hHt : 0 < Ht) :
    seaIceGainP4 Di β lam c ε Ht ≠
      c - β * (ε * seaIceKernelQ Di lam Ht Ht -
        deriv (fun ξ ↦ seaIceKernelPsi Di β lam ξ Ht) Ht) := by
  rw [← seaIceGainP4Exact_cond hDi.ne' hβ]
  exact (seaIceGainP4_lt_exact hDi hlam hHt).ne

/-! ### 4. Sea-Ice Perturbation `f` Sign Discrepancy (`root.tex:987` vs `965`) -/

/-- `root.tex:987` vs `965`: at `x = H(t)`, the literal printed perturbation
`seaIcePerturbationFLit` fails `\eqref{Ch7:fcond}` with exact strictly negative residual
`-(λ H(t) / Dᵢ) (λ H(t) / (2 β) + ε)`. -/
theorem seaIcePerturbationFLit_fails_fcond {Di β lam ε Ht : ℝ}
    (hDi : 0 < Di) (hβ : 0 < β) (hlam : 0 < lam) (hε : 0 < ε) (hHt : 0 < Ht) :
    seaIcePerturbationFLit Di β lam ε Ht Ht + ε * seaIceKernelQ Di lam Ht Ht +
      deriv (fun h ↦ seaIceKernelPsi Di β lam Ht h) Ht =
      -(lam * Ht / Di) * (lam * Ht / (2 * β) + ε) ∧
    seaIcePerturbationFLit Di β lam ε Ht Ht + ε * seaIceKernelQ Di lam Ht Ht +
      deriv (fun h ↦ seaIceKernelPsi Di β lam Ht h) Ht < 0 ∧
    seaIcePerturbationFLit Di β lam ε Ht Ht + ε * seaIceKernelQ Di lam Ht Ht +
      deriv (fun h ↦ seaIceKernelPsi Di β lam Ht h) Ht ≠
      ∫ y in Ht..Ht, seaIceKernelQ Di lam Ht y * seaIcePerturbationFLit Di β lam ε y Ht := by
  have hcond := seaIcePerturbationF_cond (Di := Di) (β := β) (lam := lam) (ε := ε)
    (x := Ht) (Ht := Ht) hDi.ne' hβ.ne' Set.right_mem_uIcc
  rw [intervalIntegral.integral_same] at hcond
  have hdiff : seaIcePerturbationFLit Di β lam ε Ht Ht -
      seaIcePerturbationF Di β lam ε Ht Ht =
      2 * seaIceKernelR Di lam Ht Ht * seaIceGainP3 β lam ε Ht := by
    rw [seaIcePerturbationFLit_def, seaIcePerturbationF_def]; ring
  have hval : 2 * seaIceKernelR Di lam Ht Ht * seaIceGainP3 β lam ε Ht =
      -(lam * Ht / Di) * (lam * Ht / (2 * β) + ε) := by
    rw [seaIceKernelR_diag, seaIceGainP3_def]
    field_simp [hDi.ne', hβ.ne']; ring
  have hres : seaIcePerturbationFLit Di β lam ε Ht Ht + ε * seaIceKernelQ Di lam Ht Ht +
      deriv (fun h ↦ seaIceKernelPsi Di β lam Ht h) Ht =
      -(lam * Ht / Di) * (lam * Ht / (2 * β) + ε) := by linarith
  have hneg : -(lam * Ht / Di) * (lam * Ht / (2 * β) + ε) < 0 :=
    mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  refine ⟨hres, hres.symm ▸ hneg, ?_⟩
  rw [intervalIntegral.integral_same, hres]
  exact hneg.ne

/-! ### 5. Sea-Ice Printed Lyapunov Functional Discrepancy (`root.tex:999` vs `1003`) -/

private lemma ibp_twice_const {a b : ℝ} (hab : a ≤ b) {k k' k'' u u' u'' : ℝ → ℝ}
    (hk : Continuous k) (hk' : Continuous k') (hk'' : Continuous k'')
    (hu : Continuous u) (hu' : Continuous u') (hu'' : Continuous u'')
    (hdk : ∀ y, HasDerivAt k (k' y) y) (hdk' : ∀ y, HasDerivAt k' (k'' y) y)
    (hdu : ∀ y, HasDerivAt u (u' y) y) (hdu' : ∀ y, HasDerivAt u' (u'' y) y) :
    ∫ y in a..b, k y * u'' y =
      (k b * u' b - k a * u' a) - (k' b * u b - k' a * u a) + ∫ y in a..b, k'' y * u y := by
  have hi (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
      IntervalIntegrable (fun y ↦ f y * g y) volume a b :=
    (hf.mul hg).intervalIntegrable a b
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hk.mul hu').continuousOn (fun y _ ↦ (hdk y).mul (hdu' y))
    ((hi k' u' hk' hu').add (hi k u'' hk hu''))
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (hk'.mul hu).continuousOn (fun y _ ↦ (hdk' y).mul (hdu y))
    ((hi k'' u hk'' hu).add (hi k' u' hk' hu'))
  rw [intervalIntegral.integral_add (hi k' u' hk' hu') (hi k u'' hk hu'')] at h1
  rw [intervalIntegral.integral_add (hi k'' u hk'' hu) (hi k' u' hk' hu')] at h2
  simp only [Pi.mul_apply] at h1 h2; linarith

private lemma seaIce_eigenmode_error_system :
    let H : ℝ → ℝ := fun _ ↦ 1
    let k : ℝ := 3 * Real.pi / 4
    let μ : ℝ := 2 * k ^ 2 + 1
    let c : ℝ := 2 * k ^ 2 + 1 + k
    let w : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-μ * t) * (Real.sin (k * x) / Real.sin k)
    let wx : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-μ * t) * (k * Real.cos (k * x) / Real.sin k)
    let Htilde : ℝ → ℝ := fun t ↦ Real.exp (-μ * t)
    let Ttilde : ℝ → ℝ → ℝ := seaIceErrorFromTarget 2 1 1 H w Htilde
    0 < c ∧ IsBoundedIceThickness 2 H ∧ IsBoundedIceVelocity 1 H ∧
      ∃ Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ,
        IsSeaIceErrorSystem 2 1 1 c 1 (fun _ ↦ seaIceGainP4Exact 2 1 1 c 1 1)
          H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde ∧
        (∀ t, ∀ x ∈ Set.Icc (0 : ℝ) 1, seaIceTargetW 2 1 1 H Ttilde Htilde x t = w x t) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, seaIceTargetWx 2 1 1 H Ttilde Ttilde_x Htilde x 1 = wx x 1) := by
  intro H k μ c w wx Htilde Ttilde
  have hk_pos : 0 < k := by dsimp only [k]; positivity
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hH_bd : IsBoundedIceThickness 2 H :=
    isBoundedIceThickness_iff.mpr ⟨two_pos, fun _ _ ↦ ⟨one_pos, one_lt_two⟩⟩
  have hH_vel : IsBoundedIceVelocity 1 H :=
    isBoundedIceVelocity_iff.mpr ⟨one_pos, continuousOn_const,
      continuousOn_const.congr fun t _ ↦ by rw [deriv_const'],
      fun _ _ ↦ by rw [deriv_const', abs_zero]; exact ⟨differentiableAt_const 1, one_pos⟩⟩
  have hsin_val : Real.sin k = Real.sqrt 2 / 2 := by
    rw [show k = Real.pi - Real.pi / 4 by dsimp only [k]; ring,
      Real.sin_pi_sub, Real.sin_pi_div_four]
  have hcos_val : Real.cos k = -(Real.sqrt 2 / 2) := by
    rw [show k = Real.pi - Real.pi / 4 by dsimp only [k]; ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin_ne : Real.sin k ≠ 0 := by rw [hsin_val]; positivity
  let v : ℝ → ℝ := fun x ↦ Real.sin (k * x) / Real.sin k
  let v' : ℝ → ℝ := fun x ↦ k * Real.cos (k * x) / Real.sin k
  let v'' : ℝ → ℝ := fun x ↦ -(k ^ 2) * Real.sin (k * x) / Real.sin k
  have hv_c : Continuous v := by dsimp only [v]; fun_prop
  have hv'_c : Continuous v' := by dsimp only [v']; fun_prop
  have hv''_c : Continuous v'' := by dsimp only [v'']; fun_prop
  have hd_v : ∀ x, HasDerivAt v (v' x) x := fun x ↦
    (((Real.hasDerivAt_sin (k * x)).comp x ((hasDerivAt_id' x).const_mul k)).div_const
      (Real.sin k)).congr_deriv (by dsimp only [v']; ring)
  have hd_v' : ∀ x, HasDerivAt v' (v'' x) x := fun x ↦
    ((((Real.hasDerivAt_cos (k * x)).comp x ((hasDerivAt_id' x).const_mul k)).const_mul
      k).div_const (Real.sin k)).congr_deriv (by dsimp only [v'']; ring)
  have hv0 : v 0 = 0 := by simp [v]
  have hv1 : v 1 = 1 := by simp [v, div_self hsin_ne]
  have hv'1 : v' 1 = -k := by
    simp only [v', mul_one, mul_div_assoc, hcos_val, hsin_val]
    rw [neg_div, div_self (by positivity), mul_neg_one]
  let σ : ℝ := 1 / 2
  let q : ℝ → ℝ → ℝ := fun x y ↦ -goursatKernel σ x y
  let qx : ℝ → ℝ → ℝ := fun x y ↦ -goursatKernelDu σ x y
  let qxx : ℝ → ℝ → ℝ := fun x y ↦ -goursatKernelDuu σ x y
  let qy : ℝ → ℝ → ℝ := fun x y ↦ -goursatKernelDv σ x y
  let qyy : ℝ → ℝ → ℝ := fun x y ↦ -goursatKernelDvv σ x y
  let u₀ : ℝ → ℝ := fun x ↦ v x - (∫ y in x..1, q x y * v y) - 2 * q x 1
  let u₁ : ℝ → ℝ := fun x ↦ v' x + q x x * v x - (∫ y in x..1, qx x y * v y) - 2 * qx x 1
  let u₂ : ℝ → ℝ := fun x ↦ v'' x + q x x * v' x + (-(1 / 4 : ℝ) + qx x x) * v x -
    (∫ y in x..1, qxx x y * v y) - 2 * qxx x 1
  have hTtilde_eq : ∀ x t, Ttilde x t = Real.exp (-μ * t) * u₀ x := fun x t ↦ by
    have hint : ∫ y in x..1, seaIceKernelQ 2 1 x y * w y t =
        Real.exp (-μ * t) * ∫ y in x..1, q x y * v y := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      dsimp only [w, v, q, σ]; rw [seaIceKernelQ_def]; norm_num; ring
    dsimp only [Ttilde, H, Htilde, u₀]
    rw [seaIceErrorFromTarget_def, seaIceKernelPsi_def, seaIceKernelQ_def, hint]
    dsimp only [w, v, q, σ]; norm_num; ring
  let Ttilde_x : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-μ * t) * u₁ x
  let Ttilde_xx : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-μ * t) * u₂ x
  let Ttilde_t : ℝ → ℝ → ℝ := fun x t ↦ -μ * Real.exp (-μ * t) * u₀ x
  have hlow_c (K : ℝ → ℝ → ℝ) (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) :
      ContinuousOn (fun x ↦ ∫ y in x..1, K x y * v y) (Set.Icc 0 1) :=
    ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := (1 : ℝ))
      (μ := volume) (f := fun x y ↦ K x y * v y) (hK.mul (hv_c.comp continuous_snd))
      continuous_id).neg).continuousOn.congr fun x _ ↦
        intervalIntegral.integral_symm 1 x
  have hlow_d {K Kx : ℝ → ℝ → ℝ} (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2))
      (hKx : Continuous (fun p : ℝ × ℝ ↦ Kx p.1 p.2))
      (hd : ∀ ξ y, HasDerivAt (fun u ↦ K u y) (Kx ξ y) ξ) {x : ℝ} (hx : x < 1) :
      HasDerivAt (fun ξ ↦ ∫ y in ξ..1, K ξ y * v y)
        (-(K x x * v x) + ∫ y in x..1, Kx x y * v y) x :=
    hasDerivAt_integral_lower_self zero_lt_one hx
      ((hK.mul (hv_c.comp continuous_snd)).continuousOn.mono (Set.subset_univ _))
      ((hKx.mul (hv_c.comp continuous_snd)).continuousOn.mono (Set.subset_univ _))
      fun ξ y _ _ _ ↦ (hd ξ y).mul_const (v y)
  have hK_c (K : ℝ → ℝ → ℝ) (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) :
      ContinuousOn (fun x ↦ K x 1) (Set.Icc 0 1) :=
    (hK.comp (continuous_id.prodMk (continuous_const (y := (1 : ℝ))))).continuousOn
  have hdg (K : ℝ → ℝ → ℝ) (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) :
      ContinuousOn (fun x ↦ K x x) (Set.Icc 0 1) :=
    (hK.comp (continuous_id.prodMk continuous_id)).continuousOn
  have hu₀_c : ContinuousOn u₀ (Set.Icc 0 1) :=
    (hv_c.continuousOn.sub (hlow_c q (continuous_goursatKernel σ).neg)).sub
      (continuousOn_const.mul (hK_c q (continuous_goursatKernel σ).neg))
  have hu₁_c : ContinuousOn u₁ (Set.Icc 0 1) :=
    ((hv'_c.continuousOn.add ((hdg q (continuous_goursatKernel σ).neg).mul hv_c.continuousOn)).sub
      (hlow_c qx (continuous_goursatKernelDu σ).neg)).sub
      (continuousOn_const.mul (hK_c qx (continuous_goursatKernelDu σ).neg))
  have hu₂_c : ContinuousOn u₂ (Set.Icc 0 1) :=
    (((hv''_c.continuousOn.add ((hdg q (continuous_goursatKernel σ).neg).mul
      hv'_c.continuousOn)).add ((continuousOn_const.add
      (hdg qx (continuous_goursatKernelDu σ).neg)).mul hv_c.continuousOn)).sub
      (hlow_c qxx (continuous_goursatKernelDuu σ).neg)).sub
      (continuousOn_const.mul (hK_c qxx (continuous_goursatKernelDuu σ).neg))
  have hslice {u : ℝ → ℝ} (hu : ContinuousOn u (Set.Icc 0 1)) {P : ℝ → Prop} :
      ContinuousOn (fun p : ℝ × ℝ ↦ Real.exp (-μ * p.2) * u p.1)
        {p : ℝ × ℝ | P p.2 ∧ 0 ≤ p.1 ∧ p.1 ≤ 1} :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn).mul
      (hu.comp continuousOn_fst fun _ hp ↦ hp.2)
  have hd_u₀ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u₀ (u₁ x) x := fun x hx ↦
    (((hd_v x).sub (hlow_d (continuous_goursatKernel σ).neg (continuous_goursatKernelDu σ).neg
      (fun ξ y ↦ (hasDerivAt_goursatKernel_fst σ ξ y).fun_neg) hx.2)).sub
      ((hasDerivAt_goursatKernel_fst σ x 1).fun_neg.const_mul 2)).congr_deriv
      (by dsimp only [u₁, q, qx]; ring)
  have hd_u₁ : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u₁ (u₂ x) x := fun x hx ↦ by
    have hq_diag : HasDerivAt (fun ξ ↦ q ξ ξ) (-(1 / 4 : ℝ)) x := by
      refine (((hasDerivAt_id' x).const_mul (-(1 / 4 : ℝ))).congr_deriv
        (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [q, σ]; rw [goursatKernel_diag]; norm_num
    exact ((((hd_v' x).add (hq_diag.mul (hd_v x))).sub (hlow_d
      (continuous_goursatKernelDu σ).neg (continuous_goursatKernelDuu σ).neg
      (fun ξ y ↦ (hasDerivAt_goursatKernelDu_fst σ ξ y).fun_neg) hx.2)).sub
      ((hasDerivAt_goursatKernelDu_fst σ x 1).fun_neg.const_mul 2)).congr_deriv
      (by dsimp only [u₂, q, qx, qxx]; ring)
  have hpde_x : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      -μ * u₀ x = 2 * u₂ x - seaIceGainP1 2 1 1 c 1 x 1 := fun x hx ↦ by
    have hiK {K : ℝ → ℝ → ℝ} (hK : Continuous (fun p : ℝ × ℝ ↦ K p.1 p.2)) {f : ℝ → ℝ}
        (hf : Continuous f) : IntervalIntegrable (fun y ↦ K x y * f y) volume x 1 :=
      ((hK.comp (continuous_const.prodMk continuous_id)).mul hf).intervalIntegrable x 1
    have hibp := ibp_twice_const hx.2.le
      ((continuous_goursatKernel σ).neg.comp (continuous_const.prodMk continuous_id))
      ((continuous_goursatKernelDv σ).neg.comp (continuous_const.prodMk continuous_id))
      ((continuous_goursatKernelDvv σ).neg.comp (continuous_const.prodMk continuous_id))
      hv_c hv'_c hv''_c (fun y ↦ (hasDerivAt_goursatKernel_snd σ x y).fun_neg)
      (fun y ↦ (hasDerivAt_goursatKernelDv_snd σ x y).fun_neg) hd_v hd_v'
    dsimp only [Function.comp_def, id_eq, Pi.neg_apply] at hibp
    have hv_ode : ∀ ξ : ℝ, 2 * v'' ξ - v ξ = -μ * v ξ := fun ξ ↦ by
      dsimp only [v, v'', μ]; ring
    have hv_int : 2 * ∫ y in x..1, q x y * v'' y =
        (1 - μ) * ∫ y in x..1, q x y * v y := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by linear_combination q x y * hv_ode y
    have hqyy_int : ∫ y in x..1, qyy x y * v y =
        (∫ y in x..1, qxx x y * v y) + σ * ∫ y in x..1, q x y * v y := by
      rw [show (fun y ↦ qyy x y * v y) = fun y ↦ qxx x y * v y + σ * (q x y * v y) from
          funext fun y ↦ by
            dsimp only [q, qxx, qyy]; linear_combination v y * goursatKernel_goursat_pde σ x y,
        intervalIntegral.integral_add (hiK (continuous_goursatKernelDuu σ).neg hv_c)
          ((hiK (continuous_goursatKernel σ).neg hv_c).const_mul _),
        intervalIntegral.integral_const_mul]
    have hp1 : seaIceGainP1 2 1 1 c 1 x 1 = -2 * (qy x 1 + 2 * qxx x 1) - 2 * c * q x 1 := by
      dsimp only [q, qy, qxx, σ]
      rw [seaIceGainP1_def, goursatKernel_def, goursatKernelDv_def, goursatKernelDuu_def]
      ring
    have hqy_x : qy x x = -(1 / 4 : ℝ) - qx x x := by
      dsimp only [qx, qy, σ]; have := goursatKernelDu_add_Dv_diag (1 / 2) x; linarith
    have h2_int : 2 * (∫ y in x..1, qxx x y * v y) =
        (1 - μ) * (∫ y in x..1, q x y * v y) - 2 * (q x 1 * v' 1 - q x x * v' x) +
          2 * (qy x 1 * 1 - qy x x * v x) - ∫ y in x..1, q x y * v y := by
      have hsub := congrArg (2 * ·) (show ∫ y in x..1, qxx x y * v y =
          (∫ y in x..1, q x y * v'' y) - (q x 1 * v' 1 - q x x * v' x) +
            (qy x 1 * 1 - qy x x * v x) - (1 / 2 : ℝ) * ∫ y in x..1, q x y * v y by
          dsimp only [σ] at hqyy_int
          rw [show qy x 1 * 1 = qy x 1 * v 1 by rw [hv1]]
          change ∫ y in x..1, q x y * v'' y = _ at hibp; linarith [hibp, hqyy_int])
      rw [mul_sub, mul_add, mul_sub, hv_int] at hsub
      linarith [hsub]
    rw [hv'1, hqy_x] at h2_int
    dsimp only [u₀, u₂]; rw [hp1]
    have hode_x := hv_ode x
    have hck : c = μ + k := by dsimp only [c, μ]
    linarith [h2_int, hode_x, hck]
  have hsys : IsSeaIceErrorSystem 2 1 1 c 1 (fun _ ↦ seaIceGainP4Exact 2 1 1 c 1 1)
      H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde :=
    { Ttilde_cont := (hslice (P := fun t ↦ 0 ≤ t) hu₀_c).congr fun p _ ↦ hTtilde_eq p.1 p.2
      Ttilde_x_cont := hslice (P := fun t ↦ 0 < t) hu₁_c
      Ttilde_xx_cont := hslice (P := fun t ↦ 0 < t) hu₂_c
      Ttilde_t_cont := ((continuousOn_const (c := -μ)).mul
        (hslice (P := fun t ↦ 0 < t) hu₀_c)).congr fun _ _ ↦ by
          dsimp only [Ttilde_t, Pi.mul_apply]; ring
      Htilde_cont := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      has_Ttilde_x := fun t _ x hx ↦
        ((hd_u₀ x hx).const_mul (Real.exp (-μ * t))).congr_of_eventuallyEq
          (Eventually.of_forall fun ξ ↦ hTtilde_eq ξ t)
      has_Ttilde_xx := fun t _ x hx ↦ (hd_u₁ x hx).const_mul (Real.exp (-μ * t))
      has_Ttilde_t := fun t _ x _ ↦
        (((hasDerivAt_id' t).const_mul (-μ)).exp.congr_deriv (by ring)).mul_const
          (u₀ x) |>.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ hTtilde_eq x τ)
      error_pde := fun t _ x hx ↦ by
        dsimp only [Ttilde_t, Ttilde_xx, Htilde]
        linear_combination Real.exp (-μ * t) * hpde_x x hx
      error_bc_top := fun t _ ↦ by rw [hTtilde_eq]; simp [u₀, hv0, q]
      error_bc_bottom := fun t _ ↦ by
        have hu₀1 : u₀ 1 = -seaIceGainP3 1 1 1 1 := by
          dsimp only [u₀, q, σ]
          rw [hv1, intervalIntegral.integral_same, goursatKernel_diag, seaIceGainP3_def]
          norm_num
        rw [show H t = 1 from rfl, hTtilde_eq, hu₀1]; dsimp only [Htilde]; ring
      error_ode := fun t _ ↦ by
        have htexp : HasDerivAt Htilde (-μ * Htilde t) t :=
          (((hasDerivAt_id' t).const_mul (-μ)).exp).congr_deriv (by ring)
        have hp4_eq : seaIceGainP4Exact 2 1 1 c 1 1 = c - 3 / 16 := by
          rw [seaIceGainP4Exact_def]; ring
        have hu1_eq : u₁ 1 = -k + 3 / 16 := by
          dsimp only [u₁, q, qx, σ]
          rw [hv1, hv'1, intervalIntegral.integral_same, goursatKernel_diag, goursatKernelDu_diag]
          ring
        refine htexp.congr_deriv ?_
        dsimp only [Ttilde_x, Htilde]
        rw [show H t = 1 from rfl, hp4_eq, hu1_eq]
        have hck : c = μ + k := by dsimp only [c, μ]
        linarith }
  have hwt_eq : ∀ t, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      seaIceTargetW 2 1 1 H Ttilde Htilde x t = w x t := fun t x hx ↦
    seaIceTarget_right_inv (Di := 2) (β := 1) (lam := 1) (H := H) (w := w) (Htilde := Htilde)
      ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id) |>.div_const _)).continuousOn)
      (by rwa [Set.uIcc_of_le zero_le_one])
  have htar := target_system_of_error_system (Di := 2) (β := 1) (by norm_num) one_pos
    hH_bd hH_vel hsys 1 one_pos
  have hwx_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      seaIceTargetWx 2 1 1 H Ttilde Ttilde_x Htilde x 1 = wx x 1 := by
    have hIoo : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        seaIceTargetWx 2 1 1 H Ttilde Ttilde_x Htilde x 1 = wx x 1 := fun x hx ↦ by
      have h1 : HasDerivAt (fun ξ ↦ w ξ 1) (wx x 1) x :=
        (hd_v x).const_mul (Real.exp (-μ * 1))
      have h2 : HasDerivAt (fun ξ ↦ w ξ 1)
          (seaIceTargetWx 2 1 1 H Ttilde Ttilde_x Htilde x 1) x :=
        (htar.1 x hx).congr_of_eventuallyEq (by
          filter_upwards [Ioo_mem_nhds hx.1 hx.2] with ξ hξ
          exact (hwt_eq 1 ξ ⟨hξ.1.le, hξ.2.le⟩).symm)
      exact h2.unique h1
    exact Set.EqOn.of_subset_closure hIoo
      (continuousOn_seaIceTargetWx_slice hsys one_pos)
      ((continuous_const.mul ((continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).div_const _)).continuousOn)
      Set.Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
  exact ⟨hc_pos, hH_bd, hH_vel, Ttilde_x, Ttilde_xx, Ttilde_t, hsys, hwt_eq, hwx_eq⟩

/-- `root.tex:999` vs `1003`: the literal printed Lyapunov functional `seaIceLyapunovLit`
omitting `Dᵢ` in the `H̃²` weight violates `\eqref{Ch7:V1dot}` when `Dᵢ ≠ 1`, witnessed by an
explicit closed-form eigenmode with `Dᵢ = 2`, `β = 1`, `λ = 1`, `ε = 1`, `H(t) = 1`. -/
theorem seaIceLyapunovLit_fails_V1dot :
    let H : ℝ → ℝ := fun _ ↦ 1
    let k : ℝ := 3 * Real.pi / 4
    let μ : ℝ := 2 * k ^ 2 + 1
    let c : ℝ := 2 * k ^ 2 + 1 + k
    let w : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-μ * t) * (Real.sin (k * x) / Real.sin k)
    let wx : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-μ * t) * (k * Real.cos (k * x) / Real.sin k)
    let Htilde : ℝ → ℝ := fun t ↦ Real.exp (-μ * t)
    let Ttilde : ℝ → ℝ → ℝ := seaIceErrorFromTarget 2 1 1 H w Htilde
    0 < c ∧
      (∃ Ttilde_x Ttilde_xx Ttilde_t : ℝ → ℝ → ℝ,
        IsSeaIceErrorSystem 2 1 1 c 1 (fun _ ↦ seaIceGainP4Exact 2 1 1 c 1 1)
          H Ttilde Ttilde_x Ttilde_xx Ttilde_t Htilde) ∧
      deriv (seaIceLyapunovLit 1 1 H w Htilde) 1 ≠
        -2 * (∫ x in (0 : ℝ)..1, wx x 1 ^ 2) - 1 * (∫ x in (0 : ℝ)..1, w x 1 ^ 2) -
          (1 * c / 1) * Htilde 1 ^ 2 := by
  intro H k μ c w wx Htilde Ttilde
  obtain ⟨hc_pos, hH_bd, hH_vel, Ttilde_x, Ttilde_xx, Ttilde_t, hsys, hwt_eq, hwx_eq⟩ :=
    seaIce_eigenmode_error_system
  have hlyap := hasDerivAt_seaIceLyapunov (Di := 2) (β := 1) (lam := 1) (c := c) (ε := 1)
    (Hbar := 2) (M := 1) two_pos one_pos continuousOn_const hH_bd hH_vel hsys one_pos
  have hderiv_H : deriv H 1 = 0 := deriv_const 1 1
  rw [hderiv_H] at hlyap
  have hw_int : ∀ τ : ℝ,
      ∫ x in (0 : ℝ)..1, seaIceTargetW 2 1 1 H Ttilde Htilde x τ ^ 2 =
        ∫ x in (0 : ℝ)..1, w x τ ^ 2 := fun τ ↦
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx; rw [hwt_eq τ x hx]
  have hwx_int :
      ∫ x in (0 : ℝ)..1, seaIceTargetWx 2 1 1 H Ttilde Ttilde_x Htilde x 1 ^ 2 =
        ∫ x in (0 : ℝ)..1, wx x 1 ^ 2 :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx; rw [hwx_eq x hx]
  have hlyap_lit_eq : seaIceLyapunovLit 1 1 H w Htilde =
      fun τ ↦ seaIceLyapunov 2 1 1 H (seaIceTargetW 2 1 1 H Ttilde Htilde) Htilde τ -
        (1 / 2 : ℝ) * Htilde τ ^ 2 := by
    ext τ; rw [seaIceLyapunovLit_def, seaIceLyapunov_def, hw_int τ]; ring
  have hHsq : HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * Htilde τ ^ 2) (-μ * Htilde 1 ^ 2) 1 := by
    have ht : HasDerivAt Htilde (-μ * Htilde 1) 1 :=
      (((hasDerivAt_id' (1 : ℝ)).const_mul (-μ)).exp).congr_deriv (by ring)
    exact ((ht.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hlit_deriv :
      HasDerivAt (seaIceLyapunovLit 1 1 H w Htilde)
        (-2 * (∫ x in (0 : ℝ)..1, wx x 1 ^ 2) - 1 * (∫ x in (0 : ℝ)..1, w x 1 ^ 2) -
          (2 * c - μ) * Htilde 1 ^ 2) 1 := by
    rw [hlyap_lit_eq]
    refine (hlyap.sub hHsq).congr_deriv ?_
    rw [hwx_int, hw_int 1,
      show (2 * (3 * Real.pi / 4) ^ 2 + 1 + 3 * Real.pi / 4 : ℝ) = c from rfl, sub_self]
    ring
  have hdiff : deriv (seaIceLyapunovLit 1 1 H w Htilde) 1 -
      (-2 * (∫ x in (0 : ℝ)..1, wx x 1 ^ 2) - 1 * (∫ x in (0 : ℝ)..1, w x 1 ^ 2) -
        (1 * c / 1) * Htilde 1 ^ 2) = -k * Htilde 1 ^ 2 := by
    rw [hlit_deriv.deriv]
    have hck : c - μ = k := by dsimp only [c, μ]; ring
    linear_combination -Htilde 1 ^ 2 * hck
  have hneg : -k * Htilde 1 ^ 2 < 0 := by
    have hk_pos : 0 < k := by dsimp only [k]; positivity
    have hH2 : 0 < Htilde 1 ^ 2 := sq_pos_of_pos (Real.exp_pos _)
    nlinarith
  exact ⟨hc_pos, ⟨Ttilde_x, Ttilde_xx, Ttilde_t, hsys⟩, fun heq ↦ by linarith⟩

/-! ### 6. Modified Bessel Derivative Formula Disproof (`root.tex:1494`) -/

/-- `root.tex:1494`: `d I₁(z)/dz = I₂(z)/z` is false at `z = 1` (the exact derivative is
`I₂(1) + I₁(1)` and `I₁(1) > 0`). -/
theorem not_hasDerivAt_besselI_one_eq_besselI_two_div :
    ¬ HasDerivAt (fun z ↦ Real.besselI 1 z) (Real.besselI 2 1 / 1) 1 := by
  intro hd
  have hdiv := hasDerivAt_besselI_div_pow 1 (z := 1) one_pos
  norm_num at hdiv
  have hmul : HasDerivAt (fun t : ℝ ↦ (Real.besselI 1 t / t) * t)
      (Real.besselI 2 1 + Real.besselI 1 1) 1 :=
    (hdiv.fun_mul (hasDerivAt_id' (1 : ℝ))).congr_deriv (by simp)
  have hcongr : (fun z : ℝ ↦ Real.besselI 1 z) =ᶠ[𝓝 (1 : ℝ)]
      fun t ↦ (Real.besselI 1 t / t) * t := by
    filter_upwards [Ioi_mem_nhds one_pos] with t (ht : (0 : ℝ) < t)
    rw [div_mul_cancel₀ _ ht.ne']
  have heq := (hmul.congr_of_eventuallyEq hcongr).unique hd
  have hpos : 0 < Real.besselI 1 1 := Real.besselI_pos (by norm_num) one_pos
  linarith

/-! ### 7. Battery Observer Gain Discrepancies (`root.tex:1352-1357`) -/

/-- `root.tex:1352` vs `1478`: the literal printed distributed battery gain `batteryGainPLit`
carrying `I₂(z) / z` fails the transformed gain condition `\eqref{Ch8:Pcond}` whenever
`0 < D`, `0 < Rₚ`, `0 < λ`, `0 ≤ r̂ₚ < r < Rₚ`, and `z ≠ 1`. -/
theorem batteryGainPLit_fails_Pcond {D Rp lam rphat r : ℝ}
    (hD : 0 < D) (hRp : 0 < Rp) (hlam : 0 < lam)
    (hrp0 : 0 ≤ rphat) (hrp_r : rphat < r) (hr_Rp : r < Rp)
    (hz_ne : Real.sqrt ((lam / D) * ((Rp - rphat) ^ 2 - (r - rphat) ^ 2)) ≠ 1) :
    let st := Rp - rphat
    let x := Rp - r
    ((Rp - x) / Rp) * batteryGainPLit D Rp lam (Rp - st) (Rp - x) ≠
      D * goursatKernelDv (lam / D) (st - x) st := by
  intro st x heq
  have hdiff : 0 < (Rp - rphat) ^ 2 - (r - rphat) ^ 2 := by nlinarith
  have hζ : 0 < (lam / D) * ((Rp - rphat) ^ 2 - (r - rphat) ^ 2) :=
    mul_pos (div_pos hlam hD) hdiff
  set z : ℝ := Real.sqrt ((lam / D) * ((Rp - rphat) ^ 2 - (r - rphat) ^ 2))
  have hz_pos : 0 < z := Real.sqrt_pos.mpr hζ
  have hI2 : 0 < Real.besselI 2 z := Real.besselI_pos (by norm_num) hz_pos
  have hexact := batteryTransformedGainP_eq_p_deriv (D := D) (Rp := Rp) (lam := lam)
    (st := st) (x := x) hRp (by dsimp only [st, x]; linarith) (by dsimp only [st]; linarith)
  rw [batteryTransformedGainP_def] at hexact
  rw [← hexact, show Rp - st = rphat by dsimp only [st]; ring,
    show Rp - x = r by dsimp only [x]; ring] at heq
  have hr_pos : 0 < r := lt_of_le_of_lt hrp0 hrp_r
  have hleft := mul_left_cancel₀ (div_pos hr_pos hRp).ne' heq
  rw [batteryGainPLit_def, batteryGainP_eq_besselI_div_sq hD hlam hdiff] at hleft
  have hcoeff : 0 < D * (lam / D) ^ 2 * (Rp / r) * (r - rphat) * (Rp - rphat) := by
    have h1 : 0 < r - rphat := sub_pos.mpr hrp_r
    have h2 : 0 < Rp - rphat := sub_pos.mpr (hrp_r.trans hr_Rp)
    positivity
  have hdiv := mul_left_cancel₀ (mul_pos hcoeff hI2).ne'
    (by linear_combination hleft :
      D * (lam / D) ^ 2 * (Rp / r) * (r - rphat) * (Rp - rphat) * Real.besselI 2 z * (1 / z) =
      D * (lam / D) ^ 2 * (Rp / r) * (r - rphat) * (Rp - rphat) * Real.besselI 2 z * (1 / z ^ 2))
  field_simp [hz_pos.ne'] at hdiv
  exact hz_ne hdiv

/-- Concrete witness for `batteryGainPLit_fails_Pcond` at `(D, Rₚ, λ, r̂ₚ, r) = (1, 2, 1, 0, 1)`,
where `z = √3 ≠ 1`. -/
theorem batteryGainPLit_fails_Pcond_witness :
    let st : ℝ := 2 - 0
    let x : ℝ := 2 - 1
    ((2 - x) / 2) * batteryGainPLit 1 2 1 (2 - st) (2 - x) ≠
      1 * goursatKernelDv (1 / 1) (st - x) st :=
  batteryGainPLit_fails_Pcond (D := 1) (Rp := 2) (lam := 1) (rphat := 0) (r := 1)
    one_pos two_pos one_pos le_rfl one_pos one_lt_two fun h ↦ by
      have hsq := congrArg (· ^ 2) h
      rw [Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq

/-- `root.tex:1356` vs `1479` & `1487`: for `0 < D`, `0 < Rₚ`, `Rₚ ≠ 1`, `0 < λ`, and
`0 < s(t)`, the literal printed boundary gain `batteryGainQLit` violates `\eqref{Ch8:Qcond}`
with residual `(λ s(t) / (2 D)) ((Rₚ - 1) / Rₚ)` and induces a nonzero Robin flux residual in
the transformed target boundary condition `w̃_x(0, t) = 0` whenever `u(0, t) ≠ 0`. -/
theorem batteryGainQLit_fails_Qcond {D Rp lam st : ℝ}
    (hD : 0 < D) (hRp : 0 < Rp) (hRp_ne : Rp ≠ 1) (hlam : 0 < lam) (hst : 0 < st) :
    (1 / Rp - batteryGainQLit D Rp lam (Rp - st) / D) -
      (-goursatKernel (lam / D) st st) = (lam * st / (2 * D)) * ((Rp - 1) / Rp) ∧
    1 / Rp - batteryGainQLit D Rp lam (Rp - st) / D ≠
      -goursatKernel (lam / D) st st ∧
    ∀ (s : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ), s t = st →
      ContinuousOn (fun y ↦ u y t) (Set.Icc 0 (s t)) →
      HasDerivWithinAt (fun y ↦ u y t)
        (-(1 / Rp - batteryGainQLit D Rp lam (Rp - s t) / D) * u 0 t) (Set.Icc 0 (s t)) 0 →
      u 0 t ≠ 0 →
      ¬ HasDerivWithinAt (fun x ↦ batteryTargetW D lam s u x t) 0 (Set.Icc 0 (s t)) 0 := by
  have hres : (1 / Rp - batteryGainQLit D Rp lam (Rp - st) / D) -
      (-goursatKernel (lam / D) st st) = (lam * st / (2 * D)) * ((Rp - 1) / Rp) := by
    rw [batteryGainQLit_def, goursatKernel_diag, show Rp - (Rp - st) = st by ring]
    field_simp [hD.ne', hRp.ne']; ring
  have hres_ne : (lam * st / (2 * D)) * ((Rp - 1) / Rp) ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_pos hlam hst).ne' (by positivity))
      (div_ne_zero (sub_ne_zero.mpr hRp_ne) hRp.ne')
  refine ⟨hres, fun h ↦ hres_ne (by rw [← hres, h, sub_self]),
    fun s u t hst_eq hu_c hu_bc hu0 hd0 ↦ ?_⟩
  subst hst_eq
  have hG_c : ContinuousOn (fun p : ℝ × ℝ ↦
      batteryKernelQ D lam (s t - p.1) (s t - p.2) * u p.2 t)
      (Set.Icc 0 (s t) ×ˢ Set.Icc 0 (s t)) := by
    have hK : Continuous (fun p : ℝ × ℝ ↦ batteryKernelQ D lam (s t - p.1) (s t - p.2)) := by
      simp only [batteryKernelQ_def]
      exact (continuous_goursatKernel _).comp
        ((continuous_const.sub continuous_fst).prodMk (continuous_const.sub continuous_snd))
    exact hK.continuousOn.mul (hu_c.comp continuousOn_snd fun _ hp ↦ hp.2)
  have hI0 : HasDerivWithinAt
      (fun x ↦ ∫ y in (0 : ℝ)..x, batteryKernelQ D lam (s t - x) (s t - y) * u y t)
      (batteryKernelQ D lam (s t) (s t) * u 0 t) (Set.Icc 0 (s t)) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp
      (hG_c (0, 0) ⟨⟨le_rfl, hst.le⟩, ⟨le_rfl, hst.le⟩⟩) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ_pos, fun x hx hdist ↦ ?_⟩
    have hx_pos : 0 < x := lt_of_le_of_ne hx.1.1 (Ne.symm hx.2)
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos] at hdist
    have hGx_int : IntervalIntegrable
        (fun y ↦ batteryKernelQ D lam (s t - x) (s t - y) * u y t) volume 0 x :=
      (hG_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ (hy : _ ∈ Set.Icc 0 x) ↦
        ⟨⟨hx_pos.le, hx.1.2⟩, ⟨hy.1, hy.2.trans hx.1.2⟩⟩).intervalIntegrable_of_Icc hx_pos.le
    have hdiff_eq :
        (∫ y in (0 : ℝ)..x, batteryKernelQ D lam (s t - x) (s t - y) * u y t) / x -
          batteryKernelQ D lam (s t) (s t) * u 0 t =
        (∫ y in (0 : ℝ)..x, (batteryKernelQ D lam (s t - x) (s t - y) * u y t -
          batteryKernelQ D lam (s t) (s t) * u 0 t)) / x := by
      rw [intervalIntegral.integral_sub hGx_int intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]; field_simp [hx_pos.ne']
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) (a := 0) (b := x)
      (f := fun y ↦ batteryKernelQ D lam (s t - x) (s t - y) * u y t -
        batteryKernelQ D lam (s t) (s t) * u 0 t) fun y hy ↦ by
      rw [Set.uIoc_of_le hx_pos.le] at hy; rw [Real.norm_eq_abs, ← Real.dist_eq]
      have h1 := hδ (x := (x, y)) ⟨⟨hx_pos.le, hx.1.2⟩, ⟨hy.1.le, hy.2.trans hx.1.2⟩⟩ (by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
          abs_of_pos hx_pos, abs_of_nonneg hy.1.le]
        exact max_lt hdist (lt_of_le_of_lt hy.2 hdist))
      simpa only [sub_zero] using h1.le
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hx_pos] at hnorm
    rw [slope_def_field, intervalIntegral.integral_same, sub_zero, sub_zero, Real.dist_eq,
      hdiff_eq, abs_div, abs_of_pos hx_pos, div_lt_iff₀ hx_pos]
    linarith [mul_lt_mul_of_pos_right (half_lt_self hε) hx_pos]
  have hd_val : HasDerivWithinAt (fun x ↦ batteryTargetW D lam s u x t)
      (-((1 / Rp - batteryGainQLit D Rp lam (Rp - s t) / D) -
        (-goursatKernel (lam / D) (s t) (s t))) * u 0 t) (Set.Icc 0 (s t)) 0 := by
    refine ((hu_bc.add hI0).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      simp [batteryTargetW_def]) (by simp [batteryTargetW_def])).congr_deriv ?_
    rw [batteryKernelQ_def, goursatKernel_diag, goursatKernel_diag]; ring
  have hud := uniqueDiffOn_Icc hst 0 ⟨le_rfl, hst.le⟩
  have heq := (hd_val.derivWithin hud).symm.trans (hd0.derivWithin hud)
  have h1 : (1 / Rp - batteryGainQLit D Rp lam (Rp - s t) / D) -
      (-goursatKernel (lam / D) (s t) (s t)) = 0 := by
    rcases mul_eq_zero.mp heq with h0 | h0
    · linarith
    · exact absurd h0 hu0
  exact hres_ne (hres.symm.trans h1)

/-! ### 8. Negative-Electrode Volumetric-Average Error Persistence (`root.tex:1570`) -/

/-- `root.tex:1570`: if total solid-phase lithium is conserved by both the SPM plant and the
state observer, the positive-electrode weighted `L²` estimation error decays to `0`, and
`n̂_Li(0) ≠ n_Li(0)`, then the negative-electrode volumetric-average discrepancy converges to
`(n_Li(0) - n̂_Li(0)) / (ε_{s,-} L_-) ≠ 0` (so neither the volumetric average nor the uniform
spatial error converges to `0`). -/
theorem neg_volAvg_discrepancy_persists_of_mass_conservation
    {epsNeg LNeg RpNeg epsPos LPos RpPos cα : ℝ}
    (hepsNeg : 0 < epsNeg) (hLNeg : 0 < LNeg) (hRpNeg : 0 < RpNeg) (hRpPos : 0 < RpPos)
    {rp : ℝ → ℝ} {cNeg cPos chatNeg chatPos : ℝ → ℝ → ℝ}
    (hrp_bounds : ∀ t ≥ 0, 0 ≤ rp t ∧ rp t ≤ RpPos)
    (hcons_plant : ∀ t ≥ 0,
      totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos t =
        totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos 0)
    (hcons_obs : ∀ t ≥ 0,
      totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp chatNeg chatPos t =
        totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp chatNeg chatPos 0)
    (hneg_c : ∀ t ≥ 0, ContinuousOn (fun r ↦ cNeg r t) (Set.Icc 0 RpNeg))
    (hneg_hat_c : ∀ t ≥ 0, ContinuousOn (fun r ↦ chatNeg r t) (Set.Icc 0 RpNeg))
    (hpos_c : ∀ t ≥ 0, ContinuousOn (fun r ↦ cPos r t) (Set.Icc (rp t) RpPos))
    (hpos_hat_c : ∀ t ≥ 0, ContinuousOn (fun r ↦ chatPos r t) (Set.Icc (rp t) RpPos))
    (hmismatch :
      totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos 0 ≠
        totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp chatNeg chatPos 0)
    (hpos_decay : Tendsto
      (fun t ↦ ∫ r in rp t..RpPos, r ^ 2 * (cPos r t - chatPos r t) ^ 2) atTop (𝓝 0)) :
    let limit :=
      (totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos 0 -
        totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp chatNeg chatPos 0) /
        (epsNeg * LNeg)
    limit ≠ 0 ∧
      Tendsto (fun t ↦ volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t)
        atTop (𝓝 limit) ∧
      ¬ Tendsto (fun t ↦ volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t)
        atTop (𝓝 0) ∧
      ¬ ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ r ∈ Set.Icc 0 RpNeg, |cNeg r t - chatNeg r t| ≤ ε := by
  intro limit
  have hlim_ne : limit ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hmismatch) (mul_pos hepsNeg hLNeg).ne'
  have hpos_avg_sq : ∀ t ≥ 0,
      (volAvgTwoPhase RpPos cα rp cPos t - volAvgTwoPhase RpPos cα rp chatPos t) ^ 2 ≤
        (3 / RpPos ^ 3) * ∫ r in rp t..RpPos, r ^ 2 * (cPos r t - chatPos r t) ^ 2 := by
    intro t ht
    obtain ⟨hrp_nn, hrp_le⟩ := hrp_bounds t ht
    have hi1 : IntervalIntegrable (fun r ↦ cPos r t * r ^ 2) volume (rp t) RpPos :=
      ((hpos_c t ht).mul (continuous_pow 2).continuousOn).intervalIntegrable_of_Icc hrp_le
    have hi2 : IntervalIntegrable (fun r ↦ chatPos r t * r ^ 2) volume (rp t) RpPos :=
      ((hpos_hat_c t ht).mul (continuous_pow 2).continuousOn).intervalIntegrable_of_Icc hrp_le
    have hdiff_eq :
        volAvgTwoPhase RpPos cα rp cPos t - volAvgTwoPhase RpPos cα rp chatPos t =
          (3 / RpPos ^ 3) * ∫ r in rp t..RpPos, (r * (cPos r t - chatPos r t)) * r := by
      rw [volAvgTwoPhase_def, volAvgTwoPhase_def, ← mul_sub]
      congr 1
      rw [show cα * rp t ^ 3 / 3 + (∫ r in rp t..RpPos, cPos r t * r ^ 2) -
          (cα * rp t ^ 3 / 3 + ∫ r in rp t..RpPos, chatPos r t * r ^ 2) =
          (∫ r in rp t..RpPos, cPos r t * r ^ 2) -
            ∫ r in rp t..RpPos, chatPos r t * r ^ 2 by ring,
        ← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun r _ ↦ by ring
    have hcs := sq_integral_mul_le_mul_integral_sq hrp_le
      (f := fun r ↦ r * (cPos r t - chatPos r t)) (g := fun r ↦ r)
      (continuousOn_id.mul ((hpos_c t ht).sub (hpos_hat_c t ht))) continuousOn_id
    have hr2 : ∫ r in rp t..RpPos, r ^ 2 = (RpPos ^ 3 - rp t ^ 3) / 3 := by
      have hd : ∀ r ∈ Set.uIcc (rp t) RpPos,
          HasDerivAt (fun ξ : ℝ ↦ ξ ^ 3 / 3) (r ^ 2) r := fun r _ ↦ by
        simpa using ((hasDerivAt_pow 3 r).div_const 3).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_pow 2).intervalIntegrable _ _)]
      ring
    have hr2_le : ∫ r in rp t..RpPos, r ^ 2 ≤ RpPos ^ 3 / 3 := by
      rw [hr2]
      have : 0 ≤ rp t ^ 3 := pow_nonneg hrp_nn 3
      linarith
    have hE_eq :
        ∫ r in rp t..RpPos, (r * (cPos r t - chatPos r t)) ^ 2 =
          ∫ r in rp t..RpPos, r ^ 2 * (cPos r t - chatPos r t) ^ 2 :=
      intervalIntegral.integral_congr fun r _ ↦ by ring
    have hE_nn : 0 ≤ ∫ r in rp t..RpPos, r ^ 2 * (cPos r t - chatPos r t) ^ 2 :=
      intervalIntegral.integral_nonneg hrp_le fun r _ ↦ by positivity
    rw [hE_eq] at hcs
    have hcs_bd :
        (∫ r in rp t..RpPos, (r * (cPos r t - chatPos r t)) * r) ^ 2 ≤
          (RpPos ^ 3 / 3) * ∫ r in rp t..RpPos, r ^ 2 * (cPos r t - chatPos r t) ^ 2 :=
      hcs.trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hr2_le hE_nn)
    rw [hdiff_eq, mul_pow]
    have hmul := mul_le_mul_of_nonneg_left hcs_bd (sq_nonneg (3 / RpPos ^ 3))
    have hcoeff : (3 / RpPos ^ 3) ^ 2 * (RpPos ^ 3 / 3) = 3 / RpPos ^ 3 := by
      field_simp [hRpPos.ne']
    exact hmul.trans_eq (by rw [← mul_assoc, hcoeff])
  have hg_tend : Tendsto
      (fun t ↦ (volAvgTwoPhase RpPos cα rp cPos t - volAvgTwoPhase RpPos cα rp chatPos t) ^ 2)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hpos_decay.const_mul (3 / RpPos ^ 3))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hpos_avg_sq t ht)
  have hpos_avg_tend : Tendsto
      (fun t ↦ volAvgTwoPhase RpPos cα rp cPos t - volAvgTwoPhase RpPos cα rp chatPos t)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hg_tend ⊢
    intro ε hε
    obtain ⟨T, hT⟩ := hg_tend (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨T, fun t ht ↦ ?_⟩
    have hlt := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
    rw [Real.dist_eq, sub_zero]
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' hlt hε.le)
  have hneg_avg_eq : ∀ t ≥ 0,
      volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t =
        limit - (epsPos * LPos / (epsNeg * LNeg)) *
          (volAvgTwoPhase RpPos cα rp cPos t - volAvgTwoPhase RpPos cα rp chatPos t) := by
    intro t ht
    have hp := hcons_plant t ht
    have ho := hcons_obs t ht
    simp only [totalLithium_def] at hp ho
    have hden : epsNeg * LNeg ≠ 0 := (mul_pos hepsNeg hLNeg).ne'
    dsimp only [limit]; simp only [totalLithium_def]
    field_simp [hden]; linarith
  have hneg_tend : Tendsto
      (fun t ↦ volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t)
      atTop (𝓝 limit) := by
    have htend_rhs : Tendsto (fun t ↦ limit - (epsPos * LPos / (epsNeg * LNeg)) *
        (volAvgTwoPhase RpPos cα rp cPos t - volAvgTwoPhase RpPos cα rp chatPos t))
        atTop (𝓝 limit) := by
      simpa only [mul_zero, sub_zero] using
        tendsto_const_nhds.sub (hpos_avg_tend.const_mul (epsPos * LPos / (epsNeg * LNeg)))
    exact htend_rhs.congr' ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ (hneg_avg_eq t ht).symm)
  refine ⟨hlim_ne, hneg_tend, fun h0 ↦ hlim_ne (tendsto_nhds_unique hneg_tend h0), fun hunif ↦ ?_⟩
  have hhalf_pos : 0 < |limit| / 2 := half_pos (abs_pos.mpr hlim_ne)
  obtain ⟨T, hT_nn, hT⟩ := hunif (|limit| / 2) hhalf_pos
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hneg_tend) (|limit| / 2) hhalf_pos
  set t : ℝ := max T T₁
  have ht0 : 0 ≤ t := hT_nn.trans (le_max_left T T₁)
  have htT : T ≤ t := le_max_left T T₁
  have htT₁ : T₁ ≤ t := le_max_right T T₁
  have hi1 : IntervalIntegrable (fun r ↦ cNeg r t * r ^ 2) volume 0 RpNeg :=
    ((hneg_c t ht0).mul (continuous_pow 2).continuousOn).intervalIntegrable_of_Icc hRpNeg.le
  have hi2 : IntervalIntegrable (fun r ↦ chatNeg r t * r ^ 2) volume 0 RpNeg :=
    ((hneg_hat_c t ht0).mul (continuous_pow 2).continuousOn).intervalIntegrable_of_Icc hRpNeg.le
  have hdiff_neg :
      volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t =
        (3 / RpNeg ^ 3) * ∫ r in (0 : ℝ)..RpNeg, (cNeg r t - chatNeg r t) * r ^ 2 := by
    rw [volAvgSinglePhase_def, volAvgSinglePhase_def, ← mul_sub,
      ← intervalIntegral.integral_sub hi1 hi2]
    congr 1; exact intervalIntegral.integral_congr fun r _ ↦ by ring
  have hbd_int :
      |∫ r in (0 : ℝ)..RpNeg, (cNeg r t - chatNeg r t) * r ^ 2| ≤
        ∫ r in (0 : ℝ)..RpNeg, (|limit| / 2) * r ^ 2 := by
    have hi_abs :
        IntervalIntegrable (fun r ↦ |(cNeg r t - chatNeg r t) * r ^ 2|) volume 0 RpNeg :=
      ((((hneg_c t ht0).sub (hneg_hat_c t ht0)).mul
        (continuous_pow 2).continuousOn).abs).intervalIntegrable_of_Icc hRpNeg.le
    have hi_rhs : IntervalIntegrable (fun r ↦ (|limit| / 2) * r ^ 2) volume 0 RpNeg :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 RpNeg
    refine (intervalIntegral.abs_integral_le_integral_abs hRpNeg.le).trans
      (intervalIntegral.integral_mono_on hRpNeg.le hi_abs hi_rhs fun r hr ↦ ?_)
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_right (hT t htT r hr) (sq_nonneg r)
  have hr2_neg : ∫ r in (0 : ℝ)..RpNeg, (|limit| / 2) * r ^ 2 =
      (|limit| / 2) * (RpNeg ^ 3 / 3) := by
    rw [intervalIntegral.integral_const_mul]
    have hd : ∀ r ∈ Set.uIcc (0 : ℝ) RpNeg,
        HasDerivAt (fun ξ : ℝ ↦ ξ ^ 3 / 3) (r ^ 2) r := fun r _ ↦ by
      simpa using ((hasDerivAt_pow 3 r).div_const 3).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_pow 2).intervalIntegrable 0 RpNeg)]
    ring
  have havg_bd :
      |volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t| ≤ |limit| / 2 := by
    rw [hdiff_neg, abs_mul, abs_of_pos (div_pos (by norm_num) (pow_pos hRpNeg 3))]
    calc (3 / RpNeg ^ 3) * |∫ r in (0 : ℝ)..RpNeg, (cNeg r t - chatNeg r t) * r ^ 2|
        ≤ (3 / RpNeg ^ 3) * ((|limit| / 2) * (RpNeg ^ 3 / 3)) :=
          mul_le_mul_of_nonneg_left (hbd_int.trans_eq hr2_neg) (by positivity)
      _ = |limit| / 2 := by field_simp [hRpNeg.ne']
  have hclose := hT₁ t htT₁
  rw [Real.dist_eq, abs_sub_comm] at hclose
  have htri := abs_sub_abs_le_abs_sub limit
    (volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t)
  linarith

/-- `root.tex:1570` (full coupled PDE-ODE disproof): for any classical SPM plant
(`IsSPMBatterySolution`, `IsBatteryPosPlant`) and coupled positive/negative electrode observer
(`IsCoupledBatteryObserver`) using the exact positive gains `(batteryGainP, batteryGainQ)` and
mass-conserving negative gains `(negObserverGainQ, negObserverGainP)` with known non-increasing
interface `r_p'(t) ≤ 0`, if `n̂_Li(0) ≠ n_Li(0)`, then the negative-electrode volumetric-average
discrepancy converges to `(n_Li(0) - n̂_Li(0)) / (ε_{s,-} L_-) ≠ 0` and neither the volumetric
average nor the uniform spatial error converges to `0`. -/
theorem neg_volAvg_discrepancy_persists_of_coupled_observer
    {epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ lam κ : ℝ}
    (hlam : 0 < lam)
    {I rp Qneg Pneg css : ℝ → ℝ}
    {cNeg cNeg_r cNeg_t cPos cPos_r cPos_t : ℝ → ℝ → ℝ}
    {chatNeg chatNeg_r chatNeg_t chatPos chatPos_r chatPos_t : ℝ → ℝ → ℝ}
    (hsol : IsSPMBatterySolution epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ
      I rp cNeg cNeg_r cNeg_t cPos cPos_r cPos_t)
    (hobs : IsCoupledBatteryObserver epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ κ
      I (fun t ↦ css t - chatPos RpPos t) rp
      (fun t ↦ batteryGainQ DPos RpPos lam (rp t)) Qneg Pneg
      (fun r t ↦ batteryGainP DPos RpPos lam (rp t) r)
      chatNeg chatNeg_r chatNeg_t chatPos chatPos_r chatPos_t)
    (hQneg : ∀ t > 0,
      Qneg t = negObserverGainQ epsPos LPos RpPos epsNeg LNeg RpNeg κ
        (batteryGainQ DPos RpPos lam (rp t)) (rp t))
    (hPneg : ∀ t > 0,
      Pneg t = negObserverGainP epsPos LPos RpPos epsNeg LNeg (rp t)
        (fun r ↦ batteryGainP DPos RpPos lam (rp t) r))
    (hplant : IsBatteryPosPlant epsPos RpPos LPos DPos F cβ I rp cPos)
    (hcss : ∀ t > 0, css t = cPos RpPos t)
    (hrp_noninc : ∀ t > 0, deriv rp t ≤ 0)
    (hmismatch :
      totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos 0 ≠
        totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp chatNeg chatPos 0) :
    let limit :=
      (totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos 0 -
        totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp chatNeg chatPos 0) /
        (epsNeg * LNeg)
    limit ≠ 0 ∧
      Tendsto (fun t ↦ volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t)
        atTop (𝓝 limit) ∧
      ¬ Tendsto (fun t ↦ volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t)
        atTop (𝓝 0) ∧
      ¬ ∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ r ∈ Set.Icc 0 RpNeg, |cNeg r t - chatNeg r t| ≤ ε := by
  have hcons_plant := (lemma2_lithium_mass_conservation hsol).2
  have hcons_obs := (observer_lithium_mass_conservation hobs hQneg hPneg).2
  have hPpos_cont : ∀ t > 0,
      ContinuousWithinAt (fun ρ ↦ batteryGainP DPos RpPos lam (rp t) ρ)
        (Set.Icc (rp t) RpPos) RpPos := fun t _ ↦ by
    have h1 : ContinuousAt
        (fun ρ ↦ DPos * (lam / DPos) ^ 2 * (RpPos / ρ) * (ρ - rp t) * (RpPos - rp t)) RpPos :=
      (((continuousAt_const.mul (continuousAt_const.div continuousAt_id hsol.RpPos_pos.ne')).mul
        (continuousAt_id.sub continuousAt_const)).mul continuousAt_const)
    have h2 : ContinuousAt (fun ρ ↦ normalizedBesselI 2
        ((lam / DPos) * ((RpPos - rp t) ^ 2 - (ρ - rp t) ^ 2))) RpPos :=
      (continuous_normalizedBesselI 2).continuousAt.comp (continuous_const.mul
        (continuous_const.sub ((continuous_id.sub continuous_const).pow 2))).continuousAt
    exact (by simpa only [batteryGainP_def] using h1.fun_mul h2 :
      ContinuousAt (fun ρ ↦ batteryGainP DPos RpPos lam (rp t) ρ) RpPos).continuousWithinAt
  have hpos_obs : IsBatteryPosObserver epsPos RpPos LPos DPos F cα cβ κ I css rp
      (batteryGainP DPos RpPos lam) (batteryGainQ DPos RpPos lam) chatPos :=
    isBatteryPosObserver_of_coupled hobs (fun t ht ↦ (hplant.rp_bounds t ht).2)
      hplant.rp_deriv_cont (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hPpos_cont
  obtain ⟨M, _, hstab⟩ := theorem3_battery_observer_exp_stable_of_plant
    hsol.DPos_pos hsol.RpPos_pos hlam hplant hpos_obs hcss hrp_noninc
  set α : ℝ := DPos / (4 * RpPos ^ 2) + lam
  set E₀ : ℝ := ∫ r in rp 0..RpPos, r ^ 2 * (cPos r 0 - chatPos r 0) ^ 2
  have hα_pos : 0 < α := by have := hsol.DPos_pos; have := hsol.RpPos_pos; positivity
  have hpos_decay : Tendsto
      (fun t ↦ ∫ r in rp t..RpPos, r ^ 2 * (cPos r t - chatPos r t) ^ 2) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t ↦ M * E₀ * Real.exp (-α * t)) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hα_pos)
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp ht1).const_mul (M * E₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
        intervalIntegral.integral_nonneg (hsol.rp_bounds t ht).2 fun _ _ ↦ by positivity)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hstab t ht)
  exact neg_volAvg_discrepancy_persists_of_mass_conservation
    hsol.epsNeg_pos hsol.LNeg_pos hsol.RpNeg_pos hsol.RpPos_pos
    hsol.rp_bounds hcons_plant hcons_obs
    (fun t ht ↦ hsol.cNeg_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hr ↦ ⟨hr, ht⟩)
    (fun t ht ↦ hobs.chatNeg_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hr ↦ ⟨hr, ht⟩)
    (fun t ht ↦ hsol.cPos_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hr ↦ ⟨ht, hr.1, hr.2⟩)
    (fun t ht ↦ hobs.chatPos_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun _ hr ↦ ⟨ht, hr.1, hr.2⟩)
    hmismatch hpos_decay

/-- Joint non-vacuity witness for `neg_volAvg_discrepancy_persists_of_coupled_observer` and
`neg_volAvg_discrepancy_persists_of_mass_conservation` on the Table 3 LFP parameters: shifting
`chatNeg` by `+ 1` from `exists_nontrivial_isCoupledBatteryObserver` preserves the full coupled
PDE-ODE observer (`IsCoupledBatteryObserver` with `negObserverGainQ`, `negObserverGainP`,
`batteryGainP`, `batteryGainQ`), `IsBatteryPosObserver`, and strict positivity of `cNeg` and
`chatNeg`, while creating `n̂_Li(0) ≠ n_Li(0)` with decaying positive-electrode weighted `L²` error
and persistent nonzero negative-electrode volumetric-average discrepancy. -/
theorem exists_nontrivial_neg_volAvg_discrepancy_witness :
    ∃ (κ : ℝ) (chatNeg chatNeg_r chatNeg_t chatPos chatPos_r chatPos_t : ℝ → ℝ → ℝ),
      let epsNeg : ℝ := 0.33; let LNeg : ℝ := 50e-6
      let RpNeg : ℝ := 11e-6; let DNeg : ℝ := 9e-14
      let epsPos : ℝ := 0.27; let LPos : ℝ := 74e-6
      let RpPos : ℝ := 52e-9; let DPos : ℝ := 8e-18
      let F : ℝ := 96487; let cα : ℝ := 0.048 * 20950; let cβ : ℝ := 0.892 * 20950
      let I : ℝ → ℝ := fun _ ↦ 0; let rp : ℝ → ℝ := fun _ ↦ 26e-9
      let cNeg : ℝ → ℝ → ℝ := fun _ _ ↦ 13880; let cPos : ℝ → ℝ → ℝ := fun _ _ ↦ cβ
      let Ppos : ℝ → ℝ → ℝ := fun r t ↦ batteryGainP DPos RpPos 1 (rp t) r
      let Qpos : ℝ → ℝ := fun t ↦ batteryGainQ DPos RpPos 1 (rp t)
      let Qneg : ℝ → ℝ := fun t ↦
        negObserverGainQ epsPos LPos RpPos epsNeg LNeg RpNeg κ (Qpos t) (rp t)
      let Pneg : ℝ → ℝ := fun t ↦
        negObserverGainP epsPos LPos RpPos epsNeg LNeg (rp t) (fun r ↦ Ppos r t)
      let cssErr : ℝ → ℝ := fun t ↦ cPos RpPos t - chatPos RpPos t
      0 < κ ∧ 0 < cα ∧ cα < cβ ∧
      IsSPMBatterySolution epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ
        I rp cNeg (fun _ _ ↦ 0) (fun _ _ ↦ 0) cPos (fun _ _ ↦ 0) (fun _ _ ↦ 0) ∧
      IsBatteryPosPlant epsPos RpPos LPos DPos F cβ I rp cPos ∧
      IsCoupledBatteryObserver epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ κ
        I cssErr rp Qpos Qneg Pneg Ppos chatNeg chatNeg_r chatNeg_t chatPos chatPos_r chatPos_t ∧
      IsBatteryPosObserver epsPos RpPos LPos DPos F cα cβ κ
        I (fun t ↦ cPos RpPos t) rp (batteryGainP DPos RpPos 1) (batteryGainQ DPos RpPos 1)
        chatPos ∧
      (∀ t ≥ 0,
        totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos t =
          totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos 0) ∧
      (∀ t ≥ 0,
        totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp chatNeg chatPos t =
          totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp chatNeg chatPos 0) ∧
      (∀ t ≥ 0, ∀ r, 0 < cNeg r t) ∧
      (∀ t ≥ 0, ∀ r, 0 < chatNeg r t) ∧
      0 < ∫ r in rp 0..RpPos, r ^ 2 * (cPos r 0 - chatPos r 0) ^ 2 ∧
      totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos 0 ≠
        totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp chatNeg chatPos 0 ∧
      Tendsto
        (fun t ↦ ∫ r in rp t..RpPos, r ^ 2 * (cPos r t - chatPos r t) ^ 2) atTop (𝓝 0) ∧
      ¬ Tendsto (fun t ↦ volAvgSinglePhase RpNeg cNeg t - volAvgSinglePhase RpNeg chatNeg t)
        atTop (𝓝 0) := by
  obtain ⟨κ, chatNeg0, chatNeg_r, chatNeg_t, chatPos, chatPos_r, chatPos_t,
    hκ_pos, hspm, hplant, hobs0, hpos_obs, hchatNeg0_pos, hinit0, hpos_init, _, _, _⟩ :=
    exists_nontrivial_isCoupledBatteryObserver
  let epsNeg : ℝ := 0.33; let LNeg : ℝ := 50e-6
  let RpNeg : ℝ := 11e-6; let DNeg : ℝ := 9e-14
  let epsPos : ℝ := 0.27; let LPos : ℝ := 74e-6
  let RpPos : ℝ := 52e-9; let DPos : ℝ := 8e-18
  let F : ℝ := 96487; let cα : ℝ := 0.048 * 20950; let cβ : ℝ := 0.892 * 20950
  let I : ℝ → ℝ := fun _ ↦ 0; let rp : ℝ → ℝ := fun _ ↦ 26e-9
  let cNeg : ℝ → ℝ → ℝ := fun _ _ ↦ 13880; let cPos : ℝ → ℝ → ℝ := fun _ _ ↦ cβ
  let Ppos : ℝ → ℝ → ℝ := fun r t ↦ batteryGainP DPos RpPos 1 (rp t) r
  let Qpos : ℝ → ℝ := fun t ↦ batteryGainQ DPos RpPos 1 (rp t)
  let Qneg : ℝ → ℝ := fun t ↦
    negObserverGainQ epsPos LPos RpPos epsNeg LNeg RpNeg κ (Qpos t) (rp t)
  let Pneg : ℝ → ℝ := fun t ↦
    negObserverGainP epsPos LPos RpPos epsNeg LNeg (rp t) (fun r ↦ Ppos r t)
  let cssErr : ℝ → ℝ := fun t ↦ cPos RpPos t - chatPos RpPos t
  let chatNeg : ℝ → ℝ → ℝ := fun r t ↦ chatNeg0 r t + 1
  have hobs : IsCoupledBatteryObserver epsNeg LNeg RpNeg DNeg epsPos LPos RpPos DPos F cα cβ κ
      I cssErr rp Qpos Qneg Pneg Ppos chatNeg chatNeg_r chatNeg_t chatPos chatPos_r chatPos_t :=
    { epsNeg_pos := hobs0.epsNeg_pos, LNeg_pos := hobs0.LNeg_pos, RpNeg_pos := hobs0.RpNeg_pos
      DNeg_pos := hobs0.DNeg_pos, epsPos_pos := hobs0.epsPos_pos, LPos_pos := hobs0.LPos_pos
      RpPos_pos := hobs0.RpPos_pos, DPos_pos := hobs0.DPos_pos, F_pos := hobs0.F_pos
      rphat_bounds := hobs0.rphat_bounds, rphat_cont := hobs0.rphat_cont
      rphat_diff := hobs0.rphat_diff
      chatNeg_cont := hobs0.chatNeg_cont.add continuousOn_const
      chatNeg_t_cont := hobs0.chatNeg_t_cont
      chatNeg_hasDeriv_t := fun r hr t ht ↦ (hobs0.chatNeg_hasDeriv_t r hr t ht).add_const 1
      chatNeg_hasDeriv_r := fun t ht r hr ↦ (hobs0.chatNeg_hasDeriv_r t ht r hr).add_const 1
      chatNeg_flux_cont := hobs0.chatNeg_flux_cont, chatNeg_pde := hobs0.chatNeg_pde
      chatNeg_bc_zero := hobs0.chatNeg_bc_zero, chatNeg_bc_surf := hobs0.chatNeg_bc_surf
      chatPos_cont := hobs0.chatPos_cont, chatPos_t_cont := hobs0.chatPos_t_cont
      chatPos_hasDeriv_t := hobs0.chatPos_hasDeriv_t
      chatPos_hasDeriv_r := hobs0.chatPos_hasDeriv_r
      chatPos_diff_rr := hobs0.chatPos_diff_rr
      chatPos_r_cont := hobs0.chatPos_r_cont, chatPos_rr_cont := hobs0.chatPos_rr_cont
      chatPos_flux_cont := hobs0.chatPos_flux_cont, Ppos_int := hobs0.Ppos_int
      chatPos_pde := hobs0.chatPos_pde, chatPos_bc_int := hobs0.chatPos_bc_int
      chatPos_bc_surf := hobs0.chatPos_bc_surf, rphat_ode := hobs0.rphat_ode }
  have hcons_plant := (lemma2_lithium_mass_conservation hspm).2
  have hcons_obs := (observer_lithium_mass_conservation hobs (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).2
  have hchatNeg_pos : ∀ t ≥ 0, ∀ r, 0 < chatNeg r t := fun t ht r ↦ by
    dsimp only [chatNeg]; linarith [hchatNeg0_pos t ht r]
  have hvol_shift : volAvgSinglePhase RpNeg chatNeg 0 = volAvgSinglePhase RpNeg chatNeg0 0 + 1 := by
    have hcont0 : ContinuousOn (fun r ↦ chatNeg0 r 0) (Set.Icc 0 RpNeg) :=
      hobs0.chatNeg_cont.comp (continuousOn_id.prodMk continuousOn_const) fun _ hr ↦ ⟨hr, le_rfl⟩
    have hi0 : IntervalIntegrable (fun r ↦ chatNeg0 r 0 * r ^ 2) volume 0 RpNeg :=
      (hcont0.mul (continuousOn_id.pow 2)).intervalIntegrable_of_Icc
        (by dsimp only [RpNeg]; norm_num)
    have hi1 : IntervalIntegrable (fun r : ℝ ↦ r ^ 2) volume 0 RpNeg :=
      (continuous_pow 2).intervalIntegrable 0 RpNeg
    have hr2 : ∫ r in (0 : ℝ)..RpNeg, r ^ 2 = RpNeg ^ 3 / 3 := by
      have hd : ∀ r ∈ Set.uIcc (0 : ℝ) RpNeg, HasDerivAt (fun ξ : ℝ ↦ ξ ^ 3 / 3) (r ^ 2) r :=
        fun r _ ↦ by simpa using ((hasDerivAt_pow 3 r).div_const 3).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi1]; ring
    rw [volAvgSinglePhase_def, volAvgSinglePhase_def,
      show (fun r ↦ chatNeg r 0 * r ^ 2) = fun r ↦ chatNeg0 r 0 * r ^ 2 + r ^ 2 from
        funext fun r ↦ by dsimp only [chatNeg]; ring,
      intervalIntegral.integral_add hi0 hi1, hr2]
    have hRpNeg_ne : RpNeg ≠ 0 := by dsimp only [RpNeg]; norm_num
    field_simp [hRpNeg_ne]
  have hmismatch :
      totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp cNeg cPos 0 ≠
        totalLithium epsNeg LNeg RpNeg epsPos LPos RpPos cα rp chatNeg chatPos 0 := by
    rw [hinit0, totalLithium_def, totalLithium_def, hvol_shift]
    dsimp only [epsNeg, LNeg, RpNeg, epsPos, LPos, RpPos, cα, rp]
    linarith
  obtain ⟨M, _, hstab⟩ := theorem3_battery_observer_exp_stable_of_plant
    (by norm_num) (by norm_num) one_pos hplant hpos_obs (fun _ _ ↦ rfl)
    (fun _ _ ↦ le_of_eq (deriv_const _ _))
  set α : ℝ := DPos / (4 * RpPos ^ 2) + 1
  set E₀ : ℝ := ∫ r in rp 0..RpPos, r ^ 2 * (cPos r 0 - chatPos r 0) ^ 2
  have hα_pos : 0 < α := by dsimp only [α, DPos, RpPos]; positivity
  have hpos_decay : Tendsto
      (fun t ↦ ∫ r in rp t..RpPos, r ^ 2 * (cPos r t - chatPos r t) ^ 2) atTop (𝓝 0) := by
    have hexp : Tendsto (fun t ↦ M * E₀ * Real.exp (-α * t)) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hα_pos)
      simpa only [Function.comp_def, mul_zero] using
        (Real.tendsto_exp_atBot.comp ht1).const_mul (M * E₀)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun t ↦ intervalIntegral.integral_nonneg
        (by dsimp only [rp, RpPos]; norm_num) fun _ _ ↦ by positivity)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hstab t ht)
  have hnot_tend := (neg_volAvg_discrepancy_persists_of_coupled_observer one_pos hspm hobs
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hplant (fun _ _ ↦ rfl)
    (fun _ _ ↦ le_of_eq (deriv_const _ _)) hmismatch).2.2.1
  exact ⟨κ, chatNeg, chatNeg_r, chatNeg_t, chatPos, chatPos_r, chatPos_t,
    hκ_pos, by norm_num, by norm_num, hspm, hplant, hobs, hpos_obs,
    hcons_plant, hcons_obs, fun _ _ _ ↦ by dsimp only [cNeg]; norm_num,
    hchatNeg_pos, hpos_init, hmismatch, hpos_decay, hnot_tend⟩

end Papers.arxiv_2111_11617

end

end
