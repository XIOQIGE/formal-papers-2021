module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Yu. Mehdiyeva, Y. T. Mehraliyev, E. I.
   Azizbayov, "Nonlinear inverse problem for identifying a coefficient of the lowest term in
   hyperbolic equation with nonlocal conditions", arXiv:2110.15578,
   https://arxiv.org/abs/2110.15578. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15578.ModalReduction

import PaperLib.Analysis.Fourier.SamarskiiIonkinSystem.BesselDecay
import Papers.arxiv_2110_15578.Equivalence
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Spatial Regularity of $B_{2,T}^3$, Modal Reduction (Lemma 3), and Uniqueness (Corollary 1)

This module establishes the Cauchy–Schwarz $\ell^1$ summability bound on `ModeSeq2`, the joint
space-time continuity, spatial $C^2$ regularity, nonlocal boundary conditions, and midpoint
second-derivative identity for `B2Space3.eval`, the two-step spatial integration-by-parts
identities on $[0, 1]$, `lemma3_modal_system` (Lemma 3), `IsModalOperatorSolution` `(20), (22)`,
and `corollary1_auxiliary_uniqueness` (Corollary 1) for `arXiv:2110.15578v1`.

## Source correspondence and errata

- Spatial $C^2$ regularity and midpoint identity of $u \in B_{2,T}^3$: `(12)`, `(21)`
  (`lines 223–234, 428–431, 715–716`). Printed `(21)–(22)` (`lines 430, 437`) carries a minus sign
  on the modal sum; `B2Space3.iteratedDerivWithin_two_eval_half` matches `coeffRecoveryRHS`.
- Lemma 3 (`lines 447–453`) and Corollary 1 (`lines 459–461`): `lemma3_modal_system`,
  `IsModalOperatorSolution`, `isModalOperatorSolution_of_auxiliarySolution`, and
  `corollary1_auxiliary_uniqueness`.
-/

public section

namespace Papers.arxiv_2110_15578

open MeasureTheory Set
open scoped ENNReal Interval

/-! ### 1. `ModeSeq2` Cauchy–Schwarz `ℓ¹` Helpers -/

private lemma invFreqSeq_sq_eq (k : ℕ) :
    ‖1 / Fourier.samarskiiIonkinFreq (k + 1)‖ ^ (2 : ℝ) =
      1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 := by
  have hpos := Fourier.samarskiiIonkinFreq_succ_pos k
  rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpos), Real.rpow_two, div_pow, one_pow]

private noncomputable def invFreqSeq : lp (fun _ : ℕ ↦ ℝ) 2 :=
  ⟨fun k : ℕ ↦ 1 / Fourier.samarskiiIonkinFreq (k + 1), memℓp_gen (by
    simpa only [ENNReal.toReal_ofNat, invFreqSeq_sq_eq] using
      Fourier.summable_one_div_samarskiiIonkinFreq_succ_sq)⟩

private lemma modeSeq2_cauchy_schwarz {T : ℝ} (w : ModeSeq2 T) :
    Summable (fun k : ℕ ↦ ‖w k‖ / Fourier.samarskiiIonkinFreq (k + 1)) ∧
      (∑' k : ℕ, ‖w k‖ / Fourier.samarskiiIonkinFreq (k + 1)) ≤
        Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) * ‖w‖ := by
  have hpq : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    simpa only [ENNReal.toReal_ofNat] using Real.HolderConjugate.two_two
  obtain ⟨hsum, hle⟩ := lp.tsum_mul_le_mul_norm hpq (lp.toNorm w) invFreqSeq
  have heq : (fun k : ℕ ↦ ‖lp.toNorm w k‖ * ‖invFreqSeq k‖) =
      fun k : ℕ ↦ ‖w k‖ / Fourier.samarskiiIonkinFreq (k + 1) := by
    ext k; have hpos := Fourier.samarskiiIonkinFreq_succ_pos k
    change ‖‖w k‖‖ * ‖1 / Fourier.samarskiiIonkinFreq (k + 1)‖ = _
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hpos), mul_one_div]
  have hni : ‖invFreqSeq‖ =
      Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) := by
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal), ENNReal.toReal_ofNat,
      ← Real.sqrt_eq_rpow]
    exact congrArg Real.sqrt (tsum_congr invFreqSeq_sq_eq)
  rw [heq] at hsum hle
  rw [lp.norm_toNorm (x := w), hni, mul_comm] at hle; exact ⟨hsum, hle⟩

/-- Summability of `‖w k‖ / λ_{k+1}` for any square-summable modal sequence `w : ModeSeq2 T`. -/
theorem ModeSeq2.summable_norm_div_freq {T : ℝ} (w : ModeSeq2 T) :
    Summable (fun k : ℕ ↦ ‖w k‖ / Fourier.samarskiiIonkinFreq (k + 1)) :=
  (modeSeq2_cauchy_schwarz w).1

/-- Cauchy–Schwarz `ℓ¹` bound on `∑' k, ‖w k‖ / λ_{k+1}` for `w : ModeSeq2 T`. -/
theorem ModeSeq2.tsum_norm_div_freq_le {T : ℝ} (w : ModeSeq2 T) :
    (∑' k : ℕ, ‖w k‖ / Fourier.samarskiiIonkinFreq (k + 1)) ≤
      Real.sqrt (∑' k : ℕ, 1 / (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) * ‖w‖ :=
  (modeSeq2_cauchy_schwarz w).2

/-! ### 2. Spatial $C^2$, Joint Space-Time Continuity, Boundary Values, and Midpoint Identity -/

namespace B2Space3

section SpatialRegularity

variable {T : ℝ}

/-- First spatial derivative of the `k`-th modal summand of `u ∈ B_{2,T}^3`. -/
noncomputable def modeTermDeriv1 (u : B2Space3 T) (β x : ℝ) (s : Set.Icc (0 : ℝ) T)
    (k : ℕ) : ℝ :=
  oddCoeff u k s * deriv (Fourier.samarskiiIonkinPrimal β (2 * k + 1)) x +
    evenCoeff u k s * deriv (Fourier.samarskiiIonkinPrimal β (2 * k + 2)) x

theorem modeTermDeriv1_def (u : B2Space3 T) (β x : ℝ) (s : Set.Icc (0 : ℝ) T) (k : ℕ) :
    modeTermDeriv1 u β x s k =
      oddCoeff u k s * deriv (Fourier.samarskiiIonkinPrimal β (2 * k + 1)) x +
        evenCoeff u k s * deriv (Fourier.samarskiiIonkinPrimal β (2 * k + 2)) x := by rfl

/-- Second spatial derivative of the `k`-th modal summand of `u ∈ B_{2,T}^3`. -/
noncomputable def modeTermDeriv2 (u : B2Space3 T) (β x : ℝ) (s : Set.Icc (0 : ℝ) T)
    (k : ℕ) : ℝ :=
  oddCoeff u k s * iteratedDeriv 2 (Fourier.samarskiiIonkinPrimal β (2 * k + 1)) x +
    evenCoeff u k s * iteratedDeriv 2 (Fourier.samarskiiIonkinPrimal β (2 * k + 2)) x

theorem modeTermDeriv2_def (u : B2Space3 T) (β x : ℝ) (s : Set.Icc (0 : ℝ) T) (k : ℕ) :
    modeTermDeriv2 u β x s k =
      oddCoeff u k s * iteratedDeriv 2 (Fourier.samarskiiIonkinPrimal β (2 * k + 1)) x +
        evenCoeff u k s * iteratedDeriv 2 (Fourier.samarskiiIonkinPrimal β (2 * k + 2)) x := by rfl

private lemma freq_succ_bounds (k : ℕ) :
    (1 : ℝ) ≤ Fourier.samarskiiIonkinFreq (k + 1) ∧
      Fourier.samarskiiIonkinFreq (k + 1) ≤ (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 ∧
      (1 : ℝ) ≤ (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 := by
  have h1 : (1 : ℝ) ≤ Fourier.samarskiiIonkinFreq (k + 1) := by
    rw [Fourier.samarskiiIonkinFreq_succ]; nlinarith [Nat.cast_nonneg (α := ℝ) k, Real.two_le_pi]
  exact ⟨h1, by nlinarith, by nlinarith⟩

private lemma abs_px_add_q_le_two (β : ℝ) {x : ℝ} (hx : |x| ≤ 2) :
    |Fourier.samarskiiIonkinP β * x + Fourier.samarskiiIonkinQ β| ≤
      2 * |Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β| := by
  have h1 := abs_add_le (Fourier.samarskiiIonkinP β * x) (Fourier.samarskiiIonkinQ β)
  rw [abs_mul] at h1; nlinarith [abs_nonneg (Fourier.samarskiiIonkinP β)]

private lemma mode_linear_abs_le (u : B2Space3 T) (s : Set.Icc (0 : ℝ) T) (k : ℕ)
    {a b M : ℝ} (ha : |a| ≤ M * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2)
    (hb : |b| ≤ M * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) :
    |oddCoeff u k s * a + evenCoeff u k s * b| ≤
      M * (‖oddModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1) +
        ‖evenModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1)) := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  have hlam_pos := Fourier.samarskiiIonkinFreq_succ_pos k
  have hodd : |oddCoeff u k s| ≤ ‖oddModes u k‖ / lam ^ 3 := by
    rw [oddCoeff_def, abs_div, abs_pow, abs_of_pos hlam_pos]
    exact div_le_div_of_nonneg_right (ContinuousMap.norm_coe_le_norm (oddModes u k) s)
      (by positivity)
  have heven : |evenCoeff u k s| ≤ ‖evenModes u k‖ / lam ^ 3 := by
    rw [evenCoeff_def, abs_div, abs_pow, abs_of_pos hlam_pos]
    exact div_le_div_of_nonneg_right (ContinuousMap.norm_coe_le_norm (evenModes u k) s)
      (by positivity)
  calc |oddCoeff u k s * a + evenCoeff u k s * b|
      ≤ |oddCoeff u k s| * |a| + |evenCoeff u k s| * |b| := by
        simpa only [abs_mul] using abs_add_le (oddCoeff u k s * a) (evenCoeff u k s * b)
    _ ≤ (‖oddModes u k‖ / lam ^ 3) * (M * lam ^ 2) +
          (‖evenModes u k‖ / lam ^ 3) * (M * lam ^ 2) := by gcongr
    _ = M * (‖oddModes u k‖ / lam + ‖evenModes u k‖ / lam) := by field_simp [hlam_pos.ne']

private lemma modeTerm_abs_le_two (u : B2Space3 T) (β : ℝ) {x : ℝ} (hx : |x| ≤ 2)
    (s : Set.Icc (0 : ℝ) T) (k : ℕ) :
    |modeTerm u β x s k| ≤ (2 * |Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β| + 1) *
      (‖oddModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1) +
        ‖evenModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1)) := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  let p := Fourier.samarskiiIonkinP β; let q := Fourier.samarskiiIonkinQ β
  have h1_sq : (1 : ℝ) ≤ lam ^ 2 := (freq_succ_bounds k).2.2
  have hM1 : (1 : ℝ) ≤ 2 * |p| + |q| + 1 := by linarith [abs_nonneg p, abs_nonneg q]
  rw [modeTerm_def]; refine mode_linear_abs_le u s k ?_ ?_
  · rw [Fourier.samarskiiIonkinPrimal_two_mul_add_one, abs_mul]
    have h0 := (mul_le_of_le_one_right (abs_nonneg _)
      (Real.abs_cos_le_one (lam * x))).trans (abs_px_add_q_le_two β hx)
    exact (le_mul_of_one_le_right (by positivity) h1_sq).trans
      (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg lam))
  · rw [Fourier.samarskiiIonkinPrimal_two_mul_add_two]
    exact ((Real.abs_sin_le_one (lam * x)).trans h1_sq).trans
      (le_mul_of_one_le_left (sq_nonneg lam) hM1)

private lemma modeTermDeriv1_abs_le_two (u : B2Space3 T) (β : ℝ) {x : ℝ} (hx : |x| ≤ 2)
    (s : Set.Icc (0 : ℝ) T) (k : ℕ) :
    |modeTermDeriv1 u β x s k| ≤
      (3 * |Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β| + 1) *
        (‖oddModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1) +
          ‖evenModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1)) := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  let p := Fourier.samarskiiIonkinP β; let q := Fourier.samarskiiIonkinQ β
  have ⟨_, hlam_sq, h1_sq⟩ := freq_succ_bounds k
  have hlam_pos := Fourier.samarskiiIonkinFreq_succ_pos k
  have hM1 : (1 : ℝ) ≤ 3 * |p| + |q| + 1 := by linarith [abs_nonneg p, abs_nonneg q]
  rw [modeTermDeriv1_def]; refine mode_linear_abs_le u s k ?_ ?_
  · rw [Fourier.deriv_samarskiiIonkinPrimal_two_mul_add_one]
    have h1 : |p * Real.cos (lam * x)| ≤ |p| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one (lam * x))
    have h2 : |(p * x + q) * lam * Real.sin (lam * x)| ≤ (2 * |p| + |q|) * lam := by
      rw [abs_mul, abs_mul, abs_of_pos hlam_pos]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one (lam * x))).trans
        (mul_le_mul_of_nonneg_right (abs_px_add_q_le_two β hx) hlam_pos.le)
    calc |p * Real.cos (lam * x) - (p * x + q) * lam * Real.sin (lam * x)|
        ≤ |p| + (2 * |p| + |q|) * lam := (abs_sub _ _).trans (add_le_add h1 h2)
      _ ≤ |p| * lam ^ 2 + (2 * |p| + |q|) * lam ^ 2 := add_le_add
          (le_mul_of_one_le_right (abs_nonneg _) h1_sq)
          (mul_le_mul_of_nonneg_left hlam_sq (by positivity))
      _ ≤ (3 * |p| + |q| + 1) * lam ^ 2 := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg lam)
  · rw [show 2 * k + 2 = 2 * (k + 1) by omega, Fourier.deriv_samarskiiIonkinPrimal_two_mul_succ,
      abs_mul, abs_of_pos hlam_pos]
    exact ((mul_le_of_le_one_right hlam_pos.le (Real.abs_cos_le_one (lam * x))).trans
      hlam_sq).trans (le_mul_of_one_le_left (sq_nonneg lam) hM1)

private lemma modeTermDeriv2_abs_le_two (u : B2Space3 T) (β : ℝ) {x : ℝ} (hx : |x| ≤ 2)
    (s : Set.Icc (0 : ℝ) T) (k : ℕ) :
    |modeTermDeriv2 u β x s k| ≤
      (4 * |Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β| + 1) *
        (‖oddModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1) +
          ‖evenModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1)) := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  let p := Fourier.samarskiiIonkinP β; let q := Fourier.samarskiiIonkinQ β
  have hlam_sq : lam ≤ lam ^ 2 := (freq_succ_bounds k).2.1
  have hlam_pos := Fourier.samarskiiIonkinFreq_succ_pos k
  have hM1 : (1 : ℝ) ≤ 4 * |p| + |q| + 1 := by linarith [abs_nonneg p, abs_nonneg q]
  rw [modeTermDeriv2_def]; refine mode_linear_abs_le u s k ?_ ?_
  · rw [Fourier.iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_add_one]
    have hpxq : |Fourier.samarskiiIonkinPrimal β (2 * k + 1) x| ≤ 2 * |p| + |q| := by
      rw [Fourier.samarskiiIonkinPrimal_two_mul_add_one, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_cos_le_one (lam * x))).trans (abs_px_add_q_le_two β hx)
    have h1 : |-lam ^ 2 * Fourier.samarskiiIonkinPrimal β (2 * k + 1) x| ≤
        (2 * |p| + |q|) * lam ^ 2 := by
      rw [abs_mul, abs_neg, abs_pow, abs_of_pos hlam_pos, mul_comm]
      exact mul_le_mul_of_nonneg_right hpxq (sq_nonneg lam)
    have h2 : |2 * p * lam * Fourier.samarskiiIonkinPrimal β (2 * (k + 1)) x| ≤
        2 * |p| * lam ^ 2 := by
      rw [Fourier.samarskiiIonkinPrimal_two_mul_succ, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hlam_pos]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one (lam * x))).trans
        (mul_le_mul_of_nonneg_left hlam_sq (by positivity))
    calc |-lam ^ 2 * Fourier.samarskiiIonkinPrimal β (2 * k + 1) x -
            2 * p * lam * Fourier.samarskiiIonkinPrimal β (2 * (k + 1)) x|
        ≤ (2 * |p| + |q|) * lam ^ 2 + 2 * |p| * lam ^ 2 := (abs_sub _ _).trans (add_le_add h1 h2)
      _ ≤ (4 * |p| + |q| + 1) * lam ^ 2 := by
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg lam)
  · rw [show 2 * k + 2 = 2 * (k + 1) by omega,
      Fourier.iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_succ,
      Fourier.samarskiiIonkinPrimal_two_mul_succ, abs_mul, abs_neg, abs_pow, abs_of_pos hlam_pos]
    exact (mul_le_of_le_one_right (sq_nonneg lam) (Real.abs_sin_le_one (lam * x))).trans
      (le_mul_of_one_le_left (sq_nonneg lam) hM1)

private lemma summable_modeTerm_bound (u : B2Space3 T) (C : ℝ) :
    Summable (fun k : ℕ ↦ C * (‖oddModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1) +
      ‖evenModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1))) :=
  ((ModeSeq2.summable_norm_div_freq (oddModes u)).add
    (ModeSeq2.summable_norm_div_freq (evenModes u))).mul_left C

private lemma continuous_mul_add_mul {α : Type*} [TopologicalSpace α] {f₁ g₁ f₂ g₂ : α → ℝ}
    (hf₁ : Continuous f₁) (hg₁ : Continuous g₁) (hf₂ : Continuous f₂) (hg₂ : Continuous g₂) :
    Continuous (fun x ↦ f₁ x * g₁ x + f₂ x * g₂ x) :=
  ((hf₁.mul hg₁).add (hf₂.mul hg₂)).congr fun _ ↦ by simp only [Pi.add_apply, Pi.mul_apply]

private lemma hasDerivAt_modeTerm (u : B2Space3 T) (β : ℝ) (s : Set.Icc (0 : ℝ) T)
    (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ modeTerm u β y s k) (modeTermDeriv1 u β x s k) x :=
  ((((((Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 1) 2).differentiable
    (by norm_num)).differentiableAt (x := x)).hasDerivAt.const_mul (oddCoeff u k s)).add
    ((((Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 2) 2).differentiable
      (by norm_num)).differentiableAt (x := x)).hasDerivAt.const_mul
      (evenCoeff u k s))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp only [modeTerm_def, Pi.add_apply]))

private lemma hasDerivAt_modeTermDeriv1 (u : B2Space3 T) (β : ℝ) (s : Set.Icc (0 : ℝ) T)
    (k : ℕ) (x : ℝ) :
    HasDerivAt (fun y ↦ modeTermDeriv1 u β y s k) (modeTermDeriv2 u β x s k) x := by
  have hd : ∀ n : ℕ, HasDerivAt (deriv (Fourier.samarskiiIonkinPrimal β n))
      (iteratedDeriv 2 (Fourier.samarskiiIonkinPrimal β n) x) x := fun n ↦ by
    have hdiff1 : Differentiable ℝ (deriv (Fourier.samarskiiIonkinPrimal β n)) := by
      simpa only [iteratedDeriv_one] using
        (Fourier.contDiff_samarskiiIonkinPrimal β n 2).differentiable_iteratedDeriv 1 (by norm_num)
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdiff1 x).hasDerivAt
  exact (((hd (2 * k + 1)).const_mul (oddCoeff u k s)).add
    ((hd (2 * k + 2)).const_mul (evenCoeff u k s))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp only [modeTermDeriv1_def, Pi.add_apply])

private lemma contDiffOn_two_of_hasDerivWithinAt_unit {y y' y'' : ℝ → ℝ}
    (hy' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y (y' x) (Set.Icc 0 1) x)
    (hy'' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt y' (y'' x) (Set.Icc 0 1) x)
    (hcont'' : ContinuousOn y'' (Set.Icc (0 : ℝ) 1)) :
    ContDiffOn ℝ 2 y (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc 0 1, derivWithin y (Set.Icc 0 1) x = y' x) ∧
      (∀ x ∈ Set.Icc 0 1, iteratedDerivWithin 2 y (Set.Icc 0 1) x = y'' x) := by
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hd1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, derivWithin y (Set.Icc 0 1) x = y' x :=
    fun x hx ↦ (hy' x hx).derivWithin (hs x hx)
  have hd2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, iteratedDerivWithin 2 y (Set.Icc 0 1) x = y'' x :=
    fun x hx ↦ by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
        derivWithin_congr hd1 (hd1 x hx)]
      exact (hy'' x hx).derivWithin (hs x hx)
  have hcy' : ContinuousOn y' (Set.Icc 0 1) := fun x hx ↦ (hy'' x hx).continuousWithinAt
  rw [show (2 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) from rfl,
    contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs]
  refine ⟨⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩, hd1, hd2⟩
  · interval_cases m
    · exact fun x hx ↦ by simpa using (hy' x hx).continuousWithinAt
    · exact hcy'.congr fun x hx ↦ by simp [iteratedDerivWithin_one, hd1 x hx]
    · exact hcont''.congr fun x hx ↦ hd2 x hx
  · interval_cases m
    · intro x hx; simpa using (hy' x hx).differentiableWithinAt
    · intro x hx; rw [iteratedDerivWithin_one]
      exact (hy'' x hx).differentiableWithinAt.congr hd1 (hd1 x hx)

private lemma eval_space_c2_bundle (u : B2Space3 T) (β : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ContDiffOn ℝ 2 (fun x ↦ eval u β x t) (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc 0 1, derivWithin (fun y ↦ eval u β y t) (Set.Icc 0 1) x =
        zeroMode u ⟨t, ht⟩ * deriv (Fourier.samarskiiIonkinPrimal β 0) x +
          ∑' k : ℕ, modeTermDeriv1 u β x ⟨t, ht⟩ k) ∧
      (∀ x ∈ Set.Icc 0 1, iteratedDerivWithin 2 (fun y ↦ eval u β y t) (Set.Icc 0 1) x =
        ∑' k : ℕ, modeTermDeriv2 u β x ⟨t, ht⟩ k) := by
  let s : Set.Icc (0 : ℝ) T := ⟨t, ht⟩
  let C1 := 3 * |Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β| + 1
  let C2 := 4 * |Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β| + 1
  have hbd1 : ∀ k y, y ∈ Set.Ioo (-1 : ℝ) 2 → ‖modeTermDeriv1 u β y s k‖ ≤ C1 *
      (‖oddModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1) +
        ‖evenModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1)) := fun k y hy ↦
    Real.norm_eq_abs _ ▸ modeTermDeriv1_abs_le_two u β (abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩)
      s k
  have hbd2 : ∀ k y, y ∈ Set.Ioo (-1 : ℝ) 2 → ‖modeTermDeriv2 u β y s k‖ ≤ C2 *
      (‖oddModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1) +
        ‖evenModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1)) := fun k y hy ↦
    Real.norm_eq_abs _ ▸ modeTermDeriv2_abs_le_two u β (abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩)
      s k
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hsum1 : Summable (fun k : ℕ ↦ modeTermDeriv1 u β 0 s k) :=
    Summable.of_norm_bounded (summable_modeTerm_bound u C1) fun k ↦ hbd1 k 0 h0_mem
  have hd_sum1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun y ↦ ∑' k : ℕ, modeTerm u β y s k)
      (∑' k : ℕ, modeTermDeriv1 u β x s k) x := fun x hx ↦
    hasDerivAt_tsum_of_isPreconnected (summable_modeTerm_bound u C1) isOpen_Ioo isPreconnected_Ioo
      (fun k y _ ↦ hasDerivAt_modeTerm u β s k y) hbd1 h0_mem (summable_modeTerm u β 0 s)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd_sum2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun y ↦ ∑' k : ℕ, modeTermDeriv1 u β y s k)
      (∑' k : ℕ, modeTermDeriv2 u β x s k) x := fun x hx ↦
    hasDerivAt_tsum_of_isPreconnected (summable_modeTerm_bound u C2) isOpen_Ioo isPreconnected_Ioo
      (fun k y _ ↦ hasDerivAt_modeTermDeriv1 u β s k y) hbd2 h0_mem hsum1
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd_zero : ∀ x : ℝ, HasDerivAt (fun y ↦ zeroMode u s * Fourier.samarskiiIonkinPrimal β 0 y)
      (zeroMode u s * deriv (Fourier.samarskiiIonkinPrimal β 0) x) x := fun x ↦
    (((Fourier.contDiff_samarskiiIonkinPrimal β 0 2).differentiable
      (by norm_num)).differentiableAt (x := x)).hasDerivAt.const_mul (zeroMode u s)
  have hd_zero' : ∀ x : ℝ, HasDerivAt
      (fun y ↦ zeroMode u s * deriv (Fourier.samarskiiIonkinPrimal β 0) y) 0 x := fun x ↦ by
    simp_rw [Fourier.deriv_samarskiiIonkinPrimal_zero]
    exact hasDerivAt_const x (zeroMode u s * Fourier.samarskiiIonkinP β)
  have hcont2 : ContinuousOn (fun x ↦ ∑' k : ℕ, modeTermDeriv2 u β x s k) (Set.Icc 0 1) :=
    continuousOn_tsum (fun k ↦ (continuous_mul_add_mul continuous_const
      ((Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 1) 2).continuous_iteratedDeriv 2 le_rfl)
      continuous_const
      ((Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 2) 2).continuous_iteratedDeriv 2
        le_rfl)).continuousOn) (summable_modeTerm_bound u C2)
      fun k x hx ↦ hbd2 k x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hbundle := contDiffOn_two_of_hasDerivWithinAt_unit
    (fun x hx ↦ (((hd_zero x).add (hd_sum1 x hx)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).hasDerivWithinAt)
    (fun x hx ↦ ((((hd_zero' x).add (hd_sum2 x hx)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (zero_add _)).hasDerivWithinAt)
    hcont2
  have heq : (fun y ↦ eval u β y t) = (fun y ↦ zeroMode u s * Fourier.samarskiiIonkinPrimal β 0 y) +
      fun y ↦ ∑' k : ℕ, modeTerm u β y s k :=
    funext fun y ↦ by simp only [Pi.add_apply, eval_of_mem_Icc u β y ht]; rfl
  rwa [← heq] at hbundle

/-- Spatial $C^2[0, 1]$ regularity of $x \mapsto u(x, t)$ for $u \in B_{2,T}^3$, $t \in [0, T]$. -/
theorem contDiffOn_two_eval_space (u : B2Space3 T) (β : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ContDiffOn ℝ 2 (fun x ↦ eval u β x t) (Set.Icc 0 1) :=
  (eval_space_c2_bundle u β ht).1

/-- Term-by-term first spatial derivative of `B2Space3.eval` on $[0, 1] \times [0, T]$. -/
theorem derivWithin_eval_space (u : B2Space3 T) (β : ℝ) {x t : ℝ} (hx : x ∈ Set.Icc 0 1)
    (ht : t ∈ Set.Icc 0 T) :
    derivWithin (fun y ↦ eval u β y t) (Set.Icc 0 1) x =
      zeroMode u ⟨t, ht⟩ * deriv (Fourier.samarskiiIonkinPrimal β 0) x +
        ∑' k : ℕ, modeTermDeriv1 u β x ⟨t, ht⟩ k :=
  (eval_space_c2_bundle u β ht).2.1 x hx

/-- Term-by-term second spatial derivative of `B2Space3.eval` on $[0, 1] \times [0, T]$. -/
theorem iteratedDerivWithin_two_eval_space (u : B2Space3 T) (β : ℝ) {x t : ℝ}
    (hx : x ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 T) :
    iteratedDerivWithin 2 (fun y ↦ eval u β y t) (Set.Icc 0 1) x =
      ∑' k : ℕ, modeTermDeriv2 u β x ⟨t, ht⟩ k :=
  (eval_space_c2_bundle u β ht).2.2 x hx

private lemma continuousOn_rectDomain_eval_like (u : B2Space3 T) (F : ℝ × ℝ → ℝ) (g0 : ℝ → ℝ)
    (hg0 : Continuous g0) (fOdd fEven : ℕ → ℝ → ℝ) (hfOdd : ∀ k, Continuous (fOdd k))
    (hfEven : ∀ k, Continuous (fEven k)) (C : ℝ)
    (hbd : ∀ k x, x ∈ Set.Icc (0 : ℝ) 1 → ∀ s : Set.Icc (0 : ℝ) T,
      |oddCoeff u k s * fOdd k x + evenCoeff u k s * fEven k x| ≤
        C * (‖oddModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1) +
          ‖evenModes u k‖ / Fourier.samarskiiIonkinFreq (k + 1)))
    (heq : ∀ p : ℝ × ℝ, p.1 ∈ Set.Icc (0 : ℝ) 1 → ∀ (ht : p.2 ∈ Set.Icc (0 : ℝ) T),
      F p = zeroMode u ⟨p.2, ht⟩ * g0 p.1 + ∑' k : ℕ,
        (oddCoeff u k ⟨p.2, ht⟩ * fOdd k p.1 + evenCoeff u k ⟨p.2, ht⟩ * fEven k p.1)) :
    ContinuousOn F (rectDomain T) := by
  by_cases hT : 0 ≤ T
  · let cl : ℝ → Set.Icc (0 : ℝ) T :=
      fun t ↦ ⟨max 0 (min T t), le_max_left _ _, max_le hT (min_le_left _ _)⟩
    have hcl : Continuous cl :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
    have hsum : ContinuousOn (fun p : ℝ × ℝ ↦ ∑' k : ℕ,
        (oddCoeff u k (cl p.2) * fOdd k p.1 + evenCoeff u k (cl p.2) * fEven k p.1))
        (rectDomain T) := by
      refine continuousOn_tsum (fun k ↦ Continuous.continuousOn ?_)
        (summable_modeTerm_bound u C) fun k p hp ↦ ?_
      · simp only [oddCoeff_def, evenCoeff_def]
        exact continuous_mul_add_mul
          (((oddModes u k).continuous.comp (hcl.comp continuous_snd)).div_const _)
          ((hfOdd k).comp continuous_fst)
          (((evenModes u k).continuous.comp (hcl.comp continuous_snd)).div_const _)
          ((hfEven k).comp continuous_fst)
      · rw [mem_rectDomain] at hp; rw [Real.norm_eq_abs]; exact hbd k p.1 hp.1 (cl p.2)
    have h0 : Continuous (fun p : ℝ × ℝ ↦ zeroMode u (cl p.2) * g0 p.1) :=
      (((zeroMode u).continuous.comp (hcl.comp continuous_snd)).mul
        (hg0.comp continuous_fst)).congr fun _ ↦ by simp only [Pi.mul_apply, Function.comp_apply]
    refine (h0.continuousOn.add hsum).congr fun p hp ↦ ?_
    rw [mem_rectDomain] at hp
    have hcl_eq : cl p.2 = ⟨p.2, hp.2⟩ := by
      ext; dsimp [cl]; rw [min_eq_right hp.2.2, max_eq_right hp.2.1]
    simp only [Pi.add_apply]; rw [heq p hp.1 hp.2, hcl_eq]
  · rw [rectDomain_def, Set.Icc_eq_empty hT, Set.prod_empty]; exact continuousOn_empty _

/-- Joint space-time continuity of `B2Space3.eval` on $D_T = [0, 1] \times [0, T]$. -/
theorem continuousOn_eval (u : B2Space3 T) (β : ℝ) :
    ContinuousOn (Function.uncurry (eval u β)) (rectDomain T) :=
  continuousOn_rectDomain_eval_like u (Function.uncurry (eval u β))
    (Fourier.samarskiiIonkinPrimal β 0) (Fourier.contDiff_samarskiiIonkinPrimal β 0 0).continuous
    (fun k ↦ Fourier.samarskiiIonkinPrimal β (2 * k + 1))
    (fun k ↦ Fourier.samarskiiIonkinPrimal β (2 * k + 2))
    (fun k ↦ (Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 1) 0).continuous)
    (fun k ↦ (Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 2) 0).continuous)
    (2 * |Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β| + 1)
    (fun k x hx s ↦ by simpa only [modeTerm_def] using
      modeTerm_abs_le_two u β (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) s k)
    (fun p _ ht ↦ by
      change eval u β p.1 p.2 = _; rw [eval_of_mem_Icc u β p.1 ht]; simp only [modeTerm_def])

/-- Joint space-time continuity of the first spatial derivative of `B2Space3.eval` on $D_T$. -/
theorem continuousOn_derivWithin_eval_space (u : B2Space3 T) (β : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      derivWithin (fun x ↦ eval u β x p.2) (Set.Icc 0 1) p.1) (rectDomain T) :=
  continuousOn_rectDomain_eval_like u
    (fun p ↦ derivWithin (fun x ↦ eval u β x p.2) (Set.Icc 0 1) p.1)
    (deriv (Fourier.samarskiiIonkinPrimal β 0))
    ((Fourier.contDiff_samarskiiIonkinPrimal β 0 1).continuous_deriv le_rfl)
    (fun k ↦ deriv (Fourier.samarskiiIonkinPrimal β (2 * k + 1)))
    (fun k ↦ deriv (Fourier.samarskiiIonkinPrimal β (2 * k + 2)))
    (fun k ↦ (Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 1) 1).continuous_deriv le_rfl)
    (fun k ↦ (Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 2) 1).continuous_deriv le_rfl)
    (3 * |Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β| + 1)
    (fun k x hx s ↦ by simpa only [modeTermDeriv1_def] using
      modeTermDeriv1_abs_le_two u β (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) s k)
    (fun p hx ht ↦ by rw [derivWithin_eval_space u β hx ht]; simp only [modeTermDeriv1_def])

/-- Joint space-time continuity of the second spatial derivative of `B2Space3.eval` on $D_T$. -/
theorem continuousOn_iteratedDerivWithin_two_eval_space (u : B2Space3 T) (β : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      iteratedDerivWithin 2 (fun x ↦ eval u β x p.2) (Set.Icc 0 1) p.1) (rectDomain T) :=
  continuousOn_rectDomain_eval_like u
    (fun p ↦ iteratedDerivWithin 2 (fun x ↦ eval u β x p.2) (Set.Icc 0 1) p.1)
    (fun _ ↦ 0) continuous_const
    (fun k ↦ iteratedDeriv 2 (Fourier.samarskiiIonkinPrimal β (2 * k + 1)))
    (fun k ↦ iteratedDeriv 2 (Fourier.samarskiiIonkinPrimal β (2 * k + 2)))
    (fun k ↦ (Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 1) 2).continuous_iteratedDeriv 2
      le_rfl)
    (fun k ↦ (Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 2) 2).continuous_iteratedDeriv 2
      le_rfl)
    (4 * |Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β| + 1)
    (fun k x hx s ↦ by simpa only [modeTermDeriv2_def] using
      modeTermDeriv2_abs_le_two u β (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) s k)
    (fun p hx ht ↦ by
      rw [iteratedDerivWithin_two_eval_space u β hx ht, mul_zero, zero_add]
      simp only [modeTermDeriv2_def])

/-- Nonlocal boundary condition $u(0, t) = \beta u(1, t)$ for $u \in B_{2,T}^3$, $\beta \ne -1$. -/
theorem eval_zero_eq_beta_mul_one (u : B2Space3 T) {β : ℝ} (hβ : β ≠ -1) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) : eval u β 0 t = β * eval u β 1 t := by
  rw [eval_of_mem_Icc u β 0 ht, eval_of_mem_Icc u β 1 ht]
  have hm : ∀ k : ℕ, modeTerm u β 0 ⟨t, ht⟩ k = β * modeTerm u β 1 ⟨t, ht⟩ k := fun k ↦ by
    simp only [modeTerm_def]
    rw [Fourier.samarskiiIonkinPrimal_zero_eq_beta_mul_one hβ (2 * k + 1),
      Fourier.samarskiiIonkinPrimal_zero_eq_beta_mul_one hβ (2 * k + 2)]; ring
  simp_rw [hm, tsum_mul_left, Fourier.samarskiiIonkinPrimal_zero_eq_beta_mul_one hβ 0]; ring

/-- Periodic spatial derivative boundary condition $u_x(0, t) = u_x(1, t)$ for $u \in B_{2,T}^3$. -/
theorem derivWithin_eval_zero_eq_one (u : B2Space3 T) (β : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    derivWithin (fun x ↦ eval u β x t) (Set.Icc 0 1) 0 =
      derivWithin (fun x ↦ eval u β x t) (Set.Icc 0 1) 1 := by
  rw [derivWithin_eval_space u β ⟨le_rfl, zero_le_one⟩ ht,
    derivWithin_eval_space u β ⟨zero_le_one, le_rfl⟩ ht,
    Fourier.deriv_samarskiiIonkinPrimal_zero_eq_one β 0]
  congr 1; refine tsum_congr fun k ↦ ?_
  simp only [modeTermDeriv1_def, Fourier.deriv_samarskiiIonkinPrimal_zero_eq_one β (2 * k + 1),
    Fourier.deriv_samarskiiIonkinPrimal_zero_eq_one β (2 * k + 2)]

/-- Midpoint second spatial derivative identity for $u \in B_{2,T}^3$:
$u_{xx}(1/2, t) = -\frac{1}{2} \sum_{k=0}^\infty (-1)^{k+1} \lambda_{k+1}^2 u_{2k+1}(t)$. -/
theorem iteratedDerivWithin_two_eval_half (u : B2Space3 T) {β : ℝ} (hβ : β ≠ -1) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    iteratedDerivWithin 2 (fun x ↦ eval u β x t) (Set.Icc 0 1) (1 / 2) =
      -(1 / 2) * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
        oddCoeff u k ⟨t, ht⟩ := by
  rw [iteratedDerivWithin_two_eval_space u β ⟨by norm_num, by norm_num⟩ ht]
  have hm : ∀ k : ℕ, modeTermDeriv2 u β (1 / 2) ⟨t, ht⟩ k =
      -(1 / 2) * ((-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
        oddCoeff u k ⟨t, ht⟩) := fun k ↦ by
    simp only [modeTermDeriv2_def]
    rw [Fourier.iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_add_one_half hβ k,
      show 2 * k + 2 = 2 * (k + 1) by omega,
      Fourier.iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_succ_half β k]; ring
  simp_rw [hm, tsum_mul_left]

end SpatialRegularity

end B2Space3

/-! ### 3. Two-Step Spatial Integration by Parts and Lemma 3 -/

private lemma hasDerivAt_cos_freq' (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (a * t)) (-a * Real.sin (a * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul a).cos

private lemma hasDerivAt_sin_freq' (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (a * Real.cos (a * x)) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).const_mul a).sin

private lemma dual_two_ibp_identity {β : ℝ} {v : ℝ → ℝ} (hv : ContDiffOn ℝ 2 v (Set.Icc 0 1))
    (n : ℕ) :
    Fourier.samarskiiIonkinCoeff β (iteratedDerivWithin 2 v (Set.Icc 0 1)) n =
      (Fourier.samarskiiIonkinDual β n 1 * derivWithin v (Set.Icc 0 1) 1 -
          Fourier.samarskiiIonkinDual β n 0 * derivWithin v (Set.Icc 0 1) 0) -
        (deriv (Fourier.samarskiiIonkinDual β n) 1 * v 1 -
          deriv (Fourier.samarskiiIonkinDual β n) 0 * v 0) +
        ∫ x in (0 : ℝ)..1, v x * iteratedDeriv 2 (Fourier.samarskiiIonkinDual β n) x := by
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  let y := Fourier.samarskiiIonkinDual β n
  have hyC2 : ContDiff ℝ 2 y := Fourier.contDiff_samarskiiIonkinDual β n 2
  have hv_d1 : ∀ x ∈ [[(0 : ℝ), 1]],
      HasDerivWithinAt v (derivWithin v (Set.Icc 0 1) x) [[(0 : ℝ), 1]] x := fun x hx ↦ by
    rw [uIcc_of_le zero_le_one] at hx ⊢
    exact ((hv.of_le (by norm_num)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hv_d2 : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivWithinAt (derivWithin v (Set.Icc 0 1))
      (iteratedDerivWithin 2 v (Set.Icc 0 1) x) [[(0 : ℝ), 1]] x := fun x hx ↦ by
    rw [uIcc_of_le zero_le_one] at hx ⊢
    have hd : DifferentiableOn ℝ (derivWithin v (Set.Icc 0 1)) (Set.Icc 0 1) := by
      simpa only [iteratedDerivWithin_one] using
        hv.differentiableOn_iteratedDerivWithin (by norm_num : ((1 : ℕ) : WithTop ℕ∞) < 2) hs
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
    exact (hd x hx).hasDerivWithinAt
  have hy_d1 : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivWithinAt y (deriv y x) [[(0 : ℝ), 1]] x :=
    fun x _ ↦
      ((hyC2.differentiable (by norm_num)).differentiableAt (x := x)).hasDerivAt.hasDerivWithinAt
  have hy_d2 : ∀ x ∈ [[(0 : ℝ), 1]],
      HasDerivWithinAt (deriv y) (iteratedDeriv 2 y x) [[(0 : ℝ), 1]] x := fun x _ ↦ by
    have hd : Differentiable ℝ (deriv y) := by
      simpa only [iteratedDeriv_one] using hyC2.differentiable_iteratedDeriv 1 (by norm_num)
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (hd x).hasDerivAt.hasDerivWithinAt
  have hv1_int : IntervalIntegrable (derivWithin v (Set.Icc 0 1)) volume 0 1 := by
    have hc : ContinuousOn (derivWithin v (Set.Icc 0 1)) (Set.Icc 0 1) := by
      simpa only [iteratedDerivWithin_one] using
        hv.continuousOn_iteratedDerivWithin (by norm_num : ((1 : ℕ) : WithTop ℕ∞) ≤ 2) hs
    exact (hc.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hv2_int : IntervalIntegrable (iteratedDerivWithin 2 v (Set.Icc 0 1)) volume 0 1 :=
    ((hv.continuousOn_iteratedDerivWithin le_rfl hs).mono
      (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hy_d1 hv_d2 ((hyC2.continuous_deriv (by norm_num)).intervalIntegrable 0 1) hv2_int
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    hy_d2 hv_d1 ((hyC2.continuous_iteratedDeriv 2 le_rfl).intervalIntegrable 0 1) hv1_int
  have hL : Fourier.samarskiiIonkinCoeff β (iteratedDerivWithin 2 v (Set.Icc 0 1)) n =
      ∫ x in (0 : ℝ)..1, y x * iteratedDerivWithin 2 v (Set.Icc 0 1) x := by
    rw [Fourier.samarskiiIonkinCoeff_def]
    exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hR : ∫ x in (0 : ℝ)..1, iteratedDeriv 2 y x * v x =
      ∫ x in (0 : ℝ)..1, v x * iteratedDeriv 2 y x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hL, hibp1, hibp2, hR]; ring

/-- Zero-mode spatial IBP on $[0, 1]$ for $v \in C^2[0, 1]$ with $v'(0) = v'(1)$. -/
theorem samarskiiIonkinCoeff_iteratedDerivWithin_two_zero {β : ℝ} {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Set.Icc 0 1))
    (hb1 : derivWithin v (Set.Icc 0 1) 0 = derivWithin v (Set.Icc 0 1) 1) :
    Fourier.samarskiiIonkinCoeff β (iteratedDerivWithin 2 v (Set.Icc 0 1)) 0 = 0 := by
  have hy : Fourier.samarskiiIonkinDual β 0 = fun _ ↦ (2 : ℝ) :=
    funext (Fourier.samarskiiIonkinDual_zero β)
  have hdy : deriv (Fourier.samarskiiIonkinDual β 0) = fun _ ↦ 0 := by
    ext x; rw [hy, deriv_const']
  have hddy : iteratedDeriv 2 (Fourier.samarskiiIonkinDual β 0) = fun _ ↦ 0 := by
    ext x; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hdy,
      deriv_const']
  rw [dual_two_ibp_identity hv 0, hddy, hdy, hy]
  dsimp only; rw [hb1]; simp only [mul_zero, sub_self, intervalIntegral.integral_zero]; ring

/-- Odd-mode spatial IBP on $[0, 1]$ for $v \in C^2[0, 1]$ with $v'(0) = v'(1)$. -/
theorem samarskiiIonkinCoeff_iteratedDerivWithin_two_odd {β : ℝ} {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Set.Icc 0 1))
    (hb1 : derivWithin v (Set.Icc 0 1) 0 = derivWithin v (Set.Icc 0 1) 1) (k : ℕ) :
    Fourier.samarskiiIonkinCoeff β (iteratedDerivWithin 2 v (Set.Icc 0 1)) (2 * k + 1) =
      -(Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
        Fourier.samarskiiIonkinCoeff β v (2 * k + 1) := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  have hy : Fourier.samarskiiIonkinDual β (2 * k + 1) = fun x ↦ 4 * Real.cos (lam * x) :=
    funext (Fourier.samarskiiIonkinDual_two_mul_add_one β k)
  have hdy_fn : deriv (Fourier.samarskiiIonkinDual β (2 * k + 1)) =
      fun x ↦ -4 * lam * Real.sin (lam * x) := by
    ext x; rw [hy]; exact (((hasDerivAt_cos_freq' lam x).const_mul 4).congr_deriv (by ring)).deriv
  have hddy_fn : iteratedDeriv 2 (Fourier.samarskiiIonkinDual β (2 * k + 1)) =
      fun x ↦ -lam ^ 2 * Fourier.samarskiiIonkinDual β (2 * k + 1) x := by
    ext x; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hdy_fn, hy]
    exact (((hasDerivAt_sin_freq' lam x).const_mul (-4 * lam)).congr_deriv (by ring)).deriv
  rw [dual_two_ibp_identity hv (2 * k + 1), hdy_fn, hddy_fn]
  have hy0 : Fourier.samarskiiIonkinDual β (2 * k + 1) 0 = 4 := by
    simp [Fourier.samarskiiIonkinDual_two_mul_add_one]
  have hy1 : Fourier.samarskiiIonkinDual β (2 * k + 1) 1 = 4 := by
    simp [Fourier.samarskiiIonkinDual_two_mul_add_one]
  have hint : ∫ x in (0 : ℝ)..1, v x * (-lam ^ 2 * Fourier.samarskiiIonkinDual β (2 * k + 1) x) =
      -lam ^ 2 * Fourier.samarskiiIonkinCoeff β v (2 * k + 1) := by
    rw [Fourier.samarskiiIonkinCoeff_def, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  have hsin : Real.sin lam = 0 := Fourier.sin_samarskiiIonkinFreq (k + 1)
  rw [hy0, hy1, hb1, hint]; dsimp only
  rw [mul_zero, mul_one, Real.sin_zero, hsin]; ring

/-- Even-mode spatial IBP on $[0, 1]$ for $v \in C^2[0, 1]$ with $v(0) = \beta v(1)$
($\beta \ne -1$). -/
theorem samarskiiIonkinCoeff_iteratedDerivWithin_two_even {β : ℝ} (hβ : β ≠ -1) {v : ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 v (Set.Icc 0 1)) (hb0 : v 0 = β * v 1) (k : ℕ) :
    Fourier.samarskiiIonkinCoeff β (iteratedDerivWithin 2 v (Set.Icc 0 1)) (2 * k + 2) =
      -(Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 * Fourier.samarskiiIonkinCoeff β v (2 * k + 2) -
        2 * Fourier.samarskiiIonkinP β * Fourier.samarskiiIonkinFreq (k + 1) *
          Fourier.samarskiiIonkinCoeff β v (2 * k + 1) := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  let p := Fourier.samarskiiIonkinP β; let q := Fourier.samarskiiIonkinQ β
  have hy : Fourier.samarskiiIonkinDual β (2 * k + 2) =
      fun x ↦ 4 * (1 - q - p * x) * Real.sin (lam * x) :=
    funext (Fourier.samarskiiIonkinDual_two_mul_add_two β k)
  have hdy_fn : deriv (Fourier.samarskiiIonkinDual β (2 * k + 2)) =
      fun x ↦ -4 * p * Real.sin (lam * x) + 4 * (1 - q - p * x) * lam * Real.cos (lam * x) := by
    ext x; rw [hy]
    have hw : HasDerivAt (fun t : ℝ ↦ 4 * (1 - q - p * t)) (-4 * p) x :=
      ((((hasDerivAt_id x).const_mul p).const_sub (1 - q)).const_mul 4).congr_deriv (by ring)
    exact ((hw.mul (hasDerivAt_sin_freq' lam x)).congr_deriv (by ring)).deriv
  have hddy_fn : iteratedDeriv 2 (Fourier.samarskiiIonkinDual β (2 * k + 2)) = fun x ↦
      -lam ^ 2 * Fourier.samarskiiIonkinDual β (2 * k + 2) x -
        2 * p * lam * Fourier.samarskiiIonkinDual β (2 * k + 1) x := by
    ext x; rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hdy_fn, hy,
      Fourier.samarskiiIonkinDual_two_mul_add_one]
    have h1 := (hasDerivAt_sin_freq' lam x).const_mul (-4 * p)
    have hw : HasDerivAt (fun t : ℝ ↦ 4 * (1 - q - p * t) * lam) (-4 * p * lam) x :=
      (((((hasDerivAt_id x).const_mul p).const_sub (1 - q)).const_mul 4).mul_const lam
        ).congr_deriv (by ring)
    exact ((h1.add (hw.mul (hasDerivAt_cos_freq' lam x))).congr_deriv (by ring)).deriv
  rw [dual_two_ibp_identity hv (2 * k + 2), hdy_fn, hddy_fn]
  have hy0 : Fourier.samarskiiIonkinDual β (2 * k + 2) 0 = 0 := by
    simp [Fourier.samarskiiIonkinDual_two_mul_add_two]
  have hy1 : Fourier.samarskiiIonkinDual β (2 * k + 2) 1 = 0 := by
    simp [Fourier.samarskiiIonkinDual_two_mul_add_two]
  have hbd_val : (fun x ↦ -4 * p * Real.sin (lam * x) +
        4 * (1 - q - p * x) * lam * Real.cos (lam * x)) 1 * v 1 -
      (fun x ↦ -4 * p * Real.sin (lam * x) +
        4 * (1 - q - p * x) * lam * Real.cos (lam * x)) 0 * v 0 = 0 := by
    have hsin : Real.sin lam = 0 := Fourier.sin_samarskiiIonkinFreq (k + 1)
    have hcos : Real.cos lam = 1 := Fourier.cos_samarskiiIonkinFreq (k + 1)
    have hpq : p + 2 * q = 1 := Fourier.samarskiiIonkinP_add_two_mul_samarskiiIonkinQ hβ
    have hq : q = β * (p + q) := Fourier.samarskiiIonkinQ_eq_beta_mul_add hβ
    have hrel : (1 - q - p) - (1 - q) * β = 0 := by linear_combination (β - 1) * hpq + hq
    dsimp only
    calc (-4 * p * Real.sin (lam * 1) + 4 * (1 - q - p * 1) * lam * Real.cos (lam * 1)) * v 1 -
          (-4 * p * Real.sin (lam * 0) +
            4 * (1 - q - p * 0) * lam * Real.cos (lam * 0)) * v 0
        = 4 * lam * v 1 * ((1 - q - p) - (1 - q) * β) := by
          rw [mul_one, mul_zero, hsin, hcos, Real.sin_zero, Real.cos_zero, hb0]; ring
      _ = 0 := by rw [hrel, mul_zero]
  have hv_int : IntervalIntegrable v volume 0 1 :=
    (hv.continuousOn.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hY2 : ContinuousOn (Fourier.samarskiiIonkinDual β (2 * k + 2)) [[(0 : ℝ), 1]] :=
    (Fourier.contDiff_samarskiiIonkinDual β (2 * k + 2) 0).continuous.continuousOn
  have hY1 : ContinuousOn (Fourier.samarskiiIonkinDual β (2 * k + 1)) [[(0 : ℝ), 1]] :=
    (Fourier.contDiff_samarskiiIonkinDual β (2 * k + 1) 0).continuous.continuousOn
  have hint : ∫ x in (0 : ℝ)..1, v x * (-lam ^ 2 * Fourier.samarskiiIonkinDual β (2 * k + 2) x -
        2 * p * lam * Fourier.samarskiiIonkinDual β (2 * k + 1) x) =
      -lam ^ 2 * Fourier.samarskiiIonkinCoeff β v (2 * k + 2) -
        2 * p * lam * Fourier.samarskiiIonkinCoeff β v (2 * k + 1) := by
    have hrew : (fun x ↦ v x * (-lam ^ 2 * Fourier.samarskiiIonkinDual β (2 * k + 2) x -
          2 * p * lam * Fourier.samarskiiIonkinDual β (2 * k + 1) x)) =
        fun x ↦ -lam ^ 2 * (v x * Fourier.samarskiiIonkinDual β (2 * k + 2) x) -
          (2 * p * lam) * (v x * Fourier.samarskiiIonkinDual β (2 * k + 1) x) := by ext x; ring
    rw [hrew, intervalIntegral.integral_sub ((hv_int.mul_continuousOn hY2).const_mul _)
      ((hv_int.mul_continuousOn hY1).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← Fourier.samarskiiIonkinCoeff_def,
      ← Fourier.samarskiiIonkinCoeff_def]
  rw [hy0, hy1, hbd_val, hint]; ring

private lemma intervalIntegrable_unit_rect_mul_dual {T β : ℝ} (U : ℝ → ℝ → ℝ)
    (hU : ContinuousOn (fun p : ℝ × ℝ ↦ U p.1 p.2) (rectDomain T)) (n : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun x ↦ U x t * Fourier.samarskiiIonkinDual β n x) volume 0 1 := by
  rw [rectDomain_def] at hU
  have hUx := hU.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht⟩
  have hY : ContinuousOn (Fourier.samarskiiIonkinDual β n) (Set.Icc 0 1) :=
    (Fourier.contDiff_samarskiiIonkinDual β n 0).continuous.continuousOn
  exact (((hUx.mul hY).congr fun _ _ ↦ by simp only [Pi.mul_apply, Function.comp_apply,
    id_eq]).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable

private lemma coeff_boundary_eq {δ : ℝ} (β : ℝ) {u₀ uT rhs : ℝ → ℝ}
    (hu₀ : ContinuousOn u₀ (Set.Icc 0 1)) (huT : ContinuousOn uT (Set.Icc 0 1))
    (hbd : ∀ x ∈ Set.Icc 0 1, u₀ x + δ * uT x = rhs x) (n : ℕ) :
    Fourier.samarskiiIonkinCoeff β u₀ n + δ * Fourier.samarskiiIonkinCoeff β uT n =
      Fourier.samarskiiIonkinCoeff β rhs n := by
  have hY : ContinuousOn (Fourier.samarskiiIonkinDual β n) (Set.Icc 0 1) :=
    (Fourier.contDiff_samarskiiIonkinDual β n 0).continuous.continuousOn
  have h0 : IntervalIntegrable (fun x ↦ u₀ x * Fourier.samarskiiIonkinDual β n x) volume 0 1 :=
    (((hu₀.mul hY).congr fun _ _ ↦ by simp only [Pi.mul_apply]).mono
      (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  have hT : IntervalIntegrable (fun x ↦ uT x * Fourier.samarskiiIonkinDual β n x) volume 0 1 :=
    (((huT.mul hY).congr fun _ _ ↦ by simp only [Pi.mul_apply]).mono
      (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
  rw [Fourier.samarskiiIonkinCoeff_def, Fourier.samarskiiIonkinCoeff_def,
    Fourier.samarskiiIonkinCoeff_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add h0 (hT.const_mul δ)]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx; rw [← hbd x hx]; ring

private lemma intervalIntegrable_greenMode_mul {δ₁ δ₂ T : ℝ} (k : ℕ)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun τ ↦ greenMode δ₁ δ₂ T k t τ * g τ) volume 0 T := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  let base : ℝ → ℝ := fun τ ↦ -(1 / (rhoMode δ₁ δ₂ T k * lam)) *
    (δ₁ * Real.sin (lam * (T - τ)) * Real.cos (lam * t) +
      δ₂ * Real.cos (lam * (T - τ)) * Real.sin (lam * t) + δ₁ * δ₂ * Real.sin (lam * (t - τ)))
  have hc1 : Continuous (fun τ ↦ base τ + (1 / lam) * Real.sin (lam * (t - τ))) := by fun_prop
  have hc2 : Continuous base := by fun_prop
  have h1 : IntervalIntegrable (fun τ ↦ (base τ + (1 / lam) * Real.sin (lam * (t - τ))) * g τ)
      volume 0 t :=
    (((hc1.continuousOn.mul hg).congr fun _ _ ↦ by simp only [Pi.mul_apply]).mono
      (by rw [uIcc_of_le ht.1]; exact fun _ h ↦ ⟨h.1, h.2.trans ht.2⟩)).intervalIntegrable
  have h2 : IntervalIntegrable (fun τ ↦ base τ * g τ) volume t T :=
    (((hc2.continuousOn.mul hg).congr fun _ _ ↦ by simp only [Pi.mul_apply]).mono
      (by rw [uIcc_of_le ht.2]; exact fun _ h ↦ ⟨ht.1.trans h.1, h.2⟩)).intervalIntegrable
  refine (h1.congr_uIoo fun τ hτ ↦ ?_).trans (h2.congr_uIoo fun τ hτ ↦ ?_)
  · rw [uIoo_of_le ht.1] at hτ; rw [greenMode_of_lt δ₁ δ₂ T k hτ.2]
  · rw [uIoo_of_le ht.2] at hτ; rw [greenMode_of_le δ₁ δ₂ T k hτ.1.le]

/-- Modal projection lemma: every classical solution `(u, a)` of the auxiliary inverse boundary
value problem satisfies the Volterra–Green modal integral system for all $t \in [0, T]$. -/
theorem lemma3_modal_system {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f u : ℝ → ℝ → ℝ} {a : ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1)
    (hf : ContinuousOn (Function.uncurry f) (rectDomain T))
    (haux : IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f u a) :
    ∀ t ∈ Set.Icc 0 T,
      Fourier.samarskiiIonkinCoeff β (fun x ↦ u x t) 0 =
        zeroModalRHS T δ₁ δ₂ β φ ψ f u a t ∧
      (∀ k : ℕ, Fourier.samarskiiIonkinCoeff β (fun x ↦ u x t) (2 * k + 1) =
        oddModalRHS T δ₁ δ₂ β φ ψ f u a k t) ∧
      (∀ k : ℕ, Fourier.samarskiiIonkinCoeff β (fun x ↦ u x t) (2 * k + 2) =
        evenModalRHS T δ₁ δ₂ β φ ψ f u a k t) := by
  rcases condC1_iff.mp hc1 with ⟨hδ₁, hδ₂, _⟩
  rcases isAuxiliarySolution_iff.mp haux with ⟨huC2, ha, hpde, hinit, hb0, hb1, _⟩
  rcases isClassicalSpaceTimeC2_iff.mp huC2 with ⟨hu_cont, hu_xC2, _, _, huxx_cont, hut_cont, _⟩
  let c : ℕ → ℝ → ℝ := fun n t ↦ Fourier.samarskiiIonkinCoeff β (fun x ↦ u x t) n
  have hY : ∀ n : ℕ, ContinuousOn (Fourier.samarskiiIonkinDual β n) (Set.Icc 0 1) := fun n ↦
    (Fourier.contDiff_samarskiiIonkinDual β n 0).continuous.continuousOn
  have hy_C2 : ∀ n : ℕ, ContDiffOn ℝ 2 (c n) (Set.Icc 0 T) := fun n ↦ by
    simpa only [c, Fourier.samarskiiIonkinCoeff_def] using
      contDiffOn_two_integral_mul_right hT huC2 (hY n)
  have hy_bc1 : ∀ n : ℕ, c n 0 + δ₁ * c n T = Fourier.samarskiiIonkinCoeff β φ n := fun n ↦ by
    rw [rectDomain_def] at hu_cont
    have hu0 : ContinuousOn (fun x ↦ u x 0) (Set.Icc 0 1) :=
      hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ⟨le_rfl, hT.le⟩⟩
    have huT : ContinuousOn (fun x ↦ u x T) (Set.Icc 0 1) :=
      hu_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ⟨hT.le, le_rfl⟩⟩
    exact coeff_boundary_eq β hu0 huT (fun x hx ↦ (hinit x hx).1) n
  have hy_bc2 : ∀ n : ℕ, derivWithin (c n) (Set.Icc 0 T) 0 +
      δ₂ * derivWithin (c n) (Set.Icc 0 T) T = Fourier.samarskiiIonkinCoeff β ψ n := fun n ↦ by
    simp_rw [c, Fourier.samarskiiIonkinCoeff_def,
      derivWithin_integral_mul_right hT huC2 (hY n) ⟨le_rfl, hT.le⟩,
      derivWithin_integral_mul_right hT huC2 (hY n) ⟨hT.le, le_rfl⟩]
    rw [rectDomain_def] at hut_cont
    have hut0 : ContinuousOn (fun x ↦ derivWithin (fun s ↦ u x s) (Set.Icc 0 T) 0)
        (Set.Icc 0 1) :=
      hut_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ⟨le_rfl, hT.le⟩⟩
    have hutT : ContinuousOn (fun x ↦ derivWithin (fun s ↦ u x s) (Set.Icc 0 T) T)
        (Set.Icc 0 1) :=
      hut_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ⟨hT.le, le_rfl⟩⟩
    simpa only [Fourier.samarskiiIonkinCoeff_def] using
      coeff_boundary_eq β hut0 hutT (fun x hx ↦ (hinit x hx).2) n
  have hy_ode : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 2 (c n) (Set.Icc 0 T) t =
      Fourier.samarskiiIonkinCoeff β (iteratedDerivWithin 2 (fun x ↦ u x t) (Set.Icc 0 1)) n +
        modalForcing β f u a n t := fun n t ht ↦ by
    simp only [c, Fourier.samarskiiIonkinCoeff_def,
      iteratedDerivWithin_two_integral_mul_right hT huC2 (hY n) ht, modalForcing_def]
    have huxx_i := intervalIntegrable_unit_rect_mul_dual (β := β)
      (fun x s ↦ iteratedDerivWithin 2 (fun r ↦ u r s) (Set.Icc 0 1) x) huxx_cont n ht
    have hu_i := intervalIntegrable_unit_rect_mul_dual (β := β) u hu_cont n ht
    have hf_i := intervalIntegrable_unit_rect_mul_dual (β := β) f hf n ht
    have hcongr : Set.EqOn
        (fun x ↦ iteratedDerivWithin 2 (fun s ↦ u x s) (Set.Icc 0 T) t *
          Fourier.samarskiiIonkinDual β n x)
        (fun x ↦ iteratedDerivWithin 2 (fun r ↦ u r t) (Set.Icc 0 1) x *
          Fourier.samarskiiIonkinDual β n x +
          (a t * (u x t * Fourier.samarskiiIonkinDual β n x) +
            f x t * Fourier.samarskiiIonkinDual β n x)) (Set.uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]; intro x hx; dsimp only
      have h1 : iteratedDerivWithin 2 (fun s ↦ u x s) (Set.Icc 0 T) t =
          iteratedDerivWithin 2 (fun r ↦ u r t) (Set.Icc 0 1) x + (a t * u x t + f x t) := by
        linarith [hpde x hx t ht]
      rw [h1]; ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add huxx_i ((hu_i.const_mul (a t)).add hf_i),
      intervalIntegral.integral_add (hu_i.const_mul (a t)) hf_i,
      intervalIntegral.integral_const_mul]
  have hF_cont : ∀ n : ℕ, ContinuousOn (modalForcing β f u a n) (Set.Icc 0 T) := fun n ↦
    ((ha.mul (continuousOn_integral_mul_right hu_cont (hY n))).add
      (continuousOn_integral_mul_right hf (hY n))).congr fun t _ ↦ by
        simp only [Pi.add_apply, Pi.mul_apply, modalForcing_def, Fourier.samarskiiIonkinCoeff_def]
  have hzero : ∀ t ∈ Set.Icc 0 T, c 0 t = zeroModalRHS T δ₁ δ₂ β φ ψ f u a t := by
    have hsol := (zeroModalSol_iff hT hδ₁ hδ₂ (hF_cont 0)).mp ⟨hy_C2 0, fun t ht ↦ by
      rw [hy_ode 0 t ht, samarskiiIonkinCoeff_iteratedDerivWithin_two_zero (hu_xC2 t ht)
        (hb1 t ht), zero_add], hy_bc1 0, hy_bc2 0⟩
    intro t ht; simpa only [zeroModalSol_def, zeroModalRHS_def] using hsol.2 t ht
  have hodd : ∀ k : ℕ, ∀ t ∈ Set.Icc 0 T,
      c (2 * k + 1) t = oddModalRHS T δ₁ δ₂ β φ ψ f u a k t := fun k ↦ by
    have hsol := (harmonicModalSol_iff hT hc1 k (hF_cont (2 * k + 1))).mp
      ⟨hy_C2 (2 * k + 1), fun t ht ↦ by
        rw [hy_ode (2 * k + 1) t ht,
          samarskiiIonkinCoeff_iteratedDerivWithin_two_odd (hu_xC2 t ht) (hb1 t ht) k]; ring,
        hy_bc1 (2 * k + 1), hy_bc2 (2 * k + 1)⟩
    intro t ht
    simpa only [harmonicModalSol_def, harmonicModalHom_def, oddModalRHS_def] using hsol.2 t ht
  have heven : ∀ k : ℕ, ∀ t ∈ Set.Icc 0 T,
      c (2 * k + 2) t = evenModalRHS T δ₁ δ₂ β φ ψ f u a k t := fun k ↦ by
    let lam := Fourier.samarskiiIonkinFreq (k + 1)
    let gEven : ℝ → ℝ := fun τ ↦ modalForcing β f u a (2 * k + 2) τ -
      2 * Fourier.samarskiiIonkinP β * lam * oddModalRHS T δ₁ δ₂ β φ ψ f u a k τ
    have hodd_cont : ContinuousOn (oddModalRHS T δ₁ δ₂ β φ ψ f u a k) (Set.Icc 0 T) :=
      (hy_C2 (2 * k + 1)).continuousOn.congr fun τ hτ ↦ (hodd k τ hτ).symm
    have hmul_cont : ContinuousOn (fun τ ↦
        2 * Fourier.samarskiiIonkinP β * lam * oddModalRHS T δ₁ δ₂ β φ ψ f u a k τ)
        (Set.Icc 0 T) :=
      ((continuousOn_const (c := 2 * Fourier.samarskiiIonkinP β * lam)).mul hodd_cont).congr
        fun _ _ ↦ by simp only [Pi.mul_apply]
    have hgEven_cont : ContinuousOn gEven (Set.Icc 0 T) :=
      ((hF_cont (2 * k + 2)).sub hmul_cont).congr fun _ _ ↦ by simp only [Pi.sub_apply, gEven]
    have hsol := (harmonicModalSol_iff hT hc1 k hgEven_cont).mp
      ⟨hy_C2 (2 * k + 2), fun t ht ↦ by
        have hodd_t : Fourier.samarskiiIonkinCoeff β (fun x ↦ u x t) (2 * k + 1) =
            oddModalRHS T δ₁ δ₂ β φ ψ f u a k t := hodd k t ht
        change iteratedDerivWithin 2 (c (2 * k + 2)) (Set.Icc 0 T) t +
            lam ^ 2 * Fourier.samarskiiIonkinCoeff β (fun x ↦ u x t) (2 * k + 2) = gEven t
        rw [hy_ode (2 * k + 2) t ht,
          samarskiiIonkinCoeff_iteratedDerivWithin_two_even hβ (hu_xC2 t ht) (hb0 t ht) k,
          hodd_t]
        dsimp only [lam, gEven]; ring, hy_bc1 (2 * k + 2), hy_bc2 (2 * k + 2)⟩
    intro t ht
    have hsplit : ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * gEven τ =
        (∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * modalForcing β f u a (2 * k + 2) τ) -
          2 * Fourier.samarskiiIonkinP β * lam *
            ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * oddModalRHS T δ₁ δ₂ β φ ψ f u a k τ := by
      have hi1 := intervalIntegrable_greenMode_mul (δ₁ := δ₁) (δ₂ := δ₂) k (hF_cont (2 * k + 2)) ht
      have hi2 := (intervalIntegrable_greenMode_mul (δ₁ := δ₁) (δ₂ := δ₂) k hodd_cont ht).const_mul
        (2 * Fourier.samarskiiIonkinP β * lam)
      calc ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * gEven τ
          = ∫ τ in (0 : ℝ)..T, (greenMode δ₁ δ₂ T k t τ * modalForcing β f u a (2 * k + 2) τ -
              2 * Fourier.samarskiiIonkinP β * lam *
                (greenMode δ₁ δ₂ T k t τ * oddModalRHS T δ₁ δ₂ β φ ψ f u a k τ)) :=
            intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [gEven]; ring
        _ = _ := by rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    have hres := hsol.2 t ht
    rw [harmonicModalSol_def, harmonicModalHom_def, hsplit] at hres
    rw [hres, evenModalRHS_def]; dsimp only; ring
  exact fun t ht ↦ ⟨hzero t ht, fun k ↦ hodd k t ht, fun k ↦ heven k t ht⟩

/-! ### 4. Coupled Modal Operator System `(20), (22)` and Corollary 1 -/

/-- Modal operator equation system corresponding to `(20)` and `(22)` for $z = (u, a) \in E_T^3$
expanded in the Samarskii–Ionkin basis. -/
def IsModalOperatorSolution (T δ₁ δ₂ β : ℝ) (φ ψ h : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (z : ET3Space T) : Prop :=
  ∀ t (ht : t ∈ Set.Icc 0 T),
    B2Space3.zeroMode (ET3Space.u z) ⟨t, ht⟩ =
      zeroModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) t ∧
    (∀ k : ℕ, B2Space3.oddCoeff (ET3Space.u z) k ⟨t, ht⟩ =
      oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k t) ∧
    (∀ k : ℕ, B2Space3.evenCoeff (ET3Space.u z) k ⟨t, ht⟩ =
      evenModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k t) ∧
    ET3Space.a z ⟨t, ht⟩ =
      coeffRecoveryRHS T δ₁ δ₂ β φ ψ h f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) t

@[simp] theorem isModalOperatorSolution_iff {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    {z : ET3Space T} :
    IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z ↔
      ∀ t (ht : t ∈ Set.Icc 0 T),
        B2Space3.zeroMode (ET3Space.u z) ⟨t, ht⟩ =
          zeroModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) t ∧
        (∀ k : ℕ, B2Space3.oddCoeff (ET3Space.u z) k ⟨t, ht⟩ =
          oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k t) ∧
        (∀ k : ℕ, B2Space3.evenCoeff (ET3Space.u z) k ⟨t, ht⟩ =
          evenModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k t) ∧
        ET3Space.a z ⟨t, ht⟩ =
          coeffRecoveryRHS T δ₁ δ₂ β φ ψ h f (B2Space3.eval (ET3Space.u z) β)
            (ET3Space.evalA z) t := by rfl

theorem isModalOperatorSolution_def (T δ₁ δ₂ β : ℝ) (φ ψ h : ℝ → ℝ) (f : ℝ → ℝ → ℝ)
    (z : ET3Space T) :
    IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z =
      (∀ t (ht : t ∈ Set.Icc 0 T),
        B2Space3.zeroMode (ET3Space.u z) ⟨t, ht⟩ =
          zeroModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) t ∧
        (∀ k : ℕ, B2Space3.oddCoeff (ET3Space.u z) k ⟨t, ht⟩ =
          oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k t) ∧
        (∀ k : ℕ, B2Space3.evenCoeff (ET3Space.u z) k ⟨t, ht⟩ =
          evenModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k t) ∧
        ET3Space.a z ⟨t, ht⟩ =
          coeffRecoveryRHS T δ₁ δ₂ β φ ψ h f (B2Space3.eval (ET3Space.u z) β)
            (ET3Space.evalA z) t) :=
  propext isModalOperatorSolution_iff

/-- Every `z : ET3Space T` yielding a classical solution to the auxiliary inverse boundary value
problem solves the modal operator system `(20), (22)`. -/
theorem isModalOperatorSolution_of_auxiliarySolution {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ} {z : ET3Space T} (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1)
    (hh : CondC5 T h) (hf : ContinuousOn (Function.uncurry f) (rectDomain T))
    (haux : IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f (B2Space3.eval (ET3Space.u z) β)
      (ET3Space.evalA z)) :
    IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z := by
  have hmod := lemma3_modal_system hT hc1 hβ hf haux
  have hover := (isAuxiliarySolution_iff.mp haux).2.2.2.2.2.2
  have hhne := (condC5_iff.mp hh).2
  refine isModalOperatorSolution_iff.mpr fun t ht ↦ ?_
  obtain ⟨h0, hodd, heven⟩ := hmod t ht
  have hc0 : B2Space3.zeroMode (ET3Space.u z) ⟨t, ht⟩ = zeroModalRHS T δ₁ δ₂ β φ ψ f
      (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) t := by
    rwa [← B2Space3.samarskiiIonkinCoeff_eval_zero (ET3Space.u z) hβ ht]
  have hcodd : ∀ k : ℕ, B2Space3.oddCoeff (ET3Space.u z) k ⟨t, ht⟩ = oddModalRHS T δ₁ δ₂ β φ ψ f
      (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k t := fun k ↦ by
    rw [← B2Space3.samarskiiIonkinCoeff_eval_odd (ET3Space.u z) hβ ht k]; exact hodd k
  have hceven : ∀ k : ℕ, B2Space3.evenCoeff (ET3Space.u z) k ⟨t, ht⟩ = evenModalRHS T δ₁ δ₂ β φ ψ f
      (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k t := fun k ↦ by
    rw [← B2Space3.samarskiiIonkinCoeff_eval_even (ET3Space.u z) hβ ht k]; exact heven k
  have hca : ET3Space.a z ⟨t, ht⟩ = coeffRecoveryRHS T δ₁ δ₂ β φ ψ h f
      (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) t := by
    rw [coeffRecoveryRHS_def]
    have hsum : (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
        oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k t) =
        ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
          B2Space3.oddCoeff (ET3Space.u z) k ⟨t, ht⟩ := tsum_congr fun k ↦ by rw [hcodd k]
    have hhalf := B2Space3.iteratedDerivWithin_two_eval_half (ET3Space.u z) hβ ht
    have hovert := hover t ht; rw [ET3Space.evalA_of_mem_Icc z ht] at hovert
    have hrec : iteratedDerivWithin 2 h (Set.Icc 0 T) t - f (1 / 2) t +
        (1 / 2) * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * (Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 *
          oddModalRHS T δ₁ δ₂ β φ ψ f (B2Space3.eval (ET3Space.u z) β) (ET3Space.evalA z) k t =
        ET3Space.a z ⟨t, ht⟩ * h t := by rw [hsum]; linarith [hovert, hhalf]
    rw [hrec]; field_simp [hhne t ht]
  exact ⟨hc0, hcodd, hceven, hca⟩

/-- Uniqueness transfer from the modal operator system to the auxiliary inverse boundary value
problem on any subset `S : Set (ET3Space T)`. -/
theorem corollary1_auxiliary_uniqueness {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hh : CondC5 T h)
    (hf : ContinuousOn (Function.uncurry f) (rectDomain T)) (S : Set (ET3Space T))
    (huniq : ∀ z₁ ∈ S, ∀ z₂ ∈ S, IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z₁ →
      IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z₂ → z₁ = z₂) :
    ∀ z₁ ∈ S, ∀ z₂ ∈ S,
      IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f
        (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) →
      IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f
        (B2Space3.eval (ET3Space.u z₂) β) (ET3Space.evalA z₂) → z₁ = z₂ :=
  fun z₁ hz₁ z₂ hz₂ haux₁ haux₂ ↦
    huniq z₁ hz₁ z₂ hz₂ (isModalOperatorSolution_of_auxiliarySolution hT hc1 hβ hh hf haux₁)
      (isModalOperatorSolution_of_auxiliarySolution hT hc1 hβ hh hf haux₂)

/-- Global uniqueness transfer on `Set.univ` from the modal operator system to the auxiliary
inverse boundary value problem. -/
theorem corollary1_auxiliary_uniqueness_univ {T δ₁ δ₂ β : ℝ} {φ ψ h : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (hβ : β ≠ -1) (hh : CondC5 T h)
    (hf : ContinuousOn (Function.uncurry f) (rectDomain T))
    (huniq : ∀ z₁ z₂ : ET3Space T, IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z₁ →
      IsModalOperatorSolution T δ₁ δ₂ β φ ψ h f z₂ → z₁ = z₂) :
    ∀ z₁ z₂ : ET3Space T,
      IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f
        (B2Space3.eval (ET3Space.u z₁) β) (ET3Space.evalA z₁) →
      IsAuxiliarySolution T δ₁ δ₂ β φ ψ h f
        (B2Space3.eval (ET3Space.u z₂) β) (ET3Space.evalA z₂) → z₁ = z₂ :=
  fun z₁ z₂ haux₁ haux₂ ↦
    corollary1_auxiliary_uniqueness hT hc1 hβ hh hf Set.univ (fun a _ b _ ha hb ↦ huniq a b ha hb)
      z₁ (Set.mem_univ z₁) z₂ (Set.mem_univ z₂) haux₁ haux₂

end Papers.arxiv_2110_15578
