module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamilu Hassan, Salim Messaoudi, Toufic
   Arwadi, Mohammad Hindi, "Theoretical and numerical study of the decay in a viscoelastic
   Bresse System", arXiv:2102.12590, https://arxiv.org/abs/2102.12590. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_12590.UnequalSpeedApprox

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General Decay Rate for Different Wave Propagation Speeds (`arXiv:2102.12590v1`, Section 5)

This module formalizes **Theorem 5.1** (`\label{t1s5}`, `\eqref{e5s5}`, `main.tex:930-964`),
**Examples 5.1 & 5.2** (`main.tex:968-975`), and a joint non-vacuity witness on a non-zero
strong solution in the unequal wave-speed regime (`ρ₁ / k₁ ≠ ρ₂ / k₂` and `k₁ = k₃`).

## Main declarations

- `Papers.«arxiv-2102.12590».unequalSpeed_decay`: **Theorem 5.1** (`\label{t1s5}`, `\eqref{e5s5}`).
- `Papers.«arxiv-2102.12590».example51_kernel`, `example51_relaxationHypA1`,
  `example51_relaxationHypA2`, `example51_unequalSpeed_decay`: **Example 5.1** (`g(t) = e^{-a t}`,
  decay `C / (t - t₀)`).
- `Papers.«arxiv-2102.12590».example52_kernel`, `example52_relaxationHypA1`,
  `example52_relaxationHypA2`, `example52_unequalSpeed_decay`: **Example 5.2**
  (`g(t) = a / (1 + t)^q`, `q > 2`, decay `C / (1 + t)^{q / (q + 2)}`).
- `Papers.«arxiv-2102.12590».unequalSpeed_decay_nonvacuous_witness`: joint witness instantiating all
  hypotheses of Theorem 5.1 simultaneously on a concrete non-zero unequal-speed strong solution.
-/

public section

namespace Papers.arxiv_2102_12590

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

/-! ### 1. Theorem 5.1 (`\label{t1s5}`, `\label{e5s5}`, `main.tex:930-964`) -/

/-- **Theorem 5.1** (`\label{t1s5}`, `\eqref{e5s5}`, `main.tex:930-964`):
in the unequal wave-speed regime (`ρ₁ / k₁ ≠ ρ₂ / k₂` and `k₁ = k₃`), under `(A1)` and `(A2)`
(`1 ≤ p < 3 / 2`) and small `l`, for any `t₀ > 0` there exists `C > 0` independent of `t` such that
`E(t) ≤ C (1 / ∫_{t₀}^t ξ^{2p - 1}(s) ds)^{1 / (2p - 1)}` for all `t > t₀`. -/
theorem unequalSpeed_decay {P : BresseParams} {g ξ : ℝ → ℝ} {p : ℝ}
    (hUnequal : P.UnequalWaveSpeeds)
    (hA1 : RelaxationHypA1 P g) (hA2 : RelaxationHypA2 g ξ p)
    (hl : P.l ≤ lyapunovSmallLThreshold P g)
    {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
    {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
    {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L}
    (hS : IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C > 0, ∀ t > t₀,
      energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
          (fun τ ↦ h2ToH1L P.L (w τ)) t ≤
        C * (1 / ∫ s in t₀..t, (ξ s) ^ (2 * p - 1)) ^ (1 / (2 * p - 1)) :=
  unequalSpeed_decay_of_strongSolution hUnequal hA1 hA2 hl hS ht₀

/-! ### 2. Example 5.1 (`g(t) = e^{-a t}`, `main.tex:968-970`) -/

/-- Relaxation kernel `g(t) = exp(-a * t)` from **Example 5.1** (`main.tex:968-970`). -/
noncomputable def example51_kernel (a t : ℝ) : ℝ := Real.exp (-a * t)

lemma example51_kernel_def (a t : ℝ) : example51_kernel a t = Real.exp (-a * t) := by rfl

/-- **Example 5.1** satisfies `(A1)` whenever `0 < a` and `1 / a < P.k₂`. -/
theorem example51_relaxationHypA1 {P : BresseParams} {a : ℝ} (ha : 0 < a)
    (hak₂ : 1 / a < P.k₂) :
    RelaxationHypA1 P (example51_kernel a) := by
  have hd_all : ∀ t : ℝ, HasDerivAt (example51_kernel a) (-a * Real.exp (-a * t)) t := fun t ↦ by
    have h0 := ((hasDerivAt_id' t).const_mul (-a)).exp
    refine (h0.congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [example51_kernel])).congr_deriv ?_
    ring
  have hF_deriv : ∀ t : ℝ, HasDerivAt (fun τ ↦ -Real.exp (-a * τ) / a) (example51_kernel a t) t :=
    fun t ↦ by
      refine (((hd_all t).neg).div_const a).congr_deriv ?_
      dsimp only [example51_kernel]
      rw [neg_mul, neg_neg, mul_div_cancel_left₀ _ ha.ne']
  have hF_tend : Tendsto (fun τ : ℝ ↦ -Real.exp (-a * τ) / a) atTop (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ ↦ -a * τ) atTop atBot :=
      tendsto_atTop_atBot.mpr fun b ↦ ⟨-b / a, fun τ hτ ↦ by
        have h := (div_le_iff₀ ha).mp hτ; linarith⟩
    have h2 : Tendsto (fun τ : ℝ ↦ Real.exp (-a * τ)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp h1
    simpa using (h2.neg.div_const a)
  have hcont : Continuous (example51_kernel a) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hint : IntegrableOn (example51_kernel a) (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (1 / a) 0 (b := fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mp
        (hcont.intervalIntegrable 0 n))
      tendsto_natCast_atTop_atTop (Eventually.of_forall fun n ↦ ?_)
    have heq : ∫ s in (0 : ℝ)..n, ‖example51_kernel a s‖ =
        ∫ s in (0 : ℝ)..n, example51_kernel a s :=
      intervalIntegral.integral_congr fun s _ ↦ Real.norm_of_nonneg (Real.exp_pos _).le
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x)
      (hcont.intervalIntegrable 0 n)]
    simp only [mul_zero, Real.exp_zero]
    rw [neg_div, neg_div, sub_neg_eq_add]
    have hnn : 0 ≤ Real.exp (-a * (n : ℝ)) / a := div_nonneg (Real.exp_pos _).le ha.le
    linarith
  have htot : ∫ s in Ioi (0 : ℝ), example51_kernel a s = 1 / a := by
    have h1 := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x _ ↦ hF_deriv x) hint hF_tend
    rw [h1]; simp only [mul_zero, Real.exp_zero]; ring
  refine
    { nonneg := fun t _ ↦ (Real.exp_pos _).le
      differentiableOn := fun t _ ↦ (hd_all t).differentiableAt.differentiableWithinAt
      antitone := fun x _ y _ hxy ↦
        Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hxy (by linarith))
      zero_pos := by simp [example51_kernel]
      integrable := hint
      total_lt := htot ▸ hak₂ }

/-- **Example 5.1** satisfies `(A2)` with `ξ(t) = a` and `p = 1`. -/
theorem example51_relaxationHypA2 {a : ℝ} (ha : 0 < a) :
    RelaxationHypA2 (example51_kernel a) (fun _ ↦ a) 1 := by
  have hd_all : ∀ t : ℝ, HasDerivAt (example51_kernel a) (-a * Real.exp (-a * t)) t := fun t ↦ by
    have h0 := ((hasDerivAt_id' t).const_mul (-a)).exp
    refine (h0.congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp [example51_kernel])).congr_deriv ?_
    ring
  refine
    { p_ge_one := le_rfl
      p_lt_three_halves := by norm_num
      xi_pos := fun _ _ ↦ ha
      xi_differentiableOn := differentiableOn_const a
      xi_antitone := antitoneOn_const
      deriv_le := fun t ht ↦ ?_ }
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have h0 : HasDerivWithinAt (example51_kernel a) (-a * Real.exp (-a * 0)) (Ici 0) 0 :=
      (hd_all 0).hasDerivWithinAt
    rw [kernelDeriv_def, h0.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl), Real.rpow_one,
      example51_kernel_def]
  · rw [kernelDeriv_eq_deriv_of_pos _ hpos, (hd_all t).deriv, Real.rpow_one,
      example51_kernel_def]

/-- **Example 5.1** (`main.tex:968-970`): for `g(t) = e^{-a t}`, `E(t) ≤ C / (t - t₀)` for all
`t > t₀`. -/
theorem example51_unequalSpeed_decay {P : BresseParams} {a : ℝ} (ha : 0 < a)
    (hak₂ : 1 / a < P.k₂) (hUnequal : P.UnequalWaveSpeeds)
    (hl : P.l ≤ lyapunovSmallLThreshold P (example51_kernel a))
    {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
    {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
    {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L}
    (hS : IsStrongSolution P (example51_kernel a) φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C > 0, ∀ t > t₀,
      energy P (example51_kernel a) (fun τ ↦ h2ToH1L P.L (φ τ))
        (fun τ ↦ h2ToH1L P.L (ψ τ)) (fun τ ↦ h2ToH1L P.L (w τ)) t ≤ C / (t - t₀) := by
  obtain ⟨C₀, hC₀, hdec⟩ := unequalSpeed_decay hUnequal (example51_relaxationHypA1 ha hak₂)
    (example51_relaxationHypA2 ha) hl hS ht₀
  refine ⟨C₀ / a, div_pos hC₀ ha, fun t ht ↦ ?_⟩
  have h1 := hdec t ht
  have hexp1 : (2 * (1 : ℝ) - 1) = 1 := by norm_num
  rw [hexp1, Real.rpow_one, div_one, Real.rpow_one,
    intervalIntegral.integral_const, smul_eq_mul] at h1
  calc energy P (example51_kernel a) (fun τ ↦ h2ToH1L P.L (φ τ))
          (fun τ ↦ h2ToH1L P.L (ψ τ)) (fun τ ↦ h2ToH1L P.L (w τ)) t
      ≤ C₀ * (1 / ((t - t₀) * a)) := h1
    _ = (C₀ / a) / (t - t₀) := by rw [one_div, mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring

/-! ### 3. Example 5.2 (`g(t) = a / (1 + t)^q`, `q > 2`, `main.tex:971-975`) -/

/-- Relaxation kernel `g(t) = a / (1 + t)^q` from **Example 5.2** (`main.tex:971-975`). -/
noncomputable def example52_kernel (a q t : ℝ) : ℝ := a / (1 + t) ^ q

lemma example52_kernel_def (a q t : ℝ) : example52_kernel a q t = a / (1 + t) ^ q := by rfl

/-- **Example 5.2** satisfies `(A1)` whenever `q > 2`, `0 < a`, and `a / (q - 1) < P.k₂`. -/
theorem example52_relaxationHypA1 {P : BresseParams} {a q : ℝ} (hq : 2 < q) (ha : 0 < a)
    (hak₂ : a / (q - 1) < P.k₂) :
    RelaxationHypA1 P (example52_kernel a q) := by
  have hq1 : 0 < q - 1 := by linarith
  have hq_pos : 0 < q := by linarith
  have hd_on : ∀ t ≥ (0 : ℝ), HasDerivAt (example52_kernel a q)
      (-q * a * (1 + t) ^ (-q - 1)) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith
    have h0 := (((hasDerivAt_id t).const_add 1).rpow_const (p := -q) (Or.inl h1t.ne')).const_mul a
    refine (h0.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < t)] with τ (hτ : -1 < τ)
      dsimp only [example52_kernel]
      simp only [id_eq]
      rw [Real.rpow_neg (by linarith : 0 ≤ 1 + τ), div_eq_mul_inv]
    · simp only [id_eq, one_mul]; ring
  have hcont_Ici : ContinuousOn (example52_kernel a q) (Ici 0) := fun t ht ↦
    (hd_on t ht).continuousAt.continuousWithinAt
  have hF_deriv : ∀ t ≥ (0 : ℝ), HasDerivAt (fun τ ↦ -(a / (q - 1)) * (1 + τ) ^ (1 - q))
      (example52_kernel a q t) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith
    have h0 := (((hasDerivAt_id t).const_add 1).rpow_const (p := 1 - q) (Or.inl h1t.ne')).const_mul
      (-(a / (q - 1)))
    refine h0.congr_deriv ?_
    simp only [id_eq, one_mul, example52_kernel_def]
    have hexp : 1 - q - 1 = -q := by ring
    rw [hexp, Real.rpow_neg h1t.le, div_eq_mul_inv]
    field_simp [hq1.ne']; ring
  have hF_tend : Tendsto (fun τ : ℝ ↦ -(a / (q - 1)) * (1 + τ) ^ (1 - q)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun τ : ℝ ↦ (1 + τ) ^ (1 - q)) atTop (𝓝 0) := by
      have harg : Tendsto (fun τ : ℝ ↦ 1 + τ) atTop atTop :=
        tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun _ hx ↦ by linarith⟩
      have h1 : Tendsto (fun τ : ℝ ↦ (1 + τ) ^ (-(q - 1))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hq1).comp harg
      simpa only [show -(q - 1) = 1 - q by ring] using h1
    simpa using hpow.const_mul (-(a / (q - 1)))
  have hint : IntegrableOn (example52_kernel a q) (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (a / (q - 1)) 0
      (b := fun n : ℕ ↦ (n : ℝ))
      (fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mp
        ((hcont_Ici.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc (Nat.cast_nonneg n)))
      tendsto_natCast_atTop_atTop (Eventually.of_forall fun n ↦ ?_)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have heq : ∫ s in (0 : ℝ)..n, ‖example52_kernel a q s‖ =
        ∫ s in (0 : ℝ)..n, example52_kernel a q s := by
      refine intervalIntegral.integral_congr fun s hs ↦ Real.norm_of_nonneg ?_
      rw [uIcc_of_le hn] at hs
      dsimp only [example52_kernel]
      exact div_nonneg ha.le (Real.rpow_nonneg (by linarith [hs.1]) _)
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ by rw [uIcc_of_le hn] at hx; exact hF_deriv x hx.1)
      ((hcont_Ici.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hn)]
    simp only [add_zero, Real.one_rpow, mul_one]
    have hnn : 0 ≤ (a / (q - 1)) * (1 + (n : ℝ)) ^ (1 - q) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
    linarith
  have htot : ∫ s in Ioi (0 : ℝ), example52_kernel a q s = a / (q - 1) := by
    have h1 := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun x hx ↦ hF_deriv x hx) hint hF_tend
    simpa using h1
  refine
    { nonneg := fun t ht ↦ div_nonneg ha.le (Real.rpow_nonneg (by linarith) _)
      differentiableOn := fun t ht ↦ (hd_on t ht).differentiableAt.differentiableWithinAt
      antitone := fun x (hx : 0 ≤ x) y _ hxy ↦
        div_le_div_of_nonneg_left ha.le (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_le_rpow (by linarith) (by linarith) hq_pos.le)
      zero_pos := by simp [example52_kernel, ha]
      integrable := hint
      total_lt := htot ▸ hak₂ }

/-- **Example 5.2** satisfies `(A2)` with `ξ(t) = q / a^{1/q}` and `p = (q + 1) / q`. -/
theorem example52_relaxationHypA2 {a q : ℝ} (hq : 2 < q) (ha : 0 < a) :
    RelaxationHypA2 (example52_kernel a q) (fun _ ↦ q / a ^ (1 / q)) ((q + 1) / q) := by
  have hq_pos : 0 < q := by linarith
  have hd_on : ∀ t ≥ (0 : ℝ), HasDerivAt (example52_kernel a q)
      (-q * a * (1 + t) ^ (-q - 1)) t := fun t ht ↦ by
    have h1t : 0 < 1 + t := by linarith
    have h0 := (((hasDerivAt_id t).const_add 1).rpow_const (p := -q) (Or.inl h1t.ne')).const_mul a
    refine (h0.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < t)] with τ (hτ : -1 < τ)
      dsimp only [example52_kernel]
      simp only [id_eq]
      rw [Real.rpow_neg (by linarith : 0 ≤ 1 + τ), div_eq_mul_inv]
    · simp only [id_eq, one_mul]; ring
  refine
    { p_ge_one := (le_div_iff₀ hq_pos).mpr (by linarith)
      p_lt_three_halves := (div_lt_div_iff₀ hq_pos two_pos).mpr (by linarith)
      xi_pos := fun _ _ ↦ div_pos hq_pos (Real.rpow_pos_of_pos ha _)
      xi_differentiableOn := differentiableOn_const _
      xi_antitone := antitoneOn_const
      deriv_le := fun t ht ↦ ?_ }
  have h1t : 0 < 1 + t := by linarith
  have hid : -(q / a ^ (1 / q)) * (example52_kernel a q t) ^ ((q + 1) / q) =
      -q * a * (1 + t) ^ (-q - 1) := by
    dsimp only [example52_kernel]
    rw [Real.div_rpow ha.le (Real.rpow_nonneg h1t.le _),
      ← Real.rpow_mul h1t.le,
      show q * ((q + 1) / q) = q + 1 by field_simp [hq_pos.ne']]
    have ha_pow : a ^ ((q + 1) / q) = a * a ^ (1 / q) := by
      have hsplit : (q + 1) / q = 1 + 1 / q := by field_simp [hq_pos.ne']
      rw [hsplit, Real.rpow_add ha, Real.rpow_one]
    have h1t_pow : ((1 + t) ^ (q + 1))⁻¹ = (1 + t) ^ (-q - 1) := by
      rw [← Real.rpow_neg h1t.le]; congr 1; ring
    have ha_pow' : a ^ ((q + 1) / q) / (1 + t) ^ (q + 1) =
        a * a ^ (1 / q) * (1 + t) ^ (-q - 1) := by
      rw [ha_pow, div_eq_mul_inv, h1t_pow]
    rw [ha_pow']
    have ha_pos : a ^ (1 / q) ≠ 0 := (Real.rpow_pos_of_pos ha (1 / q)).ne'
    calc -(q / a ^ (1 / q)) * (a * a ^ (1 / q) * (1 + t) ^ (-q - 1))
        = -q * a * (a ^ (1 / q) / a ^ (1 / q)) * (1 + t) ^ (-q - 1) := by ring
      _ = -q * a * (1 + t) ^ (-q - 1) := by rw [div_self ha_pos, mul_one]
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have h0 : HasDerivWithinAt (example52_kernel a q) (-q * a * (1 + 0) ^ (-q - 1)) (Ici 0) 0 :=
      (hd_on 0 le_rfl).hasDerivWithinAt
    rw [kernelDeriv_def, h0.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]; linarith [hid]
  · rw [kernelDeriv_eq_deriv_of_pos _ hpos, (hd_on t ht).deriv]; linarith [hid]

/-- **Example 5.2** (`main.tex:971-975`): for `g(t) = a / (1 + t)^q` (`q > 2`),
`E(t) ≤ C / (1 + t)^{q / (q + 2)}` for all `t > t₀`. -/
theorem example52_unequalSpeed_decay {P : BresseParams} {a q : ℝ} (hq : 2 < q) (ha : 0 < a)
    (hak₂ : a / (q - 1) < P.k₂) (hUnequal : P.UnequalWaveSpeeds)
    (hl : P.l ≤ lyapunovSmallLThreshold P (example52_kernel a q))
    {φ₀ : SpaceH2 P.L} {φ₁ : SpaceH1 P.L}
    {ψ₀ : SpaceH2 P.L} {ψ₁ : SpaceH1 P.L}
    {w₀ : SpaceH2 P.L} {w₁ : SpaceH1 P.L}
    {φ ψ w : ℝ → SpaceH2 P.L}
    (hS : IsStrongSolution P (example52_kernel a q) φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C > 0, ∀ t > t₀,
      energy P (example52_kernel a q) (fun τ ↦ h2ToH1L P.L (φ τ))
          (fun τ ↦ h2ToH1L P.L (ψ τ)) (fun τ ↦ h2ToH1L P.L (w τ)) t ≤
        C / (1 + t) ^ (q / (q + 2)) := by
  let φ₁ : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (φ τ)
  let ψ₁ : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (ψ τ)
  let w₁ : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (w τ)
  let E : ℝ → ℝ := energy P (example52_kernel a q) φ₁ ψ₁ w₁
  have hA1 := example52_relaxationHypA1 (P := P) hq ha hak₂
  have hA2 := example52_relaxationHypA2 hq ha
  obtain ⟨C₀, hC₀, hdec⟩ := unequalSpeed_decay hUnequal hA1 hA2 hl hS ht₀
  have hE_anti : AntitoneOn E (Ici 0) := antitoneOn_energy_strong hA1 hS
  have hq_pos : 0 < q := by linarith
  have hq2_pos : 0 < q + 2 := by linarith
  have hexp_inv : 2 * ((q + 1) / q) - 1 = (q + 2) / q :=
    (eq_div_iff hq_pos.ne').mpr (by rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hq_pos.ne']; ring)
  have hexp_eq : 1 / (2 * ((q + 1) / q) - 1) = q / (q + 2) := by
    rw [hexp_inv, one_div_div]
  let ξ₀ : ℝ := q / a ^ (1 / q)
  have hξ₀ : 0 < ξ₀ := div_pos hq_pos (Real.rpow_pos_of_pos ha _)
  have hE0_nn : 0 ≤ E 0 := energy_nonneg hA1 φ₁ ψ₁ w₁ le_rfl
  let C_near : ℝ := (E 0 + 1) * (2 + 2 * t₀) ^ (q / (q + 2))
  let C_far : ℝ := C₀ * (2 / ξ₀ ^ ((q + 2) / q)) ^ (q / (q + 2))
  refine ⟨max C_near C_far, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun t ht ↦ ?_⟩
  have ht_nn : 0 ≤ t := ht₀.le.trans ht.le
  have h1t : 0 < 1 + t := by linarith
  by_cases h_split : t ≤ 2 * t₀ + 1
  · have hE0 : E t ≤ E 0 := hE_anti le_rfl ht_nn ht_nn
    have hpow_le : (1 + t) ^ (q / (q + 2)) ≤ (2 + 2 * t₀) ^ (q / (q + 2)) :=
      Real.rpow_le_rpow h1t.le (by linarith) (div_nonneg hq_pos.le hq2_pos.le)
    rw [le_div_iff₀ (Real.rpow_pos_of_pos h1t _)]
    calc E t * (1 + t) ^ (q / (q + 2))
        ≤ (E 0 + 1) * (2 + 2 * t₀) ^ (q / (q + 2)) :=
          mul_le_mul (by linarith) hpow_le (Real.rpow_nonneg h1t.le _) (by linarith)
      _ = C_near := rfl
      _ ≤ max C_near C_far := le_max_left _ _
  · push Not at h_split
    have hsub_ge : (1 + t) / 2 ≤ t - t₀ := by linarith
    have h1 := hdec t ht
    rw [intervalIntegral.integral_const, smul_eq_mul, hexp_eq, hexp_inv] at h1
    change E t ≤ C₀ * (1 / ((t - t₀) * ξ₀ ^ ((q + 2) / q))) ^ (q / (q + 2)) at h1
    have hden_pos : 0 < ((1 + t) / 2) * ξ₀ ^ ((q + 2) / q) :=
      mul_pos (half_pos h1t) (Real.rpow_pos_of_pos hξ₀ _)
    have hfrac_le : 1 / ((t - t₀) * ξ₀ ^ ((q + 2) / q)) ≤
        (2 / ξ₀ ^ ((q + 2) / q)) / (1 + t) := by
      have heq : 1 / (((1 + t) / 2) * ξ₀ ^ ((q + 2) / q)) =
          (2 / ξ₀ ^ ((q + 2) / q)) / (1 + t) := by
        field_simp [h1t.ne', (Real.rpow_pos_of_pos hξ₀ ((q + 2) / q)).ne']
      rw [← heq]
      exact div_le_div_of_nonneg_left zero_le_one hden_pos
        (mul_le_mul_of_nonneg_right hsub_ge (Real.rpow_nonneg hξ₀.le _))
    have hrpow_le : (1 / ((t - t₀) * ξ₀ ^ ((q + 2) / q))) ^ (q / (q + 2)) ≤
        (2 / ξ₀ ^ ((q + 2) / q)) ^ (q / (q + 2)) / (1 + t) ^ (q / (q + 2)) := by
      rw [← Real.div_rpow (div_nonneg zero_le_two (Real.rpow_nonneg hξ₀.le _)) h1t.le]
      exact Real.rpow_le_rpow (div_nonneg zero_le_one (mul_nonneg (sub_nonneg.mpr ht.le)
        (Real.rpow_nonneg hξ₀.le _))) hfrac_le (div_nonneg hq_pos.le hq2_pos.le)
    calc E t ≤ C₀ * (1 / ((t - t₀) * ξ₀ ^ ((q + 2) / q))) ^ (q / (q + 2)) := h1
      _ ≤ C₀ * ((2 / ξ₀ ^ ((q + 2) / q)) ^ (q / (q + 2)) / (1 + t) ^ (q / (q + 2))) :=
          mul_le_mul_of_nonneg_left hrpow_le hC₀.le
      _ = C_far / (1 + t) ^ (q / (q + 2)) := by dsimp only [C_far]; ring
      _ ≤ max C_near C_far / (1 + t) ^ (q / (q + 2)) :=
          div_le_div_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1t.le _)

/-! ### 4. Joint Non-Vacuity Witness for Theorem 5.1 on a Non-Zero Strong Solution -/

/-- **Joint Non-Vacuity Witness** for **Theorem 5.1** (`unequalSpeed_decay`):
constructs concrete unequal-wave-speed Bresse parameters (`L = 1, k₁ = k₃ = 1, k₂ = 2, ρ₁ = 2,
ρ₂ = 1`, so `ρ₁ / k₁ = 2 ≠ 1 / 2 = ρ₂ / k₂`, `0 < l ≤ lyapunovSmallLThreshold P g`), exponential
kernel `g(t) = e^{-t}` (`(A1)` and `(A2)` with `ξ(t) = 1, p = 1`), `t₀ = 1`, and a **non-zero**
single-mode strong solution (`0 < E(0)`) satisfying all hypotheses simultaneously. -/
theorem unequalSpeed_decay_nonvacuous_witness :
    ∃ (P : BresseParams) (g ξ : ℝ → ℝ) (p t₀ : ℝ)
      (φ₀ : SpaceH2 P.L) (φ₁ : SpaceH1 P.L)
      (ψ₀ : SpaceH2 P.L) (ψ₁ : SpaceH1 P.L)
      (w₀ : SpaceH2 P.L) (w₁ : SpaceH1 P.L)
      (φ ψ w : ℝ → SpaceH2 P.L),
      0 < t₀ ∧
      P.UnequalWaveSpeeds ∧
      P.l ≤ lyapunovSmallLThreshold P g ∧
      RelaxationHypA1 P g ∧
      RelaxationHypA2 g ξ p ∧
      IsStrongSolution P g φ₀ φ₁ ψ₀ ψ₁ w₀ w₁ φ ψ w ∧
      0 < energy P g (fun τ ↦ h2ToH1L P.L (φ τ)) (fun τ ↦ h2ToH1L P.L (ψ τ))
        (fun τ ↦ h2ToH1L P.L (w τ)) 0 := by
  let P₀ : BresseParams :=
    { L := 1, l := 1 / 2, k₁ := 1, k₂ := 2, k₃ := 1, ρ₁ := 2, ρ₂ := 1,
      hL := zero_lt_one, hl := by norm_num, hk₁ := zero_lt_one, hk₂ := zero_lt_two,
      hk₃ := zero_lt_one, hρ₁ := zero_lt_two, hρ₂ := zero_lt_one }
  let g : ℝ → ℝ := example51_kernel 1
  let ξ : ℝ → ℝ := fun _ ↦ 1
  have hA1_0 : RelaxationHypA1 P₀ g := example51_relaxationHypA1 zero_lt_one (by norm_num [P₀])
  let l_val : ℝ := lyapunovSmallLThreshold P₀ g
  have hl_pos : 0 < l_val := lyapunovSmallLThreshold_pos hA1_0
  let P : BresseParams := P₀.withCurvature l_val hl_pos
  have hA1 : RelaxationHypA1 P g := hA1_0.withCurvature l_val hl_pos
  have hl_le : P.l ≤ lyapunovSmallLThreshold P g := by
    dsimp only [P, l_val]
    rw [BresseParams.withCurvature_l, lyapunovSmallLThreshold_withCurvature]
  let φ : ℝ → SpaceH2 P.L := fun t ↦ modePhi P g 0 1 0 0 0 0 0 t • sinModeH2 P.hL 0
  let ψ : ℝ → SpaceH2 P.L := fun t ↦ modePsi P g 0 1 0 0 0 0 0 t • cosModeH2 P.hL 0
  let w : ℝ → SpaceH2 P.L := fun t ↦ modeW P g 0 1 0 0 0 0 0 t • cosModeH2 P.hL 0
  have hS : IsStrongSolution P g
      ((1 : ℝ) • sinModeH2 P.hL 0) ((0 : ℝ) • sinModeH1 P.hL 0)
      ((0 : ℝ) • cosModeH2 P.hL 0) ((0 : ℝ) • cosModeH1 P.hL 0)
      ((0 : ℝ) • cosModeH2 P.hL 0) ((0 : ℝ) • cosModeH1 P.hL 0) φ ψ w :=
    isStrongSolution_singleMode P hA1.continuousOn 0 1 0 0 0 0 0
  refine ⟨P, g, ξ, 1, 1, sinModeH2 P.hL 0, 0, 0, 0, 0, 0, φ, ψ, w,
    zero_lt_one, ?_, hl_le, hA1, example51_relaxationHypA2 zero_lt_one,
    by simpa only [one_smul, zero_smul] using hS, ?_⟩
  · rw [BresseParams.unequalWaveSpeeds_iff]; exact ⟨by norm_num [P, P₀], by norm_num [P, P₀]⟩
  · let φ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (φ τ)
    let ψ₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (ψ τ)
    let w₁t : ℝ → SpaceH1 P.L := fun τ ↦ h2ToH1L P.L (w τ)
    have hφ0 : φ 0 = sinModeH2 P.hL 0 := by
      dsimp only [φ]; rw [modePhi_def, modeState_zero, mkModeVec_zero, one_smul]
    have hψ0 : ψ 0 = 0 := by
      dsimp only [ψ]; rw [modePsi_def, modeState_zero, mkModeVec_two, zero_smul]
    have hw0 : w 0 = 0 := by
      dsimp only [w]; rw [modeW_def, modeState_zero, mkModeVec_four, zero_smul]
    have hder0 : h1DerivL P.L (φ₁t 0) = modeFreq P.L 0 • cosModeL2 P.hL 0 := by
      dsimp only [φ₁t]; rw [hφ0, h2ToH1L_sinModeH2, h1DerivL_sinModeH1]
    have hnorm0 : ‖h1DerivL P.L (φ₁t 0)‖ = modeFreq P.L 0 := by
      rw [hder0, norm_smul, (orthonormal_cosModeL2 P.hL).1 0, mul_one,
        Real.norm_of_nonneg (modeFreq_pos P.hL 0).le]
    rw [energy_def]
    have ha1 : 0 ≤ P.ρ₁ * ‖dtL2 φ₁t 0‖ ^ 2 := mul_nonneg P.hρ₁.le (sq_nonneg _)
    have ha2 : 0 ≤ P.ρ₂ * ‖dtL2 ψ₁t 0‖ ^ 2 := mul_nonneg P.hρ₂.le (sq_nonneg _)
    have ha3 : 0 ≤ P.ρ₁ * ‖dtL2 w₁t 0‖ ^ 2 := mul_nonneg P.hρ₁.le (sq_nonneg _)
    have ha4 : 0 ≤ (P.k₂ - ∫ s in (0 : ℝ)..0, g s) * ‖h1DerivL P.L (ψ₁t 0)‖ ^ 2 := by
      rw [intervalIntegral.integral_same, sub_zero]
      exact mul_nonneg P.hk₂.le (sq_nonneg _)
    have ha5 : 0 ≤ P.k₃ * ‖h1DerivL P.L (w₁t 0) - P.l • h1ValL P.L (φ₁t 0)‖ ^ 2 :=
      mul_nonneg P.hk₃.le (sq_nonneg _)
    have ha7 : 0 ≤ memoryConv g (fun s ↦ h1DerivL P.L (ψ₁t s)) 0 :=
      memoryConv_nonneg hA1.nonneg _ le_rfl
    have hstrain : h1DerivL P.L (φ₁t 0) + h1ValL P.L (ψ₁t 0) + P.l • h1ValL P.L (w₁t 0) =
        h1DerivL P.L (φ₁t 0) := by
      dsimp only [ψ₁t, w₁t]
      rw [hψ0, hw0, map_zero, map_zero, smul_zero, add_zero, add_zero]
    rw [hstrain, hnorm0]
    have hfreq_pos : 0 < modeFreq P.L 0 := modeFreq_pos P.hL 0
    have hmain : 0 < P.k₁ * (modeFreq P.L 0) ^ 2 := mul_pos P.hk₁ (sq_pos_of_pos hfreq_pos)
    linarith

end Papers.arxiv_2102_12590
end
