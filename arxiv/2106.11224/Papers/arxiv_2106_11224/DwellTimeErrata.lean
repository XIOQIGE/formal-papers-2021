module

public import Papers.arxiv_2106_11224.DwellTimeSignals
public import Papers.arxiv_2106_11224.DwellTimeWdotErratum

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dashkovskiy, Vitalii Slynko,
   "Dwell-time stability conditions for infinite dimensional impulsive systems",
   arXiv:2106.11224v1, https://arxiv.org/abs/2106.11224. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Source-Errata Witnesses and Counterexamples (`arXiv:2106.11224v1`)

Explicit formal counterexamples for all Section 2--4 statement discrepancies in
`ISS-2.tex` (`arXiv:2106.11224v1`), constructed over genuine
bounded-signal spaces `LocStepSignal` and `PiecewiseC1Signal` (satisfying both
`IsContinuousInputSpace` and `IsConcatClosedInputSpace`) and `ℕ →ᵇ ℝ` (`IsDiscreteInputSpace`):

1. `isClassKInf2_empty` (`ISS-2.tex:117`): literal `IsClassKInf2` is uninhabited.
2. `boundR_axis_counterexample` (`ISS-2.tex:688`): `boundR ∉ IsClassKInf2` (positive on axes),
   while `d ↦ boundR (σ d) d ∈ ODE.IsClassKInf` whenever `σ ∈ ODE.IsClassKInf`.
3. `lemma2_counterexample` (`ISS-2.tex:666--685`): with `d > 0` and `r > χ d`, post-jump norms
   can remain `≥ r` for every `k : ℕ` while the continuous trajectory enters `B_r(0)`.
4. `literalWdot_counterexample` (`ISS-2.tex:355`, imported from `DwellTimeWdotErratum.lean`):
   restricting the Chetaev positivity guard on `W = 0` to `ξ ≠ 0` (`IsLiteralWdot`) fails to
   guarantee `IsImpulsiveISS`.
5. `hasLieDerivAt_insufficient_counterexample` (`ISS-2.tex:322, 470`): pointwise constant-input
   `HasLieDerivAt` bounds (`IsConstantInputLieLyapunovFunction`, even with the sharp `x ≠ 0`
   Chetaev guard) are insufficient for `IsImpulsiveISS` without trajectory regularity along
   time-varying inputs.

## Source correspondence

* `ISS-2.tex` (`arXiv:2106.11224v1`):
  * Section 2 (`ISS-2.tex:117`): `isClassKInf2_empty`.
  * Definition 6 (`ISS-2.tex:322, 355`): `hasLieDerivAt_insufficient_counterexample`,
    `literalWdot_counterexample`.
  * Lemma 2 (`ISS-2.tex:666--685`): `lemma2_counterexample`.
  * Lemma 3 (`ISS-2.tex:688`): `boundR_axis_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_11224

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal

/-! ### 1. Section 2 and Lemma 3 Comparison-Function Errata -/

section ComparisonErrata

/-- Literal `IsClassKInf2` (`ISS-2.tex:117`) is uninhabited: `γ(·, 0) ∈ 𝒦_∞` implies
`γ(1, 0) > 0`, contradicting `γ(1, ·) ∈ 𝒦_∞` which forces `γ(1, 0) = 0`. -/
theorem isClassKInf2_empty (γ : ℝ → ℝ → ℝ) : ¬ IsClassKInf2 γ := fun hK ↦ by
  have hpos := (hK.left le_rfl).isClassK.pos zero_lt_one
  have h0 := (hK.right zero_le_one).isClassK.map_zero
  linarith

/-- Erratum witness for `\label{lem3}` (`ISS-2.tex:688`): `boundR` does not vanish on the
coordinate axes (`r = 0` or `d = 0`), so `boundR ∉ IsClassKInf2`, whereas `d ↦ boundR (σ d) d`
belongs to `ODE.IsClassKInf` whenever `σ ∈ ODE.IsClassKInf`. -/
theorem boundR_axis_counterexample {ξ₂ η₂ ξ η α₁ α₂ : ℝ → ℝ}
    (hξ₂ : ODE.IsClassKInf ξ₂) (hη₂ : ODE.IsClassKInf η₂) (hξ : ODE.IsClassKInf ξ)
    (hη : ODE.IsClassKInf η) (hα₁ : ODE.IsClassKInf α₁) (hα₂ : ODE.IsClassKInf α₂) :
    ¬ IsClassKInf2 (boundR ξ₂ η₂ ξ η α₁ hα₁ α₂) ∧
      (∀ s > 0, 0 < boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ s 0) ∧
      (∀ q > 0, 0 < boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ 0 q) ∧
      ∀ {σ : ℝ → ℝ}, ODE.IsClassKInf σ →
        ODE.IsClassKInf (fun d ↦ boundR ξ₂ η₂ ξ η α₁ hα₁ α₂ (σ d) d) :=
  ⟨isClassKInf2_empty _, fun s hs ↦ hs.trans_le (le_boundR _ _ _ _ _ hα₁ _ s 0),
    fun _ hq ↦ (hη₂.isClassK.pos hq).trans_le
      ((le_add_of_nonneg_left (hξ₂.isClassK.nonneg le_rfl)).trans (le_max_left _ _)),
    fun hσ ↦ boundR_comp_isClassKInf hξ₂ hη₂ hξ hη hα₁ hα₂ hσ⟩

end ComparisonErrata

/-! ### 2. Lemma 2 Post-Jump Entry Erratum (`ISS-2.tex:666--685`) -/

section Lemma2Erratum

/-- Erratum counterexample for `\label{lem2}` (`ISS-2.tex:666--685`): an explicit
`EuclideanSpace ℝ (Fin 2)` impulsive system over `LocStepSignal` and `ℕ →ᵇ ℝ` satisfying all
assumptions of Theorem 1 with `d > 0` and `r > χ d` such that `‖φ(τ_k^+, t₀, x₀, d₁, d₂)‖ ≥ r`
for every `k : ℕ`, while the trajectory enters `B_r(0)` during continuous flow intervals
`(τ_k, τ_{k+1}]`. -/
theorem lemma2_counterexample :
    ∃ (eval₁ : LocStepSignal → ℝ → ℝ) (shift : ℝ → LocStepSignal → LocStepSignal)
      (constSig : ℝ → LocStepSignal) (eval₂ : (ℕ →ᵇ ℝ) → ℕ → ℝ)
      (φc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → LocStepSignal → EuclideanSpace ℝ (Fin 2))
      (ε : ℝ → EuclideanSpace ℝ (Fin 2) → LocStepSignal → WithTop ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) (τ : ℕ → ℝ)
      (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → LocStepSignal → (ℕ →ᵇ ℝ) →
        EuclideanSpace ℝ (Fin 2))
      (V W : EuclideanSpace ℝ (Fin 2) → ℝ)
      (α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ) (θ₁ θ₂ δ : ℝ)
      (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (d₁ : LocStepSignal) (d₂ : ℕ →ᵇ ℝ) (r : ℝ),
      IsContinuousInputSpace eval₁ shift constSig ∧
      IsConcatClosedInputSpace eval₁ ∧
      IsDiscreteInputSpace eval₂ ∧
      IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ ∧ SatisfiesGrowthAssumption φc g ∧
      IsISSLyapunovFunction eval₁ φc ε g V W α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ ∧ 0 < δ ∧
      (∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂) ∧
      (∀ a > 0, ∫ s in a..(ψ₁ a), (φ₁ s)⁻¹ ≤ θ₁ - δ) ∧
      (∀ a > 0, θ₂ + δ ≤ ∫ s in (ψ₂ a)..a, (φ₂ s)⁻¹) ∧
      χ (max ‖d₁‖ ‖d₂‖) < r ∧
      (∀ k : ℕ, r ≤ ‖trajRight eval₂ g τ φ k t₀ x₀ d₁ d₂‖) ∧
      (∃ t_e > τ (firstImpulseIdx τ t₀), ‖φ t_e t₀ x₀ d₁ d₂‖ < r) := by
  let X := EuclideanSpace ℝ (Fin 2)
  let φc : ℝ → ℝ → X → LocStepSignal → X := fun t t₀ x _ ↦ diagExpFlow (-7) (-8) t t₀ x
  let ε : ℝ → X → LocStepSignal → WithTop ℝ := fun _ _ _ ↦ ⊤
  let g : X → ℝ → X :=
    fun x μ ↦ (1 / 2 : ℝ) • x + !₂[(8 * |μ| / (1 + 64 * ‖x‖ ^ 2)) * μ, 0]
  let τ : ℕ → ℝ := fun k ↦ (k : ℝ)
  let φ := impulsiveTraj bcfNatEval₂ φc g τ
  let V : X → ℝ := fun x ↦ ‖x‖ ^ 2
  let W : X → ℝ := fun x ↦ (x 0) ^ 2 - (x 1) ^ 2
  let d₂ : ℕ →ᵇ ℝ := BoundedContinuousFunction.const ℕ (1 : ℝ)
  refine ⟨locStepEval₁, locStepShift, locStepConst, bcfNatEval₂, φc, ε, g, τ, φ, V, W,
    fun s ↦ s ^ 2, fun s ↦ s ^ 2, fun s ↦ 3 * s, fun s ↦ (1 / 4) * s, fun s ↦ (1 / 4) * s,
    fun s ↦ (4 / 9) * s, fun s ↦ (4 / 9) * s, 1, 1, 1 / 4, 0, !₂[1 / 8, 0], 0, d₂, 7 / 2, ?_⟩
  have hc : IsContinuousDynSysWithInputs locStepEval₁ locStepShift φc ε :=
    diagExpFlow_isCtsDynSys locStepEval₁ locStepShift (-7) (-8)
  have hτ : IsImpulsiveSchedule τ := ⟨Nat.strictMono_cast, tendsto_natCast_atTop_atTop⟩
  have hsys : IsImpulsiveSystem locStepEval₁ locStepShift bcfNatEval₂ φc ε g τ φ :=
    isImpulsiveSystem_impulsiveTraj hc hτ
      (fun _ _ _ ↦ WithTop.coe_lt_top _) (fun _ _ _ ↦ WithTop.coe_lt_top _)
  have hvec_norm : ∀ (x : X) (μ : ℝ),
      ‖(!₂[(8 * |μ| / (1 + 64 * ‖x‖ ^ 2)) * μ, 0] : X)‖ =
        (8 * |μ| / (1 + 64 * ‖x‖ ^ 2)) * |μ| := fun x μ ↦ by
    have heq : (!₂[(8 * |μ| / (1 + 64 * ‖x‖ ^ 2)) * μ, 0] : X) =
        ((8 * |μ| / (1 + 64 * ‖x‖ ^ 2)) * μ) • !₂[(1 : ℝ), 0] := by
      ext i; fin_cases i <;> simp
    rw [heq, norm_smul, euclid2_norm_fst0 zero_le_one, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
  have hg_quad : ∀ (x : X) (μ : ℝ), 3 * |μ| ≤ ‖x‖ → V (g x μ) ≤ (4 / 9) * V x := by
    intro x μ hμ
    have hmu_sq : 8 * |μ| ^ 2 ≤ (8 / 9) * ‖x‖ ^ 2 := by nlinarith [abs_nonneg μ, norm_nonneg x]
    have hcoeff : (8 * |μ| / (1 + 64 * ‖x‖ ^ 2)) * |μ| ≤ (1 / 6) * ‖x‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hsq : 0 ≤ ‖x‖ * ((8 * ‖x‖ - 1 / 3) ^ 2 + 8 / 9) := by positivity
      nlinarith [sq_nonneg (8 * ‖x‖ - 1 / 3)]
    have hgn : ‖g x μ‖ ≤ (2 / 3) * ‖x‖ := calc
      ‖g x μ‖ ≤ ‖(1 / 2 : ℝ) • x‖ + ‖(!₂[(8 * |μ| / (1 + 64 * ‖x‖ ^ 2)) * μ, 0] : X)‖ :=
        norm_add_le _ _
      _ ≤ (1 / 2) * ‖x‖ + (1 / 6) * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), hvec_norm]; linarith
      _ = (2 / 3) * ‖x‖ := by ring
    dsimp only [V]
    calc ‖g x μ‖ ^ 2 ≤ ((2 / 3) * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgn 2
      _ = (4 / 9) * ‖x‖ ^ 2 := by ring
  refine ⟨locStepSignal_isContinuousInputSpace, locStepSignal_isConcatClosedInputSpace,
    bcfNat_isDiscreteInputSpace, hsys, ?_, ?_, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ ↦ ⟨id, id, ODE.isClassKInf_id, ODE.isClassKInf_id, fun t ht x d₁ ↦ ?_⟩,
      ⟨id, fun s ↦ 8 * s ^ 2, ODE.isClassKInf_id,
        (ODE.isClassKInf_mul_left (by positivity)).comp (ODE.isClassKInf_pow (by decide)),
        fun x μ ↦ ?_⟩⟩
    · have h1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1] : -7 * t ≤ 0)
      have h2 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1] : -8 * t ≤ 0)
      have hsq : ‖φc t 0 x d₁‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [euclid2_norm_sq, euclid2_norm_sq]
        simp only [φc, sub_zero, diagExpFlow_apply_zero, diagExpFlow_apply_one, mul_pow]
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1),
          pow_le_one₀ (n := 2) (Real.exp_pos _).le h1, pow_le_one₀ (n := 2) (Real.exp_pos _).le h2]
      exact (by nlinarith [norm_nonneg (φc t 0 x d₁), norm_nonneg x] : ‖φc t 0 x d₁‖ ≤ ‖x‖).trans
        (le_add_of_nonneg_right (norm_nonneg d₁))
    · have hle8 : 8 * |μ| / (1 + 64 * ‖x‖ ^ 2) ≤ 8 * |μ| :=
        div_le_self (by positivity) (by nlinarith [sq_nonneg ‖x‖])
      calc ‖g x μ‖ ≤ ‖(1 / 2 : ℝ) • x‖ + ‖(!₂[(8 * |μ| / (1 + 64 * ‖x‖ ^ 2)) * μ, 0] : X)‖ :=
            norm_add_le _ _
        _ ≤ ‖x‖ + 8 * ‖μ‖ ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), hvec_norm, Real.norm_eq_abs]
            nlinarith [norm_nonneg x, abs_nonneg μ, sq_nonneg |μ|]
  · have hVcont : Continuous V := continuous_norm.pow 2
    have hWcont : Continuous W := by
      convert euclid2_quad_continuous 1 (-1) using 1; ext x; dsimp [W]; ring
    refine ⟨hVcont, hWcont, by simp [W], ⟨!₂[1, 0], by simp [W]⟩, ⟨!₂[0, 1], by simp [W]⟩,
      ODE.isClassKInf_pow (by decide), ODE.isClassKInf_pow (by decide),
      ODE.isClassKInf_mul_left (by positivity), isClassP_mul_left (by positivity),
      isClassP_mul_left (by positivity), isClassP_mul_left (by positivity),
      isClassP_mul_left (by positivity), fun x ↦ ⟨le_rfl, le_rfl⟩, fun y₀ d₁' T _ _ ↦ ?_,
      fun x μ _ hχμ ↦ hg_quad x μ hχμ, fun x μ _ hχμ ↦ hg_quad x μ hχμ⟩
    refine ⟨(hVcont.comp_continuousOn (hc.continuousOn_traj 0 y₀ d₁')).mono
        fun t ht ↦ ⟨ht.1, WithTop.coe_lt_top _⟩,
      (hWcont.comp_continuousOn (hc.continuousOn_traj 0 y₀ d₁')).mono
        fun t ht ↦ ⟨ht.1, WithTop.coe_lt_top _⟩, fun t _ ↦ ?_⟩
    have hVe : (fun s ↦ V (φc s 0 y₀ d₁')) =
        fun s ↦ Real.exp (-14 * s) * (y₀ 0) ^ 2 + Real.exp (-16 * s) * (y₀ 1) ^ 2 := by
      ext s; dsimp only [V, φc]; rw [euclid2_norm_sq]
      simp only [sub_zero, diagExpFlow_apply_zero, diagExpFlow_apply_one, mul_pow,
        ← Real.exp_nat_mul, show (2 : ℕ) * (-7 * s) = -14 * s by norm_num; ring,
        show (2 : ℕ) * (-8 * s) = -16 * s by norm_num; ring]
    have hWe : (fun s ↦ W (φc s 0 y₀ d₁')) =
        fun s ↦ Real.exp (-14 * s) * (y₀ 0) ^ 2 - Real.exp (-16 * s) * (y₀ 1) ^ 2 := by
      ext s; simp only [W, φc, sub_zero, diagExpFlow_apply_zero, diagExpFlow_apply_one,
        mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * (-7 * s) = -14 * s by norm_num; ring,
        show (2 : ℕ) * (-8 * s) = -16 * s by norm_num; ring]
    have hdV : HasDerivAt (fun s ↦ V (φc s 0 y₀ d₁'))
        (-14 * Real.exp (-14 * t) * (y₀ 0) ^ 2 + -16 * Real.exp (-16 * t) * (y₀ 1) ^ 2) t := by
      rw [hVe]; exact (hasDerivAt_exp_mul_const (-14) ((y₀ 0) ^ 2) t).add
        (hasDerivAt_exp_mul_const (-16) ((y₀ 1) ^ 2) t)
    have hdW : HasDerivAt (fun s ↦ W (φc s 0 y₀ d₁'))
        (-14 * Real.exp (-14 * t) * (y₀ 0) ^ 2 - -16 * Real.exp (-16 * t) * (y₀ 1) ^ 2) t := by
      rw [hWe]; exact (hasDerivAt_exp_mul_const (-14) ((y₀ 0) ^ 2) t).sub
        (hasDerivAt_exp_mul_const (-16) ((y₀ 1) ^ 2) t)
    refine ⟨_, _, hdV.hasDerivWithinAt, hdW.hasDerivWithinAt, fun _ _ ↦ ?_, fun _ _ ↦ ?_,
      fun hW0 hne _ ↦ ?_⟩
    · rw [congr_fun hVe t]; nlinarith [sq_nonneg (y₀ 0), sq_nonneg (y₀ 1),
        Real.exp_pos (-14 * t), Real.exp_pos (-16 * t)]
    · rw [congr_fun hVe t]; nlinarith [sq_nonneg (y₀ 0), sq_nonneg (y₀ 1),
        Real.exp_pos (-14 * t), Real.exp_pos (-16 * t)]
    · rw [congr_fun hWe t] at hW0
      have hy1_ne : y₀ 1 ≠ 0 := fun hy1 ↦ by
        have hy0 : y₀ 0 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (by rw [hy1] at hW0; simpa
          using hW0 : Real.exp (-14 * t) * (y₀ 0) ^ 2 = 0)).resolve_left (Real.exp_pos _).ne')
        apply hne; ext i; fin_cases i <;> simp [φc, hy0, hy1]
      nlinarith [sq_pos_of_ne_zero hy1_ne, Real.exp_pos (-16 * t)]
  · intro k; dsimp only [τ]; push_cast; constructor <;> linarith
  · intro a ha; rw [integral_const_mul_inv (by norm_num) ha (by positivity),
      mul_div_cancel_right₀ _ ha.ne']
    linarith [Real.log_neg (by positivity : (0 : ℝ) < 4 / 9) (by norm_num)]
  · intro a ha; rw [integral_const_mul_inv (by norm_num) (by positivity) ha,
      div_mul_eq_div_div, div_right_comm, div_self ha.ne']
    linarith [Real.log_lt_log (by positivity : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) < 1 / (4 / 9)),
      Real.log_two_gt_d9]
  · have hd2_norm : ‖d₂‖ ≤ 1 := (BoundedContinuousFunction.norm_le (by norm_num)).mpr fun _ ↦ by
      simp [d₂]
    have h0_norm : (‖(0 : LocStepSignal)‖ : ℝ) = 0 := norm_zero
    have hmax : max ‖(0 : LocStepSignal)‖ ‖d₂‖ ≤ 1 := max_le (by linarith [h0_norm]) hd2_norm
    dsimp only; linarith
  · have hp0 : firstImpulseIdx τ 0 = 0 := (firstImpulseIdx_eq_zero_iff hτ 0).mpr (by simp [τ])
    have hd2_ev : ∀ k : ℕ, bcfNatEval₂ d₂ k = 1 := fun _ ↦ rfl
    have hind : ∀ k : ℕ, ∃ c c' : ℝ, 0 ≤ c ∧ c ≤ 1 / 8 ∧ 4 ≤ c' ∧ c' ≤ 9 ∧
        φ (τ k) 0 !₂[1 / 8, 0] 0 d₂ = !₂[c, 0] ∧
        trajRight bcfNatEval₂ g τ φ k 0 !₂[1 / 8, 0] 0 d₂ = !₂[c', 0] := by
      intro k; induction k with
      | zero =>
        have h0 : φ (τ 0) 0 !₂[1 / 8, 0] 0 d₂ = !₂[1 / 8, 0] := by
          rw [show τ 0 = 0 by simp [τ], hsys.init]
        have hn : ‖(!₂[(1 / 8 : ℝ), 0] : X)‖ ^ 2 = 1 / 64 := by
          rw [euclid2_norm_fst0 (by positivity)]; norm_num
        refine ⟨1 / 8, (1 / 2) * (1 / 8) + (8 / (1 + 64 * ‖(!₂[1 / 8, 0] : X)‖ ^ 2)) * 1,
          by positivity, le_rfl, by rw [hn]; norm_num, by rw [hn]; norm_num, h0, ?_⟩
        simp only [trajRight_def, h0, hd2_ev, g, abs_one, mul_one]; rw [euclid2_smul_add]
        congr 1; ext i; fin_cases i <;> simp
      | succ k ih =>
        obtain ⟨c, c', _, _, _, hc'9, _, htrk⟩ := ih
        have hstep := hsys.eq_flow_step (hp0 ▸ Nat.zero_le k) (hτ.1 (Nat.lt_succ_self k))
          le_rfl !₂[1 / 8, 0] 0 d₂
        rw [htrk] at hstep
        have hdt : τ (k + 1) - τ k = 1 := by dsimp [τ]; push_cast; ring
        have hφ_succ : φ (τ (k + 1)) 0 !₂[1 / 8, 0] 0 d₂ = !₂[Real.exp (-7) * c', 0] := by
          rw [hstep]; ext i; fin_cases i <;> simp [φc, hdt]
        let c1 := Real.exp (-7) * c'
        have hc1_0 : 0 ≤ c1 := mul_nonneg (Real.exp_pos _).le (by linarith)
        have hc1_le : c1 ≤ 1 / 8 :=
          (mul_le_mul exp_neg_seven_le hc'9 (by linarith) (by positivity)).trans (by norm_num)
        have hn1 : ‖(!₂[c1, 0] : X)‖ ^ 2 = c1 ^ 2 := by rw [euclid2_norm_fst0 hc1_0]
        have hdenom1 : 1 + 64 * c1 ^ 2 ≤ 2 := by nlinarith [sq_nonneg c1]
        refine ⟨c1, (1 / 2) * c1 + (8 / (1 + 64 * ‖(!₂[c1, 0] : X)‖ ^ 2)) * 1,
          hc1_0, hc1_le, ?_, ?_, hφ_succ, ?_⟩
        · rw [hn1]; linarith [(le_div_iff₀ (by positivity)).mpr
            (by linarith : 4 * (1 + 64 * c1 ^ 2) ≤ 8)]
        · rw [hn1]; linarith [(div_le_iff₀ (by positivity)).mpr
            (by nlinarith [sq_nonneg c1] : 8 ≤ 8 * (1 + 64 * c1 ^ 2))]
        · simp only [trajRight_def, hφ_succ, hd2_ev, g, c1, abs_one, mul_one]; rw [euclid2_smul_add]
          congr 1; ext i; fin_cases i <;> simp
    refine ⟨fun k ↦ ?_, ⟨1, by simp [hp0, τ], ?_⟩⟩
    · obtain ⟨_, c', _, _, hc'4, _, _, htrk⟩ := hind k
      rw [htrk, euclid2_norm_fst0 (by linarith)]; linarith
    · obtain ⟨c, _, hc0, _, _, _, hφ1, _⟩ := hind 1
      rw [show φ 1 0 !₂[1 / 8, 0] 0 d₂ = !₂[c, 0] by simpa [show τ 1 = 1 by simp [τ]] using hφ1,
        euclid2_norm_fst0 hc0]; linarith

end Lemma2Erratum

/-! ### 3. Counterexample to Constant-Input `HasLieDerivAt` Without Trajectory Regularity -/

section ConstantInputLieErratum

private noncomputable def pc1Rate (d : PiecewiseC1Signal) (s : ℝ) : ℝ :=
  16 * min |deriv (pc1Eval₁ d) s| 1

private lemma pc1Rate_nonneg (d : PiecewiseC1Signal) (s : ℝ) : 0 ≤ pc1Rate d s := by
  dsimp [pc1Rate]; positivity

private lemma pc1Rate_le (d : PiecewiseC1Signal) (s : ℝ) : pc1Rate d s ≤ 16 := by
  dsimp [pc1Rate]; linarith [min_le_right |deriv (pc1Eval₁ d) s| 1]

private lemma pc1Rate_intervalIntegrable (d : PiecewiseC1Signal) (a b : ℝ) :
    IntervalIntegrable (pc1Rate d) volume a b := by
  have hm : Measurable (pc1Rate d) := by
    have habs : Measurable fun s ↦ |deriv (pc1Eval₁ d) s| :=
      continuous_abs.measurable.comp (measurable_deriv (pc1Eval₁ d))
    exact (habs.min measurable_const).const_mul 16
  refine IntervalIntegrable.mono_fun (intervalIntegrable_const (c := (16 : ℝ)))
    hm.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  dsimp only
  rw [Real.norm_of_nonneg (pc1Rate_nonneg d s), Real.norm_of_nonneg (by norm_num)]
  exact pc1Rate_le d s

private noncomputable def pc1Gain (t₀ t : ℝ) (d : PiecewiseC1Signal) : ℝ :=
  Real.exp (∫ s in t₀..t, pc1Rate d s)

private lemma pc1Gain_const (t₀ t ξ : ℝ) : pc1Gain t₀ t (pc1Const ξ) = 1 := by
  have hr : ∀ s : ℝ, pc1Rate (pc1Const ξ) s = 0 := fun s ↦ by
    have hev : pc1Eval₁ (pc1Const ξ) = fun _ ↦ ξ := rfl
    simp [pc1Rate, hev, deriv_const]
  simp [pc1Gain, hr]

/-- Explicit counterexample demonstrating why Definition 5--6 constant-input `HasLieDerivAt`
bounds (`IsConstantInputLieLyapunovFunction`, `ISS-2.tex:322, 470`) are insufficient for
`IsImpulsiveISS` without trajectory right-hand derivative bounds along time-varying inputs:
over `PiecewiseC1Signal` and `ℕ →ᵇ ℝ`, the flow `exp(∫_{t₀}^t 16 min(|d₁'|, 1) ds) • diagExpFlow`
reduces to `diagExpFlow (-1) (-2)` on every constant input (satisfying all assumptions of Theorem 1
including the sharp `x ≠ 0` Chetaev guard), while diverging for `d₁(s) = sin(2π s)`. -/
theorem hasLieDerivAt_insufficient_counterexample :
    ∃ (eval₁ : PiecewiseC1Signal → ℝ → ℝ) (shift : ℝ → PiecewiseC1Signal → PiecewiseC1Signal)
      (constSig : ℝ → PiecewiseC1Signal) (eval₂ : (ℕ →ᵇ ℝ) → ℕ → ℝ)
      (φc : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → PiecewiseC1Signal → EuclideanSpace ℝ (Fin 2))
      (ε : ℝ → EuclideanSpace ℝ (Fin 2) → PiecewiseC1Signal → WithTop ℝ)
      (g : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)) (τ : ℕ → ℝ)
      (φ : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) → PiecewiseC1Signal → (ℕ →ᵇ ℝ) →
        EuclideanSpace ℝ (Fin 2))
      (V W : EuclideanSpace ℝ (Fin 2) → ℝ) (α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ : ℝ → ℝ) (θ₁ θ₂ δ : ℝ),
      IsContinuousInputSpace eval₁ shift constSig ∧
      IsConcatClosedInputSpace eval₁ ∧
      IsDiscreteInputSpace eval₂ ∧
      IsImpulsiveSystem eval₁ shift eval₂ φc ε g τ φ ∧ SatisfiesGrowthAssumption φc g ∧
      IsConstantInputLieLyapunovFunction constSig φc g V W α₁ α₂ χ φ₁ φ₂ ψ₁ ψ₂ ∧ 0 < δ ∧
      (∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂) ∧
      (∀ a > 0, ∫ s in a..(ψ₁ a), (φ₁ s)⁻¹ ≤ θ₁ - δ) ∧
      (∀ a > 0, θ₂ + δ ≤ ∫ s in (ψ₂ a)..a, (φ₂ s)⁻¹) ∧ ¬ IsImpulsiveISS φ := by
  let X := EuclideanSpace ℝ (Fin 2)
  let φc : ℝ → ℝ → X → PiecewiseC1Signal → X :=
    fun t t₀ x d₁ ↦ pc1Gain t₀ t d₁ • diagExpFlow (-1) (-2) t t₀ x
  let ε : ℝ → X → PiecewiseC1Signal → WithTop ℝ := fun _ _ _ ↦ ⊤
  let g : X → ℝ → X := fun x _ ↦ (1 / 2 : ℝ) • x
  let τ : ℕ → ℝ := fun k ↦ (k : ℝ)
  let φ := impulsiveTraj bcfNatEval₂ φc g τ
  let V : X → ℝ := fun x ↦ ‖x‖ ^ 2
  let W : X → ℝ := fun x ↦ (x 0) ^ 2 - (x 1) ^ 2
  have hc : IsContinuousDynSysWithInputs pc1Eval₁ pc1Shift φc ε := by
    refine ⟨fun _ _ _ ↦ WithTop.coe_lt_top 0, fun t₀ x d₁ ↦ ?_, fun t x d₁ ↦ ?_,
      fun t₀ t x d₁ d₁' ht hε heq ↦ ?_, fun t₀ τ' t x d₁ h1 h2 _ _ ↦ ?_, fun _ _ _ _ ↦ rfl,
      fun t₀ τ' t x d₁ ht _ ↦ ?_⟩
    · have hint_cont : Continuous (fun t ↦ ∫ s in t₀..t, pc1Rate d₁ s) :=
        intervalIntegral.continuous_primitive (fun a b ↦ pc1Rate_intervalIntegrable d₁ a b) t₀
      have hdg := diagExpFlow_continuous (-1) (-2) t₀ x
      exact (Real.continuous_exp.comp hint_cont).continuousOn.smul hdg
    · simp only [φc, pc1Gain, intervalIntegral.integral_same, Real.exp_zero, one_smul]
      ext i; fin_cases i <;> simp
    · have hint_eq : ∫ s in t₀..t, pc1Rate d₁ s = ∫ s in t₀..t, pc1Rate d₁' s := by
        rcases eq_or_lt_of_le ht with rfl | ht_lt
        · simp
        · refine intervalIntegral.integral_congr_ae ?_
          have hne_t : ∀ᵐ s ∂volume, s ≠ t := ae_iff.mpr (by simp)
          filter_upwards [hne_t] with s hne hsIoc
          rw [Set.uIoc_of_le ht] at hsIoc
          have hs_mem : s ∈ Ioo t₀ t := ⟨hsIoc.1, lt_of_le_of_ne hsIoc.2 hne⟩
          have hev : pc1Eval₁ d₁ =ᶠ[𝓝 s] pc1Eval₁ d₁' :=
            Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioo t₀ t, isOpen_Ioo.mem_nhds hs_mem,
              fun r hr ↦ heq r (Ioo_subset_Icc_self hr)⟩
          simp only [pc1Rate, hev.deriv_eq]
      dsimp only [φc, pc1Gain]; rw [hint_eq]
    · have hadd := intervalIntegral.integral_add_adjacent_intervals
        (pc1Rate_intervalIntegrable d₁ t₀ τ') (pc1Rate_intervalIntegrable d₁ τ' t)
      have hgain : pc1Gain t₀ t d₁ = pc1Gain τ' t d₁ * pc1Gain t₀ τ' d₁ := by
        dsimp [pc1Gain]; rw [← hadd, add_comm, Real.exp_add]
      dsimp only [φc]
      rw [hgain, mul_smul, smul_comm, diagExpFlow_add (-1) (-2) t₀ τ' t x]
      ext i; fin_cases i <;>
        simp [PiLp.smul_apply, smul_eq_mul, mul_left_comm]
    · have hderiv_sh : ∀ s : ℝ,
          deriv (pc1Eval₁ (pc1Shift τ' d₁)) s = deriv (pc1Eval₁ d₁) (s + τ') := by
        intro s
        have heq_fn : pc1Eval₁ (pc1Shift τ' d₁) = fun r ↦ pc1Eval₁ d₁ (r + τ') := rfl
        rw [heq_fn, deriv_comp_add_const]
      have hrate_sh : ∀ s : ℝ, pc1Rate (pc1Shift τ' d₁) s = pc1Rate d₁ (s + τ') := fun s ↦ by
        simp [pc1Rate, hderiv_sh]
      have hint_sh : ∫ s in t₀..t, pc1Rate (pc1Shift τ' d₁) s =
          ∫ s in (t₀ + τ')..(t + τ'), pc1Rate d₁ s := by
        simp_rw [hrate_sh]; exact intervalIntegral.integral_comp_add_right (pc1Rate d₁) τ'
      have hgain_sh : pc1Gain t₀ t (pc1Shift τ' d₁) = pc1Gain (t₀ + τ') (t + τ') d₁ := by
        dsimp [pc1Gain]; rw [hint_sh]
      dsimp only [φc]; rw [hgain_sh]
      congr 1; ext i; fin_cases i <;> simp [add_sub_add_right_eq_sub]
  have hτ : IsImpulsiveSchedule τ := ⟨Nat.strictMono_cast, tendsto_natCast_atTop_atTop⟩
  have hsys : IsImpulsiveSystem pc1Eval₁ pc1Shift bcfNatEval₂ φc ε g τ φ :=
    isImpulsiveSystem_impulsiveTraj hc hτ
      (fun _ _ _ ↦ WithTop.coe_lt_top _) (fun _ _ _ ↦ WithTop.coe_lt_top _)
  refine ⟨pc1Eval₁, pc1Shift, pc1Const, bcfNatEval₂, φc, ε, g, τ, φ, V, W,
    fun s ↦ s ^ 2, fun s ↦ s ^ 2, id, fun s ↦ 2 * s, fun s ↦ (1 / 2) * s,
    fun s ↦ (1 / 4) * s, fun s ↦ (1 / 4) * s, 1, 1, 1 / 4,
    piecewiseC1Signal_isContinuousInputSpace, piecewiseC1Signal_isConcatClosedInputSpace,
    bcfNat_isDiscreteInputSpace, hsys, ?_, ?_, by positivity, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun s hs ↦ ⟨(Real.exp (16 * s)) • id, id,
        ODE.isClassKInf_mul_left (Real.exp_pos _), ODE.isClassKInf_id, fun t ht x d₁ ↦ ?_⟩,
      ⟨id, id, ODE.isClassKInf_id, ODE.isClassKInf_id, fun x μ ↦ ?_⟩⟩
    · have hint_le : ∫ r in (0 : ℝ)..t, pc1Rate d₁ r ≤ 16 * s := by
        calc ∫ r in (0 : ℝ)..t, pc1Rate d₁ r
            ≤ ∫ _ in (0 : ℝ)..t, (16 : ℝ) := intervalIntegral.integral_mono_on ht.1
              (pc1Rate_intervalIntegrable d₁ 0 t) intervalIntegrable_const
              fun r _ ↦ pc1Rate_le d₁ r
          _ = 16 * t := by simp [mul_comm]
          _ ≤ 16 * s := by nlinarith [ht.2]
      have hgain_le : pc1Gain 0 t d₁ ≤ Real.exp (16 * s) := Real.exp_le_exp.mpr hint_le
      have h1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1] : -1 * (t - 0) ≤ 0)
      have h2 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1] : -2 * (t - 0) ≤ 0)
      have hdiag_le : ‖diagExpFlow (-1) (-2) t 0 x‖ ≤ ‖x‖ := by
        have hsq : ‖diagExpFlow (-1) (-2) t 0 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
          rw [euclid2_norm_sq, euclid2_norm_sq]
          simp only [diagExpFlow_apply_zero, diagExpFlow_apply_one, mul_pow]
          nlinarith [sq_nonneg (x 0), sq_nonneg (x 1),
            pow_le_one₀ (n := 2) (Real.exp_pos _).le h1,
            pow_le_one₀ (n := 2) (Real.exp_pos _).le h2]
        nlinarith [norm_nonneg (diagExpFlow (-1) (-2) t 0 x), norm_nonneg x]
      calc ‖φc t 0 x d₁‖ = pc1Gain 0 t d₁ * ‖diagExpFlow (-1) (-2) t 0 x‖ := by
            dsimp only [φc]
            rw [norm_smul, Real.norm_of_nonneg (by dsimp [pc1Gain]; exact (Real.exp_pos _).le)]
        _ ≤ Real.exp (16 * s) * ‖x‖ := mul_le_mul hgain_le hdiag_le (norm_nonneg _)
            (Real.exp_pos _).le
        _ ≤ Real.exp (16 * s) * ‖x‖ + ‖d₁‖ := le_add_of_nonneg_right (norm_nonneg d₁)
    · rw [show ‖g x μ‖ = (1 / 2) * ‖x‖ by
        dsimp only [g]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]]
      dsimp only [id]; linarith [norm_nonneg x, norm_nonneg μ]
  · have hVcont : Continuous V := continuous_norm.pow 2
    have hWcont : Continuous W := by
      convert euclid2_quad_continuous 1 (-1) using 1; ext x; dsimp [W]; ring
    refine ⟨hVcont, hWcont, by simp [W], ⟨!₂[1, 0], by simp [W]⟩, ⟨!₂[0, 1], by simp [W]⟩,
      ODE.isClassKInf_pow (by decide), ODE.isClassKInf_pow (by decide), ODE.isClassKInf_id,
      isClassP_mul_left (by positivity), isClassP_mul_left (by positivity),
      isClassP_mul_left (by positivity), isClassP_mul_left (by positivity),
      fun x ↦ ⟨le_rfl, le_rfl⟩, fun x ξ ↦ ?_, fun x _ _ _ ↦ ?_, fun x _ _ _ ↦ ?_⟩
    · have hVe : (fun t ↦ V (φc t 0 x (pc1Const ξ))) =
          fun t ↦ Real.exp (-2 * t) * (x 0) ^ 2 + Real.exp (-4 * t) * (x 1) ^ 2 := by
        ext t; dsimp only [V, φc]; rw [pc1Gain_const, one_smul, euclid2_norm_sq]
        simp only [sub_zero, diagExpFlow_apply_zero, diagExpFlow_apply_one, mul_pow,
          ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-1 * t) = -2 * t by push_cast; ring,
          show ((2 : ℕ) : ℝ) * (-2 * t) = -4 * t by push_cast; ring]
      have hWe : (fun t ↦ W (φc t 0 x (pc1Const ξ))) =
          fun t ↦ Real.exp (-2 * t) * (x 0) ^ 2 - Real.exp (-4 * t) * (x 1) ^ 2 := by
        ext t; simp only [W, φc, pc1Gain_const, one_smul, sub_zero, diagExpFlow_apply_zero,
          diagExpFlow_apply_one, mul_pow, ← Real.exp_nat_mul,
          show ((2 : ℕ) : ℝ) * (-1 * t) = -2 * t by push_cast; ring,
          show ((2 : ℕ) : ℝ) * (-2 * t) = -4 * t by push_cast; ring]
      have hdV0 : HasDerivAt (fun t ↦ V (φc t 0 x (pc1Const ξ)))
          (-2 * (x 0) ^ 2 + -4 * (x 1) ^ 2) 0 := by
        rw [hVe]
        have hdv' := (hasDerivAt_exp_mul_const (-2) ((x 0) ^ 2) 0).add
          (hasDerivAt_exp_mul_const (-4) ((x 1) ^ 2) 0)
        exact (hdv'.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by simp)
      have hdW0 : HasDerivAt (fun t ↦ W (φc t 0 x (pc1Const ξ)))
          (-2 * (x 0) ^ 2 - -4 * (x 1) ^ 2) 0 := by
        rw [hWe]
        have hdw' := (hasDerivAt_exp_mul_const (-2) ((x 0) ^ 2) 0).sub
          (hasDerivAt_exp_mul_const (-4) ((x 1) ^ 2) 0)
        exact (hdw'.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
          (by simp)
      have hlieV : HasLieDerivAt pc1Const φc V x ξ (-2 * (x 0) ^ 2 + -4 * (x 1) ^ 2) := by
        have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hdV0).mono_left
          (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
        have h0V : φc 0 0 x (pc1Const ξ) = x := hc.init 0 x (pc1Const ξ)
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        rw [zero_add, h0V, smul_eq_mul, inv_mul_eq_div]
      have hlieW : HasLieDerivAt pc1Const φc W x ξ (-2 * (x 0) ^ 2 - -4 * (x 1) ^ 2) := by
        have ht := (hasDerivAt_iff_tendsto_slope_zero.mp hdW0).mono_left
          (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
        have h0W : φc 0 0 x (pc1Const ξ) = x := hc.init 0 x (pc1Const ξ)
        refine ht.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t _
        rw [zero_add, h0W, smul_eq_mul, inv_mul_eq_div]
      refine ⟨_, _, hlieV, hlieW, fun _ _ ↦ ?_, fun _ _ ↦ ?_, fun hW0 hne _ ↦ ?_⟩
      · dsimp only [V]; rw [euclid2_norm_sq]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      · dsimp only [V]; rw [euclid2_norm_sq]; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      · dsimp only [W] at hW0
        have hx1_ne : x 1 ≠ 0 := fun hx1 ↦ by
          have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by rw [hx1] at hW0; simpa using hW0)
          apply hne; ext i; fin_cases i <;> simp [hx0, hx1]
        nlinarith [sq_pos_of_ne_zero hx1_ne]
    · dsimp only [g, V]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring_nf; exact le_rfl
    · dsimp only [g, V]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring_nf; exact le_rfl
  · intro k; dsimp only [τ]; push_cast; constructor <;> linarith
  · intro a ha; rw [integral_const_mul_inv (by norm_num) ha (by positivity),
      mul_div_cancel_right₀ _ ha.ne']
    linarith [Real.log_neg (by positivity : (0 : ℝ) < 1 / 4) (by norm_num)]
  · intro a ha; rw [integral_const_mul_inv (by norm_num) (by positivity) ha,
      div_mul_eq_div_div, div_right_comm, div_self ha.ne']
    have h4 : (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.log_pow]
    linarith [Real.log_two_gt_d9]
  · intro hiss; obtain ⟨β, γ, hβ, _, hbnd⟩ := hiss 0
    let sinFun : ℝ → ℝ := fun s ↦ Real.sin (2 * Real.pi * s)
    have hsin_cd : ContDiff ℝ 1 sinFun :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have hsin_mem : Memℓp sinFun ∞ := memℓp_infty ⟨1, by
      rintro _ ⟨s, rfl⟩; simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one _⟩
    let d₁ : PiecewiseC1Signal :=
      ⟨⟨sinFun, hsin_mem⟩, fun a b ↦ by
        have : {t ∈ Icc a b | ¬ ContDiffAt ℝ 1 (fun s : ℝ ↦ sinFun s) t} = ∅ := by
          ext t; simp [hsin_cd.contDiffAt]
        exact this ▸ finite_empty⟩
    have hderiv_d1 : ∀ s : ℝ, deriv (pc1Eval₁ d₁) s = 2 * Real.pi * Real.cos (2 * Real.pi * s) := by
      intro s
      have heq : pc1Eval₁ d₁ = sinFun := rfl
      rw [heq]
      have harg : HasDerivAt (fun r : ℝ ↦ 2 * Real.pi * r) (2 * Real.pi) s := by
        simpa only [mul_one] using (hasDerivAt_id' s).const_mul (2 * Real.pi)
      have hc := (Real.hasDerivAt_sin (2 * Real.pi * s)).comp s harg
      rw [show sinFun = Real.sin ∘ fun r : ℝ ↦ 2 * Real.pi * r from rfl, hc.deriv]; ring
    have hrate_step : ∀ k : ℕ, 8 / 3 ≤ ∫ s in (k : ℝ)..((k + 1 : ℕ) : ℝ), pc1Rate d₁ s := by
      intro k
      have hk1 : (k : ℝ) ≤ (k : ℝ) + 1 / 6 := by linarith
      have hk2 : (k : ℝ) + 1 / 6 ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      have hsub1 : ∀ s ∈ Icc (k : ℝ) ((k : ℝ) + 1 / 6), pc1Rate d₁ s = 16 := by
        intro s ⟨hs1, hs2⟩
        have hθ0 : 0 ≤ 2 * Real.pi * (s - (k : ℝ)) := mul_nonneg (by positivity) (by linarith)
        have hθpi : 2 * Real.pi * (s - (k : ℝ)) ≤ Real.pi / 3 := by nlinarith [Real.pi_pos]
        have hcos_eq : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * (s - (k : ℝ))) := by
          have hadd : 2 * Real.pi * s = 2 * Real.pi * (s - (k : ℝ)) + (k : ℝ) * (2 * Real.pi) := by
            ring
          rw [hadd, Real.cos_add_nat_mul_two_pi]
        have hcos_ge : 1 / 2 ≤ Real.cos (2 * Real.pi * s) := by
          rw [hcos_eq, ← Real.cos_pi_div_three]
          exact Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]) hθpi
        have hge1 : 1 ≤ |deriv (pc1Eval₁ d₁) s| := by
          rw [hderiv_d1]
          have hpos_val : 1 ≤ 2 * Real.pi * Real.cos (2 * Real.pi * s) := by
            nlinarith [Real.pi_gt_three]
          exact hpos_val.trans (le_abs_self _)
        simp [pc1Rate, min_eq_right hge1]
      have h1 : (8 / 3 : ℝ) ≤ ∫ s in (k : ℝ)..((k : ℝ) + 1 / 6), pc1Rate d₁ s := by
        have heq_int : ∫ s in (k : ℝ)..((k : ℝ) + 1 / 6), pc1Rate d₁ s =
            ∫ _ in (k : ℝ)..((k : ℝ) + 1 / 6), (16 : ℝ) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [Set.uIcc_of_le hk1] at hs; exact hsub1 s hs
        rw [heq_int]; simp; norm_num
      have h2 : 0 ≤ ∫ s in ((k : ℝ) + 1 / 6)..((k + 1 : ℕ) : ℝ), pc1Rate d₁ s :=
        intervalIntegral.integral_nonneg hk2 fun s _ ↦ pc1Rate_nonneg d₁ s
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (pc1Rate_intervalIntegrable d₁ (k : ℝ) ((k : ℝ) + 1 / 6))
        (pc1Rate_intervalIntegrable d₁ ((k : ℝ) + 1 / 6) ((k + 1 : ℕ) : ℝ))
      linarith
    have hp0 : firstImpulseIdx τ 0 = 0 := (firstImpulseIdx_eq_zero_iff hτ 0).mpr (by simp [τ])
    let x₀ : X := !₂[1, 0]
    have hx₀_norm : ‖x₀‖ = 1 := euclid2_norm_fst0 zero_le_one
    have hind : ∀ k : ℕ, ∃ c : ℝ, (4 / 3 : ℝ) ^ k ≤ c ∧ φ (τ k) 0 x₀ d₁ 0 = c • x₀ := by
      intro k; induction k with
      | zero =>
        refine ⟨1, by norm_num, ?_⟩
        rw [show τ 0 = 0 by simp [τ], hsys.init, one_smul]
      | succ k ih =>
        obtain ⟨c, hc_pow, hφk⟩ := ih
        have hstep := hsys.eq_flow_step (hp0 ▸ Nat.zero_le k) (hτ.1 (Nat.lt_succ_self k))
          le_rfl x₀ d₁ 0
        rw [trajRight_def, hφk] at hstep
        have hg_eq : g (c • x₀) (bcfNatEval₂ (0 : ℕ →ᵇ ℝ) k) = ((1 / 2) * c) • x₀ := by
          dsimp only [g]; rw [smul_smul]
        rw [hg_eq, Nat.succ_eq_add_one] at hstep
        have hdt : τ (k + 1) - τ k = 1 := by dsimp [τ]; push_cast; ring
        have hφ_succ : φ (τ (k + 1)) 0 x₀ d₁ 0 =
            (pc1Gain (τ k) (τ (k + 1)) d₁ * Real.exp (-1) * ((1 / 2) * c)) • x₀ := by
          rw [hstep]; dsimp only [φc]
          have hdiag : diagExpFlow (-1) (-2) (τ (k + 1)) (τ k) (((1 / 2) * c) • x₀) =
              (Real.exp (-1) * ((1 / 2) * c)) • x₀ := by
            rw [show x₀ = !₂[1, 0] from rfl, euclid2_smul, euclid2_smul]
            ext i; fin_cases i
            · simp [hdt]
            · simp
          rw [hdiag, smul_smul, mul_assoc]
        have hgain_ge : Real.exp (8 / 3) ≤ pc1Gain (τ k) (τ (k + 1)) d₁ :=
          Real.exp_le_exp.mpr (by simpa [τ] using hrate_step k)
        have hstep_fac : (4 / 3 : ℝ) ≤ pc1Gain (τ k) (τ (k + 1)) d₁ * Real.exp (-1) * (1 / 2) := by
          have hexp_ge : (8 / 3 : ℝ) ≤ Real.exp (5 / 3) := by
            linarith [Real.add_one_le_exp (5 / 3 : ℝ)]
          have hmul_exp : Real.exp (5 / 3) ≤ pc1Gain (τ k) (τ (k + 1)) d₁ * Real.exp (-1) := by
            have hmul := mul_le_mul_of_nonneg_right hgain_ge (Real.exp_pos (-1)).le
            rwa [← Real.exp_add, show (8 / 3 : ℝ) + -1 = 5 / 3 by norm_num] at hmul
          linarith
        refine ⟨pc1Gain (τ k) (τ (k + 1)) d₁ * Real.exp (-1) * ((1 / 2) * c), ?_, ?_⟩
        · calc (4 / 3 : ℝ) ^ (k + 1) = (4 / 3) * (4 / 3) ^ k := pow_succ' _ k
            _ ≤ (pc1Gain (τ k) (τ (k + 1)) d₁ * Real.exp (-1) * (1 / 2)) * c :=
                mul_le_mul hstep_fac hc_pow (by positivity) (by positivity)
            _ = pc1Gain (τ k) (τ (k + 1)) d₁ * Real.exp (-1) * ((1 / 2) * c) := by ring
        · exact hφ_succ
    have htend : Tendsto (fun k : ℕ ↦ (4 / 3 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    obtain ⟨k, hk_gt⟩ := (htend.eventually_gt_atTop (β ‖x₀‖ 0 + γ (max ‖d₁‖ ‖(0 : ℕ →ᵇ ℝ)‖))).exists
    obtain ⟨c, hc_pow, hφk⟩ := hind k
    have hupper := hbnd x₀ d₁ 0 (τ k) (by simp [τ])
    have hβ_le : β ‖x₀‖ (τ k - 0) ≤ β ‖x₀‖ 0 := by
      rw [sub_zero]; exact hβ.antitoneOn_right (norm_nonneg x₀) le_rfl (by simp [τ]) (by simp [τ])
    have hc_pos : 0 ≤ c := (by positivity : (0 : ℝ) ≤ (4 / 3) ^ k).trans hc_pow
    have hnorm_k : ‖φ (τ k) 0 x₀ d₁ 0‖ = c := by
      rw [hφk, norm_smul, Real.norm_of_nonneg hc_pos, hx₀_norm, mul_one]
    linarith

end ConstantInputLieErratum

end Papers.arxiv_2106_11224

end
