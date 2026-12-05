module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalambos D. Charalambous, Christos
   Kourtellaris, Themistoklis Charalambous, "On the Fragile Rates of Linear Feedback Coding
   Schemes of Gaussian Channels with Memory", arXiv:2106.08610 (v1),
   https://arxiv.org/abs/2106.08610. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08610.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.Algebra.Module.Equiv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Explicit Linear Kalman Filter, Innovations Bijection, and Gaussianity

This module constructs the explicit deterministic linear-filter sequences and invertible causal
continuous linear maps between output prefixes and innovation prefixes for Butman's linear
feedback coding scheme on time-varying autoregressive Gaussian channels, and establishes their
joint Gaussianity, pairwise orthogonality, mutual independence, marginal Gaussian laws, and exact
per-step transmit power under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_08610.kalmanExplicitEst`, `kalmanExplicitInnov`, `kalmanExplicitInput`,
  `kalmanExplicitOutput`, `innovToOutputCLE`, `kalmanEstCLM`, `kalmanPredCLM`: explicit
  linear-filter sequences and invertible causal continuous linear maps between output prefixes and
  innovation prefixes.
* `Papers.arxiv_2106_08610.isCausalLinearFeedback_kalmanExplicit`,
  `hasGaussianLaw_err_and_innovPrefix`, `kalmanExplicit_moments`, `indepFun_err_innovPrefix`,
  `indepFun_err_explicitOutputPrefix`, `kalmanExplicitErr_hasLaw`, `kalmanExplicitInnov_hasLaw`,
  `kalmanExplicitInnov_iIndepFun`, `kalmanExplicitStepPower_eq`: causal linear feedback
  realization, joint Gaussianity, covariance recursions, independence, marginal laws, and second
  moments of the explicit Kalman filter.

## Source correspondence

* `arXiv:2106.08610v1`, Section II, Theorem 2.1(a) (`\label{thm_batman_gen}`,
  `\label{inn_b_a}`--`\label{inn_b_8}`, L985--1025, proof L1052--1072).
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_08610

/-! ### Explicit Deterministic Linear-Filter Sequences and Innovations Bijection -/

/-- Explicit linear-filter sequence $\widetilde{\Theta}_k$ driven directly by $(\Theta, V_0, W)$
via the scalar Kalman gains `kalmanGainRec`. -/
noncomputable def kalmanExplicitEst (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun ω ↦ kalmanGainRec KΘ KV₁ KW c g 0 * (g 0 * Θ ω + V_init ω)
  | k + 1 => fun ω ↦
      let prev := kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω
      prev + kalmanGainRec KΘ KV₁ KW c g (k + 1) *
        ((g (k + 1) - c (k + 1) * g k) * (Θ ω - prev) + W (k + 1) ω)
theorem kalmanExplicitEst_def (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) :
    kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W =
      Nat.rec (fun ω ↦ kalmanGainRec KΘ KV₁ KW c g 0 * (g 0 * Θ ω + V_init ω))
        (fun k prev ω ↦ prev ω + kalmanGainRec KΘ KV₁ KW c g (k + 1) *
          ((g (k + 1) - c (k + 1) * g k) * (Θ ω - prev ω) + W (k + 1) ω)) := by
  ext k ω; induction k with | zero => rfl | succ k ih => simp [kalmanExplicitEst, ih]
@[simp, grind =] theorem kalmanExplicitEst_zero (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (ω : Ω) :
    kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W 0 ω =
      kalmanGainRec KΘ KV₁ KW c g 0 * (g 0 * Θ ω + V_init ω) := by rfl
@[simp, grind =] theorem kalmanExplicitEst_succ (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W (k + 1) ω =
      kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω +
        kalmanGainRec KΘ KV₁ KW c g (k + 1) * ((g (k + 1) - c (k + 1) * g k) *
          (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω) + W (k + 1) ω) := by rfl

/-- Explicit innovation sequence $\widetilde{I}_k$ associated with `kalmanExplicitEst`. -/
noncomputable def kalmanExplicitInnov (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun ω ↦ g 0 * Θ ω + V_init ω
  | k + 1 => fun ω ↦
      (g (k + 1) - c (k + 1) * g k) *
        (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω) + W (k + 1) ω
theorem kalmanExplicitInnov_def (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) :
    kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W = fun k ↦ match k with
      | 0 => fun ω ↦ g 0 * Θ ω + V_init ω
      | k + 1 => fun ω ↦ (g (k + 1) - c (k + 1) * g k) *
          (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω) + W (k + 1) ω := by rfl
@[simp, grind =] theorem kalmanExplicitInnov_zero (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (ω : Ω) :
    kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W 0 ω = g 0 * Θ ω + V_init ω := by rfl
@[simp, grind =] theorem kalmanExplicitInnov_succ (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W (k + 1) ω =
      (g (k + 1) - c (k + 1) * g k) *
        (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω) + W (k + 1) ω := by rfl

/-- Explicit Butman channel input sequence $\widetilde{X}_k$ driven by `kalmanExplicitEst`. -/
noncomputable def kalmanExplicitInput (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => fun ω ↦ g 0 * Θ ω
  | k + 1 => fun ω ↦ g (k + 1) * (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω)
theorem kalmanExplicitInput_def (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) :
    kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W = fun k ↦ match k with
      | 0 => fun ω ↦ g 0 * Θ ω
      | k + 1 => fun ω ↦
          g (k + 1) * (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω) := by rfl
@[simp, grind =] theorem kalmanExplicitInput_zero (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (ω : Ω) :
    kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W 0 ω = g 0 * Θ ω := by rfl
@[simp, grind =] theorem kalmanExplicitInput_succ (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W (k + 1) ω =
      g (k + 1) * (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω) := by rfl

/-- Explicit Butman channel output sequence $\widetilde{Y}_k = \widetilde{X}_k + V_k$. -/
noncomputable def kalmanExplicitOutput (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W k ω + arNoiseNoInitSeq c V_init W k ω
theorem kalmanExplicitOutput_def (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) :
    kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W = fun k ω ↦
      kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W k ω + arNoiseNoInitSeq c V_init W k ω := by rfl
@[simp, grind =] theorem kalmanExplicitOutput_apply (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W k ω =
      kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W k ω + arNoiseNoInitSeq c V_init W k ω := by rfl

/-- Expansion of `kalmanExplicitEst` as a weighted sum of explicit innovations up to step `k`. -/
theorem kalmanExplicitEst_eq_sum (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω =
      ∑ j : Fin (k + 1), kalmanGainRec KΘ KV₁ KW c g j.val *
        kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W j.val ω := by
  induction k with | zero => simp | succ k ih => rw [Fin.sum_univ_castSucc]; simp [ih]

private theorem kalmanExplicitOutput_zero_eq (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (ω : Ω) :
    kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W 0 ω =
      kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W 0 ω := by simp

private theorem kalmanExplicitOutput_succ_eq (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W (m + 1) ω =
      kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W (m + 1) ω +
        c (m + 1) * kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W m ω -
        c (m + 1) * g m * kalmanGainRec KΘ KV₁ KW c g m *
          kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W m ω := by
  cases m with | zero => simp; ring | succ k => simp; ring

private noncomputable def innovToOutputSeq (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => u 0
  | m + 1 => u (m + 1) + c (m + 1) * innovToOutputSeq KΘ KV₁ KW c g u m -
      c (m + 1) * g m * kalmanGainRec KΘ KV₁ KW c g m * u m

private noncomputable def outputToInnovSeq (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => y 0
  | m + 1 => y (m + 1) - c (m + 1) * y m +
      c (m + 1) * g m * kalmanGainRec KΘ KV₁ KW c g m * outputToInnovSeq KΘ KV₁ KW c g y m

private theorem innovToOutputSeq_congr {KΘ KV₁ : ℝ} {KW c g u₁ u₂ : ℕ → ℝ} :
    ∀ {k : ℕ}, (∀ j ≤ k, u₁ j = u₂ j) →
      innovToOutputSeq KΘ KV₁ KW c g u₁ k = innovToOutputSeq KΘ KV₁ KW c g u₂ k
  | 0, h => h 0 le_rfl
  | m + 1, h => by
    simp only [innovToOutputSeq, h (m + 1) le_rfl, h m (Nat.le_succ m),
      innovToOutputSeq_congr fun j hj ↦ h j (hj.trans (Nat.le_succ m))]

private theorem outputToInnovSeq_congr {KΘ KV₁ : ℝ} {KW c g y₁ y₂ : ℕ → ℝ} :
    ∀ {k : ℕ}, (∀ j ≤ k, y₁ j = y₂ j) →
      outputToInnovSeq KΘ KV₁ KW c g y₁ k = outputToInnovSeq KΘ KV₁ KW c g y₂ k
  | 0, h => h 0 le_rfl
  | m + 1, h => by
    simp only [outputToInnovSeq, h (m + 1) le_rfl, h m (Nat.le_succ m),
      outputToInnovSeq_congr fun j hj ↦ h j (hj.trans (Nat.le_succ m))]

private theorem outputToInnovSeq_innovToOutputSeq (KΘ KV₁ : ℝ) (KW c g u : ℕ → ℝ) :
    ∀ k, outputToInnovSeq KΘ KV₁ KW c g (innovToOutputSeq KΘ KV₁ KW c g u) k = u k
  | 0 => rfl
  | m + 1 => by
    simp only [outputToInnovSeq, innovToOutputSeq,
      outputToInnovSeq_innovToOutputSeq KΘ KV₁ KW c g u m]; ring

private theorem innovToOutputSeq_outputToInnovSeq (KΘ KV₁ : ℝ) (KW c g y : ℕ → ℝ) :
    ∀ k, innovToOutputSeq KΘ KV₁ KW c g (outputToInnovSeq KΘ KV₁ KW c g y) k = y k
  | 0 => rfl
  | m + 1 => by
    simp only [innovToOutputSeq, outputToInnovSeq,
      innovToOutputSeq_outputToInnovSeq KΘ KV₁ KW c g y m]; ring

private theorem innovToOutputSeq_linear (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) (a : ℝ) (u₁ u₂ : ℕ → ℝ) :
    ∀ k, innovToOutputSeq KΘ KV₁ KW c g (fun j ↦ a * u₁ j + u₂ j) k =
      a * innovToOutputSeq KΘ KV₁ KW c g u₁ k + innovToOutputSeq KΘ KV₁ KW c g u₂ k
  | 0 => rfl
  | m + 1 => by
    simp only [innovToOutputSeq, innovToOutputSeq_linear KΘ KV₁ KW c g a u₁ u₂ m]; ring

private def extZeroFin {n : ℕ} (u : Fin n → ℝ) (j : ℕ) : ℝ :=
  if hj : j < n then u ⟨j, hj⟩ else 0

/-- Causal unit-lower-triangular continuous linear equivalence mapping the innovation prefix
$(\widetilde{I}_0, \dots, \widetilde{I}_{n-1})$ to the output prefix
$(\widetilde{Y}_0, \dots, \widetilde{Y}_{n-1})$. -/
noncomputable def innovToOutputCLE (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) (n : ℕ) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u i ↦ innovToOutputSeq KΘ KV₁ KW c g (extZeroFin u) i.val
      invFun := fun y i ↦ outputToInnovSeq KΘ KV₁ KW c g (extZeroFin y) i.val
      map_add' := fun u₁ u₂ ↦ by
        ext i
        have hlin := innovToOutputSeq_linear KΘ KV₁ KW c g 1 (extZeroFin u₁) (extZeroFin u₂) i.val
        simp only [one_mul] at hlin; dsimp only [Pi.add_apply]; rw [← hlin]
        exact innovToOutputSeq_congr fun j hj ↦ by simp [extZeroFin, lt_of_le_of_lt hj i.isLt]
      map_smul' := fun a u ↦ by
        ext i
        have hlin := innovToOutputSeq_linear KΘ KV₁ KW c g a (extZeroFin u) 0 i.val
        have h0 : ∀ k, innovToOutputSeq KΘ KV₁ KW c g 0 k = 0 := fun k ↦ by
          induction k with | zero => rfl | succ m ih => simp [innovToOutputSeq, ih]
        simp only [Pi.zero_apply, add_zero, h0, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
          at hlin ⊢
        rw [← hlin]
        exact innovToOutputSeq_congr fun j hj ↦ by simp [extZeroFin, lt_of_le_of_lt hj i.isLt]
      left_inv := fun u ↦ by
        ext i; dsimp only
        rw [outputToInnovSeq_congr (y₂ := innovToOutputSeq KΘ KV₁ KW c g (extZeroFin u))
          fun j hj ↦ by simp [extZeroFin, lt_of_le_of_lt hj i.isLt]]
        rw [outputToInnovSeq_innovToOutputSeq]; simp [extZeroFin, i.isLt]
      right_inv := fun y ↦ by
        ext i; dsimp only
        rw [innovToOutputSeq_congr (u₂ := outputToInnovSeq KΘ KV₁ KW c g (extZeroFin y))
          fun j hj ↦ by simp [extZeroFin, lt_of_le_of_lt hj i.isLt]]
        rw [innovToOutputSeq_outputToInnovSeq]; simp [extZeroFin, i.isLt] }

/-- Pointwise identity relating the explicit innovation prefix and explicit output prefix via
`innovToOutputCLE`. -/
@[simp, grind =] theorem innovToOutputCLE_prefixTuple (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    innovToOutputCLE KΘ KV₁ KW c g n
        (prefixTuple (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W) n ω) =
      prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) n ω := by
  have hseq : ∀ k, innovToOutputSeq KΘ KV₁ KW c g
      (fun j ↦ kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W j ω) k =
      kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W k ω := by
    intro k; induction k with
    | zero => exact (kalmanExplicitOutput_zero_eq KΘ KV₁ KW c g Θ V_init W ω).symm
    | succ m ih => simp only [innovToOutputSeq, ih, kalmanExplicitOutput_succ_eq]
  ext i; rw [prefixTuple_apply]
  change innovToOutputSeq KΘ KV₁ KW c g
      (extZeroFin (prefixTuple (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W) n ω)) i.val = _
  rw [← hseq i.val]
  exact innovToOutputSeq_congr fun j hj ↦ by simp [extZeroFin, lt_of_le_of_lt hj i.isLt]

/-- Inverse identity recovering the explicit innovation prefix from the explicit output prefix
via `(innovToOutputCLE ...).symm`. -/
@[simp, grind =] theorem innovToOutputCLE_symm_prefixTuple (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ)
    {Ω : Type*} (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (innovToOutputCLE KΘ KV₁ KW c g n).symm
        (prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) n ω) =
      prefixTuple (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W) n ω := by
  exact (innovToOutputCLE KΘ KV₁ KW c g n).symm_apply_eq.mpr
    (innovToOutputCLE_prefixTuple KΘ KV₁ KW c g Θ V_init W n ω).symm

/-- Continuous linear functional expressing $\widetilde{\Theta}_k(\omega)$ directly in terms of
the output prefix $(\widetilde{Y}_0(\omega), \dots, \widetilde{Y}_k(\omega))$. -/
noncomputable def kalmanEstCLM (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) (k : ℕ) :
    (Fin (k + 1) → ℝ) →L[ℝ] ℝ :=
  (∑ j : Fin (k + 1), kalmanGainRec KΘ KV₁ KW c g j.val •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) j).comp
    (innovToOutputCLE KΘ KV₁ KW c g (k + 1)).symm.toContinuousLinearMap

/-- Pointwise evaluation of `kalmanEstCLM` on the explicit output prefix recovers
`kalmanExplicitEst`. -/
@[simp, grind =] theorem kalmanEstCLM_prefixTuple (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    kalmanEstCLM KΘ KV₁ KW c g k
        (prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) (k + 1) ω) =
      kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω := by
  simp [kalmanEstCLM, kalmanExplicitEst_eq_sum]

/-- Continuous linear functional expressing the one-step output predictor
$c_{k+1}\widetilde{Y}_k - c_{k+1} g_k \gamma_k \widetilde{I}_k$ as a function of
$(\widetilde{Y}_0, \dots, \widetilde{Y}_k)$. -/
noncomputable def kalmanPredCLM (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) (k : ℕ) :
    (Fin (k + 1) → ℝ) →L[ℝ] ℝ :=
  c (k + 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k) -
    (c (k + 1) * g k * kalmanGainRec KΘ KV₁ KW c g k) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) (Fin.last k)).comp
        (innovToOutputCLE KΘ KV₁ KW c g (k + 1)).symm.toContinuousLinearMap

/-- One-step output decomposition
$\widetilde{Y}_{k+1} = \mathrm{pred}(\widetilde{Y}^{k+1}) + \widetilde{I}_{k+1}$. -/
theorem kalmanPredCLM_prefixTuple (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W (k + 1) ω =
      kalmanPredCLM KΘ KV₁ KW c g k
          (prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) (k + 1) ω) +
        kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W (k + 1) ω := by
  simp only [kalmanPredCLM, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    innovToOutputCLE_symm_prefixTuple, ContinuousLinearMap.proj_apply, prefixTuple_apply,
    Fin.val_last, smul_eq_mul, kalmanExplicitOutput_succ_eq]
  ring

private noncomputable def kalmanBeta (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) :
    (m : ℕ) → Fin m → ℝ
  | 0, j => Fin.elim0 j
  | m + 1, j => -g (m + 1) * kalmanEstCLM KΘ KV₁ KW c g m (Pi.single j 1)

/-- The explicit Butman sequences $(\widetilde{X}, \widetilde{Y})$ form a genuine $n$-step causal
linear feedback coding strategy without initial state everywhere on $\Omega$. -/
theorem isCausalLinearFeedback_kalmanExplicit (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (n : ℕ) :
    IsCausalLinearFeedback Θ (arNoiseNoInitSeq c V_init W) n
      (fun k ↦ kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W k.val)
      (fun k ↦ kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W k.val) := by
  rw [isCausalLinearFeedback_iff]
  refine ⟨fun k ↦ g k.val, fun k j ↦ kalmanBeta KΘ KV₁ KW c g k.val j, ?_, ?_⟩
  · intro ⟨k, hk⟩ ω
    cases k with
    | zero => simp
    | succ m =>
      have hdecomp : prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) (m + 1) ω =
          ∑ j : Fin (m + 1),
            kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W j.val ω • Pi.single j (1 : ℝ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      have hlin := congr_arg (kalmanEstCLM KΘ KV₁ KW c g m) hdecomp
      rw [kalmanEstCLM_prefixTuple, map_sum] at hlin
      simp only [kalmanExplicitInput_succ, hlin, map_smul, smul_eq_mul, mul_sub, Finset.mul_sum]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [kalmanBeta]; ring
  · intro k ω; simp

/-! ### Joint Gaussianity, Orthogonality, and Mutual Independence of Explicit Innovations -/

private def shockTuple {Ω : Type*} (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    Fin (m + 2) → ℝ :=
  fun idx ↦ noInitShockFamily Θ V_init W idx.val ω

private noncomputable def estShockCLM (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) (m : ℕ) :
    (k : ℕ) → k ≤ m → (Fin (m + 2) → ℝ) →L[ℝ] ℝ
  | 0, _ =>
      kalmanGainRec KΘ KV₁ KW c g 0 •
        (g 0 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin (m + 2)) +
          ContinuousLinearMap.proj (R := ℝ) (1 : Fin (m + 2)))
  | k + 1, hk =>
      let prev := estShockCLM KΘ KV₁ KW c g m k (Nat.le_of_succ_le hk)
      prev + kalmanGainRec KΘ KV₁ KW c g (k + 1) •
        ((g (k + 1) - c (k + 1) * g k) •
          (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (m + 2)) - prev) +
          ContinuousLinearMap.proj (R := ℝ) ⟨k + 2, by omega⟩)

private noncomputable def innovShockCLM (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) (m : ℕ) :
    (k : ℕ) → k ≤ m → (Fin (m + 2) → ℝ) →L[ℝ] ℝ
  | 0, _ =>
      g 0 • ContinuousLinearMap.proj (R := ℝ) (0 : Fin (m + 2)) +
        ContinuousLinearMap.proj (R := ℝ) (1 : Fin (m + 2))
  | k + 1, hk =>
      (g (k + 1) - c (k + 1) * g k) •
        (ContinuousLinearMap.proj (R := ℝ) (0 : Fin (m + 2)) -
          estShockCLM KΘ KV₁ KW c g m k (Nat.le_of_succ_le hk)) +
        ContinuousLinearMap.proj (R := ℝ) ⟨k + 2, by omega⟩

private theorem estShockCLM_apply (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m) (ω : Ω),
      estShockCLM KΘ KV₁ KW c g m k hk (shockTuple Θ V_init W m ω) =
        kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω
  | 0, _, ω => by simp [estShockCLM, shockTuple]; ring
  | k + 1, hk, ω => by
    simp [estShockCLM, shockTuple,
      estShockCLM_apply KΘ KV₁ KW c g Θ V_init W m k (Nat.le_of_succ_le hk) ω]
    ring

private theorem innovShockCLM_apply (KΘ KV₁ : ℝ) (KW c g : ℕ → ℝ) {Ω : Type*}
    (Θ V_init : Ω → ℝ) (W : ℕ → Ω → ℝ) (m : ℕ) (k : ℕ) (hk : k ≤ m) (ω : Ω) :
    innovShockCLM KΘ KV₁ KW c g m k hk (shockTuple Θ V_init W m ω) =
      kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W k ω := by
  cases k with
  | zero => simp [innovShockCLM, shockTuple]
  | succ k =>
    simp [innovShockCLM, shockTuple,
      estShockCLM_apply KΘ KV₁ KW c g Θ V_init W m k (Nat.le_of_succ_le hk) ω]

private theorem hasGaussianLaw_shockTuple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (m : ℕ) :
    HasGaussianLaw (shockTuple Θ V_init W m) P := by
  rw [isARNoiseNoInit_iff] at h
  rcases h with ⟨_, _, _, _, _, _, hLΘ, hLV, hLW, hIndep⟩
  have hGauss : ∀ idx : Fin (m + 2),
      HasGaussianLaw (noInitShockFamily Θ V_init W idx.val) P := by
    rintro ⟨_ | _ | k, _⟩
    · simpa using hLΘ.hasGaussianLaw
    · simpa using hLV.hasGaussianLaw
    · simpa using (hLW k).hasGaussianLaw
  exact iIndepFun.hasGaussianLaw hGauss (hIndep.precomp Fin.val_injective)

private theorem integral_shockTuple_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (m : ℕ) (idx : Fin (m + 2)) :
    ∫ ω, shockTuple Θ V_init W m ω idx ∂P = 0 := by
  rw [isARNoiseNoInit_iff] at h
  rcases h with ⟨_, _, _, _, _, _, hLΘ, hLV, hLW, _⟩
  rcases idx with ⟨_ | _ | k, _⟩
  · simpa [shockTuple] using hLΘ.integral_eq.trans integral_id_gaussianReal
  · simpa [shockTuple] using hLV.integral_eq.trans integral_id_gaussianReal
  · simpa [shockTuple] using (hLW k).integral_eq.trans integral_id_gaussianReal

private theorem integral_clm_shockTuple {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) {m : ℕ} (L : (Fin (m + 2) → ℝ) →L[ℝ] ℝ) :
    ∫ ω, L (shockTuple Θ V_init W m ω) ∂P = 0 := by
  have hG := hasGaussianLaw_shockTuple h m
  rw [L.integral_comp_comm hG.integrable]
  have h0 : ∫ ω, shockTuple Θ V_init W m ω ∂P = 0 := by
    ext idx
    rw [Pi.zero_apply]
    change (ContinuousLinearMap.proj (R := ℝ) idx) (∫ ω, shockTuple Θ V_init W m ω ∂P) = 0
    rw [← (ContinuousLinearMap.proj (R := ℝ) idx).integral_comp_comm hG.integrable]
    exact integral_shockTuple_eval h m idx
  rw [h0, map_zero]

/-- Joint Gaussianity of the estimation error $\Theta - \widetilde{\Theta}_k$ and the explicit
innovation prefix $(\widetilde{I}_0, \dots, \widetilde{I}_k)$ under `IsARNoiseNoInit`. -/
theorem hasGaussianLaw_err_and_innovPrefix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    HasGaussianLaw (fun ω ↦
      (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω,
        prefixTuple (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W) (k + 1) ω)) P := by
  let L_err : (Fin (k + 2) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (0 : Fin (k + 2)) - estShockCLM KΘ KV₁ KW c g k k le_rfl
  let L_inn : (Fin (k + 2) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ) :=
    ContinuousLinearMap.pi fun j : Fin (k + 1) ↦ innovShockCLM KΘ KV₁ KW c g k j.val (by omega)
  have hG := (hasGaussianLaw_shockTuple h k).map_fun (L_err.prod L_inn)
  refine hG.congr (.of_forall fun ω ↦ Prod.ext ?_ ?_)
  · simp [L_err, shockTuple, estShockCLM_apply KΘ KV₁ KW c g Θ V_init W k k le_rfl ω]
  · ext j
    simp [L_inn, innovShockCLM_apply KΘ KV₁ KW c g Θ V_init W k j.val (by omega) ω]

private theorem indepFun_shockTuple_next {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    IndepFun (shockTuple Θ V_init W k) (W (k + 1)) P := by
  rw [isARNoiseNoInit_iff] at h
  rcases h with ⟨_, _, _, hMΘ, hMV, hMW, _, _, _, hIndep⟩
  have hMeas : ∀ idx : ℕ, Measurable (noInitShockFamily Θ V_init W idx) := by
    rintro (_ | _ | m)
    · simpa using hMΘ
    · simpa using hMV
    · simpa using hMW m
  let S : Finset ℕ := Finset.range (k + 2)
  let T : Finset ℕ := {k + 2}
  have hST : Disjoint S T := by simp [S, T]
  have hInd := hIndep.indepFun_finset S T hST hMeas
  have hComp := hInd.comp
    (measurable_pi_iff.mpr fun idx : Fin (k + 2) ↦
      measurable_pi_apply (⟨idx.val, Finset.mem_range.mpr idx.isLt⟩ : S))
    (measurable_pi_apply (⟨k + 2, Finset.mem_singleton_self _⟩ : T))
  exact hComp.congr (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ by simp)

private theorem covariance_kalman_step {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {E Z : Ω → ℝ} (hE : MemLp E 2 P) (hZ : MemLp Z 2 P)
    {α σE σZ : ℝ} (hσE : 0 ≤ σE) (hσZ : 0 < σZ)
    (hVE : Var[E; P] = σE) (hVZ : Var[Z; P] = σZ) (hEZ : cov[E, Z; P] = 0) :
    let Inew : Ω → ℝ := fun ω ↦ α * E ω + Z ω
    let γ : ℝ := (α * σE) / (α ^ 2 * σE + σZ)
    let Enew : Ω → ℝ := fun ω ↦ E ω - γ * Inew ω
    Var[Inew; P] = α ^ 2 * σE + σZ ∧
      cov[Enew, Inew; P] = 0 ∧
      Var[Enew; P] = (σZ * σE) / (α ^ 2 * σE + σZ) := by
  intro Inew γ Enew
  have hden : 0 < α ^ 2 * σE + σZ := add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hσE) hσZ
  have hI : MemLp Inew 2 P := (hE.const_mul α).add hZ
  have hEnew : MemLp Enew 2 P := hE.sub (hI.const_mul γ)
  have hEI : cov[E, Inew; P] = α * σE := by
    have : Inew = (fun ω ↦ α * E ω) + Z := rfl
    rw [covariance_comm, this, covariance_add_left (hE.const_mul α) hZ hE,
      covariance_const_mul_left, covariance_self hE.aemeasurable, hVE,
      covariance_comm Z E, hEZ, add_zero]
  have hZI : cov[Z, Inew; P] = σZ := by
    have : Inew = (fun ω ↦ α * E ω) + Z := rfl
    rw [covariance_comm, this, covariance_add_left (hE.const_mul α) hZ hZ,
      covariance_const_mul_left, hEZ, mul_zero, zero_add, covariance_self hZ.aemeasurable, hVZ]
  have hVI : Var[Inew; P] = α ^ 2 * σE + σZ := by
    rw [← covariance_self hI.aemeasurable]
    change cov[(fun ω ↦ α * E ω) + Z, Inew; P] = _
    rw [covariance_add_left (hE.const_mul α) hZ hI, covariance_const_mul_left, hEI, hZI]
    ring
  have hCovNew : cov[Enew, Inew; P] = 0 := by
    change cov[E - (fun ω ↦ γ * Inew ω), Inew; P] = 0
    rw [covariance_sub_left hE (hI.const_mul γ) hI, covariance_const_mul_left,
      covariance_self hI.aemeasurable, hEI, hVI]
    dsimp only [γ]
    field_simp [hden.ne']
    ring
  have hVEnew : Var[Enew; P] = (σZ * σE) / (α ^ 2 * σE + σZ) := by
    rw [← covariance_self hEnew.aemeasurable, covariance_comm]
    change cov[E - (fun ω ↦ γ * Inew ω), Enew; P] = _
    rw [covariance_sub_left hE (hI.const_mul γ) hEnew, covariance_const_mul_left,
      covariance_comm Inew Enew, hCovNew, mul_zero, sub_zero]
    change cov[E, E - (fun ω ↦ γ * Inew ω); P] = _
    rw [covariance_comm, covariance_sub_left hE (hI.const_mul γ) hE, covariance_const_mul_left,
      covariance_self hE.aemeasurable, hVE, covariance_comm Inew E, hEI]
    dsimp only [γ]; field_simp [hden.ne']; ring
  exact ⟨hVI, hCovNew, hVEnew⟩

/-- Simultaneous induction for the MSE, innovation variances, innovation orthogonality, and
estimation-error orthogonality of the explicit Kalman filter under `IsARNoiseNoInit`. -/
theorem kalmanExplicit_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) :
    ∀ k : ℕ,
      Var[fun ω ↦ Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω; P] =
        mseRec KΘ KV₁ KW c g k ∧
      (∀ j ≤ k, Var[kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W j; P] =
        innovVarRec KΘ KV₁ KW c g j) ∧
      (∀ i ≤ k, ∀ j ≤ k, i ≠ j →
        cov[kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W i,
          kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W j; P] = 0) ∧
      (∀ j ≤ k, cov[fun ω ↦ Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω,
        kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W j; P] = 0) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, hMΘ, hMV, hMW, hLΘ, hLV, hLW, hIndep⟩
  intro k; induction k with
  | zero =>
    have hVΘ : Var[Θ; P] = KΘ := by
      rw [hLΘ.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal KΘ hKΘ.le]
    have hVV : Var[V_init; P] = KV₁ := by
      rw [hLV.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal KV₁ hKV₁.le]
    have hInd01 : IndepFun Θ V_init P := by simpa using hIndep.indepFun (by decide : (0 : ℕ) ≠ 1)
    have hCov01 : cov[Θ, V_init; P] = 0 :=
      hInd01.covariance_eq_zero hLΘ.hasGaussianLaw.memLp_two hLV.hasGaussianLaw.memLp_two
    obtain ⟨hVI0, hCovE0, hVE0⟩ := covariance_kalman_step
      hLΘ.hasGaussianLaw.memLp_two hLV.hasGaussianLaw.memLp_two
      (α := g 0) hKΘ.le hKV₁ hVΘ hVV hCov01
    have hI0 : kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W 0 = fun ω ↦ g 0 * Θ ω + V_init ω :=
      funext fun ω ↦ by simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mseRec_zero, mul_comm KΘ KV₁]; simpa [kalmanGainRec_zero] using hVE0
    · intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj; rw [hI0, innovVarRec_zero]; exact hVI0
    · intro i hi j hj hij
      exact absurd (Nat.le_zero.mp hi |>.trans (Nat.le_zero.mp hj).symm) hij
    · intro j hj; obtain rfl : j = 0 := Nat.le_zero.mp hj
      rw [hI0]; simpa [kalmanGainRec_zero] using hCovE0
  | succ k ih =>
    rcases ih with ⟨hVEk, hVIk, hCovIIk, hCovEIk⟩
    let Ek : Ω → ℝ := fun ω ↦ Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω
    have hG_joint := hasGaussianLaw_err_and_innovPrefix c g h k
    have hMemEk : MemLp Ek 2 P := hG_joint.fst.memLp_two
    have hMemWk : MemLp (W (k + 1)) 2 P := (hLW k).hasGaussianLaw.memLp_two
    have hVWk : Var[W (k + 1); P] = KW (k + 1) := by
      rw [(hLW k).variance_eq, variance_id_gaussianReal, Real.coe_toNNReal _ (hKW k).le]
    have hIndShock := indepFun_shockTuple_next h k
    have hIndEkW : IndepFun Ek (W (k + 1)) P := by
      let L_err : (Fin (k + 2) → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (0 : Fin (k + 2)) - estShockCLM KΘ KV₁ KW c g k k le_rfl
      have hEq : Ek = L_err ∘ shockTuple Θ V_init W k := funext fun ω ↦ by
        simp [Ek, L_err, shockTuple, estShockCLM_apply KΘ KV₁ KW c g Θ V_init W k k le_rfl ω]
      rw [hEq]; exact hIndShock.comp L_err.measurable measurable_id
    have hCovEkW : cov[Ek, W (k + 1); P] = 0 := hIndEkW.covariance_eq_zero hMemEk hMemWk
    obtain ⟨hVInext, hCovEnext, hVEnext⟩ := covariance_kalman_step hMemEk hMemWk
      (α := g (k + 1) - c (k + 1) * g k) (mseRec_nonneg hKΘ hKV₁ hKW k) (hKW k)
      hVEk hVWk hCovEkW
    have hIk1 : kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W (k + 1) =
        fun ω ↦ (g (k + 1) - c (k + 1) * g k) * Ek ω + W (k + 1) ω :=
      funext fun ω ↦ by simp [Ek]
    have hEk_sub : (fun ω ↦ Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W (k + 1) ω) =
        fun ω ↦ Ek ω - kalmanGainRec KΘ KV₁ KW c g (k + 1) *
          kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W (k + 1) ω :=
      funext fun ω ↦ by simp [Ek]; ring
    have hCovIjNext : ∀ j ≤ k, cov[kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W (k + 1),
        kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W j; P] = 0 := by
      intro j hj
      have hMemIj : MemLp (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W j) 2 P := by
        simpa using (hG_joint.snd.eval ⟨j, Nat.lt_succ_of_le hj⟩).memLp_two
      have hIndIjW : IndepFun (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W j) (W (k + 1)) P := by
        have hEq : kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W j =
            innovShockCLM KΘ KV₁ KW c g k j hj ∘ shockTuple Θ V_init W k := funext fun ω ↦ by
          simp [innovShockCLM_apply KΘ KV₁ KW c g Θ V_init W k j hj ω]
        rw [hEq]
        exact hIndShock.comp (innovShockCLM KΘ KV₁ KW c g k j hj).measurable measurable_id
      have hCovIjW : cov[W (k + 1), kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W j; P] = 0 := by
        rw [covariance_comm]; exact hIndIjW.covariance_eq_zero hMemIj hMemWk
      rw [hIk1]
      change cov[(fun ω ↦ (g (k + 1) - c (k + 1) * g k) * Ek ω) + W (k + 1),
        kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W j; P] = 0
      rw [covariance_add_left (hMemEk.const_mul _) hMemWk hMemIj,
        covariance_const_mul_left, hCovEIk j hj, hCovIjW, mul_zero, add_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hEk_sub, hIk1, mseRec_succ]; simpa [kalmanGainRec_succ] using hVEnext
    · intro j hj; rcases Nat.of_le_succ hj with hjk | rfl
      · exact hVIk j hjk
      · rw [hIk1, innovVarRec_succ]; exact hVInext
    · intro i hi j hj hij; rcases Nat.of_le_succ hi with hik | rfl
      · rcases Nat.of_le_succ hj with hjk | rfl
        · exact hCovIIk i hik j hjk hij
        · rw [covariance_comm]; exact hCovIjNext i hik
      · rcases Nat.of_le_succ hj with hjk | rfl
        · exact hCovIjNext j hjk
        · exact absurd rfl hij
    · intro j hj; rcases Nat.of_le_succ hj with hjk | rfl
      · have hMemIj : MemLp (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W j) 2 P := by
          simpa using (hG_joint.snd.eval ⟨j, Nat.lt_succ_of_le hjk⟩).memLp_two
        have hMemInext : MemLp (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W (k + 1)) 2 P := by
          rw [hIk1]; exact (hMemEk.const_mul _).add hMemWk
        rw [hEk_sub]
        change cov[Ek - (fun ω ↦ kalmanGainRec KΘ KV₁ KW c g (k + 1) *
          kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W (k + 1) ω),
          kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W j; P] = 0
        rw [covariance_sub_left hMemEk (hMemInext.const_mul _) hMemIj,
          covariance_const_mul_left, hCovEIk j hjk, hCovIjNext j hjk, mul_zero, sub_zero]
      · rw [hEk_sub, hIk1]; simpa [kalmanGainRec_succ] using hCovEnext

/-- Mutual independence of the explicit innovations $(\widetilde{I}_0, \dots, \widetilde{I}_{n-1})$
under `IsARNoiseNoInit`. -/
theorem kalmanExplicitInnov_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (n : ℕ) :
    iIndepFun (fun j : Fin n ↦ kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W j.val) P := by
  rcases n with _ | m
  · have hG : HasGaussianLaw (fun (ω : Ω) (j : Fin 0) ↦
        kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W j.val ω) P := by
      have := h.isProbabilityMeasure; exact HasGaussianLaw.of_subsingleton
    exact hG.iIndepFun_of_covariance_eq_zero fun i ↦ Fin.elim0 i
  · have hG := (hasGaussianLaw_err_and_innovPrefix c g h m).snd
    have hInd := hG.iIndepFun_of_covariance_eq_zero fun i j hij ↦ by
      simpa using (kalmanExplicit_moments c g h m).2.2.1 i.val (Nat.le_of_lt_succ i.isLt)
        j.val (Nat.le_of_lt_succ j.isLt) (Fin.val_ne_of_ne hij)
    exact hInd.congr fun j ↦ .of_forall fun ω ↦ by simp

/-- Stochastic independence of the estimation error $\Theta - \widetilde{\Theta}_k$ from the
explicit innovation prefix $(\widetilde{I}_0, \dots, \widetilde{I}_k)$ under `IsARNoiseNoInit`. -/
theorem indepFun_err_innovPrefix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    IndepFun (fun ω ↦ Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω)
      (prefixTuple (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W) (k + 1)) P := by
  have hG := hasGaussianLaw_err_and_innovPrefix c g h k
  let e := (ContinuousLinearEquiv.funUnique Unit ℝ ℝ).symm.prodCongr
    (ContinuousLinearEquiv.refl ℝ (Fin (k + 1) → ℝ))
  have hXY := hG.map_equiv_fun e
  have hIndUnit := hXY.indepFun_of_covariance_eval fun _ j ↦ by
    simpa [e] using (kalmanExplicit_moments c g h k).2.2.2 j.val (Nat.le_of_lt_succ j.isLt)
  exact (hIndUnit.comp (measurable_pi_apply ()) measurable_id).congr
    (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)

/-- Stochastic independence of the estimation error $\Theta - \widetilde{\Theta}_k$ from the
explicit output prefix $(\widetilde{Y}_0, \dots, \widetilde{Y}_k)$ under `IsARNoiseNoInit`. -/
theorem indepFun_err_explicitOutputPrefix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    IndepFun (fun ω ↦ Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω)
      (prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) (k + 1)) P := by
  have hEq : prefixTuple (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W) (k + 1) =
      innovToOutputCLE KΘ KV₁ KW c g (k + 1) ∘
        prefixTuple (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W) (k + 1) :=
    funext fun ω ↦ (innovToOutputCLE_prefixTuple KΘ KV₁ KW c g Θ V_init W (k + 1) ω).symm
  rw [hEq]
  exact (indepFun_err_innovPrefix c g h k).comp measurable_id
    (innovToOutputCLE KΘ KV₁ KW c g (k + 1)).continuous.measurable

/-- Marginal Gaussian law $\mathcal{N}(0, \Sigma_k)$ of the explicit estimation error
$\Theta - \widetilde{\Theta}_k$ under `IsARNoiseNoInit`. -/
theorem kalmanExplicitErr_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    HasLaw (fun ω ↦ Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω)
      (gaussianReal 0 (mseRec KΘ KV₁ KW c g k).toNNReal) P := by
  have hG := (hasGaussianLaw_err_and_innovPrefix c g h k).fst
  let L_err : (Fin (k + 2) → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (0 : Fin (k + 2)) - estShockCLM KΘ KV₁ KW c g k k le_rfl
  have hMean : ∫ ω, (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω) ∂P = 0 := by
    rw [show (fun ω ↦ Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω) =
        fun ω ↦ L_err (shockTuple Θ V_init W k ω) from funext fun ω ↦ by
      simp [L_err, shockTuple, estShockCLM_apply KΘ KV₁ KW c g Θ V_init W k k le_rfl ω]]
    exact integral_clm_shockTuple h L_err
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hMean, (kalmanExplicit_moments c g h k).1]

/-- Marginal Gaussian law $\mathcal{N}(0, K_{I_k})$ of the explicit innovation $\widetilde{I}_k$
under `IsARNoiseNoInit`. -/
theorem kalmanExplicitInnov_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    HasLaw (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W k)
      (gaussianReal 0 (innovVarRec KΘ KV₁ KW c g k).toNNReal) P := by
  have hG : HasGaussianLaw (kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W k) P :=
    ((hasGaussianLaw_err_and_innovPrefix c g h k).snd.eval (Fin.last k)).congr
      (.of_forall fun ω ↦ by simp)
  have hMean : ∫ ω, kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W k ω ∂P = 0 := by
    rw [show kalmanExplicitInnov KΘ KV₁ KW c g Θ V_init W k =
        fun ω ↦ innovShockCLM KΘ KV₁ KW c g k k le_rfl (shockTuple Θ V_init W k ω) from
      funext fun ω ↦ (innovShockCLM_apply KΘ KV₁ KW c g Θ V_init W k k le_rfl ω).symm]
    exact integral_clm_shockTuple h _
  refine ⟨hG.aemeasurable, ?_⟩
  rw [hG.map_eq_gaussianReal, hMean, (kalmanExplicit_moments c g h k).2.1 k le_rfl]

/-- Zero-mean property of the explicit Butman channel input $\widetilde{X}_k$ under
`IsARNoiseNoInit`. -/
theorem kalmanExplicitInput_integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    ∫ ω, kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W k ω ∂P = 0 := by
  cases k with
  | zero =>
    have h1 := h; rw [isARNoiseNoInit_iff] at h1
    simp [integral_const_mul, h1.2.2.2.2.2.2.1.integral_eq.trans integral_id_gaussianReal]
  | succ k =>
    simp [integral_const_mul,
      (kalmanExplicitErr_hasLaw c g h k).integral_eq.trans integral_id_gaussianReal]

/-- Square-integrability (`MemLp _ 2 P`) of the explicit Butman channel input $\widetilde{X}_k$
under `IsARNoiseNoInit`. -/
theorem kalmanExplicitInput_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    MemLp (kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W k) 2 P := by
  cases k with
  | zero =>
    have h1 := h; rw [isARNoiseNoInit_iff] at h1
    rw [show kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W 0 = fun ω ↦ g 0 * Θ ω from
      funext fun ω ↦ by simp]
    exact h1.2.2.2.2.2.2.1.hasGaussianLaw.memLp_two.const_mul (g 0)
  | succ k =>
    rw [show kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W (k + 1) =
      fun ω ↦ g (k + 1) * (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω) from
      funext fun ω ↦ by simp]
    exact (kalmanExplicitErr_hasLaw c g h k).hasGaussianLaw.memLp_two.const_mul (g (k + 1))

/-- Square-integrability (`MemLp _ 2 P`) of the explicit Butman channel output $\widetilde{Y}_k$
under `IsARNoiseNoInit`. -/
theorem kalmanExplicitOutput_memLp_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    MemLp (kalmanExplicitOutput KΘ KV₁ KW c g Θ V_init W k) 2 P :=
  ((((hasGaussianLaw_err_and_innovPrefix c g h k).snd.map_equiv_fun
    (innovToOutputCLE KΘ KV₁ KW c g (k + 1))).eval (Fin.last k)).congr
    (.of_forall fun ω ↦ by simp)).memLp_two

/-- Exact per-step transmit power $\mathbb{E}[\widetilde{X}_k^2] = \kappa_k$ (`stepPowerRec`) of
the explicit Butman input under `IsARNoiseNoInit`. -/
theorem kalmanExplicitStepPower_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {KΘ KV₁ : ℝ} {KW : ℕ → ℝ} (c g : ℕ → ℝ) {Θ V_init : Ω → ℝ} {W : ℕ → Ω → ℝ}
    (h : IsARNoiseNoInit P KΘ KV₁ KW Θ V_init W) (k : ℕ) :
    ∫ ω, (kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W k ω) ^ 2 ∂P =
      stepPowerRec KΘ KV₁ KW c g k := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have h1 := h; rw [isARNoiseNoInit_iff] at h1
  rcases h1 with ⟨hKΘ, hKV₁, hKW, _, _, _, hLΘ, _, _, _⟩
  cases k with
  | zero =>
    have hMeanΘ : ∫ ω, Θ ω ∂P = 0 := hLΘ.integral_eq.trans integral_id_gaussianReal
    have hSqΘ : ∫ ω, Θ ω ^ 2 ∂P = KΘ := by
      rw [← variance_of_integral_eq_zero hLΘ.aemeasurable hMeanΘ,
        hLΘ.variance_eq, variance_id_gaussianReal, Real.coe_toNNReal KΘ hKΘ.le]
    have hEq : (fun ω ↦ (kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W 0 ω) ^ 2) =
        fun ω ↦ g 0 ^ 2 * Θ ω ^ 2 := funext fun ω ↦ by simp; ring
    rw [hEq, integral_const_mul, hSqΘ, stepPowerRec_zero]
  | succ k =>
    have hLE := kalmanExplicitErr_hasLaw c g h k
    have hMeanE : ∫ ω, (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω) ∂P = 0 :=
      hLE.integral_eq.trans integral_id_gaussianReal
    have hSqE : ∫ ω, (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω) ^ 2 ∂P =
        mseRec KΘ KV₁ KW c g k := by
      rw [← variance_of_integral_eq_zero hLE.aemeasurable hMeanE,
        hLE.variance_eq, variance_id_gaussianReal,
        Real.coe_toNNReal _ (mseRec_nonneg hKΘ hKV₁ hKW k)]
    have hEq : (fun ω ↦ (kalmanExplicitInput KΘ KV₁ KW c g Θ V_init W (k + 1) ω) ^ 2) =
        fun ω ↦ g (k + 1) ^ 2 *
          (Θ ω - kalmanExplicitEst KΘ KV₁ KW c g Θ V_init W k ω) ^ 2 :=
      funext fun ω ↦ by simp; ring
    rw [hEq, integral_const_mul, hSqE, stepPowerRec_succ]


end Papers.arxiv_2106_08610
