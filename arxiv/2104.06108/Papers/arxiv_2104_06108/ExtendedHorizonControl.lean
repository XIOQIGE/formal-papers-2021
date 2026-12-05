module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Leon Sallandt, Reinhold
   Schneider, "Approximating Optimal feedback Controllers of Finite Horizon Control Problems
   Using Hierarchical Tensor Formats", arXiv:2104.06108, https://arxiv.org/abs/2104.06108, DOI:
   https://doi.org/10.1137/21m1412190. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.MixedBox
public import Papers.arxiv_2104_06108.FeedbackPolicyIteration
public import Papers.arxiv_2104_06108.RegressionErrorPropagation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Macro-Stride Error Propagation, Extended-Horizon Policy Iteration, and Control Regularization

Formalizes Section 7 (`\label{sect:compare}`, `main.tex:898–1008`, `fig:horizon`,
`eq:regularizer2`) of Oster, Sallandt, and Schneider (`arXiv:2104.06108`) under standard Lean
axioms:
* Open-loop multi-step macro-stride backward error bounds (`(L / m) * δ`, stride-`2` halving,
  and direct terminal-`T` regression without accumulation).
* Hybrid extended-horizon policy iteration (`fig:horizon`): optimizing a local feedback policy `α`
  on `[t₀, t₁]` against evaluation of a precomputed policy `αHat` on `[t₁, t_H]` and terminal
  approximation `vHat` at `t_H`, with spliced trajectory admissibility, concatenated flow
  identity, hybrid Howard policy improvement, `(L / 3) * δ` stride-3 macro error propagation, and
  a concrete `EuclideanSpace ℝ (Fin 2)` witness on `[0, 1]` with `t₀ = 0, t₁ = 1 / 3, t_H = 1`.
* PINN-style control-gradient and mixed-`H^2` Sobolev regularized empirical regression
  (`eq:regularizer2`).

## Source correspondence (`main.tex`)

* Macro-horizon open-loop bounds (lines 942–949): `macroTimeGrid`,
  `abs_sub_optimalValueFun_macroStride_zero_le`,
  `eLpNorm_top_sub_optimalValueFun_macroStride_zero_le`,
  `abs_sub_optimalValueFun_stride_two_zero_le`,
  `eLpNorm_top_sub_optimalValueFun_stride_two_zero_le`,
  `abs_sub_optimalValueFun_directTerminal_le`,
  `eLpNorm_top_sub_optimalValueFun_directTerminal_le`.
* `\label{fig:horizon}` (lines 951–992): `extendedHorizonPolicy`, `extendedHorizonPolicyEval`,
  `isClosedLoopTrajOn_extendedHorizonPolicy_splice`,
  `extendedHorizonPolicyEval_eq_integral_add_flow`,
  `extendedHorizonPolicyEval_eq_policyStageCost_splice`,
  `localBellmanValue_le_extendedHorizonPolicyEval`,
  `extendedHorizonPolicyEval_optimalFeedbackLaw_le`,
  `abs_sub_optimalValueFun_extendedHorizon_macro_le`,
  `abs_sub_optimalValueFun_extendedHorizon_stride_three_le`,
  `extendedHorizon_integrator_euclidean_fin2_witness`.
* `\label{eq:regularizer2}` (lines 995–1008): `controlAdjointGrad`, `inner_controlAdjointGrad`,
  `controlRegularizedLoss`, `empiricalLeastSquaresLoss_le_controlRegularizedLoss`,
  `controlRegularizedLoss_nonneg`, `controlRegularizedLoss_eq_zero_of_pontryagin`.

## Formalization notes

None mathematically substantive in this module (in `\eqref{eq:regularizer2}` lines 1003–1005, the
printed sample index `l = 1..L` collides with the time-step index `l` and control sample index
`x_i`, and `g(t, x_i)` prints `t` for `t_l`; we index samples uniformly by `j : Fin J` at time
`t₀` and formalize the mixed-Sobolev penalty `δ * ‖v‖_{H^2_mix}` via
`δReg * Real.sqrt (MixedBox.mixedH2NormSq a b v)`).
-/

public section

namespace Papers.arxiv_2104_06108

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

private lemma eLpNorm_top_restrict_le_of_forall_abs_le {E : Type*} [MeasureSpace E]
    {Ω : Set E} {φ : E → ℝ} {B : ℝ} (hΩ : MeasurableSet Ω)
    (hmeas : AEStronglyMeasurable φ (volume.restrict Ω)) (hpt : ∀ x ∈ Ω, |φ x| ≤ B) :
    eLpNorm φ ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal B := by
  rw [eLpNorm_exponent_top hmeas]; refine eLpNormEssSup_le_of_ae_bound ?_
  filter_upwards [ae_restrict_mem hΩ] with x hx; simpa only [Real.norm_eq_abs] using hpt x hx

/-! ### 1. Macro-Stride Open-Loop Error Bounds and Direct Terminal-$T$ Regression -/

section MacroStride

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
  {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ}

/-- Coarse macro-time grid of stride $m$ extracted from $t : \mathrm{Fin}(L + 1) \to \mathbb{R}$
when $L = m K$, sending $q \in \mathrm{Fin}(K + 1)$ to $t_{m q}$. -/
def macroTimeGrid {L m K : ℕ} (hL : L = m * K) (t : Fin (L + 1) → ℝ) (q : Fin (K + 1)) : ℝ :=
  t ⟨m * q.1, by have := q.2; nlinarith⟩

/-- Function-level unfolding of `macroTimeGrid`. -/
theorem macroTimeGrid_def {L m K : ℕ} (hL : L = m * K) (t : Fin (L + 1) → ℝ) :
    macroTimeGrid hL t = fun q ↦ t ⟨m * q.1, by have := q.2; nlinarith⟩ := by rfl

@[simp, grind =]
theorem macroTimeGrid_apply {L m K : ℕ} (hL : L = m * K) (t : Fin (L + 1) → ℝ) (q : Fin (K + 1)) :
    macroTimeGrid hL t q = t ⟨m * q.1, by have := q.2; nlinarith⟩ := by rfl

/-- Evaluation of `macroTimeGrid` at `0` recovers `t 0`. -/
theorem macroTimeGrid_zero {L m K : ℕ} (hL : L = m * K) (t : Fin (L + 1) → ℝ) :
    macroTimeGrid hL t 0 = t 0 := by simp [macroTimeGrid_apply]

/-- Evaluation of `macroTimeGrid` at `Fin.last K` recovers `t (Fin.last L)`. -/
theorem macroTimeGrid_last {L m K : ℕ} (hL : L = m * K) (t : Fin (L + 1) → ℝ) :
    macroTimeGrid hL t (Fin.last K) = t (Fin.last L) := by
  rw [macroTimeGrid_apply]; congr 1; exact Fin.ext hL.symm

/-- Monotonicity of `macroTimeGrid` from monotonicity of the underlying fine grid `t`. -/
theorem monotone_macroTimeGrid {L m K : ℕ} (hL : L = m * K) {t : Fin (L + 1) → ℝ}
    (ht : Monotone t) : Monotone (macroTimeGrid hL t) :=
  fun _ _ hq ↦ ht (Nat.mul_le_mul_left m hq)

/-- **Coarse macro-stride $(L / m) \delta$ full-horizon error bound (pointwise form)** at
$t_0$. -/
theorem abs_sub_optimalValueFun_macroStride_zero_le {L m K : ℕ} (hm : 0 < m) (hL : L = m * K)
    {t : Fin (L + 1) → ℝ} {T δ : ℝ} {vHatMacro : Fin (K + 1) → E → ℝ} (ht_mono : Monotone t)
    (ht_last : t (Fin.last L) = T)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc (t 0) T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc (t 0) T)) (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z ∈ Ω, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (c_T '' Ω))
    (hreach : ∀ ⦃a b : ℝ⦄, t 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ Ω,
      ∃ u y, IsAdmissibleControlTrajOn f g Ω a b z u y)
    (hvK : ∀ x ∈ Ω, vHatMacro (Fin.last K) x = c_T x)
    (hstep : ∀ (q : Fin K), ∀ x ∈ Ω, |localBellmanValue f g Ω c R (vHatMacro q.succ)
      (t ⟨m * q.1, by have := q.2; nlinarith⟩) (t ⟨m * (q.1 + 1), by have := q.2; nlinarith⟩) x -
      vHatMacro q.castSucc x| ≤ δ) :
    ∀ x ∈ Ω, |vHatMacro 0 x - optimalValueFun f g Ω c R c_T T (t 0) x| ≤
      ((L : ℝ) / (m : ℝ)) * δ := by
  have hK_eq : (K : ℝ) = (L : ℝ) / (m : ℝ) := by
    rw [hL, Nat.cast_mul, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  have h0_idx : (⟨K - K, by omega⟩ : Fin (K + 1)) = 0 := Fin.ext (by simp)
  intro x hx
  have hbound := abs_sub_optimalValueFun_le_of_backward_error (t := macroTimeGrid hL t)
    (monotone_macroTimeGrid hL ht_mono) (by rw [macroTimeGrid_last, ht_last])
    (by simpa only [macroTimeGrid_zero] using hc_cont)
    (by simpa only [macroTimeGrid_zero] using hR_cont)
    (by simpa only [macroTimeGrid_zero] using hc_nn)
    (by simpa only [macroTimeGrid_zero] using hR_psd) hcT_bdd
    (by simpa only [macroTimeGrid_zero] using hreach) hvK
    (fun q z hz ↦ by
      simpa only [macroTimeGrid_apply, Fin.val_castSucc, Fin.val_succ] using hstep q z hz)
    K le_rfl x hx
  simpa only [h0_idx, macroTimeGrid_zero, hK_eq] using hbound

/-- **Coarse macro-stride $(L / m) \delta$ full-horizon $L^\infty(\Omega)$ error bound**. -/
theorem eLpNorm_top_sub_optimalValueFun_macroStride_zero_le [MeasureSpace E] {L m K : ℕ}
    (hm : 0 < m) (hL : L = m * K) {t : Fin (L + 1) → ℝ} {T δ : ℝ}
    {vHatMacro : Fin (K + 1) → E → ℝ} (hΩ : MeasurableSet Ω) (ht_mono : Monotone t)
    (ht_last : t (Fin.last L) = T)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc (t 0) T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc (t 0) T)) (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z ∈ Ω, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (c_T '' Ω))
    (hreach : ∀ ⦃a b : ℝ⦄, t 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ Ω,
      ∃ u y, IsAdmissibleControlTrajOn f g Ω a b z u y)
    (hvK : ∀ x ∈ Ω, vHatMacro (Fin.last K) x = c_T x)
    (hstep : ∀ (q : Fin K), ∀ x ∈ Ω, |localBellmanValue f g Ω c R (vHatMacro q.succ)
      (t ⟨m * q.1, by have := q.2; nlinarith⟩) (t ⟨m * (q.1 + 1), by have := q.2; nlinarith⟩) x -
      vHatMacro q.castSucc x| ≤ δ)
    (hmeas : AEStronglyMeasurable
      (fun x ↦ vHatMacro 0 x - optimalValueFun f g Ω c R c_T T (t 0) x) (volume.restrict Ω)) :
    eLpNorm (fun x ↦ vHatMacro 0 x - optimalValueFun f g Ω c R c_T T (t 0) x)
      ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal (((L : ℝ) / (m : ℝ)) * δ) :=
  eLpNorm_top_restrict_le_of_forall_abs_le hΩ hmeas
    (abs_sub_optimalValueFun_macroStride_zero_le hm hL ht_mono ht_last hc_cont hR_cont hc_nn
      hR_psd hcT_bdd hreach hvK hstep)

/-- **Stride-$2$ error halving (pointwise form)**: solving local Bellman problems over two-step
horizons $[t_{2 q}, t_{2 q + 2}]$ ($L = 2 K$) halves the error bound at $t_0$ to $(L \delta) / 2$.
-/
theorem abs_sub_optimalValueFun_stride_two_zero_le {L K : ℕ} (hL : L = 2 * K)
    {t : Fin (L + 1) → ℝ} {T δ : ℝ} {vHatMacro : Fin (K + 1) → E → ℝ} (ht_mono : Monotone t)
    (ht_last : t (Fin.last L) = T)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc (t 0) T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc (t 0) T)) (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z ∈ Ω, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (c_T '' Ω))
    (hreach : ∀ ⦃a b : ℝ⦄, t 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ Ω,
      ∃ u y, IsAdmissibleControlTrajOn f g Ω a b z u y)
    (hvK : ∀ x ∈ Ω, vHatMacro (Fin.last K) x = c_T x)
    (hstep : ∀ (q : Fin K), ∀ x ∈ Ω, |localBellmanValue f g Ω c R (vHatMacro q.succ)
      (t ⟨2 * q.1, by have := q.2; omega⟩) (t ⟨2 * (q.1 + 1), by have := q.2; omega⟩) x -
      vHatMacro q.castSucc x| ≤ δ) :
    ∀ x ∈ Ω, |vHatMacro 0 x - optimalValueFun f g Ω c R c_T T (t 0) x| ≤ ((L : ℝ) * δ) / 2 :=
  fun x hx ↦ by
    simpa only [Nat.cast_ofNat, div_mul_eq_mul_div] using
      abs_sub_optimalValueFun_macroStride_zero_le two_pos hL ht_mono ht_last hc_cont hR_cont
        hc_nn hR_psd hcT_bdd hreach hvK hstep x hx

/-- **Stride-$2$ error halving in $L^\infty(\Omega)$ (`eLpNorm · ⊤`)** at $t_0$. -/
theorem eLpNorm_top_sub_optimalValueFun_stride_two_zero_le [MeasureSpace E] {L K : ℕ}
    (hL : L = 2 * K) {t : Fin (L + 1) → ℝ} {T δ : ℝ} {vHatMacro : Fin (K + 1) → E → ℝ}
    (hΩ : MeasurableSet Ω) (ht_mono : Monotone t) (ht_last : t (Fin.last L) = T)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc (t 0) T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc (t 0) T)) (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z ∈ Ω, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (c_T '' Ω))
    (hreach : ∀ ⦃a b : ℝ⦄, t 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ Ω,
      ∃ u y, IsAdmissibleControlTrajOn f g Ω a b z u y)
    (hvK : ∀ x ∈ Ω, vHatMacro (Fin.last K) x = c_T x)
    (hstep : ∀ (q : Fin K), ∀ x ∈ Ω, |localBellmanValue f g Ω c R (vHatMacro q.succ)
      (t ⟨2 * q.1, by have := q.2; omega⟩) (t ⟨2 * (q.1 + 1), by have := q.2; omega⟩) x -
      vHatMacro q.castSucc x| ≤ δ)
    (hmeas : AEStronglyMeasurable
      (fun x ↦ vHatMacro 0 x - optimalValueFun f g Ω c R c_T T (t 0) x) (volume.restrict Ω)) :
    eLpNorm (fun x ↦ vHatMacro 0 x - optimalValueFun f g Ω c R c_T T (t 0) x)
      ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal (((L : ℝ) * δ) / 2) := by
  simpa only [Nat.cast_ofNat, div_mul_eq_mul_div] using
    eLpNorm_top_sub_optimalValueFun_macroStride_zero_le two_pos hL hΩ ht_mono ht_last hc_cont
      hR_cont hc_nn hR_psd hcT_bdd hreach hvK hstep hmeas

/-- **Direct terminal-$T$ regression prevents step accumulation (pointwise form)**: if
$\hat v_L = c_T$ on $\Omega$ and every $t_k$ ($k < L$) is regressed directly on $[t_k, T]$ with
error $\delta \ge 0$, then $|\hat v_i(x) - v^*(t_i, x)| \le \delta$ for all $i, x \in \Omega$. -/
theorem abs_sub_optimalValueFun_directTerminal_le {L : ℕ}
    {t : Fin (L + 1) → ℝ} {T δ : ℝ} {vHat : Fin (L + 1) → E → ℝ}
    (ht_last : t (Fin.last L) = T) (hδ : 0 ≤ δ) (hvL : ∀ x ∈ Ω, vHat (Fin.last L) x = c_T x)
    (hdirect : ∀ (k : Fin L), ∀ x ∈ Ω, |localBellmanValue f g Ω c R (vHat (Fin.last L))
      (t k.castSucc) (t (Fin.last L)) x - vHat k.castSucc x| ≤ δ) :
    ∀ (i : Fin (L + 1)), ∀ x ∈ Ω,
      |vHat i x - optimalValueFun f g Ω c R c_T T (t i) x| ≤ δ := by
  intro i x hx
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · rw [hvL x hx, ht_last, optimalValueFun_self f g c R c_T T hx, sub_self, abs_zero]; exact hδ
  · rw [optimalValueFun_def, ← ht_last, ← localBellmanValue_congr_terminal hvL, abs_sub_comm]
    exact hdirect k x hx

/-- **Direct terminal-$T$ regression prevents step accumulation in $L^\infty(\Omega)$**. -/
theorem eLpNorm_top_sub_optimalValueFun_directTerminal_le [MeasureSpace E] {L : ℕ}
    {t : Fin (L + 1) → ℝ} {T δ : ℝ} {vHat : Fin (L + 1) → E → ℝ} (hΩ : MeasurableSet Ω)
    (ht_last : t (Fin.last L) = T) (hδ : 0 ≤ δ) (hvL : ∀ x ∈ Ω, vHat (Fin.last L) x = c_T x)
    (hdirect : ∀ (k : Fin L), ∀ x ∈ Ω, |localBellmanValue f g Ω c R (vHat (Fin.last L))
      (t k.castSucc) (t (Fin.last L)) x - vHat k.castSucc x| ≤ δ)
    (hmeas : ∀ i : Fin (L + 1), AEStronglyMeasurable
      (fun x ↦ vHat i x - optimalValueFun f g Ω c R c_T T (t i) x) (volume.restrict Ω)) :
    ∀ i : Fin (L + 1), eLpNorm (fun x ↦ vHat i x - optimalValueFun f g Ω c R c_T T (t i) x)
      ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal δ := fun i ↦
  eLpNorm_top_restrict_le_of_forall_abs_le hΩ (hmeas i)
    (abs_sub_optimalValueFun_directTerminal_le ht_last hδ hvL hdirect i)

end MacroStride

/-! ### 2. Hybrid Extended-Horizon Policy Iteration -/

section ExtendedHorizonPolicyIteration

section ExtendedHorizonDefsAndSplice

section
variable {E U : Type*}

/-- Piecewise extended-horizon feedback policy (`fig:horizon`): uses active policy `α` for
`t < t₁` (red optimization horizon `[t₀, t₁]`) and fixed tail policy `αHat` for `t₁ ≤ t`
(green evaluation horizon `[t₁, t_H]`). -/
noncomputable def extendedHorizonPolicy (t₁ : ℝ) (α αHat : ℝ → E → U) (t : ℝ) (z : E) : U :=
  if t < t₁ then α t z else αHat t z

/-- Function-level unfolding of `extendedHorizonPolicy`. -/
theorem extendedHorizonPolicy_def (t₁ : ℝ) (α αHat : ℝ → E → U) :
    extendedHorizonPolicy t₁ α αHat = fun t z ↦ if t < t₁ then α t z else αHat t z := by rfl

@[simp, grind =]
theorem extendedHorizonPolicy_apply (t₁ : ℝ) (α αHat : ℝ → E → U) (t : ℝ) (z : E) :
    extendedHorizonPolicy t₁ α αHat t z = if t < t₁ then α t z else αHat t z := by rfl

/-- Evaluation of `extendedHorizonPolicy` for `t < t₁` recovers `α t z`. -/
theorem extendedHorizonPolicy_of_lt {t₁ t : ℝ} (α αHat : ℝ → E → U) (z : E) (ht : t < t₁) :
    extendedHorizonPolicy t₁ α αHat t z = α t z :=
  ite_eq_left_iff.mpr fun h ↦ absurd ht h

/-- Evaluation of `extendedHorizonPolicy` for `t₁ ≤ t` recovers `αHat t z`. -/
theorem extendedHorizonPolicy_of_le {t₁ t : ℝ} (α αHat : ℝ → E → U) (z : E) (ht : t₁ ≤ t) :
    extendedHorizonPolicy t₁ α αHat t z = αHat t z :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_ge ht)

end

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Hybrid extended-horizon policy evaluation (`fig:horizon`): evaluates `α` on `[t₀, t₁]`
with terminal value given by evaluating `αHat` on `[t₁, t_H]` against terminal approximation
`vHat` at `t_H`. -/
noncomputable def extendedHorizonPolicyEval (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (α αHat : ℝ → E → U) (vHat : E → ℝ)
    (t₀ t₁ t_H : ℝ) (x : E) : ℝ :=
  localPolicyEval f g c R α (localPolicyEval f g c R αHat vHat t₁ t_H) t₀ t₁ x

/-- Function-level unfolding of `extendedHorizonPolicyEval`. -/
theorem extendedHorizonPolicyEval_def (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (α αHat : ℝ → E → U) (vHat : E → ℝ) :
    extendedHorizonPolicyEval f g c R α αHat vHat = fun t₀ t₁ t_H x ↦
      localPolicyEval f g c R α (localPolicyEval f g c R αHat vHat t₁ t_H) t₀ t₁ x := by rfl

@[simp, grind =]
theorem extendedHorizonPolicyEval_apply (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (α αHat : ℝ → E → U) (vHat : E → ℝ)
    (t₀ t₁ t_H : ℝ) (x : E) :
    extendedHorizonPolicyEval f g c R α αHat vHat t₀ t₁ t_H x =
      localPolicyEval f g c R α (localPolicyEval f g c R αHat vHat t₁ t_H) t₀ t₁ x := by rfl

/-- Degenerate zero optimization horizon `t₀ = t₁` reduces to evaluating `αHat` on `[t₁, t_H]`.
-/
theorem extendedHorizonPolicyEval_self_left (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (α αHat : ℝ → E → U) (vHat : E → ℝ)
    (t₀ t_H : ℝ) (x : E) :
    extendedHorizonPolicyEval f g c R α αHat vHat t₀ t₀ t_H x =
      localPolicyEval f g c R αHat vHat t₀ t_H x := by
  rw [extendedHorizonPolicyEval_apply, localPolicyEval_self]

/-- Degenerate zero tail horizon `t₁ = t_H` reduces to standard local policy evaluation on
`[t₀, t₁]`. -/
theorem extendedHorizonPolicyEval_self_right (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (α αHat : ℝ → E → U) (vHat : E → ℝ)
    (t₀ t₁ : ℝ) (x : E) :
    extendedHorizonPolicyEval f g c R α αHat vHat t₀ t₁ t₁ x =
      localPolicyEval f g c R α vHat t₀ t₁ x := by
  simp [extendedHorizonPolicyEval_apply]

/-- **Concatenated trajectory and flow representation** of `extendedHorizonPolicyEval` across the
three regions of `fig:horizon`: running cost under `α` on `[t₀, t₁]`, running cost under `αHat`
along the continued trajectory from `Φ_{t₁ - t₀}^α(t₀, x)` on `[t₁, t_H]`, and `vHat` evaluated
at the composed flow `Φ_{t_H - t₁}^{αHat}(t₁, Φ_{t₁ - t₀}^α(t₀, x))`. -/
theorem extendedHorizonPolicyEval_eq_integral_add_flow (f : ℝ → E → E) (g : ℝ → E → (U →L[ℝ] E))
    (c : ℝ → E → ℝ) (R : ℝ → (U →L[ℝ] U)) (α αHat : ℝ → E → U) (vHat : E → ℝ)
    (t₀ t₁ t_H : ℝ) (x : E) :
    extendedHorizonPolicyEval f g c R α αHat vHat t₀ t₁ t_H x =
      (∫ t in t₀..t₁, quadControlRunningCost c R t
        (closedLoopTrajectory f g α t₀ t₁ x t)
        (α t (closedLoopTrajectory f g α t₀ t₁ x t))) +
      (∫ t in t₁..t_H, quadControlRunningCost c R t
        (closedLoopTrajectory f g αHat t₁ t_H
          (closedLoopStateFlow f g α (t₁ - t₀) t₀ x) t)
        (αHat t (closedLoopTrajectory f g αHat t₁ t_H
          (closedLoopStateFlow f g α (t₁ - t₀) t₀ x) t))) +
      vHat (closedLoopStateFlow f g αHat (t_H - t₁) t₁
        (closedLoopStateFlow f g α (t₁ - t₀) t₀ x)) := by
  rw [extendedHorizonPolicyEval_apply, localPolicyEval_eq_integral_add_flow,
    localPolicyEval_eq_integral_add_flow, add_assoc]

/-- **Spliced closed-loop trajectory admissibility** for two different policies `α` on `[t₀, t₁]`
and `αHat` on `[t₁, t_H]` under `extendedHorizonPolicy t₁ α αHat`. -/
theorem isClosedLoopTrajOn_extendedHorizonPolicy_splice {f : ℝ → E → E}
    {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E} {α αHat : ℝ → E → U} {t₀ t₁ t_H : ℝ}
    {x : E} {y₁ y₂ : ℝ → E} (h₁ : IsClosedLoopTrajOn f g Ω α t₀ t₁ x y₁)
    (h₂ : IsClosedLoopTrajOn f g Ω αHat t₁ t_H (y₁ t₁) y₂) :
    IsClosedLoopTrajOn f g Ω (extendedHorizonPolicy t₁ α αHat) t₀ t_H x
      (fun t ↦ if t ≤ t₁ then y₁ t else y₂ t) := by
  rw [isClosedLoopTrajOn_iff]
  refine (h₁.isAdmissibleControlTrajOn.splice h₂.isAdmissibleControlTrajOn).congr_control_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  by_cases hlt : t < t₁
  · rw [Set.piecewise_eq_of_mem (Ico t₀ t₁) _ _ ⟨ht.1, hlt⟩,
      extendedHorizonPolicy_of_lt _ _ _ hlt, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
  · rw [Set.piecewise_eq_of_notMem (Ico t₀ t₁) _ _ fun hm ↦ hlt hm.2,
      extendedHorizonPolicy_of_le _ _ _ (le_of_not_gt hlt)]
    rcases (le_of_not_gt hlt).eq_or_lt with rfl | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, h₂.init_eq]
    · rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hgt)]

/-- **Spliced Bolza stage-cost equivalence** for `extendedHorizonPolicyEval`: when the two-stage
canonical closed-loop trajectories stay in `Ω` and `c, R` are continuous,
`extendedHorizonPolicyEval` equals `policyStageCost` along the spliced closed-loop trajectory
under `extendedHorizonPolicy t₁ α αHat`. -/
theorem extendedHorizonPolicyEval_eq_policyStageCost_splice {f : ℝ → E → E}
    {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {α αHat : ℝ → E → U} {vHat : E → ℝ} {t₀ t₁ t_H : ℝ} {x : E}
    (h₁ : IsClosedLoopTrajOn f g Ω α t₀ t₁ x (closedLoopTrajectory f g α t₀ t₁ x))
    (h₂ : IsClosedLoopTrajOn f g Ω αHat t₁ t_H (closedLoopTrajectory f g α t₀ t₁ x t₁)
      (closedLoopTrajectory f g αHat t₁ t_H (closedLoopTrajectory f g α t₀ t₁ x t₁)))
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc t₀ t_H ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc t₀ t_H)) :
    extendedHorizonPolicyEval f g c R α αHat vHat t₀ t₁ t_H x =
      policyStageCost c R vHat (extendedHorizonPolicy t₁ α αHat) t₀ t_H
        (fun t ↦ if t ≤ t₁ then closedLoopTrajectory f g α t₀ t₁ x t
          else closedLoopTrajectory f g αHat t₁ t_H
            (closedLoopTrajectory f g α t₀ t₁ x t₁) t) := by
  let y₁ := closedLoopTrajectory f g α t₀ t₁ x
  let y₂ := closedLoopTrajectory f g αHat t₁ t_H (y₁ t₁)
  let y := fun t ↦ if t ≤ t₁ then y₁ t else y₂ t
  have hsp := isClosedLoopTrajOn_extendedHorizonPolicy_splice h₁ h₂
  have hℓ_all := integrableOn_quadControlRunningCost_of_continuousOn hc_cont hR_cont
    hsp.continuousOn hsp.mem_domain hsp.isAdmissibleControlTrajOn.memLp_control
  have hi₁ : IntervalIntegrable (fun t ↦ quadControlRunningCost c R t (y t)
      (extendedHorizonPolicy t₁ α αHat t (y t))) volume t₀ t₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h₁.le).mpr
      (hℓ_all.mono_set (Icc_subset_Icc_right h₂.le))
  have hi₂ : IntervalIntegrable (fun t ↦ quadControlRunningCost c R t (y t)
      (extendedHorizonPolicy t₁ α αHat t (y t))) volume t₁ t_H :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h₂.le).mpr
      (hℓ_all.mono_set (Icc_subset_Icc_left h₁.le))
  have hint₁ : (∫ t in t₀..t₁, quadControlRunningCost c R t (y t)
      (extendedHorizonPolicy t₁ α αHat t (y t))) =
      ∫ t in t₀..t₁, quadControlRunningCost c R t (y₁ t) (α t (y₁ t)) := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le h₁.le, ← ae_restrict_iff' measurableSet_Ioc,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [show y t = y₁ t from ite_eq_left_iff.mpr fun h ↦ absurd ht.2.le h,
      extendedHorizonPolicy_of_lt _ _ _ ht.2]
  have hstage₂ : bolzaStageCost c R vHat t₁ t_H (fun t ↦ extendedHorizonPolicy t₁ α αHat t (y t))
      y = bolzaStageCost c R vHat t₁ t_H (fun t ↦ αHat t (y₂ t)) y₂ := by
    refine bolzaStageCost_congr_ae h₂.le ?_ fun t ht ↦ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [extendedHorizonPolicy_of_le _ _ _ ht.1]
      rcases ht.1.eq_or_lt with rfl | hgt
      · dsimp only [y]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
        exact congrArg (αHat t₁) h₂.init_eq.symm
      · rw [show y t = y₂ t from ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hgt)]
    · rcases ht.1.eq_or_lt with rfl | hgt
      · dsimp only [y]; rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
        exact h₂.init_eq.symm
      · exact ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hgt)
  rw [policyStageCost_apply, bolzaStageCost_split (ψ := vHat) hi₁ hi₂, hint₁, hstage₂,
    bolzaStageCost_apply]
  have hflow_eq : closedLoopStateFlow f g α (t₁ - t₀) t₀ x = y₁ t₁ := by
    rw [closedLoopStateFlow_apply, add_sub_cancel]
  have hstate₂_eq : closedLoopStateFlow f g αHat (t_H - t₁) t₁ (y₁ t₁) = y₂ t_H := by
    rw [closedLoopStateFlow_apply, add_sub_cancel]
  rw [extendedHorizonPolicyEval_eq_integral_add_flow, hflow_eq, hstate₂_eq, add_assoc]

/-- `localBellmanValue` on `[t₀, t_H]` bounds `extendedHorizonPolicyEval` below whenever the
spliced closed-loop trajectories remain in `Ω`. -/
theorem localBellmanValue_le_extendedHorizonPolicyEval {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)}
    {Ω : Set E} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {α αHat : ℝ → E → U} {vHat : E → ℝ}
    {t₀ t₁ t_H : ℝ} {x : E} (hbdd : BddBelow (admissibleCostSet f g Ω c R vHat t₀ t_H x))
    (h₁ : IsClosedLoopTrajOn f g Ω α t₀ t₁ x (closedLoopTrajectory f g α t₀ t₁ x))
    (h₂ : IsClosedLoopTrajOn f g Ω αHat t₁ t_H (closedLoopTrajectory f g α t₀ t₁ x t₁)
      (closedLoopTrajectory f g αHat t₁ t_H (closedLoopTrajectory f g α t₀ t₁ x t₁)))
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc t₀ t_H ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc t₀ t_H)) :
    localBellmanValue f g Ω c R vHat t₀ t_H x ≤
      extendedHorizonPolicyEval f g c R α αHat vHat t₀ t₁ t_H x := by
  rw [extendedHorizonPolicyEval_eq_policyStageCost_splice h₁ h₂ hc_cont hR_cont,
    policyStageCost_apply]
  exact localBellmanValue_le_of_admissible hbdd
    (isClosedLoopTrajOn_extendedHorizonPolicy_splice h₁ h₂).isAdmissibleControlTrajOn

/-- One-step `localBellmanValue` with terminal target `localPolicyEval f g c R αHat vHat t₁ t_H`
bounds `extendedHorizonPolicyEval` below. -/
theorem localBellmanValue_localPolicyEval_le_extendedHorizonPolicyEval {f : ℝ → E → E}
    {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E} {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)}
    {α αHat : ℝ → E → U} {vHat : E → ℝ} {t₀ t₁ t_H : ℝ} {x : E}
    (hbdd : BddBelow (admissibleCostSet f g Ω c R
      (localPolicyEval f g c R αHat vHat t₁ t_H) t₀ t₁ x))
    (h₁ : IsClosedLoopTrajOn f g Ω α t₀ t₁ x (closedLoopTrajectory f g α t₀ t₁ x)) :
    localBellmanValue f g Ω c R (localPolicyEval f g c R αHat vHat t₁ t_H) t₀ t₁ x ≤
      extendedHorizonPolicyEval f g c R α αHat vHat t₀ t₁ t_H x :=
  localBellmanValue_le_localPolicyEval hbdd h₁

end ExtendedHorizonDefsAndSplice

section ExtendedHorizonHoward
variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- **Hybrid Howard policy improvement quadratic-deficit identity (`fig:horizon`)**: if `v_k` is
$C^1$ and solves the linearized Bellman PDE for `α_k` on `[t₀, t₁] × Ω` with terminal condition
`v_k t₁ z = localPolicyEval f g c R αHat vHat t₁ t_H z`, then the greedy update
`α_{k+1} = optimalFeedbackLaw g R v_k` improves `extendedHorizonPolicyEval` by the running
control-difference quadratic integral. -/
theorem extendedHorizonPolicyEval_optimalFeedbackLaw_add_integral_eq
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E} {c : ℝ → E → ℝ}
    {R : ℝ → (U →L[ℝ] U)} {α_k αHat : ℝ → E → U} {vHat : E → ℝ} {v_k : ℝ → E → ℝ}
    {t₀ t₁ t_H ℓ₀ : ℝ} {x : E}
    (hcl : IsClosedLoopTrajOn f g Ω (optimalFeedbackLaw g R v_k) t₀ t₁ x
      (closedLoopTrajectory f g (optimalFeedbackLaw g R v_k) t₀ t₁ x))
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc t₀ t₁ ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc t₀ t₁))
    (hR_symm : ∀ t ∈ Icc t₀ t₁, ∀ u₁ u₂ : U, ⟪R t u₁, u₂⟫_ℝ = ⟪u₁, R t u₂⟫_ℝ)
    (hℓ₀ : 0 < ℓ₀) (hR_coerc : ∀ t ∈ Icc t₀ t₁, ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t w⟫_ℝ)
    (hv_reg : ∀ t ∈ Icc t₀ t₁, ∀ z ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry v_k) (t, z))
    (hpde : ∀ t ∈ Icc t₀ t₁, ∀ z ∈ Ω, -deriv (fun s ↦ v_k s z) t -
      ⟪gradient (v_k t) z, controlAffineRHS f g t z (α_k t z)⟫_ℝ -
      quadControlRunningCost c R t z (α_k t z) = 0)
    (hv_term : ∀ z ∈ Ω, v_k t₁ z = localPolicyEval f g c R αHat vHat t₁ t_H z) :
    extendedHorizonPolicyEval f g c R (optimalFeedbackLaw g R v_k) αHat vHat t₀ t₁ t_H x +
      (∫ t in t₀..t₁, ⟪optimalFeedbackLaw g R v_k t
          (closedLoopTrajectory f g (optimalFeedbackLaw g R v_k) t₀ t₁ x t) -
        α_k t (closedLoopTrajectory f g (optimalFeedbackLaw g R v_k) t₀ t₁ x t),
        R t (optimalFeedbackLaw g R v_k t
          (closedLoopTrajectory f g (optimalFeedbackLaw g R v_k) t₀ t₁ x t) -
        α_k t (closedLoopTrajectory f g (optimalFeedbackLaw g R v_k) t₀ t₁ x t))⟫_ℝ) =
      v_k t₀ x := by
  rw [extendedHorizonPolicyEval_apply, localPolicyEval_apply]
  exact policyStageCost_optimalFeedbackLaw_add_integral_eq hcl hc_cont hR_cont hR_symm hℓ₀
    hR_coerc hv_reg hpde hv_term

/-- **Hybrid Howard policy improvement inequality (`fig:horizon`)**: under the hypotheses of
`extendedHorizonPolicyEval_optimalFeedbackLaw_add_integral_eq`,
`extendedHorizonPolicyEval f g c R (optimalFeedbackLaw g R v_k) αHat vHat t₀ t₁ t_H x ≤ v_k t₀ x`.
-/
theorem extendedHorizonPolicyEval_optimalFeedbackLaw_le
    {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E} {c : ℝ → E → ℝ}
    {R : ℝ → (U →L[ℝ] U)} {α_k αHat : ℝ → E → U} {vHat : E → ℝ} {v_k : ℝ → E → ℝ}
    {t₀ t₁ t_H ℓ₀ : ℝ} {x : E}
    (hcl : IsClosedLoopTrajOn f g Ω (optimalFeedbackLaw g R v_k) t₀ t₁ x
      (closedLoopTrajectory f g (optimalFeedbackLaw g R v_k) t₀ t₁ x))
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc t₀ t₁ ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc t₀ t₁))
    (hR_symm : ∀ t ∈ Icc t₀ t₁, ∀ u₁ u₂ : U, ⟪R t u₁, u₂⟫_ℝ = ⟪u₁, R t u₂⟫_ℝ)
    (hℓ₀ : 0 < ℓ₀) (hR_coerc : ∀ t ∈ Icc t₀ t₁, ∀ w : U, ℓ₀ * ‖w‖ ^ 2 ≤ ⟪w, R t w⟫_ℝ)
    (hv_reg : ∀ t ∈ Icc t₀ t₁, ∀ z ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry v_k) (t, z))
    (hpde : ∀ t ∈ Icc t₀ t₁, ∀ z ∈ Ω, -deriv (fun s ↦ v_k s z) t -
      ⟪gradient (v_k t) z, controlAffineRHS f g t z (α_k t z)⟫_ℝ -
      quadControlRunningCost c R t z (α_k t z) = 0)
    (hv_term : ∀ z ∈ Ω, v_k t₁ z = localPolicyEval f g c R αHat vHat t₁ t_H z) :
    extendedHorizonPolicyEval f g c R (optimalFeedbackLaw g R v_k) αHat vHat t₀ t₁ t_H x ≤
      v_k t₀ x :=
  localPolicyEval_optimalFeedbackLaw_le hcl hc_cont hR_cont hR_symm hℓ₀ hR_coerc hv_reg hpde
    hv_term

end ExtendedHorizonHoward

section ExtendedHorizonMacroError
variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {f : ℝ → E → E} {g : ℝ → E → (U →L[ℝ] E)} {Ω : Set E}
  {c : ℝ → E → ℝ} {R : ℝ → (U →L[ℝ] U)} {c_T : E → ℝ}

/-- **Extended-horizon macro-stride backward error propagation** on a fine grid `t` with macro
stride `m > 0` (`L = m * K`): optimizing `αOpt q` on `[t_{m q}, t_{m q + 1}]`, evaluating fixed
tail policy `αHat q` on `[t_{m q + 1}, t_{m (q + 1)}]`, and regressing `vHatMacro q.castSucc`
against `extendedHorizonPolicyEval` achieves `l * (ε_pol + ε_reg)` error at `t_{m (K - l)}`. -/
theorem abs_sub_optimalValueFun_extendedHorizon_macro_le {L m K : ℕ} (hm : 0 < m) (hL : L = m * K)
    {t : Fin (L + 1) → ℝ} {T ε_pol ε_reg : ℝ} {vHatMacro : Fin (K + 1) → E → ℝ}
    {αOpt αHat : Fin K → ℝ → E → U} (ht_mono : Monotone t) (ht_last : t (Fin.last L) = T)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc (t 0) T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc (t 0) T)) (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z ∈ Ω, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (c_T '' Ω))
    (hreach : ∀ ⦃a b : ℝ⦄, t 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ Ω,
      ∃ u y, IsAdmissibleControlTrajOn f g Ω a b z u y)
    (hvK : ∀ x ∈ Ω, vHatMacro (Fin.last K) x = c_T x)
    (hpol : ∀ (q : Fin K), ∀ x ∈ Ω, |localBellmanValue f g Ω c R (vHatMacro q.succ)
      (t ⟨m * q.1, by have := q.2; nlinarith⟩)
      (t ⟨m * (q.1 + 1), by have := q.2; nlinarith⟩) x -
      extendedHorizonPolicyEval f g c R (αOpt q) (αHat q) (vHatMacro q.succ)
        (t ⟨m * q.1, by have := q.2; nlinarith⟩) (t ⟨m * q.1 + 1, by have := q.2; nlinarith⟩)
        (t ⟨m * (q.1 + 1), by have := q.2; nlinarith⟩) x| ≤ ε_pol)
    (hreg : ∀ (q : Fin K), ∀ x ∈ Ω,
      |extendedHorizonPolicyEval f g c R (αOpt q) (αHat q) (vHatMacro q.succ)
          (t ⟨m * q.1, by have := q.2; nlinarith⟩) (t ⟨m * q.1 + 1, by have := q.2; nlinarith⟩)
          (t ⟨m * (q.1 + 1), by have := q.2; nlinarith⟩) x -
        vHatMacro q.castSucc x| ≤ ε_reg) :
    ∀ (l : ℕ) (hl : l ≤ K), ∀ x ∈ Ω,
      |vHatMacro ⟨K - l, by omega⟩ x -
        optimalValueFun f g Ω c R c_T T
          (t ⟨m * (K - l), by
            have : m * (K - l) ≤ m * K := Nat.mul_le_mul_left m (Nat.sub_le K l)
            omega⟩) x| ≤ (l : ℝ) * (ε_pol + ε_reg) := by
  intro l hl x hx
  have hbound := abs_sub_optimalValueFun_le_of_backward_error (t := macroTimeGrid hL t)
    (monotone_macroTimeGrid hL ht_mono) (by rw [macroTimeGrid_last, ht_last])
    (by simpa only [macroTimeGrid_zero] using hc_cont)
    (by simpa only [macroTimeGrid_zero] using hR_cont)
    (by simpa only [macroTimeGrid_zero] using hc_nn)
    (by simpa only [macroTimeGrid_zero] using hR_psd) hcT_bdd
    (by simpa only [macroTimeGrid_zero] using hreach) hvK
    (fun q z hz ↦ by
      simp only [macroTimeGrid_apply, Fin.val_castSucc, Fin.val_succ]
      exact (abs_sub_le _ (extendedHorizonPolicyEval f g c R (αOpt q) (αHat q) (vHatMacro q.succ)
        (t ⟨m * q.1, by have := q.2; nlinarith⟩) (t ⟨m * q.1 + 1, by have := q.2; nlinarith⟩)
        (t ⟨m * (q.1 + 1), by have := q.2; nlinarith⟩) z) _).trans
        (add_le_add (hpol q z hz) (hreg q z hz)))
    l hl x hx
  rw [macroTimeGrid_apply] at hbound
  exact hbound

/-- **Extended-horizon macro-stride `(L / m) * δ` bound at `t 0`** under combined local error
bound `δ`. -/
theorem abs_sub_optimalValueFun_extendedHorizon_macro_zero_le {L m K : ℕ} (hm : 0 < m)
    (hL : L = m * K) {t : Fin (L + 1) → ℝ} {T δ : ℝ} {vHatMacro : Fin (K + 1) → E → ℝ}
    {αOpt αHat : Fin K → ℝ → E → U} (ht_mono : Monotone t) (ht_last : t (Fin.last L) = T)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc (t 0) T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc (t 0) T)) (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z ∈ Ω, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (c_T '' Ω))
    (hreach : ∀ ⦃a b : ℝ⦄, t 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ Ω,
      ∃ u y, IsAdmissibleControlTrajOn f g Ω a b z u y)
    (hvK : ∀ x ∈ Ω, vHatMacro (Fin.last K) x = c_T x)
    (hstep : ∀ (q : Fin K), ∀ x ∈ Ω, |localBellmanValue f g Ω c R (vHatMacro q.succ)
      (t ⟨m * q.1, by have := q.2; nlinarith⟩)
      (t ⟨m * (q.1 + 1), by have := q.2; nlinarith⟩) x -
      extendedHorizonPolicyEval f g c R (αOpt q) (αHat q) (vHatMacro q.succ)
        (t ⟨m * q.1, by have := q.2; nlinarith⟩) (t ⟨m * q.1 + 1, by have := q.2; nlinarith⟩)
        (t ⟨m * (q.1 + 1), by have := q.2; nlinarith⟩) x| +
      |extendedHorizonPolicyEval f g c R (αOpt q) (αHat q) (vHatMacro q.succ)
          (t ⟨m * q.1, by have := q.2; nlinarith⟩) (t ⟨m * q.1 + 1, by have := q.2; nlinarith⟩)
          (t ⟨m * (q.1 + 1), by have := q.2; nlinarith⟩) x -
        vHatMacro q.castSucc x| ≤ δ) :
    ∀ x ∈ Ω, |vHatMacro 0 x - optimalValueFun f g Ω c R c_T T (t 0) x| ≤
      ((L : ℝ) / (m : ℝ)) * δ :=
  abs_sub_optimalValueFun_macroStride_zero_le hm hL ht_mono ht_last hc_cont hR_cont hc_nn hR_psd
    hcT_bdd hreach hvK fun q x hx ↦
      (abs_sub_le _ (extendedHorizonPolicyEval f g c R (αOpt q) (αHat q) (vHatMacro q.succ)
        (t ⟨m * q.1, by have := q.2; nlinarith⟩) (t ⟨m * q.1 + 1, by have := q.2; nlinarith⟩)
        (t ⟨m * (q.1 + 1), by have := q.2; nlinarith⟩) x) _).trans (hstep q x hx)

/-- **Extended-horizon stride-3 (`(L / 3) * δ`) error bound matching `fig:horizon`**: when
`L = 3 K` and each macro step `[t_{3q}, t_{3q+3}]` optimizes `αOpt q` on `[t_{3q}, t_{3q+1}]` and
evaluates `αHat q` on `[t_{3q+1}, t_{3q+3}]`, the error at `t 0` satisfies
`|\hat v_0(x) - v^*(t_0, x)| \le (L / 3) \delta`. -/
theorem abs_sub_optimalValueFun_extendedHorizon_stride_three_le {L K : ℕ} (hL : L = 3 * K)
    {t : Fin (L + 1) → ℝ} {T δ : ℝ} {vHatMacro : Fin (K + 1) → E → ℝ}
    {αOpt αHat : Fin K → ℝ → E → U} (ht_mono : Monotone t) (ht_last : t (Fin.last L) = T)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc (t 0) T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc (t 0) T)) (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z ∈ Ω, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (c_T '' Ω))
    (hreach : ∀ ⦃a b : ℝ⦄, t 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ Ω,
      ∃ u y, IsAdmissibleControlTrajOn f g Ω a b z u y)
    (hvK : ∀ x ∈ Ω, vHatMacro (Fin.last K) x = c_T x)
    (hstep : ∀ (q : Fin K), ∀ x ∈ Ω, |localBellmanValue f g Ω c R (vHatMacro q.succ)
      (t ⟨3 * q.1, by have := q.2; omega⟩)
      (t ⟨3 * (q.1 + 1), by have := q.2; omega⟩) x -
      extendedHorizonPolicyEval f g c R (αOpt q) (αHat q) (vHatMacro q.succ)
        (t ⟨3 * q.1, by have := q.2; omega⟩) (t ⟨3 * q.1 + 1, by have := q.2; omega⟩)
        (t ⟨3 * (q.1 + 1), by have := q.2; omega⟩) x| +
      |extendedHorizonPolicyEval f g c R (αOpt q) (αHat q) (vHatMacro q.succ)
          (t ⟨3 * q.1, by have := q.2; omega⟩) (t ⟨3 * q.1 + 1, by have := q.2; omega⟩)
          (t ⟨3 * (q.1 + 1), by have := q.2; omega⟩) x -
        vHatMacro q.castSucc x| ≤ δ) :
    ∀ x ∈ Ω, |vHatMacro 0 x - optimalValueFun f g Ω c R c_T T (t 0) x| ≤ ((L : ℝ) / 3) * δ := by
  simpa only [Nat.cast_ofNat] using abs_sub_optimalValueFun_extendedHorizon_macro_zero_le
    (by norm_num : 0 < 3) hL ht_mono ht_last hc_cont hR_cont hc_nn hR_psd hcT_bdd hreach hvK hstep

/-- **$L^\infty(\Omega)$ (`eLpNorm · ⊤`) extended-horizon stride-3 (`(L / 3) * δ`) error bound**
at `t 0`. -/
theorem eLpNorm_top_sub_optimalValueFun_extendedHorizon_stride_three_le [MeasureSpace E] {L K : ℕ}
    (hL : L = 3 * K) {t : Fin (L + 1) → ℝ} {T δ : ℝ} {vHatMacro : Fin (K + 1) → E → ℝ}
    {αOpt αHat : Fin K → ℝ → E → U} (hΩ : MeasurableSet Ω) (ht_mono : Monotone t)
    (ht_last : t (Fin.last L) = T)
    (hc_cont : ContinuousOn (Function.uncurry c) (Icc (t 0) T ×ˢ Ω))
    (hR_cont : ContinuousOn R (Icc (t 0) T)) (hc_nn : ∀ s ∈ Icc (t 0) T, ∀ z ∈ Ω, 0 ≤ c s z)
    (hR_psd : ∀ s ∈ Icc (t 0) T, ∀ v : U, 0 ≤ ⟪v, R s v⟫_ℝ) (hcT_bdd : BddBelow (c_T '' Ω))
    (hreach : ∀ ⦃a b : ℝ⦄, t 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ Ω,
      ∃ u y, IsAdmissibleControlTrajOn f g Ω a b z u y)
    (hvK : ∀ x ∈ Ω, vHatMacro (Fin.last K) x = c_T x)
    (hstep : ∀ (q : Fin K), ∀ x ∈ Ω, |localBellmanValue f g Ω c R (vHatMacro q.succ)
      (t ⟨3 * q.1, by have := q.2; omega⟩)
      (t ⟨3 * (q.1 + 1), by have := q.2; omega⟩) x -
      extendedHorizonPolicyEval f g c R (αOpt q) (αHat q) (vHatMacro q.succ)
        (t ⟨3 * q.1, by have := q.2; omega⟩) (t ⟨3 * q.1 + 1, by have := q.2; omega⟩)
        (t ⟨3 * (q.1 + 1), by have := q.2; omega⟩) x| +
      |extendedHorizonPolicyEval f g c R (αOpt q) (αHat q) (vHatMacro q.succ)
          (t ⟨3 * q.1, by have := q.2; omega⟩) (t ⟨3 * q.1 + 1, by have := q.2; omega⟩)
          (t ⟨3 * (q.1 + 1), by have := q.2; omega⟩) x -
        vHatMacro q.castSucc x| ≤ δ)
    (hmeas : AEStronglyMeasurable
      (fun x ↦ vHatMacro 0 x - optimalValueFun f g Ω c R c_T T (t 0) x) (volume.restrict Ω)) :
    eLpNorm (fun x ↦ vHatMacro 0 x - optimalValueFun f g Ω c R c_T T (t 0) x)
      ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal (((L : ℝ) / 3) * δ) :=
  eLpNorm_top_restrict_le_of_forall_abs_le hΩ hmeas
    (abs_sub_optimalValueFun_extendedHorizon_stride_three_le hL ht_mono ht_last hc_cont hR_cont
      hc_nn hR_psd hcT_bdd hreach hvK hstep)

end ExtendedHorizonMacroError

section ExtendedHorizonWitness

private lemma memLp_two_of_continuousOn_Icc {U : Type*} [NormedAddCommGroup U]
    {t₀ t₁ : ℝ} {u : ℝ → U} (hu : ContinuousOn u (Icc t₀ t₁)) :
    MemLp u 2 (volume.restrict (Icc t₀ t₁)) := by
  have : Fact (volume (Icc t₀ t₁) < ∞) := ⟨measure_Icc_lt_top⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  exact MemLp.of_bound (hu.aestronglyMeasurable measurableSet_Icc) M
    ((ae_restrict_iff' measurableSet_Icc).mpr (Filter.Eventually.of_forall hM))

private lemma localPolicyEval_integrator_of_hasDerivAt_on {a b : ℝ} (hab : a ≤ b)
    {z : EuclideanSpace ℝ (Fin 2)}
    {α : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hyc : ContinuousOn y (Icc a b)) (hy0 : y a = z)
    (hαy : ContinuousOn (fun t ↦ α t (y t)) (Icc a b))
    (hder : ∀ t ∈ Icc a b, HasDerivAt y (α t (y t)) t)
    (hα_cont : ContinuousOn (Function.uncurry α) (Icc a b ×ˢ Set.univ))
    (hα_lip : ∀ t ∈ Icc a b, ∀ z₁ z₂, ‖α t z₁ - α t z₂‖ ≤ ‖z₁ - z₂‖) :
    localPolicyEval (0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun _ _ ↦ ContinuousLinearMap.id ℝ _) (0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (fun _ ↦ ContinuousLinearMap.id ℝ _) α ψ a b z =
      (∫ t in a..b, ‖α t (y t)‖ ^ 2) + ψ (y b) := by
  have hy : IsClosedLoopTrajOn 0 (fun _ _ ↦ ContinuousLinearMap.id ℝ _) Set.univ α a b z y :=
    isClosedLoopTrajOn_iff.mpr <| IsAdmissibleControlTrajOn.of_hasDerivAt hab hyc
      (fun _ _ ↦ mem_univ _) hy0 (memLp_two_of_continuousOn_Icc hαy)
      (hαy.integrableOn_Icc.congr_fun (fun _ _ ↦ by simp) measurableSet_Icc)
      fun t ht ↦ by simpa using hder t (Ioo_subset_Icc_self ht)
  have heq := hy.eq_on_closedLoopTrajectory (L_f := 0) (L_g := 0) (L_α := 1) continuousOn_const
    hα_cont (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    fun t ht z₁ z₂ ↦ by simpa using hα_lip t ht z₁ z₂
  rw [localPolicyEval_apply, policyStageCost_apply, ← bolzaStageCost_congr_ae hab
    ((ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun t ht ↦ congrArg (α t) (heq ht))) heq, bolzaStageCost_apply]
  simp [quadControlRunningCost_apply]

private lemma localPolicyEval_integrator_tail_opt (z : EuclideanSpace ℝ (Fin 2)) :
    let E2 := EuclideanSpace ℝ (Fin 2); let idE2 := ContinuousLinearMap.id ℝ E2
    let cT : E2 → ℝ := fun w ↦ ‖w‖ ^ 2
    let αOpt : ℝ → E2 → E2 := fun t w ↦ -(1 / (2 - t)) • w
    localPolicyEval 0 (fun _ _ ↦ idE2) 0 (fun _ ↦ idE2) αOpt cT (1 / 3) 1 z =
      (3 / 5 : ℝ) * ‖z‖ ^ 2 := by
  intro E2 idE2 cT αOpt
  let y : ℝ → E2 := fun t ↦ ((3 / 5 : ℝ) * (2 - t)) • z
  have h13 : (1 / 3 : ℝ) ≤ 1 := by norm_num
  have hαy (t : ℝ) (ht : t ∈ Icc (1 / 3 : ℝ) 1) : αOpt t (y t) = -(3 / 5 : ℝ) • z := by
    dsimp only [αOpt, y]; rw [smul_smul]; congr 1; field_simp [show 2 - t ≠ 0 by linarith [ht.2]]
  rw [localPolicyEval_integrator_of_hasDerivAt_on h13 (α := αOpt) (y := y) (by fun_prop)
    (by dsimp [y]; norm_num) ((continuousOn_const (c := -(3 / 5 : ℝ) • z)).congr hαy)
    (fun t ht ↦ by
      rw [hαy t ht]
      exact ((((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).const_mul
        (3 / 5 : ℝ)).congr_deriv (by ring)).smul_const z)
    (((continuousOn_const.div (continuousOn_const.sub continuousOn_fst) fun p hp ↦
      sub_ne_zero.mpr (by change 2 ≠ p.1; linarith [hp.1.2])).neg).smul continuousOn_snd)
    fun t ht z₁ z₂ ↦ by
      dsimp only [αOpt]; rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, one_div,
        abs_of_pos (inv_pos.mpr (by linarith [ht.2]))]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith [ht.2]))]
  have hrun (t : ℝ) (ht : t ∈ uIcc (1 / 3 : ℝ) 1) :
      ‖αOpt t (y t)‖ ^ 2 = (9 / 25 : ℝ) * ‖z‖ ^ 2 := by
    rw [uIcc_of_le h13] at ht; rw [hαy t ht, norm_smul, Real.norm_eq_abs]; norm_num; ring
  have hy1 : cT (y 1) = (9 / 25 : ℝ) * ‖z‖ ^ 2 := by
    dsimp [cT, y]; rw [norm_smul, Real.norm_eq_abs]; norm_num; ring
  rw [intervalIntegral.integral_congr hrun, intervalIntegral.integral_const, smul_eq_mul, hy1]
  ring

private lemma localPolicyEval_integrator_head_evals (x : EuclideanSpace ℝ (Fin 2)) :
    let E2 := EuclideanSpace ℝ (Fin 2); let idE2 := ContinuousLinearMap.id ℝ E2
    let ψ : E2 → ℝ := fun w ↦ (3 / 5 : ℝ) * ‖w‖ ^ 2
    let α₁ : ℝ → E2 → E2 := fun _ w ↦ -(3 / 5 : ℝ) • w
    let αOpt : ℝ → E2 → E2 := fun t w ↦ -(1 / (2 - t)) • w
    localPolicyEval 0 (fun _ _ ↦ idE2) 0 (fun _ ↦ idE2) 0 ψ 0 (1 / 3) x =
        (3 / 5 : ℝ) * ‖x‖ ^ 2 ∧
      localPolicyEval 0 (fun _ _ ↦ idE2) 0 (fun _ ↦ idE2) α₁ ψ 0 (1 / 3) x =
        ((3 / 10 : ℝ) * (1 + Real.exp (-2 / 5))) * ‖x‖ ^ 2 ∧
      localPolicyEval 0 (fun _ _ ↦ idE2) 0 (fun _ ↦ idE2) αOpt ψ 0 (1 / 3) x =
        ‖x‖ ^ 2 / 2 := by
  intro E2 idE2 ψ α₁ αOpt
  have h013 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [localPolicyEval_integrator_of_hasDerivAt_on h013 continuousOn_const rfl continuousOn_const
      (fun t _ ↦ hasDerivAt_const t x) continuousOn_const fun _ _ _ _ ↦ by simp]; simp [ψ]
  · let y : ℝ → E2 := fun t ↦ Real.exp (-(3 / 5 : ℝ) * t) • x
    have hyc : Continuous y := by fun_prop
    have hαc : Continuous (Function.uncurry α₁) := by
      change Continuous (fun p : ℝ × E2 ↦ -(3 / 5 : ℝ) • p.2); fun_prop
    rw [localPolicyEval_integrator_of_hasDerivAt_on h013 (α := α₁) (y := y) hyc.continuousOn
      (by simp [y]) (hyc.const_smul (-(3 / 5 : ℝ))).continuousOn
      (fun t _ ↦
        (((hasDerivAt_id' t).const_mul (-(3 / 5 : ℝ))).exp.smul_const x).congr_deriv
          (by dsimp only [α₁, y]; rw [smul_smul]; congr 1; ring))
      hαc.continuousOn fun t _ z₁ z₂ ↦ by
        dsimp only [α₁]; rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)]
    have hrun (t : ℝ) :
        ‖α₁ t (y t)‖ ^ 2 = (9 / 25 : ℝ) * Real.exp (-(6 / 5 : ℝ) * t) * ‖x‖ ^ 2 := by
      dsimp only [α₁, y]; rw [smul_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow,
        ← Real.exp_nat_mul]
      rw [show ((2 : ℕ) : ℝ) * (-(3 / 5 : ℝ) * t) = -(6 / 5 : ℝ) * t by norm_num; ring]
      norm_num
    have hint : (∫ t in (0 : ℝ)..(1 / 3 : ℝ), Real.exp (-(6 / 5 : ℝ) * t)) =
        (5 / 6 : ℝ) * (1 - Real.exp (-2 / 5)) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (((hasDerivAt_id' t).const_mul (-(6 / 5 : ℝ))).exp.const_mul
          (-(5 / 6 : ℝ))).congr_deriv (by ring))
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      norm_num; ring_nf
    have hterm : ψ (y (1 / 3)) = (3 / 5 : ℝ) * Real.exp (-2 / 5) * ‖x‖ ^ 2 := by
      dsimp only [ψ, y]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
        ← Real.exp_nat_mul]; norm_num; ring_nf
    simp_rw [hrun, intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, hint,
      hterm]
    ring
  · let y : ℝ → E2 := fun t ↦ ((2 - t) / 2) • x
    have hαy (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 3)) : αOpt t (y t) = -(1 / 2 : ℝ) • x := by
      dsimp only [αOpt, y]; rw [smul_smul]; congr 1
      field_simp [show 2 - t ≠ 0 by linarith [ht.2]]
    rw [localPolicyEval_integrator_of_hasDerivAt_on h013 (α := αOpt) (y := y) (by fun_prop)
      (by simp [y]) ((continuousOn_const (c := -(1 / 2 : ℝ) • x)).congr hαy)
      (fun t ht ↦ by
        rw [hαy t ht]
        exact ((((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).div_const 2).congr_deriv
          (by ring)).smul_const x)
      (((continuousOn_const.div (continuousOn_const.sub continuousOn_fst) fun p hp ↦
        sub_ne_zero.mpr (by change 2 ≠ p.1; linarith [hp.1.2])).neg).smul continuousOn_snd)
      fun t ht z₁ z₂ ↦ by
        dsimp only [αOpt]; rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, one_div,
          abs_of_pos (inv_pos.mpr (by linarith [ht.2]))]
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith [ht.2]))]
    have hrun (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) (1 / 3)) : ‖αOpt t (y t)‖ ^ 2 = ‖x‖ ^ 2 / 4 := by
      rw [uIcc_of_le h013] at ht; rw [hαy t ht, norm_smul, Real.norm_eq_abs]; norm_num; ring
    have hy13 : ψ (y (1 / 3)) = (5 / 12 : ℝ) * ‖x‖ ^ 2 := by
      dsimp [ψ, y]; rw [norm_smul, Real.norm_eq_abs]; norm_num; ring
    rw [intervalIntegral.integral_congr hrun, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, hy13]
    ring

/-- **Concrete `EuclideanSpace ℝ (Fin 2)` witness for `fig:horizon` on `[0, 1]`** with split
`t₀ = 0, t₁ = 1 / 3, t_H = 1`: along the optimal tail policy `αOpt(t, z) = -(1 / (2 - t)) • z` on
`[1 / 3, 1]` and terminal cost `vHat(z) = ‖z‖^2`, one hybrid Howard improvement step from
`α₀ = 0` (`v₀(t, z) = (3 / 5) ‖z‖^2`) produces `α₁(t, z) = -(3 / 5) • z`, admits a spliced
closed-loop trajectory on `[0, 1]`, strictly decreases cost for `x ≠ 0`, and optimizing
`[0, 1 / 3]` via `αOpt` recovers `v^*(0, x) = ‖x‖^2 / 2`. -/
theorem extendedHorizon_integrator_euclidean_fin2_witness :
    let E2 := EuclideanSpace ℝ (Fin 2); let idE2 : E2 →L[ℝ] E2 := ContinuousLinearMap.id ℝ E2
    let f : ℝ → E2 → E2 := 0; let g : ℝ → E2 → (E2 →L[ℝ] E2) := fun _ _ ↦ idE2
    let c : ℝ → E2 → ℝ := 0; let R : ℝ → (E2 →L[ℝ] E2) := fun _ ↦ idE2
    let vHat : E2 → ℝ := fun z ↦ ‖z‖ ^ 2; let v₀ : ℝ → E2 → ℝ := fun _ z ↦ (3 / 5 : ℝ) * ‖z‖ ^ 2
    let α₁ : ℝ → E2 → E2 := optimalFeedbackLaw g R v₀
    let αOpt : ℝ → E2 → E2 := fun t z ↦ -(1 / (2 - t)) • z
    (∀ x : E2, extendedHorizonPolicyEval f g c R 0 αOpt vHat 0 (1 / 3) 1 x =
        (3 / 5 : ℝ) * ‖x‖ ^ 2) ∧
      (∀ t : ℝ, ∀ z : E2, α₁ t z = -(3 / 5 : ℝ) • z) ∧
      (∀ x : E2, extendedHorizonPolicyEval f g c R α₁ αOpt vHat 0 (1 / 3) 1 x =
        ((3 / 10 : ℝ) * (1 + Real.exp (-2 / 5))) * ‖x‖ ^ 2) ∧
      (∀ x : E2, x ≠ 0 → optimalValueFun f g Set.univ c R vHat 1 0 x <
        extendedHorizonPolicyEval f g c R α₁ αOpt vHat 0 (1 / 3) 1 x ∧
        extendedHorizonPolicyEval f g c R α₁ αOpt vHat 0 (1 / 3) 1 x <
        extendedHorizonPolicyEval f g c R 0 αOpt vHat 0 (1 / 3) 1 x) ∧
      (∀ x : E2, extendedHorizonPolicyEval f g c R αOpt αOpt vHat 0 (1 / 3) 1 x =
        optimalValueFun f g Set.univ c R vHat 1 0 x) ∧
      (∀ x : E2, ∃ y, IsClosedLoopTrajOn f g Set.univ
        (extendedHorizonPolicy (1 / 3) α₁ αOpt) 0 1 x y ∧
        extendedHorizonPolicyEval f g c R α₁ αOpt vHat 0 (1 / 3) 1 x =
          policyStageCost c R vHat (extendedHorizonPolicy (1 / 3) α₁ αOpt) 0 1 y) := by
  intro E2 idE2 f g c R vHat v₀ α₁ αOpt
  have hgrad : ∀ z : E2, gradient (fun w : E2 ↦ (3 / 5 : ℝ) * ‖w‖ ^ 2) z =
      (6 / 5 : ℝ) • z := fun z ↦ by
    apply (InnerProductSpace.toDual ℝ E2).injective; ext w
    rw [toDual_gradient,
      ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul (3 / 5 : ℝ)).fderiv]
    simp; ring
  have hα₁_eq : ∀ t z, α₁ t z = -(3 / 5 : ℝ) • z := fun t z ↦ by
    dsimp only [α₁]; rw [optimalFeedbackLaw_apply]
    simp only [R, g, idE2, clmInv_id, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, v₀, hgrad, smul_smul]; norm_num
  have htail : localPolicyEval f g c R αOpt vHat (1 / 3) 1 = fun z ↦ (3 / 5 : ℝ) * ‖z‖ ^ 2 :=
    funext localPolicyEval_integrator_tail_opt
  have hcongr : ∀ α x, extendedHorizonPolicyEval f g c R α αOpt vHat 0 (1 / 3) 1 x =
      localPolicyEval f g c R α (fun w ↦ (3 / 5 : ℝ) * ‖w‖ ^ 2) 0 (1 / 3) x := fun α x ↦ by
    rw [extendedHorizonPolicyEval_apply, htail]
  have hα₁_fun : α₁ = fun _ w ↦ -(3 / 5 : ℝ) • w := funext fun t ↦ funext (hα₁_eq t)
  refine ⟨fun x ↦ ?_, hα₁_eq, fun x ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hcongr]; exact (localPolicyEval_integrator_head_evals x).1
  · rw [hcongr, hα₁_fun]; exact (localPolicyEval_integrator_head_evals x).2.1
  · rw [optimalValueFun_integrator_euclidean_fin2 x, hcongr, hα₁_fun,
      (localPolicyEval_integrator_head_evals x).2.1, hcongr,
      (localPolicyEval_integrator_head_evals x).1]
    have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hexp_lt_one : Real.exp (-2 / 5) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hexp_pow : (2 / 3 : ℝ) ^ 5 < (Real.exp (-2 / 5)) ^ 5 := by
      have he_lt : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
      have he2_lt : Real.exp 2 < 2.72 ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le two_ne_zero
      rw [← Real.exp_nat_mul, show (5 : ℕ) * (-2 / 5 : ℝ) = -(2 : ℝ) by norm_num, Real.exp_neg]
      exact (by norm_num : (2 / 3 : ℝ) ^ 5 < (2.72 ^ 2)⁻¹).trans
        ((inv_lt_inv₀ (by norm_num) (Real.exp_pos 2)).mpr he2_lt)
    have hexp_gt : (2 / 3 : ℝ) < Real.exp (-2 / 5) :=
      (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by norm_num : 5 ≠ 0)).mp hexp_pow
    constructor <;> nlinarith
  · rw [hcongr, (localPolicyEval_integrator_head_evals x).2.2,
      optimalValueFun_integrator_euclidean_fin2 x]
  · have hα₁_cont : ContinuousOn (Function.uncurry α₁) (Icc (0 : ℝ) (1 / 3) ×ˢ Set.univ) := by
      rw [hα₁_fun]; change ContinuousOn (fun p : ℝ × E2 ↦ -(3 / 5 : ℝ) • p.2) _; fun_prop
    have hαOpt_cont : ContinuousOn (Function.uncurry αOpt) (Icc (1 / 3 : ℝ) 1 ×ˢ Set.univ) :=
      ((continuousOn_const.div (continuousOn_const.sub continuousOn_fst) fun p hp ↦
        sub_ne_zero.mpr (by change 2 ≠ p.1; linarith [hp.1.2])).neg).smul continuousOn_snd
    have h₁ : IsClosedLoopTrajOn f g Set.univ α₁ 0 (1 / 3) x
        (closedLoopTrajectory f g α₁ 0 (1 / 3) x) :=
      isClosedLoopTrajOn_closedLoopTrajectory (L_f := 0) (L_g := 0) (M_g := 1) (L_α := 1)
        (by norm_num) x continuousOn_const continuousOn_const hα₁_cont
        (fun _ _ _ _ ↦ by simp [f]) (fun _ _ _ _ ↦ by simp [g])
        (fun _ _ _ ↦ by simp [g, idE2]) fun t _ z₁ z₂ ↦ by
          rw [hα₁_eq, hα₁_eq, ← smul_sub, norm_smul, Real.norm_eq_abs, one_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
    let x₁ := closedLoopTrajectory f g α₁ 0 (1 / 3) x (1 / 3)
    have h₂ : IsClosedLoopTrajOn f g Set.univ αOpt (1 / 3) 1 x₁
        (closedLoopTrajectory f g αOpt (1 / 3) 1 x₁) :=
      isClosedLoopTrajOn_closedLoopTrajectory (L_f := 0) (L_g := 0) (M_g := 1) (L_α := 1)
        (by norm_num) x₁ continuousOn_const continuousOn_const hαOpt_cont
        (fun _ _ _ _ ↦ by simp [f]) (fun _ _ _ _ ↦ by simp [g])
        (fun _ _ _ ↦ by simp [g, idE2]) fun t ht z₁ z₂ ↦ by
          dsimp only [αOpt]; rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg, one_div,
            abs_of_pos (inv_pos.mpr (by linarith [ht.2])), one_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by linarith [ht.2]))
    exact ⟨_, isClosedLoopTrajOn_extendedHorizonPolicy_splice h₁ h₂,
      extendedHorizonPolicyEval_eq_policyStageCost_splice h₁ h₂
        continuousOn_const continuousOn_const⟩

end ExtendedHorizonWitness
end ExtendedHorizonPolicyIteration

/-! ### 3. Control-Gradient and Mixed-$H^2$ Regularized Empirical Loss (`\eqref{eq:regularizer2}`)
-/

section ControlGradientRegularizer

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Adjoint feedback gradient vector $g(t_0, x)^* D v(x) \in U$ via the Riesz dual on $U$. -/
noncomputable def controlAdjointGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → (U →L[ℝ] E)) (t₀ : ℝ) (v : E → ℝ) (x : E) : U :=
  (InnerProductSpace.toDual ℝ U).symm ((fderiv ℝ v x).comp (g t₀ x))

/-- Function-level unfolding of `controlAdjointGrad`. -/
theorem controlAdjointGrad_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → (U →L[ℝ] E)) (t₀ : ℝ) (v : E → ℝ) : controlAdjointGrad g t₀ v =
      fun x ↦ (InnerProductSpace.toDual ℝ U).symm ((fderiv ℝ v x).comp (g t₀ x)) := by rfl

@[simp, grind =]
theorem controlAdjointGrad_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → (U →L[ℝ] E)) (t₀ : ℝ) (v : E → ℝ) (x : E) : controlAdjointGrad g t₀ v x =
      (InnerProductSpace.toDual ℝ U).symm ((fderiv ℝ v x).comp (g t₀ x)) := by rfl

/-- Fundamental adjoint identity $\langle g(t_0, x)^* D v(x), u\rangle = D v(x)(g(t_0, x) u)$. -/
theorem inner_controlAdjointGrad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E → (U →L[ℝ] E)) (t₀ : ℝ) (v : E → ℝ) (x : E) (u : U) :
    ⟪controlAdjointGrad g t₀ v x, u⟫_ℝ = fderiv ℝ v x (g t₀ x u) := by
  rw [controlAdjointGrad_apply, InnerProductSpace.toDual_symm_apply]; rfl

/-- Control-gradient and mixed-Sobolev regularized empirical regression objective
(`\eqref{eq:regularizer2}`) on $[a, b]^d$. -/
noncomputable def controlRegularizedLoss {d J : ℕ} (a b : ℝ)
    (g : ℝ → (Fin d → ℝ) → (U →L[ℝ] (Fin d → ℝ))) (RInv : U →L[ℝ] U) (t₀ η δReg : ℝ)
    (samples : Fin J → (Fin d → ℝ)) (uSamples : Fin J → U) (target v : (Fin d → ℝ) → ℝ) : ℝ :=
  empiricalLeastSquaresLoss samples target v + η * ((1 / (J : ℝ)) * ∑ j : Fin J,
    ‖uSamples j + (1 / 2 : ℝ) • RInv (controlAdjointGrad g t₀ v (samples j))‖ ^ 2) +
    δReg * Real.sqrt (MixedBox.mixedH2NormSq a b v)

/-- Function-level unfolding of `controlRegularizedLoss`. -/
theorem controlRegularizedLoss_def {d J : ℕ} (a b : ℝ)
    (g : ℝ → (Fin d → ℝ) → (U →L[ℝ] (Fin d → ℝ))) (RInv : U →L[ℝ] U) (t₀ η δReg : ℝ)
    (samples : Fin J → (Fin d → ℝ)) (uSamples : Fin J → U) (target : (Fin d → ℝ) → ℝ) :
    controlRegularizedLoss a b g RInv t₀ η δReg samples uSamples target = fun v ↦
      empiricalLeastSquaresLoss samples target v + η * ((1 / (J : ℝ)) * ∑ j : Fin J,
        ‖uSamples j + (1 / 2 : ℝ) • RInv (controlAdjointGrad g t₀ v (samples j))‖ ^ 2) +
        δReg * Real.sqrt (MixedBox.mixedH2NormSq a b v) := by rfl

@[simp, grind =]
theorem controlRegularizedLoss_apply {d J : ℕ} (a b : ℝ)
    (g : ℝ → (Fin d → ℝ) → (U →L[ℝ] (Fin d → ℝ))) (RInv : U →L[ℝ] U) (t₀ η δReg : ℝ)
    (samples : Fin J → (Fin d → ℝ)) (uSamples : Fin J → U) (target v : (Fin d → ℝ) → ℝ) :
    controlRegularizedLoss a b g RInv t₀ η δReg samples uSamples target v =
      empiricalLeastSquaresLoss samples target v + η * ((1 / (J : ℝ)) * ∑ j : Fin J,
        ‖uSamples j + (1 / 2 : ℝ) • RInv (controlAdjointGrad g t₀ v (samples j))‖ ^ 2) +
        δReg * Real.sqrt (MixedBox.mixedH2NormSq a b v) := by rfl

/-- `controlRegularizedLoss` dominates `empiricalLeastSquaresLoss` when
$\eta, \delta_{\mathrm{reg}} \ge 0$. -/
theorem empiricalLeastSquaresLoss_le_controlRegularizedLoss {d J : ℕ} {a b : ℝ}
    {g : ℝ → (Fin d → ℝ) → (U →L[ℝ] (Fin d → ℝ))} {RInv : U →L[ℝ] U} {t₀ η δReg : ℝ}
    (hη : 0 ≤ η) (hδReg : 0 ≤ δReg) (samples : Fin J → (Fin d → ℝ)) (uSamples : Fin J → U)
    (target v : (Fin d → ℝ) → ℝ) :
    empiricalLeastSquaresLoss samples target v ≤
      controlRegularizedLoss a b g RInv t₀ η δReg samples uSamples target v := by
  rw [controlRegularizedLoss_apply]
  have h1 : 0 ≤ η * ((1 / (J : ℝ)) * ∑ j : Fin J,
      ‖uSamples j + (1 / 2 : ℝ) • RInv (controlAdjointGrad g t₀ v (samples j))‖ ^ 2) :=
    mul_nonneg hη (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have h2 : 0 ≤ δReg * Real.sqrt (MixedBox.mixedH2NormSq a b v) :=
    mul_nonneg hδReg (Real.sqrt_nonneg _)
  linarith

/-- Nonnegativity of `controlRegularizedLoss` when $\eta, \delta_{\mathrm{reg}} \ge 0$. -/
theorem controlRegularizedLoss_nonneg {d J : ℕ} {a b : ℝ}
    {g : ℝ → (Fin d → ℝ) → (U →L[ℝ] (Fin d → ℝ))} {RInv : U →L[ℝ] U} {t₀ η δReg : ℝ}
    (hη : 0 ≤ η) (hδReg : 0 ≤ δReg) (samples : Fin J → (Fin d → ℝ)) (uSamples : Fin J → U)
    (target v : (Fin d → ℝ) → ℝ) :
    0 ≤ controlRegularizedLoss a b g RInv t₀ η δReg samples uSamples target v :=
  (empiricalLeastSquaresLoss_nonneg samples target v).trans
    (empiricalLeastSquaresLoss_le_controlRegularizedLoss hη hδReg samples uSamples target v)

/-- Unregularized ($\delta_{\mathrm{reg}} = 0$) consistency of `controlRegularizedLoss` under the
Pontryagin feedback law $u^*_j = -\frac{1}{2} R^{-1} g(t_0, x_j)^* D v^*(x_j)$. -/
theorem controlRegularizedLoss_eq_zero_of_pontryagin {d J : ℕ} (a b : ℝ)
    (g : ℝ → (Fin d → ℝ) → (U →L[ℝ] (Fin d → ℝ))) (RInv : U →L[ℝ] U) (t₀ η : ℝ)
    (samples : Fin J → (Fin d → ℝ)) {uSamples : Fin J → U} {vStar : (Fin d → ℝ) → ℝ}
    (hpont : ∀ j : Fin J, uSamples j =
      -((1 / 2 : ℝ) • RInv (controlAdjointGrad g t₀ vStar (samples j)))) :
    controlRegularizedLoss a b g RInv t₀ η 0 samples uSamples vStar vStar = 0 := by
  simp [controlRegularizedLoss_apply, hpont]

end ControlGradientRegularizer

end Papers.arxiv_2104_06108
