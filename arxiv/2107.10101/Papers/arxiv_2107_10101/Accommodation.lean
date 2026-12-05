/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Vasquez-Beltran, B. Jayawardhana, R.
   Peletier, "Modeling and analysis of Duhem hysteresis operators with butterfly loops",
   arXiv:2107.10101v1, https://arxiv.org/abs/2107.10101. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10101.BabuskaCriteria

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Periodic Inputs, Babuška Accommodation, and Divergence for Duhem Hysteresis

This module formalizes Section III.B (`The Duhem operator with a periodic input`, lines
410–673) of M. A. Vasquez-Beltran, B. Jayawardhana, and R. Peletier, *Modeling and analysis
of Duhem hysteresis operators with butterfly loops* (`arXiv:2107.10101v1`), under standard Lean
axioms and without requiring backward one-sided Lipschitz regularity:

1. **Periodic monotone input splitting (`uPlusPer`, `uMinusPer`)**:
   splitting a periodic input $u_p$ into ascending and descending branches
   $u_{p+} = \mathcal{R}_{t_1}(u_p)$ and $u_{p-} = \mathcal{S}_{t_1}(\mathcal{R}_T(u_p))$,
   their local absolute continuity and monotonicity, and identification of
   $\mathcal{Y}_{u_{p+}}$ and $\mathcal{Y}_{u_{p-}}$ with `duhemUpBranch` and
   `duhemDownBranch` on $[\upsilon_{\min}, \upsilon_{\max}] = [u_p(0), u_p(t_1)]$.
2. **Discrete Poincaré sequences and trajectory reconstruction (`gammaSeq`, `zetaSeq`,
   `returnMap`, `outputMap_simplePeriodic_piecewise`)**:
   recursive sequences $(\gamma_n)$ and $(\zeta_n)$ (``,
   ``), the first-return map, and the piecewise reconstruction of
   $Y_{u_p}(t, y_0)$ on $[nT, t_1 + nT)$ and $[t_1 + nT, (n+1)T)$.
3. **Co-monotonicity, stabilization, and unboundedness (`sequences_monotonic`,
   `sequences_constant_a`, `sequences_constant_b`, `sequences_unbounded`)**:
   Lemmas 2, 3, and 4 (``,
   ``, ``), together with
   the cycle integral increment formulas (`gammaSeq_sub_eq_integral`,
   `gammaSeq_sub_eq_integral_anhysteresis`).
4. **Babuška accommodation and uniqueness (`sequences_bounded_convergent`,
   `accommodation_periodic_attractor`, `sequences_convergent_unique`)**:
   Propositions 1 and 2 (``,
   ``), proved without backward one-sided Lipschitz
   regularity.
5. **Repaired divergence criterion (`returnMap_sub_strictMono`,
   `returnMap_fixedPoint_unique_of_divergent`, `sequences_divergent_trichotomy`,
   `sequences_divergent`)**:
   repaired Corollary 1 (``), proved without backward
   one-sided Lipschitz regularity.

## Source correspondence

* `main.tex`: Section III.B (``,
  ``, ``,
  ``, ``,
  ``, ``,
  ``, ``, and
  ``).

## Formalization notes

* In `arXiv:2107.10101v1`, Corollary 1 (``) omits the
  non-equilibrium assumption $P(\gamma_0) \neq \gamma_0$: when the reversed strict Babuška
  monotonicity inequalities hold alongside an anhysteresis curve $f_1(\upsilon, \alpha(\upsilon))
  = f_2(\upsilon, \alpha(\upsilon))$, any fixed point $\gamma_*$ of the return map produces
  constant sequences $\gamma_n = \gamma_*$ and $\zeta_n = \zeta_*$. The repaired statements
  establish strict monotonicity of $\gamma \mapsto P(\gamma) - \gamma$, uniqueness of the
  fixed point, and divergence to $+\infty$ (resp. $-\infty$) whenever $P(\gamma_0) > \gamma_0$
  (resp. $P(\gamma_0) < \gamma_0$).
-/

@[expose] public section

namespace Papers.arxiv_2107_10101

open DuhemHysteresis Filter Function MeasureTheory Set
open scoped Topology

section PeriodicInputSplitting

/-- Ascending branch input `u_{p+} = \mathcal{R}_{t_1}(u_p)` obtained by right-continuing
`u_p` after `t₁`. -/
noncomputable def uPlusPer (u_p : ℝ → ℝ) (t₁ : ℝ) : ℝ → ℝ :=
  rightContinuationOp t₁ u_p

/-- Definitional unfolding of `uPlusPer`. -/
theorem uPlusPer_def (u_p : ℝ → ℝ) (t₁ : ℝ) :
    uPlusPer u_p t₁ = rightContinuationOp t₁ u_p := rfl

@[simp, grind =]
theorem uPlusPer_apply (u_p : ℝ → ℝ) (t₁ t : ℝ) :
    uPlusPer u_p t₁ t = if t ≤ t₁ then u_p t else u_p t₁ := rfl

theorem uPlusPer_of_le (u_p : ℝ → ℝ) {t₁ t : ℝ} (ht : t ≤ t₁) :
    uPlusPer u_p t₁ t = u_p t :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)

theorem uPlusPer_of_ge (u_p : ℝ → ℝ) {t₁ t : ℝ} (ht : t₁ ≤ t) :
    uPlusPer u_p t₁ t = u_p t₁ := by
  rw [uPlusPer_apply]
  split_ifs with h
  · rw [le_antisymm h ht]
  · rfl

/-- Descending branch input `u_{p-} = \mathcal{S}_{t_1}(\mathcal{R}_T(u_p))` obtained by
right-continuing `u_p` at `T` and shifting by `t₁`. -/
noncomputable def uMinusPer (u_p : ℝ → ℝ) (T t₁ : ℝ) : ℝ → ℝ :=
  rightShiftOp t₁ (rightContinuationOp T u_p)

/-- Definitional unfolding of `uMinusPer`. -/
theorem uMinusPer_def (u_p : ℝ → ℝ) (T t₁ : ℝ) :
    uMinusPer u_p T t₁ = rightShiftOp t₁ (rightContinuationOp T u_p) := rfl

@[simp, grind =]
theorem uMinusPer_apply (u_p : ℝ → ℝ) (T t₁ t : ℝ) :
    uMinusPer u_p T t₁ t = if t + t₁ ≤ T then u_p (t + t₁) else u_p T := rfl

theorem uMinusPer_of_le (u_p : ℝ → ℝ) {T t₁ t : ℝ} (ht : t + t₁ ≤ T) :
    uMinusPer u_p T t₁ t = u_p (t + t₁) :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)

theorem uMinusPer_of_ge (u_p : ℝ → ℝ) {T t₁ t : ℝ} (ht : T ≤ t + t₁) :
    uMinusPer u_p T t₁ t = u_p T := by
  rw [uMinusPer_apply]
  split_ifs with h
  · rw [le_antisymm h ht]
  · rfl

/-- Local absolute continuity on `[0, ∞)` of `uPlusPer u_p t₁` for a simple periodic input. -/
theorem locallyACOnNonneg_uPlusPer {u_p : ℝ → ℝ} {T t₁ : ℝ}
    (hu : IsSimplePeriodicInput u_p T t₁) :
    LocallyACOnNonneg (uPlusPer u_p t₁) := by
  rw [uPlusPer_def]
  exact locallyACOnNonneg_rightContinuation hu.2.1.le hu.1

/-- Monotonicity on `[0, ∞)` of `uPlusPer u_p t₁` for a simple periodic input. -/
theorem monotoneOn_Ici_uPlusPer {u_p : ℝ → ℝ} {T t₁ : ℝ}
    (hu : IsSimplePeriodicInput u_p T t₁) :
    MonotoneOn (uPlusPer u_p t₁) (Ici 0) := by
  rw [uPlusPer_def]
  exact monotoneOn_Ici_rightContinuation hu.2.1.le hu.2.2.2.2.1

/-- Local absolute continuity on `[0, ∞)` of `uMinusPer u_p T t₁` for a simple periodic
input. -/
theorem locallyACOnNonneg_uMinusPer {u_p : ℝ → ℝ} {T t₁ : ℝ}
    (hu : IsSimplePeriodicInput u_p T t₁) :
    LocallyACOnNonneg (uMinusPer u_p T t₁) := by
  rw [uMinusPer_def]
  exact locallyACOnNonneg_rightShift hu.2.1.le
    (locallyACOnNonneg_rightContinuation (hu.2.1.trans hu.2.2.1).le hu.1)

/-- Antitonicity on `[0, ∞)` of `uMinusPer u_p T t₁` for a simple periodic input. -/
theorem antitoneOn_Ici_uMinusPer {u_p : ℝ → ℝ} {T t₁ : ℝ}
    (hu : IsSimplePeriodicInput u_p T t₁) :
    AntitoneOn (uMinusPer u_p T t₁) (Ici 0) := by
  intro s hs t ht hst
  have ht₁T : t₁ ≤ T := hu.2.2.1.le
  have hanti := hu.2.2.2.2.2.1
  have hmem : ∀ r : ℝ, 0 ≤ r → max t₁ (min (r + t₁) T) ∈ Icc t₁ T := fun r _ ↦
    ⟨le_max_left _ _, max_le ht₁T (min_le_right _ _)⟩
  have heq : ∀ r : ℝ, 0 ≤ r → uMinusPer u_p T t₁ r = u_p (max t₁ (min (r + t₁) T)) := by
    intro r hr
    rcases le_total (r + t₁) T with hrT | hTr
    · rw [uMinusPer_of_le u_p hrT, min_eq_left hrT, max_eq_right (by linarith)]
    · rw [uMinusPer_of_ge u_p hTr, min_eq_right hTr, max_eq_right ht₁T]
  rw [heq s hs, heq t ht]
  exact hanti (hmem s hs) (hmem t ht) (by gcongr)

/-- Identification of `upParam f₁ f₂ (uPlusPer u_p t₁)` with `duhemUpBranch` starting from
`u_p 0`. -/
theorem upParam_uPlusPer_eq (f₁ f₂ : ℝ → ℝ → ℝ) {u_p : ℝ → ℝ} {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (v γ : ℝ) :
    upParam f₁ f₂ (uPlusPer u_p t₁) v γ = duhemUpBranch f₁ f₂ (u_p 0) γ v := by
  rw [upParam_apply, uPlusPer_of_le u_p ht₁]

/-- Identification of `downParam f₁ f₂ (uMinusPer u_p T t₁)` with `duhemDownBranch` starting
from `u_p t₁`. -/
theorem downParam_uMinusPer_eq (f₁ f₂ : ℝ → ℝ → ℝ) {u_p : ℝ → ℝ} {T t₁ : ℝ}
    (ht₁T : t₁ ≤ T) (v ζ : ℝ) :
    downParam f₁ f₂ (uMinusPer u_p T t₁) v ζ = duhemDownBranch f₁ f₂ (u_p t₁) ζ v := by
  rw [downParam_apply, uMinusPer_of_le u_p (by linarith : 0 + t₁ ≤ T), zero_add]

/-- Agreement of `upParam f₁ f₂ (uPlusPer u_p t₁)` with `duhemUpBranch f₁ f₂ (u_p 0)` on
`[u_p 0, u_p t₁]`. -/
theorem upParam_uPlusPer_eqOn (f₁ f₂ : ℝ → ℝ → ℝ) {u_p : ℝ → ℝ} {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (γ : ℝ) :
    EqOn (fun v ↦ upParam f₁ f₂ (uPlusPer u_p t₁) v γ)
      (duhemUpBranch f₁ f₂ (u_p 0) γ) (Icc (u_p 0) (u_p t₁)) :=
  fun v _ ↦ upParam_uPlusPer_eq f₁ f₂ ht₁ v γ

/-- Agreement of `downParam f₁ f₂ (uMinusPer u_p T t₁)` with `duhemDownBranch f₁ f₂ (u_p t₁)`
on `[u_p 0, u_p t₁]`. -/
theorem downParam_uMinusPer_eqOn (f₁ f₂ : ℝ → ℝ → ℝ) {u_p : ℝ → ℝ} {T t₁ : ℝ}
    (ht₁T : t₁ ≤ T) (ζ : ℝ) :
    EqOn (fun v ↦ downParam f₁ f₂ (uMinusPer u_p T t₁) v ζ)
      (duhemDownBranch f₁ f₂ (u_p t₁) ζ) (Icc (u_p 0) (u_p t₁)) :=
  fun v _ ↦ downParam_uMinusPer_eq f₁ f₂ ht₁T v ζ

/-- Time-domain parameterization `Y_{u_{p+}}(t, γ) = \mathcal{Y}_{u_{p+}}(u_{p+}(t), γ)` on
`[0, t₁]`. -/
theorem upParam_uPlusPer_comp_eq_outputMap {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (hu : IsSimplePeriodicInput u_p T t₁) (γ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 t₁) :
    upParam f₁ f₂ (uPlusPer u_p t₁) (uPlusPer u_p t₁ t) γ =
      outputMap f₁ f₂ (uPlusPer u_p t₁) t γ :=
  upParam_comp_eq_outputMap hf₁ hf₂ hLip hμ₁ hμ₂ (locallyACOnNonneg_uPlusPer hu) hu.2.1.le
    ((monotoneOn_Ici_uPlusPer hu).mono Icc_subset_Ici_self) γ ht

/-- Time-domain parameterization `Y_{u_{p-}}(t, ζ) = \mathcal{Y}_{u_{p-}}(u_{p-}(t), ζ)` on
`[0, T - t₁]`. -/
theorem downParam_uMinusPer_comp_eq_outputMap {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (hu : IsSimplePeriodicInput u_p T t₁) (ζ : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 (T - t₁)) :
    downParam f₁ f₂ (uMinusPer u_p T t₁) (uMinusPer u_p T t₁ t) ζ =
      outputMap f₁ f₂ (uMinusPer u_p T t₁) t ζ :=
  downParam_comp_eq_outputMap hf₁ hf₂ hLip hμ₁ hμ₂ (locallyACOnNonneg_uMinusPer hu)
    (sub_nonneg.mpr hu.2.2.1.le) ((antitoneOn_Ici_uMinusPer hu).mono Icc_subset_Ici_self) ζ ht

/-- Uniqueness of `\mathcal{Y}_{u_{p+}}` on `[u_p 0, u_p t₁]` from its defining relation along
`u_{p+}`. -/
theorem eq_upParam_uPlusPer_of_spec {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (hu : IsSimplePeriodicInput u_p T t₁) {Ycal : ℝ → ℝ → ℝ}
    (hspec : ∀ t ∈ Icc 0 t₁, ∀ γ,
      Ycal (uPlusPer u_p t₁ t) γ = outputMap f₁ f₂ (uPlusPer u_p t₁) t γ)
    {v : ℝ} (hv : v ∈ Icc (u_p 0) (u_p t₁)) (γ : ℝ) :
    Ycal v γ = upParam f₁ f₂ (uPlusPer u_p t₁) v γ := by
  have hv' : v ∈ Icc (uPlusPer u_p t₁ 0) (uPlusPer u_p t₁ t₁) := by
    simpa only [uPlusPer_of_le u_p hu.2.1.le, uPlusPer_of_le u_p le_rfl] using hv
  exact eq_upParam_of_spec hf₁ hf₂ hLip hμ₁ hμ₂ (locallyACOnNonneg_uPlusPer hu) hu.2.1.le
    ((monotoneOn_Ici_uPlusPer hu).mono Icc_subset_Ici_self) hspec hv' γ

/-- Uniqueness of `\mathcal{Y}_{u_{p-}}` on `[u_p 0, u_p t₁]` from its defining relation along
`u_{p-}`. -/
theorem eq_downParam_uMinusPer_of_spec {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (hu : IsSimplePeriodicInput u_p T t₁) {Ycal : ℝ → ℝ → ℝ}
    (hspec : ∀ t ∈ Icc 0 (T - t₁), ∀ ζ,
      Ycal (uMinusPer u_p T t₁ t) ζ = outputMap f₁ f₂ (uMinusPer u_p T t₁) t ζ)
    {v : ℝ} (hv : v ∈ Icc (u_p 0) (u_p t₁)) (ζ : ℝ) :
    Ycal v ζ = downParam f₁ f₂ (uMinusPer u_p T t₁) v ζ := by
  have h0 : uMinusPer u_p T t₁ 0 = u_p t₁ := by
    rw [uMinusPer_of_le u_p (by linarith [hu.2.2.1] : 0 + t₁ ≤ T), zero_add]
  have hT : uMinusPer u_p T t₁ (T - t₁) = u_p 0 := by
    rw [uMinusPer_of_le u_p (by linarith : (T - t₁) + t₁ ≤ T), sub_add_cancel, hu.2.2.2.2.2.2.2]
  have hv' : v ∈ Icc (uMinusPer u_p T t₁ (T - t₁)) (uMinusPer u_p T t₁ 0) := by
    simpa only [h0, hT] using hv
  exact eq_downParam_of_spec hf₁ hf₂ hLip hμ₁ hμ₂ (locallyACOnNonneg_uMinusPer hu)
    (sub_nonneg.mpr hu.2.2.1.le) ((antitoneOn_Ici_uMinusPer hu).mono Icc_subset_Ici_self)
    hspec hv' ζ

end PeriodicInputSplitting

section PoincareSequences

/-- Discrete Poincaré valley sequence `(γ_n)_{n ∈ ℕ}` (``):
`γ_0 = γ₀` and `γ_{n+1} = \mathcal{Y}_{u_{p-}}(u_p(0), ζ_n)`. -/
noncomputable def gammaSeq (f₁ f₂ : ℝ → ℝ → ℝ) (u_p : ℝ → ℝ) (T t₁ γ₀ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | n + 1 =>
    downParam f₁ f₂ (uMinusPer u_p T t₁) (u_p 0)
      (upParam f₁ f₂ (uPlusPer u_p t₁) (u_p t₁) (gammaSeq f₁ f₂ u_p T t₁ γ₀ n))

/-- Discrete Poincaré peak sequence `(ζ_n)_{n ∈ ℕ}` (``):
`ζ_n = \mathcal{Y}_{u_{p+}}(u_p(t₁), γ_n)`. -/
noncomputable def zetaSeq (f₁ f₂ : ℝ → ℝ → ℝ) (u_p : ℝ → ℝ) (T t₁ γ₀ : ℝ) (n : ℕ) : ℝ :=
  upParam f₁ f₂ (uPlusPer u_p t₁) (u_p t₁) (gammaSeq f₁ f₂ u_p T t₁ γ₀ n)

/-- One-period Poincaré return map
`P(γ) = \mathcal{Y}_{u_{p-}}(u_p(0), \mathcal{Y}_{u_{p+}}(u_p(t₁), γ))`. -/
noncomputable def returnMap (f₁ f₂ : ℝ → ℝ → ℝ) (u_p : ℝ → ℝ) (T t₁ γ : ℝ) : ℝ :=
  downParam f₁ f₂ (uMinusPer u_p T t₁) (u_p 0)
    (upParam f₁ f₂ (uPlusPer u_p t₁) (u_p t₁) γ)

/-- Definitional unfolding of `returnMap`. -/
theorem returnMap_def (f₁ f₂ : ℝ → ℝ → ℝ) (u_p : ℝ → ℝ) (T t₁ : ℝ) :
    returnMap f₁ f₂ u_p T t₁ = fun γ ↦
      downParam f₁ f₂ (uMinusPer u_p T t₁) (u_p 0)
        (upParam f₁ f₂ (uPlusPer u_p t₁) (u_p t₁) γ) := rfl

@[simp, grind =]
theorem returnMap_apply (f₁ f₂ : ℝ → ℝ → ℝ) (u_p : ℝ → ℝ) (T t₁ γ : ℝ) :
    returnMap f₁ f₂ u_p T t₁ γ =
      downParam f₁ f₂ (uMinusPer u_p T t₁) (u_p 0)
        (upParam f₁ f₂ (uPlusPer u_p t₁) (u_p t₁) γ) := rfl

@[simp, grind =]
theorem gammaSeq_zero (f₁ f₂ : ℝ → ℝ → ℝ) (u_p : ℝ → ℝ) (T t₁ γ₀ : ℝ) :
    gammaSeq f₁ f₂ u_p T t₁ γ₀ 0 = γ₀ := rfl

@[simp, grind =]
theorem zetaSeq_eq (f₁ f₂ : ℝ → ℝ → ℝ) (u_p : ℝ → ℝ) (T t₁ γ₀ : ℝ) (n : ℕ) :
    zetaSeq f₁ f₂ u_p T t₁ γ₀ n =
      upParam f₁ f₂ (uPlusPer u_p t₁) (u_p t₁) (gammaSeq f₁ f₂ u_p T t₁ γ₀ n) := rfl

@[simp, grind =]
theorem gammaSeq_succ (f₁ f₂ : ℝ → ℝ → ℝ) (u_p : ℝ → ℝ) (T t₁ γ₀ : ℝ) (n : ℕ) :
    gammaSeq f₁ f₂ u_p T t₁ γ₀ (n + 1) =
      downParam f₁ f₂ (uMinusPer u_p T t₁) (u_p 0) (zetaSeq f₁ f₂ u_p T t₁ γ₀ n) := rfl

theorem gammaSeq_succ_eq_returnMap (f₁ f₂ : ℝ → ℝ → ℝ) (u_p : ℝ → ℝ) (T t₁ γ₀ : ℝ) (n : ℕ) :
    gammaSeq f₁ f₂ u_p T t₁ γ₀ (n + 1) =
      returnMap f₁ f₂ u_p T t₁ (gammaSeq f₁ f₂ u_p T t₁ γ₀ n) := rfl

theorem gammaSeq_add_eq_iterate (f₁ f₂ : ℝ → ℝ → ℝ) (u_p : ℝ → ℝ) (T t₁ γ₀ : ℝ) (n k : ℕ) :
    gammaSeq f₁ f₂ u_p T t₁ γ₀ (n + k) =
      gammaSeq f₁ f₂ u_p T t₁ (gammaSeq f₁ f₂ u_p T t₁ γ₀ n) k := by
  induction k with
  | zero => simp only [add_zero, gammaSeq_zero]
  | succ k ih =>
    rw [← add_assoc, gammaSeq_succ_eq_returnMap, ih, ← gammaSeq_succ_eq_returnMap]

theorem zetaSeq_add_eq_iterate (f₁ f₂ : ℝ → ℝ → ℝ) (u_p : ℝ → ℝ) (T t₁ γ₀ : ℝ) (n k : ℕ) :
    zetaSeq f₁ f₂ u_p T t₁ γ₀ (n + k) =
      zetaSeq f₁ f₂ u_p T t₁ (gammaSeq f₁ f₂ u_p T t₁ γ₀ n) k := by
  simp only [zetaSeq_eq, gammaSeq_add_eq_iterate]

/-- Equality of `returnMap` with `poincareMap f₁ f₂ (u_p 0) (u_p t₁)` when `0 ≤ t₁ ≤ T`. -/
theorem returnMap_eq_poincareMap (f₁ f₂ : ℝ → ℝ → ℝ) {u_p : ℝ → ℝ} {T t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (γ : ℝ) :
    returnMap f₁ f₂ u_p T t₁ γ = poincareMap f₁ f₂ (u_p 0) (u_p t₁) γ := by
  rw [returnMap_apply, upParam_uPlusPer_eq f₁ f₂ ht₁, downParam_uMinusPer_eq f₁ f₂ ht₁T,
    poincareMap_def]

/-- Equality of `gammaSeq` with `poincareGamma f₁ f₂ (u_p 0) (u_p t₁)` when `0 ≤ t₁ ≤ T`. -/
theorem gammaSeq_eq_poincareGamma (f₁ f₂ : ℝ → ℝ → ℝ) {u_p : ℝ → ℝ} {T t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (γ₀ : ℝ) (n : ℕ) :
    gammaSeq f₁ f₂ u_p T t₁ γ₀ n = poincareGamma f₁ f₂ (u_p 0) (u_p t₁) γ₀ n := by
  induction n with
  | zero => simp only [gammaSeq_zero, poincareGamma_zero]
  | succ n ih =>
    rw [gammaSeq_succ_eq_returnMap, ih, returnMap_eq_poincareMap f₁ f₂ ht₁ ht₁T,
      ← poincareGamma_succ_eq_poincareMap]

/-- Equality of `zetaSeq` with `poincareZeta f₁ f₂ (u_p 0) (u_p t₁)` when `0 ≤ t₁ ≤ T`. -/
theorem zetaSeq_eq_poincareZeta (f₁ f₂ : ℝ → ℝ → ℝ) {u_p : ℝ → ℝ} {T t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (γ₀ : ℝ) (n : ℕ) :
    zetaSeq f₁ f₂ u_p T t₁ γ₀ n = poincareZeta f₁ f₂ (u_p 0) (u_p t₁) γ₀ n := by
  rw [zetaSeq_eq, gammaSeq_eq_poincareGamma f₁ f₂ ht₁ ht₁T, upParam_uPlusPer_eq f₁ f₂ ht₁,
    ← poincareZeta_eq]

/-- Recursive piecewise trajectory reconstruction of `outputMap f₁ f₂ u_p t y₀` across every
cycle `[n * T, t₁ + n * T)` and `[t₁ + n * T, (n + 1) * T)` (`main.tex` lines 434–439). -/
theorem outputMap_simplePeriodic_piecewise {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (hu : IsSimplePeriodicInput u_p T t₁) (y₀ : ℝ) (n : ℕ) :
    (∀ t ∈ Ico ((n : ℝ) * T) (t₁ + (n : ℝ) * T),
      outputMap f₁ f₂ u_p t y₀ =
        upParam f₁ f₂ (uPlusPer u_p t₁) (u_p t) (gammaSeq f₁ f₂ u_p T t₁ y₀ n)) ∧
    (∀ t ∈ Ico (t₁ + (n : ℝ) * T) ((↑(n + 1) : ℝ) * T),
      outputMap f₁ f₂ u_p t y₀ =
        downParam f₁ f₂ (uMinusPer u_p T t₁) (u_p t) (zetaSeq f₁ f₂ u_p T t₁ y₀ n)) := by
  have ht₁ : 0 ≤ t₁ := hu.2.1.le
  have ht₁T : t₁ ≤ T := hu.2.2.1.le
  set γₙ := gammaSeq f₁ f₂ u_p T t₁ y₀ n
  set ζₙ := zetaSeq f₁ f₂ u_p T t₁ y₀ n
  have hγ_eq : γₙ = poincareGamma f₁ f₂ (u_p 0) (u_p t₁) y₀ n :=
    gammaSeq_eq_poincareGamma f₁ f₂ ht₁ ht₁T y₀ n
  have hζ_eq : ζₙ = duhemUpBranch f₁ f₂ (u_p 0) γₙ (u_p t₁) := by
    rw [← upParam_uPlusPer_eq f₁ f₂ ht₁]; rfl
  have hcyc := (duhemOp_simplePeriodic_cycle hf₁ hf₂ hLip hμ₁ hμ₂ hu y₀ n).2.2
  have hone := duhemOp_onePeriod_of_simplePeriodic hf₁ hf₂ hLip hμ₁ hμ₂ hu γₙ
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · set s := t - (n : ℝ) * T
    have hs0 : 0 ≤ s := sub_nonneg.mpr ht.1
    have hst₁ : s ≤ t₁ := (sub_lt_iff_lt_add.mpr ht.2).le
    have hts : t = (n : ℝ) * T + s := by ring
    have hu_per : u_p t = u_p s := by
      have hsh := eqOn_Ici_rightShift_mul_of_simplePeriodic hu n hs0
      simpa only [rightShift_apply, show s + (n : ℝ) * T = t by ring] using hsh
    conv_lhs =>
      rw [outputMap_apply, hts, hcyc s hs0, ← hγ_eq, hone.1 s ⟨hs0, hst₁⟩, ← hu_per]
    rw [upParam_uPlusPer_eq f₁ f₂ ht₁]
  · set s := t - (n : ℝ) * T
    have hst₁ : t₁ ≤ s := le_sub_iff_add_le.mpr ht.1
    have hsT : s ≤ T := by
      have ht' : t < (n : ℝ) * T + T := by
        simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using ht.2
      linarith
    have hs0 : 0 ≤ s := ht₁.trans hst₁
    have hts : t = (n : ℝ) * T + s := by ring
    have hu_per : u_p t = u_p s := by
      have hsh := eqOn_Ici_rightShift_mul_of_simplePeriodic hu n hs0
      simpa only [rightShift_apply, show s + (n : ℝ) * T = t by ring] using hsh
    conv_lhs =>
      rw [outputMap_apply, hts, hcyc s hs0, ← hγ_eq, hone.2 s ⟨hst₁, hsT⟩, ← hζ_eq, ← hu_per]
    rw [downParam_uMinusPer_eq f₁ f₂ ht₁T]

end PoincareSequences

section SequenceProperties

/-- **Lemma 2 (``, increasing case)**: if `γ₀ ≤ γ₁`, then
`(γ_n)` and `(ζ_n)` are both nondecreasing. -/
theorem sequences_monotonic_inc {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 ≤ u_p t₁)
    {γ₀ : ℝ} (h01 : γ₀ ≤ gammaSeq f₁ f₂ u_p T t₁ γ₀ 1) :
    Monotone (gammaSeq f₁ f₂ u_p T t₁ γ₀) ∧ Monotone (zetaSeq f₁ f₂ u_p T t₁ γ₀) := by
  have h01' : γ₀ ≤ poincareGamma f₁ f₂ (u_p 0) (u_p t₁) γ₀ 1 := by
    rwa [← gammaSeq_eq_poincareGamma f₁ f₂ ht₁ ht₁T]
  have hmono := poincare_mono_of_le hf₁ hf₂ hLip hμ₁ hμ₂ hv h01'
  simp only [← gammaSeq_eq_poincareGamma f₁ f₂ ht₁ ht₁T,
    ← zetaSeq_eq_poincareZeta f₁ f₂ ht₁ ht₁T] at hmono
  exact ⟨monotone_nat_of_le_succ fun n ↦ (hmono n).1,
    monotone_nat_of_le_succ fun n ↦ (hmono n).2⟩

/-- **Lemma 2 (``, decreasing case)**: if `γ₁ ≤ γ₀`, then
`(γ_n)` and `(ζ_n)` are both nonincreasing. -/
theorem sequences_monotonic_dec {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 ≤ u_p t₁)
    {γ₀ : ℝ} (h10 : gammaSeq f₁ f₂ u_p T t₁ γ₀ 1 ≤ γ₀) :
    Antitone (gammaSeq f₁ f₂ u_p T t₁ γ₀) ∧ Antitone (zetaSeq f₁ f₂ u_p T t₁ γ₀) := by
  have h10' : poincareGamma f₁ f₂ (u_p 0) (u_p t₁) γ₀ 1 ≤ γ₀ := by
    rwa [← gammaSeq_eq_poincareGamma f₁ f₂ ht₁ ht₁T]
  have hanti := poincare_anti_of_le hf₁ hf₂ hLip hμ₁ hμ₂ hv h10'
  simp only [← gammaSeq_eq_poincareGamma f₁ f₂ ht₁ ht₁T,
    ← zetaSeq_eq_poincareZeta f₁ f₂ ht₁ ht₁T] at hanti
  exact ⟨antitone_nat_of_succ_le fun n ↦ (hanti n).1,
    antitone_nat_of_succ_le fun n ↦ (hanti n).2⟩

/-- **Lemma 2 (``)**: for any `γ₀ ∈ ℝ`, the sequences `(γ_n)`
and `(ζ_n)` are monotonic in the same direction (both nondecreasing or both
nonincreasing). -/
theorem sequences_monotonic {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 ≤ u_p t₁)
    (γ₀ : ℝ) :
    (Monotone (gammaSeq f₁ f₂ u_p T t₁ γ₀) ∧ Monotone (zetaSeq f₁ f₂ u_p T t₁ γ₀)) ∨
      (Antitone (gammaSeq f₁ f₂ u_p T t₁ γ₀) ∧ Antitone (zetaSeq f₁ f₂ u_p T t₁ γ₀)) := by
  rcases le_total γ₀ (gammaSeq f₁ f₂ u_p T t₁ γ₀ 1) with h01 | h10
  · exact Or.inl (sequences_monotonic_inc hf₁ hf₂ hLip hμ₁ hμ₂ ht₁ ht₁T hv h01)
  · exact Or.inr (sequences_monotonic_dec hf₁ hf₂ hLip hμ₁ hμ₂ ht₁ ht₁T hv h10)

/-- **Lemma 3 (``, Part a)**: if `γ_i = γ_{i+1}` for some
`i ∈ ℕ`, then `ζ_k = ζ_{k+1}` and `γ_{k+1} = γ_{k+2}` for all `k ≥ i`. -/
theorem sequences_constant_a (f₁ f₂ : ℝ → ℝ → ℝ) (u_p : ℝ → ℝ) (T t₁ γ₀ : ℝ)
    {i : ℕ} (heq : gammaSeq f₁ f₂ u_p T t₁ γ₀ i = gammaSeq f₁ f₂ u_p T t₁ γ₀ (i + 1)) :
    ∀ k ≥ i,
      zetaSeq f₁ f₂ u_p T t₁ γ₀ k = zetaSeq f₁ f₂ u_p T t₁ γ₀ (k + 1) ∧
      gammaSeq f₁ f₂ u_p T t₁ γ₀ (k + 1) = gammaSeq f₁ f₂ u_p T t₁ γ₀ (k + 2) := by
  have hγ : ∀ m : ℕ,
      gammaSeq f₁ f₂ u_p T t₁ γ₀ (i + m) = gammaSeq f₁ f₂ u_p T t₁ γ₀ (i + m + 1) := by
    intro m
    induction m with
    | zero => simpa only [add_zero] using heq
    | succ m ih =>
      have h1 : i + (m + 1) = (i + m) + 1 := by ring
      have h2 : i + (m + 1) + 1 = (i + m + 1) + 1 := by ring
      rw [h2, h1, gammaSeq_succ_eq_returnMap, ih, ← gammaSeq_succ_eq_returnMap]
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hkm := hγ m
  have hζ : zetaSeq f₁ f₂ u_p T t₁ γ₀ (i + m) = zetaSeq f₁ f₂ u_p T t₁ γ₀ (i + m + 1) := by
    simp only [zetaSeq_eq, hkm]
  refine ⟨hζ, ?_⟩
  rw [gammaSeq_succ, hζ, ← gammaSeq_succ]

/-- **Lemma 3 (``, Part b)**: if `ζ_j = ζ_{j+1}` for some
`j ∈ ℕ`, then `γ_{k+1} = γ_{k+2}` and `ζ_{k+1} = ζ_{k+2}` for all `k ≥ j`. -/
theorem sequences_constant_b (f₁ f₂ : ℝ → ℝ → ℝ) (u_p : ℝ → ℝ) (T t₁ γ₀ : ℝ)
    {j : ℕ} (heq : zetaSeq f₁ f₂ u_p T t₁ γ₀ j = zetaSeq f₁ f₂ u_p T t₁ γ₀ (j + 1)) :
    ∀ k ≥ j,
      gammaSeq f₁ f₂ u_p T t₁ γ₀ (k + 1) = gammaSeq f₁ f₂ u_p T t₁ γ₀ (k + 2) ∧
      zetaSeq f₁ f₂ u_p T t₁ γ₀ (k + 1) = zetaSeq f₁ f₂ u_p T t₁ γ₀ (k + 2) := by
  have hj : gammaSeq f₁ f₂ u_p T t₁ γ₀ (j + 1) = gammaSeq f₁ f₂ u_p T t₁ γ₀ (j + 2) := by
    rw [gammaSeq_succ, heq, ← gammaSeq_succ]
  have ha := sequences_constant_a f₁ f₂ u_p T t₁ γ₀ hj
  intro k hk
  have hζ : zetaSeq f₁ f₂ u_p T t₁ γ₀ (k + 1) = zetaSeq f₁ f₂ u_p T t₁ γ₀ (k + 2) :=
    (ha (k + 1) (Nat.add_le_add_right hk 1)).1
  rcases hk.eq_or_lt with rfl | hlt
  · exact ⟨hj, hζ⟩
  · exact ⟨(ha k hlt).2, hζ⟩

private lemma isBounded_range_of_eventually_eq {s : ℕ → ℝ} {N : ℕ}
    (hstab : ∀ k ≥ N, s k = s N) :
    Bornology.IsBounded (Set.range s) := by
  refine ((Finset.range (N + 1)).finite_toSet.image s).isBounded.subset ?_
  rintro y ⟨k, rfl⟩
  rcases lt_or_ge k (N + 1) with hk | hk
  · exact ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr hk), rfl⟩
  · exact ⟨N, Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_self N)),
      (hstab k (Nat.le_of_succ_le hk)).symm⟩

private lemma eq_of_sequences_constant_a {f₁ f₂ : ℝ → ℝ → ℝ} {u_p : ℝ → ℝ} {T t₁ γ₀ : ℝ}
    {i : ℕ} (heq : gammaSeq f₁ f₂ u_p T t₁ γ₀ i = gammaSeq f₁ f₂ u_p T t₁ γ₀ (i + 1)) :
    ∀ k ≥ i, gammaSeq f₁ f₂ u_p T t₁ γ₀ k = gammaSeq f₁ f₂ u_p T t₁ γ₀ i := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simp only [add_zero]
  | succ m ih =>
    rw [← add_assoc, gammaSeq_succ_eq_returnMap, ih (Nat.le_add_right i m),
      ← gammaSeq_succ_eq_returnMap, ← heq]

private lemma isBounded_range_iff_gamma_zeta {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 ≤ u_p t₁)
    (γ₀ : ℝ) :
    Bornology.IsBounded (Set.range (zetaSeq f₁ f₂ u_p T t₁ γ₀)) ↔
      Bornology.IsBounded (Set.range (gammaSeq f₁ f₂ u_p T t₁ γ₀)) := by
  set γ := gammaSeq f₁ f₂ u_p T t₁ γ₀
  set ζ := zetaSeq f₁ f₂ u_p T t₁ γ₀
  constructor
  · intro hbdd
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)] at hbdd
    obtain ⟨R, hR⟩ := hbdd
    have hR_bd : ∀ n : ℕ, ζ n ∈ Icc (-R) R := fun n ↦ by
      have hn : ζ n ∈ Metric.closedBall (0 : ℝ) R := hR ⟨n, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hn
      exact abs_le.mp hn
    set a := duhemDownBranch f₁ f₂ (u_p t₁) (-R) (u_p 0)
    set b := duhemDownBranch f₁ f₂ (u_p t₁) R (u_p 0)
    refine (Metric.isBounded_Icc (min (γ 0) a) (max (γ 0) b)).subset ?_
    rintro y ⟨n, rfl⟩
    cases n with
    | zero => exact ⟨min_le_left _ _, le_max_left _ _⟩
    | succ n =>
      have hsucc : γ (n + 1) = duhemDownBranch f₁ f₂ (u_p t₁) (ζ n) (u_p 0) := by
        change gammaSeq f₁ f₂ u_p T t₁ γ₀ (n + 1) = _
        rw [gammaSeq_succ, downParam_uMinusPer_eq f₁ f₂ ht₁T]
      rw [hsucc]
      exact ⟨(min_le_right _ _).trans
        (duhemDownBranch_mono_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv (hR_bd n).1),
        (duhemDownBranch_mono_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv (hR_bd n).2).trans
        (le_max_right _ _)⟩
  · intro hbdd
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)] at hbdd
    obtain ⟨R, hR⟩ := hbdd
    have hR_bd : ∀ n : ℕ, γ n ∈ Icc (-R) R := fun n ↦ by
      have hn : γ n ∈ Metric.closedBall (0 : ℝ) R := hR ⟨n, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hn
      exact abs_le.mp hn
    set a := duhemUpBranch f₁ f₂ (u_p 0) (-R) (u_p t₁)
    set b := duhemUpBranch f₁ f₂ (u_p 0) R (u_p t₁)
    refine (Metric.isBounded_Icc a b).subset ?_
    rintro y ⟨n, rfl⟩
    have hζ : ζ n = duhemUpBranch f₁ f₂ (u_p 0) (γ n) (u_p t₁) := by
      change zetaSeq f₁ f₂ u_p T t₁ γ₀ n = _
      rw [zetaSeq_eq, upParam_uPlusPer_eq f₁ f₂ ht₁]
    rw [hζ]
    exact ⟨duhemUpBranch_mono_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv (hR_bd n).1,
      duhemUpBranch_mono_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv (hR_bd n).2⟩

/-- **Lemma 4 (``)**: `(ζ_n)` is unbounded if and only if
`(γ_n)` is unbounded; moreover, when they are unbounded, they are strictly monotonic in the
same direction (both strictly increasing or both strictly decreasing). -/
theorem sequences_unbounded {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 ≤ u_p t₁)
    (γ₀ : ℝ) :
    (¬ Bornology.IsBounded (Set.range (zetaSeq f₁ f₂ u_p T t₁ γ₀)) ↔
      ¬ Bornology.IsBounded (Set.range (gammaSeq f₁ f₂ u_p T t₁ γ₀))) ∧
    (¬ Bornology.IsBounded (Set.range (gammaSeq f₁ f₂ u_p T t₁ γ₀)) →
      (StrictMono (gammaSeq f₁ f₂ u_p T t₁ γ₀) ∧ StrictMono (zetaSeq f₁ f₂ u_p T t₁ γ₀)) ∨
      (StrictAnti (gammaSeq f₁ f₂ u_p T t₁ γ₀) ∧ StrictAnti (zetaSeq f₁ f₂ u_p T t₁ γ₀))) := by
  set γ := gammaSeq f₁ f₂ u_p T t₁ γ₀
  set ζ := zetaSeq f₁ f₂ u_p T t₁ γ₀
  have hiff : ¬ Bornology.IsBounded (Set.range ζ) ↔ ¬ Bornology.IsBounded (Set.range γ) :=
    not_congr (isBounded_range_iff_gamma_zeta hf₁ hf₂ hLip hμ₁ hμ₂ ht₁ ht₁T hv γ₀)
  refine ⟨hiff, fun hunbdd ↦ ?_⟩
  have hno_γ : ∀ i : ℕ, γ i ≠ γ (i + 1) := by
    intro i heq
    exact hunbdd (isBounded_range_of_eventually_eq (eq_of_sequences_constant_a heq))
  have hno_ζ : ∀ j : ℕ, ζ j ≠ ζ (j + 1) := by
    intro j heq
    have hb := (sequences_constant_b f₁ f₂ u_p T t₁ γ₀ heq) j le_rfl
    exact hno_γ (j + 1) hb.1
  rcases sequences_monotonic hf₁ hf₂ hLip hμ₁ hμ₂ ht₁ ht₁T hv γ₀ with
    ⟨hγ_mono, hζ_mono⟩ | ⟨hγ_anti, hζ_anti⟩
  · exact Or.inl ⟨strictMono_nat_of_lt_succ fun i ↦ (hγ_mono (Nat.le_succ i)).lt_of_ne (hno_γ i),
      strictMono_nat_of_lt_succ fun j ↦ (hζ_mono (Nat.le_succ j)).lt_of_ne (hno_ζ j)⟩
  · exact Or.inr ⟨strictAnti_nat_of_succ_lt fun i ↦ (hγ_anti (Nat.le_succ i)).lt_of_ne' (hno_γ i),
      strictAnti_nat_of_succ_lt fun j ↦ (hζ_anti (Nat.le_succ j)).lt_of_ne' (hno_ζ j)⟩

/-- Integral representation for the Poincaré return increment `returnMap γ - γ` on
`[u_p 0, u_p t₁]`. -/
theorem returnMap_sub_eq_integral {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 ≤ u_p t₁)
    (γ : ℝ) :
    returnMap f₁ f₂ u_p T t₁ γ - γ =
      ∫ v in (u_p 0)..(u_p t₁),
        (f₁ v (upParam f₁ f₂ (uPlusPer u_p t₁) v γ) -
          f₂ v (downParam f₁ f₂ (uMinusPer u_p T t₁) v
            (upParam f₁ f₂ (uPlusPer u_p t₁) (u_p t₁) γ))) := by
  rw [returnMap_eq_poincareMap f₁ f₂ ht₁ ht₁T,
    poincareMap_sub_eq_integral hf₁ hf₂ hLip hμ₁ hμ₂ hv γ]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  rw [upParam_uPlusPer_eq f₁ f₂ ht₁ v γ, upParam_uPlusPer_eq f₁ f₂ ht₁ (u_p t₁) γ,
    downParam_uMinusPer_eq f₁ f₂ ht₁T v _]

/-- Cycle integral increment identity (``):
`γ_{i+1} - γ_i = ∫ v in (u_p 0)..(u_p t₁), (f₁ v (\mathcal{Y}_{u_{p+}} v γ_i) -
f₂ v (\mathcal{Y}_{u_{p-}} v ζ_i))`. -/
theorem gammaSeq_sub_eq_integral {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 ≤ u_p t₁)
    (γ₀ : ℝ) (i : ℕ) :
    gammaSeq f₁ f₂ u_p T t₁ γ₀ (i + 1) - gammaSeq f₁ f₂ u_p T t₁ γ₀ i =
      ∫ v in (u_p 0)..(u_p t₁),
        (f₁ v (upParam f₁ f₂ (uPlusPer u_p t₁) v (gammaSeq f₁ f₂ u_p T t₁ γ₀ i)) -
          f₂ v (downParam f₁ f₂ (uMinusPer u_p T t₁) v (zetaSeq f₁ f₂ u_p T t₁ γ₀ i))) :=
  returnMap_sub_eq_integral hf₁ hf₂ hLip hμ₁ hμ₂ ht₁ ht₁T hv (gammaSeq f₁ f₂ u_p T t₁ γ₀ i)

/-- Anhysteresis decomposition of the cycle increment (``). -/
theorem gammaSeq_sub_eq_integral_anhysteresis {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    {α : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hα : IsAnhysteresisFunction f₁ f₂ α)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 ≤ u_p t₁)
    (γ₀ : ℝ) (i : ℕ) :
    gammaSeq f₁ f₂ u_p T t₁ γ₀ (i + 1) - gammaSeq f₁ f₂ u_p T t₁ γ₀ i =
      (∫ v in (u_p 0)..(u_p t₁),
        (f₁ v (upParam f₁ f₂ (uPlusPer u_p t₁) v (gammaSeq f₁ f₂ u_p T t₁ γ₀ i)) -
          f₁ v (α v))) -
      (∫ v in (u_p 0)..(u_p t₁),
        (f₂ v (downParam f₁ f₂ (uMinusPer u_p T t₁) v (zetaSeq f₁ f₂ u_p T t₁ γ₀ i)) -
          f₂ v (α v))) := by
  have hc1 : ContinuousOn (fun v ↦
      f₁ v (upParam f₁ f₂ (uPlusPer u_p t₁) v (gammaSeq f₁ f₂ u_p T t₁ γ₀ i)) - f₁ v (α v))
      (Icc (u_p 0) (u_p t₁)) := by
    have hup : ContinuousOn
        (fun v ↦ upParam f₁ f₂ (uPlusPer u_p t₁) v (gammaSeq f₁ f₂ u_p T t₁ γ₀ i))
        (Icc (u_p 0) (u_p t₁)) := by
      refine (continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ (u_p 0)
        (gammaSeq f₁ f₂ u_p T t₁ γ₀ i)).mono Icc_subset_Ici_self |>.congr fun v _ ↦ ?_
      exact @upParam_uPlusPer_eq f₁ f₂ u_p t₁ ht₁ v (gammaSeq f₁ f₂ u_p T t₁ γ₀ i)
    exact (hf₁.comp_continuousOn (continuousOn_id.prodMk hup)).sub
      (hf₁.comp_continuousOn (continuousOn_id.prodMk hα.1.continuousOn))
  have hc2 : ContinuousOn (fun v ↦
      f₂ v (downParam f₁ f₂ (uMinusPer u_p T t₁) v (zetaSeq f₁ f₂ u_p T t₁ γ₀ i)) - f₂ v (α v))
      (Icc (u_p 0) (u_p t₁)) := by
    have hdown : ContinuousOn
        (fun v ↦ downParam f₁ f₂ (uMinusPer u_p T t₁) v (zetaSeq f₁ f₂ u_p T t₁ γ₀ i))
        (Icc (u_p 0) (u_p t₁)) := by
      refine (continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ (u_p t₁)
        (zetaSeq f₁ f₂ u_p T t₁ γ₀ i)).mono Icc_subset_Iic_self |>.congr fun v _ ↦ ?_
      exact @downParam_uMinusPer_eq f₁ f₂ u_p T t₁ ht₁T v (zetaSeq f₁ f₂ u_p T t₁ γ₀ i)
    exact (hf₂.comp_continuousOn (continuousOn_id.prodMk hdown)).sub
      (hf₂.comp_continuousOn (continuousOn_id.prodMk hα.1.continuousOn))
  rw [gammaSeq_sub_eq_integral hf₁ hf₂ hLip hμ₁ hμ₂ ht₁ ht₁T hv γ₀ i,
    ← intervalIntegral.integral_sub (hc1.intervalIntegrable_of_Icc hv)
      (hc2.intervalIntegrable_of_Icc hv)]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  rw [hα.2 v]
  ring

end SequenceProperties

section BabuskaAccommodation

private noncomputable def tentWave (x : ℝ) : ℝ :=
  |1 - 2 * Int.fract x|

private lemma tentWave_add_one (x : ℝ) : tentWave (x + 1) = tentWave x := by
  simp only [tentWave, Int.fract_add_one]

private lemma tentWave_add_int (x : ℝ) (n : ℤ) : tentWave (x + n) = tentWave x := by
  simp only [tentWave, Int.fract_add_intCast]

private lemma tentWave_nonneg (x : ℝ) : 0 ≤ tentWave x :=
  abs_nonneg _

private lemma tentWave_le_one (x : ℝ) : tentWave x ≤ 1 := by
  rw [tentWave, abs_le]
  constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]

private lemma tentWave_of_mem_first {x : ℝ} (hx : x ∈ Icc 0 (1 / 2)) :
    tentWave x = 1 - 2 * x := by
  rw [tentWave]
  rcases hx.2.eq_or_lt with rfl | hlt
  · have hf : Int.fract (1 / 2 : ℝ) = 1 / 2 := Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
    rw [hf]; norm_num
  · have hf : Int.fract x = x := Int.fract_eq_self.mpr ⟨hx.1, by linarith⟩
    rw [hf, abs_of_nonneg (by linarith)]

private lemma tentWave_of_mem_second {x : ℝ} (hx : x ∈ Icc (1 / 2) 1) :
    tentWave x = 2 * x - 1 := by
  rw [tentWave]
  rcases hx.2.eq_or_lt with rfl | hlt
  · rw [Int.fract_one]; norm_num
  · have hf : Int.fract x = x := Int.fract_eq_self.mpr ⟨by linarith [hx.1], hlt⟩
    rw [hf, abs_of_nonpos (by linarith [hx.1])]; ring

private lemma abs_tentWave_sub_le_on_Icc {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |tentWave x - tentWave y| ≤ 2 * |x - y| := by
  rcases le_total x (1 / 2) with hx1 | hx2 <;> rcases le_total y (1 / 2) with hy1 | hy2
  · rw [tentWave_of_mem_first ⟨hx.1, hx1⟩, tentWave_of_mem_first ⟨hy.1, hy1⟩, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]
  · rw [tentWave_of_mem_first ⟨hx.1, hx1⟩, tentWave_of_mem_second ⟨hy2, hy.2⟩, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]
  · rw [tentWave_of_mem_second ⟨hx2, hx.2⟩, tentWave_of_mem_first ⟨hy.1, hy1⟩, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]
  · rw [tentWave_of_mem_second ⟨hx2, hx.2⟩, tentWave_of_mem_second ⟨hy2, hy.2⟩, abs_le]
    constructor <;> linarith [le_abs_self (x - y), neg_abs_le (x - y)]

private lemma abs_tentWave_sub_le (x y : ℝ) :
    |tentWave x - tentWave y| ≤ 2 * |x - y| := by
  wlog hxy : x ≤ y with hsym
  · rw [abs_sub_comm (tentWave x), abs_sub_comm x y]
    exact hsym y x (le_of_not_ge hxy)
  rcases le_total 1 (y - x) with hge | hlt
  · have h1 : |tentWave x - tentWave y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [tentWave_nonneg x, tentWave_le_one x,
        tentWave_nonneg y, tentWave_le_one y]
    rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith
  · set n : ℤ := ⌊x⌋
    set a : ℝ := x - n
    set b : ℝ := y - n
    have ha0 : 0 ≤ a := sub_nonneg.mpr (Int.floor_le x)
    have ha1 : a < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
    have hab : a ≤ b := sub_le_sub_right hxy n
    have hb2 : b - 1 < 1 := by linarith
    have hx_eq : tentWave x = tentWave a := by
      rw [← tentWave_add_int a n, show a + n = x by simp only [a, sub_add_cancel]]
    have hy_eq : tentWave y = tentWave b := by
      rw [← tentWave_add_int b n, show b + n = y by simp only [b, sub_add_cancel]]
    rw [hx_eq, hy_eq, show x - y = a - b by simp only [a, b]; ring]
    rcases le_total b 1 with hb1 | hb1
    · exact abs_tentWave_sub_le_on_Icc ⟨ha0, ha1.le⟩ ⟨ha0.trans hab, hb1⟩
    · have hy1 : tentWave b = tentWave (b - 1) := by
        rw [← tentWave_add_one (b - 1), sub_add_cancel]
      have h01 : tentWave 1 = tentWave 0 := by
        simpa only [zero_add] using tentWave_add_one 0
      rw [hy1]
      have htri : |tentWave a - tentWave (b - 1)| ≤
          |tentWave a - tentWave 1| + |tentWave 0 - tentWave (b - 1)| := by
        rw [← h01]; exact abs_sub_le _ _ _
      have hL1 := abs_tentWave_sub_le_on_Icc ⟨ha0, ha1.le⟩ ⟨zero_le_one, le_rfl⟩
      have hL2 := abs_tentWave_sub_le_on_Icc ⟨le_rfl, zero_le_one⟩
        ⟨sub_nonneg.mpr hb1, hb2.le⟩
      rw [abs_of_nonpos (sub_nonpos.mpr ha1.le)] at hL1
      rw [abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mpr hb1))] at hL2
      rw [abs_of_nonpos (sub_nonpos.mpr hab)]
      linarith

private noncomputable def tentInput (v_min v_max t : ℝ) : ℝ :=
  v_min + (v_max - v_min) * (1 - tentWave (t / 2))

private lemma tentInput_isSimplePeriodicInput {v_min v_max : ℝ} (hv : v_min < v_max) :
    IsSimplePeriodicInput (tentInput v_min v_max) 2 1 ∧
      tentInput v_min v_max 0 = v_min ∧ tentInput v_min v_max 1 = v_max := by
  have hdiff : 0 ≤ v_max - v_min := sub_nonneg.mpr hv.le
  have hLip : LipschitzWith ⟨v_max - v_min, hdiff⟩ (tentInput v_min v_max) := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    simp only [Real.dist_eq, tentInput]
    have heq : (v_min + (v_max - v_min) * (1 - tentWave (s / 2))) -
        (v_min + (v_max - v_min) * (1 - tentWave (t / 2))) =
        (v_max - v_min) * (tentWave (t / 2) - tentWave (s / 2)) := by ring
    rw [heq, abs_mul, abs_of_nonneg hdiff]
    have hw := abs_tentWave_sub_le (t / 2) (s / 2)
    have hdiv : 2 * |t / 2 - s / 2| = |s - t| := by
      rw [show t / 2 - s / 2 = -(s - t) / 2 by ring, abs_div, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [hdiv] at hw
    exact mul_le_mul_of_nonneg_left hw hdiff
  have hac : LocallyACOnNonneg (tentInput v_min v_max) :=
    fun _ _ _ _ ↦ hLip.lipschitzOnWith.absolutelyContinuousOnInterval
  have hper : ∀ t : ℝ, 0 ≤ t → tentInput v_min v_max (t + 2) = tentInput v_min v_max t := by
    intro t _
    simp only [tentInput, show (t + 2) / 2 = t / 2 + 1 by ring, tentWave_add_one]
  have hmono : MonotoneOn (tentInput v_min v_max) (Icc 0 1) := by
    intro s hs t ht hst
    have hs' : tentWave (s / 2) = 1 - s :=
      (tentWave_of_mem_first ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans (by ring)
    have ht' : tentWave (t / 2) = 1 - t :=
      (tentWave_of_mem_first ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans (by ring)
    simp only [tentInput, hs', ht']
    nlinarith
  have hanti : AntitoneOn (tentInput v_min v_max) (Icc 1 2) := by
    intro s hs t ht hst
    have hs' : tentWave (s / 2) = s - 1 :=
      (tentWave_of_mem_second ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans (by ring)
    have ht' : tentWave (t / 2) = t - 1 :=
      (tentWave_of_mem_second ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans (by ring)
    simp only [tentInput, hs', ht']
    nlinarith
  have h0 : tentInput v_min v_max 0 = v_min := by
    have hw0 : tentWave (0 / 2) = 1 := by
      rw [zero_div]
      exact (tentWave_of_mem_first ⟨le_rfl, by norm_num⟩).trans (by norm_num)
    simp only [tentInput, hw0, sub_self, mul_zero, add_zero]
  have h1 : tentInput v_min v_max 1 = v_max := by
    have hw1 : tentWave (1 / 2) = 0 :=
      (tentWave_of_mem_first ⟨by norm_num, le_rfl⟩).trans (by norm_num)
    simp only [tentInput, hw1, sub_zero, mul_one, add_sub_cancel]
  have h2 : tentInput v_min v_max 2 = tentInput v_min v_max 0 := by
    simpa only [zero_add] using hper 0 le_rfl
  exact ⟨⟨hac, zero_lt_one, one_lt_two, hper, hmono, hanti, by linarith, h2⟩, h0, h1⟩

/-- **Proposition 1 (``)**: under Babuška monotonicity
(`IsBabuskaMonotone`) and the existence of an anhysteresis curve (`IsAnhysteresisFunction`),
for every `γ₀ ∈ ℝ`, both sequences `(γ_n)` and `(ζ_n)` converge to a fixed-point pair
`(γ_*, ζ_*)`. -/
theorem sequences_bounded_convergent {f₁ f₂ : ℝ → ℝ → ℝ} {α : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) (hα : IsAnhysteresisFunction f₁ f₂ α)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 ≤ u_p t₁)
    (γ₀ : ℝ) :
    ∃ γ_star ζ_star : ℝ,
      Tendsto (gammaSeq f₁ f₂ u_p T t₁ γ₀) atTop (𝓝 γ_star) ∧
      Tendsto (zetaSeq f₁ f₂ u_p T t₁ γ₀) atTop (𝓝 ζ_star) ∧
      upParam f₁ f₂ (uPlusPer u_p t₁) (u_p t₁) γ_star = ζ_star ∧
      downParam f₁ f₂ (uMinusPer u_p T t₁) (u_p 0) ζ_star = γ_star := by
  rcases hv.eq_or_lt with heq | hlt
  · have hfix_up : ∀ γ : ℝ, upParam f₁ f₂ (uPlusPer u_p t₁) (u_p t₁) γ = γ := fun γ ↦ by
      rw [upParam_uPlusPer_eq f₁ f₂ ht₁, ← heq, duhemUpBranch_self]
    have hfix_down : ∀ ζ : ℝ, downParam f₁ f₂ (uMinusPer u_p T t₁) (u_p 0) ζ = ζ := fun ζ ↦ by
      rw [downParam_uMinusPer_eq f₁ f₂ ht₁T, heq, duhemDownBranch_self]
    have hconst_γ : ∀ n : ℕ, gammaSeq f₁ f₂ u_p T t₁ γ₀ n = γ₀ := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [gammaSeq_succ, zetaSeq_eq, hfix_up, hfix_down, ih]
    have hconst_ζ : ∀ n : ℕ, zetaSeq f₁ f₂ u_p T t₁ γ₀ n = γ₀ := fun n ↦ by
      rw [zetaSeq_eq, hfix_up, hconst_γ n]
    refine ⟨γ₀, γ₀, ?_, ?_, hfix_up γ₀, hfix_down γ₀⟩
    · simpa only [funext hconst_γ] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ γ₀) atTop _)
    · simpa only [funext hconst_ζ] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ γ₀) atTop _)
  · obtain ⟨hu_per, hu0, hu1⟩ := tentInput_isSimplePeriodicInput hlt
    obtain ⟨γ_star, htend_γ, htend_ζ, hfix, _, _⟩ :=
      duhem_accommodation hf₁ hf₂ hBab hα hu_per γ₀
    rw [hu0, hu1] at htend_γ htend_ζ hfix
    have htend_γ' : Tendsto (gammaSeq f₁ f₂ u_p T t₁ γ₀) atTop (𝓝 γ_star) :=
      htend_γ.congr' (Filter.Eventually.of_forall fun n ↦
        (gammaSeq_eq_poincareGamma f₁ f₂ ht₁ ht₁T γ₀ n).symm)
    have htend_ζ' : Tendsto (zetaSeq f₁ f₂ u_p T t₁ γ₀) atTop
        (𝓝 (duhemUpBranch f₁ f₂ (u_p 0) γ_star (u_p t₁))) :=
      htend_ζ.congr' (Filter.Eventually.of_forall fun n ↦
        (zetaSeq_eq_poincareZeta f₁ f₂ ht₁ ht₁T γ₀ n).symm)
    set ζ_star := upParam f₁ f₂ (uPlusPer u_p t₁) (u_p t₁) γ_star
    have hζ_eq : duhemUpBranch f₁ f₂ (u_p 0) γ_star (u_p t₁) = ζ_star :=
      (upParam_uPlusPer_eq f₁ f₂ ht₁ (u_p t₁) γ_star).symm
    have hdown_eq : downParam f₁ f₂ (uMinusPer u_p T t₁) (u_p 0) ζ_star = γ_star := by
      rw [downParam_uMinusPer_eq f₁ f₂ ht₁T, ← hζ_eq, ← poincareMap_def, hfix]
    exact ⟨γ_star, ζ_star, htend_γ', hζ_eq ▸ htend_ζ', rfl, hdown_eq⟩

/-- Continuous-time Babuška accommodation attractor for an arbitrary `IsSimplePeriodicInput`
`u_p`: convergence of `(γ_n)` and `(ζ_n)` to a closed-orbit pair `(γ_*, ζ_*)`, exact
`T`-periodicity of `outputMap f₁ f₂ u_p · γ_*` on `[0, ∞)`, and uniform convergence of
`t ↦ outputMap f₁ f₂ u_p (t + n * T) γ₀` to `t ↦ outputMap f₁ f₂ u_p t γ_*` on `[0, T]`. -/
theorem accommodation_periodic_attractor {f₁ f₂ : ℝ → ℝ → ℝ} {α : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hBab : IsBabuskaMonotone f₁ f₂) (hα : IsAnhysteresisFunction f₁ f₂ α)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (hu : IsSimplePeriodicInput u_p T t₁) (γ₀ : ℝ) :
    ∃ γ_star ζ_star : ℝ,
      Tendsto (gammaSeq f₁ f₂ u_p T t₁ γ₀) atTop (𝓝 γ_star) ∧
      Tendsto (zetaSeq f₁ f₂ u_p T t₁ γ₀) atTop (𝓝 ζ_star) ∧
      upParam f₁ f₂ (uPlusPer u_p t₁) (u_p t₁) γ_star = ζ_star ∧
      downParam f₁ f₂ (uMinusPer u_p T t₁) (u_p 0) ζ_star = γ_star ∧
      (∀ t : ℝ, 0 ≤ t →
        outputMap f₁ f₂ u_p (t + T) γ_star = outputMap f₁ f₂ u_p t γ_star) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
        |outputMap f₁ f₂ u_p (t + (n : ℝ) * T) γ₀ - outputMap f₁ f₂ u_p t γ_star| ≤ ε := by
  have ht₁ : 0 ≤ t₁ := hu.2.1.le
  have ht₁T : t₁ ≤ T := hu.2.2.1.le
  obtain ⟨γ_star, htend_γ, htend_ζ, hfix, hper, hunif⟩ :=
    duhem_accommodation hf₁ hf₂ hBab hα hu γ₀
  have htend_γ' : Tendsto (gammaSeq f₁ f₂ u_p T t₁ γ₀) atTop (𝓝 γ_star) :=
    htend_γ.congr' (Filter.Eventually.of_forall fun n ↦
      (gammaSeq_eq_poincareGamma f₁ f₂ ht₁ ht₁T γ₀ n).symm)
  have htend_ζ' : Tendsto (zetaSeq f₁ f₂ u_p T t₁ γ₀) atTop
      (𝓝 (duhemUpBranch f₁ f₂ (u_p 0) γ_star (u_p t₁))) :=
    htend_ζ.congr' (Filter.Eventually.of_forall fun n ↦
      (zetaSeq_eq_poincareZeta f₁ f₂ ht₁ ht₁T γ₀ n).symm)
  set ζ_star := upParam f₁ f₂ (uPlusPer u_p t₁) (u_p t₁) γ_star
  have hζ_eq : duhemUpBranch f₁ f₂ (u_p 0) γ_star (u_p t₁) = ζ_star :=
    (upParam_uPlusPer_eq f₁ f₂ ht₁ (u_p t₁) γ_star).symm
  have hdown_eq : downParam f₁ f₂ (uMinusPer u_p T t₁) (u_p 0) ζ_star = γ_star := by
    rw [downParam_uMinusPer_eq f₁ f₂ ht₁T, ← hζ_eq, ← poincareMap_def, hfix]
  exact ⟨γ_star, ζ_star, htend_γ', hζ_eq ▸ htend_ζ', rfl, hdown_eq, hper, hunif⟩

/-- Uniqueness of fixed points of `returnMap` under strict Babuška monotonicity
(`IsBabuskaStrictMonotone`), proved without backward one-sided Lipschitz regularity by
combining `duhemDownBranch_lt_of_end_lt` and `duhemUpBranch_mono_initial`. -/
theorem returnMap_fixedPoint_unique_of_strictMono {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hStrict : IsBabuskaStrictMonotone f₁ f₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 < u_p t₁)
    {γ₁ γ₂ : ℝ}
    (hfix₁ : returnMap f₁ f₂ u_p T t₁ γ₁ = γ₁)
    (hfix₂ : returnMap f₁ f₂ u_p T t₁ γ₂ = γ₂) :
    γ₁ = γ₂ := by
  by_contra! hne
  wlog hlt : γ₁ < γ₂ with hsym
  · exact hsym hf₁ hf₂ hStrict ht₁ ht₁T hv hfix₂ hfix₁ hne.symm
      (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hLip := hStrict.isBabuskaMonotone.isDuhemOneSidedLipschitz
  set v_min := u_p 0
  set v_max := u_p t₁
  set ζ₁ := duhemUpBranch f₁ f₂ v_min γ₁ v_max
  set ζ₂ := duhemUpBranch f₁ f₂ v_min γ₂ v_max
  have hup_le : ∀ v ∈ Icc v_min v_max,
      duhemUpBranch f₁ f₂ v_min γ₁ v ≤ duhemUpBranch f₁ f₂ v_min γ₂ v := fun v hv_mem ↦
    duhemUpBranch_mono_initial hf₁ hf₂ hLip continuous_const continuous_const hv_mem.1 hlt.le
  have hdown_end_lt :
      duhemDownBranch f₁ f₂ v_max ζ₁ v_min < duhemDownBranch f₁ f₂ v_max ζ₂ v_min := by
    have h1 : duhemDownBranch f₁ f₂ v_max ζ₁ v_min = γ₁ := by
      simpa only [returnMap_eq_poincareMap f₁ f₂ ht₁ ht₁T, poincareMap_def] using hfix₁
    have h2 : duhemDownBranch f₁ f₂ v_max ζ₂ v_min = γ₂ := by
      simpa only [returnMap_eq_poincareMap f₁ f₂ ht₁ ht₁T, poincareMap_def] using hfix₂
    rwa [h1, h2]
  have hdown_lt : ∀ v ∈ Icc v_min v_max,
      duhemDownBranch f₁ f₂ v_max ζ₁ v < duhemDownBranch f₁ f₂ v_max ζ₂ v :=
    duhemDownBranch_lt_of_end_lt hf₁ hf₂ hLip continuous_const continuous_const hv.le
      hdown_end_lt
  let h : ℝ → ℝ := fun v ↦
    (f₁ v (duhemUpBranch f₁ f₂ v_min γ₁ v) - f₁ v (duhemUpBranch f₁ f₂ v_min γ₂ v)) +
      (f₂ v (duhemDownBranch f₁ f₂ v_max ζ₂ v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζ₁ v))
  have hc_h : ContinuousOn h (Icc v_min v_max) := by
    have hc1a : ContinuousOn (duhemUpBranch f₁ f₂ v_min γ₁) (Icc v_min v_max) :=
      (continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip continuous_const continuous_const v_min γ₁).mono
        Icc_subset_Ici_self
    have hc1b : ContinuousOn (duhemUpBranch f₁ f₂ v_min γ₂) (Icc v_min v_max) :=
      (continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip continuous_const continuous_const v_min γ₂).mono
        Icc_subset_Ici_self
    have hc2a : ContinuousOn (duhemDownBranch f₁ f₂ v_max ζ₂) (Icc v_min v_max) :=
      (continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip continuous_const continuous_const
        v_max ζ₂).mono Icc_subset_Iic_self
    have hc2b : ContinuousOn (duhemDownBranch f₁ f₂ v_max ζ₁) (Icc v_min v_max) :=
      (continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip continuous_const continuous_const
        v_max ζ₁).mono Icc_subset_Iic_self
    exact ((hf₁.comp_continuousOn (continuousOn_id.prodMk hc1a)).sub
      (hf₁.comp_continuousOn (continuousOn_id.prodMk hc1b))).add
      ((hf₂.comp_continuousOn (continuousOn_id.prodMk hc2a)).sub
        (hf₂.comp_continuousOn (continuousOn_id.prodMk hc2b)))
  have hpos_h : ∀ v ∈ Icc v_min v_max, 0 < h v := fun v hv_mem ↦ by
    have h1 : 0 ≤ f₁ v (duhemUpBranch f₁ f₂ v_min γ₁ v) -
        f₁ v (duhemUpBranch f₁ f₂ v_min γ₂ v) :=
      sub_nonneg.mpr ((hStrict.1 v).antitone (hup_le v hv_mem))
    have h2 : 0 < f₂ v (duhemDownBranch f₁ f₂ v_max ζ₂ v) -
        f₂ v (duhemDownBranch f₁ f₂ v_max ζ₁ v) :=
      sub_pos.mpr (hStrict.2 v (hdown_lt v hv_mem))
    exact add_pos_of_nonneg_of_pos h1 h2
  have hint_pos : 0 < ∫ v in v_min..v_max, h v :=
    intervalIntegral.integral_pos hv hc_h
      (fun v hv_mem ↦ (hpos_h v (Ioc_subset_Icc_self hv_mem)).le)
      ⟨v_min, left_mem_Icc.mpr hv.le, hpos_h v_min (left_mem_Icc.mpr hv.le)⟩
  have hinc₁ := poincareMap_sub_eq_integral hf₁ hf₂ hLip continuous_const continuous_const
    hv.le γ₁
  have hinc₂ := poincareMap_sub_eq_integral hf₁ hf₂ hLip continuous_const continuous_const
    hv.le γ₂
  rw [← returnMap_eq_poincareMap f₁ f₂ ht₁ ht₁T, hfix₁, sub_self] at hinc₁
  rw [← returnMap_eq_poincareMap f₁ f₂ ht₁ ht₁T, hfix₂, sub_self] at hinc₂
  have heq_int : ∫ v in v_min..v_max, h v =
      (∫ v in v_min..v_max,
        (f₁ v (duhemUpBranch f₁ f₂ v_min γ₁ v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζ₁ v))) -
      (∫ v in v_min..v_max,
        (f₁ v (duhemUpBranch f₁ f₂ v_min γ₂ v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζ₂ v))) := by
    have hi1 : IntervalIntegrable (fun v ↦
        f₁ v (duhemUpBranch f₁ f₂ v_min γ₁ v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζ₁ v))
        volume v_min v_max := by
      refine ContinuousOn.intervalIntegrable_of_Icc hv.le ?_
      exact (hf₁.comp_continuousOn (continuousOn_id.prodMk
        ((continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip continuous_const continuous_const
          v_min γ₁).mono Icc_subset_Ici_self))).sub
        (hf₂.comp_continuousOn (continuousOn_id.prodMk
          ((continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip continuous_const continuous_const
            v_max ζ₁).mono Icc_subset_Iic_self)))
    have hi2 : IntervalIntegrable (fun v ↦
        f₁ v (duhemUpBranch f₁ f₂ v_min γ₂ v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζ₂ v))
        volume v_min v_max := by
      refine ContinuousOn.intervalIntegrable_of_Icc hv.le ?_
      exact (hf₁.comp_continuousOn (continuousOn_id.prodMk
        ((continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip continuous_const continuous_const
          v_min γ₂).mono Icc_subset_Ici_self))).sub
        (hf₂.comp_continuousOn (continuousOn_id.prodMk
          ((continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip continuous_const continuous_const
            v_max ζ₂).mono Icc_subset_Iic_self)))
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun v _ ↦ by simp only [h]; ring
  linarith [hint_pos, heq_int, hinc₁, hinc₂]

/-- **Proposition 2 (``)**: under strict Babuška
monotonicity (`IsBabuskaStrictMonotone`) and an anhysteresis curve
(`IsAnhysteresisFunction`), there exists a unique pair `(γ_*, ζ_*)` such that for every
initial value `γ₀ ∈ ℝ`, `γ_n → γ_*` and `ζ_n → ζ_*`, with
`ζ_* = \mathcal{Y}_{u_{p+}}(u_p(t₁), γ_*)` and `γ_* = \mathcal{Y}_{u_{p-}}(u_p(0), ζ_*)`. -/
theorem sequences_convergent_unique {f₁ f₂ : ℝ → ℝ → ℝ} {α : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hStrict : IsBabuskaStrictMonotone f₁ f₂) (hα : IsAnhysteresisFunction f₁ f₂ α)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 < u_p t₁) :
    ∃! p : ℝ × ℝ,
      upParam f₁ f₂ (uPlusPer u_p t₁) (u_p t₁) p.1 = p.2 ∧
      downParam f₁ f₂ (uMinusPer u_p T t₁) (u_p 0) p.2 = p.1 ∧
      ∀ γ₀ : ℝ,
        Tendsto (gammaSeq f₁ f₂ u_p T t₁ γ₀) atTop (𝓝 p.1) ∧
        Tendsto (zetaSeq f₁ f₂ u_p T t₁ γ₀) atTop (𝓝 p.2) := by
  have hBab := hStrict.isBabuskaMonotone
  obtain ⟨γ_star, ζ_star, _, _, hup_star, hdown_star⟩ :=
    sequences_bounded_convergent hf₁ hf₂ hBab hα ht₁ ht₁T hv.le 0
  have hfix_star : returnMap f₁ f₂ u_p T t₁ γ_star = γ_star := by
    rw [returnMap_apply, hup_star, hdown_star]
  refine ⟨(γ_star, ζ_star), ⟨hup_star, hdown_star, fun γ₀ ↦ ?_⟩, fun p' hp' ↦ ?_⟩
  · obtain ⟨γ', ζ', htend_γ, htend_ζ, hup', hdown'⟩ :=
      sequences_bounded_convergent hf₁ hf₂ hBab hα ht₁ ht₁T hv.le γ₀
    have hfix' : returnMap f₁ f₂ u_p T t₁ γ' = γ' := by rw [returnMap_apply, hup', hdown']
    have hγ_eq : γ' = γ_star :=
      returnMap_fixedPoint_unique_of_strictMono hf₁ hf₂ hStrict ht₁ ht₁T hv hfix' hfix_star
    have hζ_eq : ζ' = ζ_star := by rw [← hup', hγ_eq, hup_star]
    exact ⟨hγ_eq ▸ htend_γ, hζ_eq ▸ htend_ζ⟩
  · obtain ⟨htend_γ0, htend_ζ0⟩ := hp'.2.2 0
    obtain ⟨γ₀', ζ₀', htend_γ0', htend_ζ0', hup₀', hdown₀'⟩ :=
      sequences_bounded_convergent hf₁ hf₂ hBab hα ht₁ ht₁T hv.le 0
    have hfix₀' : returnMap f₁ f₂ u_p T t₁ γ₀' = γ₀' := by rw [returnMap_apply, hup₀', hdown₀']
    have hγ_eq : γ₀' = γ_star :=
      returnMap_fixedPoint_unique_of_strictMono hf₁ hf₂ hStrict ht₁ ht₁T hv hfix₀' hfix_star
    have hζ_eq : ζ₀' = ζ_star := by rw [← hup₀', hγ_eq, hup_star]
    exact Prod.ext (tendsto_nhds_unique htend_γ0 (hγ_eq ▸ htend_γ0'))
      (tendsto_nhds_unique htend_ζ0 (hζ_eq ▸ htend_ζ0'))

end BabuskaAccommodation

section BabuskaDivergence

/-- **Repaired Corollary 1 (``, return-map monotonicity)**:
under reversed strict Babuška monotonicity (`IsBabuskaDivergent`), the Poincaré displacement
map `γ ↦ returnMap f₁ f₂ u_p T t₁ γ - γ` is strictly increasing on `ℝ` (proved without
backward one-sided Lipschitz regularity). -/
theorem returnMap_sub_strictMono {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hDiv : IsBabuskaDivergent f₁ f₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 < u_p t₁) :
    StrictMono (fun γ : ℝ ↦ returnMap f₁ f₂ u_p T t₁ γ - γ) := by
  intro γₐ γ_b hγ
  set v_min := u_p 0
  set v_max := u_p t₁
  set ζₐ := duhemUpBranch f₁ f₂ v_min γₐ v_max
  set ζ_b := duhemUpBranch f₁ f₂ v_min γ_b v_max
  have hup_le : ∀ v ∈ Icc v_min v_max,
      duhemUpBranch f₁ f₂ v_min γₐ v ≤ duhemUpBranch f₁ f₂ v_min γ_b v := fun v hv_mem ↦
    duhemUpBranch_mono_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv_mem.1 hγ.le
  have hζ_le : ζₐ ≤ ζ_b := hup_le v_max ⟨hv.le, le_rfl⟩
  have hdown_le : ∀ v ∈ Icc v_min v_max,
      duhemDownBranch f₁ f₂ v_max ζₐ v ≤ duhemDownBranch f₁ f₂ v_max ζ_b v := fun v hv_mem ↦
    duhemDownBranch_mono_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv_mem.2 hζ_le
  have hinca := poincareMap_sub_eq_integral hf₁ hf₂ hLip hμ₁ hμ₂ hv.le γₐ
  have hincb := poincareMap_sub_eq_integral hf₁ hf₂ hLip hμ₁ hμ₂ hv.le γ_b
  have hia : IntervalIntegrable (fun v ↦
      f₁ v (duhemUpBranch f₁ f₂ v_min γₐ v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζₐ v))
      volume v_min v_max := by
    refine ContinuousOn.intervalIntegrable_of_Icc hv.le ?_
    exact (hf₁.comp_continuousOn (continuousOn_id.prodMk
      ((continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ v_min γₐ).mono
        Icc_subset_Ici_self))).sub
      (hf₂.comp_continuousOn (continuousOn_id.prodMk
        ((continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ v_max ζₐ).mono
          Icc_subset_Iic_self)))
  have hib : IntervalIntegrable (fun v ↦
      f₁ v (duhemUpBranch f₁ f₂ v_min γ_b v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζ_b v))
      volume v_min v_max := by
    refine ContinuousOn.intervalIntegrable_of_Icc hv.le ?_
    exact (hf₁.comp_continuousOn (continuousOn_id.prodMk
      ((continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ v_min γ_b).mono
        Icc_subset_Ici_self))).sub
      (hf₂.comp_continuousOn (continuousOn_id.prodMk
        ((continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ v_max ζ_b).mono
          Icc_subset_Iic_self)))
  have hinc_le : poincareMap f₁ f₂ v_min v_max γₐ - γₐ ≤
      poincareMap f₁ f₂ v_min v_max γ_b - γ_b := by
    rw [hinca, hincb]
    refine intervalIntegral.integral_mono_on hv.le hia hib fun v hv_mem ↦ ?_
    have h1 : f₁ v (duhemUpBranch f₁ f₂ v_min γₐ v) ≤ f₁ v (duhemUpBranch f₁ f₂ v_min γ_b v) :=
      (hDiv.1 v).monotone (hup_le v hv_mem)
    have h2 : f₂ v (duhemDownBranch f₁ f₂ v_max ζ_b v) ≤
        f₂ v (duhemDownBranch f₁ f₂ v_max ζₐ v) :=
      (hDiv.2 v).antitone (hdown_le v hv_mem)
    linarith
  have hP_lt : duhemDownBranch f₁ f₂ v_max ζₐ v_min < duhemDownBranch f₁ f₂ v_max ζ_b v_min := by
    change poincareMap f₁ f₂ v_min v_max γₐ < poincareMap f₁ f₂ v_min v_max γ_b
    linarith
  have hdown_lt : ∀ v ∈ Icc v_min v_max,
      duhemDownBranch f₁ f₂ v_max ζₐ v < duhemDownBranch f₁ f₂ v_max ζ_b v :=
    duhemDownBranch_lt_of_end_lt hf₁ hf₂ hLip hμ₁ hμ₂ hv.le hP_lt
  let h : ℝ → ℝ := fun v ↦
    (f₁ v (duhemUpBranch f₁ f₂ v_min γ_b v) - f₁ v (duhemUpBranch f₁ f₂ v_min γₐ v)) +
      (f₂ v (duhemDownBranch f₁ f₂ v_max ζₐ v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζ_b v))
  have hc_h : ContinuousOn h (Icc v_min v_max) := by
    have hc1b : ContinuousOn (duhemUpBranch f₁ f₂ v_min γ_b) (Icc v_min v_max) :=
      (continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ v_min γ_b).mono Icc_subset_Ici_self
    have hc1a : ContinuousOn (duhemUpBranch f₁ f₂ v_min γₐ) (Icc v_min v_max) :=
      (continuousOn_Ici_duhemUpBranch hf₁ hf₂ hLip hμ₁ hμ₂ v_min γₐ).mono Icc_subset_Ici_self
    have hc2a : ContinuousOn (duhemDownBranch f₁ f₂ v_max ζₐ) (Icc v_min v_max) :=
      (continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ v_max ζₐ).mono Icc_subset_Iic_self
    have hc2b : ContinuousOn (duhemDownBranch f₁ f₂ v_max ζ_b) (Icc v_min v_max) :=
      (continuousOn_Iic_duhemDownBranch hf₁ hf₂ hLip hμ₁ hμ₂ v_max ζ_b).mono Icc_subset_Iic_self
    exact ((hf₁.comp_continuousOn (continuousOn_id.prodMk hc1b)).sub
      (hf₁.comp_continuousOn (continuousOn_id.prodMk hc1a))).add
      ((hf₂.comp_continuousOn (continuousOn_id.prodMk hc2a)).sub
        (hf₂.comp_continuousOn (continuousOn_id.prodMk hc2b)))
  have hpos_h : ∀ v ∈ Icc v_min v_max, 0 < h v := fun v hv_mem ↦
    add_pos_of_nonneg_of_pos
      (sub_nonneg.mpr ((hDiv.1 v).monotone (hup_le v hv_mem)))
      (sub_pos.mpr (hDiv.2 v (hdown_lt v hv_mem)))
  have hint_pos : 0 < ∫ v in v_min..v_max, h v :=
    intervalIntegral.integral_pos hv hc_h
      (fun v hv_mem ↦ (hpos_h v (Ioc_subset_Icc_self hv_mem)).le)
      ⟨v_min, left_mem_Icc.mpr hv.le, hpos_h v_min (left_mem_Icc.mpr hv.le)⟩
  have heq_int : ∫ v in v_min..v_max, h v =
      (∫ v in v_min..v_max,
        (f₁ v (duhemUpBranch f₁ f₂ v_min γ_b v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζ_b v))) -
      (∫ v in v_min..v_max,
        (f₁ v (duhemUpBranch f₁ f₂ v_min γₐ v) - f₂ v (duhemDownBranch f₁ f₂ v_max ζₐ v))) := by
    rw [← intervalIntegral.integral_sub hib hia]
    exact intervalIntegral.integral_congr fun v _ ↦ by simp only [h]; ring
  dsimp only
  rw [returnMap_eq_poincareMap f₁ f₂ ht₁ ht₁T, returnMap_eq_poincareMap f₁ f₂ ht₁ ht₁T]
  linarith

/-- **Repaired Corollary 1 (``, fixed-point uniqueness)**:
under `IsBabuskaDivergent`, `returnMap f₁ f₂ u_p T t₁` admits at most one fixed point on
`ℝ`. -/
theorem returnMap_fixedPoint_unique_of_divergent {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hDiv : IsBabuskaDivergent f₁ f₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 < u_p t₁)
    {γ₁ γ₂ : ℝ}
    (hfix₁ : returnMap f₁ f₂ u_p T t₁ γ₁ = γ₁)
    (hfix₂ : returnMap f₁ f₂ u_p T t₁ γ₂ = γ₂) :
    γ₁ = γ₂ := by
  have hsm := returnMap_sub_strictMono hf₁ hf₂ hLip hμ₁ hμ₂ hDiv ht₁ ht₁T hv
  exact hsm.injective (by simp only [hfix₁, hfix₂, sub_self])

/-- Positive divergence under `IsBabuskaDivergent`: if `γ₀ < returnMap f₁ f₂ u_p T t₁ γ₀`,
then both `(γ_n)` and `(ζ_n)` diverge to `+∞`. -/
theorem sequences_divergent_pos {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hDiv : IsBabuskaDivergent f₁ f₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 < u_p t₁)
    {γ₀ : ℝ} (hpos : γ₀ < returnMap f₁ f₂ u_p T t₁ γ₀) :
    Tendsto (gammaSeq f₁ f₂ u_p T t₁ γ₀) atTop atTop ∧
      Tendsto (zetaSeq f₁ f₂ u_p T t₁ γ₀) atTop atTop := by
  set P := returnMap f₁ f₂ u_p T t₁
  set δ := P γ₀ - γ₀
  set γ := gammaSeq f₁ f₂ u_p T t₁ γ₀
  set ζ := zetaSeq f₁ f₂ u_p T t₁ γ₀
  have hδ_pos : 0 < δ := sub_pos.mpr hpos
  have hsm := returnMap_sub_strictMono hf₁ hf₂ hLip hμ₁ hμ₂ hDiv ht₁ ht₁T hv
  have hstep : ∀ n : ℕ, γ₀ + (n : ℝ) * δ ≤ γ n ∧ δ ≤ P (γ n) - γ n := by
    intro n
    induction n with
    | zero =>
      simp only [CharP.cast_eq_zero, zero_mul, add_zero]
      exact ⟨le_rfl, le_rfl⟩
    | succ n ih =>
      have hsucc : γ (n + 1) = P (γ n) := gammaSeq_succ_eq_returnMap f₁ f₂ u_p T t₁ γ₀ n
      have hge1 : γ₀ + ((n : ℝ) + 1) * δ ≤ γ (n + 1) := by linarith [ih.1, ih.2, hsucc]
      have hge0 : γ₀ ≤ γ (n + 1) := by
        have hn0 : (0 : ℝ) ≤ ((n : ℝ) + 1) * δ := mul_nonneg (by positivity) hδ_pos.le
        linarith
      refine ⟨by push_cast; exact hge1, ?_⟩
      simpa only [δ] using hsm.monotone hge0
  have htend_γ : Tendsto γ atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - γ₀) / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn' : (b - γ₀) / δ < n := hN.trans_le (Nat.cast_le.mpr hn)
    have hmul : b - γ₀ < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn'
    linarith [(hstep n).1]
  refine ⟨htend_γ, ?_⟩
  have hζ_mono : Monotone ζ :=
    (sequences_monotonic_inc hf₁ hf₂ hLip hμ₁ hμ₂ ht₁ ht₁T hv.le hpos.le).2
  rw [tendsto_atTop_atTop]
  intro R
  rw [tendsto_atTop_atTop] at htend_γ
  obtain ⟨N, hN⟩ := htend_γ (duhemDownBranch f₁ f₂ (u_p t₁) R (u_p 0) + 1)
  have hζN : R < ζ N := by
    by_contra! hle
    have hle_down : γ (N + 1) ≤ duhemDownBranch f₁ f₂ (u_p t₁) R (u_p 0) := by
      change gammaSeq f₁ f₂ u_p T t₁ γ₀ (N + 1) ≤ _
      rw [gammaSeq_succ, downParam_uMinusPer_eq f₁ f₂ ht₁T]
      exact duhemDownBranch_mono_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv.le hle
    linarith [hN (N + 1) (Nat.le_succ N), hle_down]
  exact ⟨N, fun n hn ↦ (hζN.trans_le (hζ_mono hn)).le⟩

/-- Negative divergence under `IsBabuskaDivergent`: if `returnMap f₁ f₂ u_p T t₁ γ₀ < γ₀`,
then both `(γ_n)` and `(ζ_n)` diverge to `-∞`. -/
theorem sequences_divergent_neg {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hDiv : IsBabuskaDivergent f₁ f₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 < u_p t₁)
    {γ₀ : ℝ} (hneg : returnMap f₁ f₂ u_p T t₁ γ₀ < γ₀) :
    Tendsto (gammaSeq f₁ f₂ u_p T t₁ γ₀) atTop atBot ∧
      Tendsto (zetaSeq f₁ f₂ u_p T t₁ γ₀) atTop atBot := by
  set P := returnMap f₁ f₂ u_p T t₁
  set δ := γ₀ - P γ₀
  set γ := gammaSeq f₁ f₂ u_p T t₁ γ₀
  set ζ := zetaSeq f₁ f₂ u_p T t₁ γ₀
  have hδ_pos : 0 < δ := sub_pos.mpr hneg
  have hsm := returnMap_sub_strictMono hf₁ hf₂ hLip hμ₁ hμ₂ hDiv ht₁ ht₁T hv
  have hstep : ∀ n : ℕ, γ n ≤ γ₀ - (n : ℝ) * δ ∧ δ ≤ γ n - P (γ n) := by
    intro n
    induction n with
    | zero =>
      simp only [CharP.cast_eq_zero, zero_mul, sub_zero]
      exact ⟨le_rfl, le_rfl⟩
    | succ n ih =>
      have hsucc : γ (n + 1) = P (γ n) := gammaSeq_succ_eq_returnMap f₁ f₂ u_p T t₁ γ₀ n
      have hle1 : γ (n + 1) ≤ γ₀ - ((n : ℝ) + 1) * δ := by linarith [ih.1, ih.2, hsucc]
      have hle0 : γ (n + 1) ≤ γ₀ := by
        have hn0 : (0 : ℝ) ≤ ((n : ℝ) + 1) * δ := mul_nonneg (by positivity) hδ_pos.le
        linarith
      refine ⟨by push_cast; exact hle1, ?_⟩
      have hmono := hsm.monotone hle0
      linarith
  have htend_γ : Tendsto γ atTop atBot := by
    rw [tendsto_atTop_atBot]
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt ((γ₀ - b) / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn' : (γ₀ - b) / δ < n := hN.trans_le (Nat.cast_le.mpr hn)
    have hmul : γ₀ - b < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn'
    linarith [(hstep n).1]
  refine ⟨htend_γ, ?_⟩
  have hζ_anti : Antitone ζ :=
    (sequences_monotonic_dec hf₁ hf₂ hLip hμ₁ hμ₂ ht₁ ht₁T hv.le hneg.le).2
  rw [tendsto_atTop_atBot]
  intro R
  rw [tendsto_atTop_atBot] at htend_γ
  obtain ⟨N, hN⟩ := htend_γ (duhemDownBranch f₁ f₂ (u_p t₁) R (u_p 0) - 1)
  have hζN : ζ N < R := by
    by_contra! hge
    have hge_down : duhemDownBranch f₁ f₂ (u_p t₁) R (u_p 0) ≤ γ (N + 1) := by
      change _ ≤ gammaSeq f₁ f₂ u_p T t₁ γ₀ (N + 1)
      rw [gammaSeq_succ, downParam_uMinusPer_eq f₁ f₂ ht₁T]
      exact duhemDownBranch_mono_initial hf₁ hf₂ hLip hμ₁ hμ₂ hv.le hge
    linarith [hN (N + 1) (Nat.le_succ N), hge_down]
  exact ⟨N, fun n hn ↦ ((hζ_anti hn).trans_lt hζN).le⟩

/-- **Repaired Corollary 1 (``, full dynamical trichotomy)**:
under `IsBabuskaDivergent`, for every `γ₀ ∈ ℝ`, either `γ₀ < P(γ₀)` and `(γ_n, ζ_n) → (+∞, +∞)`,
or `P(γ₀) = γ₀` and `(γ_n, ζ_n)` is constant at the unique fixed point, or `P(γ₀) < γ₀` and
`(γ_n, ζ_n) → (-∞, -∞)`. -/
theorem sequences_divergent_trichotomy {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hDiv : IsBabuskaDivergent f₁ f₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 < u_p t₁)
    (γ₀ : ℝ) :
    (γ₀ < returnMap f₁ f₂ u_p T t₁ γ₀ ∧
      Tendsto (gammaSeq f₁ f₂ u_p T t₁ γ₀) atTop atTop ∧
      Tendsto (zetaSeq f₁ f₂ u_p T t₁ γ₀) atTop atTop) ∨
    (returnMap f₁ f₂ u_p T t₁ γ₀ = γ₀ ∧
      ∀ n : ℕ, gammaSeq f₁ f₂ u_p T t₁ γ₀ n = γ₀ ∧
        zetaSeq f₁ f₂ u_p T t₁ γ₀ n = zetaSeq f₁ f₂ u_p T t₁ γ₀ 0) ∨
    (returnMap f₁ f₂ u_p T t₁ γ₀ < γ₀ ∧
      Tendsto (gammaSeq f₁ f₂ u_p T t₁ γ₀) atTop atBot ∧
      Tendsto (zetaSeq f₁ f₂ u_p T t₁ γ₀) atTop atBot) := by
  rcases lt_trichotomy γ₀ (returnMap f₁ f₂ u_p T t₁ γ₀) with hpos | heq | hneg
  · exact Or.inl ⟨hpos, sequences_divergent_pos hf₁ hf₂ hLip hμ₁ hμ₂ hDiv ht₁ ht₁T hv hpos⟩
  · refine Or.inr (Or.inl ⟨heq.symm, fun n ↦ ?_⟩)
    have heq' : gammaSeq f₁ f₂ u_p T t₁ γ₀ 0 = gammaSeq f₁ f₂ u_p T t₁ γ₀ 1 := by
      simpa only [gammaSeq_zero, gammaSeq_succ_eq_returnMap] using heq
    have hγn := eq_of_sequences_constant_a heq' n (Nat.zero_le n)
    refine ⟨hγn, ?_⟩
    simp only [zetaSeq_eq, hγn, gammaSeq_zero]
  · exact Or.inr (Or.inr
      ⟨hneg, sequences_divergent_neg hf₁ hf₂ hLip hμ₁ hμ₂ hDiv ht₁ ht₁T hv hneg⟩)

/-- **Repaired Corollary 1 (``)**: under `IsBabuskaDivergent`,
for every non-equilibrium initial state `γ₀` with `returnMap f₁ f₂ u_p T t₁ γ₀ ≠ γ₀`, both
`(γ_n)` and `(ζ_n)` diverge (either both to `+∞` or both to `-∞`). -/
theorem sequences_divergent {f₁ f₂ : ℝ → ℝ → ℝ} {μ₁ μ₂ : ℝ → ℝ}
    (hf₁ : Continuous (Function.uncurry f₁)) (hf₂ : Continuous (Function.uncurry f₂))
    (hLip : IsDuhemOneSidedLipschitz f₁ f₂ μ₁ μ₂) (hμ₁ : Continuous μ₁) (hμ₂ : Continuous μ₂)
    (hDiv : IsBabuskaDivergent f₁ f₂)
    {u_p : ℝ → ℝ} {T t₁ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁T : t₁ ≤ T) (hv : u_p 0 < u_p t₁)
    {γ₀ : ℝ} (hne : returnMap f₁ f₂ u_p T t₁ γ₀ ≠ γ₀) :
    (Tendsto (gammaSeq f₁ f₂ u_p T t₁ γ₀) atTop atTop ∧
      Tendsto (zetaSeq f₁ f₂ u_p T t₁ γ₀) atTop atTop) ∨
    (Tendsto (gammaSeq f₁ f₂ u_p T t₁ γ₀) atTop atBot ∧
      Tendsto (zetaSeq f₁ f₂ u_p T t₁ γ₀) atTop atBot) := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact Or.inr (sequences_divergent_neg hf₁ hf₂ hLip hμ₁ hμ₂ hDiv ht₁ ht₁T hv hneg)
  · exact Or.inl (sequences_divergent_pos hf₁ hf₂ hLip hμ₁ hμ₂ hDiv ht₁ ht₁T hv hpos)

end BabuskaDivergence

end Papers.arxiv_2107_10101
