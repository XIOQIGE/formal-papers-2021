module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaao Song, Laszlo B. Kish, "From cold
   resistor to secure key exchanger", arXiv:2110.01137, https://arxiv.org/abs/2110.01137.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Crypto.Computational.KeyExchange
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2110_01137.Protocol

import Cslib.Crypto.Negligible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transient Transitions, Wire-Swap Symmetry, Dynamical Instability, and Transient Cryptanalysis

This module formalizes Section 3.3 (and the positive-feedback instability remark of Section 2.2)
of Jiaao Song and Laszlo B. Kish, *From cold resistor to secure key exchanger* (`arXiv:2110.01137`).

## Main definitions

- `Transition`: an ordered switching transition `fromSit → toSit` between two distinct bit
  situations (`12` in total, Section 3.3).
- `Transition.isBothInsecure`, `Transition.isSecurityRelevant`, `Transition.swap`,
  `canonicalHalfTransitions`: classification of transitions, Alice–Bob wire-swap involution, and
  the 5-element half-database covering all 10 security-relevant transitions.
- `IsSymmetricCircuitTrajectory`, `IsLinearTransient`: general symmetric coupled transient circuit
  dynamics and the first-order coupled RC-amplifier relaxation ODE
  `τ v̇_AB = -v_AB + A₁ v_BA + u₁`, `τ v̇_BA = -v_BA + A₂ v_AB + u₂`.
- `secureTransientA`, `secureTransientB`: explicit damped-spiral trajectories for `LH` and `HL`.
- `transientChirality`, `eveTransientBit`: noise-independent phase-plane chirality invariant
  `v̇_AB v̈_BA - v̇_BA v̈_AB` and Eve's deterministic recovery rule.
- `transientKeyExchange`, `transientEavesdropper`: `Cslib.Crypto.KeyExchange` protocol augmented
  with transient chirality observations and a strict-PPT eavesdropper breaking it.

## Main results

- `card_transition`, `card_bothInsecure_transitions`, `card_securityRelevant_transitions`:
  exactly `12` transitions, `2` insecure-to-insecure (`LL → HH`, `HH → LL`), and `10`
  security-relevant transitions.
- `Transition.swap_eq_self_iff` and `canonicalHalfTransitions_covers`: the `10` security-relevant
  transitions decompose into `5` conjugate swap pairs, halving Eve's lookup database.
- `symmetricCircuit_wireSwap`: swapping Alice and Bob swaps `(v_AB, v_BA)` and initial voltages.
- `linearTransient_const_iff_steadyState` and `linearTransient_unique`: steady-state equilibria
  coincide with Equations (9)–(10), and frozen-noise transients are uniquely determined by initial
  voltages.
- `secureTransient_solves` and `secureTransient_tendsto_steadyState`: `LH` and `HL` transients
  exist and converge exponentially to steady state for all `A_H > 0`, `τ > 0`.
- `insecure_LL_blowup` and `insecure_HH_blowup`: positive-feedback instability of `LL` and `HH`
  when `A_H > 1` (Section 2.2).
- `transientChirality_eq`, `eveTransientBit_recovers_keyBit`: for any unknown frozen noise
  `(u₁, u₂)` and any non-equilibrium initial voltages, the chirality sign is strictly positive in
  `LH` and strictly negative in `HL`, allowing Eve to recover the secret bit with certainty.
- `transient_mutualInfo_eq_one`, `transient_conditionalEntropy_eq_zero`,
  `transient_statDist_eq_one`, `transientEavesdropper_advantage`,
  `not_transientKeyExchange_eavSecureBits`: transient leakage reduces Eve's uncertainty to `0`
  bits, raises mutual information and statistical distance to `1`, and breaks `EavSecureBits`.
-/

public section

namespace Papers.arxiv_2110_01137

open Cslib.Crypto Cslib.Probability.PMF Filter Topology
open scoped Cslib.Probability.PMF ENNReal

/-! ### 1. Combinatorics and Wire-Swap Symmetry of the 12 Transitions -/

/-- A switching transition between two distinct bit situations `fromSit → toSit` (Section 3.3). -/
@[ext]
structure Transition where
  /-- Bit situation immediately before switching. -/
  fromSit : Situation
  /-- Bit situation immediately after switching. -/
  toSit : Situation
  /-- Switching transitions change the bit situation. -/
  hNe : fromSit ≠ toSit
  deriving DecidableEq, Repr

/-- Equivalence between `Transition` and pairs of distinct situations. -/
@[expose]
def transitionEquivSubtype :
    Transition ≃ { p : Situation × Situation // p.1 ≠ p.2 } where
  toFun tr := ⟨(tr.fromSit, tr.toSit), tr.hNe⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv tr := by cases tr; rfl
  right_inv p := by rcases p with ⟨⟨a, b⟩, h⟩; rfl

/-- `Fintype` instance on `Transition`. -/
instance Transition.instFintype : Fintype Transition :=
  Fintype.ofEquiv { p : Situation × Situation // p.1 ≠ p.2 } transitionEquivSubtype.symm

/-- There are exactly `12` distinct switching transitions between the four bit situations
(Section 3.3). -/
theorem card_transition : Fintype.card Transition = 12 := by
  decide

/-- A transition is between two insecure states (`LL → HH` or `HH → LL`) and therefore discarded
(Section 3.3). -/
@[expose]
def Transition.isBothInsecure (tr : Transition) : Bool :=
  !tr.fromSit.isSecure && !tr.toSit.isSecure

/-- A transition involves at least one secure situation (`LH` or `HL`). -/
@[expose]
def Transition.isSecurityRelevant (tr : Transition) : Bool :=
  !tr.isBothInsecure

/-- Exactly `2` transitions (`LL → HH` and `HH → LL`) connect two insecure states (Section 3.3). -/
theorem card_bothInsecure_transitions :
    (Finset.univ.filter fun tr : Transition ↦ tr.isBothInsecure = true).card = 2 := by
  decide

/-- Exactly `10` transitions involve at least one secure situation (`LH` or `HL`). -/
theorem card_securityRelevant_transitions :
    (Finset.univ.filter fun tr : Transition ↦ tr.isSecurityRelevant = true).card = 10 := by
  decide

/-- Alice–Bob wire-swap involution on switching transitions: replaces `(s₁ → s₂)` by
`(s₁.swap → s₂.swap)` (Section 3.3). -/
@[expose]
def Transition.swap (tr : Transition) : Transition where
  fromSit := tr.fromSit.swap
  toSit := tr.toSit.swap
  hNe := by
    intro h
    apply tr.hNe
    have := congrArg Situation.swap h
    simpa [Situation.swap_swap] using this

/-- Swapping Alice and Bob twice restores the original transition. -/
@[simp]
theorem Transition.swap_swap (tr : Transition) : tr.swap.swap = tr := by
  ext <;> simp [Transition.swap]

/-- Wire-swap preserves security relevance of transitions. -/
@[simp]
theorem Transition.isSecurityRelevant_swap (tr : Transition) :
    tr.swap.isSecurityRelevant = tr.isSecurityRelevant := by
  simp [Transition.isSecurityRelevant, Transition.isBothInsecure, Transition.swap]

/-- A transition is fixed by wire-swapping if and only if it connects two insecure states
(`LL → HH` or `HH → LL`). In particular, all `10` security-relevant transitions occur in conjugate
pairs without fixed points. -/
theorem Transition.swap_eq_self_iff (tr : Transition) :
    tr.swap = tr ↔ tr.isBothInsecure = true := by
  rcases tr with ⟨⟨a1, b1⟩, ⟨a2, b2⟩, hne⟩
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
    simp_all [Transition.swap, Transition.isBothInsecure]

/-- Five canonical representatives, one from each conjugate swap pair of the `10` security-relevant
transitions (halving Eve's transient lookup database, Section 3.3):
`LL → HL`, `HH → HL`, `HL → LL`, `HL → HH`, and `HL → LH`. -/
@[expose]
def canonicalHalfTransitions : Finset Transition :=
  { ⟨Situation.LL, Situation.HL, by decide⟩,
    ⟨Situation.HH, Situation.HL, by decide⟩,
    ⟨Situation.HL, Situation.LL, by decide⟩,
    ⟨Situation.HL, Situation.HH, by decide⟩,
    ⟨Situation.HL, Situation.LH, by decide⟩ }

/-- Eve's reduced database has size `5` (half of the `10` security-relevant transitions), contains
no conjugate duplicates, and covers every security-relevant transition up to wire-swapping
(Section 3.3: "The symmetry of the system reduces the size of the necessary database"). -/
theorem canonicalHalfTransitions_spec :
    canonicalHalfTransitions.card = 5 ∧
    (∀ tr ∈ canonicalHalfTransitions, tr.isSecurityRelevant = true) ∧
    (∀ tr ∈ canonicalHalfTransitions, tr.swap ∉ canonicalHalfTransitions) ∧
    (∀ tr : Transition, tr.isSecurityRelevant = true →
      tr ∈ canonicalHalfTransitions ∨ tr.swap ∈ canonicalHalfTransitions) := by
  decide

/-! ### 2. Symmetric Coupled Circuit Dynamics and Linear RC-Amplifier ODE -/

/-- A pair of wire-voltage trajectories `(vAB, vBA)` solves a symmetric coupled circuit ODE with
shared stage dynamics `F(gain, ownVoltage, partnerVoltage, frozenNoise)` under gains `(A₁, A₂)`
and frozen thermal noises `(u₁, u₂)`. -/
def IsSymmetricCircuitTrajectory (F : ℝ → ℝ → ℝ → ℝ → ℝ) (A1 A2 u1 u2 : ℝ)
    (vAB vBA : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt vAB (F A1 (vAB t) (vBA t) u1) t ∧
    HasDerivAt vBA (F A2 (vBA t) (vAB t) u2) t

/-- Wire-swap symmetry of any symmetric coupled circuit transient (Section 3.3, line 326):
swapping gains `(A₁, A₂) ↔ (A₂, A₁)` and noises `(u₁, u₂) ↔ (u₂, u₁)` swaps the wire trajectories
`(v_AB, v_BA) ↔ (v_BA, v_AB)` and initial voltages `(v_AB(0), v_BA(0)) ↔ (v_BA(0), v_AB(0))`. -/
theorem symmetricCircuit_wireSwap {F : ℝ → ℝ → ℝ → ℝ → ℝ} {A1 A2 u1 u2 : ℝ}
    {vAB vBA : ℝ → ℝ} (h : IsSymmetricCircuitTrajectory F A1 A2 u1 u2 vAB vBA) :
    IsSymmetricCircuitTrajectory F A2 A1 u2 u1 vBA vAB := by
  intro t
  exact ⟨(h t).2, (h t).1⟩

/-- Right-hand side `(-x + A y + u) / τ` of the first-order coupled RC-amplifier transient ODE
whose equilibrium recovers Equations (9)–(10). -/
noncomputable def linearTransientRHS (τ A x y u : ℝ) : ℝ :=
  (-x + A * y + u) / τ

/-- First-order linear coupled RC-amplifier transient ODE
`τ v̇_AB = -v_AB + A₁ v_BA + u₁`, `τ v̇_BA = -v_BA + A₂ v_AB + u₂`. -/
def IsLinearTransient (τ A1 A2 u1 u2 : ℝ) (vAB vBA : ℝ → ℝ) : Prop :=
  IsSymmetricCircuitTrajectory (linearTransientRHS τ) A1 A2 u1 u2 vAB vBA

/-- Constant trajectories solve the linear transient ODE if and only if they satisfy the
steady-state Equations (9)–(10). -/
theorem linearTransient_const_iff_steadyState {τ A1 A2 u1 u2 cA cB : ℝ} (hτ : 0 < τ) :
    IsLinearTransient τ A1 A2 u1 u2 (fun _ ↦ cA) (fun _ ↦ cB) ↔
      (cA = A1 * cB + u1 ∧ cB = A2 * cA + u2) := by
  have hτ' : τ ≠ 0 := ne_of_gt hτ
  constructor
  · intro h
    have ⟨hA, hB⟩ := h 0
    have hA0 : linearTransientRHS τ A1 cA cB u1 = 0 := hA.unique (hasDerivAt_const 0 cA)
    have hB0 : linearTransientRHS τ A2 cB cA u2 = 0 := hB.unique (hasDerivAt_const 0 cB)
    rw [linearTransientRHS, div_eq_zero_iff] at hA0 hB0
    rcases hA0 with hA0 | hτ0
    · rcases hB0 with hB0 | hτ0
      · constructor <;> linarith
      · exact absurd hτ0 hτ'
    · exact absurd hτ0 hτ'
  · rintro ⟨hA, hB⟩ t
    have h1 : linearTransientRHS τ A1 cA cB u1 = 0 := by
      rw [linearTransientRHS, hA]; ring
    have h2 : linearTransientRHS τ A2 cB cA u2 = 0 := by
      rw [linearTransientRHS, hB]; ring
    rw [h1, h2]
    exact ⟨hasDerivAt_const t cA, hasDerivAt_const t cB⟩

/-- Determinism of frozen-noise transients (Section 3.3: "The initial conditions determine the
transients"): for any `τ > 0`, gains `(A₁, A₂)`, and frozen noise `(u₁, u₂)`, any two solutions
sharing the same initial wire voltages `(v_AB(0), v_BA(0))` coincide for all time `t : ℝ`. -/
theorem linearTransient_unique {τ A1 A2 u1 u2 : ℝ} (hτ : 0 < τ)
    {v1 w1 v2 w2 : ℝ → ℝ}
    (h1 : IsLinearTransient τ A1 A2 u1 u2 v1 w1)
    (h2 : IsLinearTransient τ A1 A2 u1 u2 v2 w2)
    (hv0 : v1 0 = v2 0) (hw0 : w1 0 = w2 0) :
    v1 = v2 ∧ w1 = w2 := by
  let d1 : ℝ → ℝ := fun t ↦ v1 t - v2 t
  let d2 : ℝ → ℝ := fun t ↦ w1 t - w2 t
  let E : ℝ → ℝ := fun t ↦ (d1 t) ^ 2 + (d2 t) ^ 2
  let K : ℝ := (2 + |A1 + A2|) / τ
  have hE0 : E 0 = 0 := by simp [E, d1, d2, hv0, hw0]
  have hd1 : ∀ t, HasDerivAt d1 ((-d1 t + A1 * d2 t) / τ) t := by
    intro t
    have hsub := (h1 t).1.sub (h2 t).1
    have hrhs : linearTransientRHS τ A1 (v1 t) (w1 t) u1 -
        linearTransientRHS τ A1 (v2 t) (w2 t) u1 = (-d1 t + A1 * d2 t) / τ := by
      simp only [linearTransientRHS, d1, d2]
      ring
    rwa [hrhs] at hsub
  have hd2 : ∀ t, HasDerivAt d2 ((-d2 t + A2 * d1 t) / τ) t := by
    intro t
    have hsub := (h1 t).2.sub (h2 t).2
    have hrhs : linearTransientRHS τ A2 (w1 t) (v1 t) u2 -
        linearTransientRHS τ A2 (w2 t) (v2 t) u2 = (-d2 t + A2 * d1 t) / τ := by
      simp only [linearTransientRHS, d1, d2]
      ring
    rwa [hrhs] at hsub
  have hE : ∀ t, HasDerivAt E
      (2 * d1 t * ((-d1 t + A1 * d2 t) / τ) + 2 * d2 t * ((-d2 t + A2 * d1 t) / τ)) t := by
    intro t
    have hsq1 : HasDerivAt (fun s ↦ (d1 s) ^ 2)
        (2 * d1 t ^ (2 - 1) * ((-d1 t + A1 * d2 t) / τ)) t :=
      (hd1 t).pow 2
    have hsq2 : HasDerivAt (fun s ↦ (d2 s) ^ 2)
        (2 * d2 t ^ (2 - 1) * ((-d2 t + A2 * d1 t) / τ)) t :=
      (hd2 t).pow 2
    have hadd : HasDerivAt E
        (2 * d1 t ^ (2 - 1) * ((-d1 t + A1 * d2 t) / τ) +
          2 * d2 t ^ (2 - 1) * ((-d2 t + A2 * d1 t) / τ)) t :=
      hsq1.add hsq2
    simpa only [Nat.reduceSub, pow_one] using hadd
  have hbound : ∀ t,
      |2 * d1 t * ((-d1 t + A1 * d2 t) / τ) + 2 * d2 t * ((-d2 t + A2 * d1 t) / τ)| ≤
        K * E t := by
    intro t
    have hident :
        2 * d1 t * ((-d1 t + A1 * d2 t) / τ) + 2 * d2 t * ((-d2 t + A2 * d1 t) / τ) =
          (-2 * ((d1 t) ^ 2 + (d2 t) ^ 2) + (A1 + A2) * (2 * d1 t * d2 t)) / τ := by
      ring
    rw [hident, abs_div, abs_of_pos hτ]
    have h2ab : |2 * d1 t * d2 t| ≤ (d1 t) ^ 2 + (d2 t) ^ 2 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (d1 t + d2 t), sq_nonneg (d1 t - d2 t)]
    have htri : |-2 * ((d1 t) ^ 2 + (d2 t) ^ 2) + (A1 + A2) * (2 * d1 t * d2 t)| ≤
        (2 + |A1 + A2|) * ((d1 t) ^ 2 + (d2 t) ^ 2) := by
      calc
        |-2 * ((d1 t) ^ 2 + (d2 t) ^ 2) + (A1 + A2) * (2 * d1 t * d2 t)|
            ≤ |-2 * ((d1 t) ^ 2 + (d2 t) ^ 2)| + |(A1 + A2) * (2 * d1 t * d2 t)| :=
              abs_add_le _ _
        _ = 2 * ((d1 t) ^ 2 + (d2 t) ^ 2) + |A1 + A2| * |2 * d1 t * d2 t| := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                abs_of_nonneg (by positivity)]
        _ ≤ 2 * ((d1 t) ^ 2 + (d2 t) ^ 2) + |A1 + A2| * ((d1 t) ^ 2 + (d2 t) ^ 2) := by
              gcongr
        _ = (2 + |A1 + A2|) * ((d1 t) ^ 2 + (d2 t) ^ 2) := by ring
    calc
      |-2 * ((d1 t) ^ 2 + (d2 t) ^ 2) + (A1 + A2) * (2 * d1 t * d2 t)| / τ
          ≤ ((2 + |A1 + A2|) * ((d1 t) ^ 2 + (d2 t) ^ 2)) / τ :=
            div_le_div_of_nonneg_right htri (le_of_lt hτ)
      _ = K * E t := by simp only [K, E]; ring
  have hE_zero : ∀ t, E t = 0 := by
    intro t
    by_cases ht : 0 ≤ t
    · let f : ℝ → ℝ := fun s ↦ Real.exp (-K * s) * E s
      have hf_deriv : ∀ s, HasDerivAt f
          (Real.exp (-K * s) *
            ((2 * d1 s * ((-d1 s + A1 * d2 s) / τ) +
              2 * d2 s * ((-d2 s + A2 * d1 s) / τ)) - K * E s)) s := by
        intro s
        have hexp : HasDerivAt (fun r ↦ Real.exp (-K * r)) (Real.exp (-K * s) * (-K)) s := by
          simpa using ((hasDerivAt_id s).const_mul (-K)).exp
        have hmul := hexp.mul (hE s)
        convert hmul using 1
        ring
      have hf_anti : Antitone f := by
        refine antitone_of_deriv_nonpos (fun s ↦ (hf_deriv s).differentiableAt) fun s ↦ ?_
        rw [(hf_deriv s).deriv]
        have hle := (abs_le.mp (hbound s)).2
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
      have hft_le : f t ≤ 0 := by
        have := hf_anti ht
        simpa [f, hE0] using this
      have hft_ge : 0 ≤ f t := mul_nonneg (le_of_lt (Real.exp_pos _)) (by positivity)
      have hft_eq : f t = 0 := le_antisymm hft_le hft_ge
      exact (mul_eq_zero.mp hft_eq).resolve_left (ne_of_gt (Real.exp_pos _))
    · have ht' : t ≤ 0 := le_of_not_ge ht
      let g : ℝ → ℝ := fun s ↦ Real.exp (K * s) * E s
      have hg_deriv : ∀ s, HasDerivAt g
          (Real.exp (K * s) *
            ((2 * d1 s * ((-d1 s + A1 * d2 s) / τ) +
              2 * d2 s * ((-d2 s + A2 * d1 s) / τ)) + K * E s)) s := by
        intro s
        have hexp : HasDerivAt (fun r ↦ Real.exp (K * r)) (Real.exp (K * s) * K) s := by
          simpa using ((hasDerivAt_id s).const_mul K).exp
        have hmul := hexp.mul (hE s)
        convert hmul using 1
        ring
      have hg_mono : Monotone g := by
        refine monotone_of_deriv_nonneg (fun s ↦ (hg_deriv s).differentiableAt) fun s ↦ ?_
        rw [(hg_deriv s).deriv]
        have hge := (abs_le.mp (hbound s)).1
        exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
      have hgt_le : g t ≤ 0 := by
        have := hg_mono ht'
        simpa [g, hE0] using this
      have hgt_ge : 0 ≤ g t := mul_nonneg (le_of_lt (Real.exp_pos _)) (by positivity)
      have hgt_eq : g t = 0 := le_antisymm hgt_le hgt_ge
      exact (mul_eq_zero.mp hgt_eq).resolve_left (ne_of_gt (Real.exp_pos _))
  constructor
  · funext t
    have hEt : (v1 t - v2 t) ^ 2 + (w1 t - w2 t) ^ 2 = 0 := hE_zero t
    nlinarith [sq_nonneg (v1 t - v2 t), sq_nonneg (w1 t - w2 t)]
  · funext t
    have hEt : (v1 t - v2 t) ^ 2 + (w1 t - w2 t) ^ 2 = 0 := hE_zero t
    nlinarith [sq_nonneg (v1 t - v2 t), sq_nonneg (w1 t - w2 t)]

/-- Explicit closed-form wire-A damped-spiral transient for secure states (`sgn = 1` for `LH`
with `(A₁, A₂) = (-A_H, A_H)`; `sgn = -1` for `HL` with `(A₁, A₂) = (A_H, -A_H)`). -/
noncomputable def secureTransientA (τ AH sgn u1 u2 v0 w0 t : ℝ) : ℝ :=
  let xStar := wireVoltageA (-sgn * AH) (sgn * AH) u1 u2
  let yStar := wireVoltageB (-sgn * AH) (sgn * AH) u1 u2
  xStar + Real.exp (-t / τ) *
    ((v0 - xStar) * Real.cos (AH * t / τ) - sgn * (w0 - yStar) * Real.sin (AH * t / τ))

/-- Explicit closed-form wire-B damped-spiral transient for secure states (`sgn = 1` for `LH`;
`sgn = -1` for `HL`). -/
noncomputable def secureTransientB (τ AH sgn u1 u2 v0 w0 t : ℝ) : ℝ :=
  let xStar := wireVoltageA (-sgn * AH) (sgn * AH) u1 u2
  let yStar := wireVoltageB (-sgn * AH) (sgn * AH) u1 u2
  yStar + Real.exp (-t / τ) *
    ((w0 - yStar) * Real.cos (AH * t / τ) + sgn * (v0 - xStar) * Real.sin (AH * t / τ))

/-- Initial conditions of `secureTransientA` and `secureTransientB` at `t = 0`. -/
theorem secureTransient_initial (τ AH sgn u1 u2 v0 w0 : ℝ) :
    secureTransientA τ AH sgn u1 u2 v0 w0 0 = v0 ∧
    secureTransientB τ AH sgn u1 u2 v0 w0 0 = w0 := by
  simp [secureTransientA, secureTransientB]

/-- For `sgn ∈ {-1, 1}` (covering both `LH` and `HL`), the closed-form spiral trajectory
`(secureTransientA, secureTransientB)` solves the linear transient ODE for every `τ > 0` and
`A_H : ℝ`. -/
theorem secureTransient_solves {τ AH sgn u1 u2 v0 w0 : ℝ}
    (hτ : 0 < τ) (hsgn : sgn ^ 2 = 1) :
    IsLinearTransient τ (-sgn * AH) (sgn * AH) u1 u2
      (secureTransientA τ AH sgn u1 u2 v0 w0)
      (secureTransientB τ AH sgn u1 u2 v0 w0) := by
  have hτ' : τ ≠ 0 := ne_of_gt hτ
  have hden : 1 - (-sgn * AH) * (sgn * AH) ≠ 0 := by
    have h1 : 1 - (-sgn * AH) * (sgn * AH) = 1 + AH ^ 2 := by
      calc
        1 - (-sgn * AH) * (sgn * AH) = 1 + sgn ^ 2 * AH ^ 2 := by ring
        _ = 1 + AH ^ 2 := by rw [hsgn, one_mul]
    rw [h1]
    positivity
  let xStar := wireVoltageA (-sgn * AH) (sgn * AH) u1 u2
  let yStar := wireVoltageB (-sgn * AH) (sgn * AH) u1 u2
  have hEq : xStar = (-sgn * AH) * yStar + u1 ∧ yStar = (sgn * AH) * xStar + u2 :=
    (steadyState_system_iff hden).mpr ⟨rfl, rfl⟩
  let dx := v0 - xStar
  let dy := w0 - yStar
  intro t
  have hexp : HasDerivAt (fun s ↦ Real.exp (-s / τ)) (Real.exp (-t / τ) * (-1 / τ)) t := by
    have hlin : HasDerivAt (fun s ↦ -s / τ) (-1 / τ) t := by
      simpa using ((hasDerivAt_id t).neg.div_const τ)
    simpa using hlin.exp
  have hlinω : HasDerivAt (fun s ↦ AH * s / τ) (AH / τ) t := by
    simpa using (((hasDerivAt_id t).const_mul AH).div_const τ)
  have hcos : HasDerivAt (fun s ↦ Real.cos (AH * s / τ))
      (-Real.sin (AH * t / τ) * (AH / τ)) t := hlinω.cos
  have hsin : HasDerivAt (fun s ↦ Real.sin (AH * s / τ))
      (Real.cos (AH * t / τ) * (AH / τ)) t := hlinω.sin
  constructor
  · have hbr : HasDerivAt
        (fun s ↦ dx * Real.cos (AH * s / τ) - sgn * dy * Real.sin (AH * s / τ))
        (dx * (-Real.sin (AH * t / τ) * (AH / τ)) -
          sgn * dy * (Real.cos (AH * t / τ) * (AH / τ))) t :=
      (hcos.const_mul dx).sub (hsin.const_mul (sgn * dy))
    have hfull : HasDerivAt (secureTransientA τ AH sgn u1 u2 v0 w0)
        (Real.exp (-t / τ) * (-1 / τ) *
            (dx * Real.cos (AH * t / τ) - sgn * dy * Real.sin (AH * t / τ)) +
          Real.exp (-t / τ) * (dx * (-Real.sin (AH * t / τ) * (AH / τ)) -
            sgn * dy * (Real.cos (AH * t / τ) * (AH / τ)))) t :=
      (hexp.mul hbr).const_add xStar
    refine hfull.congr_deriv ?_
    have hcancel : -xStar + (-sgn * AH) * yStar + u1 = 0 := by linarith [hEq.1]
    have hExpA : secureTransientA τ AH sgn u1 u2 v0 w0 t =
        xStar + Real.exp (-t / τ) *
          (dx * Real.cos (AH * t / τ) - sgn * dy * Real.sin (AH * t / τ)) := rfl
    have hExpB : secureTransientB τ AH sgn u1 u2 v0 w0 t =
        yStar + Real.exp (-t / τ) *
          (dy * Real.cos (AH * t / τ) + sgn * dx * Real.sin (AH * t / τ)) := rfl
    rw [linearTransientRHS, hExpA, hExpB]
    have hdiv : (-(xStar + Real.exp (-t / τ) *
          (dx * Real.cos (AH * t / τ) - sgn * dy * Real.sin (AH * t / τ))) +
        (-sgn * AH) * (yStar + Real.exp (-t / τ) *
          (dy * Real.cos (AH * t / τ) + sgn * dx * Real.sin (AH * t / τ))) + u1) / τ =
        Real.exp (-t / τ) * (-1 / τ) *
            (dx * Real.cos (AH * t / τ) - sgn * dy * Real.sin (AH * t / τ)) +
          Real.exp (-t / τ) * (dx * (-Real.sin (AH * t / τ) * (AH / τ)) -
            sgn * dy * (Real.cos (AH * t / τ) * (AH / τ))) := by
      have hnum : (-(xStar + Real.exp (-t / τ) *
            (dx * Real.cos (AH * t / τ) - sgn * dy * Real.sin (AH * t / τ))) +
          (-sgn * AH) * (yStar + Real.exp (-t / τ) *
            (dy * Real.cos (AH * t / τ) + sgn * dx * Real.sin (AH * t / τ))) + u1) =
          Real.exp (-t / τ) * (-(dx * Real.cos (AH * t / τ) - sgn * dy * Real.sin (AH * t / τ)) +
            (-sgn * AH) * (dy * Real.cos (AH * t / τ) + sgn * dx * Real.sin (AH * t / τ))) := by
        linarith [hcancel]
      rw [hnum]
      have hmid : -(dx * Real.cos (AH * t / τ) - sgn * dy * Real.sin (AH * t / τ)) +
          (-sgn * AH) * (dy * Real.cos (AH * t / τ) + sgn * dx * Real.sin (AH * t / τ)) =
          -dx * Real.cos (AH * t / τ) + sgn * dy * Real.sin (AH * t / τ) -
            sgn * AH * dy * Real.cos (AH * t / τ) - AH * dx * Real.sin (AH * t / τ) := by
        calc
          _ = -dx * Real.cos (AH * t / τ) + sgn * dy * Real.sin (AH * t / τ) -
                sgn * AH * dy * Real.cos (AH * t / τ) -
                sgn ^ 2 * AH * dx * Real.sin (AH * t / τ) := by ring
          _ = _ := by rw [hsgn]; ring
      rw [hmid]
      field_simp [hτ']
      ring
    exact hdiv.symm
  · have hbr : HasDerivAt
        (fun s ↦ dy * Real.cos (AH * s / τ) + sgn * dx * Real.sin (AH * s / τ))
        (dy * (-Real.sin (AH * t / τ) * (AH / τ)) +
          sgn * dx * (Real.cos (AH * t / τ) * (AH / τ))) t :=
      (hcos.const_mul dy).add (hsin.const_mul (sgn * dx))
    have hfull : HasDerivAt (secureTransientB τ AH sgn u1 u2 v0 w0)
        (Real.exp (-t / τ) * (-1 / τ) *
            (dy * Real.cos (AH * t / τ) + sgn * dx * Real.sin (AH * t / τ)) +
          Real.exp (-t / τ) * (dy * (-Real.sin (AH * t / τ) * (AH / τ)) +
            sgn * dx * (Real.cos (AH * t / τ) * (AH / τ)))) t :=
      (hexp.mul hbr).const_add yStar
    refine hfull.congr_deriv ?_
    have hcancel : -yStar + (sgn * AH) * xStar + u2 = 0 := by linarith [hEq.2]
    have hExpA : secureTransientA τ AH sgn u1 u2 v0 w0 t =
        xStar + Real.exp (-t / τ) *
          (dx * Real.cos (AH * t / τ) - sgn * dy * Real.sin (AH * t / τ)) := rfl
    have hExpB : secureTransientB τ AH sgn u1 u2 v0 w0 t =
        yStar + Real.exp (-t / τ) *
          (dy * Real.cos (AH * t / τ) + sgn * dx * Real.sin (AH * t / τ)) := rfl
    rw [linearTransientRHS, hExpA, hExpB]
    have hdiv : (-(yStar + Real.exp (-t / τ) *
          (dy * Real.cos (AH * t / τ) + sgn * dx * Real.sin (AH * t / τ))) +
        (sgn * AH) * (xStar + Real.exp (-t / τ) *
          (dx * Real.cos (AH * t / τ) - sgn * dy * Real.sin (AH * t / τ))) + u2) / τ =
        Real.exp (-t / τ) * (-1 / τ) *
            (dy * Real.cos (AH * t / τ) + sgn * dx * Real.sin (AH * t / τ)) +
          Real.exp (-t / τ) * (dy * (-Real.sin (AH * t / τ) * (AH / τ)) +
            sgn * dx * (Real.cos (AH * t / τ) * (AH / τ))) := by
      have hnum : (-(yStar + Real.exp (-t / τ) *
            (dy * Real.cos (AH * t / τ) + sgn * dx * Real.sin (AH * t / τ))) +
          (sgn * AH) * (xStar + Real.exp (-t / τ) *
            (dx * Real.cos (AH * t / τ) - sgn * dy * Real.sin (AH * t / τ))) + u2) =
          Real.exp (-t / τ) * (-(dy * Real.cos (AH * t / τ) + sgn * dx * Real.sin (AH * t / τ)) +
            (sgn * AH) * (dx * Real.cos (AH * t / τ) - sgn * dy * Real.sin (AH * t / τ))) := by
        linarith [hcancel]
      rw [hnum]
      have hmid : -(dy * Real.cos (AH * t / τ) + sgn * dx * Real.sin (AH * t / τ)) +
          (sgn * AH) * (dx * Real.cos (AH * t / τ) - sgn * dy * Real.sin (AH * t / τ)) =
          -dy * Real.cos (AH * t / τ) - sgn * dx * Real.sin (AH * t / τ) +
            sgn * AH * dx * Real.cos (AH * t / τ) - AH * dy * Real.sin (AH * t / τ) := by
        calc
          _ = -dy * Real.cos (AH * t / τ) - sgn * dx * Real.sin (AH * t / τ) +
                sgn * AH * dx * Real.cos (AH * t / τ) -
                sgn ^ 2 * AH * dy * Real.sin (AH * t / τ) := by ring
          _ = _ := by rw [hsgn]; ring
      rw [hmid]
      field_simp [hτ']
      ring
    exact hdiv.symm

/-- Unconditional asymptotic stability of secure states (`LH` and `HL`): for every `τ > 0` and
every `A_H : ℝ`, the transient decays exponentially to the steady-state Equations (11)–(12). -/
theorem secureTransient_tendsto_steadyState {τ AH sgn u1 u2 v0 w0 : ℝ} (hτ : 0 < τ) :
    Tendsto (secureTransientA τ AH sgn u1 u2 v0 w0) atTop
      (𝓝 (wireVoltageA (-sgn * AH) (sgn * AH) u1 u2)) ∧
    Tendsto (secureTransientB τ AH sgn u1 u2 v0 w0) atTop
      (𝓝 (wireVoltageB (-sgn * AH) (sgn * AH) u1 u2)) := by
  let xStar := wireVoltageA (-sgn * AH) (sgn * AH) u1 u2
  let yStar := wireVoltageB (-sgn * AH) (sgn * AH) u1 u2
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t / τ)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun t : ℝ ↦ -t / τ) atTop atBot := by
      have h1 : Tendsto (fun t : ℝ ↦ (-1 / τ) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (by norm_num) hτ) tendsto_id
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using h1
    exact Real.tendsto_exp_atBot.comp hdiv
  have hzero_mul : ∀ C : ℝ, ∀ f : ℝ → ℝ, (∀ t, |f t| ≤ C) →
      Tendsto (fun t ↦ Real.exp (-t / τ) * f t) atTop (𝓝 0) := by
    intro C f hf
    refine squeeze_zero_norm (a := fun t ↦ Real.exp (-t / τ) * C) (fun t ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (hf t) (le_of_lt (Real.exp_pos _))
    · simpa using hexp0.mul_const C
  constructor
  · have hA := hzero_mul (|v0 - xStar| + |sgn * (w0 - yStar)|)
      (fun t ↦ (v0 - xStar) * Real.cos (AH * t / τ) -
        sgn * (w0 - yStar) * Real.sin (AH * t / τ)) fun t ↦ by
      calc
        |(v0 - xStar) * Real.cos (AH * t / τ) - sgn * (w0 - yStar) * Real.sin (AH * t / τ)|
            ≤ |(v0 - xStar) * Real.cos (AH * t / τ)| +
              |sgn * (w0 - yStar) * Real.sin (AH * t / τ)| := abs_sub _ _
        _ = |v0 - xStar| * |Real.cos (AH * t / τ)| +
            |sgn * (w0 - yStar)| * |Real.sin (AH * t / τ)| := by rw [abs_mul, abs_mul]
        _ ≤ |v0 - xStar| * 1 + |sgn * (w0 - yStar)| * 1 := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
        _ = |v0 - xStar| + |sgn * (w0 - yStar)| := by ring
    have hEqA : secureTransientA τ AH sgn u1 u2 v0 w0 = fun t ↦
        xStar + Real.exp (-t / τ) *
          ((v0 - xStar) * Real.cos (AH * t / τ) - sgn * (w0 - yStar) * Real.sin (AH * t / τ)) :=
      rfl
    rw [hEqA]
    simpa only [add_zero] using hA.const_add xStar
  · have hB := hzero_mul (|w0 - yStar| + |sgn * (v0 - xStar)|)
      (fun t ↦ (w0 - yStar) * Real.cos (AH * t / τ) +
        sgn * (v0 - xStar) * Real.sin (AH * t / τ)) fun t ↦ by
      calc
        |(w0 - yStar) * Real.cos (AH * t / τ) + sgn * (v0 - xStar) * Real.sin (AH * t / τ)|
            ≤ |(w0 - yStar) * Real.cos (AH * t / τ)| +
              |sgn * (v0 - xStar) * Real.sin (AH * t / τ)| := abs_add_le _ _
        _ = |w0 - yStar| * |Real.cos (AH * t / τ)| +
            |sgn * (v0 - xStar)| * |Real.sin (AH * t / τ)| := by rw [abs_mul, abs_mul]
        _ ≤ |w0 - yStar| * 1 + |sgn * (v0 - xStar)| * 1 := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_sin_le_one _
        _ = |w0 - yStar| + |sgn * (v0 - xStar)| := by ring
    have hEqB : secureTransientB τ AH sgn u1 u2 v0 w0 = fun t ↦
        yStar + Real.exp (-t / τ) *
          ((w0 - yStar) * Real.cos (AH * t / τ) + sgn * (v0 - xStar) * Real.sin (AH * t / τ)) :=
      rfl
    rw [hEqB]
    simpa only [add_zero] using hB.const_add yStar

/-- Positive-feedback instability of `HH` when `A_H > 1` (Section 2.2): even with zero thermal
noise, the symmetric mode `v_AB(t) = v_BA(t) = exp((A_H - 1) t / τ)` solves the transient ODE and
diverges exponentially to `+∞`. -/
theorem insecure_HH_blowup {τ AH : ℝ} (hτ : 0 < τ) (hAH : 1 < AH) :
    ∃ vAB vBA : ℝ → ℝ,
      IsLinearTransient τ AH AH 0 0 vAB vBA ∧
      vAB 0 = 1 ∧ vBA 0 = 1 ∧
      Tendsto vAB atTop atTop := by
  let v : ℝ → ℝ := fun t ↦ Real.exp ((AH - 1) * t / τ)
  refine ⟨v, v, ?_, by simp [v], by simp [v], ?_⟩
  · intro t
    have hlin : HasDerivAt (fun s ↦ (AH - 1) * s / τ) ((AH - 1) / τ) t := by
      simpa using (((hasDerivAt_id t).const_mul (AH - 1)).div_const τ)
    have hdv : HasDerivAt v (Real.exp ((AH - 1) * t / τ) * ((AH - 1) / τ)) t := hlin.exp
    have hrhs : Real.exp ((AH - 1) * t / τ) * ((AH - 1) / τ) =
        linearTransientRHS τ AH (v t) (v t) 0 := by
      simp only [linearTransientRHS, v]
      ring
    rw [hrhs] at hdv
    exact ⟨hdv, hdv⟩
  · have hpos : 0 < (AH - 1) / τ := div_pos (by linarith) hτ
    have hlin : Tendsto (fun t : ℝ ↦ ((AH - 1) / τ) * t) atTop atTop :=
      Tendsto.const_mul_atTop hpos tendsto_id
    have hEq : v = Real.exp ∘ (fun t : ℝ ↦ ((AH - 1) / τ) * t) := by
      funext t
      simp only [v, Function.comp_apply]
      congr 1
      ring
    rw [hEq]
    exact Real.tendsto_exp_atTop.comp hlin

/-- Positive-feedback instability of `LL` when `A_H > 1` (Section 2.2): even with zero thermal
noise, the antisymmetric mode `(exp((A_H - 1) t / τ), -exp((A_H - 1) t / τ))` solves the transient
ODE and diverges exponentially. -/
theorem insecure_LL_blowup {τ AH : ℝ} (hτ : 0 < τ) (hAH : 1 < AH) :
    ∃ vAB vBA : ℝ → ℝ,
      IsLinearTransient τ (-AH) (-AH) 0 0 vAB vBA ∧
      vAB 0 = 1 ∧ vBA 0 = -1 ∧
      Tendsto vAB atTop atTop := by
  let v : ℝ → ℝ := fun t ↦ Real.exp ((AH - 1) * t / τ)
  refine ⟨v, fun t ↦ -v t, ?_, by simp [v], by simp [v], ?_⟩
  · intro t
    have hlin : HasDerivAt (fun s ↦ (AH - 1) * s / τ) ((AH - 1) / τ) t := by
      simpa using (((hasDerivAt_id t).const_mul (AH - 1)).div_const τ)
    have hdv : HasDerivAt v (Real.exp ((AH - 1) * t / τ) * ((AH - 1) / τ)) t := hlin.exp
    have hrhs1 : Real.exp ((AH - 1) * t / τ) * ((AH - 1) / τ) =
        linearTransientRHS τ (-AH) (v t) (-v t) 0 := by
      simp only [linearTransientRHS, v]; ring
    have hrhs2 : -(Real.exp ((AH - 1) * t / τ) * ((AH - 1) / τ)) =
        linearTransientRHS τ (-AH) (-v t) (v t) 0 := by
      simp only [linearTransientRHS, v]; ring
    exact ⟨hrhs1 ▸ hdv, hrhs2 ▸ hdv.neg⟩
  · have hpos : 0 < (AH - 1) / τ := div_pos (by linarith) hτ
    have hlin : Tendsto (fun t : ℝ ↦ ((AH - 1) / τ) * t) atTop atTop :=
      Tendsto.const_mul_atTop hpos tendsto_id
    have hEq : v = Real.exp ∘ (fun t : ℝ ↦ ((AH - 1) / τ) * t) := by
      funext t
      simp only [v, Function.comp_apply]
      congr 1
      ring
    rw [hEq]
    exact Real.tendsto_exp_atTop.comp hlin

/-! ### 3. Noise-Independent Phase-Plane Chirality and Transient Recovery -/

/-- Phase-plane chirality (velocity–acceleration cross product)
`v̇_AB(t) v̈_BA(t) - v̇_BA(t) v̈_AB(t)` observable solely from the exposed wires `(v_AB, v_BA)`. -/
noncomputable def transientChirality (vAB vBA : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv vAB t * deriv (deriv vBA) t - deriv vBA t * deriv (deriv vAB) t

/-- Eve's deterministic key-bit classifier from observed transient chirality: negative chirality
decodes to `HL` (`true`), positive chirality decodes to `LH` (`false`). -/
noncomputable def eveTransientBit (chi : ℝ) : Bool :=
  decide (chi < 0)

/-- Exact chirality identity: for any frozen-noise linear transient `(v_AB, v_BA)`, the unknown
noise `(u₁, u₂)` cancels completely upon differentiation, leaving
`τ · transientChirality(t) = A₂ v̇_AB(t)² - A₁ v̇_BA(t)²`. -/
theorem transientChirality_eq {τ A1 A2 u1 u2 : ℝ} (hτ : 0 < τ)
    {vAB vBA : ℝ → ℝ} (h : IsLinearTransient τ A1 A2 u1 u2 vAB vBA) (t : ℝ) :
    τ * transientChirality vAB vBA t =
      A2 * (deriv vAB t) ^ 2 - A1 * (deriv vBA t) ^ 2 := by
  have hτ' : τ ≠ 0 := ne_of_gt hτ
  have hdAB : deriv vAB = fun s ↦ linearTransientRHS τ A1 (vAB s) (vBA s) u1 := by
    funext s; exact (h s).1.deriv
  have hdBA : deriv vBA = fun s ↦ linearTransientRHS τ A2 (vBA s) (vAB s) u2 := by
    funext s; exact (h s).2.deriv
  have hddAB : HasDerivAt (deriv vAB) ((-deriv vAB t + A1 * deriv vBA t) / τ) t := by
    have h1 := (((h t).1.neg.add ((h t).2.const_mul A1)).add_const u1).div_const τ
    have hfn : deriv vAB = fun x ↦ ((-vAB + fun y ↦ A1 * vBA y) x + u1) / τ := by
      rw [hdAB]
      funext s
      simp [linearTransientRHS]
    rw [hfn]
    refine h1.congr_deriv ?_
    rw [hdBA]
    simp [linearTransientRHS]
  have hddBA : HasDerivAt (deriv vBA) ((-deriv vBA t + A2 * deriv vAB t) / τ) t := by
    have h1 := (((h t).2.neg.add ((h t).1.const_mul A2)).add_const u2).div_const τ
    have hfn : deriv vBA = fun x ↦ ((-vBA + fun y ↦ A2 * vAB y) x + u2) / τ := by
      rw [hdBA]
      funext s
      simp [linearTransientRHS]
    rw [hfn]
    refine h1.congr_deriv ?_
    rw [hdAB]
    simp [linearTransientRHS]
  rw [transientChirality, hddAB.deriv, hddBA.deriv]
  field_simp [hτ']
  ring

/-- In any non-equilibrium frozen-noise transient of `LH`, chirality is strictly positive,
independent of the unknown thermal noise `(u₁, u₂)`. -/
theorem transientChirality_LH_pos {τ AH u1 u2 : ℝ} (hτ : 0 < τ) (hAH : 0 < AH)
    {vAB vBA : ℝ → ℝ} (h : IsLinearTransient τ (-AH) AH u1 u2 vAB vBA) {t : ℝ}
    (hNeq : deriv vAB t ≠ 0 ∨ deriv vBA t ≠ 0) :
    0 < transientChirality vAB vBA t := by
  have hEq := transientChirality_eq hτ h t
  have hsum : 0 < (deriv vAB t) ^ 2 + (deriv vBA t) ^ 2 := by
    rcases hNeq with hA | hB
    · linarith [sq_pos_of_ne_zero hA, sq_nonneg (deriv vBA t)]
    · linarith [sq_pos_of_ne_zero hB, sq_nonneg (deriv vAB t)]
  have hprod : 0 < τ * transientChirality vAB vBA t := by
    rw [hEq]
    nlinarith
  nlinarith

/-- In any non-equilibrium frozen-noise transient of `HL`, chirality is strictly negative,
independent of the unknown thermal noise `(u₁, u₂)`. -/
theorem transientChirality_HL_neg {τ AH u1 u2 : ℝ} (hτ : 0 < τ) (hAH : 0 < AH)
    {vAB vBA : ℝ → ℝ} (h : IsLinearTransient τ AH (-AH) u1 u2 vAB vBA) {t : ℝ}
    (hNeq : deriv vAB t ≠ 0 ∨ deriv vBA t ≠ 0) :
    transientChirality vAB vBA t < 0 := by
  have hEq := transientChirality_eq hτ h t
  have hsum : 0 < (deriv vAB t) ^ 2 + (deriv vBA t) ^ 2 := by
    rcases hNeq with hA | hB
    · linarith [sq_pos_of_ne_zero hA, sq_nonneg (deriv vBA t)]
    · linarith [sq_pos_of_ne_zero hB, sq_nonneg (deriv vAB t)]
  have hprod : τ * transientChirality vAB vBA t < 0 := by
    rw [hEq]
    nlinarith
  nlinarith

/-- Complete transient key-bit recovery by Eve (Section 3.3): for any `τ > 0`, `A_H > 0`, any
unknown frozen noise `(u₁, u₂)`, and any non-equilibrium secure transient `(v_AB, v_BA)`, Eve's
classifier `eveTransientBit` recovers the exact shared key bit `s.keyBit` with certainty. -/
theorem eveTransientBit_recovers_keyBit {τ AH u1 u2 : ℝ} (hτ : 0 < τ) (hAH : 0 < AH)
    {s : Situation} (hs : s.isSecure = true)
    {vAB vBA : ℝ → ℝ}
    (h : IsLinearTransient τ (gainOfChoice AH s.1) (gainOfChoice AH s.2) u1 u2 vAB vBA)
    {t : ℝ} (hNeq : deriv vAB t ≠ 0 ∨ deriv vBA t ≠ 0) :
    eveTransientBit (transientChirality vAB vBA t) = s.keyBit := by
  rcases (Situation.isSecure_iff s).mp hs with rfl | rfl
  · simp only [gainOfChoice_low, gainOfChoice_high] at h
    have hpos := transientChirality_LH_pos hτ hAH h hNeq
    simp [eveTransientBit, not_lt.mpr (le_of_lt hpos)]
  · simp only [gainOfChoice_low, gainOfChoice_high] at h
    have hneg := transientChirality_HL_neg hτ hAH h hNeq
    simp [eveTransientBit, hneg]

/-- Non-vacuity witness for transient recovery: at `τ = 1`, `A_H = 1 / 5`, noise `(u₁, u₂) =
(1, 0)`, starting from `(v₀, w₀) = (0, 0)`, both the `LH` and `HL` spirals solve the transient ODE
with nonzero initial velocity, giving opposite-signed chiralities `+1 / 5` and `-1 / 5`. -/
theorem transientRecovery_nonvacuous :
    ∃ (vLH wLH vHL wHL : ℝ → ℝ),
      IsLinearTransient 1 (-(1 / 5)) (1 / 5) 1 0 vLH wLH ∧
      IsLinearTransient 1 (1 / 5) (-(1 / 5)) 1 0 vHL wHL ∧
      eveTransientBit (transientChirality vLH wLH 0) = false ∧
      eveTransientBit (transientChirality vHL wHL 0) = true := by
  refine ⟨secureTransientA 1 (1 / 5) 1 1 0 0 0, secureTransientB 1 (1 / 5) 1 1 0 0 0,
    secureTransientA 1 (1 / 5) (-1) 1 0 0 0, secureTransientB 1 (1 / 5) (-1) 1 0 0 0,
    ?_, ?_, ?_, ?_⟩
  · simpa using secureTransient_solves (τ := 1) (AH := 1 / 5) (sgn := 1)
      (u1 := 1) (u2 := 0) (v0 := 0) (w0 := 0) (by norm_num) (by norm_num)
  · simpa using secureTransient_solves (τ := 1) (AH := 1 / 5) (sgn := -1)
      (u1 := 1) (u2 := 0) (v0 := 0) (w0 := 0) (by norm_num) (by norm_num)
  · have hLH : IsLinearTransient 1 (-(1 / 5)) (1 / 5) 1 0
        (secureTransientA 1 (1 / 5) 1 1 0 0 0) (secureTransientB 1 (1 / 5) 1 1 0 0 0) := by
      simpa using secureTransient_solves (τ := 1) (AH := 1 / 5) (sgn := 1)
        (u1 := 1) (u2 := 0) (v0 := 0) (w0 := 0) (by norm_num) (by norm_num)
    have hinit := secureTransient_initial 1 (1 / 5) 1 1 0 0 0
    have hd0 : deriv (secureTransientA 1 (1 / 5) 1 1 0 0 0) 0 = 1 := by
      rw [(hLH 0).1.deriv, linearTransientRHS, hinit.1, hinit.2]
      norm_num
    have hpos := transientChirality_LH_pos (by norm_num) (by norm_num) hLH
      (Or.inl (by rw [hd0]; norm_num))
    simp only [eveTransientBit, decide_eq_false_iff_not, not_lt]
    exact le_of_lt hpos
  · have hHL : IsLinearTransient 1 (1 / 5) (-(1 / 5)) 1 0
        (secureTransientA 1 (1 / 5) (-1) 1 0 0 0) (secureTransientB 1 (1 / 5) (-1) 1 0 0 0) := by
      simpa using secureTransient_solves (τ := 1) (AH := 1 / 5) (sgn := -1)
        (u1 := 1) (u2 := 0) (v0 := 0) (w0 := 0) (by norm_num) (by norm_num)
    have hinit := secureTransient_initial 1 (1 / 5) (-1) 1 0 0 0
    have hd0 : deriv (secureTransientA 1 (1 / 5) (-1) 1 0 0 0) 0 = 1 := by
      rw [(hHL 0).1.deriv, linearTransientRHS, hinit.1, hinit.2]
      norm_num
    have hneg := transientChirality_HL_neg (by norm_num) (by norm_num) hHL
      (Or.inl (by rw [hd0]; norm_num))
    simp only [eveTransientBit, decide_eq_true_eq]
    exact hneg

/-- Eve's transient chirality readout evaluated on the concrete ODE trajectory
`(secureTransientA, secureTransientB)` for a secure situation `s` (at `τ = 1`, `A_H = 1 / 5`,
frozen noise `(1, 0)`, initial wire voltages `(0, 0)`). -/
noncomputable def odeTransientReadout (s : Situation) : Bool :=
  let sgn : ℝ := if s.keyBit then -1 else 1
  eveTransientBit (transientChirality
    (secureTransientA 1 (1 / 5) sgn 1 0 0 0)
    (secureTransientB 1 (1 / 5) sgn 1 0 0 0) 0)

/-- The concrete ODE chirality readout recovers `s.keyBit` on every secure situation `s`. -/
theorem odeTransientReadout_eq_keyBit {s : Situation} (hs : s.isSecure = true) :
    odeTransientReadout s = s.keyBit := by
  rcases (Situation.isSecure_iff s).mp hs with rfl | rfl
  · have hLH : IsLinearTransient 1 (-(1 / 5)) (1 / 5) 1 0
        (secureTransientA 1 (1 / 5) 1 1 0 0 0) (secureTransientB 1 (1 / 5) 1 1 0 0 0) := by
      simpa using secureTransient_solves (τ := 1) (AH := 1 / 5) (sgn := 1)
        (u1 := 1) (u2 := 0) (v0 := 0) (w0 := 0) (by norm_num) (by norm_num)
    have hinit := secureTransient_initial 1 (1 / 5) 1 1 0 0 0
    have hd0 : deriv (secureTransientA 1 (1 / 5) 1 1 0 0 0) 0 = 1 := by
      rw [(hLH 0).1.deriv, linearTransientRHS, hinit.1, hinit.2]
      norm_num
    have hpos := transientChirality_LH_pos (by norm_num) (by norm_num) hLH
      (Or.inl (by rw [hd0]; norm_num))
    simp only [odeTransientReadout, Situation.keyBit_low, Bool.false_eq_true, ↓reduceIte,
      eveTransientBit, decide_eq_false_iff_not, not_lt]
    exact le_of_lt hpos
  · have hHL : IsLinearTransient 1 (1 / 5) (-(1 / 5)) 1 0
        (secureTransientA 1 (1 / 5) (-1) 1 0 0 0) (secureTransientB 1 (1 / 5) (-1) 1 0 0 0) := by
      simpa using secureTransient_solves (τ := 1) (AH := 1 / 5) (sgn := -1)
        (u1 := 1) (u2 := 0) (v0 := 0) (w0 := 0) (by norm_num) (by norm_num)
    have hinit := secureTransient_initial 1 (1 / 5) (-1) 1 0 0 0
    have hd0 : deriv (secureTransientA 1 (1 / 5) (-1) 1 0 0 0) 0 = 1 := by
      rw [(hHL 0).1.deriv, linearTransientRHS, hinit.1, hinit.2]
      norm_num
    have hneg := transientChirality_HL_neg (by norm_num) (by norm_num) hHL
      (Or.inl (by rw [hd0]; norm_num))
    simp only [odeTransientReadout, Situation.keyBit_high, ↓reduceIte,
      eveTransientBit, decide_eq_true_eq]
    exact hneg

/-! ### 4. Information-Theoretic and Key-Exchange Break in Transient Situations -/

/-- When Eve observes the ODE transient chirality readout `odeTransientReadout`, the mutual
information between the shared key bit and Eve's observation jumps from `0` to `1` full bit
(total leakage, Section 3.3). -/
theorem transient_mutualInfo_eq_one :
    Cslib.Probability.PMF.mutualInfo
      (secureSituationPMF.map fun s ↦ (s.keyBit, odeTransientReadout s)) = 1 := by
  have heq : (secureSituationPMF.map fun s ↦ (s.keyBit, odeTransientReadout s)) =
      (secureSituationPMF.map fun s ↦ (s.keyBit, s.keyBit)) := by
    rw [secureSituationPMF_eq, PMF.map_comp, PMF.map_comp]
    congr 1
    funext b
    cases b
    · simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte,
        odeTransientReadout_eq_keyBit (show Situation.LH.isSecure = true by rfl)]
    · simp only [Function.comp_apply, ↓reduceIte,
        odeTransientReadout_eq_keyBit (show Situation.HL.isSecure = true by rfl)]
  rw [heq, Cslib.Probability.PMF.mutualInfo_map]
  have hdiag : Cslib.Probability.PMF.entropy
      (secureSituationPMF.map fun s ↦ (s.keyBit, s.keyBit)) =
      Cslib.Probability.PMF.entropy (secureSituationPMF.map Situation.keyBit) := by
    refine Cslib.Probability.PMF.entropy_map_eq_of_comp secureSituationPMF
      (e := fun k : Bool ↦ (k, k)) (fun _ _ h ↦ (Prod.mk.inj h).1) ?_
    intro s _
    rfl
  rw [hdiag, entropy_secureKeyBit]
  ring

/-- In transient situations, Eve's conditional entropy about the shared key bit given the ODE
chirality readout drops from `1` bit to `0` bits (Section 3.3, contrasting with the steady-state
`1`-bit uncertainty). -/
theorem transient_conditionalEntropy_eq_zero :
    Cslib.Probability.PMF.conditionalEntropy
      (secureSituationPMF.map fun s ↦ (odeTransientReadout s, s.keyBit)) = 0 := by
  have heq : (secureSituationPMF.map fun s ↦ (odeTransientReadout s, s.keyBit)) =
      (secureSituationPMF.map fun s ↦ (s.keyBit, odeTransientReadout s)) := by
    rw [secureSituationPMF_eq, PMF.map_comp, PMF.map_comp]
    congr 1
    funext b
    cases b
    · simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte,
        odeTransientReadout_eq_keyBit (show Situation.LH.isSecure = true by rfl)]
    · simp only [Function.comp_apply, ↓reduceIte,
        odeTransientReadout_eq_keyBit (show Situation.HL.isSecure = true by rfl)]
  rw [heq]
  have hmi := Cslib.Probability.PMF.mutualInfo_eq_entropy_map_snd_sub_conditionalEntropy
    (secureSituationPMF.map fun s ↦ (s.keyBit, odeTransientReadout s))
  have hsnd : (secureSituationPMF.map fun s ↦ (s.keyBit, odeTransientReadout s)).map Prod.snd =
      secureSituationPMF.map Situation.keyBit := by
    rw [secureSituationPMF_eq, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    congr 1
    funext b
    cases b
    · simp only [Function.comp_apply, Bool.false_eq_true, ↓reduceIte,
        odeTransientReadout_eq_keyBit (show Situation.LH.isSecure = true by rfl)]
    · simp only [Function.comp_apply, ↓reduceIte,
        odeTransientReadout_eq_keyBit (show Situation.HL.isSecure = true by rfl)]
  rw [hsnd, entropy_secureKeyBit, transient_mutualInfo_eq_one] at hmi
  linarith

/-- Maximum statistical distance (`1`) between Eve's ODE transient chirality readouts under `LH`
and `HL` (contrasting with statistical distance `0` in steady state). -/
theorem transient_statDist_eq_one :
    dist (PMF.pure (odeTransientReadout Situation.LH))
      (PMF.pure (odeTransientReadout Situation.HL)) = 1 := by
  rw [odeTransientReadout_eq_keyBit (show Situation.LH.isSecure = true by rfl),
    odeTransientReadout_eq_keyBit (show Situation.HL.isSecure = true by rfl)]
  apply Cslib.Probability.PMF.dist_eq_one_of_disjoint_support
  simp

/-- Builds the `Cslib.Crypto.KeyExchange.Outcome` for a sequence of secure bit situations when Eve
additionally observes the ODE transient chirality readout `odeTransientReadout` on each round. -/
noncomputable def transientOutcomeOfSituations (sits : List Situation) :
    KeyExchange.Outcome (List Bool) (fun _ ↦ List Bool) where
  transcript := sits.map odeTransientReadout
  aliceKey := sits.map fun s ↦
    Situation.keyBit (s.1, aliceDecodePartner s.1 (crossCorrSignOfSituation s))
  bobKey := sits.map fun s ↦
    Situation.keyBit (bobDecodePartner s.2 (crossCorrSignOfSituation s), s.2)

private theorem transientOutcomeOfSituations_situationsOfBits (bits : List Bool) :
    transientOutcomeOfSituations (situationsOfBits bits) =
      { transcript := bits
        aliceKey := bits
        bobKey := bits } := by
  induction bits with
  | nil => simp [transientOutcomeOfSituations]
  | cons b bs ih =>
    have hLH := odeTransientReadout_eq_keyBit (show Situation.LH.isSecure = true by rfl)
    have hHL := odeTransientReadout_eq_keyBit (show Situation.HL.isSecure = true by rfl)
    cases b <;>
      simpa [transientOutcomeOfSituations, hLH, hHL] using ih

/-- Execution of `n` rounds of the cold-resistor key exchanger when Eve observes each round's
non-equilibrium ODE transient chirality readout `odeTransientReadout`. -/
noncomputable def transientExecute (n : ℕ) :
    PMF (KeyExchange.Outcome (List Bool) (fun _ ↦ List Bool)) :=
  (Cslib.BitString.uniformList n).map fun bits ↦
    transientOutcomeOfSituations (situationsOfBits bits)

/-- The `n`-bit cold-resistor key exchanger in the transient-leakage regime, packaged as a
`Cslib.Crypto.KeyExchange`. -/
noncomputable def transientKeyExchange :
    KeyExchange (List Bool) (fun _ ↦ List Bool) where
  execute := transientExecute

/-- Even in the transient regime, honest Alice and Bob still agree on the key. -/
theorem transientKeyExchange_correct : transientKeyExchange.Correct := by
  intro n outcome hout
  change outcome ∈ (transientExecute n).support at hout
  rw [transientExecute, PMF.mem_support_map_iff] at hout
  rcases hout with ⟨bits, _, rfl⟩
  rw [transientOutcomeOfSituations_situationsOfBits]

/-- Explicit deterministic eavesdropper exploiting the transient chirality leak: checks whether
the candidate key matches the transient-recovered transcript bitstring. -/
def transientEavesdropper :
    KeyExchange.Eavesdropper (List Bool) (fun _ ↦ List Bool) :=
  fun _ view ↦ pure (view.transcript == view.key)

/-- `transientEavesdropper` is a strict PPT eavesdropper in `Cslib.Crypto.KeyExchange`. -/
theorem transientEavesdropper_isPPT :
    KeyExchange.Eavesdropper.IsPPT Turing.MultiTapeTM.encBits
      (fun _ ↦ Turing.MultiTapeTM.encBits) transientEavesdropper := by
  unfold KeyExchange.Eavesdropper.IsPPT transientEavesdropper
  have hview : Turing.MultiTapeTM.ComputableInPolyTime
      (fun input : ℕ × KeyExchange.View (List Bool) (fun _ ↦ List Bool) ↦ input.2)
      (KeyExchange.encEavInput Turing.MultiTapeTM.encBits (fun _ ↦ Turing.MultiTapeTM.encBits))
      (KeyExchange.encView Turing.MultiTapeTM.encBits (fun _ ↦ Turing.MultiTapeTM.encBits)) :=
    Turing.MultiTapeTM.ComputableInPolyTime.snd _ _
  have htr : Turing.MultiTapeTM.ComputableInPolyTime
      (fun input : ℕ × KeyExchange.View (List Bool) (fun _ ↦ List Bool) ↦ input.2.transcript)
      (KeyExchange.encEavInput Turing.MultiTapeTM.encBits (fun _ ↦ Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.fst _ _).comp hview
  have hkey : Turing.MultiTapeTM.ComputableInPolyTime
      (fun input : ℕ × KeyExchange.View (List Bool) (fun _ ↦ List Bool) ↦ input.2.key)
      (KeyExchange.encEavInput Turing.MultiTapeTM.encBits (fun _ ↦ Turing.MultiTapeTM.encBits))
      Turing.MultiTapeTM.encBits :=
    (Turing.MultiTapeTM.ComputableInPolyTime.snd _ _).comp hview
  exact (Turing.MultiTapeTM.ComputableInPolyTime.beq htr hkey).isPPTOn

private theorem uniformList_apply_eq (n : ℕ) (t : List Bool) (ht : t.length = n) :
    Cslib.BitString.uniformList n t = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  induction n generalizing t with
  | zero =>
    cases t with
    | nil => simp [Cslib.BitString.uniformList_zero]
    | cons _ _ => simp at ht
  | succ n ih =>
    cases t with
    | nil => simp at ht
    | cons b bs =>
      have hbs : bs.length = n := by simpa using ht
      rw [Cslib.BitString.uniformList_succ, PMF.bind_apply, tsum_eq_single b]
      · simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
        rw [PMF.map_apply, tsum_eq_single bs]
        · simp only [↓reduceIte, ih bs hbs, pow_succ']
          rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        · intro k hk
          have hcons : b :: bs ≠ b :: k := fun h ↦ hk (List.cons.inj h).2.symm
          simp [hcons]
      · intro b' hb'
        have hzero : ((Cslib.BitString.uniformList n).map (List.cons b')) (b :: bs) = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro k
          have hcons : b :: bs ≠ b' :: k := fun h ↦ hb' (List.cons.inj h).1.symm
          simp [hcons]
        simp [hzero]

private theorem uniformList_eq_prob (n : ℕ) (t : List Bool) (ht : t.length = n) :
    ((Cslib.BitString.uniformList n).map (fun k ↦ t == k)) true =
      ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  rw [PMF.map_apply, tsum_eq_single t]
  · simp [uniformList_apply_eq n t ht]
  · intro k hk
    have hne : (t == k) = false := beq_false_of_ne (Ne.symm hk)
    simp [hne]

/-- Exact distinguishing advantage of `transientEavesdropper`: `1 - (1 / 2)ⁿ` at security
parameter `n` (`1` acceptance probability in the real game versus `2⁻ⁿ` in the ideal game). -/
theorem transientEavesdropper_advantage (n : ℕ) :
    (Game.advantage
      (transientKeyExchange.realGame transientEavesdropper n)
      (transientKeyExchange.idealGame (fun k _ ↦ Cslib.BitString.uniformList k)
        transientEavesdropper n) : ℝ) = 1 - (2 : ℝ)⁻¹ ^ n := by
  have hReal :
      transientKeyExchange.realGame transientEavesdropper n = PMF.pure true := by
    simp only [KeyExchange.realGame, Game.withSetup, KeyExchange.realView, transientKeyExchange,
      transientExecute, transientEavesdropper, Cslib.Probability.PMF.monad_bind_eq_bind,
      Cslib.Probability.PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def,
      Cslib.ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      transientOutcomeOfSituations_situationsOfBits, beq_self_eq_true, PMF.bind_const]
  have hIdealTrue :
      (transientKeyExchange.idealGame (fun k _ ↦ Cslib.BitString.uniformList k)
        transientEavesdropper n) true = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
    simp only [KeyExchange.idealGame, Game.withSetup, KeyExchange.idealView, transientKeyExchange,
      transientExecute, transientEavesdropper, Cslib.Probability.PMF.monad_bind_eq_bind,
      Cslib.Probability.PMF.monad_pure_eq_pure, PMF.bind_map, Function.comp_def,
      Cslib.ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind,
      transientOutcomeOfSituations_situationsOfBits]
    have hinner :
        ((Cslib.BitString.uniformList n).bind fun t ↦
          (Cslib.BitString.uniformList n).bind fun k ↦ PMF.pure (t == k)) true =
        ∑' t, Cslib.BitString.uniformList n t * ((2 : ℝ≥0∞) ^ n)⁻¹ := by
      rw [PMF.bind_apply]
      refine tsum_congr fun t ↦ ?_
      by_cases ht : t ∈ (Cslib.BitString.uniformList n).support
      · have hlen := Cslib.BitString.length_of_mem_support_uniformList ht
        have hmap : ((Cslib.BitString.uniformList n).bind fun k ↦ PMF.pure (t == k)) true =
            ((Cslib.BitString.uniformList n).map fun k ↦ t == k) true := by
          rw [← PMF.bind_pure_comp]
          rfl
        rw [hmap, uniformList_eq_prob n t hlen]
      · have h0 : Cslib.BitString.uniformList n t = 0 := by
          simpa [PMF.mem_support_iff] using ht
        simp [h0]
    rw [hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  rw [hReal, Game.coe_advantage_pure_true_left, hIdealTrue, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, inv_pow]

/-- Formal crackability in the transient regime (Abstract and Section 3.3): the transient-leaking
cold-resistor key exchanger is NOT `EavSecureBits` secure. -/
theorem not_transientKeyExchange_eavSecureBits :
    ¬ transientKeyExchange.EavSecureBits Turing.MultiTapeTM.encBits := by
  intro hsec
  have hneg : Negligible (fun n ↦ Game.advantage
      (transientKeyExchange.realGame transientEavesdropper n)
      (transientKeyExchange.idealGame (fun k _ ↦ Cslib.BitString.uniformList k)
        transientEavesdropper n)) :=
    hsec transientEavesdropper transientEavesdropper_isPPT
  rw [Cslib.Crypto.negligible_iff] at hneg
  obtain ⟨m, hm⟩ := hneg 0 (1 / 2) (by norm_num)
  have hle : max m 1 ≥ m := le_max_left m 1
  have hge1 : 1 ≤ max m 1 := le_max_right m 1
  have hlt := hm (max m 1) hle
  simp only [pow_zero, one_mul] at hlt
  have hltR : (Game.advantage
      (transientKeyExchange.realGame transientEavesdropper (max m 1))
      (transientKeyExchange.idealGame (fun k _ ↦ Cslib.BitString.uniformList k)
        transientEavesdropper (max m 1)) : ℝ) < 1 / 2 := by
    exact_mod_cast hlt
  rw [transientEavesdropper_advantage] at hltR
  have hpow : (2 : ℝ)⁻¹ ^ (max m 1) ≤ (2 : ℝ)⁻¹ ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hge1
  norm_num at hpow
  linarith

end Papers.arxiv_2110_01137

end
