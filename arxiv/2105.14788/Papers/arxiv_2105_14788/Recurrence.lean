module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qing Zhou, Songfeng Lu, "Hash function
   based on controlled alternate quantum walks with memory", arXiv:2105.14788,
   https://arxiv.org/abs/2105.14788. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14788.Hash
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Basis Actions and Classical Amplitude Recurrences for CQWM

This module formalizes the algebraic derivations in Section 5.1 (`main.tex:451-528`,
Equations (14)–(21)) of Qing Zhou and Songfeng Lu, *Hash function based on controlled alternate
quantum walks with memory* (`arXiv:2105.14788`).

## Main definitions

- `Papers.arxiv_2105_14788.qw1mRecurrence`: one-step QW1M amplitude recurrence (Equation (18)).
- `Papers.arxiv_2105_14788.qw2mRecurrence`: one-step QW2M amplitude recurrence (Equation (21)).
- `Papers.arxiv_2105_14788.qw1mRecurrenceReal`, `qw2mRecurrenceReal`,
  `initialAmpReal`, `classicalWalkSimReal`: real-valued classical amplitude simulation matching
  the quantum evolution of QHFM.

## Main results

- `Papers.arxiv_2105_14788.state_eq_sum_ket`: 2-term amplitude expansion (Equation (14)).
- `Papers.arxiv_2105_14788.generalCoinOp_toEuclideanLin_ket`,
  `Papers.arxiv_2105_14788.generalCoinOp_toEuclideanLin_ket_arith`,
  `Papers.arxiv_2105_14788.generalCoinOp_fourTerm_action`: action of an arbitrary $2 \times 2$
  coin operator on 4-term and 2-term basis kets (Equations (15), (16), and (19)).
- `Papers.arxiv_2105_14788.qw1m_component_actions`,
  `Papers.arxiv_2105_14788.qw2m_component_actions`: one-step basis actions of $U^{(0)}$ and
  $U^{(1)}$ (Equations (17) and (20)).
- `Papers.arxiv_2105_14788.qw1m_amplitude_recurrence`,
  `Papers.arxiv_2105_14788.qw2m_amplitude_recurrence`: exact equivalence of $U^{(0)}$ and
  $U^{(1)}$ with the local 2-term recurrences (Equations (18) and (21)).
- `Papers.arxiv_2105_14788.qw1mRecurrence_single_neighbor`,
  `Papers.arxiv_2105_14788.qw2mRecurrence_single_neighbor`: single-neighbor locality
  (`main.tex:488`).
- `Papers.arxiv_2105_14788.classicalWalkSimReal_eq_finalState`,
  `Papers.arxiv_2105_14788.nodeProb_eq_sum_classicalWalkSimReal_sq`: exact agreement between
  the real classical recurrence simulation and the Hilbert-space evolution `U_{msg} |ψ₀⟩`.
-/

public section

namespace Papers.arxiv_2105_14788

/-! ### Amplitude expansion (Equation (14)) and coin action (Equations (15), (16), (19)) -/

/-- Amplitude expansion `|ψ⟩ = ∑_{x, j} A^{x, j} |x, j⟩` (`main.tex:454`, Equation (14)). -/
theorem state_eq_sum_ket (n : ℕ) [NeZero n] (ψ : EuclideanSpace ℂ (ZMod n × Fin 8)) :
    ψ = ∑ x : ZMod n, ∑ j : Fin 8, ψ.ofLp (x, j) • Cslib.Quantum.ket (x, j) := by
  rw [← Fintype.sum_prod_type (f := fun p : ZMod n × Fin 8 ↦ ψ.ofLp p • Cslib.Quantum.ket p)]
  exact (Cslib.Quantum.sum_smul_ket ψ).symm

/-- Action of `I_{4n} ⊗ [[a, b], [c, d]]` on a 2-term basis state `|x, j⟩` (`main.tex:469-474`,
Equations (16) and (19)). -/
theorem generalCoinOp_toEuclideanLin_ket (n : ℕ) [NeZero n] (a b c d : ℂ) (x : ZMod n)
    (j : Fin 8) :
    (generalCoinOp n (generalCoinMatrix a b c d)).toEuclideanLin (Cslib.Quantum.ket (x, j)) =
      if j.val % 2 = 0 then
        a • Cslib.Quantum.ket (x, j) + c • Cslib.Quantum.ket (x, j + 1)
      else
        b • Cslib.Quantum.ket (x, j - 1) + d • Cslib.Quantum.ket (x, j) := by
  ext ⟨y, i⟩
  rw [toEuclideanLin_ket_apply, generalCoinOp_apply]
  by_cases hxy : y = x
  · subst hxy
    fin_cases j <;> fin_cases i <;>
      simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply]
  · split_ifs <;>
      simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, hxy]

/-- Arithmetic form of Equations (16) and (19) (`main.tex:471-472, 501-502`):
`[(j mod 2) ⊕ 1](a |x, j⟩ + c |x, j+1⟩) + (j mod 2)(b |x, j-1⟩ + d |x, j⟩)`. -/
theorem generalCoinOp_toEuclideanLin_ket_arith (n : ℕ) [NeZero n] (a b c d : ℂ) (x : ZMod n)
    (j : Fin 8) :
    (generalCoinOp n (generalCoinMatrix a b c d)).toEuclideanLin (Cslib.Quantum.ket (x, j)) =
      (((j.val % 2 + 1) % 2 : ℕ) : ℂ) •
          (a • Cslib.Quantum.ket (x, j) + c • Cslib.Quantum.ket (x, j + 1)) +
        ((j.val % 2 : ℕ) : ℂ) •
          (b • Cslib.Quantum.ket (x, j - 1) + d • Cslib.Quantum.ket (x, j)) := by
  rw [generalCoinOp_toEuclideanLin_ket]
  have hmod : j.val % 2 = 0 ∨ j.val % 2 = 1 := Nat.mod_two_eq_zero_or_one j.val
  rcases hmod with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Four-term coin action Equation (15) (`main.tex:461-466`) via `internalStateEquiv`. -/
theorem generalCoinOp_fourTerm_action (n : ℕ) [NeZero n] (a b c d : ℂ) (x : ZMod n)
    (s : InternalState) :
    (generalCoinOp n (generalCoinMatrix a b c d)).toEuclideanLin
        (Cslib.Quantum.ket (x, internalStateEquiv s)) =
      (((1 + s.coin).val : ℕ) : ℂ) •
          (a • Cslib.Quantum.ket (x, internalStateEquiv ⟨s.dr2, s.dr1, 0⟩) +
            c • Cslib.Quantum.ket (x, internalStateEquiv ⟨s.dr2, s.dr1, 1⟩)) +
        ((s.coin.val : ℕ) : ℂ) •
          (b • Cslib.Quantum.ket (x, internalStateEquiv ⟨s.dr2, s.dr1, 0⟩) +
            d • Cslib.Quantum.ket (x, internalStateEquiv ⟨s.dr2, s.dr1, 1⟩)) := by
  rw [generalCoinOp_toEuclideanLin_ket]
  rcases s with ⟨dr2, dr1, coin⟩
  fin_cases dr2 <;> fin_cases dr1 <;> fin_cases coin <;>
    simp [internalStateEquiv_mk]

/-! ### Component actions of `U^{(0)}` and `U^{(1)}` (Equations (17) and (20)) -/

private theorem generalStepOp_toEuclideanLin_ket_step (n : ℕ) [NeZero n] (a b c d : ℂ)
    (bit : Bool) (x : ZMod n) (j : Fin 8) :
    (generalStepOp n (generalCoinMatrix a b c d) bit).toEuclideanLin (Cslib.Quantum.ket (x, j)) =
      if j.val % 2 = 0 then
        a • Cslib.Quantum.ket (cycleShiftEquiv n (x, dirEquiv bit j)) +
          c • Cslib.Quantum.ket (cycleShiftEquiv n (x, dirEquiv bit (j + 1)))
      else
        b • Cslib.Quantum.ket (cycleShiftEquiv n (x, dirEquiv bit (j - 1))) +
          d • Cslib.Quantum.ket (cycleShiftEquiv n (x, dirEquiv bit j)) := by
  rw [generalStepOp_toEuclideanLin_apply, generalCoinOp_toEuclideanLin_ket]
  split_ifs <;>
    simp [map_add, map_smul, dirOp_toEuclideanLin_ket, shiftOp_toEuclideanLin_ket]

/-- Explicit action of `U^{(0)}` (QW1M) on each of the eight 2-term basis kets `|x, 0⟩, …, |x, 7⟩`
(`main.tex:476-487`, Equation (17)). -/
theorem qw1m_component_actions (n : ℕ) [NeZero n] (a₀ b₀ c₀ d₀ : ℂ) (x : ZMod n) :
    let U := (generalStepOp n (generalCoinMatrix a₀ b₀ c₀ d₀) false).toEuclideanLin
    U (Cslib.Quantum.ket (x, (0 : Fin 8))) =
      a₀ • Cslib.Quantum.ket (x + 1, 4) + c₀ • Cslib.Quantum.ket (x - 1, 1) ∧
    U (Cslib.Quantum.ket (x, (1 : Fin 8))) =
      b₀ • Cslib.Quantum.ket (x + 1, 4) + d₀ • Cslib.Quantum.ket (x - 1, 1) ∧
    U (Cslib.Quantum.ket (x, (2 : Fin 8))) =
      a₀ • Cslib.Quantum.ket (x + 1, 6) + c₀ • Cslib.Quantum.ket (x - 1, 3) ∧
    U (Cslib.Quantum.ket (x, (3 : Fin 8))) =
      b₀ • Cslib.Quantum.ket (x + 1, 6) + d₀ • Cslib.Quantum.ket (x - 1, 3) ∧
    U (Cslib.Quantum.ket (x, (4 : Fin 8))) =
      a₀ • Cslib.Quantum.ket (x - 1, 0) + c₀ • Cslib.Quantum.ket (x + 1, 5) ∧
    U (Cslib.Quantum.ket (x, (5 : Fin 8))) =
      b₀ • Cslib.Quantum.ket (x - 1, 0) + d₀ • Cslib.Quantum.ket (x + 1, 5) ∧
    U (Cslib.Quantum.ket (x, (6 : Fin 8))) =
      a₀ • Cslib.Quantum.ket (x - 1, 2) + c₀ • Cslib.Quantum.ket (x + 1, 7) ∧
    U (Cslib.Quantum.ket (x, (7 : Fin 8))) =
      b₀ • Cslib.Quantum.ket (x - 1, 2) + d₀ • Cslib.Quantum.ket (x + 1, 7) := by
  dsimp only
  rcases dirEquiv_false_table with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [generalStepOp_toEuclideanLin_ket_step];
      simp [cycleShiftEquiv_eq_ite, h0, h1, h2, h3, h4, h5, h6, h7])

/-- Explicit action of `U^{(1)}` (QW2M) on each of the eight 2-term basis kets `|x, 0⟩, …, |x, 7⟩`
(`main.tex:507-518`, Equation (20)). -/
theorem qw2m_component_actions (n : ℕ) [NeZero n] (a₁ b₁ c₁ d₁ : ℂ) (x : ZMod n) :
    let U := (generalStepOp n (generalCoinMatrix a₁ b₁ c₁ d₁) true).toEuclideanLin
    U (Cslib.Quantum.ket (x, (0 : Fin 8))) =
      a₁ • Cslib.Quantum.ket (x + 1, 4) + c₁ • Cslib.Quantum.ket (x - 1, 1) ∧
    U (Cslib.Quantum.ket (x, (1 : Fin 8))) =
      b₁ • Cslib.Quantum.ket (x + 1, 4) + d₁ • Cslib.Quantum.ket (x - 1, 1) ∧
    U (Cslib.Quantum.ket (x, (2 : Fin 8))) =
      a₁ • Cslib.Quantum.ket (x - 1, 0) + c₁ • Cslib.Quantum.ket (x + 1, 5) ∧
    U (Cslib.Quantum.ket (x, (3 : Fin 8))) =
      b₁ • Cslib.Quantum.ket (x - 1, 0) + d₁ • Cslib.Quantum.ket (x + 1, 5) ∧
    U (Cslib.Quantum.ket (x, (4 : Fin 8))) =
      a₁ • Cslib.Quantum.ket (x + 1, 6) + c₁ • Cslib.Quantum.ket (x - 1, 3) ∧
    U (Cslib.Quantum.ket (x, (5 : Fin 8))) =
      b₁ • Cslib.Quantum.ket (x + 1, 6) + d₁ • Cslib.Quantum.ket (x - 1, 3) ∧
    U (Cslib.Quantum.ket (x, (6 : Fin 8))) =
      a₁ • Cslib.Quantum.ket (x - 1, 2) + c₁ • Cslib.Quantum.ket (x + 1, 7) ∧
    U (Cslib.Quantum.ket (x, (7 : Fin 8))) =
      b₁ • Cslib.Quantum.ket (x - 1, 2) + d₁ • Cslib.Quantum.ket (x + 1, 7) := by
  dsimp only
  rcases dirEquiv_true_table with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [generalStepOp_toEuclideanLin_ket_step];
      simp [cycleShiftEquiv_eq_ite, h0, h1, h2, h3, h4, h5, h6, h7])

/-! ### Classical amplitude recurrences (Equations (18) and (21)) -/

/-- One-step QW1M amplitude recurrence (Equation (18), `main.tex:489-496`) over an arbitrary
commutative ring `R`. -/
def qw1mRecurrence {R : Type*} [Ring R] {n : ℕ} (a₀ b₀ c₀ d₀ : R)
    (A : ZMod n × Fin 8 → R) (p : ZMod n × Fin 8) : R :=
  match p.2 with
  | ⟨0, _⟩ => a₀ * A (p.1 + 1, 4) + b₀ * A (p.1 + 1, 5)
  | ⟨1, _⟩ => c₀ * A (p.1 + 1, 0) + d₀ * A (p.1 + 1, 1)
  | ⟨2, _⟩ => a₀ * A (p.1 + 1, 6) + b₀ * A (p.1 + 1, 7)
  | ⟨3, _⟩ => c₀ * A (p.1 + 1, 2) + d₀ * A (p.1 + 1, 3)
  | ⟨4, _⟩ => a₀ * A (p.1 - 1, 0) + b₀ * A (p.1 - 1, 1)
  | ⟨5, _⟩ => c₀ * A (p.1 - 1, 4) + d₀ * A (p.1 - 1, 5)
  | ⟨6, _⟩ => a₀ * A (p.1 - 1, 2) + b₀ * A (p.1 - 1, 3)
  | ⟨7, _⟩ => c₀ * A (p.1 - 1, 6) + d₀ * A (p.1 - 1, 7)

/-- One-step QW2M amplitude recurrence (Equation (21), `main.tex:520-527`) over an arbitrary
commutative ring `R`. -/
def qw2mRecurrence {R : Type*} [Ring R] {n : ℕ} (a₁ b₁ c₁ d₁ : R)
    (A : ZMod n × Fin 8 → R) (p : ZMod n × Fin 8) : R :=
  match p.2 with
  | ⟨0, _⟩ => a₁ * A (p.1 + 1, 2) + b₁ * A (p.1 + 1, 3)
  | ⟨1, _⟩ => c₁ * A (p.1 + 1, 0) + d₁ * A (p.1 + 1, 1)
  | ⟨2, _⟩ => a₁ * A (p.1 + 1, 6) + b₁ * A (p.1 + 1, 7)
  | ⟨3, _⟩ => c₁ * A (p.1 + 1, 4) + d₁ * A (p.1 + 1, 5)
  | ⟨4, _⟩ => a₁ * A (p.1 - 1, 0) + b₁ * A (p.1 - 1, 1)
  | ⟨5, _⟩ => c₁ * A (p.1 - 1, 2) + d₁ * A (p.1 - 1, 3)
  | ⟨6, _⟩ => a₁ * A (p.1 - 1, 4) + b₁ * A (p.1 - 1, 5)
  | ⟨7, _⟩ => c₁ * A (p.1 - 1, 6) + d₁ * A (p.1 - 1, 7)

private theorem sum_zmod_ite_add_one {n : ℕ} [NeZero n] (x : ZMod n) (f : ZMod n → ℂ) :
    ∑ y : ZMod n, (if x = y + 1 then f y else 0) = f (x - 1) := by
  have hiff : ∀ y : ZMod n, (x = y + 1) ↔ (y = x - 1) := by
    intro y
    constructor <;> intro h <;> simp [h]
  simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem sum_zmod_ite_sub_one {n : ℕ} [NeZero n] (x : ZMod n) (f : ZMod n → ℂ) :
    ∑ y : ZMod n, (if x = y - 1 then f y else 0) = f (x + 1) := by
  have hiff : ∀ y : ZMod n, (x = y - 1) ↔ (y = x + 1) := by
    intro y
    constructor <;> intro h <;> simp [h]
  simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Equation (18) (`main.tex:489-496`): after one QW1M step `U^{(0)}`, the amplitudes at `(x, j)`
obey `qw1mRecurrence`. -/
theorem qw1m_amplitude_recurrence (n : ℕ) [NeZero n] (a₀ b₀ c₀ d₀ : ℂ)
    (ψ : EuclideanSpace ℂ (ZMod n × Fin 8)) (x : ZMod n) (j : Fin 8) :
    ((generalStepOp n (generalCoinMatrix a₀ b₀ c₀ d₀) false).toEuclideanLin ψ).ofLp (x, j) =
      qw1mRecurrence a₀ b₀ c₀ d₀ ψ.ofLp (x, j) := by
  have hexp := state_eq_sum_ket n ψ
  conv_lhs => rw [hexp]
  rw [map_sum]
  simp_rw [map_sum, map_smul]
  change (∑ y : ZMod n, ∑ k : Fin 8,
    ψ.ofLp (y, k) •
      (generalStepOp n (generalCoinMatrix a₀ b₀ c₀ d₀) false).toEuclideanLin
        (Cslib.Quantum.ket (y, k))).ofLp (x, j) = _
  simp_rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  have hact : ∀ y : ZMod n,
      let U := (generalStepOp n (generalCoinMatrix a₀ b₀ c₀ d₀) false).toEuclideanLin
      U (Cslib.Quantum.ket (y, 0)) =
        a₀ • Cslib.Quantum.ket (y + 1, 4) + c₀ • Cslib.Quantum.ket (y - 1, 1) ∧
      U (Cslib.Quantum.ket (y, 1)) =
        b₀ • Cslib.Quantum.ket (y + 1, 4) + d₀ • Cslib.Quantum.ket (y - 1, 1) ∧
      U (Cslib.Quantum.ket (y, 2)) =
        a₀ • Cslib.Quantum.ket (y + 1, 6) + c₀ • Cslib.Quantum.ket (y - 1, 3) ∧
      U (Cslib.Quantum.ket (y, 3)) =
        b₀ • Cslib.Quantum.ket (y + 1, 6) + d₀ • Cslib.Quantum.ket (y - 1, 3) ∧
      U (Cslib.Quantum.ket (y, 4)) =
        a₀ • Cslib.Quantum.ket (y - 1, 0) + c₀ • Cslib.Quantum.ket (y + 1, 5) ∧
      U (Cslib.Quantum.ket (y, 5)) =
        b₀ • Cslib.Quantum.ket (y - 1, 0) + d₀ • Cslib.Quantum.ket (y + 1, 5) ∧
      U (Cslib.Quantum.ket (y, 6)) =
        a₀ • Cslib.Quantum.ket (y - 1, 2) + c₀ • Cslib.Quantum.ket (y + 1, 7) ∧
      U (Cslib.Quantum.ket (y, 7)) =
        b₀ • Cslib.Quantum.ket (y - 1, 2) + d₀ • Cslib.Quantum.ket (y + 1, 7) :=
    fun y ↦ qw1m_component_actions n a₀ b₀ c₀ d₀ y
  have hrew : ∀ y : ZMod n,
      ψ.ofLp (y, 0) * ((generalStepOp n (generalCoinMatrix a₀ b₀ c₀ d₀) false).toEuclideanLin
        (Cslib.Quantum.ket (y, 0))).ofLp (x, j) +
      ψ.ofLp (y, 1) * ((generalStepOp n (generalCoinMatrix a₀ b₀ c₀ d₀) false).toEuclideanLin
        (Cslib.Quantum.ket (y, 1))).ofLp (x, j) +
      ψ.ofLp (y, 2) * ((generalStepOp n (generalCoinMatrix a₀ b₀ c₀ d₀) false).toEuclideanLin
        (Cslib.Quantum.ket (y, 2))).ofLp (x, j) +
      ψ.ofLp (y, 3) * ((generalStepOp n (generalCoinMatrix a₀ b₀ c₀ d₀) false).toEuclideanLin
        (Cslib.Quantum.ket (y, 3))).ofLp (x, j) +
      ψ.ofLp (y, 4) * ((generalStepOp n (generalCoinMatrix a₀ b₀ c₀ d₀) false).toEuclideanLin
        (Cslib.Quantum.ket (y, 4))).ofLp (x, j) +
      ψ.ofLp (y, 5) * ((generalStepOp n (generalCoinMatrix a₀ b₀ c₀ d₀) false).toEuclideanLin
        (Cslib.Quantum.ket (y, 5))).ofLp (x, j) +
      ψ.ofLp (y, 6) * ((generalStepOp n (generalCoinMatrix a₀ b₀ c₀ d₀) false).toEuclideanLin
        (Cslib.Quantum.ket (y, 6))).ofLp (x, j) +
      ψ.ofLp (y, 7) * ((generalStepOp n (generalCoinMatrix a₀ b₀ c₀ d₀) false).toEuclideanLin
        (Cslib.Quantum.ket (y, 7))).ofLp (x, j) =
      match j with
      | ⟨0, _⟩ => if x = y - 1 then ψ.ofLp (y, 4) * a₀ + ψ.ofLp (y, 5) * b₀ else 0
      | ⟨1, _⟩ => if x = y - 1 then ψ.ofLp (y, 0) * c₀ + ψ.ofLp (y, 1) * d₀ else 0
      | ⟨2, _⟩ => if x = y - 1 then ψ.ofLp (y, 6) * a₀ + ψ.ofLp (y, 7) * b₀ else 0
      | ⟨3, _⟩ => if x = y - 1 then ψ.ofLp (y, 2) * c₀ + ψ.ofLp (y, 3) * d₀ else 0
      | ⟨4, _⟩ => if x = y + 1 then ψ.ofLp (y, 0) * a₀ + ψ.ofLp (y, 1) * b₀ else 0
      | ⟨5, _⟩ => if x = y + 1 then ψ.ofLp (y, 4) * c₀ + ψ.ofLp (y, 5) * d₀ else 0
      | ⟨6, _⟩ => if x = y + 1 then ψ.ofLp (y, 2) * a₀ + ψ.ofLp (y, 3) * b₀ else 0
      | ⟨7, _⟩ => if x = y + 1 then ψ.ofLp (y, 6) * c₀ + ψ.ofLp (y, 7) * d₀ else 0 := by
    intro y
    rcases hact y with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    fin_cases j
    · by_cases hx : x = y - 1 <;>
        simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, hx]
    · by_cases hx : x = y - 1 <;>
        simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, hx]
    · by_cases hx : x = y - 1 <;>
        simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, hx]
    · by_cases hx : x = y - 1 <;>
        simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, hx]
    · by_cases hx : x = y + 1 <;>
        simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, hx]
    · by_cases hx : x = y + 1 <;>
        simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, hx]
    · by_cases hx : x = y + 1 <;>
        simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, hx]
    · by_cases hx : x = y + 1 <;>
        simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, hx]
  simp_rw [hrew]
  fin_cases j <;>
    (simp only [qw1mRecurrence, sum_zmod_ite_sub_one, sum_zmod_ite_add_one]; ring)

/-- Equation (21) (`main.tex:520-527`): after one QW2M step `U^{(1)}`, the amplitudes at `(x, j)`
obey `qw2mRecurrence`. -/
theorem qw2m_amplitude_recurrence (n : ℕ) [NeZero n] (a₁ b₁ c₁ d₁ : ℂ)
    (ψ : EuclideanSpace ℂ (ZMod n × Fin 8)) (x : ZMod n) (j : Fin 8) :
    ((generalStepOp n (generalCoinMatrix a₁ b₁ c₁ d₁) true).toEuclideanLin ψ).ofLp (x, j) =
      qw2mRecurrence a₁ b₁ c₁ d₁ ψ.ofLp (x, j) := by
  have hexp := state_eq_sum_ket n ψ
  conv_lhs => rw [hexp]
  rw [map_sum]
  simp_rw [map_sum, map_smul]
  change (∑ y : ZMod n, ∑ k : Fin 8,
    ψ.ofLp (y, k) •
      (generalStepOp n (generalCoinMatrix a₁ b₁ c₁ d₁) true).toEuclideanLin
        (Cslib.Quantum.ket (y, k))).ofLp (x, j) = _
  simp_rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_eight]
  have hact : ∀ y : ZMod n,
      let U := (generalStepOp n (generalCoinMatrix a₁ b₁ c₁ d₁) true).toEuclideanLin
      U (Cslib.Quantum.ket (y, 0)) =
        a₁ • Cslib.Quantum.ket (y + 1, 4) + c₁ • Cslib.Quantum.ket (y - 1, 1) ∧
      U (Cslib.Quantum.ket (y, 1)) =
        b₁ • Cslib.Quantum.ket (y + 1, 4) + d₁ • Cslib.Quantum.ket (y - 1, 1) ∧
      U (Cslib.Quantum.ket (y, 2)) =
        a₁ • Cslib.Quantum.ket (y - 1, 0) + c₁ • Cslib.Quantum.ket (y + 1, 5) ∧
      U (Cslib.Quantum.ket (y, 3)) =
        b₁ • Cslib.Quantum.ket (y - 1, 0) + d₁ • Cslib.Quantum.ket (y + 1, 5) ∧
      U (Cslib.Quantum.ket (y, 4)) =
        a₁ • Cslib.Quantum.ket (y + 1, 6) + c₁ • Cslib.Quantum.ket (y - 1, 3) ∧
      U (Cslib.Quantum.ket (y, 5)) =
        b₁ • Cslib.Quantum.ket (y + 1, 6) + d₁ • Cslib.Quantum.ket (y - 1, 3) ∧
      U (Cslib.Quantum.ket (y, 6)) =
        a₁ • Cslib.Quantum.ket (y - 1, 2) + c₁ • Cslib.Quantum.ket (y + 1, 7) ∧
      U (Cslib.Quantum.ket (y, 7)) =
        b₁ • Cslib.Quantum.ket (y - 1, 2) + d₁ • Cslib.Quantum.ket (y + 1, 7) :=
    fun y ↦ qw2m_component_actions n a₁ b₁ c₁ d₁ y
  have hrew : ∀ y : ZMod n,
      ψ.ofLp (y, 0) * ((generalStepOp n (generalCoinMatrix a₁ b₁ c₁ d₁) true).toEuclideanLin
        (Cslib.Quantum.ket (y, 0))).ofLp (x, j) +
      ψ.ofLp (y, 1) * ((generalStepOp n (generalCoinMatrix a₁ b₁ c₁ d₁) true).toEuclideanLin
        (Cslib.Quantum.ket (y, 1))).ofLp (x, j) +
      ψ.ofLp (y, 2) * ((generalStepOp n (generalCoinMatrix a₁ b₁ c₁ d₁) true).toEuclideanLin
        (Cslib.Quantum.ket (y, 2))).ofLp (x, j) +
      ψ.ofLp (y, 3) * ((generalStepOp n (generalCoinMatrix a₁ b₁ c₁ d₁) true).toEuclideanLin
        (Cslib.Quantum.ket (y, 3))).ofLp (x, j) +
      ψ.ofLp (y, 4) * ((generalStepOp n (generalCoinMatrix a₁ b₁ c₁ d₁) true).toEuclideanLin
        (Cslib.Quantum.ket (y, 4))).ofLp (x, j) +
      ψ.ofLp (y, 5) * ((generalStepOp n (generalCoinMatrix a₁ b₁ c₁ d₁) true).toEuclideanLin
        (Cslib.Quantum.ket (y, 5))).ofLp (x, j) +
      ψ.ofLp (y, 6) * ((generalStepOp n (generalCoinMatrix a₁ b₁ c₁ d₁) true).toEuclideanLin
        (Cslib.Quantum.ket (y, 6))).ofLp (x, j) +
      ψ.ofLp (y, 7) * ((generalStepOp n (generalCoinMatrix a₁ b₁ c₁ d₁) true).toEuclideanLin
        (Cslib.Quantum.ket (y, 7))).ofLp (x, j) =
      match j with
      | ⟨0, _⟩ => if x = y - 1 then ψ.ofLp (y, 2) * a₁ + ψ.ofLp (y, 3) * b₁ else 0
      | ⟨1, _⟩ => if x = y - 1 then ψ.ofLp (y, 0) * c₁ + ψ.ofLp (y, 1) * d₁ else 0
      | ⟨2, _⟩ => if x = y - 1 then ψ.ofLp (y, 6) * a₁ + ψ.ofLp (y, 7) * b₁ else 0
      | ⟨3, _⟩ => if x = y - 1 then ψ.ofLp (y, 4) * c₁ + ψ.ofLp (y, 5) * d₁ else 0
      | ⟨4, _⟩ => if x = y + 1 then ψ.ofLp (y, 0) * a₁ + ψ.ofLp (y, 1) * b₁ else 0
      | ⟨5, _⟩ => if x = y + 1 then ψ.ofLp (y, 2) * c₁ + ψ.ofLp (y, 3) * d₁ else 0
      | ⟨6, _⟩ => if x = y + 1 then ψ.ofLp (y, 4) * a₁ + ψ.ofLp (y, 5) * b₁ else 0
      | ⟨7, _⟩ => if x = y + 1 then ψ.ofLp (y, 6) * c₁ + ψ.ofLp (y, 7) * d₁ else 0 := by
    intro y
    rcases hact y with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    fin_cases j
    · by_cases hx : x = y - 1 <;>
        simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, hx]
    · by_cases hx : x = y - 1 <;>
        simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, hx]
    · by_cases hx : x = y - 1 <;>
        simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, hx]
    · by_cases hx : x = y - 1 <;>
        simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, hx]
    · by_cases hx : x = y + 1 <;>
        simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, hx]
    · by_cases hx : x = y + 1 <;>
        simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, hx]
    · by_cases hx : x = y + 1 <;>
        simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, hx]
    · by_cases hx : x = y + 1 <;>
        simp [PiLp.add_apply, PiLp.smul_apply, Cslib.Quantum.ket_apply, hx]
  simp_rw [hrew]
  fin_cases j <;>
    (simp only [qw2mRecurrence, sum_zmod_ite_sub_one, sum_zmod_ite_add_one]; ring)

/-! ### Single-neighbor locality and real-valued classical simulation -/

/-- Single-neighbor locality of QW1M (`main.tex:488`): amplitudes at `(x, j)` depend only on
`x + 1` when `j ≤ 3` and only on `x - 1` when `j ≥ 4`. -/
theorem qw1mRecurrence_single_neighbor {R : Type*} [Ring R] {n : ℕ}
    (a₀ b₀ c₀ d₀ : R) (A B : ZMod n × Fin 8 → R) (x : ZMod n) (j : Fin 8)
    (h : ∀ k : Fin 8, A (if j.val ≤ 3 then x + 1 else x - 1, k) =
      B (if j.val ≤ 3 then x + 1 else x - 1, k)) :
    qw1mRecurrence a₀ b₀ c₀ d₀ A (x, j) = qw1mRecurrence a₀ b₀ c₀ d₀ B (x, j) := by
  have hle : j.val ≤ 3 → ∀ k, A (x + 1, k) = B (x + 1, k) := fun hj k ↦ by simpa [hj] using h k
  have hgt : ¬ j.val ≤ 3 → ∀ k, A (x - 1, k) = B (x - 1, k) := fun hj k ↦ by simpa [hj] using h k
  fin_cases j
  · simp only [qw1mRecurrence]; rw [hle (by decide) 4, hle (by decide) 5]
  · simp only [qw1mRecurrence]; rw [hle (by decide) 0, hle (by decide) 1]
  · simp only [qw1mRecurrence]; rw [hle (by decide) 6, hle (by decide) 7]
  · simp only [qw1mRecurrence]; rw [hle (by decide) 2, hle (by decide) 3]
  · simp only [qw1mRecurrence]; rw [hgt (by decide) 0, hgt (by decide) 1]
  · simp only [qw1mRecurrence]; rw [hgt (by decide) 4, hgt (by decide) 5]
  · simp only [qw1mRecurrence]; rw [hgt (by decide) 2, hgt (by decide) 3]
  · simp only [qw1mRecurrence]; rw [hgt (by decide) 6, hgt (by decide) 7]

/-- Single-neighbor locality of QW2M (`main.tex:488, 520-527`): amplitudes at `(x, j)` depend only
on `x + 1` when `j ≤ 3` and only on `x - 1` when `j ≥ 4`. -/
theorem qw2mRecurrence_single_neighbor {R : Type*} [Ring R] {n : ℕ}
    (a₁ b₁ c₁ d₁ : R) (A B : ZMod n × Fin 8 → R) (x : ZMod n) (j : Fin 8)
    (h : ∀ k : Fin 8, A (if j.val ≤ 3 then x + 1 else x - 1, k) =
      B (if j.val ≤ 3 then x + 1 else x - 1, k)) :
    qw2mRecurrence a₁ b₁ c₁ d₁ A (x, j) = qw2mRecurrence a₁ b₁ c₁ d₁ B (x, j) := by
  have hle : j.val ≤ 3 → ∀ k, A (x + 1, k) = B (x + 1, k) := fun hj k ↦ by simpa [hj] using h k
  have hgt : ¬ j.val ≤ 3 → ∀ k, A (x - 1, k) = B (x - 1, k) := fun hj k ↦ by simpa [hj] using h k
  fin_cases j
  · simp only [qw2mRecurrence]; rw [hle (by decide) 2, hle (by decide) 3]
  · simp only [qw2mRecurrence]; rw [hle (by decide) 0, hle (by decide) 1]
  · simp only [qw2mRecurrence]; rw [hle (by decide) 6, hle (by decide) 7]
  · simp only [qw2mRecurrence]; rw [hle (by decide) 4, hle (by decide) 5]
  · simp only [qw2mRecurrence]; rw [hgt (by decide) 0, hgt (by decide) 1]
  · simp only [qw2mRecurrence]; rw [hgt (by decide) 2, hgt (by decide) 3]
  · simp only [qw2mRecurrence]; rw [hgt (by decide) 4, hgt (by decide) 5]
  · simp only [qw2mRecurrence]; rw [hgt (by decide) 6, hgt (by decide) 7]

/-- Real initial amplitude table `A₀^{x, j}` (`main.tex:458`). -/
noncomputable def initialAmpReal (n : ℕ) (α : ℝ) (p : ZMod n × Fin 8) : ℝ :=
  if p.1 = (0 : ZMod n) ∧ p.2 = 2 then Real.cos α
  else if p.1 = (0 : ZMod n) ∧ p.2 = 3 then Real.sin α
  else 0

/-- Real one-step classical amplitude update controlled by bit `b` (`main.tex:489-527`). -/
noncomputable def classicalStepReal {n : ℕ} (θ₀ θ₁ : ℝ) (b : Bool)
    (A : ZMod n × Fin 8 → ℝ) : ZMod n × Fin 8 → ℝ :=
  if b then
    qw2mRecurrence (Real.cos θ₁) (Real.sin θ₁) (Real.sin θ₁) (-Real.cos θ₁) A
  else
    qw1mRecurrence (Real.cos θ₀) (Real.sin θ₀) (Real.sin θ₀) (-Real.cos θ₀) A

/-- Component equations of `classicalStepReal θ₀ θ₁ false` (Equation (18)). -/
theorem classicalStepReal_false_components {n : ℕ} (θ₀ θ₁ : ℝ)
    (A : ZMod n × Fin 8 → ℝ) (x : ZMod n) :
    classicalStepReal θ₀ θ₁ false A (x, 0) =
      Real.cos θ₀ * A (x + 1, 4) + Real.sin θ₀ * A (x + 1, 5) ∧
    classicalStepReal θ₀ θ₁ false A (x, 1) =
      Real.sin θ₀ * A (x + 1, 0) + (-Real.cos θ₀) * A (x + 1, 1) ∧
    classicalStepReal θ₀ θ₁ false A (x, 2) =
      Real.cos θ₀ * A (x + 1, 6) + Real.sin θ₀ * A (x + 1, 7) ∧
    classicalStepReal θ₀ θ₁ false A (x, 3) =
      Real.sin θ₀ * A (x + 1, 2) + (-Real.cos θ₀) * A (x + 1, 3) ∧
    classicalStepReal θ₀ θ₁ false A (x, 4) =
      Real.cos θ₀ * A (x - 1, 0) + Real.sin θ₀ * A (x - 1, 1) ∧
    classicalStepReal θ₀ θ₁ false A (x, 5) =
      Real.sin θ₀ * A (x - 1, 4) + (-Real.cos θ₀) * A (x - 1, 5) ∧
    classicalStepReal θ₀ θ₁ false A (x, 6) =
      Real.cos θ₀ * A (x - 1, 2) + Real.sin θ₀ * A (x - 1, 3) ∧
    classicalStepReal θ₀ θ₁ false A (x, 7) =
      Real.sin θ₀ * A (x - 1, 6) + (-Real.cos θ₀) * A (x - 1, 7) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Component equations of `classicalStepReal θ₀ θ₁ true` (Equation (21)). -/
theorem classicalStepReal_true_components {n : ℕ} (θ₀ θ₁ : ℝ)
    (A : ZMod n × Fin 8 → ℝ) (x : ZMod n) :
    classicalStepReal θ₀ θ₁ true A (x, 0) =
      Real.cos θ₁ * A (x + 1, 2) + Real.sin θ₁ * A (x + 1, 3) ∧
    classicalStepReal θ₀ θ₁ true A (x, 1) =
      Real.sin θ₁ * A (x + 1, 0) + (-Real.cos θ₁) * A (x + 1, 1) ∧
    classicalStepReal θ₀ θ₁ true A (x, 2) =
      Real.cos θ₁ * A (x + 1, 6) + Real.sin θ₁ * A (x + 1, 7) ∧
    classicalStepReal θ₀ θ₁ true A (x, 3) =
      Real.sin θ₁ * A (x + 1, 4) + (-Real.cos θ₁) * A (x + 1, 5) ∧
    classicalStepReal θ₀ θ₁ true A (x, 4) =
      Real.cos θ₁ * A (x - 1, 0) + Real.sin θ₁ * A (x - 1, 1) ∧
    classicalStepReal θ₀ θ₁ true A (x, 5) =
      Real.sin θ₁ * A (x - 1, 2) + (-Real.cos θ₁) * A (x - 1, 3) ∧
    classicalStepReal θ₀ θ₁ true A (x, 6) =
      Real.cos θ₁ * A (x - 1, 4) + Real.sin θ₁ * A (x - 1, 5) ∧
    classicalStepReal θ₀ θ₁ true A (x, 7) =
      Real.sin θ₁ * A (x - 1, 6) + (-Real.cos θ₁) * A (x - 1, 7) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Classical iterative amplitude simulation of CQWM along a binary message `msg`
(`main.tex:458-529`). -/
noncomputable def classicalWalkSimReal (n : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool) :
    ZMod n × Fin 8 → ℝ :=
  msg.foldl (fun A b ↦ classicalStepReal θ₀ θ₁ b A) (initialAmpReal n α)

/-- Empty message returns `initialAmpReal n α`. -/
@[simp]
theorem classicalWalkSimReal_nil (n : ℕ) (θ₀ θ₁ α : ℝ) :
    classicalWalkSimReal n θ₀ θ₁ α [] = initialAmpReal n α := by rfl

/-- Appending bit `b` applies `classicalStepReal θ₀ θ₁ b`. -/
theorem classicalWalkSimReal_concat (n : ℕ) (θ₀ θ₁ α : ℝ) (msg : List Bool)
    (b : Bool) :
    classicalWalkSimReal n θ₀ θ₁ α (msg ++ [b]) =
      classicalStepReal θ₀ θ₁ b (classicalWalkSimReal n θ₀ θ₁ α msg) := by
  simp [classicalWalkSimReal]

/-- Exact equivalence between real classical recurrence simulation and the Hilbert-space evolution
`U_{msg} |ψ₀⟩` (`main.tex:458-529`, Equations (18) and (21)). -/
theorem classicalWalkSimReal_eq_finalState (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool)
    (x : ZMod n) (j : Fin 8) :
    ((classicalWalkSimReal n θ₀ θ₁ α msg (x, j) : ℝ) : ℂ) =
      (finalState n θ₀ θ₁ α msg).ofLp (x, j) := by
  induction msg using List.reverseRecOn generalizing x j with
  | nil =>
    simp only [classicalWalkSimReal_nil, initialAmpReal, finalState_nil, initialState_apply]
    split_ifs <;> simp
  | append_singleton xs b ih =>
    rw [classicalWalkSimReal_concat, finalState_concat]
    cases b
    · rw [stepOp_false_eq, qw1m_amplitude_recurrence]
      simp only [classicalStepReal, Bool.false_eq_true, ↓reduceIte]
      fin_cases j <;> simp only [qw1mRecurrence, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_neg, ih]
    · rw [stepOp_true_eq, qw2m_amplitude_recurrence]
      simp only [classicalStepReal, ↓reduceIte]
      fin_cases j <;> simp only [qw2mRecurrence, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_neg, ih]

/-- Every amplitude of `finalState` is purely real (`im = 0`). -/
theorem finalState_im_eq_zero (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ) (msg : List Bool)
    (x : ZMod n) (j : Fin 8) :
    ((finalState n θ₀ θ₁ α msg).ofLp (x, j)).im = 0 := by
  rw [← classicalWalkSimReal_eq_finalState]
  exact Complex.ofReal_im _

/-- Node probability `p_x` equals the sum of squares of the real classical amplitudes
`∑_{j ∈ Fin 8} (A_M^{x, j})²`. -/
theorem nodeProb_eq_sum_classicalWalkSimReal_sq (n : ℕ) [NeZero n] (θ₀ θ₁ α : ℝ)
    (msg : List Bool) (x : ZMod n) :
    nodeProb n θ₀ θ₁ α msg x =
      ∑ j : Fin 8, (classicalWalkSimReal n θ₀ θ₁ α msg (x, j)) ^ 2 := by
  rw [nodeProb_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← classicalWalkSimReal_eq_finalState, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end Papers.arxiv_2105_14788
