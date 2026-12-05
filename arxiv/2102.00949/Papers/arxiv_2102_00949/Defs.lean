module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bálint Daróczy, Katalin Friedl, László
   Kabódi, Attila Pereszlényi, Dániel Szabó, "Quantum Inspired Adaptive Boosting",
   arXiv:2102.00949, https://arxiv.org/abs/2102.00949. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Inspired Adaptive Boosting

This module formalizes the binary classification setup of Section 2 of
Bálint Daróczy, Katalin Friedl, László Kabódi, Attila Pereszlényi, and Dániel Szabó,
*"Quantum Inspired Adaptive Boosting"* (`arXiv:2102.00949`), generalized to an arbitrary feature
space `X : Type*` (recovering `ℝ^d` as a special case).

## Main definitions

* `Papers.arxiv_2102_00949.boolToReal`: embeds `{0, 1}` labels (`Bool`) into `ℝ`.
* `Papers.arxiv_2102_00949.correctness`: sample-level correctness
  `a_{i,h} = 1 - |h(x_i) - y_i|`.
* `Papers.arxiv_2102_00949.accuracy`: empirical accuracy `a_h = (∑_i a_{i,h}) / N`.
* `Papers.arxiv_2102_00949.IsNegationClosed` and
  `Papers.arxiv_2102_00949.HasNegationPairing`: closure of the weak-learner family under
  pointwise negation.

## Main results

* `Papers.arxiv_2102_00949.hasNegationPairing_of_injective`: a family of distinct weak learners
  closed under negation admits a canonical negation-pairing permutation.
* `Papers.arxiv_2102_00949.sum_accuracy_of_negationPairing`: under negation pairing,
  `∑ θ, a_θ = W / 2`.
* `Papers.arxiv_2102_00949.sum_sin_sq_accuracy_of_negationPairing`: under negation pairing,
  `∑ θ, sin²(π a_θ / 2) = W / 2`.
* `Papers.arxiv_2102_00949.sum_comp_accuracy_ge_of_negationPairing`: for any nonnegative
  monotone `g` on `[0, 1]`, `∑ θ, g(a_θ) ≥ (W / 2) * g(1 / 2)`.
-/

public section

namespace Papers.arxiv_2102_00949

open Finset

section Labels

/-- Real embedding of a binary label `b ∈ {0, 1}`, sending `false` to `0` and `true` to `1`. -/
def boolToReal (b : Bool) : ℝ :=
  if b then 1 else 0

@[simp]
theorem boolToReal_false : boolToReal false = 0 := by rfl

@[simp]
theorem boolToReal_true : boolToReal true = 1 := by rfl

@[simp]
theorem boolToReal_not (b : Bool) : boolToReal (!b) = 1 - boolToReal b := by
  cases b <;> norm_num [boolToReal]

theorem boolToReal_nonneg (b : Bool) : 0 ≤ boolToReal b := by
  cases b <;> norm_num [boolToReal]

theorem boolToReal_le_one (b : Bool) : boolToReal b ≤ 1 := by
  cases b <;> norm_num [boolToReal]

theorem abs_boolToReal_sub (a b : Bool) :
    |boolToReal a - boolToReal b| = if a = b then 0 else 1 := by
  cases a <;> cases b <;> norm_num [boolToReal]

end Labels

section Accuracy

variable {X : Type*} {N W : ℕ}

/-- Sample correctness `a_{i,h} = 1 - |h(x_i) - y_i|` from Section 2 (`main.tex:192`). -/
def correctness (x : Fin N → X) (y : Fin N → Bool) (h : X → Bool) (i : Fin N) : ℝ :=
  1 - |boolToReal (h (x i)) - boolToReal (y i)|

theorem correctness_eq_ite (x : Fin N → X) (y : Fin N → Bool) (h : X → Bool) (i : Fin N) :
    correctness x y h i = if h (x i) = y i then 1 else 0 := by
  rw [correctness, abs_boolToReal_sub]
  split_ifs <;> norm_num

theorem one_sub_correctness_eq_ite (x : Fin N → X) (y : Fin N → Bool) (h : X → Bool) (i : Fin N) :
    1 - correctness x y h i = if h (x i) = y i then 0 else 1 := by
  rw [correctness_eq_ite]
  split_ifs <;> norm_num

theorem correctness_nonneg (x : Fin N → X) (y : Fin N → Bool) (h : X → Bool) (i : Fin N) :
    0 ≤ correctness x y h i := by
  rw [correctness_eq_ite]
  split_ifs <;> norm_num

theorem correctness_le_one (x : Fin N → X) (y : Fin N → Bool) (h : X → Bool) (i : Fin N) :
    correctness x y h i ≤ 1 := by
  rw [correctness_eq_ite]
  split_ifs <;> norm_num

theorem correctness_not (x : Fin N → X) (y : Fin N → Bool) (h : X → Bool) (i : Fin N) :
    correctness x y (fun z ↦ !(h z)) i = 1 - correctness x y h i := by
  rw [correctness_eq_ite, correctness_eq_ite]
  cases h (x i) <;> cases y i <;> norm_num

theorem correctness_mul_one_sub (x : Fin N → X) (y : Fin N → Bool) (h : X → Bool) (i : Fin N) :
    correctness x y h i * (1 - correctness x y h i) = 0 := by
  rw [correctness_eq_ite]
  split_ifs <;> norm_num

/-- Empirical accuracy `a_h = (∑_{i=1}^N a_{i,h}) / N` of a classifier `h` on `(x, y)`
(`main.tex:195`). -/
noncomputable def accuracy (x : Fin N → X) (y : Fin N → Bool) (h : X → Bool) : ℝ :=
  (∑ i : Fin N, correctness x y h i) / N

theorem accuracy_eq_sum_div (x : Fin N → X) (y : Fin N → Bool) (h : X → Bool) :
    accuracy x y h = (∑ i : Fin N, correctness x y h i) / N := by
  rfl

theorem accuracy_nonneg (x : Fin N → X) (y : Fin N → Bool) (h : X → Bool) :
    0 ≤ accuracy x y h := by
  rw [accuracy]
  exact div_nonneg (sum_nonneg fun i _ ↦ correctness_nonneg x y h i) (Nat.cast_nonneg N)

theorem accuracy_le_one (x : Fin N → X) (y : Fin N → Bool) (h : X → Bool) :
    accuracy x y h ≤ 1 := by
  rw [accuracy]
  by_cases hN : N = 0
  · subst hN
    simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [div_le_one hNpos]
    calc
      ∑ i : Fin N, correctness x y h i ≤ ∑ _i : Fin N, (1 : ℝ) :=
        sum_le_sum fun i _ ↦ correctness_le_one x y h i
      _ = N := by simp

theorem accuracy_mem_Icc (x : Fin N → X) (y : Fin N → Bool) (h : X → Bool) :
    accuracy x y h ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨accuracy_nonneg x y h, accuracy_le_one x y h⟩

theorem accuracy_not [NeZero N] (x : Fin N → X) (y : Fin N → Bool) (h : X → Bool) :
    accuracy x y (fun z ↦ !(h z)) = 1 - accuracy x y h := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [accuracy, accuracy]
  have hsum : ∑ i : Fin N, correctness x y (fun z ↦ !(h z)) i =
      (N : ℝ) - ∑ i : Fin N, correctness x y h i := by
    simp_rw [correctness_not, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  rw [hsum, sub_div, div_self hN]

theorem accuracy_eq_card_div (x : Fin N → X) (y : Fin N → Bool) (h : X → Bool) :
    accuracy x y h = ((univ.filter fun i : Fin N ↦ h (x i) = y i).card : ℝ) / N := by
  rw [accuracy]
  congr 1
  simp_rw [correctness_eq_ite]
  simp

end Accuracy

section NegationClosure

variable {X : Type*} {N W : ℕ}

/-- Pointwise set-wise closure of a weak-learner family under negation (`main.tex:190`). -/
def IsNegationClosed (h : Fin W → X → Bool) : Prop :=
  ∀ θ : Fin W, ∃ θ' : Fin W, ∀ z : X, h θ' z = !(h θ z)

/-- Multiplicity-preserving negation pairing of a weak-learner family: a permutation `σ` matching
each learner `h θ` with its negation `!h θ`. Automatically equivalent to `IsNegationClosed`
whenever the learners `h θ` are distinct (`hasNegationPairing_of_injective`). -/
def HasNegationPairing (h : Fin W → X → Bool) : Prop :=
  ∃ σ : Equiv.Perm (Fin W), ∀ θ : Fin W, ∀ z : X, h (σ θ) z = !(h θ z)

theorem hasNegationPairing_iff (h : Fin W → X → Bool) :
    HasNegationPairing h ↔
      ∃ σ : Equiv.Perm (Fin W), ∀ θ : Fin W, ∀ z : X, h (σ θ) z = !(h θ z) :=
  Iff.rfl

theorem hasNegationPairing_of_perm {h : Fin W → X → Bool} (σ : Equiv.Perm (Fin W))
    (hσ : ∀ θ : Fin W, ∀ z : X, h (σ θ) z = !(h θ z)) : HasNegationPairing h :=
  ⟨σ, hσ⟩

theorem HasNegationPairing.isNegationClosed {h : Fin W → X → Bool}
    (hp : HasNegationPairing h) : IsNegationClosed h := by
  rcases hp with ⟨σ, hσ⟩
  exact fun θ ↦ ⟨σ θ, hσ θ⟩

/-- Any family of distinct weak learners closed under negation admits a canonical negation pairing
permutation (in fact, a fixed-point-free involution). -/
theorem hasNegationPairing_of_injective {h : Fin W → X → Bool}
    (hinj : Function.Injective h) (hclosed : IsNegationClosed h) : HasNegationPairing h := by
  classical
  choose σ hσ using hclosed
  have hinv : Function.Involutive σ := by
    intro θ
    apply hinj
    funext z
    rw [hσ (σ θ) z, hσ θ z, Bool.not_not]
  exact ⟨hinv.toPerm σ, hσ⟩

/-- Under negation pairing, the empirical accuracies sum to `W / 2`. -/
theorem sum_accuracy_of_negationPairing [NeZero N] {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} (hp : HasNegationPairing h) :
    ∑ θ : Fin W, accuracy x y (h θ) = (W : ℝ) / 2 := by
  rcases hp with ⟨σ, hσ⟩
  have hpair : ∀ θ : Fin W, accuracy x y (h (σ θ)) = 1 - accuracy x y (h θ) := by
    intro θ
    have hfun : h (σ θ) = fun z ↦ !(h θ z) := funext (hσ θ)
    rw [hfun, accuracy_not]
  have hreindex : ∑ θ : Fin W, accuracy x y (h (σ θ)) = ∑ θ : Fin W, accuracy x y (h θ) :=
    Equiv.sum_comp σ (fun θ ↦ accuracy x y (h θ))
  have hadd :
      (∑ θ : Fin W, accuracy x y (h θ)) + ∑ θ : Fin W, accuracy x y (h (σ θ)) = W := by
    rw [← sum_add_distrib]
    simp_rw [hpair, add_sub_cancel, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith

/-- Under negation pairing, the quantum weights `sin²(π a_θ / 2)` sum to `W / 2`. -/
theorem sum_sin_sq_accuracy_of_negationPairing [NeZero N] {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} (hp : HasNegationPairing h) :
    ∑ θ : Fin W, Real.sin (Real.pi * accuracy x y (h θ) / 2) ^ 2 = (W : ℝ) / 2 := by
  rcases hp with ⟨σ, hσ⟩
  have hpair : ∀ θ : Fin W,
      Real.sin (Real.pi * accuracy x y (h (σ θ)) / 2) ^ 2 =
        Real.cos (Real.pi * accuracy x y (h θ) / 2) ^ 2 := by
    intro θ
    have hfun : h (σ θ) = fun z ↦ !(h θ z) := funext (hσ θ)
    rw [hfun, accuracy_not]
    have harg : Real.pi * (1 - accuracy x y (h θ)) / 2 =
        Real.pi / 2 - Real.pi * accuracy x y (h θ) / 2 := by ring
    rw [harg, Real.sin_pi_div_two_sub]
  have hreindex :
      ∑ θ : Fin W, Real.sin (Real.pi * accuracy x y (h (σ θ)) / 2) ^ 2 =
        ∑ θ : Fin W, Real.sin (Real.pi * accuracy x y (h θ) / 2) ^ 2 :=
    Equiv.sum_comp σ (fun θ ↦ Real.sin (Real.pi * accuracy x y (h θ) / 2) ^ 2)
  have hadd :
      (∑ θ : Fin W, Real.sin (Real.pi * accuracy x y (h θ) / 2) ^ 2) +
        ∑ θ : Fin W, Real.sin (Real.pi * accuracy x y (h (σ θ)) / 2) ^ 2 = W := by
    rw [← sum_add_distrib]
    simp_rw [hpair, Real.sin_sq_add_cos_sq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
  linarith

/-- For any monotone nonnegative function `g` on `[0, 1]`, negation pairing guarantees that
`∑ θ, g(a_θ) ≥ (W / 2) * g(1 / 2)`. -/
theorem sum_comp_accuracy_ge_of_negationPairing [NeZero N] {x : Fin N → X} {y : Fin N → Bool}
    {h : Fin W → X → Bool} {g : ℝ → ℝ}
    (hp : HasNegationPairing h)
    (hg_mono : MonotoneOn g (Set.Icc 0 1))
    (hg_nonneg : ∀ a ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g a) :
    (W : ℝ) * g (1 / 2) / 2 ≤ ∑ θ : Fin W, g (accuracy x y (h θ)) := by
  rcases hp with ⟨σ, hσ⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hpair_ge : ∀ θ : Fin W,
      g (1 / 2) ≤ g (accuracy x y (h θ)) + g (accuracy x y (h (σ θ))) := by
    intro θ
    have hfun : h (σ θ) = fun z ↦ !(h θ z) := funext (hσ θ)
    have hacc1 : accuracy x y (h θ) ∈ Set.Icc (0 : ℝ) 1 := accuracy_mem_Icc x y (h θ)
    have hacc2 : accuracy x y (h (σ θ)) ∈ Set.Icc (0 : ℝ) 1 := accuracy_mem_Icc x y (h (σ θ))
    have hsum1 : accuracy x y (h θ) + accuracy x y (h (σ θ)) = 1 := by
      rw [hfun, accuracy_not]; ring
    by_cases hle : (1 / 2 : ℝ) ≤ accuracy x y (h θ)
    · have h1 : g (1 / 2) ≤ g (accuracy x y (h θ)) := hg_mono hhalf hacc1 hle
      have h2 : 0 ≤ g (accuracy x y (h (σ θ))) := hg_nonneg _ hacc2
      linarith
    · have hle2 : (1 / 2 : ℝ) ≤ accuracy x y (h (σ θ)) := by linarith
      have h1 : 0 ≤ g (accuracy x y (h θ)) := hg_nonneg _ hacc1
      have h2 : g (1 / 2) ≤ g (accuracy x y (h (σ θ))) := hg_mono hhalf hacc2 hle2
      linarith
  have hreindex :
      ∑ θ : Fin W, g (accuracy x y (h (σ θ))) = ∑ θ : Fin W, g (accuracy x y (h θ)) :=
    Equiv.sum_comp σ (fun θ ↦ g (accuracy x y (h θ)))
  have hsum_ge :
      (W : ℝ) * g (1 / 2) ≤
        (∑ θ : Fin W, g (accuracy x y (h θ))) + ∑ θ : Fin W, g (accuracy x y (h (σ θ))) := by
    rw [← sum_add_distrib]
    calc
      (W : ℝ) * g (1 / 2) = ∑ _θ : Fin W, g (1 / 2) := by
        simp [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ θ : Fin W, (g (accuracy x y (h θ)) + g (accuracy x y (h (σ θ)))) :=
        sum_le_sum fun θ _ ↦ hpair_ge θ
  linarith

end NegationClosure

end Papers.arxiv_2102_00949
