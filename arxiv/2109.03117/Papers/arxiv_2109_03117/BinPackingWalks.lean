module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "An online bin-packing
   problem with an underlying ternary structure", arXiv:2109.03117 (2021-09-07),
   https://arxiv.org/abs/2109.03117. Original paper copyright (c) 2021 Helmut Prodinger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.Rescale

import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Online Bin-Packing Ternary Walks, Generating Series, and Kernel Equations

Formalizes the state diagrams, $n$-step walk probabilities (`PMF`), univariate and bivariate
generating series, mod-$3$ invariants, variable rescalings, and kernel equations for both models
in Helmut Prodinger, *"An online bin-packing problem with an underlying ternary structure"*
(`arXiv:2109.03117`).

## Main declarations

* **State space**: `BinPackingState`, `binPackingStateEquivOptionNat`.
* **First model (Section 2)**: `FirstArrival`, `stepFirst`, `arrivalProbFirst`, `firstPathDest`,
  `firstPathWeight`, `firstWalkProb`, `firstWalkProb_succ_*`, `sum_firstWalkProb_eq_one`,
  `firstStatePMF`, `firstWalkProb_eq_zero_of_two_mul_lt`,
  `firstWalkProb_boxes_eq_zero_of_not_dvd`, `firstWalkProb_beta_eq_zero_of_mod_ne_one`,
  `firstSeries`, `firstBetaSeries`, `firstStateSeries`, `firstBeta`, `firstBivariate`,
  `firstZeroSeriesX`, `firstRescaled`, `rescale_firstBivariate_eq_map_expand`,
  `firstBivariate_kernel_eq`, `firstRescaled_kernel_eq`.
* **Dual model (Section 3)**: `DualArrival`, `stepDual`, `arrivalProbDual`, `dualPathDest`,
  `dualPathWeight`, `dualWalkProb`, `dualWalkProb_succ_*`, `sum_dualWalkProb_eq_one`,
  `dualStatePMF`, `dualWalkProb_eq_zero_of_lt`, `dualWalkProb_boxes_eq_zero_of_mod_ne`,
  `dualWalkProb_beta_eq_zero_of_mod_ne_two`, `dualSeries`, `dualBetaSeries`, `dualStateSeries`,
  `dualBeta`, `dualBivariate`, `dualZeroSeriesX`, `dualOneShiftSeriesX`, `dualRescaled`,
  `dualBivariate_eq_rescale_map_expand`, `dualBivariate_kernel_eq`, `dualRescaled_kernel_eq`.

## Source correspondence

Sections 2–3 of `main.tex` (`arXiv:2109.03117v1`).
-/

@[expose] public section
namespace Papers.arxiv_2109_03117

open scoped ENNReal NNReal
open PowerSeries

/-! ### Shared State Space -/

/-- States of the ternary bin-packing chain: `boxes i` ($i$ bins at `2/3`) or `beta` (`1/3`). -/
inductive BinPackingState : Type | boxes (i : ℕ) | beta deriving DecidableEq, Repr
/-- Default initial state `boxes 0`. -/
instance : Inhabited BinPackingState := ⟨.boxes 0⟩
@[simp] theorem default_binPackingState : (default : BinPackingState) = .boxes 0 := rfl
/-- Explicit equivalence between `BinPackingState` and `Option ℕ`. -/
def binPackingStateEquivOptionNat : BinPackingState ≃ Option ℕ where
  toFun | .boxes i => some i | .beta => none
  invFun | some i => .boxes i | none => .beta
  left_inv s := by cases s <;> rfl
  right_inv o := by cases o <;> rfl
@[simp] theorem binPackingStateEquivOptionNat_boxes (i : ℕ) :
    binPackingStateEquivOptionNat (.boxes i) = some i := rfl
@[simp] theorem binPackingStateEquivOptionNat_beta :
    binPackingStateEquivOptionNat .beta = none := rfl
@[simp] theorem binPackingStateEquivOptionNat_symm_some (i : ℕ) :
    binPackingStateEquivOptionNat.symm (some i) = .boxes i := rfl
@[simp] theorem binPackingStateEquivOptionNat_symm_none :
    binPackingStateEquivOptionNat.symm none = .beta := rfl
/-- Countability of `BinPackingState`. -/
instance : Countable BinPackingState :=
  Function.Injective.countable binPackingStateEquivOptionNat.injective

/-! ### Private Helpers -/

section Helpers
private lemma foldl_snoc {α β : Type*} (step : β → α → β) {n : ℕ} (w : Fin n → α) (a : α)
    (init : β) : Fin.foldl (n + 1) (fun s k ↦ step s (Fin.snoc (α := fun _ ↦ α) w a k)) init =
      step (Fin.foldl n (fun s k ↦ step s (w k)) init) a := by rw [Fin.foldl_succ_last]; simp
private lemma foldl_invariant {α : Type*} (step : BinPackingState → α → BinPackingState)
    (P : ℕ → BinPackingState → Prop) (h0 : P 0 (.boxes 0))
    (hstep : ∀ n s a, P n s → P (n + 1) (step s a)) :
    ∀ n (w : Fin n → α), P n (Fin.foldl n (fun s k ↦ step s (w k)) (.boxes 0))
  | 0, _ => by simpa [Fin.foldl_zero] using h0
  | n + 1, w => by
    let p := (Fin.snocEquiv (fun _ ↦ α)).symm w
    have hw : w = Fin.snoc (α := fun _ ↦ α) p.2 p.1 :=
      ((Fin.snocEquiv (fun _ ↦ α)).apply_symm_apply w).symm
    rw [hw, foldl_snoc]; exact hstep n _ p.1 (foldl_invariant step P h0 hstep n p.2)
private lemma walkProb_succ_pair {α R : Type*} [DecidableEq α] [Fintype α] [CommSemiring R]
    {step : BinPackingState → α → BinPackingState} {prob : α → R} {a₁ a₂ : α} (hne : a₁ ≠ a₂)
    (huniv : (Finset.univ : Finset α) = {a₁, a₂}) (n : ℕ) (s : BinPackingState) :
    (∑ w : Fin (n + 1) → α, if Fin.foldl (n + 1) (fun st k ↦ step st (w k)) (.boxes 0) = s
      then ∏ k : Fin (n + 1), prob (w k) else 0) =
      prob a₁ * (∑ w : Fin n → α, if step (Fin.foldl n (fun st k ↦ step st (w k)) (.boxes 0)) a₁
        = s then ∏ k : Fin n, prob (w k) else 0) +
      prob a₂ * (∑ w : Fin n → α, if step (Fin.foldl n (fun st k ↦ step st (w k)) (.boxes 0)) a₂
        = s then ∏ k : Fin n, prob (w k) else 0) := by
  rw [(Fintype.sum_equiv (Fin.snocEquiv (fun _ ↦ α)) _ _ fun _ ↦ rfl).symm,
    Fintype.sum_prod_type, show (∑ a : α, _) = ∑ a ∈ ({a₁, a₂} : Finset α), _ by rw [← huniv],
    Finset.sum_pair hne]
  have hterm (a : α) : (∑ w : Fin n → α, if Fin.foldl (n + 1) (fun st k ↦
      step st ((Fin.snocEquiv (fun _ ↦ α)) (a, w) k)) (.boxes 0) = s then
      ∏ k : Fin (n + 1), prob ((Fin.snocEquiv (fun _ ↦ α)) (a, w) k) else 0) =
      prob a * (∑ w : Fin n → α, if step (Fin.foldl n (fun st k ↦ step st (w k)) (.boxes 0)) a = s
        then ∏ k : Fin n, prob (w k) else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hprod : (∏ k : Fin (n + 1), prob (Fin.snoc (α := fun _ ↦ α) w a k)) =
        (∏ k : Fin n, prob (w k)) * prob a := by
      rw [← Fin.prod_snoc (prob a) (fun k ↦ prob (w k))]
      exact Finset.prod_congr rfl fun k _ ↦ by cases k using Fin.lastCases <;> simp
    rw [Fin.snocEquiv_apply, foldl_snoc, hprod]; split_ifs <;> ring
  rw [hterm a₁, hterm a₂]
private lemma walkProb_succ_right {α R : Type*} [DecidableEq α] [Fintype α] [CommSemiring R]
    {step : BinPackingState → α → BinPackingState} {prob : α → R} {a₁ a₂ : α} (hne : a₁ ≠ a₂)
    (huniv : (Finset.univ : Finset α) = {a₁, a₂}) {n : ℕ} {s t₀ : BinPackingState}
    (h1 : ∀ t, step t a₁ ≠ s) (h2 : ∀ t, step t a₂ = s ↔ t = t₀) :
    (∑ w : Fin (n + 1) → α, if Fin.foldl (n + 1) (fun st k ↦ step st (w k)) (.boxes 0) = s
      then ∏ k : Fin (n + 1), prob (w k) else 0) = prob a₂ * ∑ w : Fin n → α,
      if Fin.foldl n (fun st k ↦ step st (w k)) (.boxes 0) = t₀ then
        ∏ k : Fin n, prob (w k) else 0 := by
  rw [walkProb_succ_pair hne huniv n s]
  have hs1 : ∀ t, step t a₁ = s ↔ False := fun t ↦ iff_false_intro (h1 t)
  simp_rw [hs1, h2]; simp
private lemma walkProb_succ_both {α R : Type*} [DecidableEq α] [Fintype α] [CommSemiring R]
    {step : BinPackingState → α → BinPackingState} {prob : α → R} {a₁ a₂ : α} (hne : a₁ ≠ a₂)
    (huniv : (Finset.univ : Finset α) = {a₁, a₂}) {n : ℕ} {s t₁ t₂ : BinPackingState}
    (h1 : ∀ t, step t a₁ = s ↔ t = t₁) (h2 : ∀ t, step t a₂ = s ↔ t = t₂) :
    (∑ w : Fin (n + 1) → α, if Fin.foldl (n + 1) (fun st k ↦ step st (w k)) (.boxes 0) = s
      then ∏ k : Fin (n + 1), prob (w k) else 0) =
      prob a₁ * (∑ w : Fin n → α, if Fin.foldl n (fun st k ↦ step st (w k)) (.boxes 0) = t₁
        then ∏ k : Fin n, prob (w k) else 0) + prob a₂ * (∑ w : Fin n → α,
        if Fin.foldl n (fun st k ↦ step st (w k)) (.boxes 0) = t₂ then
          ∏ k : Fin n, prob (w k) else 0) := by
  rw [walkProb_succ_pair hne huniv n s]; simp_rw [h1, h2]
private lemma walkProb_succ_dup {α R : Type*} [DecidableEq α] [Fintype α] [CommSemiring R]
    {step : BinPackingState → α → BinPackingState} {prob : α → R} {a₁ a₂ : α} (hne : a₁ ≠ a₂)
    (huniv : (Finset.univ : Finset α) = {a₁, a₂}) {n : ℕ} {s t₁ t₂ : BinPackingState}
    (htne : t₁ ≠ t₂) (h1 : ∀ t, step t a₁ = s ↔ t = t₁)
    (h2 : ∀ t, step t a₂ = s ↔ t = t₁ ∨ t = t₂) :
    (∑ w : Fin (n + 1) → α, if Fin.foldl (n + 1) (fun st k ↦ step st (w k)) (.boxes 0) = s
      then ∏ k : Fin (n + 1), prob (w k) else 0) =
      (prob a₁ + prob a₂) * (∑ w : Fin n → α, if Fin.foldl n (fun st k ↦ step st (w k))
        (.boxes 0) = t₁ then ∏ k : Fin n, prob (w k) else 0) + prob a₂ * (∑ w : Fin n → α,
        if Fin.foldl n (fun st k ↦ step st (w k)) (.boxes 0) = t₂ then
          ∏ k : Fin n, prob (w k) else 0) := by
  rw [walkProb_succ_pair hne huniv n s]; simp_rw [h1, h2]
  have hsplit : (∑ w : Fin n → α, if Fin.foldl n (fun st k ↦ step st (w k)) (.boxes 0) = t₁ ∨
      Fin.foldl n (fun st k ↦ step st (w k)) (.boxes 0) = t₂ then ∏ k : Fin n, prob (w k) else 0) =
      (∑ w : Fin n → α, if Fin.foldl n (fun st k ↦ step st (w k)) (.boxes 0) = t₁
        then ∏ k : Fin n, prob (w k) else 0) + (∑ w : Fin n → α,
        if Fin.foldl n (fun st k ↦ step st (w k)) (.boxes 0) = t₂
        then ∏ k : Fin n, prob (w k) else 0) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw1 : Fin.foldl n (fun st k ↦ step st (w k)) (.boxes 0) = t₁
    · simp [hw1, htne]
    · by_cases hw2 : Fin.foldl n (fun st k ↦ step st (w k)) (.boxes 0) = t₂ <;>
        simp [hw1, hw2, htne.symm]
  rw [hsplit]; ring
private lemma walkProb_eq_zero_of_all_ne {α R : Type*} [Fintype α] [CommSemiring R] {n : ℕ}
    (dest : (Fin n → α) → BinPackingState) (weight : (Fin n → α) → R) {s : BinPackingState}
    (h : ∀ w : Fin n → α, dest w ≠ s) :
    (∑ w : Fin n → α, if dest w = s then weight w else 0) = 0 :=
  Finset.sum_eq_zero fun w _ ↦ ite_eq_right fun hw ↦ False.elim (h w hw)
private lemma sum_walkProb_boxes_add_beta_aux {α R : Type*} [Fintype α] [CommSemiring R] {n : ℕ}
    (dest : (Fin n → α) → BinPackingState) (prob : α → R) (m : ℕ)
    (hbound : ∀ w : Fin n → α, dest w = .beta ∨ ∃ i < m, dest w = .boxes i) :
    (∑ i ∈ Finset.range m, ∑ w : Fin n → α,
      if dest w = .boxes i then ∏ k : Fin n, prob (w k) else 0) +
      (∑ w : Fin n → α, if dest w = .beta then ∏ k : Fin n, prob (w k) else 0) =
      (∑ a : α, prob a) ^ n := by
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]; trans ∑ w : Fin n → α, ∏ k : Fin n, prob (w k)
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rcases hbound w with hbeta | ⟨j, hj, hbox⟩
    · rw [hbeta]; simp
    · rw [hbox, Finset.sum_eq_single j (fun i _ hij ↦ ite_eq_right (fun h ↦ hij (by cases h; rfl)))
        (fun hm ↦ False.elim (hm (Finset.mem_range.2 hj))), ite_eq_left rfl]; simp
  · exact (Fintype.sum_pow prob n).symm
private lemma walkProb_nnrat_cast {α : Type*} [Fintype α] {n : ℕ}
    (dest : (Fin n → α) → BinPackingState) (probNN : α → ℚ≥0) (probQ : α → ℚ)
    (hprob : ∀ a, (probNN a : ℚ) = probQ a) (s : BinPackingState) :
    ((∑ w : Fin n → α, if dest w = s then ∏ k : Fin n, probNN (w k) else 0 : ℚ≥0) : ℚ) =
      ∑ w : Fin n → α, if dest w = s then ∏ k : Fin n, probQ (w k) else 0 := by
  simp only [← NNRat.coe_coeHom, map_sum, map_prod, apply_ite (⇑NNRat.coeHom), map_zero]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs <;> [exact Finset.prod_congr rfl fun k _ ↦ hprob (w k); rfl]
private lemma ofReal_rat_eq_nnratCast {qNN : ℚ≥0} {q : ℚ} (hq : (qNN : ℚ) = q) :
    ENNReal.ofReal (q : ℝ) = (qNN : ℝ≥0∞) := by
  rw [← hq, show ((qNN : ℚ) : ℝ) = ((qNN : ℝ≥0) : ℝ) by norm_cast,
    ENNReal.ofReal_coe_nnreal, ENNReal.coe_nnratCast]
private lemma expand_three_eq_X_pow_mul {f s : PowerSeries ℚ} (j : ℕ)
    (hcoeff : ∀ N : ℕ, coeff N s = if j ≤ 3 * N then coeff (3 * N - j) f else 0)
    (hmod : ∀ n : ℕ, ¬ 3 ∣ (n + j) → coeff n f = 0) : expand 3 (by decide) s = X ^ j * f := by
  ext n; rw [coeff_expand, coeff_X_pow_mul']
  split_ifs with hdvd hle1 hle2
  · obtain ⟨N, rfl⟩ := hdvd; rw [Nat.mul_div_cancel_left N (by decide), hcoeff N, ite_eq_left hle1]
  · obtain ⟨N, rfl⟩ := hdvd; rw [Nat.mul_div_cancel_left N (by decide), hcoeff N, ite_eq_right hle1]
  · exact (hmod (n - j) (fun h ↦ hdvd (by rwa [Nat.sub_add_cancel hle2] at h))).symm
  · rfl
private lemma cancel_C_X_pow {a b : PowerSeries (PowerSeries ℚ)} (k : ℕ)
    (h : C (X ^ k) * a = C (X ^ k) * b) : a = b :=
  PowerSeries.ext fun j ↦ X_pow_mul_cancel <| by
    have hj := congrArg (coeff j) h; simpa only [coeff_C_mul] using hj
private lemma rescale_X_injective {a b : PowerSeries (PowerSeries ℚ)}
    (h : rescale X a = rescale X b) : a = b :=
  PowerSeries.ext fun j ↦ X_pow_mul_cancel <| by
    have hj := congrArg (coeff j) h; simpa only [coeff_rescale] using hj
private lemma three_mul_C_mul (a b : ℚ) (h : 3 * a = b) (f : PowerSeries ℚ) :
    (3 : PowerSeries ℚ) * (C a * f) = C b * f := by rw [← mul_assoc, ← map_ofNat C 3, ← map_mul, h]
private lemma coeff_X_mul_eq {R : Type*} [Semiring R] (n : ℕ) (φ : PowerSeries R) :
    coeff n (X * φ) = if 1 ≤ n then coeff (n - 1) φ else 0 := by
  rw [← pow_one (X : PowerSeries R), coeff_X_pow_mul']
end Helpers

/-! ### Section 2: The First Model -/

/-- Arrival types in the first model (`doubleLarge` for `2/3 + 2/3`, `singleSmall` for `1/3`). -/
inductive FirstArrival : Type | doubleLarge | singleSmall deriving DecidableEq, Repr
instance : Fintype FirstArrival where
  elems := {.doubleLarge, .singleSmall}; complete a := by cases a <;> simp
@[simp] theorem sum_firstArrival {M : Type*} [AddCommMonoid M] (f : FirstArrival → M) :
    ∑ a : FirstArrival, f a = f .doubleLarge + f .singleSmall := Finset.sum_pair (by decide)
/-- One-step transition function for the first online bin-packing model. -/
def stepFirst : BinPackingState → FirstArrival → BinPackingState
  | .boxes i, .doubleLarge => .boxes (i + 2) | .boxes 0, .singleSmall => .beta
  | .boxes (i + 1), .singleSmall => .boxes i | .beta, _ => .boxes 1
theorem stepFirst_def (s : BinPackingState) (a : FirstArrival) : stepFirst s a = match s, a with
  | .boxes i, .doubleLarge => .boxes (i + 2) | .boxes 0, .singleSmall => .beta
  | .boxes (i + 1), .singleSmall => .boxes i | .beta, _ => .boxes 1 := rfl
@[simp] theorem stepFirst_boxes_doubleLarge (i : ℕ) :
    stepFirst (.boxes i) .doubleLarge = .boxes (i + 2) := rfl
@[simp] theorem stepFirst_boxes_zero_singleSmall : stepFirst (.boxes 0) .singleSmall = .beta := rfl
@[simp] theorem stepFirst_boxes_succ_singleSmall (i : ℕ) :
    stepFirst (.boxes (i + 1)) .singleSmall = .boxes i := rfl
@[simp] theorem stepFirst_beta (a : FirstArrival) : stepFirst .beta a = .boxes 1 := by
  cases a <;> rfl
/-- Arrival probability weight in the first model (`p` for `doubleLarge`, `q` for `singleSmall`). -/
def arrivalProbFirst {R : Type*} (p q : R) : FirstArrival → R
  | .doubleLarge => p | .singleSmall => q
theorem arrivalProbFirst_def {R : Type*} (p q : R) (a : FirstArrival) :
    arrivalProbFirst p q a = match a with | .doubleLarge => p | .singleSmall => q := rfl
@[simp] theorem arrivalProbFirst_doubleLarge {R : Type*} (p q : R) :
    arrivalProbFirst p q .doubleLarge = p := rfl
@[simp] theorem arrivalProbFirst_singleSmall {R : Type*} (p q : R) :
    arrivalProbFirst p q .singleSmall = q := rfl
/-- Destination state after `n` arrivals `w : Fin n → FirstArrival` starting at `boxes 0`. -/
def firstPathDest {n : ℕ} (w : Fin n → FirstArrival) : BinPackingState :=
  Fin.foldl n (fun s k ↦ stepFirst s (w k)) (.boxes 0)
theorem firstPathDest_def {n : ℕ} (w : Fin n → FirstArrival) :
    firstPathDest w = Fin.foldl n (fun s k ↦ stepFirst s (w k)) (.boxes 0) := rfl
@[simp] theorem firstPathDest_zero (w : Fin 0 → FirstArrival) : firstPathDest w = .boxes 0 := rfl
@[simp] theorem firstPathDest_snoc {n : ℕ} (w : Fin n → FirstArrival) (a : FirstArrival) :
    firstPathDest (Fin.snoc w a) = stepFirst (firstPathDest w) a :=
  foldl_snoc stepFirst w a (.boxes 0)
/-- Probability weight of an `n`-step arrival sequence `w : Fin n → FirstArrival`. -/
def firstPathWeight {R : Type*} [CommSemiring R] (p q : R) {n : ℕ}
    (w : Fin n → FirstArrival) : R := ∏ k : Fin n, arrivalProbFirst p q (w k)
theorem firstPathWeight_def {R : Type*} [CommSemiring R] (p q : R) {n : ℕ}
    (w : Fin n → FirstArrival) : firstPathWeight p q w = ∏ k : Fin n, arrivalProbFirst p q (w k) :=
  rfl
@[simp] theorem firstPathWeight_zero {R : Type*} [CommSemiring R] (p q : R)
    (w : Fin 0 → FirstArrival) : firstPathWeight p q w = 1 := rfl
@[simp] theorem firstPathWeight_snoc {R : Type*} [CommSemiring R] (p q : R) {n : ℕ}
    (w : Fin n → FirstArrival) (a : FirstArrival) :
    firstPathWeight p q (Fin.snoc w a) = firstPathWeight p q w * arrivalProbFirst p q a := by
  rw [firstPathWeight_def, firstPathWeight_def, ← Fin.prod_snoc (arrivalProbFirst p q a)]
  exact Finset.prod_congr rfl fun k _ ↦ by cases k using Fin.lastCases <;> simp
/-- Nonnegativity of `firstPathWeight` when `0 ≤ p` and `0 ≤ q`. -/
theorem firstPathWeight_nonneg {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {p q : R} (hp : 0 ≤ p) (hq : 0 ≤ q) {n : ℕ} (w : Fin n → FirstArrival) :
    0 ≤ firstPathWeight p q w := Finset.prod_nonneg fun k _ ↦ by cases w k <;> simp [hp, hq]
/-- Probability of reaching state `s` in `n` steps in the first model. -/
noncomputable def firstWalkProb {R : Type*} [CommSemiring R] (p q : R) (n : ℕ)
    (s : BinPackingState) : R :=
  ∑ w : Fin n → FirstArrival, if firstPathDest w = s then firstPathWeight p q w else 0
theorem firstWalkProb_def {R : Type*} [CommSemiring R] (p q : R) (n : ℕ) (s : BinPackingState) :
    firstWalkProb p q n s =
      ∑ w : Fin n → FirstArrival, if firstPathDest w = s then firstPathWeight p q w else 0 := rfl

private lemma firstPathDest_bound {n : ℕ} (w : Fin n → FirstArrival) :
    firstPathDest w = .beta ∨ ∃ i ≤ 2 * n, firstPathDest w = .boxes i := by
  refine foldl_invariant stepFirst (fun k s ↦ s = .beta ∨ ∃ i ≤ 2 * k, s = .boxes i)
    (Or.inr ⟨0, le_rfl, rfl⟩) (fun k s a hs ↦ ?_) n w
  rcases hs with rfl | ⟨i, hi, rfl⟩; · exact Or.inr ⟨1, by omega, by simp⟩
  cases a with
  | doubleLarge => exact Or.inr ⟨i + 2, by omega, by simp⟩
  | singleSmall =>
    cases i with | zero => exact Or.inl rfl | succ m => exact Or.inr ⟨m, by omega, by simp⟩
private lemma firstPathDest_mod_three {n : ℕ} (w : Fin n → FirstArrival) :
    match firstPathDest w with | .boxes i => 3 ∣ n + i | .beta => n % 3 = 1 := by
  refine foldl_invariant stepFirst
    (fun k s ↦ match s with | .boxes i => 3 ∣ k + i | .beta => k % 3 = 1)
    (by simp) (fun k s a hs ↦ ?_) n w
  cases s with
  | beta => cases a <;> simp at hs ⊢ <;> omega
  | boxes j => simp only at hs; cases a with
    | doubleLarge => simp; omega
    | singleSmall => cases j <;> simp <;> omega
section FirstWalk
variable {R : Type*} [CommSemiring R]
/-- Base value of `firstWalkProb` at `n = 0`. -/
theorem firstWalkProb_zero (p q : R) (s : BinPackingState) :
    firstWalkProb p q 0 s = if (.boxes 0 : BinPackingState) = s then 1 else 0 := by
  simp only [firstWalkProb_def, firstPathDest_zero, firstPathWeight_zero, Fintype.sum_unique]
  split_ifs with h <;> simp [h]
@[simp] theorem firstWalkProb_zero_boxes_zero (p q : R) :
    firstWalkProb p q 0 (.boxes 0) = 1 := by rw [firstWalkProb_zero, ite_eq_left rfl]
@[simp] theorem firstWalkProb_zero_boxes_succ (p q : R) (i : ℕ) :
    firstWalkProb p q 0 (.boxes (i + 1)) = 0 := by rw [firstWalkProb_zero, ite_eq_right (by simp)]
@[simp] theorem firstWalkProb_zero_beta (p q : R) :
    firstWalkProb p q 0 .beta = 0 := by rw [firstWalkProb_zero, ite_eq_right (by simp)]
/-- Chapman–Kolmogorov one-step recurrence at `boxes 0` in the first model. -/
theorem firstWalkProb_succ_boxes_zero (p q : R) (n : ℕ) :
    firstWalkProb p q (n + 1) (.boxes 0) = q * firstWalkProb p q n (.boxes 1) := by
  simp only [firstWalkProb_def, firstPathDest_def, firstPathWeight_def]
  exact walkProb_succ_right (by decide : FirstArrival.doubleLarge ≠ .singleSmall) rfl
    (fun t ↦ by cases t <;> simp) (fun t ↦ by rcases t with ⟨_ | j⟩ | _ <;> simp)
/-- Chapman–Kolmogorov one-step recurrence at `beta` in the first model. -/
theorem firstWalkProb_succ_beta (p q : R) (n : ℕ) :
    firstWalkProb p q (n + 1) .beta = q * firstWalkProb p q n (.boxes 0) := by
  simp only [firstWalkProb_def, firstPathDest_def, firstPathWeight_def]
  exact walkProb_succ_right (by decide : FirstArrival.doubleLarge ≠ .singleSmall) rfl
    (fun t ↦ by cases t <;> simp) (fun t ↦ by rcases t with ⟨_ | j⟩ | _ <;> simp)
/-- Chapman–Kolmogorov one-step recurrence at `boxes 1` in the first model. -/
theorem firstWalkProb_succ_boxes_one (p q : R) (n : ℕ) : firstWalkProb p q (n + 1) (.boxes 1) =
    (p + q) * firstWalkProb p q n .beta + q * firstWalkProb p q n (.boxes 2) := by
  simp only [firstWalkProb_def, firstPathDest_def, firstPathWeight_def]
  exact walkProb_succ_dup (by decide : FirstArrival.doubleLarge ≠ .singleSmall) rfl (by simp)
    (fun t ↦ by cases t <;> simp) (fun t ↦ by rcases t with ⟨_ | _ | _ | j⟩ | _ <;> simp)
/-- Chapman–Kolmogorov one-step recurrence at `boxes (i + 2)` in the first model. -/
theorem firstWalkProb_succ_boxes_add_two (p q : R) (n i : ℕ) :
    firstWalkProb p q (n + 1) (.boxes (i + 2)) =
      p * firstWalkProb p q n (.boxes i) + q * firstWalkProb p q n (.boxes (i + 3)) := by
  simp only [firstWalkProb_def, firstPathDest_def, firstPathWeight_def]
  exact walkProb_succ_both (by decide : FirstArrival.doubleLarge ≠ .singleSmall) rfl
    (fun t ↦ by cases t <;> simp) (fun t ↦ by rcases t with ⟨_ | j⟩ | _ <;> simp)
/-- States `boxes i` with `2 * n < i` are unreachable in `n` steps in the first model. -/
theorem firstWalkProb_eq_zero_of_two_mul_lt (p q : R) {n i : ℕ} (hi : 2 * n < i) :
    firstWalkProb p q n (.boxes i) = 0 :=
  walkProb_eq_zero_of_all_ne firstPathDest (firstPathWeight p q) fun w h ↦ by
    rcases firstPathDest_bound w with hbeta | ⟨j, hj, hbox⟩ <;>
      [simp [hbeta] at h; (rw [hbox] at h; cases h; omega)]
/-- Total mass of `firstWalkProb` over reachable states equals `(p + q) ^ n`. -/
theorem sum_firstWalkProb_eq_pow (p q : R) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 1), firstWalkProb p q n (.boxes i) +
      firstWalkProb p q n .beta = (p + q) ^ n := by
  have hbound : ∀ w : Fin n → FirstArrival,
      firstPathDest w = .beta ∨ ∃ i < 2 * n + 1, firstPathDest w = .boxes i := fun w ↦ by
    rcases firstPathDest_bound w with h | ⟨i, hi, h⟩ <;>
      [exact Or.inl h; exact Or.inr ⟨i, Nat.lt_succ_of_le hi, h⟩]
  simpa only [firstWalkProb_def, firstPathWeight_def, sum_firstArrival,
    arrivalProbFirst_doubleLarge, arrivalProbFirst_singleSmall] using
    sum_walkProb_boxes_add_beta_aux firstPathDest (arrivalProbFirst p q) (2 * n + 1) hbound
/-- When `p + q = 1`, the probabilities `firstWalkProb p q n` sum to `1`. -/
theorem sum_firstWalkProb_eq_one {p q : R} (hpq : p + q = 1) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n + 1), firstWalkProb p q n (.boxes i) +
      firstWalkProb p q n .beta = 1 := by rw [sum_firstWalkProb_eq_pow, hpq, one_pow]
/-- In the first model, `boxes i` is unreachable in `n` steps unless `3 ∣ (n + i)`. -/
theorem firstWalkProb_boxes_eq_zero_of_not_dvd (p q : R) {n i : ℕ} (h : ¬ 3 ∣ (n + i)) :
    firstWalkProb p q n (.boxes i) = 0 :=
  walkProb_eq_zero_of_all_ne firstPathDest (firstPathWeight p q) fun w hw ↦
    h (by have hm := firstPathDest_mod_three w; rw [hw] at hm; exact hm)
/-- In the first model, `beta` is unreachable in `n` steps unless `n % 3 = 1`. -/
theorem firstWalkProb_beta_eq_zero_of_mod_ne_one (p q : R) {n : ℕ} (h : n % 3 ≠ 1) :
    firstWalkProb p q n .beta = 0 :=
  walkProb_eq_zero_of_all_ne firstPathDest (firstPathWeight p q) fun w hw ↦
    h (by have hm := firstPathDest_mod_three w; rw [hw] at hm; exact hm)
end FirstWalk
/-- Nonnegativity of `firstWalkProb` when `0 ≤ p` and `0 ≤ q`. -/
theorem firstWalkProb_nonneg {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {p q : R} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) (s : BinPackingState) :
    0 ≤ firstWalkProb p q n s := by
  rw [firstWalkProb_def]; exact Finset.sum_nonneg fun w _ ↦ by
    split_ifs <;> [exact firstPathWeight_nonneg hp hq w; exact le_rfl]
/-- PMF on `BinPackingState` after `n` steps of the balanced first model (`p = 1/3`, `q = 2/3`). -/
noncomputable def firstStatePMF (n : ℕ) : PMF BinPackingState :=
  PMF.ofFinset (fun s ↦ ENNReal.ofReal ((firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) n s : ℚ) : ℝ))
    (insert .beta ((Finset.range (2 * n + 1)).image .boxes))
    (by
      have hnn : ∀ i ∈ Finset.range (2 * n + 1),
          0 ≤ ((firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) n (.boxes i) : ℚ) : ℝ) := fun i _ ↦
        Rat.cast_nonneg.2 (firstWalkProb_nonneg (R := ℚ) (by norm_num) (by norm_num) n (.boxes i))
      rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl),
        ← ENNReal.ofReal_sum_of_nonneg hnn, ← ENNReal.ofReal_add (Rat.cast_nonneg.2
          (firstWalkProb_nonneg (R := ℚ) (by norm_num) (by norm_num) n .beta))
          (Finset.sum_nonneg hnn), add_comm, show ∑ i ∈ Finset.range (2 * n + 1),
          ((firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) n (.boxes i) : ℚ) : ℝ) +
          ((firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) n .beta : ℚ) : ℝ) = 1 from by
            exact_mod_cast sum_firstWalkProb_eq_one (by norm_num : (1 / 3 : ℚ) + 2 / 3 = 1) n,
        ENNReal.ofReal_one])
    (fun s hs ↦ by cases s with
      | beta => exact False.elim (hs (Finset.mem_insert_self _ _))
      | boxes i => rw [firstWalkProb_eq_zero_of_two_mul_lt (1 / 3 : ℚ) (2 / 3 : ℚ) (by
          by_contra hle; exact hs (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_range.2 (by omega)))))]; simp)
theorem firstStatePMF_def (n : ℕ) : ⇑(firstStatePMF n) =
    fun s ↦ ENNReal.ofReal ((firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) n s : ℚ) : ℝ) := rfl
@[simp] theorem firstStatePMF_apply (n : ℕ) (s : BinPackingState) : (firstStatePMF n s : ℝ≥0∞) =
    ENNReal.ofReal ((firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) n s : ℚ) : ℝ) := rfl
/-- Pointwise mass of `firstStatePMF n` expressed via `ℚ≥0`. -/
theorem firstStatePMF_apply_nnrat (n : ℕ) (s : BinPackingState) : (firstStatePMF n s : ℝ≥0∞) =
    ((firstWalkProb (1 / 3 : ℚ≥0) (2 / 3 : ℚ≥0) n s : ℚ≥0) : ℝ≥0∞) := by
  rw [firstStatePMF_apply]; exact ofReal_rat_eq_nnratCast (by
    simp only [firstWalkProb_def, firstPathWeight_def]
    exact walkProb_nnrat_cast firstPathDest (arrivalProbFirst (1 / 3 : ℚ≥0) (2 / 3 : ℚ≥0))
      (arrivalProbFirst (1 / 3 : ℚ) (2 / 3 : ℚ)) (fun a ↦ by cases a <;> norm_num) s)
/-- Real-valued mass of `firstStatePMF n` equals the rational walk probability. -/
theorem firstStatePMF_toReal (n : ℕ) (s : BinPackingState) :
    (firstStatePMF n s).toReal = ((firstWalkProb (1 / 3 : ℚ) (2 / 3 : ℚ) n s : ℚ) : ℝ) := by
  rw [firstStatePMF_apply, ENNReal.toReal_ofReal (Rat.cast_nonneg.2
    (firstWalkProb_nonneg (by norm_num) (by norm_num) n s))]

/-! ### Generating Series and Kernel Equations for the First Model -/

/-- Univariate generating series `f_i(z)` for reaching `boxes i` in the first model. -/
noncomputable def firstSeries (p q : ℚ) (i : ℕ) : PowerSeries ℚ :=
  mk fun n ↦ firstWalkProb p q n (.boxes i)
theorem firstSeries_def (p q : ℚ) (i : ℕ) :
    firstSeries p q i = mk fun n ↦ firstWalkProb p q n (.boxes i) := rfl
@[simp] theorem coeff_firstSeries (p q : ℚ) (i n : ℕ) :
    coeff n (firstSeries p q i) = firstWalkProb p q n (.boxes i) := coeff_mk _ _
/-- Univariate generating series `f_β(z)` for reaching `beta` in the first model. -/
noncomputable def firstBetaSeries (p q : ℚ) : PowerSeries ℚ := mk fun n ↦ firstWalkProb p q n .beta
theorem firstBetaSeries_def (p q : ℚ) :
    firstBetaSeries p q = mk fun n ↦ firstWalkProb p q n .beta := rfl
@[simp] theorem coeff_firstBetaSeries (p q : ℚ) (n : ℕ) :
    coeff n (firstBetaSeries p q) = firstWalkProb p q n .beta := coeff_mk _ _
/-- Balanced (`p = 1/3, q = 2/3`) generating series `f_i(z)` in the first model. -/
noncomputable def firstStateSeries (i : ℕ) : PowerSeries ℚ := firstSeries (1 / 3) (2 / 3) i
theorem firstStateSeries_def (i : ℕ) : firstStateSeries i = firstSeries (1 / 3) (2 / 3) i := rfl
@[simp] theorem coeff_firstStateSeries (i n : ℕ) :
    coeff n (firstStateSeries i) = firstWalkProb (1 / 3) (2 / 3) n (.boxes i) :=
  coeff_firstSeries (1 / 3) (2 / 3) i n
/-- Balanced (`p = 1/3, q = 2/3`) generating series `f_β(z)` in the first model. -/
noncomputable def firstBeta : PowerSeries ℚ := firstBetaSeries (1 / 3) (2 / 3)
theorem firstBeta_def : firstBeta = firstBetaSeries (1 / 3) (2 / 3) := rfl
@[simp] theorem coeff_firstBeta (n : ℕ) :
    coeff n firstBeta = firstWalkProb (1 / 3) (2 / 3) n .beta :=
  coeff_firstBetaSeries (1 / 3) (2 / 3) n
/-- Generating series recursion for `firstSeries p q 0`. -/
theorem firstSeries_zero_eq (p q : ℚ) : firstSeries p q 0 = 1 + C q * X * firstSeries p q 1 := by
  ext (_ | n) <;> simp [mul_assoc, firstWalkProb_succ_boxes_zero]
/-- Generating series equation for `firstBetaSeries p q`. -/
theorem firstBetaSeries_eq (p q : ℚ) : firstBetaSeries p q = C q * X * firstSeries p q 0 := by
  ext (_ | n) <;> simp [mul_assoc, firstWalkProb_succ_beta]
/-- Generating series recursion for `firstSeries p q 1` for general parameters `p, q`. -/
theorem firstSeries_one_eq (p q : ℚ) :
    firstSeries p q 1 = C (p + q) * X * firstBetaSeries p q + C q * X * firstSeries p q 2 := by
  ext (_ | n); · simp [mul_assoc]
  rw [coeff_firstSeries, firstWalkProb_succ_boxes_one, map_add (coeff (n + 1)), mul_assoc,
    mul_assoc, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul,
    coeff_firstBetaSeries, coeff_firstSeries]
/-- Generating series recursion for `firstSeries p q 1` when `p + q = 1`. -/
theorem firstSeries_one_eq_of_add_eq_one {p q : ℚ} (hpq : p + q = 1) :
    firstSeries p q 1 = X * firstBetaSeries p q + C q * X * firstSeries p q 2 := by
  rw [firstSeries_one_eq, hpq, map_one, one_mul]
/-- Generating series recursion for `firstSeries p q (i + 2)`. -/
theorem firstSeries_add_two_eq (p q : ℚ) (i : ℕ) :
    firstSeries p q (i + 2) = C p * X * firstSeries p q i + C q * X * firstSeries p q (i + 3) := by
  ext (_ | n) <;> simp [mul_assoc, firstWalkProb_succ_boxes_add_two]
/-- Balanced generating series recursion for `firstStateSeries 0`. -/
theorem firstStateSeries_zero_eq : firstStateSeries 0 = 1 + C (2 / 3) * X * firstStateSeries 1 :=
  firstSeries_zero_eq (1 / 3) (2 / 3)
/-- Balanced generating series equation for `firstBeta`. -/
theorem firstBeta_eq : firstBeta = C (2 / 3) * X * firstStateSeries 0 := firstBetaSeries_eq _ _
/-- Balanced generating series recursion for `firstStateSeries 1`. -/
theorem firstStateSeries_one_eq :
    firstStateSeries 1 = X * firstBeta + C (2 / 3) * X * firstStateSeries 2 :=
  firstSeries_one_eq_of_add_eq_one (by norm_num)
/-- Balanced generating series recursion for `firstStateSeries 1` eliminating `firstBeta`. -/
theorem firstStateSeries_one_eq' : firstStateSeries 1 =
    C (2 / 3) * X ^ 2 * firstStateSeries 0 + C (2 / 3) * X * firstStateSeries 2 := by
  rw [firstStateSeries_one_eq, firstBeta_eq]; ring
/-- Balanced generating series recursion for `firstStateSeries (i + 2)`. -/
theorem firstStateSeries_add_two_eq (i : ℕ) : firstStateSeries (i + 2) =
    C (1 / 3) * X * firstStateSeries i + C (2 / 3) * X * firstStateSeries (i + 3) :=
  firstSeries_add_two_eq (1 / 3) (2 / 3) i
/-- Bivariate generating series `F(u, z) = ∑ j, f_j(z) u^j` for the balanced first model. -/
noncomputable def firstBivariate : PowerSeries (PowerSeries ℚ) := mk firstStateSeries
theorem firstBivariate_def : firstBivariate = mk firstStateSeries := rfl
@[simp] theorem coeff_firstBivariate (j : ℕ) : coeff j firstBivariate = firstStateSeries j :=
  coeff_mk _ _
@[simp] theorem constantCoeff_firstBivariate :
    constantCoeff firstBivariate = firstStateSeries 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_firstBivariate]
/-- `f_0(z)` re-indexed in the variable `x = z^3`. -/
noncomputable def firstZeroSeriesX : PowerSeries ℚ := mk fun N ↦ coeff (3 * N) (firstStateSeries 0)
theorem firstZeroSeriesX_def :
    firstZeroSeriesX = mk fun N ↦ coeff (3 * N) (firstStateSeries 0) := rfl
@[simp] theorem coeff_firstZeroSeriesX (N : ℕ) :
    coeff N firstZeroSeriesX = coeff (3 * N) (firstStateSeries 0) := coeff_mk _ _
@[simp] theorem constantCoeff_firstZeroSeriesX : constantCoeff firstZeroSeriesX = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_firstZeroSeriesX]; simp
/-- Rescaled bivariate generating series `F(z U, z)` written in `(U, x)` with `x = z^3`. -/
noncomputable def firstRescaled : PowerSeries (PowerSeries ℚ) :=
  mk fun j ↦ mk fun N ↦ if j ≤ 3 * N then coeff (3 * N - j) (firstStateSeries j) else 0
theorem firstRescaled_def : firstRescaled = mk fun j ↦ mk fun N ↦
    if j ≤ 3 * N then coeff (3 * N - j) (firstStateSeries j) else 0 := rfl
theorem coeff_firstRescaled (j : ℕ) : coeff j firstRescaled =
    mk fun N ↦ if j ≤ 3 * N then coeff (3 * N - j) (firstStateSeries j) else 0 := coeff_mk _ _
@[simp] theorem coeff_coeff_firstRescaled (j N : ℕ) : coeff N (coeff j firstRescaled) =
    if j ≤ 3 * N then coeff (3 * N - j) (firstStateSeries j) else 0 := by
  rw [coeff_firstRescaled, coeff_mk]
@[simp] theorem constantCoeff_firstRescaled : constantCoeff firstRescaled = firstZeroSeriesX := by
  ext N; rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_firstRescaled,
    coeff_firstZeroSeriesX]; simp
/-- Substituting `x = z^3` into `firstZeroSeriesX` recovers `firstStateSeries 0`. -/
theorem expand_firstZeroSeriesX : expand 3 (by decide) firstZeroSeriesX = firstStateSeries 0 := by
  simpa using expand_three_eq_X_pow_mul (f := firstStateSeries 0) (s := firstZeroSeriesX) 0
    (fun N ↦ by simp) fun n hn ↦ by
      rw [coeff_firstStateSeries]; exact firstWalkProb_boxes_eq_zero_of_not_dvd (1 / 3) (2 / 3) hn
/-- Substituting `x = z^3` into the `U^j`-coefficient of `firstRescaled` gives `z^j f_j(z)`. -/
theorem expand_coeff_firstRescaled (j : ℕ) :
    expand 3 (by decide) (coeff j firstRescaled) = X ^ j * firstStateSeries j :=
  expand_three_eq_X_pow_mul j (fun N ↦ coeff_coeff_firstRescaled j N) fun n hn ↦ by
    rw [coeff_firstStateSeries]; exact firstWalkProb_boxes_eq_zero_of_not_dvd (1 / 3) (2 / 3) hn
/-- Rescaling `firstBivariate` by `u ↦ z U` agrees with `x = z^3` expansion of `firstRescaled`. -/
theorem rescale_firstBivariate_eq_map_expand :
    rescale X firstBivariate = firstRescaled.map (expand 3 (by decide)).toRingHom := by
  refine PowerSeries.ext fun j ↦ ?_
  rw [coeff_rescale, coeff_firstBivariate, coeff_map]; exact (expand_coeff_firstRescaled j).symm
/-- Vanishing of `[x^N U^j] firstRescaled` for `2 * N < j`. -/
theorem firstRescaled_coeff_eq_zero_of_two_mul_lt {j N : ℕ} (h : 2 * N < j) :
    coeff N (coeff j firstRescaled) = 0 := by
  rw [coeff_coeff_firstRescaled]; split_ifs with hjle
  · rw [coeff_firstStateSeries]
    exact firstWalkProb_eq_zero_of_two_mul_lt (1 / 3) (2 / 3) (by omega)
  · rfl
/-- Kernel equation for `firstBivariate` in `(PowerSeries ℚ)⟦X⟧`. -/
theorem firstBivariate_kernel_eq : (C X * X ^ 3 - 3 * X + 2 * C X) * firstBivariate =
    -3 * X - 2 * C (X ^ 2) * X ^ 2 * C (firstStateSeries 0) + 2 * C X * C (firstStateSeries 0) := by
  refine PowerSeries.ext fun j ↦ ?_
  simp only [sub_mul, add_mul, neg_mul, map_sub, map_add, map_neg, mul_assoc, coeff_C_mul,
    coeff_ofNat_mul, coeff_X_pow_mul', coeff_X_mul_eq, coeff_firstBivariate]
  match j with
  | 0 => simp
  | 1 =>
    have h0 : 3 * firstStateSeries 0 = 3 + 2 * (X * firstStateSeries 1) := by
      rw [firstStateSeries_zero_eq, mul_add, mul_one, mul_assoc,
        three_mul_C_mul (2 / 3) 2 (by norm_num), map_ofNat]
    simp only [show ¬(3 ≤ 1) by omega, show ¬(2 ≤ 1) by omega, ↓reduceIte, le_refl, Nat.sub_self,
      coeff_C, one_ne_zero, coeff_X, mul_zero, zero_sub]; linear_combination -h0
  | 2 =>
    have h1 : 3 * firstStateSeries 1 = 2 * (X ^ 2 * firstStateSeries 0) +
        2 * (X * firstStateSeries 2) := by
      rw [firstStateSeries_one_eq', mul_add, mul_assoc, mul_assoc, three_mul_C_mul (2 / 3) 2
        (by norm_num), three_mul_C_mul (2 / 3) 2 (by norm_num), map_ofNat]
    simp only [show ¬(3 ≤ 2) by omega, ↓reduceIte, show 1 ≤ 2 by omega, show 2 - 1 = 1 by rfl,
      le_refl, Nat.sub_self, coeff_X, show (2 ≠ 1) by decide, coeff_C, show (2 ≠ 0) by decide,
      mul_zero, zero_sub]; linear_combination -h1
  | k + 3 =>
    have hk : 3 * firstStateSeries (k + 2) =
        X * firstStateSeries k + 2 * (X * firstStateSeries (k + 3)) := by
      rw [firstStateSeries_add_two_eq, mul_add, mul_assoc, mul_assoc, three_mul_C_mul (1 / 3) 1
        (by norm_num), three_mul_C_mul (2 / 3) 2 (by norm_num), map_one, map_ofNat, one_mul]
    simp only [show 3 ≤ k + 3 by omega, ↓reduceIte, show k + 3 - 3 = k by omega,
      show 1 ≤ k + 3 by omega, show k + 3 - 1 = k + 2 by omega, show 2 ≤ k + 3 by omega,
      show k + 3 - 2 ≠ 0 by omega, coeff_X, show k + 3 ≠ 1 by omega, coeff_C,
      show k + 3 ≠ 0 by omega, mul_zero, add_zero]; linear_combination -hk
/-- Rescaled kernel equation for `firstRescaled` in `(PowerSeries ℚ)⟦X⟧`. -/
theorem firstRescaled_kernel_eq : (C X * X ^ 3 - 3 * X + 2) * firstRescaled =
    -3 * X - 2 * C X * X ^ 2 * C firstZeroSeriesX + 2 * C firstZeroSeriesX := by
  let e : PowerSeries ℚ →+* PowerSeries ℚ := (expand 3 (by decide)).toRingHom
  refine map_injective e (expand_injective 3 (by decide)) (cancel_C_X_pow 1 ?_)
  have hkern := congrArg (rescale X) firstBivariate_kernel_eq
  have heX : e X = X ^ 3 := expand_X 3 (by decide)
  have he0 : e firstZeroSeriesX = firstStateSeries 0 := expand_firstZeroSeriesX
  have heF : firstRescaled.map e = rescale X firstBivariate :=
    rescale_firstBivariate_eq_map_expand.symm
  simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, rescale_C, rescale_X, map_C,
    map_X, heX, he0, heF] at hkern ⊢
  calc C X ^ 1 * ((C X ^ 3 * X ^ 3 - 3 * X + 2) * rescale X firstBivariate)
      = (C X * (C X * X) ^ 3 - 3 * (C X * X) + 2 * C X) * rescale X firstBivariate := by ring
    _ = -3 * (C X * X) - 2 * C X ^ 2 * (C X * X) ^ 2 * C (firstStateSeries 0) +
          2 * C X * C (firstStateSeries 0) := hkern
    _ = C X ^ 1 * (-3 * X - 2 * C X ^ 3 * X ^ 2 * C (firstStateSeries 0) +
          2 * C (firstStateSeries 0)) := by ring

/-! ### Section 3: The Dual Model -/

/-- Arrival types in the dual model (`singleLarge` for `2/3`, `doubleSmall` for `1/3 + 1/3`). -/
inductive DualArrival : Type | singleLarge | doubleSmall deriving DecidableEq, Repr
instance : Fintype DualArrival where
  elems := {.singleLarge, .doubleSmall}; complete a := by cases a <;> simp
@[simp] theorem sum_dualArrival {M : Type*} [AddCommMonoid M] (f : DualArrival → M) :
    ∑ a : DualArrival, f a = f .singleLarge + f .doubleSmall := Finset.sum_pair (by decide)
/-- One-step transition function for the dual online bin-packing model. -/
def stepDual : BinPackingState → DualArrival → BinPackingState
  | .boxes i, .singleLarge => .boxes (i + 1) | .boxes 0, .doubleSmall => .boxes 1
  | .boxes 1, .doubleSmall => .beta | .boxes (i + 2), .doubleSmall => .boxes i
  | .beta, _ => .boxes 0
theorem stepDual_def (s : BinPackingState) (a : DualArrival) : stepDual s a = match s, a with
  | .boxes i, .singleLarge => .boxes (i + 1) | .boxes 0, .doubleSmall => .boxes 1
  | .boxes 1, .doubleSmall => .beta | .boxes (i + 2), .doubleSmall => .boxes i
  | .beta, _ => .boxes 0 := rfl
@[simp] theorem stepDual_boxes_singleLarge (i : ℕ) :
    stepDual (.boxes i) .singleLarge = .boxes (i + 1) := rfl
@[simp] theorem stepDual_boxes_zero_doubleSmall :
    stepDual (.boxes 0) .doubleSmall = .boxes 1 := rfl
@[simp] theorem stepDual_boxes_one_doubleSmall : stepDual (.boxes 1) .doubleSmall = .beta := rfl
@[simp] theorem stepDual_boxes_add_two_doubleSmall (i : ℕ) :
    stepDual (.boxes (i + 2)) .doubleSmall = .boxes i := rfl
@[simp] theorem stepDual_beta (a : DualArrival) : stepDual .beta a = .boxes 0 := by
  cases a <;> rfl
/-- Arrival probability weight in the dual model (`p` for `singleLarge`, `q` for `doubleSmall`). -/
def arrivalProbDual {R : Type*} (p q : R) : DualArrival → R
  | .singleLarge => p | .doubleSmall => q
theorem arrivalProbDual_def {R : Type*} (p q : R) (a : DualArrival) :
    arrivalProbDual p q a = match a with | .singleLarge => p | .doubleSmall => q := rfl
@[simp] theorem arrivalProbDual_singleLarge {R : Type*} (p q : R) :
    arrivalProbDual p q .singleLarge = p := rfl
@[simp] theorem arrivalProbDual_doubleSmall {R : Type*} (p q : R) :
    arrivalProbDual p q .doubleSmall = q := rfl
/-- Destination state after `n` arrivals `w : Fin n → DualArrival` starting at `boxes 0`. -/
def dualPathDest {n : ℕ} (w : Fin n → DualArrival) : BinPackingState :=
  Fin.foldl n (fun s k ↦ stepDual s (w k)) (.boxes 0)
theorem dualPathDest_def {n : ℕ} (w : Fin n → DualArrival) :
    dualPathDest w = Fin.foldl n (fun s k ↦ stepDual s (w k)) (.boxes 0) := rfl
@[simp] theorem dualPathDest_zero (w : Fin 0 → DualArrival) : dualPathDest w = .boxes 0 := rfl
@[simp] theorem dualPathDest_snoc {n : ℕ} (w : Fin n → DualArrival) (a : DualArrival) :
    dualPathDest (Fin.snoc w a) = stepDual (dualPathDest w) a :=
  foldl_snoc stepDual w a (.boxes 0)
/-- Probability weight of an `n`-step arrival sequence `w : Fin n → DualArrival`. -/
def dualPathWeight {R : Type*} [CommSemiring R] (p q : R) {n : ℕ}
    (w : Fin n → DualArrival) : R := ∏ k : Fin n, arrivalProbDual p q (w k)
theorem dualPathWeight_def {R : Type*} [CommSemiring R] (p q : R) {n : ℕ}
    (w : Fin n → DualArrival) : dualPathWeight p q w = ∏ k : Fin n, arrivalProbDual p q (w k) := rfl
@[simp] theorem dualPathWeight_zero {R : Type*} [CommSemiring R] (p q : R)
    (w : Fin 0 → DualArrival) : dualPathWeight p q w = 1 := rfl
@[simp] theorem dualPathWeight_snoc {R : Type*} [CommSemiring R] (p q : R) {n : ℕ}
    (w : Fin n → DualArrival) (a : DualArrival) :
    dualPathWeight p q (Fin.snoc w a) = dualPathWeight p q w * arrivalProbDual p q a := by
  rw [dualPathWeight_def, dualPathWeight_def, ← Fin.prod_snoc (arrivalProbDual p q a)]
  exact Finset.prod_congr rfl fun k _ ↦ by cases k using Fin.lastCases <;> simp
/-- Nonnegativity of `dualPathWeight` when `0 ≤ p` and `0 ≤ q`. -/
theorem dualPathWeight_nonneg {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {p q : R} (hp : 0 ≤ p) (hq : 0 ≤ q) {n : ℕ} (w : Fin n → DualArrival) :
    0 ≤ dualPathWeight p q w := Finset.prod_nonneg fun k _ ↦ by cases w k <;> simp [hp, hq]
/-- Probability of reaching state `s` in `n` steps in the dual model. -/
noncomputable def dualWalkProb {R : Type*} [CommSemiring R] (p q : R) (n : ℕ)
    (s : BinPackingState) : R :=
  ∑ w : Fin n → DualArrival, if dualPathDest w = s then dualPathWeight p q w else 0
theorem dualWalkProb_def {R : Type*} [CommSemiring R] (p q : R) (n : ℕ) (s : BinPackingState) :
    dualWalkProb p q n s =
      ∑ w : Fin n → DualArrival, if dualPathDest w = s then dualPathWeight p q w else 0 := rfl

private lemma dualPathDest_bound {n : ℕ} (w : Fin n → DualArrival) :
    dualPathDest w = .beta ∨ ∃ i ≤ n, dualPathDest w = .boxes i := by
  refine foldl_invariant stepDual (fun k s ↦ s = .beta ∨ ∃ i ≤ k, s = .boxes i)
    (Or.inr ⟨0, le_rfl, rfl⟩) (fun k s a hs ↦ ?_) n w
  rcases hs with rfl | ⟨i, hi, rfl⟩; · exact Or.inr ⟨0, Nat.zero_le _, by simp⟩
  cases a with
  | singleLarge => exact Or.inr ⟨i + 1, by omega, by simp⟩
  | doubleSmall => rcases i with _ | _ | m <;>
      [exact Or.inr ⟨1, by omega, by simp⟩; exact Or.inl rfl; exact Or.inr ⟨m, by omega, by simp⟩]
private lemma dualPathDest_mod_three {n : ℕ} (w : Fin n → DualArrival) :
    match dualPathDest w with | .boxes i => n % 3 = i % 3 | .beta => n % 3 = 2 := by
  refine foldl_invariant stepDual
    (fun k s ↦ match s with | .boxes i => k % 3 = i % 3 | .beta => k % 3 = 2)
    (by simp) (fun k s a hs ↦ ?_) n w
  cases s with
  | beta => cases a <;> simp at hs ⊢ <;> omega
  | boxes j => simp only at hs; cases a with
    | singleLarge => simp; omega
    | doubleSmall => rcases j with _ | _ | m <;> simp <;> omega
section DualWalk
variable {R : Type*} [CommSemiring R]
/-- Base value of `dualWalkProb` at `n = 0`. -/
theorem dualWalkProb_zero (p q : R) (s : BinPackingState) :
    dualWalkProb p q 0 s = if (.boxes 0 : BinPackingState) = s then 1 else 0 := by
  simp only [dualWalkProb_def, dualPathDest_zero, dualPathWeight_zero, Fintype.sum_unique]
  split_ifs with h <;> simp [h]
@[simp] theorem dualWalkProb_zero_boxes_zero (p q : R) :
    dualWalkProb p q 0 (.boxes 0) = 1 := by rw [dualWalkProb_zero, ite_eq_left rfl]
@[simp] theorem dualWalkProb_zero_boxes_succ (p q : R) (i : ℕ) :
    dualWalkProb p q 0 (.boxes (i + 1)) = 0 := by rw [dualWalkProb_zero, ite_eq_right (by simp)]
@[simp] theorem dualWalkProb_zero_beta (p q : R) :
    dualWalkProb p q 0 .beta = 0 := by rw [dualWalkProb_zero, ite_eq_right (by simp)]
/-- Chapman–Kolmogorov one-step recurrence at `boxes 0` in the dual model. -/
theorem dualWalkProb_succ_boxes_zero (p q : R) (n : ℕ) : dualWalkProb p q (n + 1) (.boxes 0) =
    (p + q) * dualWalkProb p q n .beta + q * dualWalkProb p q n (.boxes 2) := by
  simp only [dualWalkProb_def, dualPathDest_def, dualPathWeight_def]
  exact walkProb_succ_dup (by decide : DualArrival.singleLarge ≠ .doubleSmall) rfl (by simp)
    (fun t ↦ by cases t <;> simp) (fun t ↦ by rcases t with ⟨_ | _ | j⟩ | _ <;> simp)
/-- Chapman–Kolmogorov one-step recurrence at `beta` in the dual model. -/
theorem dualWalkProb_succ_beta (p q : R) (n : ℕ) :
    dualWalkProb p q (n + 1) .beta = q * dualWalkProb p q n (.boxes 1) := by
  simp only [dualWalkProb_def, dualPathDest_def, dualPathWeight_def]
  exact walkProb_succ_right (by decide : DualArrival.singleLarge ≠ .doubleSmall) rfl
    (fun t ↦ by cases t <;> simp) (fun t ↦ by rcases t with ⟨_ | _ | j⟩ | _ <;> simp)
/-- Chapman–Kolmogorov one-step recurrence at `boxes 1` in the dual model. -/
theorem dualWalkProb_succ_boxes_one (p q : R) (n : ℕ) : dualWalkProb p q (n + 1) (.boxes 1) =
    (p + q) * dualWalkProb p q n (.boxes 0) + q * dualWalkProb p q n (.boxes 3) := by
  simp only [dualWalkProb_def, dualPathDest_def, dualPathWeight_def]
  exact walkProb_succ_dup (by decide : DualArrival.singleLarge ≠ .doubleSmall) rfl (by simp)
    (fun t ↦ by cases t <;> simp) (fun t ↦ by rcases t with ⟨_ | _ | _ | _ | j⟩ | _ <;> simp)
/-- Chapman–Kolmogorov one-step recurrence at `boxes (i + 2)` in the dual model. -/
theorem dualWalkProb_succ_boxes_add_two (p q : R) (n i : ℕ) :
    dualWalkProb p q (n + 1) (.boxes (i + 2)) =
      p * dualWalkProb p q n (.boxes (i + 1)) + q * dualWalkProb p q n (.boxes (i + 4)) := by
  simp only [dualWalkProb_def, dualPathDest_def, dualPathWeight_def]
  exact walkProb_succ_both (by decide : DualArrival.singleLarge ≠ .doubleSmall) rfl
    (fun t ↦ by cases t <;> simp) (fun t ↦ by rcases t with ⟨_ | _ | j⟩ | _ <;> simp)
/-- States `boxes i` with `n < i` are unreachable in `n` steps in the dual model. -/
theorem dualWalkProb_eq_zero_of_lt (p q : R) {n i : ℕ} (hi : n < i) :
    dualWalkProb p q n (.boxes i) = 0 :=
  walkProb_eq_zero_of_all_ne dualPathDest (dualPathWeight p q) fun w h ↦ by
    rcases dualPathDest_bound w with hbeta | ⟨j, hj, hbox⟩ <;>
      [simp [hbeta] at h; (rw [hbox] at h; cases h; omega)]
/-- Total mass of `dualWalkProb` over reachable states equals `(p + q) ^ n`. -/
theorem sum_dualWalkProb_eq_pow (p q : R) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), dualWalkProb p q n (.boxes i) +
      dualWalkProb p q n .beta = (p + q) ^ n := by
  have hbound : ∀ w : Fin n → DualArrival,
      dualPathDest w = .beta ∨ ∃ i < n + 1, dualPathDest w = .boxes i := fun w ↦ by
    rcases dualPathDest_bound w with h | ⟨i, hi, h⟩ <;>
      [exact Or.inl h; exact Or.inr ⟨i, Nat.lt_succ_of_le hi, h⟩]
  simpa only [dualWalkProb_def, dualPathWeight_def, sum_dualArrival,
    arrivalProbDual_singleLarge, arrivalProbDual_doubleSmall] using
    sum_walkProb_boxes_add_beta_aux dualPathDest (arrivalProbDual p q) (n + 1) hbound
/-- When `p + q = 1`, the probabilities `dualWalkProb p q n` sum to `1`. -/
theorem sum_dualWalkProb_eq_one {p q : R} (hpq : p + q = 1) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), dualWalkProb p q n (.boxes i) +
      dualWalkProb p q n .beta = 1 := by rw [sum_dualWalkProb_eq_pow, hpq, one_pow]
/-- In the dual model, `boxes i` is unreachable in `n` steps unless `n % 3 = i % 3`. -/
theorem dualWalkProb_boxes_eq_zero_of_mod_ne (p q : R) {n i : ℕ} (h : n % 3 ≠ i % 3) :
    dualWalkProb p q n (.boxes i) = 0 :=
  walkProb_eq_zero_of_all_ne dualPathDest (dualPathWeight p q) fun w hw ↦
    h (by have hm := dualPathDest_mod_three w; rw [hw] at hm; exact hm)
/-- In the dual model, `beta` is unreachable in `n` steps unless `n % 3 = 2`. -/
theorem dualWalkProb_beta_eq_zero_of_mod_ne_two (p q : R) {n : ℕ} (h : n % 3 ≠ 2) :
    dualWalkProb p q n .beta = 0 :=
  walkProb_eq_zero_of_all_ne dualPathDest (dualPathWeight p q) fun w hw ↦
    h (by have hm := dualPathDest_mod_three w; rw [hw] at hm; exact hm)
end DualWalk
/-- Nonnegativity of `dualWalkProb` when `0 ≤ p` and `0 ≤ q`. -/
theorem dualWalkProb_nonneg {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {p q : R} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) (s : BinPackingState) :
    0 ≤ dualWalkProb p q n s := by
  rw [dualWalkProb_def]; exact Finset.sum_nonneg fun w _ ↦ by
    split_ifs <;> [exact dualPathWeight_nonneg hp hq w; exact le_rfl]
/-- PMF on `BinPackingState` after `n` steps of the balanced dual model (`p = 2/3`, `q = 1/3`). -/
noncomputable def dualStatePMF (n : ℕ) : PMF BinPackingState :=
  PMF.ofFinset (fun s ↦ ENNReal.ofReal ((dualWalkProb (2 / 3 : ℚ) (1 / 3 : ℚ) n s : ℚ) : ℝ))
    (insert .beta ((Finset.range (n + 1)).image .boxes))
    (by
      have hnn : ∀ i ∈ Finset.range (n + 1),
          0 ≤ ((dualWalkProb (2 / 3 : ℚ) (1 / 3 : ℚ) n (.boxes i) : ℚ) : ℝ) := fun i _ ↦
        Rat.cast_nonneg.2 (dualWalkProb_nonneg (R := ℚ) (by norm_num) (by norm_num) n (.boxes i))
      rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl),
        ← ENNReal.ofReal_sum_of_nonneg hnn, ← ENNReal.ofReal_add (Rat.cast_nonneg.2
          (dualWalkProb_nonneg (R := ℚ) (by norm_num) (by norm_num) n .beta))
          (Finset.sum_nonneg hnn), add_comm, show ∑ i ∈ Finset.range (n + 1),
          ((dualWalkProb (2 / 3 : ℚ) (1 / 3 : ℚ) n (.boxes i) : ℚ) : ℝ) +
          ((dualWalkProb (2 / 3 : ℚ) (1 / 3 : ℚ) n .beta : ℚ) : ℝ) = 1 from by
            exact_mod_cast sum_dualWalkProb_eq_one (by norm_num : (2 / 3 : ℚ) + 1 / 3 = 1) n,
        ENNReal.ofReal_one])
    (fun s hs ↦ by cases s with
      | beta => exact False.elim (hs (Finset.mem_insert_self _ _))
      | boxes i => rw [dualWalkProb_eq_zero_of_lt (2 / 3 : ℚ) (1 / 3 : ℚ) (by
          by_contra hle; exact hs (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
            (Finset.mem_range.2 (by omega)))))]; simp)
theorem dualStatePMF_def (n : ℕ) : ⇑(dualStatePMF n) =
    fun s ↦ ENNReal.ofReal ((dualWalkProb (2 / 3 : ℚ) (1 / 3 : ℚ) n s : ℚ) : ℝ) := rfl
@[simp] theorem dualStatePMF_apply (n : ℕ) (s : BinPackingState) : (dualStatePMF n s : ℝ≥0∞) =
    ENNReal.ofReal ((dualWalkProb (2 / 3 : ℚ) (1 / 3 : ℚ) n s : ℚ) : ℝ) := rfl
/-- Pointwise mass of `dualStatePMF n` expressed via `ℚ≥0`. -/
theorem dualStatePMF_apply_nnrat (n : ℕ) (s : BinPackingState) : (dualStatePMF n s : ℝ≥0∞) =
    ((dualWalkProb (2 / 3 : ℚ≥0) (1 / 3 : ℚ≥0) n s : ℚ≥0) : ℝ≥0∞) := by
  rw [dualStatePMF_apply]; exact ofReal_rat_eq_nnratCast (by
    simp only [dualWalkProb_def, dualPathWeight_def]
    exact walkProb_nnrat_cast dualPathDest (arrivalProbDual (2 / 3 : ℚ≥0) (1 / 3 : ℚ≥0))
      (arrivalProbDual (2 / 3 : ℚ) (1 / 3 : ℚ)) (fun a ↦ by cases a <;> norm_num) s)
/-- Real-valued mass of `dualStatePMF n` equals the rational walk probability. -/
theorem dualStatePMF_toReal (n : ℕ) (s : BinPackingState) :
    (dualStatePMF n s).toReal = ((dualWalkProb (2 / 3 : ℚ) (1 / 3 : ℚ) n s : ℚ) : ℝ) := by
  rw [dualStatePMF_apply, ENNReal.toReal_ofReal (Rat.cast_nonneg.2
    (dualWalkProb_nonneg (by norm_num) (by norm_num) n s))]

/-! ### Generating Series and Kernel Equations for the Dual Model -/

/-- Univariate generating series `g_i(z)` for reaching `boxes i` in the dual model. -/
noncomputable def dualSeries (p q : ℚ) (i : ℕ) : PowerSeries ℚ :=
  mk fun n ↦ dualWalkProb p q n (.boxes i)
theorem dualSeries_def (p q : ℚ) (i : ℕ) :
    dualSeries p q i = mk fun n ↦ dualWalkProb p q n (.boxes i) := rfl
@[simp] theorem coeff_dualSeries (p q : ℚ) (i n : ℕ) :
    coeff n (dualSeries p q i) = dualWalkProb p q n (.boxes i) := coeff_mk _ _
/-- Univariate generating series `g_β(z)` for reaching `beta` in the dual model. -/
noncomputable def dualBetaSeries (p q : ℚ) : PowerSeries ℚ := mk fun n ↦ dualWalkProb p q n .beta
theorem dualBetaSeries_def (p q : ℚ) :
    dualBetaSeries p q = mk fun n ↦ dualWalkProb p q n .beta := rfl
@[simp] theorem coeff_dualBetaSeries (p q : ℚ) (n : ℕ) :
    coeff n (dualBetaSeries p q) = dualWalkProb p q n .beta := coeff_mk _ _
/-- Balanced (`p = 2/3, q = 1/3`) generating series `g_i(z)` in the dual model. -/
noncomputable def dualStateSeries (i : ℕ) : PowerSeries ℚ := dualSeries (2 / 3) (1 / 3) i
theorem dualStateSeries_def (i : ℕ) : dualStateSeries i = dualSeries (2 / 3) (1 / 3) i := rfl
@[simp] theorem coeff_dualStateSeries (i n : ℕ) :
    coeff n (dualStateSeries i) = dualWalkProb (2 / 3) (1 / 3) n (.boxes i) :=
  coeff_dualSeries (2 / 3) (1 / 3) i n
/-- Balanced (`p = 2/3, q = 1/3`) generating series `g_β(z)` in the dual model. -/
noncomputable def dualBeta : PowerSeries ℚ := dualBetaSeries (2 / 3) (1 / 3)
theorem dualBeta_def : dualBeta = dualBetaSeries (2 / 3) (1 / 3) := rfl
@[simp] theorem coeff_dualBeta (n : ℕ) :
    coeff n dualBeta = dualWalkProb (2 / 3) (1 / 3) n .beta :=
  coeff_dualBetaSeries (2 / 3) (1 / 3) n
/-- Generating series recursion for `dualSeries p q 0` for general parameters `p, q`. -/
theorem dualSeries_zero_eq (p q : ℚ) :
    dualSeries p q 0 = 1 + C (p + q) * X * dualBetaSeries p q + C q * X * dualSeries p q 2 := by
  ext (_ | n); · simp [mul_assoc]
  rw [coeff_dualSeries, dualWalkProb_succ_boxes_zero, map_add (coeff (n + 1)),
    map_add (coeff (n + 1)), coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
    mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul,
    coeff_dualBetaSeries, coeff_dualSeries]
/-- Generating series recursion for `dualSeries p q 0` when `p + q = 1`. -/
theorem dualSeries_zero_eq_of_add_eq_one {p q : ℚ} (hpq : p + q = 1) :
    dualSeries p q 0 = 1 + X * dualBetaSeries p q + C q * X * dualSeries p q 2 := by
  rw [dualSeries_zero_eq, hpq, map_one, one_mul]
/-- Generating series equation for `dualBetaSeries p q`. -/
theorem dualBetaSeries_eq (p q : ℚ) : dualBetaSeries p q = C q * X * dualSeries p q 1 := by
  ext (_ | n) <;> simp [mul_assoc, dualWalkProb_succ_beta]
/-- Generating series recursion for `dualSeries p q 1` for general parameters `p, q`. -/
theorem dualSeries_one_eq (p q : ℚ) :
    dualSeries p q 1 = C (p + q) * X * dualSeries p q 0 + C q * X * dualSeries p q 3 := by
  ext (_ | n); · simp [mul_assoc]
  rw [coeff_dualSeries, dualWalkProb_succ_boxes_one, map_add (coeff (n + 1)), mul_assoc,
    mul_assoc, coeff_C_mul, coeff_C_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_dualSeries,
    coeff_dualSeries]
/-- Generating series recursion for `dualSeries p q 1` when `p + q = 1`. -/
theorem dualSeries_one_eq_of_add_eq_one {p q : ℚ} (hpq : p + q = 1) :
    dualSeries p q 1 = X * dualSeries p q 0 + C q * X * dualSeries p q 3 := by
  rw [dualSeries_one_eq, hpq, map_one, one_mul]
/-- Generating series recursion for `dualSeries p q (i + 2)`. -/
theorem dualSeries_add_two_eq (p q : ℚ) (i : ℕ) : dualSeries p q (i + 2) =
    C p * X * dualSeries p q (i + 1) + C q * X * dualSeries p q (i + 4) := by
  ext (_ | n) <;> simp [mul_assoc, dualWalkProb_succ_boxes_add_two]
/-- Balanced generating series recursion for `dualStateSeries 0`. -/
theorem dualStateSeries_zero_eq :
    dualStateSeries 0 = 1 + X * dualBeta + C (1 / 3) * X * dualStateSeries 2 :=
  dualSeries_zero_eq_of_add_eq_one (by norm_num)
/-- Balanced generating series equation for `dualBeta`. -/
theorem dualBeta_eq : dualBeta = C (1 / 3) * X * dualStateSeries 1 := dualBetaSeries_eq _ _
/-- Balanced generating series recursion for `dualStateSeries 0` eliminating `dualBeta`. -/
theorem dualStateSeries_zero_eq' : dualStateSeries 0 =
    1 + C (1 / 3) * X ^ 2 * dualStateSeries 1 + C (1 / 3) * X * dualStateSeries 2 := by
  rw [dualStateSeries_zero_eq, dualBeta_eq]; ring
/-- Balanced generating series recursion for `dualStateSeries 1`. -/
theorem dualStateSeries_one_eq : dualStateSeries 1 =
    X * dualStateSeries 0 + C (1 / 3) * X * dualStateSeries 3 :=
  dualSeries_one_eq_of_add_eq_one (by norm_num)
/-- Balanced generating series recursion for `dualStateSeries (i + 2)`. -/
theorem dualStateSeries_add_two_eq (i : ℕ) : dualStateSeries (i + 2) =
    C (2 / 3) * X * dualStateSeries (i + 1) + C (1 / 3) * X * dualStateSeries (i + 4) :=
  dualSeries_add_two_eq _ _ i
/-- Bivariate generating series `G(u, z) = ∑ j, g_j(z) u^j` for the balanced dual model. -/
noncomputable def dualBivariate : PowerSeries (PowerSeries ℚ) := mk dualStateSeries
theorem dualBivariate_def : dualBivariate = mk dualStateSeries := rfl
@[simp] theorem coeff_dualBivariate (j : ℕ) : coeff j dualBivariate = dualStateSeries j :=
  coeff_mk _ _
@[simp] theorem constantCoeff_dualBivariate : constantCoeff dualBivariate = dualStateSeries 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_dualBivariate]
/-- `g_0(z)` re-indexed in the variable `x = z^3`. -/
noncomputable def dualZeroSeriesX : PowerSeries ℚ := mk fun N ↦ coeff (3 * N) (dualStateSeries 0)
theorem dualZeroSeriesX_def :
    dualZeroSeriesX = mk fun N ↦ coeff (3 * N) (dualStateSeries 0) := rfl
@[simp] theorem coeff_dualZeroSeriesX (N : ℕ) :
    coeff N dualZeroSeriesX = coeff (3 * N) (dualStateSeries 0) := coeff_mk _ _
@[simp] theorem constantCoeff_dualZeroSeriesX : constantCoeff dualZeroSeriesX = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_dualZeroSeriesX]; simp
/-- `z^2 g_1(z)` re-indexed in the variable `x = z^3`. -/
noncomputable def dualOneShiftSeriesX : PowerSeries ℚ :=
  mk fun N ↦ match N with | 0 => 0 | k + 1 => coeff (3 * k + 1) (dualStateSeries 1)
theorem dualOneShiftSeriesX_def : dualOneShiftSeriesX = mk fun N ↦ match N with
    | 0 => 0 | k + 1 => coeff (3 * k + 1) (dualStateSeries 1) := rfl
@[simp] theorem constantCoeff_dualOneShiftSeriesX : constantCoeff dualOneShiftSeriesX = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, dualOneShiftSeriesX_def]; exact coeff_mk _ _
@[simp] theorem coeff_succ_dualOneShiftSeriesX (k : ℕ) :
    coeff (k + 1) dualOneShiftSeriesX = coeff (3 * k + 1) (dualStateSeries 1) := by
  rw [dualOneShiftSeriesX_def, coeff_mk]
theorem coeff_dualOneShiftSeriesX (N : ℕ) : coeff N dualOneShiftSeriesX = match N with
    | 0 => 0 | k + 1 => coeff (3 * k + 1) (dualStateSeries 1) := by
  rw [dualOneShiftSeriesX_def, coeff_mk]
/-- Rescaled bivariate generating series `G(V / z, z)` in `(V, x)` with `V = u z, x = z^3`. -/
noncomputable def dualRescaled : PowerSeries (PowerSeries ℚ) :=
  mk fun j ↦ mk fun N ↦ coeff (j + 3 * N) (dualStateSeries j)
theorem dualRescaled_def :
    dualRescaled = mk fun j ↦ mk fun N ↦ coeff (j + 3 * N) (dualStateSeries j) := rfl
theorem coeff_dualRescaled (j : ℕ) :
    coeff j dualRescaled = mk fun N ↦ coeff (j + 3 * N) (dualStateSeries j) := coeff_mk _ _
@[simp] theorem coeff_coeff_dualRescaled (j N : ℕ) :
    coeff N (coeff j dualRescaled) = coeff (j + 3 * N) (dualStateSeries j) := by
  rw [coeff_dualRescaled, coeff_mk]
@[simp] theorem constantCoeff_dualRescaled : constantCoeff dualRescaled = dualZeroSeriesX := by
  ext N; rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_dualRescaled, coeff_dualZeroSeriesX,
    zero_add]
@[simp] theorem coeff_one_dualRescaled :
    coeff 1 dualRescaled = mk fun N ↦ coeff (1 + 3 * N) (dualStateSeries 1) := coeff_dualRescaled 1
/-- Relation `x * [V^1] dualRescaled = dualOneShiftSeriesX`. -/
theorem X_mul_coeff_one_dualRescaled : X * coeff 1 dualRescaled = dualOneShiftSeriesX := by
  ext (_ | k) <;> simp [Nat.add_comm]
/-- Substituting `x = z^3` into `dualZeroSeriesX` recovers `dualStateSeries 0`. -/
theorem expand_dualZeroSeriesX : expand 3 (by decide) dualZeroSeriesX = dualStateSeries 0 := by
  simpa using expand_three_eq_X_pow_mul (f := dualStateSeries 0) (s := dualZeroSeriesX) 0
    (fun N ↦ by simp) fun n hn ↦ by
      rw [coeff_dualStateSeries]
      exact dualWalkProb_boxes_eq_zero_of_mod_ne (2 / 3) (1 / 3) (by omega)
/-- Substituting `x = z^3` into `dualOneShiftSeriesX` recovers `z^2 g_1(z)`. -/
theorem expand_dualOneShiftSeriesX :
    expand 3 (by decide) dualOneShiftSeriesX = X ^ 2 * dualStateSeries 1 := by
  ext n; rw [coeff_expand, coeff_X_pow_mul']
  split_ifs with hdvd hle1 hle2
  · obtain ⟨_ | k, rfl⟩ := hdvd; · simp at hle1
    rw [Nat.mul_div_cancel_left _ (by decide), coeff_succ_dualOneShiftSeriesX,
      show 3 * (k + 1) - 2 = 3 * k + 1 by omega]
  · obtain ⟨_ | k, rfl⟩ := hdvd <;> [simp; (rw [Nat.mul_div_cancel_left _ (by decide)]; omega)]
  · rw [coeff_dualStateSeries]; exact (dualWalkProb_boxes_eq_zero_of_mod_ne (2 / 3) (1 / 3)
      (by omega)).symm
  · rfl
/-- Recovering `g_j(z)` from the `V^j`-coefficient of `dualRescaled`. -/
theorem dualStateSeries_eq_X_pow_mul_expand (j : ℕ) :
    dualStateSeries j = X ^ j * expand 3 (by decide) (coeff j dualRescaled) := by
  ext n; rw [coeff_X_pow_mul']; split_ifs with hle
  · rw [coeff_expand]; split_ifs with hdvd
    · obtain ⟨N, hN⟩ := hdvd; rw [hN, Nat.mul_div_cancel_left N (by decide),
        coeff_coeff_dualRescaled, show j + 3 * N = n by omega]
    · rw [coeff_dualStateSeries]; exact dualWalkProb_boxes_eq_zero_of_mod_ne (2 / 3) (1 / 3)
        (by omega)
  · rw [coeff_dualStateSeries]; exact dualWalkProb_eq_zero_of_lt (2 / 3) (1 / 3) (lt_of_not_ge hle)
/-- Recovering `dualBivariate` from `dualRescaled` via `V = u z` and `x = z^3`. -/
theorem dualBivariate_eq_rescale_map_expand :
    dualBivariate = rescale X (dualRescaled.map (expand 3 (by decide)).toRingHom) := by
  refine PowerSeries.ext fun j ↦ ?_
  rw [coeff_dualBivariate, coeff_rescale, coeff_map]; exact dualStateSeries_eq_X_pow_mul_expand j
/-- Kernel equation for `dualBivariate` in `(PowerSeries ℚ)⟦X⟧`. -/
theorem dualBivariate_kernel_eq :
    (2 * C X * X ^ 3 - 3 * X ^ 2 + C X) * dualBivariate =
      -C X * X ^ 3 * C (dualStateSeries 0) - 3 * X ^ 2 - C (X ^ 2) * X ^ 2 * C (dualStateSeries 1) +
        C X * C (dualStateSeries 0) + C X * X * C (dualStateSeries 1) := by
  refine PowerSeries.ext fun j ↦ ?_
  simp only [sub_mul, add_mul, neg_mul, map_sub, map_add, map_neg, mul_assoc, coeff_C_mul,
    coeff_ofNat_mul, coeff_X_pow_mul', coeff_X_mul_eq, coeff_dualBivariate]
  match j with
  | 0 | 1 => simp
  | 2 =>
    have h0 : 3 * dualStateSeries 0 = 3 + X ^ 2 * dualStateSeries 1 + X * dualStateSeries 2 := by
      rw [dualStateSeries_zero_eq', mul_add, mul_add, mul_one, mul_assoc, mul_assoc,
        three_mul_C_mul (1 / 3) 1 (by norm_num), three_mul_C_mul (1 / 3) 1 (by norm_num),
        map_one, one_mul, one_mul]
    simp only [show ¬(3 ≤ 2) by omega, ↓reduceIte, le_refl, Nat.sub_self, coeff_X_pow, coeff_C,
      show (2 ≠ 0) by decide, show 1 ≤ 2 by omega, show 2 - 1 = 1 by rfl,
      show (1 : ℕ) ≠ 0 by decide, mul_zero, zero_sub, mul_one]; linear_combination -h0
  | 3 =>
    have h1 : 3 * dualStateSeries 1 = 3 * (X * dualStateSeries 0) + X * dualStateSeries 3 := by
      rw [dualStateSeries_one_eq, mul_add, mul_assoc, three_mul_C_mul (1 / 3) 1 (by norm_num),
        map_one, one_mul]
    simp only [le_refl, ↓reduceIte, Nat.sub_self, show 2 ≤ 3 by omega, show 3 - 2 = 1 by rfl,
      coeff_X_pow, show (3 : ℕ) ≠ 2 by decide, coeff_C, show (3 : ℕ) ≠ 0 by decide,
      show 1 ≤ 3 by omega, show 3 - 1 ≠ 0 by decide, show (1 : ℕ) ≠ 0 by decide,
      mul_zero, add_zero]; linear_combination -h1
  | k + 4 =>
    have hk : 3 * dualStateSeries (k + 2) =
        2 * (X * dualStateSeries (k + 1)) + X * dualStateSeries (k + 4) := by
      rw [dualStateSeries_add_two_eq, mul_add, mul_assoc, mul_assoc, three_mul_C_mul (2 / 3) 2
        (by norm_num), three_mul_C_mul (1 / 3) 1 (by norm_num), map_ofNat, map_one, one_mul]
    simp only [show 3 ≤ k + 4 by omega, ↓reduceIte, show k + 4 - 3 = k + 1 by omega,
      show 2 ≤ k + 4 by omega, show k + 4 - 2 = k + 2 by omega, coeff_X_pow,
      show k + 4 ≠ 2 by omega, coeff_C, show k + 4 ≠ 0 by omega, show 1 ≤ k + 4 by omega,
      show k + 4 - 1 = k + 3 by omega, show k + 1 ≠ 0 by omega, show k + 3 ≠ 0 by omega,
      show k + 2 ≠ 0 by omega, mul_zero, sub_zero, add_zero]; linear_combination -hk
/-- Rescaled kernel equation for `dualRescaled` in `(PowerSeries ℚ)⟦X⟧`. -/
theorem dualRescaled_kernel_eq : (2 * X ^ 3 - 3 * X ^ 2 + C X) * dualRescaled =
    -X ^ 3 * C dualZeroSeriesX - 3 * X ^ 2 - X ^ 2 * C dualOneShiftSeriesX +
      C X * C dualZeroSeriesX + X * C dualOneShiftSeriesX := by
  let e : PowerSeries ℚ →+* PowerSeries ℚ := (expand 3 (by decide)).toRingHom
  refine map_injective e (expand_injective 3 (by decide))
    (rescale_X_injective (cancel_C_X_pow 2 ?_))
  have heX : e X = X ^ 3 := expand_X 3 (by decide)
  have he0 : e dualZeroSeriesX = dualStateSeries 0 := expand_dualZeroSeriesX
  have he1 : e dualOneShiftSeriesX = X ^ 2 * dualStateSeries 1 := expand_dualOneShiftSeriesX
  have heG : rescale X (dualRescaled.map e) = dualBivariate :=
    dualBivariate_eq_rescale_map_expand.symm
  simp only [map_mul, map_sub, map_add, map_neg, map_pow, map_ofNat, rescale_C, rescale_X, map_C,
    map_X, heX, he0, he1, heG]
  calc C X ^ 2 * ((2 * (C X * X) ^ 3 - 3 * (C X * X) ^ 2 + C X ^ 3) * dualBivariate)
      = C X ^ 4 * ((2 * C X * X ^ 3 - 3 * X ^ 2 + C X) * dualBivariate) := by ring
    _ = C X ^ 4 * (-C X * X ^ 3 * C (dualStateSeries 0) - 3 * X ^ 2 -
          C (X ^ 2) * X ^ 2 * C (dualStateSeries 1) + C X * C (dualStateSeries 0) +
          C X * X * C (dualStateSeries 1)) := congrArg (C X ^ 4 * ·) dualBivariate_kernel_eq
    _ = C X ^ 2 * (-(C X * X) ^ 3 * C (dualStateSeries 0) - 3 * (C X * X) ^ 2 -
          (C X * X) ^ 2 * (C X ^ 2 * C (dualStateSeries 1)) + C X ^ 3 * C (dualStateSeries 0) +
          C X * X * (C X ^ 2 * C (dualStateSeries 1))) := by simp only [map_pow]; ring
end Papers.arxiv_2109_03117
