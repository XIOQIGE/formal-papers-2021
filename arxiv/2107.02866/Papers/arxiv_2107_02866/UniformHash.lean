module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David J. Lee, Samuel McCauley, Shikha
   Singh, Max Stein, "Telescoping Filter: A Practical Adaptive Filter", arXiv:2107.02866,
   https://arxiv.org/abs/2107.02866. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02866.Defs
public import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Random Hash Model for the Telescoping Adaptive Filter

This module defines the uniform random hash probability law `uniformHashLaw` on `HashFn U n m K`
(Section 4 of Lee, McCauley, Singh, and Stein, `arXiv:2107.02866`) and establishes the core
probabilistic identities used throughout the analysis:

* Single-coordinate resampling (`hashProb_and_rem_eq`, `hashProb_and_quot_eq`): if an event `E`
  and target value `g` do not depend on `h.rem x k` (resp. `h.quot x`), then matching that
  coordinate multiplies probability by `1 / m` (resp. `1 / n`).
* Soft-collision binomial law (`expect_softCollCount`): for `y ∉ Q`, the number of elements in `Q`
  sharing `y`'s quotient follows `Bin(|Q|, 1 / n)`.
* Exact law and expectation bound for the ceiling variable `selectorCeiling h Q y`
  (`hashProb_selectorCeiling_eq`, `hashProb_selectorCeiling_eq_zero`,
  `expect_selectorCeiling_le`).

## Main definitions

* `Papers.arxiv_2107_02866.uniformHashLaw`: uniform `PMF` on `HashFn U n m K`.
* `Papers.arxiv_2107_02866.hashProb`: real-valued event probability under `uniformHashLaw`.
* `Papers.arxiv_2107_02866.hashExpect`: real-valued expectation under `uniformHashLaw`.
* `Papers.arxiv_2107_02866.HashFn.updateRem`, `Papers.arxiv_2107_02866.HashFn.updateQuot`:
  single-entry hash coordinate updates.

## Main results

* `Papers.arxiv_2107_02866.hashProb_and_rem_eq`,
  `Papers.arxiv_2107_02866.hashProb_and_quot_eq`: coordinate resampling formulas.
* `Papers.arxiv_2107_02866.hashProb_selectorCeiling_eq`: exact binomial-geometric mixture
  formula for `Pr[selectorCeiling h Q y = k]`.
* `Papers.arxiv_2107_02866.expect_selectorCeiling_le`: upper bound
  `E[selectorCeiling h Q y] ≤ (1 + 1 / (n * (m - 1))) ^ #Q - 1`.
-/

public section

namespace Papers.arxiv_2107_02866

open Finset
open scoped BigOperators

/-- Uniform random hash distribution over `HashFn U n m K` (`main.tex:514`). -/
public noncomputable def uniformHashLaw (U : Type*) [Fintype U] [DecidableEq U]
    (n m K : ℕ) [NeZero n] [NeZero m] : PMF (HashFn U n m K) :=
  Cslib.Probability.PMF.uniformOfFintype (HashFn U n m K)

public theorem uniformHashLaw_eq (U : Type*) [Fintype U] [DecidableEq U]
    (n m K : ℕ) [NeZero n] [NeZero m] :
    uniformHashLaw U n m K = Cslib.Probability.PMF.uniformOfFintype (HashFn U n m K) := by
  rfl

/-- Real-valued probability of an event `E` under `uniformHashLaw U n m K`. -/
public noncomputable def hashProb {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (E : Set (HashFn U n m K)) : ℝ :=
  ((uniformHashLaw U n m K).toOuterMeasure E).toReal

public theorem hashProb_eq_toOuterMeasure {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (E : Set (HashFn U n m K)) :
    hashProb E = ((uniformHashLaw U n m K).toOuterMeasure E).toReal := by
  rfl

/-- Real-valued expectation of a function `f` under `uniformHashLaw U n m K`. -/
public noncomputable def hashExpect {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} (f : HashFn U n m K → ℝ) : ℝ :=
  (∑ h : HashFn U n m K, f h) / (Fintype.card (HashFn U n m K) : ℝ)

public theorem hashExpect_eq {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} (f : HashFn U n m K → ℝ) :
    hashExpect f = (∑ h : HashFn U n m K, f h) / (Fintype.card (HashFn U n m K) : ℝ) := by
  rfl

public theorem hashProb_eq_card_div {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (E : Set (HashFn U n m K))
    [DecidablePred (· ∈ E)] :
    hashProb E = ((Finset.univ.filter (· ∈ E)).card : ℝ) /
      (Fintype.card (HashFn U n m K) : ℝ) := by
  unfold hashProb uniformHashLaw
  exact Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal E

public theorem hashProb_nonneg {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (E : Set (HashFn U n m K)) :
    0 ≤ hashProb E :=
  ENNReal.toReal_nonneg

public theorem hashProb_le_one {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (E : Set (HashFn U n m K)) :
    hashProb E ≤ 1 :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ E

public theorem hashProb_mono {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] {E₁ E₂ : Set (HashFn U n m K)} (h : E₁ ⊆ E₂) :
    hashProb E₁ ≤ hashProb E₂ :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ h

public theorem hashProb_biUnion_le {U ι : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (J : Finset ι) (B : ι → Set (HashFn U n m K)) :
    hashProb (⋃ j ∈ J, B j) ≤ ∑ j ∈ J, hashProb (B j) :=
  Cslib.Probability.PMF.toOuterMeasure_toReal_biUnion_finset_le _ J B

public theorem hashProb_biUnion_of_pairwiseDisjoint {U ι : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (J : Finset ι) {B : ι → Set (HashFn U n m K)}
    (hB : (J : Set ι).PairwiseDisjoint B) :
    hashProb (⋃ j ∈ J, B j) = ∑ j ∈ J, hashProb (B j) := by
  unfold hashProb
  rw [Cslib.Probability.PMF.toOuterMeasure_biUnion_finset _ J hB,
    ENNReal.toReal_sum (fun j _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]

public theorem hashProb_univ {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] :
    hashProb (Set.univ : Set (HashFn U n m K)) = 1 := by
  classical
  rw [hashProb_eq_card_div]
  have hne : (Fintype.card (HashFn U n m K) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp [hne]

public theorem hashProb_empty {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] :
    hashProb (∅ : Set (HashFn U n m K)) = 0 := by
  classical
  rw [hashProb_eq_card_div]
  simp

public theorem hashProb_compl {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (E : Set (HashFn U n m K)) :
    hashProb Eᶜ = 1 - hashProb E := by
  have h := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (uniformHashLaw U n m K) E
  unfold hashProb
  linarith

public theorem hashExpect_mono {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} {f g : HashFn U n m K → ℝ}
    (hfg : ∀ h, f h ≤ g h) :
    hashExpect f ≤ hashExpect g := by
  unfold hashExpect
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun h _ ↦ hfg h) (Nat.cast_nonneg _)

/-- Replace the `k`-th remainder of `x` in `h` by `v`. -/
public def HashFn.updateRem {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (x : U) (k : Fin K) (v : Fin m) : HashFn U n m K :=
  ⟨h.quot, Function.update h.rem x (Function.update (h.rem x) k v)⟩

/-- Replace the quotient of `x` in `h` by `q`. -/
public def HashFn.updateQuot {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (x : U) (q : Fin n) : HashFn U n m K :=
  ⟨Function.update h.quot x q, h.rem⟩

@[simp]
public theorem HashFn.quot_updateRem {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (x : U) (k : Fin K) (v : Fin m) :
    (h.updateRem x k v).quot = h.quot := by
  rfl

@[simp]
public theorem HashFn.rem_updateRem_self {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (x : U) (k : Fin K) (v : Fin m) :
    (h.updateRem x k v).rem x k = v := by
  simp [HashFn.updateRem]

public theorem HashFn.rem_updateRem_of_ne_elem {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) {x y : U} (hxy : y ≠ x) (k : Fin K) (v : Fin m) :
    (h.updateRem x k v).rem y = h.rem y := by
  simp [HashFn.updateRem, Function.update_of_ne hxy]

public theorem HashFn.rem_updateRem_of_ne_level {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (x : U) {k j : Fin K} (hkj : j ≠ k) (v : Fin m) :
    (h.updateRem x k v).rem x j = h.rem x j := by
  simp [HashFn.updateRem, Function.update_of_ne hkj]

@[simp]
public theorem HashFn.updateRem_updateRem {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (x : U) (k : Fin K) (v w : Fin m) :
    (h.updateRem x k v).updateRem x k w = h.updateRem x k w := by
  ext y j
  · rfl
  · by_cases hy : y = x
    · subst hy
      by_cases hj : j = k
      · subst hj; simp
      · simp [HashFn.rem_updateRem_of_ne_level _ _ hj]
    · simp [HashFn.rem_updateRem_of_ne_elem _ hy]

@[simp]
public theorem HashFn.updateRem_self {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (x : U) (k : Fin K) :
    h.updateRem x k (h.rem x k) = h := by
  ext y j
  · rfl
  · by_cases hy : y = x
    · subst hy
      by_cases hj : j = k
      · subst hj; simp
      · simp [HashFn.rem_updateRem_of_ne_level _ _ hj]
    · simp [HashFn.rem_updateRem_of_ne_elem _ hy]

@[simp]
public theorem HashFn.rem_updateQuot {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (x : U) (q : Fin n) :
    (h.updateQuot x q).rem = h.rem := by
  rfl

@[simp]
public theorem HashFn.quot_updateQuot_self {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (x : U) (q : Fin n) :
    (h.updateQuot x q).quot x = q := by
  simp [HashFn.updateQuot]

public theorem HashFn.quot_updateQuot_of_ne {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) {x y : U} (hxy : y ≠ x) (q : Fin n) :
    (h.updateQuot x q).quot y = h.quot y := by
  simp [HashFn.updateQuot, Function.update_of_ne hxy]

@[simp]
public theorem HashFn.updateQuot_updateQuot {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (x : U) (q₁ q₂ : Fin n) :
    (h.updateQuot x q₁).updateQuot x q₂ = h.updateQuot x q₂ := by
  ext y
  · by_cases hy : y = x
    · subst hy; simp
    · simp [HashFn.quot_updateQuot_of_ne _ hy]
  · rfl

@[simp]
public theorem HashFn.updateQuot_self {U : Type*} [DecidableEq U] {n m K : ℕ}
    (h : HashFn U n m K) (x : U) :
    h.updateQuot x (h.quot x) = h := by
  ext y
  · by_cases hy : y = x
    · subst hy; simp
    · simp [HashFn.quot_updateQuot_of_ne _ hy]
  · rfl

/-- Single-remainder resampling: if `E` and `target` are invariant under updating `h.rem x k`,
then `Pr[E h ∧ h.rem x k = target h] = (1 / m) * Pr[E h]`. -/
public theorem hashProb_and_rem_eq {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m]
    (x : U) (k : Fin K) (E : HashFn U n m K → Prop) (target : HashFn U n m K → Fin m)
    (hE : ∀ h v, E (h.updateRem x k v) ↔ E h)
    (htarget : ∀ h v, target (h.updateRem x k v) = target h) :
    hashProb {h | E h ∧ h.rem x k = target h} = (1 / (m : ℝ)) * hashProb {h | E h} := by
  classical
  rw [hashProb_eq_card_div, hashProb_eq_card_div]
  simp only [Set.mem_ofPred_eq]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have hcard_eq : m * (Finset.univ.filter fun h : HashFn U n m K ↦
        E h ∧ h.rem x k = target h).card =
      (Finset.univ.filter fun h : HashFn U n m K ↦ E h).card := by
    have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
        (fun d : Fin m ↦ Finset.univ.filter fun h : HashFn U n m K ↦
          E h ∧ h.rem x k + d = target h) := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro h h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (add_left_cancel (h₁.2.trans h₂.2.symm))
    have hunion : (Finset.univ : Finset (Fin m)).biUnion
        (fun d : Fin m ↦ Finset.univ.filter fun h : HashFn U n m K ↦
          E h ∧ h.rem x k + d = target h) =
        Finset.univ.filter fun h : HashFn U n m K ↦ E h := by
      ext h
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · rintro ⟨_, hE', _⟩; exact hE'
      · intro hE'
        exact ⟨target h - h.rem x k, hE', by abel⟩
    have hfiber : ∀ d : Fin m,
        (Finset.univ.filter fun h : HashFn U n m K ↦ E h ∧ h.rem x k + d = target h).card =
        (Finset.univ.filter fun h : HashFn U n m K ↦ E h ∧ h.rem x k = target h).card := by
      intro d
      refine Finset.card_bij (fun h _ ↦ h.updateRem x k (h.rem x k + d)) ?_ ?_ ?_
      · intro h hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        exact ⟨(hE h _).2 hh.1, by simp [htarget, hh.2]⟩
      · intro h₁ _ h₂ _ heq
        have h1 : (h₁.updateRem x k (h₁.rem x k + d)).rem x k =
            (h₂.updateRem x k (h₂.rem x k + d)).rem x k := congrArg (fun f ↦ f.rem x k) heq
        simp only [HashFn.rem_updateRem_self] at h1
        have hrem : h₁.rem x k = h₂.rem x k := add_right_cancel h1
        have h2 := congrArg (fun f ↦ f.updateRem x k (h₁.rem x k)) heq
        simp only [HashFn.updateRem_updateRem, HashFn.updateRem_self] at h2
        rw [hrem, HashFn.updateRem_self] at h2
        exact h2
      · intro h hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
        refine ⟨h.updateRem x k (h.rem x k - d), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨(hE h _).2 hh.1, ?_⟩
          simp [htarget, hh.2]
        · simp
    calc
      m * (Finset.univ.filter fun h : HashFn U n m K ↦ E h ∧ h.rem x k = target h).card
          = ∑ _d : Fin m,
              (Finset.univ.filter fun h : HashFn U n m K ↦ E h ∧ h.rem x k = target h).card := by
            simp
      _ = ∑ d : Fin m,
            (Finset.univ.filter fun h : HashFn U n m K ↦
              E h ∧ h.rem x k + d = target h).card :=
            Finset.sum_congr rfl fun d _ ↦ (hfiber d).symm
      _ = ((Finset.univ : Finset (Fin m)).biUnion
            (fun d : Fin m ↦ Finset.univ.filter fun h : HashFn U n m K ↦
              E h ∧ h.rem x k + d = target h)).card :=
            (Finset.card_biUnion (fun a ha b hb hab ↦ hdisj ha hb hab)).symm
      _ = (Finset.univ.filter fun h : HashFn U n m K ↦ E h).card := by rw [hunion]
  have hcast : (m : ℝ) * ((Finset.univ.filter fun h : HashFn U n m K ↦
        E h ∧ h.rem x k = target h).card : ℝ) =
      ((Finset.univ.filter fun h : HashFn U n m K ↦ E h).card : ℝ) := by
    exact_mod_cast hcard_eq
  have hden : (Fintype.card (HashFn U n m K) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp [ne_of_gt hm_pos, hden]
  linarith

/-- Single-quotient resampling: if `E` and `target` are invariant under updating `h.quot x`,
then `Pr[E h ∧ h.quot x = target h] = (1 / n) * Pr[E h]`. -/
public theorem hashProb_and_quot_eq {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m]
    (x : U) (E : HashFn U n m K → Prop) (target : HashFn U n m K → Fin n)
    (hE : ∀ h q, E (h.updateQuot x q) ↔ E h)
    (htarget : ∀ h q, target (h.updateQuot x q) = target h) :
    hashProb {h | E h ∧ h.quot x = target h} = (1 / (n : ℝ)) * hashProb {h | E h} := by
  classical
  rw [hashProb_eq_card_div, hashProb_eq_card_div]
  simp only [Set.mem_ofPred_eq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hcard_eq : n * (Finset.univ.filter fun h : HashFn U n m K ↦
        E h ∧ h.quot x = target h).card =
      (Finset.univ.filter fun h : HashFn U n m K ↦ E h).card := by
    have hdisj : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun d : Fin n ↦ Finset.univ.filter fun h : HashFn U n m K ↦
          E h ∧ h.quot x + d = target h) := by
      intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro h h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact hne (add_left_cancel (h₁.2.trans h₂.2.symm))
    have hunion : (Finset.univ : Finset (Fin n)).biUnion
        (fun d : Fin n ↦ Finset.univ.filter fun h : HashFn U n m K ↦
          E h ∧ h.quot x + d = target h) =
        Finset.univ.filter fun h : HashFn U n m K ↦ E h := by
      ext h
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      constructor
      · rintro ⟨_, hE', _⟩; exact hE'
      · intro hE'
        exact ⟨target h - h.quot x, hE', by abel⟩
    have hfiber : ∀ d : Fin n,
        (Finset.univ.filter fun h : HashFn U n m K ↦ E h ∧ h.quot x + d = target h).card =
        (Finset.univ.filter fun h : HashFn U n m K ↦ E h ∧ h.quot x = target h).card := by
      intro d
      refine Finset.card_bij (fun h _ ↦ h.updateQuot x (h.quot x + d)) ?_ ?_ ?_
      · intro h hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        exact ⟨(hE h _).2 hh.1, by simp [htarget, hh.2]⟩
      · intro h₁ _ h₂ _ heq
        have h1 : (h₁.updateQuot x (h₁.quot x + d)).quot x =
            (h₂.updateQuot x (h₂.quot x + d)).quot x := congrArg (fun f ↦ f.quot x) heq
        simp only [HashFn.quot_updateQuot_self] at h1
        have hq : h₁.quot x = h₂.quot x := add_right_cancel h1
        have h2 := congrArg (fun f ↦ f.updateQuot x (h₁.quot x)) heq
        simp only [HashFn.updateQuot_updateQuot, HashFn.updateQuot_self] at h2
        rw [hq, HashFn.updateQuot_self] at h2
        exact h2
      · intro h hh
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
        refine ⟨h.updateQuot x (h.quot x - d), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨(hE h _).2 hh.1, ?_⟩
          simp [htarget, hh.2]
        · simp
    calc
      n * (Finset.univ.filter fun h : HashFn U n m K ↦ E h ∧ h.quot x = target h).card
          = ∑ _d : Fin n,
              (Finset.univ.filter fun h : HashFn U n m K ↦ E h ∧ h.quot x = target h).card := by
            simp
      _ = ∑ d : Fin n,
            (Finset.univ.filter fun h : HashFn U n m K ↦
              E h ∧ h.quot x + d = target h).card :=
            Finset.sum_congr rfl fun d _ ↦ (hfiber d).symm
      _ = ((Finset.univ : Finset (Fin n)).biUnion
            (fun d : Fin n ↦ Finset.univ.filter fun h : HashFn U n m K ↦
              E h ∧ h.quot x + d = target h)).card :=
            (Finset.card_biUnion (fun a ha b hb hab ↦ hdisj ha hb hab)).symm
      _ = (Finset.univ.filter fun h : HashFn U n m K ↦ E h).card := by rw [hunion]
  have hcast : (n : ℝ) * ((Finset.univ.filter fun h : HashFn U n m K ↦
        E h ∧ h.quot x = target h).card : ℝ) =
      ((Finset.univ.filter fun h : HashFn U n m K ↦ E h).card : ℝ) := by
    exact_mod_cast hcard_eq
  have hden : (Fintype.card (HashFn U n m K) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp [ne_of_gt hn_pos, hden]
  linarith

/-- Complement single-remainder resampling: if `E` and `target` are invariant under updating
`h.rem x k`, then `Pr[E h ∧ h.rem x k ≠ target h] = (1 - 1 / m) * Pr[E h]`. -/
public theorem hashProb_and_rem_ne {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m]
    (x : U) (k : Fin K) (E : HashFn U n m K → Prop) (target : HashFn U n m K → Fin m)
    (hE : ∀ h v, E (h.updateRem x k v) ↔ E h)
    (htarget : ∀ h v, target (h.updateRem x k v) = target h) :
    hashProb {h | E h ∧ h.rem x k ≠ target h} = (1 - 1 / (m : ℝ)) * hashProb {h | E h} := by
  have heq := hashProb_and_rem_eq x k E target hE htarget
  have hdisj : Disjoint {h : HashFn U n m K | E h ∧ h.rem x k = target h}
      {h : HashFn U n m K | E h ∧ h.rem x k ≠ target h} := by
    rw [Set.disjoint_left]; intro h h1 h2; exact h2.2 h1.2
  have hunion : {h : HashFn U n m K | E h ∧ h.rem x k = target h} ∪
      {h : HashFn U n m K | E h ∧ h.rem x k ≠ target h} = {h : HashFn U n m K | E h} := by
    ext h; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hadd : hashProb {h : HashFn U n m K | E h ∧ h.rem x k = target h} +
      hashProb {h : HashFn U n m K | E h ∧ h.rem x k ≠ target h} =
      hashProb {h : HashFn U n m K | E h} := by
    unfold hashProb
    rw [← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _),
      ← Cslib.Probability.PMF.toOuterMeasure_union_of_disjoint _ hdisj, hunion]
  linarith

/-- Two-target avoidance resampling: if `E`, `t₁`, `t₂` are invariant under updating `h.rem x k`
and `t₁ h ≠ t₂ h` on `E`, then
`Pr[E h ∧ h.rem x k ≠ t₁ h ∧ h.rem x k ≠ t₂ h] = (1 - 2 / m) * Pr[E h]`. -/
public theorem hashProb_and_rem_ne_two {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m]
    (x : U) (k : Fin K) (E : HashFn U n m K → Prop) (t₁ t₂ : HashFn U n m K → Fin m)
    (hE : ∀ h v, E (h.updateRem x k v) ↔ E h)
    (ht₁ : ∀ h v, t₁ (h.updateRem x k v) = t₁ h)
    (ht₂ : ∀ h v, t₂ (h.updateRem x k v) = t₂ h)
    (hne : ∀ h, E h → t₁ h ≠ t₂ h) :
    hashProb {h | E h ∧ h.rem x k ≠ t₁ h ∧ h.rem x k ≠ t₂ h} =
      (1 - 2 / (m : ℝ)) * hashProb {h | E h} := by
  have he1 := hashProb_and_rem_eq x k E t₁ hE ht₁
  have he2 := hashProb_and_rem_eq x k E t₂ hE ht₂
  let A1 : Set (HashFn U n m K) := {h | E h ∧ h.rem x k = t₁ h}
  let A2 : Set (HashFn U n m K) := {h | E h ∧ h.rem x k = t₂ h}
  let B : Set (HashFn U n m K) := {h | E h ∧ h.rem x k ≠ t₁ h ∧ h.rem x k ≠ t₂ h}
  have hd12 : Disjoint A1 A2 := by
    rw [Set.disjoint_left]; intro h h1 h2; exact hne h h1.1 (h1.2.symm.trans h2.2)
  have hd12B : Disjoint (A1 ∪ A2) B := by
    rw [Set.disjoint_left]; intro h h12 hB
    rcases h12 with h1 | h2
    · exact hB.2.1 h1.2
    · exact hB.2.2 h2.2
  have hunion : (A1 ∪ A2) ∪ B = {h : HashFn U n m K | E h} := by
    ext h; simp only [A1, A2, B, Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hadd : hashProb A1 + hashProb A2 + hashProb B = hashProb {h : HashFn U n m K | E h} := by
    unfold hashProb
    rw [← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _),
      ← Cslib.Probability.PMF.toOuterMeasure_union_of_disjoint _ hd12,
      ← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _),
      ← Cslib.Probability.PMF.toOuterMeasure_union_of_disjoint _ hd12B, hunion]
  have : hashProb B = hashProb {h : HashFn U n m K | E h} - hashProb A1 - hashProb A2 := by
    linarith
  rw [this, he1, he2]
  ring

/-- Complement single-quotient resampling: if `E` and `target` are invariant under updating
`h.quot x`, then `Pr[E h ∧ h.quot x ≠ target h] = (1 - 1 / n) * Pr[E h]`. -/
public theorem hashProb_and_quot_ne {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m]
    (x : U) (E : HashFn U n m K → Prop) (target : HashFn U n m K → Fin n)
    (hE : ∀ h q, E (h.updateQuot x q) ↔ E h)
    (htarget : ∀ h q, target (h.updateQuot x q) = target h) :
    hashProb {h | E h ∧ h.quot x ≠ target h} = (1 - 1 / (n : ℝ)) * hashProb {h | E h} := by
  have heq := hashProb_and_quot_eq x E target hE htarget
  have hdisj : Disjoint {h : HashFn U n m K | E h ∧ h.quot x = target h}
      {h : HashFn U n m K | E h ∧ h.quot x ≠ target h} := by
    rw [Set.disjoint_left]; intro h h1 h2; exact h2.2 h1.2
  have hunion : {h : HashFn U n m K | E h ∧ h.quot x = target h} ∪
      {h : HashFn U n m K | E h ∧ h.quot x ≠ target h} = {h : HashFn U n m K | E h} := by
    ext h; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hadd : hashProb {h : HashFn U n m K | E h ∧ h.quot x = target h} +
      hashProb {h : HashFn U n m K | E h ∧ h.quot x ≠ target h} =
      hashProb {h : HashFn U n m K | E h} := by
    unfold hashProb
    rw [← ENNReal.toReal_add (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _),
      ← Cslib.Probability.PMF.toOuterMeasure_union_of_disjoint _ hdisj, hunion]
  linarith

/-- For distinct `x ≠ y`, the soft-collision probability `Pr[q(x) = q(y)]` equals `1 / n`. -/
public theorem hashProb_quot_eq {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] {x y : U} (hxy : x ≠ y) :
    hashProb {h : HashFn U n m K | h.quot x = h.quot y} = 1 / (n : ℝ) := by
  have h := hashProb_and_quot_eq (U := U) (n := n) (m := m) (K := K) x
    (fun _ ↦ True) (fun h ↦ h.quot y)
    (fun _ _ ↦ Iff.rfl) (fun h q ↦ HashFn.quot_updateQuot_of_ne h hxy.symm q)
  have heq : {h : HashFn U n m K | True ∧ h.quot x = h.quot y} =
      {h : HashFn U n m K | h.quot x = h.quot y} := by
    ext h; simp
  have huniv : ({h : HashFn U n m K | True} : Set (HashFn U n m K)) = Set.univ := rfl
  rw [heq, huniv, hashProb_univ, mul_one] at h
  exact h

/-- For distinct `x ≠ y`, the joint collision probability `Pr[q(x) = q(y) ∧ r_k(x) = r_k(y)]`
equals `1 / (n * m)`. -/
public theorem hashProb_quot_and_rem_eq {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] {x y : U} (hxy : x ≠ y) (k : Fin K) :
    hashProb {h : HashFn U n m K | h.quot x = h.quot y ∧ h.rem x k = h.rem y k} =
      1 / ((n : ℝ) * (m : ℝ)) := by
  have h := hashProb_and_rem_eq (U := U) (n := n) (m := m) (K := K) x k
    (fun h ↦ h.quot x = h.quot y) (fun h ↦ h.rem y k)
    (fun _ _ ↦ Iff.rfl)
    (fun h v ↦ by rw [HashFn.rem_updateRem_of_ne_elem h hxy.symm k v])
  rw [h, hashProb_quot_eq hxy]
  ring

/-! ### Exact soft-collision binomial law and `selectorCeiling` distribution -/

/-- Exact count of functions `f : U → Fin m` avoiding `f y` on every element of `S` (where
`y ∉ S`): `(m - 1) ^ #S` out of `m ^ #S` of all functions. -/
private theorem card_avoid_val {U : Type*} [Fintype U] [DecidableEq U]
    {m : ℕ} [NeZero m] (S : Finset U) (y : U) (hy : y ∉ S) :
    ((Finset.univ.filter fun f : U → Fin m ↦ ∀ x ∈ S, f x ≠ f y).card : ℝ) /
      (Fintype.card (U → Fin m) : ℝ) = (1 - 1 / (m : ℝ)) ^ S.card := by
  classical
  have hden : (Fintype.card (U → Fin m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a S' ha ih =>
    have hy' : y ∉ S' := fun h ↦ hy (Finset.mem_insert_of_mem h)
    have hay : a ≠ y := fun h ↦ hy (h ▸ Finset.mem_insert_self a S')
    have hih := ih hy'
    have hcard_eq : m * (Finset.univ.filter fun f : U → Fin m ↦
          ∀ x ∈ insert a S', f x ≠ f y).card =
        (m - 1) * (Finset.univ.filter fun f : U → Fin m ↦
          ∀ x ∈ S', f x ≠ f y).card := by
      let A : Finset (U → Fin m) :=
        Finset.univ.filter fun f ↦ ∀ x ∈ S', f x ≠ f y
      let F : Fin m → Finset (U → Fin m) := fun d ↦
        A.filter fun f ↦ f a - f y = d
      have hfib : ∀ d : Fin m, (F d).card = (F 0).card := by
        intro d
        refine Finset.card_bij (fun f _ ↦ Function.update f a (f y)) ?_ ?_ ?_
        · intro f hf
          simp only [F, A, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
          refine ⟨fun x hx ↦ ?_, by simp [Function.update_of_ne hay.symm]⟩
          have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
          rw [Function.update_of_ne hxa, Function.update_of_ne hay.symm]
          exact hf.1 x hx
        · intro f₁ hf₁ f₂ hf₂ heq
          simp only [F, A, Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
          funext x
          rcases eq_or_ne x a with rfl | hxa
          · have hy_eq : f₁ y = f₂ y := by
              have h := congrFun heq y
              simpa [Function.update_of_ne hay.symm] using h
            have hsub : f₁ x - f₁ y = f₂ x - f₂ y := hf₁.2.trans hf₂.2.symm
            rw [hy_eq] at hsub
            exact sub_left_inj.mp hsub
          · have h := congrFun heq x
            simpa [Function.update_of_ne hxa] using h
        · intro g hg
          simp only [F, A, Finset.mem_filter, Finset.mem_univ, true_and] at hg
          refine ⟨Function.update g a (g y + d), ?_, ?_⟩
          · simp only [F, A, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨fun x hx ↦ ?_, by simp [Function.update_of_ne hay.symm]⟩
            have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
            rw [Function.update_of_ne hxa, Function.update_of_ne hay.symm]
            exact hg.1 x hx
          · funext x
            rcases eq_or_ne x a with rfl | hxa
            · have hga : g x = g y := sub_eq_zero.mp hg.2
              simp [Function.update_of_ne hay.symm, hga]
            · simp [Function.update_of_ne hxa]
      have hsum_all : A.card = m * (F 0).card := by
        have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint F := by
          intro d₁ _ d₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro f h₁ h₂
          simp only [F, Finset.mem_filter] at h₁ h₂
          exact hne (h₁.2.symm.trans h₂.2)
        have hunion : (Finset.univ : Finset (Fin m)).biUnion F = A := by
          ext f
          simp only [F, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
          constructor
          · rintro ⟨_, hA, _⟩; exact hA
          · intro hA; exact ⟨f a - f y, hA, rfl⟩
        calc
          A.card = ((Finset.univ : Finset (Fin m)).biUnion F).card := by rw [hunion]
          _ = ∑ d : Fin m, (F d).card :=
              Finset.card_biUnion (fun a ha b hb hab ↦ hdisj ha hb hab)
          _ = ∑ _d : Fin m, (F 0).card := Finset.sum_congr rfl fun d _ ↦ hfib d
          _ = m * (F 0).card := by simp
      have hnew_eq : (Finset.univ.filter fun f : U → Fin m ↦
            ∀ x ∈ insert a S', f x ≠ f y) = A \ F 0 := by
        ext f
        simp only [F, A, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, forall_eq_or_imp, sub_eq_zero]
        tauto
      have hsub : F 0 ⊆ A := Finset.filter_subset _ _
      have hnew_card : (Finset.univ.filter fun f : U → Fin m ↦
            ∀ x ∈ insert a S', f x ≠ f y).card = (m - 1) * (F 0).card := by
        rw [hnew_eq, Finset.card_sdiff_of_subset hsub, hsum_all]
        rcases m with _ | m'
        · exact absurd rfl (NeZero.ne 0)
        · simp [Nat.succ_mul]
      rw [hnew_card, hsum_all]
      ring
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
    have hcast : (m : ℝ) * ((Finset.univ.filter fun f : U → Fin m ↦
          ∀ x ∈ insert a S', f x ≠ f y).card : ℝ) =
        ((m : ℝ) - 1) * ((Finset.univ.filter fun f : U → Fin m ↦
          ∀ x ∈ S', f x ≠ f y).card : ℝ) := by
      have hm1 : 1 ≤ m := Nat.succ_le_of_lt (NeZero.pos m)
      have h1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simp [Nat.cast_sub hm1]
      have h2 : ((m * (Finset.univ.filter fun f : U → Fin m ↦
            ∀ x ∈ insert a S', f x ≠ f y).card : ℕ) : ℝ) =
          (((m - 1) * (Finset.univ.filter fun f : U → Fin m ↦
            ∀ x ∈ S', f x ≠ f y).card : ℕ) : ℝ) := by
        exact_mod_cast hcard_eq
      push_cast at h2
      rwa [h1] at h2
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← hih]
    field_simp [ne_of_gt hm_pos, hden] at hcast ⊢
    linarith

/-- For a fixed quotient map `q : U → Fin n`, exact conditional probability (over uniform
remainder tables `r : U → Fin K → Fin m`) that `k ≤ selectorCeiling ⟨q, r⟩ Q y`. -/
private theorem rem_prob_le_selectorCeiling {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero m] (q : U → Fin n) (Q : Finset U) (y : U) (hy : y ∉ Q)
    {k : ℕ} (hk : k ≤ K) :
    ((Finset.univ.filter fun r : U → Fin K → Fin m ↦
        k ≤ selectorCeiling ⟨q, r⟩ Q y).card : ℝ) /
      (Fintype.card (U → Fin K → Fin m) : ℝ) =
      (1 - (1 - 1 / (m : ℝ)) ^ (Q.filter fun x ↦ q x = q y).card) ^ k := by
  classical
  let S := Q.filter fun x ↦ q x = q y
  have hyS : y ∉ S := fun h ↦ hy (Finset.mem_filter.1 h).1
  let e : (U → Fin K → Fin m) ≃ (Fin K → U → Fin m) := Equiv.piComm (fun _ _ ↦ Fin m)
  let hit : (U → Fin m) → Prop := fun f ↦ ∃ x ∈ S, f x = f y
  have hcard_eq : (Finset.univ.filter fun r : U → Fin K → Fin m ↦
        k ≤ selectorCeiling ⟨q, r⟩ Q y).card =
      (Finset.univ.filter fun g : Fin K → U → Fin m ↦
        ∀ j : Fin K, (j : ℕ) < k → hit (g j)).card := by
    refine Finset.card_bij (fun r _ ↦ e r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      rw [le_selectorCeiling_iff ⟨q, r⟩ Q y hk] at hr
      intro j hj
      have hhit := hr j hj
      rw [levelHit_iff] at hhit
      obtain ⟨x, hxQ, hqx, hrx⟩ := hhit
      exact ⟨x, Finset.mem_filter.2 ⟨hxQ, hqx⟩, hrx⟩
    · intro r₁ _ r₂ _ heq; exact e.injective heq
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      refine ⟨e.symm g, ?_, e.apply_symm_apply g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [le_selectorCeiling_iff ⟨q, e.symm g⟩ Q y hk]
      intro j hj
      rw [levelHit_iff]
      obtain ⟨x, hxS, hrx⟩ := hg j hj
      exact ⟨x, (Finset.mem_filter.1 hxS).1, (Finset.mem_filter.1 hxS).2, hrx⟩
  let fiber : Fin K → Finset (U → Fin m) := fun j ↦
    if (j : ℕ) < k then Finset.univ.filter hit else Finset.univ
  have hpi : (Finset.univ.filter fun g : Fin K → U → Fin m ↦
        ∀ j : Fin K, (j : ℕ) < k → hit (g j)) = Fintype.piFinset fiber := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, fiber]
    constructor
    · intro h j
      split_ifs with hj
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h j hj⟩
      · exact Finset.mem_univ _
    · intro h j hj
      have h' := h j
      simp only [hj, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at h'
      exact h'
  have hcard_pi : ((Fintype.piFinset fiber).card : ℝ) =
      ∏ j : Fin K, ((fiber j).card : ℝ) := by
    rw [Fintype.card_piFinset, Nat.cast_prod]
  have hcard_total : (Fintype.card (U → Fin K → Fin m) : ℝ) =
      ∏ _j : Fin K, (Fintype.card (U → Fin m) : ℝ) := by
    have h1 : Fintype.card (U → Fin K → Fin m) = Fintype.card (Fin K → U → Fin m) :=
      Fintype.card_congr e
    rw [h1, Fintype.card_fun, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_cast
  have hden_f : (Fintype.card (U → Fin m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hhit_prob : ((Finset.univ.filter hit).card : ℝ) / (Fintype.card (U → Fin m) : ℝ) =
      1 - (1 - 1 / (m : ℝ)) ^ S.card := by
    have hcompl : (Finset.univ.filter hit).card +
        (Finset.univ.filter fun f : U → Fin m ↦ ∀ x ∈ S, f x ≠ f y).card =
        Fintype.card (U → Fin m) := by
      have hdisj : Disjoint (Finset.univ.filter hit)
          (Finset.univ.filter fun f : U → Fin m ↦ ∀ x ∈ S, f x ≠ f y) := by
        rw [Finset.disjoint_left]
        intro f h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hit] at h1 h2
        obtain ⟨x, hx, hfx⟩ := h1
        exact h2 x hx hfx
      have hunion : (Finset.univ.filter hit) ∪
          (Finset.univ.filter fun f : U → Fin m ↦ ∀ x ∈ S, f x ≠ f y) = Finset.univ := by
        ext f
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, hit]
        by_cases h : ∃ x ∈ S, f x = f y
        · exact Or.inl h
        · push Not at h; exact Or.inr h
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hcast : ((Finset.univ.filter hit).card : ℝ) +
        ((Finset.univ.filter fun f : U → Fin m ↦ ∀ x ∈ S, f x ≠ f y).card : ℝ) =
        (Fintype.card (U → Fin m) : ℝ) := by
      exact_mod_cast hcompl
    have havoid := card_avoid_val (m := m) S y hyS
    rw [← havoid]
    field_simp [hden_f]
    linarith
  rw [hcard_eq, hpi, hcard_pi, hcard_total, ← Finset.prod_div_distrib]
  have hterm : ∀ j : Fin K, ((fiber j).card : ℝ) / (Fintype.card (U → Fin m) : ℝ) =
      if (j : ℕ) < k then 1 - (1 - 1 / (m : ℝ)) ^ S.card else 1 := by
    intro j
    simp only [fiber]
    split_ifs
    · exact hhit_prob
    · simp
  calc
    ∏ j : Fin K, ((fiber j).card : ℝ) / (Fintype.card (U → Fin m) : ℝ)
        = ∏ j : Fin K, if (j : ℕ) < k then 1 - (1 - 1 / (m : ℝ)) ^ S.card else 1 :=
          Finset.prod_congr rfl fun j _ ↦ hterm j
    _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin K ↦ (j : ℕ) < k),
          (1 - (1 - 1 / (m : ℝ)) ^ S.card) := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    _ = (1 - (1 - 1 / (m : ℝ)) ^ S.card) ^
          (Finset.univ.filter (fun j : Fin K ↦ (j : ℕ) < k)).card := Finset.prod_const _
    _ = (1 - (1 - 1 / (m : ℝ)) ^ S.card) ^ k := by
          congr 1
          have hbij : (Finset.univ.filter (fun j : Fin K ↦ (j : ℕ) < k)).card =
              (Finset.range k).card := by
            refine Finset.card_bij (fun j _ ↦ (j : ℕ)) ?_ ?_ ?_
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Finset.mem_range.2 hj
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro r hr
              rw [Finset.mem_range] at hr
              exact ⟨⟨r, lt_of_lt_of_le hr hk⟩, by simp [hr], rfl⟩
          rw [hbij, Finset.card_range]

/-- For a fixed quotient map `q : U → Fin n`, exact conditional probability that
`selectorCeiling ⟨q, r⟩ Q y = k` (for `k < K`). -/
private theorem rem_prob_eq_selectorCeiling {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero m] (q : U → Fin n) (Q : Finset U) (y : U) (hy : y ∉ Q)
    {k : ℕ} (hk : k < K) :
    ((Finset.univ.filter fun r : U → Fin K → Fin m ↦
        selectorCeiling ⟨q, r⟩ Q y = k).card : ℝ) /
      (Fintype.card (U → Fin K → Fin m) : ℝ) =
      (1 - (1 - 1 / (m : ℝ)) ^ (Q.filter fun x ↦ q x = q y).card) ^ k *
        (1 - 1 / (m : ℝ)) ^ (Q.filter fun x ↦ q x = q y).card := by
  classical
  have h1 := rem_prob_le_selectorCeiling (m := m) q Q y hy (le_of_lt hk)
  have h2 := rem_prob_le_selectorCeiling (m := m) q Q y hy (Nat.succ_le_of_lt hk)
  have hsub : (Finset.univ.filter fun r : U → Fin K → Fin m ↦
        k + 1 ≤ selectorCeiling ⟨q, r⟩ Q y) ⊆
      (Finset.univ.filter fun r : U → Fin K → Fin m ↦
        k ≤ selectorCeiling ⟨q, r⟩ Q y) := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    omega
  have hsdiff : (Finset.univ.filter fun r : U → Fin K → Fin m ↦
        selectorCeiling ⟨q, r⟩ Q y = k) =
      (Finset.univ.filter fun r : U → Fin K → Fin m ↦
        k ≤ selectorCeiling ⟨q, r⟩ Q y) \
      (Finset.univ.filter fun r : U → Fin K → Fin m ↦
        k + 1 ≤ selectorCeiling ⟨q, r⟩ Q y) := by
    ext r
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hsdiff, Finset.card_sdiff_of_subset hsub,
    Nat.cast_sub (Finset.card_le_card hsub), sub_div, h1, h2, pow_succ]
  ring

/-- Binomial expectation of any function `φ` of the soft-collision count
`M(q) = #(Q.filter (fun x ↦ q x = q y))` under a uniform quotient function `q : U → Fin n`
(when `y ∉ Q`). -/
public theorem expect_softCollCount {U : Type*} [Fintype U] [DecidableEq U]
    {n : ℕ} [NeZero n] (Q : Finset U) (y : U) (hy : y ∉ Q) (φ : ℕ → ℝ) :
    (∑ q : U → Fin n, φ (Q.filter fun x ↦ q x = q y).card) /
      (Fintype.card (U → Fin n) : ℝ) =
      ∑ j ∈ Finset.range (Q.card + 1),
        (Nat.choose Q.card j : ℝ) * (1 / (n : ℝ)) ^ j *
          (1 - 1 / (n : ℝ)) ^ (Q.card - j) * φ j := by
  classical
  have hden : (Fintype.card (U → Fin n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 Fintype.card_ne_zero
  induction Q using Finset.induction_on generalizing φ with
  | empty =>
    simp only [Finset.filter_empty, Finset.card_empty, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self,
      Nat.cast_one, pow_zero, Nat.sub_self, one_mul, mul_one]
    exact mul_div_cancel_left₀ (φ 0) hden
  | @insert a Q' ha ih =>
    have hy' : y ∉ Q' := fun h ↦ hy (Finset.mem_insert_of_mem h)
    have hay : a ≠ y := fun h ↦ hy (h ▸ Finset.mem_insert_self a Q')
    have hsplit : (∑ q : U → Fin n, φ ((insert a Q').filter fun x ↦ q x = q y).card) =
        ∑ d : Fin n, ∑ q ∈ Finset.univ.filter (fun q : U → Fin n ↦ q a - q y = d),
          φ ((insert a Q').filter fun x ↦ q x = q y).card := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext q
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
        exact ⟨q a - q y, rfl⟩
      · intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro q h₁ h₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
        exact hne (h₁.symm.trans h₂)
    have hfiber_sum : ∀ (d : Fin n) (ψ : ℕ → ℝ),
        (n : ℝ) * (∑ q ∈ Finset.univ.filter (fun q : U → Fin n ↦ q a - q y = d),
          ψ (Q'.filter fun x ↦ q x = q y).card) =
        ∑ q : U → Fin n, ψ (Q'.filter fun x ↦ q x = q y).card := by
      intro d ψ
      have hshift : ∀ d' : Fin n,
          (∑ q ∈ Finset.univ.filter (fun q : U → Fin n ↦ q a - q y = d'),
            ψ (Q'.filter fun x ↦ q x = q y).card) =
          (∑ q ∈ Finset.univ.filter (fun q : U → Fin n ↦ q a - q y = d),
            ψ (Q'.filter fun x ↦ q x = q y).card) := by
        intro d'
        refine Finset.sum_bij (fun q _ ↦ Function.update q a (q y + d)) ?_ ?_ ?_ ?_
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          simp [Function.update_of_ne hay.symm]
        · intro q₁ hq₁ q₂ hq₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq₁ hq₂
          funext x
          rcases eq_or_ne x a with rfl | hxa
          · have hy_eq : q₁ y = q₂ y := by
              have h := congrFun heq y
              simpa [Function.update_of_ne hay.symm] using h
            have hsub : q₁ x - q₁ y = q₂ x - q₂ y := hq₁.trans hq₂.symm
            rw [hy_eq] at hsub
            exact sub_left_inj.mp hsub
          · have h := congrFun heq x
            simpa [Function.update_of_ne hxa] using h
        · intro g hg
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
          refine ⟨Function.update g a (g y + d'), ?_, ?_⟩
          · simp [Function.update_of_ne hay.symm]
          · funext x
            rcases eq_or_ne x a with rfl | hxa
            · have hga : g x = g y + d := eq_add_of_sub_eq' hg
              simp [Function.update_of_ne hay.symm, hga]
            · simp [Function.update_of_ne hxa]
        · intro q _
          congr 2
          refine Finset.filter_congr fun x hx ↦ ?_
          have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
          simp [Function.update_of_ne hxa, Function.update_of_ne hay.symm]
      have htot : (∑ q : U → Fin n, ψ (Q'.filter fun x ↦ q x = q y).card) =
          ∑ d' : Fin n, ∑ q ∈ Finset.univ.filter (fun q : U → Fin n ↦ q a - q y = d'),
            ψ (Q'.filter fun x ↦ q x = q y).card := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext q; simp
        · intro d₁ _ d₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro q h₁ h₂
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
          exact hne (h₁.symm.trans h₂)
      rw [htot]
      calc
        (n : ℝ) * (∑ q ∈ Finset.univ.filter (fun q : U → Fin n ↦ q a - q y = d),
            ψ (Q'.filter fun x ↦ q x = q y).card)
            = ∑ _d' : Fin n,
                ∑ q ∈ Finset.univ.filter (fun q : U → Fin n ↦ q a - q y = d),
                  ψ (Q'.filter fun x ↦ q x = q y).card := by
              simp
        _ = ∑ d' : Fin n,
              ∑ q ∈ Finset.univ.filter (fun q : U → Fin n ↦ q a - q y = d'),
                ψ (Q'.filter fun x ↦ q x = q y).card :=
              Finset.sum_congr rfl fun d' _ ↦ (hshift d').symm
    have hstep : (∑ q : U → Fin n, φ ((insert a Q').filter fun x ↦ q x = q y).card) /
          (Fintype.card (U → Fin n) : ℝ) =
        (1 / (n : ℝ)) * ((∑ q : U → Fin n, φ ((Q'.filter fun x ↦ q x = q y).card + 1)) /
          (Fintype.card (U → Fin n) : ℝ)) +
        (1 - 1 / (n : ℝ)) * ((∑ q : U → Fin n, φ (Q'.filter fun x ↦ q x = q y).card) /
          (Fintype.card (U → Fin n) : ℝ)) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
      have h0 : ∑ q ∈ Finset.univ.filter (fun q : U → Fin n ↦ q a - q y = 0),
            φ ((insert a Q').filter fun x ↦ q x = q y).card =
          ∑ q ∈ Finset.univ.filter (fun q : U → Fin n ↦ q a - q y = 0),
            φ ((Q'.filter fun x ↦ q x = q y).card + 1) := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero] at hq
        rw [Finset.filter_insert]
        simp only [hq, ↓reduceIte]
        rw [Finset.card_insert_of_notMem]
        intro hmem; exact ha (Finset.mem_filter.1 hmem).1
      have hne0 : ∀ d : Fin n, d ≠ 0 →
          ∑ q ∈ Finset.univ.filter (fun q : U → Fin n ↦ q a - q y = d),
            φ ((insert a Q').filter fun x ↦ q x = q y).card =
          ∑ q ∈ Finset.univ.filter (fun q : U → Fin n ↦ q a - q y = d),
            φ (Q'.filter fun x ↦ q x = q y).card := by
        intro d hd
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hneq : q a ≠ q y := fun h ↦ hd (by rw [← hq, h, sub_self])
        rw [Finset.filter_insert]
        simp only [hneq, ↓reduceIte]
      have hsum_all : (n : ℝ) * (∑ q : U → Fin n,
            φ ((insert a Q').filter fun x ↦ q x = q y).card) =
          (∑ q : U → Fin n, φ ((Q'.filter fun x ↦ q x = q y).card + 1)) +
          ((n : ℝ) - 1) * (∑ q : U → Fin n, φ (Q'.filter fun x ↦ q x = q y).card) := by
        rw [hsplit, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin n)), h0, mul_add]
        have hrest : (n : ℝ) * (∑ d ∈ Finset.univ.erase (0 : Fin n),
              ∑ q ∈ Finset.univ.filter (fun q : U → Fin n ↦ q a - q y = d),
                φ ((insert a Q').filter fun x ↦ q x = q y).card) =
            ((n : ℝ) - 1) * (∑ q : U → Fin n, φ (Q'.filter fun x ↦ q x = q y).card) := by
          rw [Finset.mul_sum]
          have hterm : ∀ d ∈ Finset.univ.erase (0 : Fin n),
              (n : ℝ) * (∑ q ∈ Finset.univ.filter (fun q : U → Fin n ↦ q a - q y = d),
                φ ((insert a Q').filter fun x ↦ q x = q y).card) =
              ∑ q : U → Fin n, φ (Q'.filter fun x ↦ q x = q y).card := by
            intro d hd
            rw [hne0 d (Finset.mem_erase.1 hd).1, hfiber_sum d φ]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hn1 : 1 ≤ n := Nat.succ_le_of_lt (NeZero.pos n)
          rw [Nat.cast_sub hn1, Nat.cast_one]
        rw [hfiber_sum 0 (fun k ↦ φ (k + 1)), hrest]
      field_simp [ne_of_gt hn_pos, hden]
      linarith
    rw [hstep, ih hy' (fun k ↦ φ (k + 1)), ih hy' φ, Finset.card_insert_of_notMem ha]
    set p : ℝ := 1 / (n : ℝ)
    set q' : ℝ := 1 - p
    set N := Q'.card
    rw [Finset.mul_sum, Finset.mul_sum]
    have hsum1 : ∑ j ∈ Finset.range (N + 1),
          p * ((Nat.choose N j : ℝ) * p ^ j * q' ^ (N - j) * φ (j + 1)) =
        ∑ j ∈ Finset.range (N + 1),
          (Nat.choose N j : ℝ) * p ^ (j + 1) * q' ^ (N + 1 - (j + 1)) * φ (j + 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ, pow_succ]
      ring
    have hsum2 : ∑ j ∈ Finset.range (N + 1),
          q' * ((Nat.choose N j : ℝ) * p ^ j * q' ^ (N - j) * φ j) =
        q' ^ (N + 1) * φ 0 + ∑ j ∈ Finset.range N,
          (Nat.choose N (j + 1) : ℝ) * p ^ (j + 1) * q' ^ (N - j) * φ (j + 1) := by
      rw [Finset.sum_range_succ']
      have h0 : q' * ((Nat.choose N 0 : ℝ) * p ^ 0 * q' ^ (N - 0) * φ 0) =
          q' ^ (N + 1) * φ 0 := by
        simp [pow_succ]; ring
      rw [h0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hsub : N - j = (N - (j + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hsum1, hsum2, Finset.sum_range_succ (f := fun j ↦
      (Nat.choose N j : ℝ) * p ^ (j + 1) * q' ^ (N + 1 - (j + 1)) * φ (j + 1))]
    rw [Finset.sum_range_succ' (f := fun j ↦
      (Nat.choose (N + 1) j : ℝ) * p ^ j * q' ^ (N + 1 - j) * φ j)]
    rw [Finset.sum_range_succ (f := fun j ↦
      (Nat.choose (N + 1) (j + 1) : ℝ) * p ^ (j + 1) * q' ^ (N + 1 - (j + 1)) * φ (j + 1))]
    have hmid : ∑ j ∈ Finset.range N,
          (Nat.choose N j : ℝ) * p ^ (j + 1) * q' ^ (N + 1 - (j + 1)) * φ (j + 1) +
        ∑ j ∈ Finset.range N,
          (Nat.choose N (j + 1) : ℝ) * p ^ (j + 1) * q' ^ (N - j) * φ (j + 1) =
        ∑ j ∈ Finset.range N,
          (Nat.choose (N + 1) (j + 1) : ℝ) * p ^ (j + 1) * q' ^ (N + 1 - (j + 1)) * φ (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.succ_sub_succ, Nat.choose_succ_succ, Nat.cast_add]
      ring
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, Nat.sub_zero,
      Nat.sub_self, one_mul, mul_one]
    linarith

/-- Exact probability `Pr[selectorCeiling h Q y = k]` (for `k < K`, `y ∉ Q`) as the binomial
mixture of geometric distributions. -/
public theorem hashProb_selectorCeiling_eq {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (Q : Finset U) (y : U) (hy : y ∉ Q)
    {k : ℕ} (hk : k < K) :
    hashProb {h : HashFn U n m K | selectorCeiling h Q y = k} =
      ∑ j ∈ Finset.range (Q.card + 1),
        (Nat.choose Q.card j : ℝ) * (1 / (n : ℝ)) ^ j * (1 - 1 / (n : ℝ)) ^ (Q.card - j) *
          ((1 - (1 - 1 / (m : ℝ)) ^ j) ^ k * (1 - 1 / (m : ℝ)) ^ j) := by
  classical
  rw [hashProb_eq_card_div]
  simp only [Set.mem_ofPred_eq]
  have hprod : ((Finset.univ.filter fun h : HashFn U n m K ↦
        selectorCeiling h Q y = k).card : ℝ) /
      (Fintype.card (HashFn U n m K) : ℝ) =
      (∑ q : U → Fin n,
        ((Finset.univ.filter fun r : U → Fin K → Fin m ↦
          selectorCeiling ⟨q, r⟩ Q y = k).card : ℝ) /
        (Fintype.card (U → Fin K → Fin m) : ℝ)) /
      (Fintype.card (U → Fin n) : ℝ) := by
    have hcard_total : Fintype.card (HashFn U n m K) =
        Fintype.card (U → Fin n) * Fintype.card (U → Fin K → Fin m) := by
      rw [Fintype.card_congr (HashFn.equivProd U n m K), Fintype.card_prod]
    have hcard_num : (Finset.univ.filter fun h : HashFn U n m K ↦
          selectorCeiling h Q y = k).card =
        ∑ q : U → Fin n, (Finset.univ.filter fun r : U → Fin K → Fin m ↦
          selectorCeiling ⟨q, r⟩ Q y = k).card := by
      have h1 : (Finset.univ.filter fun h : HashFn U n m K ↦
            selectorCeiling h Q y = k).card =
          (Finset.univ.filter fun p : (U → Fin n) × (U → Fin K → Fin m) ↦
            selectorCeiling ⟨p.1, p.2⟩ Q y = k).card := by
        refine Finset.card_bij (fun h _ ↦ HashFn.equivProd U n m K h) ?_ ?_ ?_
        · intro h hh
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, HashFn.equivProd_apply] at hh ⊢
          exact hh
        · intro h₁ _ h₂ _ heq; exact (HashFn.equivProd U n m K).injective heq
        · intro p hp
          refine ⟨(HashFn.equivProd U n m K).symm p, ?_,
            (HashFn.equivProd U n m K).apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            HashFn.equivProd_symm_apply] at hp ⊢
          exact hp
      rw [h1, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.card_filter]
    rw [hcard_num, hcard_total, Nat.cast_sum, Nat.cast_mul, mul_comm, ← div_div, Finset.sum_div]
  rw [hprod]
  have hcongr : ∑ q : U → Fin n,
        ((Finset.univ.filter fun r : U → Fin K → Fin m ↦
          selectorCeiling ⟨q, r⟩ Q y = k).card : ℝ) /
        (Fintype.card (U → Fin K → Fin m) : ℝ) =
      ∑ q : U → Fin n,
        (1 - (1 - 1 / (m : ℝ)) ^ (Q.filter fun x ↦ q x = q y).card) ^ k *
          (1 - 1 / (m : ℝ)) ^ (Q.filter fun x ↦ q x = q y).card :=
    Finset.sum_congr rfl fun q _ ↦ rem_prob_eq_selectorCeiling (m := m) q Q y hy hk
  rw [hcongr]
  exact expect_softCollCount Q y hy fun j ↦
    (1 - (1 - 1 / (m : ℝ)) ^ j) ^ k * (1 - 1 / (m : ℝ)) ^ j

/-- Exact probability `Pr[selectorCeiling h Q y = 0] = (1 - 1 / (n * m)) ^ #Q` (when `0 < K` and
`y ∉ Q`). -/
public theorem hashProb_selectorCeiling_eq_zero {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (Q : Finset U) (y : U) (hy : y ∉ Q) (hK : 0 < K) :
    hashProb {h : HashFn U n m K | selectorCeiling h Q y = 0} =
      (1 - 1 / ((n : ℝ) * (m : ℝ))) ^ Q.card := by
  rw [hashProb_selectorCeiling_eq Q y hy hK]
  have hbinom := add_pow ((1 / (n : ℝ)) * (1 - 1 / (m : ℝ))) (1 - 1 / (n : ℝ)) Q.card
  have hbase : (1 / (n : ℝ)) * (1 - 1 / (m : ℝ)) + (1 - 1 / (n : ℝ)) =
      1 - 1 / ((n : ℝ) * (m : ℝ)) := by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
    field_simp [hn, hm]
    ring
  rw [hbase] at hbinom
  rw [hbinom]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_zero, one_mul, mul_pow]
  ring

/-- Upper bound on the expectation of `selectorCeiling h Q y` for `m ≥ 2` and `y ∉ Q`:
`E[selectorCeiling h Q y] ≤ (1 + 1 / (n * (m - 1))) ^ #Q - 1`. -/
public theorem expect_selectorCeiling_le {U : Type*} [Fintype U] [DecidableEq U]
    {n m K : ℕ} [NeZero n] [NeZero m] (hm : 2 ≤ m) (Q : Finset U) (y : U) (hy : y ∉ Q) :
    hashExpect (fun h : HashFn U n m K ↦ (selectorCeiling h Q y : ℝ)) ≤
      (1 + 1 / ((n : ℝ) * ((m : ℝ) - 1))) ^ Q.card - 1 := by
  classical
  have htail : ∀ h : HashFn U n m K, (selectorCeiling h Q y : ℝ) =
      ∑ k ∈ Finset.range K, if k + 1 ≤ selectorCeiling h Q y then (1 : ℝ) else 0 := by
    intro h
    have hle := selectorCeiling_le h Q y
    have hnat : selectorCeiling h Q y =
        ((Finset.range K).filter (fun k ↦ k + 1 ≤ selectorCeiling h Q y)).card := by
      have heq : (Finset.range K).filter (fun k ↦ k + 1 ≤ selectorCeiling h Q y) =
          Finset.range (selectorCeiling h Q y) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [heq, Finset.card_range]
    conv_lhs => rw [hnat, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  have hcard_total : (Fintype.card (HashFn U n m K) : ℝ) =
      (Fintype.card (U → Fin n) : ℝ) * (Fintype.card (U → Fin K → Fin m) : ℝ) := by
    have h1 : Fintype.card (HashFn U n m K) =
        Fintype.card (U → Fin n) * Fintype.card (U → Fin K → Fin m) := by
      rw [Fintype.card_congr (HashFn.equivProd U n m K), Fintype.card_prod]
    exact_mod_cast h1
  have hexp_eq : hashExpect (fun h : HashFn U n m K ↦ (selectorCeiling h Q y : ℝ)) =
      (∑ q : U → Fin n,
        ∑ k ∈ Finset.range K,
          (1 - (1 - 1 / (m : ℝ)) ^ (Q.filter fun x ↦ q x = q y).card) ^ (k + 1)) /
      (Fintype.card (U → Fin n) : ℝ) := by
    unfold hashExpect
    have hsum_h : (∑ h : HashFn U n m K, (selectorCeiling h Q y : ℝ)) =
        ∑ q : U → Fin n, ∑ r : U → Fin K → Fin m, (selectorCeiling ⟨q, r⟩ Q y : ℝ) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (HashFn.equivProd U n m K) _ _ fun h ↦ ?_
      simp [HashFn.equivProd_apply]
    rw [hsum_h, hcard_total, mul_comm, ← div_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    calc
      (∑ r : U → Fin K → Fin m, (selectorCeiling ⟨q, r⟩ Q y : ℝ)) /
          (Fintype.card (U → Fin K → Fin m) : ℝ)
          = (∑ r : U → Fin K → Fin m, ∑ k ∈ Finset.range K,
              if k + 1 ≤ selectorCeiling ⟨q, r⟩ Q y then (1 : ℝ) else 0) /
            (Fintype.card (U → Fin K → Fin m) : ℝ) := by
              congr 1; exact Finset.sum_congr rfl fun r _ ↦ htail ⟨q, r⟩
      _ = (∑ k ∈ Finset.range K, ∑ r : U → Fin K → Fin m,
            if k + 1 ≤ selectorCeiling ⟨q, r⟩ Q y then (1 : ℝ) else 0) /
          (Fintype.card (U → Fin K → Fin m) : ℝ) := by rw [Finset.sum_comm]
      _ = ∑ k ∈ Finset.range K,
            ((Finset.univ.filter fun r : U → Fin K → Fin m ↦
              k + 1 ≤ selectorCeiling ⟨q, r⟩ Q y).card : ℝ) /
            (Fintype.card (U → Fin K → Fin m) : ℝ) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_boole]
      _ = ∑ k ∈ Finset.range K,
            (1 - (1 - 1 / (m : ℝ)) ^ (Q.filter fun x ↦ q x = q y).card) ^ (k + 1) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          exact rem_prob_le_selectorCeiling (m := m) q Q y hy
            (Nat.succ_le_of_lt (Finset.mem_range.1 hk))
  rw [hexp_eq]
  have hgeom : ∀ M : ℕ,
      ∑ k ∈ Finset.range K, (1 - (1 - 1 / (m : ℝ)) ^ M) ^ (k + 1) ≤
        ((1 - 1 / (m : ℝ)) ^ M)⁻¹ - 1 := by
    intro M
    have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    have h1m_pos : (0 : ℝ) < 1 - 1 / (m : ℝ) := by
      have : 1 / (m : ℝ) < 1 := (div_lt_one (by linarith)).2 hm_gt1
      linarith
    have hs_pos : (0 : ℝ) < (1 - 1 / (m : ℝ)) ^ M := pow_pos h1m_pos M
    have hs_le1 : (1 - 1 / (m : ℝ)) ^ M ≤ 1 := by
      refine pow_le_one₀ (le_of_lt h1m_pos) ?_
      have : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
      linarith
    set s : ℝ := (1 - 1 / (m : ℝ)) ^ M
    have hr_nonneg : 0 ≤ 1 - s := by linarith
    have hsum_id : s * (∑ k ∈ Finset.range K, (1 - s) ^ (k + 1)) =
        (1 - s) * (1 - (1 - s) ^ K) := by
      have hmul : ∑ k ∈ Finset.range K, (1 - s) ^ (k + 1) =
          (1 - s) * ∑ k ∈ Finset.range K, (1 - s) ^ k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
      rw [hmul]
      have hgeom_sum := geom_sum_mul_neg (1 - s) K
      have hsub : 1 - (1 - s) = s := by ring
      rw [hsub] at hgeom_sum
      calc
        s * ((1 - s) * ∑ k ∈ Finset.range K, (1 - s) ^ k)
            = (1 - s) * ((∑ k ∈ Finset.range K, (1 - s) ^ k) * s) := by ring
        _ = (1 - s) * (1 - (1 - s) ^ K) := by rw [hgeom_sum]
    have hrK_nonneg : 0 ≤ (1 - s) ^ K := pow_nonneg hr_nonneg K
    have hle_mul : s * (∑ k ∈ Finset.range K, (1 - s) ^ (k + 1)) ≤ 1 - s := by
      rw [hsum_id]
      nlinarith
    have hdiv : ∑ k ∈ Finset.range K, (1 - s) ^ (k + 1) ≤ (1 - s) / s :=
      (le_div_iff₀' hs_pos).2 hle_mul
    have hrew : (1 - s) / s = s⁻¹ - 1 := by
      field_simp [ne_of_gt hs_pos]
    linarith
  have hle_exp : (∑ q : U → Fin n,
        ∑ k ∈ Finset.range K,
          (1 - (1 - 1 / (m : ℝ)) ^ (Q.filter fun x ↦ q x = q y).card) ^ (k + 1)) /
      (Fintype.card (U → Fin n) : ℝ) ≤
      (∑ q : U → Fin n,
        (((1 - 1 / (m : ℝ)) ^ (Q.filter fun x ↦ q x = q y).card)⁻¹ - 1)) /
      (Fintype.card (U → Fin n) : ℝ) :=
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun q _ ↦ hgeom _) (Nat.cast_nonneg _)
  refine hle_exp.trans_eq ?_
  rw [expect_softCollCount Q y hy fun j ↦ (((1 - 1 / (m : ℝ)) ^ j)⁻¹ - 1)]
  have hsplit_sub : ∑ j ∈ Finset.range (Q.card + 1),
        (Nat.choose Q.card j : ℝ) * (1 / (n : ℝ)) ^ j * (1 - 1 / (n : ℝ)) ^ (Q.card - j) *
          (((1 - 1 / (m : ℝ)) ^ j)⁻¹ - 1) =
      (∑ j ∈ Finset.range (Q.card + 1),
        (Nat.choose Q.card j : ℝ) * ((1 / (n : ℝ)) * (1 - 1 / (m : ℝ))⁻¹) ^ j *
          (1 - 1 / (n : ℝ)) ^ (Q.card - j)) -
      (∑ j ∈ Finset.range (Q.card + 1),
        (Nat.choose Q.card j : ℝ) * (1 / (n : ℝ)) ^ j * (1 - 1 / (n : ℝ)) ^ (Q.card - j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, inv_pow]
    ring
  rw [hsplit_sub]
  have hsum_one : ∑ j ∈ Finset.range (Q.card + 1),
        (Nat.choose Q.card j : ℝ) * (1 / (n : ℝ)) ^ j * (1 - 1 / (n : ℝ)) ^ (Q.card - j) = 1 := by
    have hb := add_pow (1 / (n : ℝ)) (1 - 1 / (n : ℝ)) Q.card
    have h1 : (1 / (n : ℝ)) + (1 - 1 / (n : ℝ)) = 1 := by ring
    rw [h1, one_pow] at hb
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hb.symm
    ring
  have hsum_mgf : ∑ j ∈ Finset.range (Q.card + 1),
        (Nat.choose Q.card j : ℝ) * ((1 / (n : ℝ)) * (1 - 1 / (m : ℝ))⁻¹) ^ j *
          (1 - 1 / (n : ℝ)) ^ (Q.card - j) =
      (1 + 1 / ((n : ℝ) * ((m : ℝ) - 1))) ^ Q.card := by
    have hb := add_pow ((1 / (n : ℝ)) * (1 - 1 / (m : ℝ))⁻¹) (1 - 1 / (n : ℝ)) Q.card
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    have hm0 : (m : ℝ) ≠ 0 := by linarith
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have hbase : (1 / (n : ℝ)) * (1 - 1 / (m : ℝ))⁻¹ + (1 - 1 / (n : ℝ)) =
        1 + 1 / ((n : ℝ) * ((m : ℝ) - 1)) := by
      field_simp [hn, hm0, hm1]
      ring
    rw [hbase] at hb
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hb.symm
    ring
  rw [hsum_one, hsum_mgf]

end Papers.arxiv_2107_02866
