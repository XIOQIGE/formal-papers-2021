/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Ron-Zewi, Ronen Shaltiel, and Nithin
   Varma, "Query Complexity Lower Bounds for Local List-Decoding and Hard-Core Predicates (Even
   for Small Rate and Huge Lists)", lipics-itcs-2021-33, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2021.33. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.PMF
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Papers.lipics_itcs_2021_33.CoinKL
import CslibFrontier.Probability.BitString.BinarySymmetricChannel
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Helper Lemmas for Theorem 5 (Large-`ε` Local List-Decoding Lower Bound)

This module collects helper infrastructure used in `Papers.lipics_itcs_2021_33.LargeEps`:

* Majority-tree amplification failure bound (`majTree_failure_le_large`) and `exp_neg_481_le`.
* Tape-based simulation of decision trees conditioned on partial noise assignments
  (`evalWithNoiseTape`, `prob_evalWithNoiseTape_eq_assignCondProb`) and its word-side translation
  under `BSC_{1/2}` (`wordPart`, `evalPartialWord`, `queriesPartialWord`,
  `prob_evalWithNoiseTape_half_eq_evalPartialWord`).
* Heavy-hitter trench-warfare decomposition (`combinePartial`, `trench_warfare_aux`).
* Analytic exponent inequality (`log_le_inv_mul_rpow`).
-/

public section

namespace Papers.lipics_itcs_2021_33

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped unitInterval

/-! ### Majority amplification for constant error `δ < 1/3` -/

theorem majTree_failure_le_large {R : Type*} [Fintype R] [Nonempty R]
    (P : R → Bool) (target : Bool) {δ : ℝ} (hδ : δ < 1 / 3)
    (hP : 1 - δ ≤ ((univ.filter fun r : R => P r = target).card : ℝ) / Fintype.card R)
    (t : ℕ) :
    ((Cslib.Probability.PMF.pi (fun _ : Fin t => PMF.uniformOfFintype R)).toOuterMeasure
      {rs : Fin t → R | decide (t / 2 + 1 ≤ #{l : Fin t | P (rs l) = true}) ≠ target}).toReal ≤
      Real.exp (-(t : ℝ) / 48) := by
  let p : Fin t → PMF R := fun _ => PMF.uniformOfFintype R
  let score : Fin t → R → ℝ := fun _ r => if P r = target then 1 else 0
  have hscore : ∀ l r, r ∈ (p l).support → score l r ∈ Set.Icc (0 : ℝ) 1 := by
    intro l r _
    dsimp [score]
    split_ifs <;> norm_num
  have hmean_coord : ∀ l : Fin t, 2 / 3 ≤ ∑ r : R, (p l r).toReal * score l r := by
    intro l
    have heq : ∑ r : R, (p l r).toReal * score l r =
        ((univ.filter fun r : R => P r = target).card : ℝ) / Fintype.card R := by
      simp only [p, score, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [← div_eq_mul_inv]
    rw [heq]
    linarith
  have hmean : (2 / 3 : ℝ) * t ≤ ∑ l : Fin t, ∑ r : R, (p l r).toReal * score l r := by
    calc (2 / 3 : ℝ) * t = ∑ _l : Fin t, (2 / 3 : ℝ) := by simp; ring
      _ ≤ ∑ l : Fin t, ∑ r : R, (p l r).toReal * score l r :=
        Finset.sum_le_sum fun l _ => hmean_coord l
  have hsub : {rs : Fin t → R |
        decide (t / 2 + 1 ≤ #{l : Fin t | P (rs l) = true}) ≠ target} ⊆
      {rs : Fin t → R | ∑ l : Fin t, score l (rs l) ≤ (1 - 1 / 4) * ((2 / 3 : ℝ) * t)} := by
    intro rs hrs
    simp only [Set.mem_ofPred_eq] at hrs ⊢
    have hsplit : #{l : Fin t | P (rs l) = target} + #{l : Fin t | P (rs l) ≠ target} = t := by
      simpa using Finset.card_filter_add_card_filter_not (s := univ)
        (fun l : Fin t => P (rs l) = target)
    have hle_half : #{l : Fin t | P (rs l) = target} ≤ t / 2 := by
      cases target
      · have hne : t / 2 + 1 ≤ #{l : Fin t | P (rs l) = true} := by simpa using hrs
        have hfalse : #{l : Fin t | P (rs l) = false} + #{l : Fin t | P (rs l) = true} = t := by
          simpa [Bool.not_eq_false] using hsplit
        omega
      · have hlt : #{l : Fin t | P (rs l) = true} < t / 2 + 1 := by simpa using hrs
        omega
    have hsum_eq : ∑ l : Fin t, score l (rs l) = (#{l : Fin t | P (rs l) = target} : ℝ) := by
      simp only [score, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    have h1 : (#{l : Fin t | P (rs l) = target} : ℝ) ≤ (t / 2 : ℕ) := by exact_mod_cast hle_half
    have h2 : ((t / 2 : ℕ) : ℝ) ≤ (t : ℝ) / 2 := by
      have : (2 : ℝ) * ((t / 2 : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.mul_div_le t 2
      linarith
    linarith
  refine (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub).trans ?_
  have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul p score hscore hmean (δ := 1 / 4)
    (by norm_num)
  refine hch.trans (Real.exp_le_exp.2 ?_)
  linarith

theorem exp_neg_481_le : Real.exp (-(481 : ℝ) / 48) ≤ 1 / 1000 := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow10 : (1024 : ℝ) ≤ (Real.exp 1) ^ 10 := by
    calc (1024 : ℝ) = 2 ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) hexp1 10
  have h10 : (Real.exp 1) ^ 10 ≤ Real.exp 10 := by
    rw [← Real.exp_nat_mul]; norm_num
  have he10 : Real.exp (-10) ≤ 1 / 1024 := by
    calc Real.exp (-10) = (Real.exp 10)⁻¹ := Real.exp_neg 10
      _ ≤ ((Real.exp 1) ^ 10)⁻¹ := inv_anti₀ (by positivity) h10
      _ ≤ 1024⁻¹ := inv_anti₀ (by norm_num) hpow10
      _ = 1 / 1024 := by norm_num
  exact (Real.exp_le_exp.2 (by norm_num)).trans (he10.trans (by norm_num))

/-! ### Splitting `bscNoisePMF` on a free coordinate and tape simulation -/

private def flipBit {n : ℕ} (j : Fin n) (z : BitString n) : BitString n :=
  Function.update z j (!(z j))

private lemma flipBit_involutive {n : ℕ} (j : Fin n) : Function.Involutive (flipBit j) := by
  intro z
  funext i
  by_cases hi : i = j
  · subst hi; simp [flipBit]
  · simp [flipBit, hi]

private lemma bscNoisePMF_flipBit_ratio {n : ℕ} (p : I) (j : Fin n) (z : BitString n)
    (hz : z j = true) :
    (1 - (p : ℝ)) * ((bscNoisePMF n p) z).toReal =
      (p : ℝ) * ((bscNoisePMF n p) (flipBit j z)).toReal := by
  rw [bscNoisePMF_eq, Cslib.BitString.bscNoise_eq_pi, Cslib.Probability.PMF.pi_apply,
    Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod]
  rw [← Finset.mul_prod_erase univ (fun i => ((PMF.coin p) (z i)).toReal) (Finset.mem_univ j),
    ← Finset.mul_prod_erase univ (fun i => ((PMF.coin p) (flipBit j z i)).toReal)
      (Finset.mem_univ j)]
  have hprod : ∏ i ∈ univ.erase j, ((PMF.coin p) (z i)).toReal =
      ∏ i ∈ univ.erase j, ((PMF.coin p) (flipBit j z i)).toReal := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hi).1
    simp [flipBit, hij]
  rw [hprod, Cslib.Probability.PMF.coin_apply_toReal, Cslib.Probability.PMF.coin_apply_toReal]
  have hfz : flipBit j z j = false := by simp [flipBit, hz]
  simp [hz, hfz]
  ring

private lemma bscNoisePMF_sum_flipBit {n : ℕ} (p : I) (j : Fin n) (ρ : PartialAssignment (Fin n))
    (hρ : ρ j = none) (f : BitString n → ℝ) (hf : ∀ z, f (flipBit j z) = f z) :
    (1 - (p : ℝ)) * ∑ z : BitString n,
        (if ρ.Agrees z ∧ z j = true then ((bscNoisePMF n p) z).toReal * f z else 0) =
      (p : ℝ) * ∑ z : BitString n,
        (if ρ.Agrees z ∧ z j = false then ((bscNoisePMF n p) z).toReal * f z else 0) := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_bijective (flipBit j) (flipBit_involutive j).bijective
    (fun _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) ?_
  intro z _
  by_cases hz : z j = true
  · by_cases hagr : ρ.Agrees z
    · have hfz : flipBit j z j = false := by simp [flipBit, hz]
      have hagr' : ρ.Agrees (flipBit j z) := fun i b hi => by
        by_cases hij : i = j
        · subst hij; rw [hρ] at hi; simp at hi
        · simpa [flipBit, hij] using hagr i b hi
      simp only [hagr, hz, and_self, ↓reduceIte, hagr', hfz, hf z]
      have hrat := bscNoisePMF_flipBit_ratio p j z hz
      linarith [show (1 - (p : ℝ)) * (((bscNoisePMF n p) z).toReal * f z) =
          ((1 - (p : ℝ)) * ((bscNoisePMF n p) z).toReal) * f z by ring,
        show (p : ℝ) * (((bscNoisePMF n p) (flipBit j z)).toReal * f z) =
          ((p : ℝ) * ((bscNoisePMF n p) (flipBit j z)).toReal) * f z by ring,
        congrArg (· * f z) hrat]
    · have hagr' : ¬ρ.Agrees (flipBit j z) := fun h => hagr fun i b hi => by
        by_cases hij : i = j
        · subst hij; rw [hρ] at hi; simp at hi
        · simpa [flipBit, hij] using h i b hi
      simp [hagr, hagr']
  · have hz0 : z j = false := Bool.eq_false_iff.2 hz
    have hfz : flipBit j z j = true := by simp [flipBit, hz0]
    simp [hz, hfz]

private lemma bscNoisePMF_agrees_update_num {n : ℕ} (p : I) (j : Fin n)
    (ρ : PartialAssignment (Fin n)) (hρ : ρ j = none) :
    ((bscNoisePMF n p).toOuterMeasure
        {z | PartialAssignment.Agrees (Function.update ρ j (some true)) z}).toReal =
      (p : ℝ) * ((bscNoisePMF n p).toOuterMeasure {z | ρ.Agrees z}).toReal ∧
    ((bscNoisePMF n p).toOuterMeasure
        {z | PartialAssignment.Agrees (Function.update ρ j (some false)) z}).toReal =
      (1 - (p : ℝ)) * ((bscNoisePMF n p).toOuterMeasure {z | ρ.Agrees z}).toReal := by
  have heq_set (b : Bool) :
      {z : BitString n | PartialAssignment.Agrees (Function.update ρ j (some b)) z} =
        {z | ρ.Agrees z ∧ z j = b} := by
    ext z
    constructor
    · intro h
      refine ⟨fun i c hi => ?_, h j b (by simp)⟩
      by_cases hij : i = j
      · subst hij; rw [hρ] at hi; simp at hi
      · exact h i c (by simpa [hij] using hi)
    · rintro ⟨h1, h2⟩ i c hi
      by_cases hij : i = j
      · subst hij; simp only [Function.update_self, Option.some.injEq] at hi; exact hi ▸ h2
      · exact h1 i c (by simpa [hij] using hi)
  rw [heq_set true, heq_set false]
  simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  have hsum_add : (∑ z : BitString n, if z ∈ {z | ρ.Agrees z ∧ z j = true}
        then ((bscNoisePMF n p) z).toReal else 0) +
      (∑ z : BitString n, if z ∈ {z | ρ.Agrees z ∧ z j = false}
        then ((bscNoisePMF n p) z).toReal else 0) =
      ∑ z : BitString n, if z ∈ {z | ρ.Agrees z} then ((bscNoisePMF n p) z).toReal else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Set.mem_ofPred_eq]
    rcases Bool.dichotomy (z j) with hzj | hzj <;>
      by_cases hagr : ρ.Agrees z <;> simp [hagr, hzj]
  have hrel := bscNoisePMF_sum_flipBit p j ρ hρ (fun _ => 1) (fun _ => rfl)
  have hrel' : (1 - (p : ℝ)) * (∑ z : BitString n, if z ∈ {z | ρ.Agrees z ∧ z j = true}
        then ((bscNoisePMF n p) z).toReal else 0) =
      (p : ℝ) * (∑ z : BitString n, if z ∈ {z | ρ.Agrees z ∧ z j = false}
        then ((bscNoisePMF n p) z).toReal else 0) := by
    convert hrel using 2
    · refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : ρ.Agrees z ∧ z j = true <;> simp [h]
    · refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : ρ.Agrees z ∧ z j = false <;> simp [h]
  set St := ∑ z : BitString n,
    if z ∈ {z | ρ.Agrees z ∧ z j = true} then ((bscNoisePMF n p) z).toReal else 0
  set Sf := ∑ z : BitString n,
    if z ∈ {z | ρ.Agrees z ∧ z j = false} then ((bscNoisePMF n p) z).toReal else 0
  set S0 := ∑ z : BitString n,
    if z ∈ {z | ρ.Agrees z} then ((bscNoisePMF n p) z).toReal else 0
  have hSt : St = (p : ℝ) * S0 := by
    calc St = (1 - (p : ℝ)) * St + (p : ℝ) * St := by ring
      _ = (p : ℝ) * Sf + (p : ℝ) * St := by rw [hrel']
      _ = (p : ℝ) * (St + Sf) := by ring
      _ = (p : ℝ) * S0 := by rw [hsum_add]
  have hSf : Sf = (1 - (p : ℝ)) * S0 := by linarith
  exact ⟨by convert hSt, by convert hSf⟩

private lemma bscNoisePMF_agrees_update_condProb {n : ℕ} {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (j : Fin n) (ρ : PartialAssignment (Fin n)) (hρ : ρ j = none)
    (A : Set (BitString n)) :
    assignCondProb p ρ A =
      (p : ℝ) * assignCondProb p (Function.update ρ j (some true)) A +
        (1 - (p : ℝ)) * assignCondProb p (Function.update ρ j (some false)) A := by
  have ⟨ht, hf⟩ := bscNoisePMF_agrees_update_num p j ρ hρ
  have hS_pos : 0 < ((bscNoisePMF n p).toOuterMeasure {z | ρ.Agrees z}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff]
    refine ⟨ρ.fill fun _ => false, PartialAssignment.agrees_fill ρ _, ?_⟩
    rw [PMF.mem_support_iff]
    intro h0
    have hpos : 0 < ((bscNoisePMF n p) (ρ.fill fun _ => false)).toReal := by
      rw [bscNoisePMF_eq, Cslib.BitString.bscNoise_eq_pi, Cslib.Probability.PMF.pi_apply,
        ENNReal.toReal_prod]
      refine Finset.prod_pos fun i _ => ?_
      rw [Cslib.Probability.PMF.coin_apply_toReal]
      cases (ρ.fill fun _ => false) i
      · simp only [Bool.false_eq_true, ↓reduceIte, sub_pos]; exact hp1
      · simp only [↓reduceIte]; exact hp0
    rw [h0, ENNReal.toReal_zero] at hpos
    exact lt_irrefl 0 hpos
  have heq_set (b : Bool) :
      {z : BitString n | PartialAssignment.Agrees (Function.update ρ j (some b)) z ∧ z ∈ A} =
        {z | (ρ.Agrees z ∧ z ∈ A) ∧ z j = b} := by
    ext z
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨⟨fun i c hi => ?_, h2⟩, h1 j b (by simp)⟩
      by_cases hij : i = j
      · subst hij; rw [hρ] at hi; simp at hi
      · exact h1 i c (by simpa [hij] using hi)
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun i c hi => ?_, h2⟩
      by_cases hij : i = j
      · subst hij; simp only [Function.update_self, Option.some.injEq] at hi; exact hi ▸ h3
      · exact h1 i c (by simpa [hij] using hi)
  have hnum_split : ((bscNoisePMF n p).toOuterMeasure
        {z | PartialAssignment.Agrees (Function.update ρ j (some true)) z ∧ z ∈ A}).toReal +
      ((bscNoisePMF n p).toOuterMeasure
        {z | PartialAssignment.Agrees (Function.update ρ j (some false)) z ∧ z ∈ A}).toReal =
      ((bscNoisePMF n p).toOuterMeasure {z | ρ.Agrees z ∧ z ∈ A}).toReal := by
    rw [heq_set true, heq_set false]
    simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases h : ρ.Agrees z ∧ z ∈ A <;> cases hzj : z j <;> simp [h, hzj]
  rw [assignCondProb_def, assignCondProb_def, assignCondProb_def, ht, hf]
  have hp0ne : (p : ℝ) ≠ 0 := hp0.ne'
  have hp1ne : (1 - (p : ℝ)) ≠ 0 := sub_ne_zero.mpr hp1.ne'
  have hSne : ((bscNoisePMF n p).toOuterMeasure {z | ρ.Agrees z}).toReal ≠ 0 := hS_pos.ne'
  rw [← hnum_split]
  field_simp

private lemma bscNoisePMF_split_independent {q' : ℕ} {p : I} (_hp0 : 0 < (p : ℝ))
    (_hp1 : (p : ℝ) < 1) (s₀ : Fin q') (Q : BitString q' → Bool)
    (_hQ : ∀ x, Q (flipBit s₀ x) = Q x) :
    ((bscNoisePMF q' p).toOuterMeasure {x | Q x = true}).toReal =
      ((bscNoisePMF q' p).toOuterMeasure {x | Q x = true ∧ x s₀ = true}).toReal +
      ((bscNoisePMF q' p).toOuterMeasure {x | Q x = true ∧ x s₀ = false}).toReal := by
  simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : Q x = true <;> cases hs : x s₀ <;> simp [hx, hs]

private lemma bscNoisePMF_eval_update_split {q' : ℕ} {p : I} (hp0 : 0 < (p : ℝ))
    (hp1 : (p : ℝ) < 1) (s₀ : Fin q') (Pt Pf : BitString q' → Bool)
    (hPt : ∀ x, Pt (flipBit s₀ x) = Pt x) (hPf : ∀ x, Pf (flipBit s₀ x) = Pf x) :
    ((bscNoisePMF q' p).toOuterMeasure
        {x | (if x s₀ then Pt x else Pf x) = true}).toReal =
      (p : ℝ) * ((bscNoisePMF q' p).toOuterMeasure {x | Pt x = true}).toReal +
        (1 - (p : ℝ)) * ((bscNoisePMF q' p).toOuterMeasure {x | Pf x = true}).toReal := by
  have hsplit (f : BitString q' → Bool) (hf : ∀ x, f (flipBit s₀ x) = f x) :
      ((bscNoisePMF q' p).toOuterMeasure {x | f x = true ∧ x s₀ = true}).toReal =
        (p : ℝ) * ((bscNoisePMF q' p).toOuterMeasure {x | f x = true}).toReal ∧
      ((bscNoisePMF q' p).toOuterMeasure {x | f x = true ∧ x s₀ = false}).toReal =
        (1 - (p : ℝ)) * ((bscNoisePMF q' p).toOuterMeasure {x | f x = true}).toReal := by
    have hadd : ((bscNoisePMF q' p).toOuterMeasure {x | f x = true ∧ x s₀ = true}).toReal +
        ((bscNoisePMF q' p).toOuterMeasure {x | f x = true ∧ x s₀ = false}).toReal =
        ((bscNoisePMF q' p).toOuterMeasure {x | f x = true}).toReal :=
      (bscNoisePMF_split_independent hp0 hp1 s₀ f hf).symm
    have hrel := bscNoisePMF_sum_flipBit p s₀ PartialAssignment.empty (by simp)
      (fun x => if f x = true then 1 else 0) (fun x => by simp [hf x])
    have hrel' : (1 - (p : ℝ)) * ((bscNoisePMF q' p).toOuterMeasure
          {x | f x = true ∧ x s₀ = true}).toReal =
        (p : ℝ) * ((bscNoisePMF q' p).toOuterMeasure
          {x | f x = true ∧ x s₀ = false}).toReal := by
      simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      convert hrel using 2
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h1 : f x = true <;> by_cases h2 : x s₀ = true <;> simp [h1, h2]
      · refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h1 : f x = true <;> by_cases h2 : x s₀ = false <;> simp [h1, h2]
    have hA : ((bscNoisePMF q' p).toOuterMeasure {x | f x = true ∧ x s₀ = true}).toReal =
        (p : ℝ) * ((bscNoisePMF q' p).toOuterMeasure {x | f x = true}).toReal := by
      calc ((bscNoisePMF q' p).toOuterMeasure {x | f x = true ∧ x s₀ = true}).toReal
          = (1 - (p : ℝ)) *
              ((bscNoisePMF q' p).toOuterMeasure {x | f x = true ∧ x s₀ = true}).toReal +
            (p : ℝ) *
              ((bscNoisePMF q' p).toOuterMeasure {x | f x = true ∧ x s₀ = true}).toReal := by ring
        _ = (p : ℝ) * ((bscNoisePMF q' p).toOuterMeasure {x | f x = true ∧ x s₀ = false}).toReal +
            (p : ℝ) *
              ((bscNoisePMF q' p).toOuterMeasure {x | f x = true ∧ x s₀ = true}).toReal := by
            rw [hrel']
        _ = (p : ℝ) * (((bscNoisePMF q' p).toOuterMeasure {x | f x = true ∧ x s₀ = true}).toReal +
              ((bscNoisePMF q' p).toOuterMeasure {x | f x = true ∧ x s₀ = false}).toReal) := by
            ring
        _ = (p : ℝ) * ((bscNoisePMF q' p).toOuterMeasure {x | f x = true}).toReal := by
            rw [hadd]
    exact ⟨hA, by linarith⟩
  have ⟨ht, _⟩ := hsplit Pt hPt
  have ⟨_, hf⟩ := hsplit Pf hPf
  have hmain : ((bscNoisePMF q' p).toOuterMeasure
        {x | (if x s₀ then Pt x else Pf x) = true}).toReal =
      ((bscNoisePMF q' p).toOuterMeasure {x | Pt x = true ∧ x s₀ = true}).toReal +
        ((bscNoisePMF q' p).toOuterMeasure {x | Pf x = true ∧ x s₀ = false}).toReal := by
    simp only [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases hs : x s₀ <;> by_cases hpt : Pt x = true <;> by_cases hpf : Pf x = true <;>
      simp [hs, hpt, hpf]
  linarith

/-! ### Tape evaluators on partial assignments and word-side evaluation -/

/-- Evaluate `t` on `c + z` conditioned on partial noise `ρ`, consuming fresh bits from `x` at each
unassigned coordinate `ρ j = none`. -/
def evalWithNoiseTape {n q' : ℕ} (c : BitString n) (ρ : PartialAssignment (Fin n)) :
    DecisionTree (Fin n) Bool → BitString q' → ℕ → Bool
  | .leaf b, _, _ => b
  | .node j t₀ t₁, x, step =>
    match ρ j with
    | some v =>
      if c j ^^ v then evalWithNoiseTape c ρ t₁ x step
      else evalWithNoiseTape c ρ t₀ x step
    | none =>
      let zj := if h : step < q' then x ⟨step, h⟩ else false
      if c j ^^ zj then evalWithNoiseTape c (Function.update ρ j (some zj)) t₁ x (step + 1)
      else evalWithNoiseTape c (Function.update ρ j (some zj)) t₀ x (step + 1)

private lemma evalWithNoiseTape_eq_of_agreeFrom {n q' : ℕ} (c : BitString n)
    (ρ : PartialAssignment (Fin n)) (t : DecisionTree (Fin n) Bool) (step : ℕ)
    {x x' : BitString q'} (h : ∀ s : Fin q', step ≤ s.1 → x s = x' s) :
    evalWithNoiseTape c ρ t x step = evalWithNoiseTape c ρ t x' step := by
  induction t generalizing ρ step with
  | leaf b => rfl
  | node j t₀ t₁ ih₀ ih₁ =>
    cases hρ : ρ j with
    | some v =>
      simp only [evalWithNoiseTape, hρ]
      cases c j ^^ v
      · exact ih₀ ρ step h
      · exact ih₁ ρ step h
    | none =>
      simp only [evalWithNoiseTape, hρ]
      set zj : Bool := if hs : step < q' then x ⟨step, hs⟩ else false
      have hstep : zj = if hs : step < q' then x' ⟨step, hs⟩ else false := by
        dsimp [zj]
        by_cases hs : step < q'
        · simp [hs, h ⟨step, hs⟩ le_rfl]
        · simp [hs]
      have h' : ∀ s : Fin q', step + 1 ≤ s.1 → x s = x' s := fun s hs => h s (by omega)
      rw [← hstep]
      cases c j ^^ zj
      · exact ih₀ _ (step + 1) h'
      · exact ih₁ _ (step + 1) h'

theorem prob_evalWithNoiseTape_eq_assignCondProb {n q' : ℕ} {p : I}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (c : BitString n)
    (ρ : PartialAssignment (Fin n)) (t : DecisionTree (Fin n) Bool) (step : ℕ)
    (hle : step + t.depth ≤ q') :
    ((bscNoisePMF q' p).toOuterMeasure
        {x | evalWithNoiseTape c ρ t x step = true}).toReal =
      assignCondProb p ρ {z | t.eval (c + z) = true} := by
  induction t generalizing ρ step with
  | leaf b =>
    cases b
    · have h1 : {x : BitString q' | evalWithNoiseTape c ρ (.leaf false) x step = true} = ∅ := by
        ext x; simp [evalWithNoiseTape]
      have h2 : {z : BitString n |
          ρ.Agrees z ∧ z ∈ {z | (DecisionTree.leaf false).eval (c + z) = true}} = ∅ := by
        ext z; simp
      rw [assignCondProb_def, h1, h2]
      simp
    · have h1 : {x : BitString q' | evalWithNoiseTape c ρ (.leaf true) x step = true} =
          Set.univ := by
        ext x; simp [evalWithNoiseTape]
      have h2 : {z : BitString n |
          ρ.Agrees z ∧ z ∈ {z | (DecisionTree.leaf true).eval (c + z) = true}} =
          {z | ρ.Agrees z} := by
        ext z; simp
      rw [assignCondProb_def, h1, h2, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
      simp only [Set.mem_univ, ↓reduceIte, Cslib.Probability.PMF.sum_toReal]
      have hpos : 0 < ((bscNoisePMF n p).toOuterMeasure {z | ρ.Agrees z}).toReal := by
        rw [Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff]
        refine ⟨ρ.fill fun _ => false, PartialAssignment.agrees_fill ρ _, ?_⟩
        rw [PMF.mem_support_iff]
        intro h0
        have hpos' : 0 < ((bscNoisePMF n p) (ρ.fill fun _ => false)).toReal := by
          rw [bscNoisePMF_eq, Cslib.BitString.bscNoise_eq_pi, Cslib.Probability.PMF.pi_apply,
            ENNReal.toReal_prod]
          refine Finset.prod_pos fun i _ => ?_
          rw [Cslib.Probability.PMF.coin_apply_toReal]
          cases (ρ.fill fun _ => false) i
          · simp only [Bool.false_eq_true, ↓reduceIte, sub_pos]; exact hp1
          · simp only [↓reduceIte]; exact hp0
        rw [h0, ENNReal.toReal_zero] at hpos'
        exact lt_irrefl 0 hpos'
      rw [div_self hpos.ne']
  | node j t₀ t₁ ih₀ ih₁ =>
    have ht₀ : step + t₀.depth ≤ q' := by simp [DecisionTree.depth_node] at hle; omega
    have ht₁ : step + t₁.depth ≤ q' := by simp [DecisionTree.depth_node] at hle; omega
    cases hρ : ρ j with
    | some v =>
      have hev : {z : BitString n | ρ.Agrees z ∧
          z ∈ {z | (DecisionTree.node j t₀ t₁).eval (c + z) = true}} =
          {z | ρ.Agrees z ∧
            z ∈ {z | (if c j ^^ v then t₁ else t₀).eval (c + z) = true}} := by
        ext z
        simp only [Set.mem_ofPred_eq, DecisionTree.eval_node]
        constructor <;> rintro ⟨hz1, hz2⟩
        · have hzj : z j = v := hz1 j v hρ
          refine ⟨hz1, ?_⟩
          change cond (c j ^^ z j) (t₁.eval (c + z)) (t₀.eval (c + z)) = true at hz2
          rw [hzj] at hz2
          cases hcv : c j ^^ v <;> simpa [hcv] using hz2
        · have hzj : z j = v := hz1 j v hρ
          refine ⟨hz1, ?_⟩
          change cond (c j ^^ z j) (t₁.eval (c + z)) (t₀.eval (c + z)) = true
          rw [hzj]
          cases hcv : c j ^^ v <;> simpa [hcv] using hz2
      have hset : {x : BitString q' | evalWithNoiseTape c ρ (.node j t₀ t₁) x step = true} =
          {x | evalWithNoiseTape c ρ (if c j ^^ v then t₁ else t₀) x step = true} := by
        ext x
        simp only [Set.mem_ofPred_eq, evalWithNoiseTape, hρ]
        cases c j ^^ v <;> simp
      rw [hset, assignCondProb_def, hev, ← assignCondProb_def]
      cases hcv : c j ^^ v
      · simpa [hcv] using ih₀ ρ step ht₀
      · simpa [hcv] using ih₁ ρ step ht₁
    | none =>
      have hstep : step < q' := by simp [DecisionTree.depth_node] at hle; omega
      have ht₀' : step + 1 + t₀.depth ≤ q' := by simp [DecisionTree.depth_node] at hle; omega
      have ht₁' : step + 1 + t₁.depth ≤ q' := by simp [DecisionTree.depth_node] at hle; omega
      let s₀ : Fin q' := ⟨step, hstep⟩
      let Pt : BitString q' → Bool := fun x =>
        if c j ^^ true then evalWithNoiseTape c (Function.update ρ j (some true)) t₁ x (step + 1)
        else evalWithNoiseTape c (Function.update ρ j (some true)) t₀ x (step + 1)
      let Pf : BitString q' → Bool := fun x =>
        if c j ^^ false then evalWithNoiseTape c (Function.update ρ j (some false)) t₁ x (step + 1)
        else evalWithNoiseTape c (Function.update ρ j (some false)) t₀ x (step + 1)
      have hPt_inv : ∀ x, Pt (flipBit s₀ x) = Pt x := fun x => by
        dsimp [Pt]
        have hagr : ∀ s : Fin q', step + 1 ≤ s.1 → flipBit s₀ x s = x s := fun s hs => by
          have hne : s ≠ s₀ := fun h => by subst h; simp [s₀] at hs
          simp [flipBit, hne]
        cases c j ^^ true
        · exact evalWithNoiseTape_eq_of_agreeFrom c _ t₀ (step + 1) hagr
        · exact evalWithNoiseTape_eq_of_agreeFrom c _ t₁ (step + 1) hagr
      have hPf_inv : ∀ x, Pf (flipBit s₀ x) = Pf x := fun x => by
        dsimp [Pf]
        have hagr : ∀ s : Fin q', step + 1 ≤ s.1 → flipBit s₀ x s = x s := fun s hs => by
          have hne : s ≠ s₀ := fun h => by subst h; simp [s₀] at hs
          simp [flipBit, hne]
        cases c j ^^ false
        · exact evalWithNoiseTape_eq_of_agreeFrom c _ t₀ (step + 1) hagr
        · exact evalWithNoiseTape_eq_of_agreeFrom c _ t₁ (step + 1) hagr
      have hset_tape : {x : BitString q' | evalWithNoiseTape c ρ (.node j t₀ t₁) x step = true} =
          {x | (if x s₀ then Pt x else Pf x) = true} := by
        ext x
        simp only [Set.mem_ofPred_eq, evalWithNoiseTape, hρ, hstep, ↓reduceDIte]
        cases x s₀ <;> simp [Pt, Pf]
      rw [hset_tape, bscNoisePMF_eval_update_split hp0 hp1 s₀ Pt Pf hPt_inv hPf_inv]
      rw [bscNoisePMF_agrees_update_condProb hp0 hp1 j ρ hρ]
      have hsub_t : assignCondProb p (Function.update ρ j (some true))
          {z | (DecisionTree.node j t₀ t₁).eval (c + z) = true} =
          ((bscNoisePMF q' p).toOuterMeasure {x | Pt x = true}).toReal := by
        have hev : {z : BitString n |
            PartialAssignment.Agrees (Function.update ρ j (some true)) z ∧
              z ∈ {z | (DecisionTree.node j t₀ t₁).eval (c + z) = true}} =
            {z | PartialAssignment.Agrees (Function.update ρ j (some true)) z ∧
              z ∈ {z | (if c j ^^ true then t₁ else t₀).eval (c + z) = true}} := by
          ext z
          simp only [Set.mem_ofPred_eq, DecisionTree.eval_node]
          constructor <;> rintro ⟨hz1, hz2⟩
          · have hzj : z j = true := hz1 j true (by simp)
            refine ⟨hz1, ?_⟩
            change cond (c j ^^ z j) (t₁.eval (c + z)) (t₀.eval (c + z)) = true at hz2
            rw [hzj] at hz2
            cases hcv : c j ^^ true <;> simpa [hcv] using hz2
          · have hzj : z j = true := hz1 j true (by simp)
            refine ⟨hz1, ?_⟩
            change cond (c j ^^ z j) (t₁.eval (c + z)) (t₀.eval (c + z)) = true
            rw [hzj]
            cases hcv : c j ^^ true <;> simpa [hcv] using hz2
        rw [assignCondProb_def, hev, ← assignCondProb_def]
        cases hcv : c j ^^ true
        · simpa [Pt, hcv] using (ih₀ (Function.update ρ j (some true)) (step + 1) ht₀').symm
        · simpa [Pt, hcv] using (ih₁ (Function.update ρ j (some true)) (step + 1) ht₁').symm
      have hsub_f : assignCondProb p (Function.update ρ j (some false))
          {z | (DecisionTree.node j t₀ t₁).eval (c + z) = true} =
          ((bscNoisePMF q' p).toOuterMeasure {x | Pf x = true}).toReal := by
        have hev : {z : BitString n |
            PartialAssignment.Agrees (Function.update ρ j (some false)) z ∧
              z ∈ {z | (DecisionTree.node j t₀ t₁).eval (c + z) = true}} =
            {z | PartialAssignment.Agrees (Function.update ρ j (some false)) z ∧
              z ∈ {z | (if c j ^^ false then t₁ else t₀).eval (c + z) = true}} := by
          ext z
          simp only [Set.mem_ofPred_eq, DecisionTree.eval_node]
          constructor <;> rintro ⟨hz1, hz2⟩
          · have hzj : z j = false := hz1 j false (by simp)
            refine ⟨hz1, ?_⟩
            change cond (c j ^^ z j) (t₁.eval (c + z)) (t₀.eval (c + z)) = true at hz2
            rw [hzj] at hz2
            cases hcv : c j ^^ false <;> simpa [hcv] using hz2
          · have hzj : z j = false := hz1 j false (by simp)
            refine ⟨hz1, ?_⟩
            change cond (c j ^^ z j) (t₁.eval (c + z)) (t₀.eval (c + z)) = true
            rw [hzj]
            cases hcv : c j ^^ false <;> simpa [hcv] using hz2
        rw [assignCondProb_def, hev, ← assignCondProb_def]
        cases hcv : c j ^^ false
        · simpa [Pf, hcv] using (ih₀ (Function.update ρ j (some false)) (step + 1) ht₀').symm
        · simpa [Pf, hcv] using (ih₁ (Function.update ρ j (some false)) (step + 1) ht₁').symm
      rw [hsub_t, hsub_f]

/-- Translate a noise partial assignment `ρ` into the induced codeword partial assignment `wPart`
for `w = c + z`. -/
def wordPart {n : ℕ} (c : BitString n) (ρ : PartialAssignment (Fin n)) :
    PartialAssignment (Fin n) :=
  fun j => (ρ j).map fun v => c j ^^ v

/-- Support of `wordPart c ρ` equals the complement of `ρ.free`. -/
theorem wordPart_support {n : ℕ} (c : BitString n) (ρ : PartialAssignment (Fin n)) :
    (wordPart c ρ).support = ρ.freeᶜ := by
  ext j
  simp [wordPart, PartialAssignment.mem_support, PartialAssignment.mem_free,
    Option.isSome_iff_ne_none]

/-- Direct word-side evaluator using partial oracle assignment `wPart` and fresh tape `x`. -/
def evalPartialWord {n q' : ℕ} (wPart : PartialAssignment (Fin n)) :
    DecisionTree (Fin n) Bool → BitString q' → ℕ → Bool
  | .leaf b, _, _ => b
  | .node j t₀ t₁, x, step =>
    match wPart j with
    | some b =>
      if b then evalPartialWord wPart t₁ x step
      else evalPartialWord wPart t₀ x step
    | none =>
      let b := if h : step < q' then x ⟨step, h⟩ else false
      if b then evalPartialWord (Function.update wPart j (some b)) t₁ x (step + 1)
      else evalPartialWord (Function.update wPart j (some b)) t₀ x (step + 1)

/-- Coordinates queried at `wPart j = none` during `evalPartialWord`. -/
def queriesPartialWord {n q' : ℕ} (wPart : PartialAssignment (Fin n)) :
    DecisionTree (Fin n) Bool → BitString q' → ℕ → Finset (Fin n)
  | .leaf _, _, _ => ∅
  | .node j t₀ t₁, x, step =>
    match wPart j with
    | some b =>
      if b then queriesPartialWord wPart t₁ x step
      else queriesPartialWord wPart t₀ x step
    | none =>
      let b := if h : step < q' then x ⟨step, h⟩ else false
      insert j
        (if b then queriesPartialWord (Function.update wPart j (some b)) t₁ x (step + 1)
         else queriesPartialWord (Function.update wPart j (some b)) t₀ x (step + 1))

theorem card_queriesPartialWord_le {n q' : ℕ} (wPart : PartialAssignment (Fin n))
    (t : DecisionTree (Fin n) Bool) (x : BitString q') (step : ℕ) :
    (queriesPartialWord wPart t x step).card ≤ t.depth := by
  induction t generalizing wPart step with
  | leaf _ => simp [queriesPartialWord]
  | node j t₀ t₁ ih₀ ih₁ =>
    cases hwp : wPart j with
    | some b =>
      simp only [queriesPartialWord, hwp, DecisionTree.depth_node]
      cases b <;> [exact (ih₀ wPart step).trans (by omega); exact (ih₁ wPart step).trans (by omega)]
    | none =>
      simp only [queriesPartialWord, hwp, DecisionTree.depth_node]
      refine (Finset.card_insert_le _ _).trans ?_
      set b : Bool := if hs : step < q' then x ⟨step, hs⟩ else false
      cases b
      · exact Nat.add_le_add_right ((ih₀ _ (step + 1)).trans (le_max_left _ _)) 1
      · exact Nat.add_le_add_right ((ih₁ _ (step + 1)).trans (le_max_right _ _)) 1

theorem evalPartialWord_eq_of_queries {n q' : ℕ}
    (w₁ w₂ : PartialAssignment (Fin n)) (t : DecisionTree (Fin n) Bool) (x : BitString q')
    (step : ℕ) (hfix : ∀ j b, w₁ j = some b → w₂ j = some b)
    (hfree : ∀ j ∈ queriesPartialWord w₁ t x step, w₂ j = w₁ j) :
    evalPartialWord w₂ t x step = evalPartialWord w₁ t x step := by
  induction t generalizing w₁ w₂ step with
  | leaf _ => rfl
  | node j t₀ t₁ ih₀ ih₁ =>
    cases hw₁ : w₁ j with
    | some b =>
      have hw₂ : w₂ j = some b := hfix j b hw₁
      simp only [queriesPartialWord, hw₁] at hfree
      simp only [evalPartialWord, hw₁, hw₂]
      cases b
      · exact ih₀ w₁ w₂ step hfix (by simpa using hfree)
      · exact ih₁ w₁ w₂ step hfix (by simpa using hfree)
    | none =>
      simp only [queriesPartialWord, hw₁] at hfree
      simp only [evalPartialWord, hw₁]
      set b : Bool := if hs : step < q' then x ⟨step, hs⟩ else false
      have hjmem : j ∈ insert j (if b = true
          then queriesPartialWord (Function.update w₁ j (some b)) t₁ x (step + 1)
          else queriesPartialWord (Function.update w₁ j (some b)) t₀ x (step + 1)) :=
        Finset.mem_insert_self j _
      have hw₂ : w₂ j = none := (hfree j hjmem).trans hw₁
      rw [hw₂]
      dsimp only
      have hfix' : ∀ i c, Function.update w₁ j (some b) i = some c →
          Function.update w₂ j (some b) i = some c := fun i c hi => by
        by_cases hij : i = j
        · subst hij; simpa using hi
        · simpa [hij] using hfix i c (by simpa [hij] using hi)
      cases hb : b
      · simpa [hb] using ih₀ (Function.update w₁ j (some b)) (Function.update w₂ j (some b))
          (step + 1) hfix' fun i hi => by
            by_cases hij : i = j
            · subst hij; simp
            · have him : i ∈ insert j (if b = true
                  then queriesPartialWord (Function.update w₁ j (some b)) t₁ x (step + 1)
                  else queriesPartialWord (Function.update w₁ j (some b)) t₀ x (step + 1)) :=
                Finset.mem_insert_of_mem (by simpa [hb] using hi)
              simpa [hij] using hfree i him
      · simpa [hb] using ih₁ (Function.update w₁ j (some b)) (Function.update w₂ j (some b))
          (step + 1) hfix' fun i hi => by
            by_cases hij : i = j
            · subst hij; simp
            · have him : i ∈ insert j (if b = true
                  then queriesPartialWord (Function.update w₁ j (some b)) t₁ x (step + 1)
                  else queriesPartialWord (Function.update w₁ j (some b)) t₀ x (step + 1)) :=
                Finset.mem_insert_of_mem (by simpa [hb] using hi)
              simpa [hij] using hfree i him

private lemma evalPartialWord_eq_of_agreeFrom {n q' : ℕ} (wPart : PartialAssignment (Fin n))
    (t : DecisionTree (Fin n) Bool) (step : ℕ) {x x' : BitString q'}
    (h : ∀ s : Fin q', step ≤ s.1 → x s = x' s) :
    evalPartialWord wPart t x step = evalPartialWord wPart t x' step := by
  induction t generalizing wPart step with
  | leaf _ => rfl
  | node j t₀ t₁ ih₀ ih₁ =>
    cases hwp : wPart j with
    | some b =>
      simp only [evalPartialWord, hwp]
      cases b
      · exact ih₀ wPart step h
      · exact ih₁ wPart step h
    | none =>
      simp only [evalPartialWord, hwp]
      set b : Bool := if hs : step < q' then x ⟨step, hs⟩ else false
      have hstep : b = if hs : step < q' then x' ⟨step, hs⟩ else false := by
        dsimp [b]
        by_cases hs : step < q'
        · simp [hs, h ⟨step, hs⟩ le_rfl]
        · simp [hs]
      have h' : ∀ s : Fin q', step + 1 ≤ s.1 → x s = x' s := fun s hs => h s (by omega)
      rw [← hstep]
      cases b
      · exact ih₀ _ (step + 1) h'
      · exact ih₁ _ (step + 1) h'

theorem prob_evalWithNoiseTape_half_eq_evalPartialWord {n q' : ℕ} (c : BitString n)
    (ρ : PartialAssignment (Fin n)) (t : DecisionTree (Fin n) Bool) (step : ℕ)
    (hle : step + t.depth ≤ q') :
    ((bscNoisePMF q' ⟨1 / 2, by norm_num⟩).toOuterMeasure
        {x | evalWithNoiseTape c ρ t x step = true}).toReal =
      ((bscNoisePMF q' ⟨1 / 2, by norm_num⟩).toOuterMeasure
        {x | evalPartialWord (wordPart c ρ) t x step = true}).toReal := by
  set qHalf : I := ⟨1 / 2, by norm_num⟩
  have hp0 : (0 : ℝ) < (qHalf : ℝ) := by dsimp [qHalf]; norm_num
  have hp1 : (qHalf : ℝ) < 1 := by dsimp [qHalf]; norm_num
  induction t generalizing ρ step with
  | leaf b =>
    cases b <;> simp [evalWithNoiseTape, evalPartialWord]
  | node j t₀ t₁ ih₀ ih₁ =>
    have ht₀ : step + t₀.depth ≤ q' := by simp [DecisionTree.depth_node] at hle; omega
    have ht₁ : step + t₁.depth ≤ q' := by simp [DecisionTree.depth_node] at hle; omega
    cases hρ : ρ j with
    | some v =>
      have hwj : wordPart c ρ j = some (c j ^^ v) := by simp [wordPart, hρ]
      have hL : {x : BitString q' | evalWithNoiseTape c ρ (.node j t₀ t₁) x step = true} =
          {x | evalWithNoiseTape c ρ (if c j ^^ v then t₁ else t₀) x step = true} := by
        ext x; simp only [Set.mem_ofPred_eq, evalWithNoiseTape, hρ]
        cases c j ^^ v <;> simp
      have hR : {x : BitString q' |
            evalPartialWord (wordPart c ρ) (.node j t₀ t₁) x step = true} =
          {x | evalPartialWord (wordPart c ρ) (if c j ^^ v then t₁ else t₀) x step = true} := by
        ext x; simp only [Set.mem_ofPred_eq, evalPartialWord, hwj]
        cases c j ^^ v <;> simp
      rw [hL, hR]
      cases c j ^^ v
      · exact ih₀ ρ step ht₀
      · exact ih₁ ρ step ht₁
    | none =>
      have hstep : step < q' := by simp [DecisionTree.depth_node] at hle; omega
      have ht₀' : step + 1 + t₀.depth ≤ q' := by simp [DecisionTree.depth_node] at hle; omega
      have ht₁' : step + 1 + t₁.depth ≤ q' := by simp [DecisionTree.depth_node] at hle; omega
      have hwj : wordPart c ρ j = none := by simp [wordPart, hρ]
      let s₀ : Fin q' := ⟨step, hstep⟩
      let Lt : BitString q' → Bool := fun x =>
        if c j ^^ true then evalWithNoiseTape c (Function.update ρ j (some true)) t₁ x (step + 1)
        else evalWithNoiseTape c (Function.update ρ j (some true)) t₀ x (step + 1)
      let Lf : BitString q' → Bool := fun x =>
        if c j ^^ false then evalWithNoiseTape c (Function.update ρ j (some false)) t₁ x (step + 1)
        else evalWithNoiseTape c (Function.update ρ j (some false)) t₀ x (step + 1)
      let Rt : BitString q' → Bool := fun x =>
        evalPartialWord (Function.update (wordPart c ρ) j (some true)) t₁ x (step + 1)
      let Rf : BitString q' → Bool := fun x =>
        evalPartialWord (Function.update (wordPart c ρ) j (some false)) t₀ x (step + 1)
      have hLt_inv : ∀ x, Lt (flipBit s₀ x) = Lt x := fun x => by
        dsimp [Lt]
        have hagr : ∀ s : Fin q', step + 1 ≤ s.1 → flipBit s₀ x s = x s := fun s hs => by
          have hne : s ≠ s₀ := fun h => by subst h; simp [s₀] at hs
          simp [flipBit, hne]
        cases c j ^^ true <;> exact evalWithNoiseTape_eq_of_agreeFrom c _ _ (step + 1) hagr
      have hLf_inv : ∀ x, Lf (flipBit s₀ x) = Lf x := fun x => by
        dsimp [Lf]
        have hagr : ∀ s : Fin q', step + 1 ≤ s.1 → flipBit s₀ x s = x s := fun s hs => by
          have hne : s ≠ s₀ := fun h => by subst h; simp [s₀] at hs
          simp [flipBit, hne]
        cases c j ^^ false <;> exact evalWithNoiseTape_eq_of_agreeFrom c _ _ (step + 1) hagr
      have hRt_inv : ∀ x, Rt (flipBit s₀ x) = Rt x := fun x => by
        dsimp [Rt]
        have hagr : ∀ s : Fin q', step + 1 ≤ s.1 → flipBit s₀ x s = x s := fun s hs => by
          have hne : s ≠ s₀ := fun h => by subst h; simp [s₀] at hs
          simp [flipBit, hne]
        exact evalPartialWord_eq_of_agreeFrom _ _ (step + 1) hagr
      have hRf_inv : ∀ x, Rf (flipBit s₀ x) = Rf x := fun x => by
        dsimp [Rf]
        have hagr : ∀ s : Fin q', step + 1 ≤ s.1 → flipBit s₀ x s = x s := fun s hs => by
          have hne : s ≠ s₀ := fun h => by subst h; simp [s₀] at hs
          simp [flipBit, hne]
        exact evalPartialWord_eq_of_agreeFrom _ _ (step + 1) hagr
      have hLset : {x : BitString q' | evalWithNoiseTape c ρ (.node j t₀ t₁) x step = true} =
          {x | (if x s₀ then Lt x else Lf x) = true} := by
        ext x
        simp only [Set.mem_ofPred_eq, evalWithNoiseTape, hρ, hstep, ↓reduceDIte]
        cases x s₀ <;> simp [Lt, Lf]
      have hRset : {x : BitString q' |
            evalPartialWord (wordPart c ρ) (.node j t₀ t₁) x step = true} =
          {x | (if x s₀ then Rt x else Rf x) = true} := by
        ext x
        simp only [Set.mem_ofPred_eq, evalPartialWord, hwj, hstep, ↓reduceDIte]
        cases x s₀ <;> simp [Rt, Rf]
      rw [hLset, hRset, bscNoisePMF_eval_update_split hp0 hp1 s₀ Lt Lf hLt_inv hLf_inv,
        bscNoisePMF_eval_update_split hp0 hp1 s₀ Rt Rf hRt_inv hRf_inv]
      have hupd (b : Bool) : Function.update (wordPart c ρ) j (some (c j ^^ b)) =
          wordPart c (Function.update ρ j (some b)) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [wordPart]
        · simp [wordPart, hij]
      have hPt := ih₁ (Function.update ρ j (some true)) (step + 1) ht₁'
      have hPf := ih₀ (Function.update ρ j (some false)) (step + 1) ht₀'
      have hPt' := ih₁ (Function.update ρ j (some false)) (step + 1) ht₁'
      have hPf' := ih₀ (Function.update ρ j (some true)) (step + 1) ht₀'
      cases hcj : c j
      · have he1 : ((bscNoisePMF q' qHalf).toOuterMeasure {x | Lt x = true}).toReal =
            ((bscNoisePMF q' qHalf).toOuterMeasure {x | Rt x = true}).toReal := by
          simpa [Lt, Rt, hcj, ← hupd true] using hPt
        have he2 : ((bscNoisePMF q' qHalf).toOuterMeasure {x | Lf x = true}).toReal =
            ((bscNoisePMF q' qHalf).toOuterMeasure {x | Rf x = true}).toReal := by
          simpa [Lf, Rf, hcj, ← hupd false] using hPf
        rw [he1, he2]
      · have he1 : ((bscNoisePMF q' qHalf).toOuterMeasure {x | Lt x = true}).toReal =
            ((bscNoisePMF q' qHalf).toOuterMeasure {x | Rf x = true}).toReal := by
          have heq := hPf'
          rw [← hupd true] at heq
          simpa [Lt, Rf, hcj] using heq
        have he2 : ((bscNoisePMF q' qHalf).toOuterMeasure {x | Lf x = true}).toReal =
            ((bscNoisePMF q' qHalf).toOuterMeasure {x | Rt x = true}).toReal := by
          have heq := hPt'
          rw [← hupd false] at heq
          simpa [Lf, Rt, hcj] using heq
        rw [he1, he2]
        ring

/-! ### Heavy-hitter trench-warfare decomposition on partial words -/

/-- Combine a shared partial assignment `σStar` with a disjoint private partial assignment
`σPriv`. -/
def combinePartial {n : ℕ} (σStar σPriv : PartialAssignment (Fin n)) :
    PartialAssignment (Fin n) :=
  fun j => match σStar j with | some b => some b | none => σPriv j

theorem combinePartial_eq_self_of_fixed {n : ℕ} {σStar σPriv : PartialAssignment (Fin n)}
    {j : Fin n} {b : Bool} (h : σStar j = some b) :
    combinePartial σStar σPriv j = some b := by
  simp [combinePartial, h]

/-- Combining `PartialAssignment.empty` on the left with `σPriv` yields `σPriv`. -/
@[simp] theorem combinePartial_empty_left {n : ℕ} (σPriv : PartialAssignment (Fin n)) :
    combinePartial PartialAssignment.empty σPriv = σPriv := by
  funext j
  simp [combinePartial]

/-- If `σPriv j = none`, then `combinePartial σStar σPriv j = σStar j`. -/
theorem combinePartial_eq_self_of_none {n : ℕ} {σStar σPriv : PartialAssignment (Fin n)}
    {j : Fin n} (h : σPriv j = none) :
    combinePartial σStar σPriv j = σStar j := by
  cases hs : σStar j <;> simp [combinePartial, hs, h]

theorem trench_warfare_aux {k n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∀ (r : ℕ) (M : Finset (BitString k)), M.Nonempty →
      ∀ (σStar : PartialAssignment (Fin n)) (σ₀ : BitString k → PartialAssignment (Fin n)),
      (∀ m ∈ M, ∀ j, σStar j ≠ none → σ₀ m j = none) →
      (∀ m ∈ M, (σ₀ m).support.card ≤ r) →
      ∃ (M' : Finset (BitString k)) (σStar' : PartialAssignment (Fin n))
        (σ' : BitString k → PartialAssignment (Fin n)),
        M' ⊆ M ∧ M'.Nonempty ∧
          α ^ r * M.card ≤ M'.card ∧
          (∀ m ∈ M', combinePartial σStar' (σ' m) = combinePartial σStar (σ₀ m)) ∧
          (∀ m ∈ M', ∀ j, σStar' j ≠ none → σ' m j = none) ∧
          (∀ j : Fin n, ((M'.filter fun m => (σ' m j).isSome).card : ℝ) <
            2 * α * M'.card)
  | 0, M, hM, σStar, σ₀, hdisj, hcard => by
    refine ⟨M, σStar, σ₀, Finset.Subset.rfl, hM, by simp, fun _ _ => rfl, hdisj, fun j => ?_⟩
    have hfilt : (M.filter fun m => (σ₀ m j).isSome) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro m hm
      have hzero : (σ₀ m).support.card = 0 := Nat.le_zero.1 (hcard m hm)
      have hsempty : (σ₀ m).support = ∅ := Finset.card_eq_zero.1 hzero
      have hnj : j ∉ (σ₀ m).support := by rw [hsempty]; exact Finset.notMem_empty j
      simpa using hnj
    rw [hfilt, Finset.card_empty, Nat.cast_zero]
    have hMpos : (0 : ℝ) < M.card := Nat.cast_pos.mpr (Finset.card_pos.2 hM)
    positivity
  | r + 1, M, hM, σStar, σ₀, hdisj, hcard => by
    classical
    by_cases hheavy : ∃ (j : Fin n) (c : Bool),
        α * M.card ≤ ((M.filter fun m => σ₀ m j = some c).card : ℝ)
    · obtain ⟨j, c, hc⟩ := hheavy
      let M₁ := M.filter fun m => σ₀ m j = some c
      have hMpos : (0 : ℝ) < M.card := Nat.cast_pos.mpr (Finset.card_pos.2 hM)
      have hM₁pos : (0 : ℝ) < M₁.card := lt_of_lt_of_le (by positivity) hc
      have hM₁ : M₁.Nonempty := Finset.card_pos.1 (by exact_mod_cast hM₁pos)
      have hm₀_mem : hM₁.choose ∈ M₁ := hM₁.choose_spec
      have hj_free : σStar j = none := by
        by_contra hne
        have h0 := hdisj hM₁.choose (Finset.filter_subset _ _ hm₀_mem) j hne
        have h1 : σ₀ hM₁.choose j = some c := (Finset.mem_filter.1 hm₀_mem).2
        simp [h0] at h1
      let σStar₁ : PartialAssignment (Fin n) := Function.update σStar j (some c)
      let σ₁ : BitString k → PartialAssignment (Fin n) := fun m => Function.update (σ₀ m) j none
      have hdisj₁ : ∀ m ∈ M₁, ∀ i, σStar₁ i ≠ none → σ₁ m i = none := fun m hm i hi => by
        by_cases hij : i = j
        · subst hij; simp [σ₁]
        · have hi' : σStar i ≠ none := by simpa [σStar₁, hij] using hi
          simpa [σ₁, hij] using hdisj m (Finset.filter_subset _ _ hm) i hi'
      have hcard₁ : ∀ m ∈ M₁, (σ₁ m).support.card ≤ r := fun m hm => by
        have hm' := Finset.mem_filter.1 hm
        have hjm : j ∈ (σ₀ m).support := by simp [hm'.2]
        have hsub : (σ₁ m).support = (σ₀ m).support.erase j := by
          ext i
          by_cases hij : i = j
          · subst hij; simp [σ₁]
          · simp [σ₁, hij]
        rw [hsub, Finset.card_erase_of_mem hjm]
        have hle := hcard m hm'.1
        omega
      obtain ⟨M', σStar', σ', hsub', hM', hsz', hcomb', hdisj', hlight'⟩ :=
        trench_warfare_aux hα0 hα1 r M₁ hM₁ σStar₁ σ₁ hdisj₁ hcard₁
      refine ⟨M', σStar', σ', hsub'.trans (Finset.filter_subset _ _), hM', ?_, ?_, hdisj',
        hlight'⟩
      · calc α ^ (r + 1) * M.card = α ^ r * (α * M.card) := by ring
          _ ≤ α ^ r * M₁.card := by gcongr
          _ ≤ M'.card := hsz'
      · intro m hm'
        rw [hcomb' m hm']
        funext i
        by_cases hij : i = j
        · subst hij
          have hm₁ : m ∈ M₁ := hsub' hm'
          have hcm : σ₀ m i = some c := (Finset.mem_filter.1 hm₁).2
          simp [combinePartial, σStar₁, hj_free, hcm]
        · simp [combinePartial, σStar₁, σ₁, hij]
    · push Not at hheavy
      refine ⟨M, σStar, σ₀, Finset.Subset.rfl, hM, ?_, fun _ _ => rfl, hdisj, fun j => ?_⟩
      · have hpow : α ^ (r + 1) ≤ 1 := pow_le_one₀ hα0.le hα1
        nlinarith [show (0 : ℝ) ≤ M.card from Nat.cast_nonneg _]
      · have hsub : (M.filter fun m => (σ₀ m j).isSome) ⊆
            (M.filter fun m => σ₀ m j = some false) ∪
              (M.filter fun m => σ₀ m j = some true) := by
          intro m hm
          simp only [Finset.mem_union, Finset.mem_filter] at hm ⊢
          rcases hm with ⟨hmM, hsom⟩
          cases hmval : σ₀ m j with
          | none => simp [hmval] at hsom
          | some b => cases b <;> [left; right] <;> exact ⟨hmM, rfl⟩
        have hle : ((M.filter fun m => (σ₀ m j).isSome).card : ℝ) ≤
            ((M.filter fun m => σ₀ m j = some false).card : ℝ) +
              ((M.filter fun m => σ₀ m j = some true).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        linarith [hheavy j false, hheavy j true]

/-! ### Exponent and numeric bounds for `ν = 1 / 1000` -/

theorem log_le_inv_mul_rpow {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Real.log x ≤ x ^ a / a := by
  have h1 : Real.log (x ^ a) ≤ x ^ a - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx a)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ ha]
  linarith

end Papers.lipics_itcs_2021_33
