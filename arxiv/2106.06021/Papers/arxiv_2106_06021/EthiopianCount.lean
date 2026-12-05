/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Coopman, Zachary Hamaker,
   "Involutions under Bruhat order and labeled Motzkin paths", arXiv:2106.06021v1,
   https://arxiv.org/abs/2106.06021v1, DOI: https://doi.org/10.1016/j.ejc.2022.103513. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06021.EthiopianGame

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Billera–Levine–Mészáros Bijection, Fairness, and Enumeration

This module formalizes the remaining results of Section 4.2 (`\Ifpf_{2n} and the Ethiopian dinner
game`) of Coopman–Hamaker, *Involutions under Bruhat order and labeled Motzkin paths*
(`arXiv:2106.06021v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_06021.deltaAStep`, `Papers.arxiv_2106_06021.deltaAPath`,
  `Papers.arxiv_2106_06021.labeledDeltaA`, `Papers.arxiv_2106_06021.deltaBStep`,
  `Papers.arxiv_2106_06021.deltaBPath`, `Papers.arxiv_2106_06021.labeledDeltaB`,
  `Papers.arxiv_2106_06021.hatDeltaBStep`, `Papers.arxiv_2106_06021.hatDeltaBLabel`,
  `Papers.arxiv_2106_06021.IsValidHatDeltaB`,
  `Papers.arxiv_2106_06021.toLabeledDyckPathHatB`: repaired Billera–Levine–Mészáros paths.
* `Papers.arxiv_2106_06021.HatDeltaBEqLabeledDeltaA`, `Papers.arxiv_2106_06021.prop_ethiopian`,
  `Papers.arxiv_2106_06021.labeledDeltaA_eq_hatB_of_isPerfectMatching`: Proposition
  `p:ethiopian` characterizing fixed-point-free involutions via right-inversion uniqueness.
* `Papers.arxiv_2106_06021.IsFair`, `Papers.arxiv_2106_06021.FairDeviationCount`,
  `Papers.arxiv_2106_06021.isFair_iff_seq_eq`,
  `Papers.arxiv_2106_06021.isFair_iff_alice_lt_bob`,
  `Papers.arxiv_2106_06021.prop_ethiopian_order`, `Papers.arxiv_2106_06021.dyckMatch`,
  `Papers.arxiv_2106_06021.fairPermEquivPairLabeledDyck`,
  `Papers.arxiv_2106_06021.card_fairPerm_eq`: fairness characterizations, Proposition
  `p:ethiopian_order`, explicit pair bijection, and Corollary `c:ethiopian_count`.
* `Papers.arxiv_2106_06021.tau_example`, `Papers.arxiv_2106_06021.literal_823_not_dyck`,
  `Papers.arxiv_2106_06021.literal_828_oob`,
  `Papers.arxiv_2106_06021.literal_835_refutes_prop_ethiopian`,
  `Papers.arxiv_2106_06021.literal_917_false_claim`: Section 4.2 example and errata witnesses.

## Source correspondence

* `arXiv1.tex:818-975` (`\label{p:ethiopian}`, `\label{p:ethiopian_order}`,
  `\label{c:ethiopian_count}`).

## Formalization notes

* `arXiv1.tex:823` writes `w(\pi_i) = A` instead of `w(\pi_i⁻¹) = A` (`literal_823_not_dyck`).
* `arXiv1.tex:828` writes `w(j + 1) = B` instead of `w(j - 1) = B` (`literal_828_oob`).
* `arXiv1.tex:835` writes `k < i` and `\pi_k⁻¹ > \pi_i⁻¹` (`literal_835_refutes_prop_ethiopian`).
* `arXiv1.tex:856` prints label `3` instead of `4` at step `7` of `τ` (`tau_example`).
* `arXiv1.tex:917` claims `\pi(b_i) < \pi(b_j)` for `i < j` (`literal_917_false_claim`).
-/

public section

namespace Papers.arxiv_2106_06021

open Combinatorics

/-! ### Dyck path construction, up-step positions, and height formulas -/

private lemma card_filter_fin_succ {m : ℕ} (p : Fin (m + 1) → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (if p 0 then 1 else 0) + (Finset.univ.filter fun i : Fin m ↦ p i.succ).card := by
  rw [Fin.univ_succ, Finset.filter_cons]; split_ifs with hp
  · rw [Finset.card_cons, Finset.filter_map, Finset.card_map, add_comm]; rfl
  · rw [Finset.filter_map, Finset.card_map, zero_add]; rfl

private lemma card_prefix_succ {m : ℕ} (steps : Fin (m + 1) → MotzkinStep)
    (k : ℕ) (c : MotzkinStep) :
    (Finset.univ.filter fun i : Fin (m + 1) ↦ i.val < k + 1 ∧ steps i = c).card =
      (if steps 0 = c then 1 else 0) +
        (Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ steps i.succ = c).card := by
  rw [card_filter_fin_succ]; simp

private def dyckPathOfStepsAux : ∀ (m j l : ℕ) (steps : Fin m → MotzkinStep),
    (∀ i, steps i ≠ .level) →
    (∀ k ≤ m, (Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ steps i = .down).card ≤
      j + (Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ steps i = .up).card) →
    (j : ℤ) + (Finset.univ.filter fun i : Fin m ↦ steps i = .up).card -
      (Finset.univ.filter fun i : Fin m ↦ steps i = .down).card = l →
    { ω : DyckPath m j l // ω.1.step = steps }
  | 0, j, l, steps, _, _, hend => by
    have h0 : ∀ c, (Finset.univ.filter fun i : Fin 0 ↦ steps i = c).card = 0 := fun _ ↦
      Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ↦ i.elim0)
    have hjl : j = l := by rw [h0, h0] at hend; omega
    subst hjl; exact ⟨⟨MotzkinPath.nil j, MotzkinPath.isDyck_nil j⟩, funext fun i ↦ i.elim0⟩
  | m + 1, j, l, steps, hne, hbal, hend => by
    have hsum_up := card_filter_fin_succ (fun i : Fin (m + 1) ↦ steps i = .up)
    have hsum_dn := card_filter_fin_succ (fun i : Fin (m + 1) ↦ steps i = .down)
    cases h0 : steps 0 with
    | level => exact absurd h0 (hne 0)
    | up =>
      have hbal' : ∀ k ≤ m,
          (Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ steps i.succ = .down).card ≤
            j + 1 + (Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ steps i.succ = .up).card :=
        fun k hk ↦ by
          have hb := hbal (k + 1) (Nat.succ_le_succ hk)
          rw [card_prefix_succ steps k .up, card_prefix_succ steps k .down, h0] at hb
          simp only [↓reduceIte, reduceCtorEq] at hb; omega
      have hend' : ((j + 1 : ℕ) : ℤ) +
          (Finset.univ.filter fun i : Fin m ↦ steps i.succ = .up).card -
          (Finset.univ.filter fun i : Fin m ↦ steps i.succ = .down).card = l := by
        rw [hsum_up, hsum_dn, h0] at hend; simp at hend; omega
      obtain ⟨⟨tail, htd⟩, htstep⟩ := dyckPathOfStepsAux m (j + 1) l (fun i ↦ steps i.succ)
        (fun i ↦ hne i.succ) hbal' hend'
      refine ⟨⟨MotzkinPath.cons .up (MotzkinStep.nextHeight?_up j) tail,
        (MotzkinPath.isDyck_cons .up _ tail).mpr ⟨by decide, htd⟩⟩, funext fun i ↦ ?_⟩
      exact Fin.cases (by simp [h0]) (fun i' ↦ by simp [htstep]) i
    | down =>
      have hb1 := hbal 1 (Nat.succ_le_succ (Nat.zero_le m))
      have hup0 : (Finset.univ.filter fun i : Fin (m + 1) ↦ i.val < 1 ∧ steps i = .up).card =
          0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun i _ ⟨hi1, hiup⟩ ↦ by
        have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        rw [hi0, h0] at hiup; cases hiup)
      have hdn0 : 1 ≤ (Finset.univ.filter fun i : Fin (m + 1) ↦
          i.val < 1 ∧ steps i = .down).card :=
        Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, h0⟩⟩
      rw [hup0] at hb1
      cases j with
      | zero => omega
      | succ j' =>
        have hbal' : ∀ k ≤ m,
            (Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ steps i.succ = .down).card ≤
              j' + (Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ steps i.succ = .up).card :=
          fun k hk ↦ by
            have hb := hbal (k + 1) (Nat.succ_le_succ hk)
            rw [card_prefix_succ steps k .up, card_prefix_succ steps k .down, h0] at hb
            simp only [↓reduceIte, reduceCtorEq] at hb; omega
        have hend' : (j' : ℤ) + (Finset.univ.filter fun i : Fin m ↦ steps i.succ = .up).card -
            (Finset.univ.filter fun i : Fin m ↦ steps i.succ = .down).card = l := by
          rw [hsum_up, hsum_dn, h0] at hend; simp at hend; omega
        obtain ⟨⟨tail, htd⟩, htstep⟩ := dyckPathOfStepsAux m j' l (fun i ↦ steps i.succ)
          (fun i ↦ hne i.succ) hbal' hend'
        refine ⟨⟨MotzkinPath.cons .down (MotzkinStep.nextHeight?_down_succ j') tail,
          (MotzkinPath.isDyck_cons .down _ tail).mpr ⟨by decide, htd⟩⟩, funext fun i ↦ ?_⟩
        exact Fin.cases (by simp [h0]) (fun i' ↦ by simp [htstep]) i

/-- Construct a `DyckPath m 0 0` from any balanced level-free step sequence. -/
def dyckPathOfSteps {m : ℕ} (steps : Fin m → MotzkinStep) (hne : ∀ i, steps i ≠ .level)
    (hbal : ∀ k ≤ m, (Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ steps i = .down).card ≤
      (Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ steps i = .up).card)
    (hend : (Finset.univ.filter fun i : Fin m ↦ steps i = .up).card =
      (Finset.univ.filter fun i : Fin m ↦ steps i = .down).card) : DyckPath m 0 0 :=
  (dyckPathOfStepsAux m 0 0 steps hne (fun k hk ↦ by have := hbal k hk; omega)
    (by simp [hend])).1

@[simp] theorem dyckPathOfSteps_step {m : ℕ} (steps : Fin m → MotzkinStep)
    (hne : ∀ i, steps i ≠ .level)
    (hbal : ∀ k ≤ m, (Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ steps i = .down).card ≤
      (Finset.univ.filter fun i : Fin m ↦ i.val < k ∧ steps i = .up).card)
    (hend : (Finset.univ.filter fun i : Fin m ↦ steps i = .up).card =
      (Finset.univ.filter fun i : Fin m ↦ steps i = .down).card) :
    (dyckPathOfSteps steps hne hbal hend).1.step = steps :=
  (dyckPathOfStepsAux m 0 0 steps hne (fun k hk ↦ by have := hbal k hk; omega)
    (by simp [hend])).2

private lemma dyck_height_eq_sub {m j l : ℕ} (ω : MotzkinPath m j l) (hω : ω.IsDyck)
    (t : Fin (m + 1)) :
    (ω.height t : ℤ) = (j : ℤ) +
      ((Finset.univ.filter fun s : Fin m ↦ s.val < t.val ∧ ω.step s = .up).card : ℤ) -
      ((Finset.univ.filter fun s : Fin m ↦ s.val < t.val ∧ ω.step s = .down).card : ℤ) := by
  induction ω with
  | nil j => fin_cases t; simp
  | @cons m j k l s hs tail ih =>
    have htail := (MotzkinPath.isDyck_cons s hs tail).mp hω |>.2
    have hne := (MotzkinPath.isDyck_cons s hs tail).mp hω |>.1
    refine Fin.cases (by simp) (fun t' ↦ ?_) t
    rw [MotzkinPath.height_cons_succ, ih htail t']; simp_rw [Fin.val_succ]
    rw [card_prefix_succ _ t'.val .up, card_prefix_succ _ t'.val .down,
      MotzkinPath.step_cons_zero]
    have hup : (Finset.univ.filter fun i : Fin m ↦
        i.val < t'.val ∧ (MotzkinPath.cons s hs tail).step i.succ = .up) =
        Finset.univ.filter fun i : Fin m ↦ i.val < t'.val ∧ tail.step i = .up := by
      ext i; rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, MotzkinPath.step_cons_succ]
    have hdn : (Finset.univ.filter fun i : Fin m ↦
        i.val < t'.val ∧ (MotzkinPath.cons s hs tail).step i.succ = .down) =
        Finset.univ.filter fun i : Fin m ↦ i.val < t'.val ∧ tail.step i = .down := by
      ext i; rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, MotzkinPath.step_cons_succ]
    rw [hup, hdn]
    cases s with
    | up => obtain rfl : j + 1 = k := Option.some.inj hs; simp; omega
    | level => exact absurd rfl hne
    | down => cases j with
      | zero => simp at hs
      | succ j' => obtain rfl : j' = k := Option.some.inj hs; simp; omega

private lemma dyck_stepHeight_of_down {m : ℕ} (δ : DyckPath m 0 0) {i : Fin m}
    (hd : δ.1.step i = .down) :
    stepHeight δ.1 i = (Finset.univ.filter fun q : Fin m ↦ q < i ∧ δ.1.step q = .up).card -
      (Finset.univ.filter fun q : Fin m ↦ q < i ∧ δ.1.step q = .down).card := by
  have hh := dyck_height_eq_sub δ.1 δ.2 i.castSucc
  have h1 := (stepHeight_of_down hd).1
  have hup : (Finset.univ.filter fun s : Fin m ↦ s.val < i.castSucc.val ∧ δ.1.step s = .up) =
      Finset.univ.filter fun q : Fin m ↦ q < i ∧ δ.1.step q = .up := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.lt_def]
  have hdn : (Finset.univ.filter fun s : Fin m ↦ s.val < i.castSucc.val ∧ δ.1.step s = .down) =
      Finset.univ.filter fun q : Fin m ↦ q < i ∧ δ.1.step q = .down := by
    ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.lt_def]
  rw [hup, hdn] at hh; simp only [CharP.cast_eq_zero, zero_add] at hh; rw [h1]; omega

private lemma labeledDyckPath_ext {n : ℕ} {p q : LabeledDyckPath n}
    (hstep : p.path.1.step = q.path.1.step)
    (hlab : ∀ i hp hq, (p.label i hp).val = (q.label i hq).val) : p = q := by
  obtain ⟨⟨dp, hdp⟩, lp⟩ := p; obtain ⟨⟨dq, hdq⟩, lq⟩ := q
  obtain rfl : dp = dq := MotzkinPath.step_injective hstep
  congr 1; funext i hi; exact Fin.ext (hlab i hi hi)

private lemma card_lt_fin {m : ℕ} (x : Fin m) :
    (Finset.univ.filter fun v : Fin m ↦ v < x).card = x.val := by
  rw [← Finset.card_range x.val]
  refine Finset.card_bij (fun v _ ↦ v.val) (fun v hv ↦ Finset.mem_range.mpr
    (Finset.mem_filter.mp hv).2) (fun _ _ _ _ h ↦ Fin.ext h) fun a ha ↦
    ⟨⟨a, lt_trans (Finset.mem_range.mp ha) x.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩

/-- The `(r : Fin n)`-th (`0`-indexed) up-step position of a Dyck path `δ` of length `2 * n`. -/
def upStepPos {n : ℕ} (δ : DyckPath (2 * n) 0 0) : Fin n ↪o Fin (2 * n) :=
  (Finset.univ.filter fun t : Fin (2 * n) ↦ δ.1.step t = .up).orderEmbOfFin
    (card_up_down_of_dyck δ).1

theorem step_upStepPos {n : ℕ} (δ : DyckPath (2 * n) 0 0) (r : Fin n) :
    δ.1.step (upStepPos δ r) = .up := by
  have hmem : upStepPos δ r ∈ Finset.univ.filter fun t : Fin (2 * n) ↦ δ.1.step t = .up :=
    Finset.orderEmbOfFin_mem _ _ r
  exact (Finset.mem_filter.mp hmem).2

theorem exists_upStepPos_eq {n : ℕ} (δ : DyckPath (2 * n) 0 0) {s : Fin (2 * n)}
    (hs : δ.1.step s = .up) : ∃ i : Fin n, upStepPos δ i = s := by
  let U := Finset.univ.filter fun t : Fin (2 * n) ↦ δ.1.step t = .up
  have hsU : s ∈ (U : Set (Fin (2 * n))) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩
  rw [← Finset.range_orderEmbOfFin U (card_up_down_of_dyck δ).1] at hsU; exact hsU

/-! ### Repaired paths `(δ^A, λ^A)`, `(δ^B, λ^B)`, and `(δ̂^B, λ^B)` -/

/-- Step `i` of `δ^A(π)` (`arXiv1.tex:823` repaired with `π.symm i`). -/
def deltaAStep {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (i : Fin (2 * n)) : MotzkinStep :=
  if ethiopianAlloc π (π.symm i) = .alice then .down else .up
theorem deltaAStep_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (i : Fin (2 * n)) :
    deltaAStep π i = if ethiopianAlloc π (π.symm i) = .alice then .down else .up := by rfl
@[simp] theorem deltaAStep_eq_down_iff {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (i : Fin (2 * n)) :
    deltaAStep π i = .down ↔ ethiopianAlloc π (π.symm i) = .alice := by
  rw [deltaAStep_def]; split_ifs with h <;> simp [h]
@[simp] theorem deltaAStep_eq_up_iff {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (i : Fin (2 * n)) :
    deltaAStep π i = .up ↔ ethiopianAlloc π (π.symm i) = .bob := by
  rw [deltaAStep_def]; cases h : ethiopianAlloc π (π.symm i) <;> simp
theorem deltaAStep_ne_level {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (i : Fin (2 * n)) :
    deltaAStep π i ≠ .level := by rw [deltaAStep_def]; split_ifs <;> decide

private lemma card_bij_pi {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (P : Fin (2 * n) → Prop) [DecidablePred P] (pl : Player) :
    (Finset.univ.filter fun i : Fin (2 * n) ↦
        P i ∧ ethiopianAlloc π (π.symm i) = pl).card =
      (Finset.univ.filter fun r : Fin n ↦ P (π (match pl with
        | .alice => aliceFirstRevAlicePos π r | .bob => aliceFirstRevBobPos π r))).card := by
  cases pl
  · refine (Finset.card_bij (fun r _ ↦ π (aliceFirstRevAlicePos π r)) ?_
      (fun _ _ _ _ h ↦ (aliceFirstRevAlicePos_strictMono π).injective (π.injective h)) ?_).symm
    · intro r hr; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2, ?_⟩
      rw [Equiv.symm_apply_apply, ethiopianAlloc_eq_alice_iff, mem_range_aliceFirstAlicePos_iff]
      exact ⟨r, rfl⟩
    · intro i hi; obtain ⟨hP, hd⟩ := (Finset.mem_filter.mp hi).2
      rw [ethiopianAlloc_eq_alice_iff, mem_range_aliceFirstAlicePos_iff] at hd
      obtain ⟨r, hr⟩ := hd
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hr, Equiv.apply_symm_apply]⟩,
        by rw [hr, Equiv.apply_symm_apply]⟩
  · refine (Finset.card_bij (fun r _ ↦ π (aliceFirstRevBobPos π r)) ?_
      (fun _ _ _ _ h ↦ aliceFirstRevBobPos_injective π (π.injective h)) ?_).symm
    · intro r hr; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2, ?_⟩
      rw [Equiv.symm_apply_apply, ethiopianAlloc_eq_bob_iff, mem_range_aliceFirstBobPos_iff]
      exact ⟨r, rfl⟩
    · intro i hi; obtain ⟨hP, hd⟩ := (Finset.mem_filter.mp hi).2
      rw [ethiopianAlloc_eq_bob_iff, mem_range_aliceFirstBobPos_iff] at hd
      obtain ⟨r, hr⟩ := hd
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hr, Equiv.apply_symm_apply]⟩,
        by rw [hr, Equiv.apply_symm_apply]⟩

private lemma deltaAStep_prefix_le {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (k : ℕ) :
    (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < k ∧ deltaAStep π i = .down).card ≤
      (Finset.univ.filter fun i : Fin (2 * n) ↦ i.val < k ∧ deltaAStep π i = .up).card := by
  simp_rw [deltaAStep_eq_down_iff, deltaAStep_eq_up_iff]
  rw [card_bij_pi π _ .alice, card_bij_pi π _ .bob]
  exact Finset.card_le_card fun r hr ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_trans (pi_aliceFirstRevBobPos_lt_alice π r) (Finset.mem_filter.mp hr).2⟩

private lemma deltaAStep_eq_card {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    (Finset.univ.filter fun i : Fin (2 * n) ↦ deltaAStep π i = .up).card =
      (Finset.univ.filter fun i : Fin (2 * n) ↦ deltaAStep π i = .down).card := by
  simp_rw [deltaAStep_eq_up_iff, deltaAStep_eq_down_iff]
  have h1 := card_bij_pi π (fun _ ↦ True) .bob; have h2 := card_bij_pi π (fun _ ↦ True) .alice
  simp only [true_and] at h1 h2; rw [h1, h2]

/-- The Dyck path `δ^A(π) : DyckPath (2 * n) 0 0`. -/
def deltaAPath {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) : DyckPath (2 * n) 0 0 :=
  dyckPathOfSteps (deltaAStep π) (deltaAStep_ne_level π)
    (fun k _ ↦ deltaAStep_prefix_le π k) (deltaAStep_eq_card π)
@[simp] theorem deltaAPath_step {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    (deltaAPath π).1.step = deltaAStep π := dyckPathOfSteps_step _ _ _ _

/-- Zero-based label `λ^A(i) - 1` at step `i` (`arXiv1.tex:835` repaired: `k > i` and
`\pi⁻¹_k < \pi⁻¹_i`). -/
def deltaALabel0 {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (i : Fin (2 * n)) : ℕ :=
  (Finset.univ.filter fun k : Fin (2 * n) ↦
    i < k ∧ deltaAStep π k = .down ∧ π.symm k < π.symm i).card
theorem deltaALabel0_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (i : Fin (2 * n)) :
    deltaALabel0 π i = (Finset.univ.filter fun k : Fin (2 * n) ↦
      i < k ∧ deltaAStep π k = .down ∧ π.symm k < π.symm i).card := by rfl

theorem deltaALabel0_lt_stepHeight {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) {i : Fin (2 * n)}
    (hd : deltaAStep π i = .down) : deltaALabel0 π i < stepHeight (deltaAPath π).1 i := by
  have hdn : (deltaAPath π).1.step i = .down := by simpa [deltaAPath_step] using hd
  rw [dyck_stepHeight_of_down (deltaAPath π) hdn]; simp_rw [deltaAPath_step, deltaAStep_eq_up_iff,
    deltaAStep_eq_down_iff]
  rw [card_bij_pi π (· < i) .bob, card_bij_pi π (· < i) .alice]; dsimp only
  have hi_al := (deltaAStep_eq_down_iff π i).mp hd
  rw [ethiopianAlloc_eq_alice_iff, mem_range_aliceFirstAlicePos_iff] at hi_al
  obtain ⟨r, hr⟩ := hi_al
  have hir : i = π (aliceFirstRevAlicePos π r) := by rw [hr, Equiv.apply_symm_apply]
  have hlab : deltaALabel0 π i = (Finset.univ.filter fun s : Fin n ↦
      i < π (aliceFirstRevAlicePos π s) ∧ s < r).card := by
    rw [deltaALabel0_def]
    refine (Finset.card_bij (fun s _ ↦ π (aliceFirstRevAlicePos π s)) ?_
      (fun _ _ _ _ h ↦ (aliceFirstRevAlicePos_strictMono π).injective (π.injective h)) ?_).symm
    · intro s hs; obtain ⟨his, hsr⟩ := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, his, ?_, ?_⟩
      · rw [deltaAStep_eq_down_iff, Equiv.symm_apply_apply, ethiopianAlloc_eq_alice_iff,
          mem_range_aliceFirstAlicePos_iff]; exact ⟨s, rfl⟩
      · rw [Equiv.symm_apply_apply, ← hr]; exact aliceFirstRevAlicePos_strictMono π hsr
    · intro k hk; obtain ⟨_, hkd, hki⟩ := (Finset.mem_filter.mp hk).2
      rw [deltaAStep_eq_down_iff, ethiopianAlloc_eq_alice_iff, mem_range_aliceFirstAlicePos_iff]
        at hkd
      obtain ⟨s, hs⟩ := hkd
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hs, Equiv.apply_symm_apply],
        (aliceFirstRevAlicePos_strictMono π).lt_iff_lt.mp (by rw [hs, hr]; exact hki)⟩,
        by rw [hs, Equiv.apply_symm_apply]⟩
  rw [hlab]
  let S_lt := Finset.univ.filter fun s : Fin n ↦ π (aliceFirstRevAlicePos π s) < i
  let S_gt := Finset.univ.filter fun s : Fin n ↦ i < π (aliceFirstRevAlicePos π s) ∧ s < r
  let T := Finset.univ.filter fun s : Fin n ↦ π (aliceFirstRevBobPos π s) < i
  have hd1 : Disjoint S_lt S_gt := Finset.disjoint_left.mpr fun s h1 h2 ↦
    lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
  have hr1 : r ∉ S_lt ∪ S_gt := fun h ↦ (Finset.mem_union.mp h).elim
    (fun h1 ↦ lt_irrefl i (hir ▸ (Finset.mem_filter.mp h1).2))
    (fun h2 ↦ lt_irrefl r (Finset.mem_filter.mp h2).2.2)
  have hsub : insert r (S_lt ∪ S_gt) ⊆ T := fun s hs ↦ by
    rcases Finset.mem_insert.mp hs with hsr | h12
    · rw [hsr]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hir ▸ pi_aliceFirstRevBobPos_lt_alice π r⟩
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (pi_aliceFirstRevBobPos_lt_alice π s).trans (Finset.mem_filter.mp h1).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((pi_aliceFirstRevBobPos_strictMono π (Finset.mem_filter.mp h2).2.2).trans
            (pi_aliceFirstRevBobPos_lt_alice π r)).trans_eq hir.symm⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hr1, Finset.card_union_of_disjoint hd1] at hle
  dsimp only [S_lt, S_gt, T] at hle; omega

/-- The labeled Dyck path `(δ^A(π), λ^A)` of length `2 * n`. -/
def labeledDeltaA {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) : LabeledDyckPath n where
  path := deltaAPath π
  label i hi := ⟨deltaALabel0 π i,
    deltaALabel0_lt_stepHeight π (by simpa [deltaAPath_step] using hi)⟩

theorem labeledDeltaA_path {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    (labeledDeltaA π).path = deltaAPath π := by rfl

/-- Step `j` of `δ^B(π)` (`arXiv1.tex:828` repaired). -/
def deltaBStep {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (j : Fin (2 * n + 2)) : MotzkinStep :=
  if _ : j.val = 0 then .up else if _ : j.val = 2 * n + 1 then .down
  else if ethiopianAlloc π ⟨j.val - 1, by omega⟩ = .bob then .down else .up
@[simp] theorem deltaBStep_zero {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    deltaBStep π 0 = .up := by simp [deltaBStep]
@[simp] theorem deltaBStep_last {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    deltaBStep π (Fin.last (2 * n + 1)) = .down := by simp [deltaBStep]
theorem deltaBStep_succ_castSucc {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) :
    deltaBStep π p.castSucc.succ = if ethiopianAlloc π p = .bob then .down else .up := by
  simp only [deltaBStep, Fin.val_succ, Fin.val_castSucc, show p.val + 1 ≠ 0 by omega, ↓reduceDIte,
    show p.val + 1 ≠ 2 * n + 1 by omega, Nat.add_sub_cancel, Fin.eta]
theorem deltaBStep_ne_level {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (j : Fin (2 * n + 2)) :
    deltaBStep π j ≠ .level := by rw [deltaBStep]; split_ifs <;> decide

/-- Step `p` of the trimmed path `δ̂^B(π)` (`arXiv1.tex:905`). -/
def hatDeltaBStep {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) : MotzkinStep :=
  if ethiopianAlloc π p = .bob then .down else .up
theorem hatDeltaBStep_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) :
    hatDeltaBStep π p = if ethiopianAlloc π p = .bob then .down else .up := by rfl
@[simp] theorem hatDeltaBStep_eq_down_iff {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (p : Fin (2 * n)) : hatDeltaBStep π p = .down ↔ ethiopianAlloc π p = .bob := by
  rw [hatDeltaBStep_def]; split_ifs with h <;> simp [h]
@[simp] theorem hatDeltaBStep_eq_up_iff {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (p : Fin (2 * n)) : hatDeltaBStep π p = .up ↔ ethiopianAlloc π p = .alice := by
  rw [hatDeltaBStep_def]; cases h : ethiopianAlloc π p <;> simp
theorem hatDeltaBStep_ne_level {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) :
    hatDeltaBStep π p ≠ .level := by rw [hatDeltaBStep_def]; split_ifs <;> decide

/-- Zero-based label `λ^B - 1` at Bob-position `p` (`arXiv1.tex:835`). -/
def hatDeltaBLabel {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) : ℕ :=
  (Finset.univ.filter fun ℓ : Fin (2 * n) ↦
    p < ℓ ∧ ethiopianAlloc π ℓ = .bob ∧ π ℓ < π p).card
theorem hatDeltaBLabel_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) :
    hatDeltaBLabel π p = (Finset.univ.filter fun ℓ : Fin (2 * n) ↦
      p < ℓ ∧ ethiopianAlloc π ℓ = .bob ∧ π ℓ < π p).card := by rfl

private lemma card_bij_pos {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (P : Fin (2 * n) → Prop) [DecidablePred P] (pl : Player) :
    (Finset.univ.filter fun p : Fin (2 * n) ↦ P p ∧ ethiopianAlloc π p = pl).card =
      (Finset.univ.filter fun r : Fin n ↦ P (match pl with
        | .alice => aliceFirstRevAlicePos π r | .bob => aliceFirstRevBobPos π r)).card := by
  cases pl
  · refine (Finset.card_bij (fun r _ ↦ aliceFirstRevAlicePos π r) ?_
      (fun _ _ _ _ h ↦ (aliceFirstRevAlicePos_strictMono π).injective h) ?_).symm
    · intro r hr; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2, ?_⟩
      rw [ethiopianAlloc_eq_alice_iff, mem_range_aliceFirstAlicePos_iff]; exact ⟨r, rfl⟩
    · intro p hp; obtain ⟨hP, hu⟩ := (Finset.mem_filter.mp hp).2
      rw [ethiopianAlloc_eq_alice_iff, mem_range_aliceFirstAlicePos_iff] at hu
      obtain ⟨r, rfl⟩ := hu; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, rfl⟩
  · refine (Finset.card_bij (fun r _ ↦ aliceFirstRevBobPos π r) ?_
      (fun _ _ _ _ h ↦ aliceFirstRevBobPos_injective π h) ?_).symm
    · intro r hr; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2, ?_⟩
      rw [ethiopianAlloc_eq_bob_iff, mem_range_aliceFirstBobPos_iff]; exact ⟨r, rfl⟩
    · intro p hp; obtain ⟨hP, hd⟩ := (Finset.mem_filter.mp hp).2
      rw [ethiopianAlloc_eq_bob_iff, mem_range_aliceFirstBobPos_iff] at hd
      obtain ⟨r, rfl⟩ := hd; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩, rfl⟩

private lemma card_bob_lt_le_one_add_alice {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (P : Fin (2 * n) → Prop) [DecidablePred P]
    (hPmono : ∀ {x y : Fin (2 * n)}, x < y → P y → P x) :
    (Finset.univ.filter fun r : Fin n ↦ P (aliceFirstRevBobPos π r)).card ≤
      1 + (Finset.univ.filter fun r : Fin n ↦ P (aliceFirstRevAlicePos π r)).card := by
  let S := Finset.univ.filter fun r : Fin n ↦ P (aliceFirstRevBobPos π r)
  by_cases hne : S.Nonempty
  · let s₀ := S.max' hne
    have hs₀P : P (aliceFirstRevBobPos π s₀) := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    have hSsub : S ⊆ insert s₀ (Finset.univ.filter (· < s₀)) := fun s hs ↦
      (eq_or_lt_of_le (Finset.le_max' S s hs)).elim (fun heq ↦ Finset.mem_insert.mpr (Or.inl heq))
        (fun hlt ↦ Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)))
    have hAsub : Finset.univ.filter (· < s₀) ⊆
        Finset.univ.filter fun r : Fin n ↦ P (aliceFirstRevAlicePos π r) := fun r hr ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hPmono (aliceFirstRevAlicePos_lt_bob_of_lt π (Finset.mem_filter.mp hr).2) hs₀P⟩
    calc S.card ≤ (insert s₀ (Finset.univ.filter (· < s₀))).card := Finset.card_le_card hSsub
      _ ≤ 1 + (Finset.univ.filter (· < s₀)).card := by
          have := Finset.card_insert_le s₀ (Finset.univ.filter (· < s₀)); omega
      _ ≤ 1 + (Finset.univ.filter fun r : Fin n ↦ P (aliceFirstRevAlicePos π r)).card :=
          Nat.add_le_add_left (Finset.card_le_card hAsub) 1
  · have hem : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    change S.card ≤ _; rw [hem, Finset.card_empty]; exact Nat.zero_le _

private lemma deltaBStep_prefix_split {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (k : ℕ)
    (hk : k ≤ 2 * n + 1) (hk1 : 1 ≤ k) (c : MotzkinStep) :
    (Finset.univ.filter fun j : Fin (2 * n + 2) ↦ j.val < k ∧ deltaBStep π j = c).card =
      (if MotzkinStep.up = c then 1 else 0) +
        (Finset.univ.filter fun p : Fin (2 * n) ↦ p.val < k - 1 ∧ hatDeltaBStep π p = c).card := by
  rw [card_filter_fin_succ]
  have h0 : ((0 : Fin (2 * n + 2)).val < k ∧ deltaBStep π 0 = c) ↔ MotzkinStep.up = c := by
    simp [show 0 < k by omega]
  rw [ite_congr (propext h0) (fun _ ↦ rfl) (fun _ ↦ rfl)]; congr 1
  refine (Finset.card_bij (fun p _ ↦ p.castSucc) ?_ (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
    ?_).symm
  · intro p hp; obtain ⟨hpk, hpc⟩ := (Finset.mem_filter.mp hp).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.val_succ]; omega, ?_⟩
    rw [deltaBStep_succ_castSucc]; rw [hatDeltaBStep_def] at hpc; exact hpc
  · intro j hj; obtain ⟨hjk, hjc⟩ := (Finset.mem_filter.mp hj).2
    let p : Fin (2 * n) := ⟨j.val, by simp [Fin.val_succ] at hjk; omega⟩
    have hpc : hatDeltaBStep π p = c := by
      have heq : p.castSucc = j := Fin.ext rfl
      rw [← heq, deltaBStep_succ_castSucc] at hjc; rw [hatDeltaBStep_def]; exact hjc
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp [p, Fin.val_succ] at hjk ⊢; omega, hpc⟩, Fin.ext rfl⟩

private lemma card_deltaBStep_full {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (c : MotzkinStep)
    (hc : c = .up ∨ c = .down) :
    (Finset.univ.filter fun j : Fin (2 * n + 2) ↦ deltaBStep π j = c).card = n + 1 := by
  have hsplit := deltaBStep_prefix_split π (2 * n + 1) le_rfl (by omega) c
  have hlt : (Finset.univ.filter fun p : Fin (2 * n) ↦
      p.val < 2 * n + 1 - 1 ∧ hatDeltaBStep π p = c).card = n := by
    have hsub : (Finset.univ.filter fun p : Fin (2 * n) ↦
        p.val < 2 * n + 1 - 1 ∧ hatDeltaBStep π p = c) =
        Finset.univ.filter fun p : Fin (2 * n) ↦ hatDeltaBStep π p = c := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_iff_right (by have := p.isLt; omega)
    rw [hsub]; rcases hc with rfl | rfl
    · simp_rw [hatDeltaBStep_eq_up_iff]
      have h1 := card_bij_pos π (fun _ ↦ True) .alice; simp only [true_and] at h1; rw [h1]; simp
    · simp_rw [hatDeltaBStep_eq_down_iff]
      have h1 := card_bij_pos π (fun _ ↦ True) .bob; simp only [true_and] at h1; rw [h1]; simp
  rcases hc with rfl | rfl
  · have heq : (Finset.univ.filter fun j : Fin (2 * n + 2) ↦ deltaBStep π j = .up) =
        Finset.univ.filter fun j : Fin (2 * n + 2) ↦ j.val < 2 * n + 1 ∧ deltaBStep π j = .up := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ⟨?_, h⟩, And.right⟩; by_contra hge
      have hj : j = Fin.last (2 * n + 1) := Fin.ext (by have := j.isLt; simp; omega)
      rw [hj, deltaBStep_last] at h; cases h
    rw [heq, hsplit, hlt]; simp [add_comm]
  · have hlt_eq : Finset.univ.filter (fun j : Fin (2 * n + 2) ↦ deltaBStep π j = .down) =
        insert (Fin.last (2 * n + 1)) (Finset.univ.filter fun j : Fin (2 * n + 2) ↦
          j.val < 2 * n + 1 ∧ deltaBStep π j = .down) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hj ↦ (lt_or_ge j.val (2 * n + 1)).elim (fun h ↦ Or.inr ⟨h, hj⟩)
        (fun h ↦ Or.inl (Fin.ext (by have := j.isLt; simp; omega))),
        fun h ↦ h.elim (fun h' ↦ h' ▸ deltaBStep_last π) And.right⟩
    rw [hlt_eq, Finset.card_insert_of_notMem (by simp [Finset.mem_filter]), hsplit, hlt]; simp

private lemma deltaBStep_prefix_le {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) {k : ℕ}
    (hk : k ≤ 2 * n + 2) :
    (Finset.univ.filter fun j : Fin (2 * n + 2) ↦ j.val < k ∧ deltaBStep π j = .down).card ≤
      (Finset.univ.filter fun j : Fin (2 * n + 2) ↦ j.val < k ∧ deltaBStep π j = .up).card := by
  rcases eq_or_lt_of_le hk with rfl | hk1
  · have hu : (Finset.univ.filter fun j : Fin (2 * n + 2) ↦
        j.val < 2 * n + 2 ∧ deltaBStep π j = .up) =
        Finset.univ.filter fun j ↦ deltaBStep π j = .up := by ext j; simp
    have hd : (Finset.univ.filter fun j : Fin (2 * n + 2) ↦
        j.val < 2 * n + 2 ∧ deltaBStep π j = .down) =
        Finset.univ.filter fun j ↦ deltaBStep π j = .down := by ext j; simp
    rw [hu, hd, card_deltaBStep_full π .up (Or.inl rfl),
      card_deltaBStep_full π .down (Or.inr rfl)]
  · cases k with
    | zero => simp
    | succ k' =>
      rw [deltaBStep_prefix_split π (k' + 1) (by omega) (by omega) .down,
        deltaBStep_prefix_split π (k' + 1) (by omega) (by omega) .up]
      simp only [reduceCtorEq, ↓reduceIte, zero_add, Nat.add_sub_cancel, hatDeltaBStep_eq_down_iff,
        hatDeltaBStep_eq_up_iff]
      rw [card_bij_pos π (fun p ↦ p.val < k') .bob, card_bij_pos π (fun p ↦ p.val < k') .alice]
      exact card_bob_lt_le_one_add_alice π (fun p ↦ p.val < k') (fun hxy hy ↦ lt_trans hxy hy)

private lemma deltaBStep_eq_card {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    (Finset.univ.filter fun j : Fin (2 * n + 2) ↦ deltaBStep π j = .up).card =
      (Finset.univ.filter fun j : Fin (2 * n + 2) ↦ deltaBStep π j = .down).card := by
  rw [card_deltaBStep_full π .up (Or.inl rfl), card_deltaBStep_full π .down (Or.inr rfl)]

/-- The Dyck path `δ^B(π) : DyckPath (2 * n + 2) 0 0`. -/
def deltaBPath {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) : DyckPath (2 * n + 2) 0 0 :=
  dyckPathOfSteps (deltaBStep π) (deltaBStep_ne_level π)
    (fun _ hk ↦ deltaBStep_prefix_le π hk) (deltaBStep_eq_card π)
@[simp] theorem deltaBPath_step {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    (deltaBPath π).1.step = deltaBStep π := dyckPathOfSteps_step _ _ _ _

/-- Zero-based label `λ^B - 1` on `δ^B(π)` (`0` at the final step `2n + 1`). -/
def deltaBLabel0 {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (j : Fin (2 * n + 2)) : ℕ :=
  if _ : j.val = 0 then 0 else if _ : j.val = 2 * n + 1 then 0
  else hatDeltaBLabel π ⟨j.val - 1, by omega⟩

private lemma hatDeltaBLabel_eq_card_rev {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (s : Fin n) :
    hatDeltaBLabel π (aliceFirstRevBobPos π s) =
      (Finset.univ.filter fun t : Fin n ↦
        aliceFirstRevBobPos π s < aliceFirstRevBobPos π t ∧ t < s).card := by
  rw [hatDeltaBLabel_def]
  refine (Finset.card_bij (fun t _ ↦ aliceFirstRevBobPos π t) ?_
    (fun _ _ _ _ h ↦ aliceFirstRevBobPos_injective π h) ?_).symm
  · intro t ht; obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp ht).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, ?_, pi_aliceFirstRevBobPos_strictMono π h2⟩
    rw [ethiopianAlloc_eq_bob_iff, mem_range_aliceFirstBobPos_iff]; exact ⟨t, rfl⟩
  · intro ℓ hℓ; obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.mp hℓ).2
    rw [ethiopianAlloc_eq_bob_iff, mem_range_aliceFirstBobPos_iff] at h2
    obtain ⟨t, rfl⟩ := h2
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1,
      (pi_aliceFirstRevBobPos_strictMono π).lt_iff_lt.mp h3⟩, rfl⟩

private lemma bob_prefix_add_hatLabel_le_alice {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (s : Fin n) :
    (Finset.univ.filter fun q : Fin (2 * n) ↦
        q < aliceFirstRevBobPos π s ∧ hatDeltaBStep π q = .down).card +
      hatDeltaBLabel π (aliceFirstRevBobPos π s) ≤
    (Finset.univ.filter fun q : Fin (2 * n) ↦
        q < aliceFirstRevBobPos π s ∧ hatDeltaBStep π q = .up).card := by
  let p := aliceFirstRevBobPos π s
  simp_rw [hatDeltaBStep_eq_down_iff, hatDeltaBStep_eq_up_iff]
  rw [card_bij_pos π (· < p) .bob, card_bij_pos π (· < p) .alice, hatDeltaBLabel_eq_card_rev]
  let S1 := Finset.univ.filter fun t : Fin n ↦ t < s ∧ aliceFirstRevBobPos π t < p
  let S2 := Finset.univ.filter fun t : Fin n ↦ p < aliceFirstRevBobPos π t ∧ t < s
  let S3 := Finset.univ.filter fun t : Fin n ↦ s < t ∧ aliceFirstRevBobPos π t < p
  have hBsplit : (Finset.univ.filter fun t : Fin n ↦ aliceFirstRevBobPos π t < p) = S1 ∪ S3 := by
    ext t; simp only [S1, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ht ↦ (lt_trichotomy t s).elim (fun h ↦ Or.inl ⟨h, ht⟩)
      (fun h ↦ h.elim (fun heq ↦ absurd (heq ▸ ht) (lt_irrefl _)) (fun h ↦ Or.inr ⟨h, ht⟩)),
      fun h ↦ h.elim (fun x ↦ x.2) (fun x ↦ x.2)⟩
  have hd13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun t h1 h3 ↦
    lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h3).2.1
  rw [hBsplit, Finset.card_union_of_disjoint hd13]
  let Rlo := Finset.univ.filter fun r : Fin n ↦ r < s ∧ aliceFirstRevAlicePos π r < p
  let Rhi := Finset.univ.filter fun r : Fin n ↦ s ≤ r ∧ aliceFirstRevAlicePos π r < p
  have hRdisj : Disjoint Rlo Rhi := Finset.disjoint_left.mpr fun r h1 h2 ↦
    not_le_of_gt (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hRunion : Rlo ∪ Rhi ⊆ Finset.univ.filter fun r : Fin n ↦ aliceFirstRevAlicePos π r < p :=
    fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_union.mp hr).elim
      (fun h ↦ (Finset.mem_filter.mp h).2.2) (fun h ↦ (Finset.mem_filter.mp h).2.2)⟩
  have h12 : S1.card + S2.card ≤ Rlo.card := by
    have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun t h1 h2 ↦
      lt_asymm (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1
    rw [← Finset.card_union_of_disjoint hd12]
    refine Finset.card_le_card fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hts : t < s := (Finset.mem_union.mp ht).elim
      (fun h ↦ (Finset.mem_filter.mp h).2.1) (fun h ↦ (Finset.mem_filter.mp h).2.2)
    exact ⟨hts, aliceFirstRevAlicePos_lt_bob_of_lt π hts⟩
  have h3 : S3.card ≤ Rhi.card := by
    refine Finset.card_le_card_of_injOn (fun t ↦ ⟨t.val - 1, by omega⟩) ?_ ?_
    · intro t ht; obtain ⟨_, htb⟩ := (Finset.mem_filter.mp ht).2
      have hlt : (⟨t.val - 1, by omega⟩ : Fin n) < t := Fin.mk_lt_mk.mpr (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (by omega),
        (aliceFirstRevAlicePos_lt_bob_of_lt π hlt).trans htb⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := (Finset.mem_filter.mp ht₁).2.1; have h2 := (Finset.mem_filter.mp ht₂).2.1
      have hv := congrArg Fin.val heq; dsimp only at hv; exact Fin.ext (by omega)
  have hRle := Finset.card_le_card hRunion
  rw [Finset.card_union_of_disjoint hRdisj] at hRle
  dsimp only [p, S1, S2, S3, Rlo, Rhi] at *; omega

theorem deltaBLabel0_lt_stepHeight {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) {j : Fin (2 * n + 2)}
    (hd : deltaBStep π j = .down) : deltaBLabel0 π j < stepHeight (deltaBPath π).1 j := by
  have hdn : (deltaBPath π).1.step j = .down := by simpa [deltaBPath_step] using hd
  by_cases hj0 : j.val = 0
  · have : j = 0 := Fin.ext hj0; subst this; simp at hd
  · by_cases hjlast : j.val = 2 * n + 1
    · simp only [deltaBLabel0, hjlast, ↓reduceDIte]; exact pos_stepHeight_of_down hdn
    · let p : Fin (2 * n) := ⟨j.val - 1, by omega⟩
      have hj_eq : j = p.castSucc.succ := Fin.ext (by simp [p]; omega)
      have hpb : ethiopianAlloc π p = .bob := by
        rw [hj_eq, deltaBStep_succ_castSucc] at hd; simpa [ite_eq_left_iff] using hd
      have hlab : deltaBLabel0 π j = hatDeltaBLabel π p := by
        simp only [deltaBLabel0, hj0, hjlast, ↓reduceDIte]; rfl
      rw [hlab, dyck_stepHeight_of_down (deltaBPath π) hdn]; simp_rw [deltaBPath_step]
      have hup_eq : (Finset.univ.filter fun q : Fin (2 * n + 2) ↦
          q < j ∧ deltaBStep π q = .up).card =
          1 + (Finset.univ.filter fun q : Fin (2 * n) ↦ q < p ∧ hatDeltaBStep π q = .up).card := by
        have h1 := deltaBStep_prefix_split π j.val (by omega) (by omega) .up
        simp only [↓reduceIte] at h1; exact h1
      have hdn_eq : (Finset.univ.filter fun q : Fin (2 * n + 2) ↦
          q < j ∧ deltaBStep π q = .down).card =
          (Finset.univ.filter fun q : Fin (2 * n) ↦ q < p ∧ hatDeltaBStep π q = .down).card := by
        have h1 := deltaBStep_prefix_split π j.val (by omega) (by omega) .down
        simp only [reduceCtorEq, ↓reduceIte, zero_add] at h1; exact h1
      rw [hup_eq, hdn_eq, ethiopianAlloc_eq_bob_iff, mem_range_aliceFirstBobPos_iff] at *
      obtain ⟨s, hs⟩ := hpb; rw [← hs]
      have hle := bob_prefix_add_hatLabel_le_alice π s; omega

/-- The labeled Dyck path `(δ^B(π), λ^B)` of length `2 * n + 2`. -/
def labeledDeltaB {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) : LabeledDyckPath (n + 1) where
  path := deltaBPath π
  label j hj := ⟨deltaBLabel0 π j,
    deltaBLabel0_lt_stepHeight π (by simpa [deltaBPath_step] using hj)⟩

/-- Validity of the trimmed path `(δ̂^B(π), λ^B)` as a `LabeledDyckPath n`
(`arXiv1.tex:905, 933`). -/
def IsValidHatDeltaB {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) : Prop :=
  (∀ k ≤ 2 * n,
    (Finset.univ.filter fun p : Fin (2 * n) ↦ p.val < k ∧ hatDeltaBStep π p = .down).card ≤
      (Finset.univ.filter fun p : Fin (2 * n) ↦ p.val < k ∧ hatDeltaBStep π p = .up).card) ∧
  ∀ p : Fin (2 * n), hatDeltaBStep π p = .down →
    hatDeltaBLabel π p <
      (Finset.univ.filter fun q : Fin (2 * n) ↦ q < p ∧ hatDeltaBStep π q = .up).card -
        (Finset.univ.filter fun q : Fin (2 * n) ↦ q < p ∧ hatDeltaBStep π q = .down).card
theorem isValidHatDeltaB_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    IsValidHatDeltaB π ↔
      (∀ k ≤ 2 * n,
        (Finset.univ.filter fun p : Fin (2 * n) ↦ p.val < k ∧ hatDeltaBStep π p = .down).card ≤
          (Finset.univ.filter fun p : Fin (2 * n) ↦ p.val < k ∧ hatDeltaBStep π p = .up).card) ∧
      ∀ p : Fin (2 * n), hatDeltaBStep π p = .down →
        hatDeltaBLabel π p <
          (Finset.univ.filter fun q : Fin (2 * n) ↦ q < p ∧ hatDeltaBStep π q = .up).card -
            (Finset.univ.filter fun q : Fin (2 * n) ↦ q < p ∧ hatDeltaBStep π q = .down).card := by
  rfl

private lemma hatDeltaBStep_eq_card {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    (Finset.univ.filter fun p : Fin (2 * n) ↦ hatDeltaBStep π p = .up).card =
      (Finset.univ.filter fun p : Fin (2 * n) ↦ hatDeltaBStep π p = .down).card := by
  simp_rw [hatDeltaBStep_eq_up_iff, hatDeltaBStep_eq_down_iff]
  have h1 := card_bij_pos π (fun _ ↦ True) .alice; have h2 := card_bij_pos π (fun _ ↦ True) .bob
  simp only [true_and] at h1 h2; rw [h1, h2]

/-- Construct the Dyck path `δ̂^B(π) : DyckPath (2 * n) 0 0` from `IsValidHatDeltaB π`. -/
def hatDeltaBPath {n : ℕ} {π : Equiv.Perm (Fin (2 * n))} (h : IsValidHatDeltaB π) :
    DyckPath (2 * n) 0 0 :=
  dyckPathOfSteps (hatDeltaBStep π) (hatDeltaBStep_ne_level π) h.1 (hatDeltaBStep_eq_card π)
@[simp] theorem hatDeltaBPath_step {n : ℕ} {π : Equiv.Perm (Fin (2 * n))}
    (h : IsValidHatDeltaB π) : (hatDeltaBPath h).1.step = hatDeltaBStep π :=
  dyckPathOfSteps_step _ _ _ _

/-- Construct the labeled Dyck path `(δ̂^B(π), λ^B) : LabeledDyckPath n` from
`IsValidHatDeltaB π`. -/
def toLabeledDyckPathHatB {n : ℕ} {π : Equiv.Perm (Fin (2 * n))} (h : IsValidHatDeltaB π) :
    LabeledDyckPath n where
  path := hatDeltaBPath h
  label p hp := ⟨hatDeltaBLabel π p, by
    have hlt := h.2 p (by simpa [hatDeltaBPath_step] using hp)
    rw [dyck_stepHeight_of_down (hatDeltaBPath h) hp]; simp_rw [hatDeltaBPath_step]; exact hlt⟩

theorem toLabeledDyckPathHatB_path {n : ℕ} {π : Equiv.Perm (Fin (2 * n))}
    (h : IsValidHatDeltaB π) : (toLabeledDyckPathHatB h).path = hatDeltaBPath h := by rfl

/-! ### Proposition `p:ethiopian` (`arXiv1.tex:906-919`) -/

/-- Equality `(δ^A(π), λ^A) = (δ̂^B(π), λ^B)` at the step-and-label level. -/
def HatDeltaBEqLabeledDeltaA {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) : Prop :=
  (∀ i, deltaAStep π i = hatDeltaBStep π i) ∧
  ∀ p, hatDeltaBStep π p = .down → deltaALabel0 π p = hatDeltaBLabel π p
theorem hatDeltaBEqLabeledDeltaA_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    HatDeltaBEqLabeledDeltaA π ↔
      (∀ i, deltaAStep π i = hatDeltaBStep π i) ∧
      ∀ p, hatDeltaBStep π p = .down → deltaALabel0 π p = hatDeltaBLabel π p := by rfl

private lemma perm_eq_of_rightInv_eq {m : ℕ} (σ τ : Equiv.Perm (Fin m))
    (h : ∀ x : Fin m,
      (Finset.univ.filter fun y : Fin m ↦ x < y ∧ σ y < σ x).card =
        (Finset.univ.filter fun y : Fin m ↦ x < y ∧ τ y < τ x).card) : σ = τ := by
  suffices hs : ∀ k (x : Fin m), x.val = k → σ x = τ x from Equiv.ext fun x ↦ hs x.val x rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hxk
    have hlt : ∀ z < x, σ z = τ z := fun z hz ↦ ih z.val (hxk ▸ hz) z rfl
    let L := (Finset.univ.filter (· < x)).image σ
    let R₁ := (Finset.univ.filter (x ≤ ·)).image σ
    let R₂ := (Finset.univ.filter (x ≤ ·)).image τ
    have hL₂ : (Finset.univ.filter (· < x)).image τ = L := by
      ext v; simp only [L, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨z, hz, hzv⟩ ↦ ⟨z, hz, hlt z hz ▸ hzv⟩, fun ⟨z, hz, hzv⟩ ↦ ⟨z, hz, hlt z hz ▸ hzv⟩⟩
    have hpart : ∀ (ρ : Equiv.Perm (Fin m)),
        (Finset.univ.filter (· < x)).image ρ ∪ (Finset.univ.filter (x ≤ ·)).image ρ =
          Finset.univ ∧ Disjoint ((Finset.univ.filter (· < x)).image ρ)
            ((Finset.univ.filter (x ≤ ·)).image ρ) := fun ρ ↦ by
      refine ⟨?_, Finset.disjoint_left.mpr fun v h1 h2 ↦ ?_⟩
      · ext v; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]
        exact (lt_or_ge (ρ.symm v) x).elim (fun h ↦ Or.inl ⟨_, h, ρ.apply_symm_apply v⟩)
          (fun h ↦ Or.inr ⟨_, h, ρ.apply_symm_apply v⟩)
      · rcases Finset.mem_image.mp h1 with ⟨z, hz, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨y, hy, hyz⟩
        exact not_le_of_gt (Finset.mem_filter.mp hz).2
          (ρ.injective hyz.symm ▸ (Finset.mem_filter.mp hy).2)
    have hReq : R₁ = R₂ := by
      have p1 := hpart σ; have p2 := hpart τ; rw [hL₂] at p2
      ext v; have u1 := Finset.ext_iff.mp p1.1 v; have u2 := Finset.ext_iff.mp p2.1 v
      have d1 := Finset.disjoint_left.mp p1.2; have d2 := Finset.disjoint_left.mp p2.2
      simp only [Finset.mem_union, Finset.mem_univ, iff_true] at u1 u2
      exact ⟨fun h1 ↦ u2.resolve_left (fun hL ↦ d1 hL h1),
        fun h2 ↦ u1.resolve_left (fun hL ↦ d2 hL h2)⟩
    have hrk : ∀ (ρ : Equiv.Perm (Fin m)),
        (((Finset.univ.filter (x ≤ ·)).image ρ).filter (· < ρ x)).card =
          (Finset.univ.filter fun y : Fin m ↦ x < y ∧ ρ y < ρ x).card := fun ρ ↦
      (Finset.card_bij (fun y _ ↦ ρ y)
        (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt (Finset.mem_filter.mp hy).2.1⟩),
          (Finset.mem_filter.mp hy).2.2⟩)
        (fun _ _ _ _ heq ↦ ρ.injective heq) fun v hv ↦ by
          obtain ⟨hvimg, hvlt⟩ := Finset.mem_filter.mp hv
          rcases Finset.mem_image.mp hvimg with ⟨y, hy, rfl⟩
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            lt_of_le_of_ne (Finset.mem_filter.mp hy).2 (fun heq ↦ lt_irrefl _ (heq ▸ hvlt)),
            hvlt⟩, rfl⟩).symm
    have hcard : (R₁.filter (· < σ x)).card = (R₁.filter (· < τ x)).card := by
      rw [hrk σ, h x]; conv_rhs => rw [hReq, hrk τ]
    have hs1 : σ x ∈ R₁ :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
    have hs2 : τ x ∈ R₁ := hReq ▸ Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
    rcases lt_trichotomy (σ x) (τ x) with h12 | heq | h21
    · exfalso; have hss : R₁.filter (· < σ x) ⊂ R₁.filter (· < τ x) :=
        (Finset.ssubset_iff_of_subset fun v hv ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.trans h12⟩).mpr
          ⟨σ x, Finset.mem_filter.mpr ⟨hs1, h12⟩, fun h' ↦ lt_irrefl _ (Finset.mem_filter.mp h').2⟩
      exact (Finset.card_lt_card hss).ne hcard
    · exact heq
    · exfalso; have hss : R₁.filter (· < τ x) ⊂ R₁.filter (· < σ x) :=
        (Finset.ssubset_iff_of_subset fun v hv ↦ Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hv).1, (Finset.mem_filter.mp hv).2.trans h21⟩).mpr
          ⟨τ x, Finset.mem_filter.mpr ⟨hs2, h21⟩, fun h' ↦ lt_irrefl _ (Finset.mem_filter.mp h').2⟩
      exact (Finset.card_lt_card hss).ne hcard.symm

private lemma aliceFirstRem_isPerfectMatching {n : ℕ} {π : Equiv.Perm (Fin (2 * n))}
    (hπ : TauCeti.IsPerfectMatching π) :
    ∀ r ≤ n, (∀ p ∈ aliceFirstRem π r, π p ∈ aliceFirstRem π r) ∧
      ∀ (rf : Fin n), rf.val < r →
        aliceFirstRevAlicePos π rf = π (aliceFirstRevBobPos π rf) := by
  intro r; induction r with
  | zero => intro _; exact ⟨fun _ _ ↦ by rw [aliceFirstRem_zero]; exact Finset.mem_univ _,
      fun rf h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ r ih =>
    intro hr; obtain ⟨hinv_r, hpair_r⟩ := ih (Nat.le_of_succ_le hr)
    let rf : Fin n := ⟨r, hr⟩
    have hstep := aliceFirstReverseStep_spec π (aliceFirstRem π r) (aliceFirstRem_card_ge_two π rf)
    let b := aliceFirstRevBobPos π rf; let a := aliceFirstRevAlicePos π rf
    have hb_eq : b = (aliceFirstReverseStep π (aliceFirstRem π r)
        (aliceFirstRem_card_ge_two π rf)).2.1 := aliceFirstRevBobPos_def π rf
    have ha_eq' : a = (aliceFirstReverseStep π (aliceFirstRem π r)
        (aliceFirstRem_card_ge_two π rf)).1 := aliceFirstRevAlicePos_def π rf
    have ha_eq : a = π b := le_antisymm
      (by rw [ha_eq']; exact hstep.2.2.2.1 (π b) (by
        rw [← hb_eq]
        exact Finset.mem_erase.mpr ⟨hπ.apply_ne b, hinv_r b (aliceFirstRevBobPos_mem π rf)⟩))
      (by have hmin := hstep.2.2.1 (π a) (hinv_r a (aliceFirstRevAlicePos_mem π rf))
          rw [← hb_eq] at hmin; simpa [hπ.apply_apply a] using hmin)
    refine ⟨fun p hp ↦ ?_, fun rf' hlt ↦ ?_⟩
    · change p ∈ aliceFirstRem π (rf.val + 1) at hp; change π p ∈ aliceFirstRem π (rf.val + 1)
      rw [aliceFirstRem_succ_eq] at hp ⊢
      have hne_a : p ≠ a := Finset.ne_of_mem_erase hp
      have hne_b : p ≠ b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
      have hp_r : p ∈ aliceFirstRem π rf.val :=
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
      refine Finset.mem_erase.mpr ⟨fun heq ↦ hne_b ?_, Finset.mem_erase.mpr
        ⟨fun heq ↦ hne_a ?_, hinv_r p hp_r⟩⟩
      · change π p = a at heq; exact hπ.involutive.injective (by rw [heq, ha_eq])
      · change π p = b at heq; exact hπ.involutive.injective (by rw [heq, ha_eq, hπ.apply_apply])
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
      · exact hpair_r rf' hlt'
      · have hrf : rf' = rf := Fin.ext heq; subst hrf; exact ha_eq

private lemma ethiopianAlloc_ne_alice_iff {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (p : Fin (2 * n)) : ethiopianAlloc π p ≠ .alice ↔ ethiopianAlloc π p = .bob := by
  cases h : ethiopianAlloc π p <;> simp

private noncomputable def permOfInjMaps {n : ℕ} (f g : Fin n → Fin (2 * n))
    (hf : Function.Injective f) (hg : Function.Injective g) (hr : Set.range f = Set.range g) :
    Equiv.Perm (Fin n) :=
  let toF : Fin n → Fin n := fun k ↦ Classical.choose (hr.subset ⟨k, rfl⟩)
  let invF : Fin n → Fin n := fun r ↦ Classical.choose (hr.symm.subset ⟨r, rfl⟩)
  ⟨toF, invF,
    fun k ↦ hf ((Classical.choose_spec (hr.symm.subset ⟨toF k, rfl⟩)).trans
      (Classical.choose_spec (hr.subset ⟨k, rfl⟩))),
    fun r ↦ hg ((Classical.choose_spec (hr.subset ⟨invF r, rfl⟩)).trans
      (Classical.choose_spec (hr.symm.subset ⟨r, rfl⟩)))⟩

private lemma permOfInjMaps_apply {n : ℕ} (f g : Fin n → Fin (2 * n)) (hf : Function.Injective f)
    (hg : Function.Injective g) (hr : Set.range f = Set.range g) (k : Fin n) :
    g (permOfInjMaps f g hf hg hr k) = f k :=
  Classical.choose_spec (hr.subset ⟨k, rfl⟩)

/-- Proposition `p:ethiopian` (`arXiv1.tex:906-919`): `(δ^A(π), λ^A) = (δ̂^B(π), λ^B)` if and
only if `π` is a fixed-point-free involution (`TauCeti.IsPerfectMatching π`). -/
theorem prop_ethiopian {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    HatDeltaBEqLabeledDeltaA π ↔ TauCeti.IsPerfectMatching π := by
  let B := Finset.univ.filter fun p : Fin (2 * n) ↦ ethiopianAlloc π p = .bob
  let A := Finset.univ.filter fun p : Fin (2 * n) ↦ ethiopianAlloc π p = .alice
  have hAcard : A.card = n := card_ethiopianAlloc_alice π
  have hBcard : B.card = n := card_ethiopianAlloc_bob π
  let bOrd : Fin n ↪o Fin (2 * n) := B.orderEmbOfFin hBcard
  let aOrd : Fin n ↪o Fin (2 * n) :=
    OrderEmbedding.ofStrictMono (aliceFirstRevAlicePos π) (aliceFirstRevAlicePos_strictMono π)
  have hbOrd_mem : ∀ j : Fin n, bOrd j ∈ B := fun j ↦ Finset.orderEmbOfFin_mem B _ j
  have hbOrd_ex : ∀ p ∈ B, ∃ j : Fin n, bOrd j = p := fun p hp ↦ by
    have h : p ∈ (B : Set (Fin (2 * n))) := hp
    rw [← Finset.range_orderEmbOfFin B hBcard] at h; exact h
  constructor
  · intro ⟨hstep, hlab⟩
    have hiff_AB : ∀ p : Fin (2 * n), p ∈ A ↔ π p ∈ B := fun p ↦ by
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 := deltaAStep_eq_down_iff π (π p); rw [Equiv.symm_apply_apply] at h1
      rw [← h1, hstep (π p), hatDeltaBStep_eq_down_iff]
    have himg_AB : A.image π = B := Finset.eq_of_subset_of_card_le
      (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact (hiff_AB p).mp hp)
      (by rw [Finset.card_image_of_injective A π.injective, hAcard, hBcard])
    have hiff_BA : ∀ p : Fin (2 * n), p ∈ B ↔ π p ∈ A := fun p ↦ by
      have hp_notA : p ∈ B ↔ p ∉ A := by
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (ethiopianAlloc_ne_alice_iff π p).symm
      constructor
      · intro hpB; by_contra hnotA
        have hB' : π p ∈ B := by
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hnotA ⊢
          exact (ethiopianAlloc_ne_alice_iff π (π p)).mp hnotA
        rw [← himg_AB] at hB'; rcases Finset.mem_image.mp hB' with ⟨q, hqA, hqp⟩
        exact hp_notA.mp hpB (π.injective hqp ▸ hqA)
      · intro hpA; by_contra hnotB
        have hpA' : p ∈ A := by
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hnotB ⊢
          exact by_contra fun hc ↦ hnotB ((ethiopianAlloc_ne_alice_iff π p).mp hc)
        have hB' := (hiff_AB p).mp hpA'
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hpA hB'
        rw [hpA] at hB'; cases hB'
    have himg_BA : B.image π = A := Finset.eq_of_subset_of_card_le
      (fun q hq ↦ by rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩; exact (hiff_BA p).mp hp)
      (by rw [Finset.card_image_of_injective B π.injective, hBcard, hAcard])
    have hrange_a : Set.range aOrd = (A : Set (Fin (2 * n))) := by
      ext p; simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and,
        ethiopianAlloc_eq_alice_iff, mem_range_aliceFirstAlicePos_iff]; rfl
    have hr1 : Set.range (fun j ↦ π (bOrd j)) = Set.range aOrd := by
      rw [hrange_a]; ext q; simp only [Set.mem_range, Finset.mem_coe, ← himg_BA, Finset.mem_image]
      exact ⟨fun ⟨j, hj⟩ ↦ ⟨bOrd j, hbOrd_mem j, hj⟩, fun ⟨p, hp, hq⟩ ↦ by
        obtain ⟨j, rfl⟩ := hbOrd_ex p hp; exact ⟨j, hq⟩⟩
    have hB_symm_A : ∀ p ∈ B, π.symm p ∈ A := fun p hpB ↦ by
      rw [← himg_AB] at hpB; rcases Finset.mem_image.mp hpB with ⟨q, hqA, rfl⟩
      rwa [Equiv.symm_apply_apply]
    have hr2 : Set.range (fun j ↦ π.symm (bOrd j)) = Set.range aOrd := by
      rw [hrange_a]; ext q; simp only [Set.mem_range, Finset.mem_coe]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ hB_symm_A _ (hbOrd_mem j), fun hqA ↦ by
        obtain ⟨j, hj⟩ := hbOrd_ex (π q) ((hiff_AB q).mp hqA)
        exact ⟨j, by rw [hj, Equiv.symm_apply_apply]⟩⟩
    let σ₁ := permOfInjMaps (fun j ↦ π (bOrd j)) aOrd (π.injective.comp bOrd.injective)
      aOrd.injective hr1
    let σ₂ := permOfInjMaps (fun j ↦ π.symm (bOrd j)) aOrd
      (π.symm.injective.comp bOrd.injective) aOrd.injective hr2
    have hσ₁ : ∀ j, aOrd (σ₁ j) = π (bOrd j) := permOfInjMaps_apply _ _ _ _ hr1
    have hσ₂ : ∀ j, aOrd (σ₂ j) = π.symm (bOrd j) := permOfInjMaps_apply _ _ _ _ hr2
    have hright : ∀ j : Fin n,
        (Finset.univ.filter fun k : Fin n ↦ j < k ∧ σ₂ k < σ₂ j).card =
          (Finset.univ.filter fun k : Fin n ↦ j < k ∧ σ₁ k < σ₁ j).card := fun j ↦ by
      have hlabj := hlab (bOrd j)
        ((hatDeltaBStep_eq_down_iff π _).mpr (Finset.mem_filter.mp (hbOrd_mem j)).2)
      have hL : deltaALabel0 π (bOrd j) =
          (Finset.univ.filter fun k : Fin n ↦ j < k ∧ σ₂ k < σ₂ j).card := by
        rw [deltaALabel0_def]
        refine (Finset.card_bij (fun k _ ↦ bOrd k) ?_ (fun _ _ _ _ h ↦ bOrd.injective h) ?_).symm
        · intro k hk; obtain ⟨hjk, hsk⟩ := (Finset.mem_filter.mp hk).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, bOrd.lt_iff_lt.mpr hjk, ?_, ?_⟩
          · rw [hstep (bOrd k), hatDeltaBStep_eq_down_iff]
            exact (Finset.mem_filter.mp (hbOrd_mem k)).2
          · rw [← hσ₂ k, ← hσ₂ j]; exact aOrd.lt_iff_lt.mpr hsk
        · intro ℓ hℓ; obtain ⟨hjℓ, hℓd, hℓj⟩ := (Finset.mem_filter.mp hℓ).2
          rw [hstep ℓ, hatDeltaBStep_eq_down_iff] at hℓd
          obtain ⟨k, rfl⟩ := hbOrd_ex ℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓd⟩)
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bOrd.lt_iff_lt.mp hjℓ,
            aOrd.lt_iff_lt.mp (by rw [hσ₂ k, hσ₂ j]; exact hℓj)⟩, rfl⟩
      have hR : hatDeltaBLabel π (bOrd j) =
          (Finset.univ.filter fun k : Fin n ↦ j < k ∧ σ₁ k < σ₁ j).card := by
        rw [hatDeltaBLabel_def]
        refine (Finset.card_bij (fun k _ ↦ bOrd k) ?_ (fun _ _ _ _ h ↦ bOrd.injective h) ?_).symm
        · intro k hk; obtain ⟨hjk, hsk⟩ := (Finset.mem_filter.mp hk).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, bOrd.lt_iff_lt.mpr hjk,
            (Finset.mem_filter.mp (hbOrd_mem k)).2, ?_⟩
          rw [← hσ₁ k, ← hσ₁ j]; exact aOrd.lt_iff_lt.mpr hsk
        · intro ℓ hℓ; obtain ⟨hjℓ, hℓB, hℓj⟩ := (Finset.mem_filter.mp hℓ).2
          obtain ⟨k, rfl⟩ := hbOrd_ex ℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓB⟩)
          exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, bOrd.lt_iff_lt.mp hjℓ,
            aOrd.lt_iff_lt.mp (by rw [hσ₁ k, hσ₁ j]; exact hℓj)⟩, rfl⟩
      rw [← hL, ← hR, hlabj]
    have hσ := perm_eq_of_rightInv_eq σ₂ σ₁ hright
    have hinv_B : ∀ p ∈ B, π (π p) = p := fun p hpB ↦ by
      obtain ⟨j, rfl⟩ := hbOrd_ex p hpB
      have h1 : π.symm (bOrd j) = π (bOrd j) := by rw [← hσ₂ j, ← hσ₁ j, hσ]
      exact (π.symm_apply_eq.mp h1).symm
    rw [TauCeti.isPerfectMatching_iff]
    refine ⟨fun p ↦ ?_, fun p hfix ↦ ?_⟩
    · by_cases hpB : p ∈ B
      · exact hinv_B p hpB
      · have hpA : p ∈ A := by
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hpB ⊢
          exact by_contra fun hc ↦ hpB ((ethiopianAlloc_ne_alice_iff π p).mp hc)
        rw [← himg_BA] at hpA; rcases Finset.mem_image.mp hpA with ⟨q, hqB, rfl⟩
        rw [hinv_B q hqB]
    · by_cases hpA : p ∈ A
      · have hpB := (hiff_AB p).mp hpA; rw [hfix] at hpB
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hpA hpB
        rw [hpA] at hpB; cases hpB
      · have hpB : p ∈ B := by
          simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hpA ⊢
          exact (ethiopianAlloc_ne_alice_iff π p).mp hpA
        exact hpA (hfix ▸ (hiff_BA p).mp hpB)
  · intro hπ
    have hpair := (aliceFirstRem_isPerfectMatching hπ n le_rfl).2
    have halloc_sym : ∀ p : Fin (2 * n), ethiopianAlloc π (π p) = (ethiopianAlloc π p).other := by
      intro p; rcases aliceFirstRev_cover π p with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hpA : ethiopianAlloc π (aliceFirstRevAlicePos π r) = .alice :=
          (ethiopianAlloc_eq_alice_iff π _).mpr
            ((mem_range_aliceFirstAlicePos_iff π _).mpr ⟨r, rfl⟩)
        rw [hpA, Player.other_alice, hpair r r.isLt, hπ.apply_apply, ethiopianAlloc_eq_bob_iff,
          mem_range_aliceFirstBobPos_iff]; exact ⟨r, rfl⟩
      · have hpB : ethiopianAlloc π (aliceFirstRevBobPos π r) = .bob :=
          (ethiopianAlloc_eq_bob_iff π _).mpr ((mem_range_aliceFirstBobPos_iff π _).mpr ⟨r, rfl⟩)
        rw [hpB, Player.other_bob, ← hpair r r.isLt, ethiopianAlloc_eq_alice_iff,
          mem_range_aliceFirstAlicePos_iff]; exact ⟨r, rfl⟩
    refine ⟨fun i ↦ ?_, fun p hp ↦ ?_⟩
    · rw [deltaAStep_def, hatDeltaBStep_def]
      have h1 := halloc_sym (π.symm i); rw [Equiv.apply_symm_apply] at h1
      cases h : ethiopianAlloc π (π.symm i) <;> rw [h] at h1 <;> simp [h1]
    · rw [deltaALabel0_def, hatDeltaBLabel_def]; congr 1; ext k
      have hk_eq : deltaAStep π k = .down ↔ ethiopianAlloc π k = .bob := by
        rw [deltaAStep_eq_down_iff]
        have h1 := halloc_sym (π.symm k); rw [Equiv.apply_symm_apply] at h1
        cases h : ethiopianAlloc π (π.symm k) <;> rw [h] at h1 <;> simp [h1]
      have hsym : π.symm = π := Equiv.ext fun x ↦ by
        apply π.injective; rw [Equiv.apply_symm_apply, hπ.apply_apply]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hk_eq, hsym]

theorem isValidHatDeltaB_of_isPerfectMatching {n : ℕ} {π : Equiv.Perm (Fin (2 * n))}
    (hπ : TauCeti.IsPerfectMatching π) : IsValidHatDeltaB π := by
  obtain ⟨hstep, hlab⟩ := (prop_ethiopian π).mpr hπ
  refine ⟨fun k _ ↦ ?_, fun p hp ↦ ?_⟩
  · simp_rw [← hstep]; exact deltaAStep_prefix_le π k
  · rw [← hlab p hp]; simp_rw [← hstep]
    have hlt := deltaALabel0_lt_stepHeight π (by rw [hstep]; exact hp)
    rw [dyck_stepHeight_of_down (deltaAPath π) (by simpa [deltaAPath_step, hstep] using hp)] at hlt
    simpa [deltaAPath_step] using hlt

theorem labeledDeltaA_eq_hatB_of_isPerfectMatching {n : ℕ} {π : Equiv.Perm (Fin (2 * n))}
    (hπ : TauCeti.IsPerfectMatching π) :
    labeledDeltaA π = toLabeledDyckPathHatB (isValidHatDeltaB_of_isPerfectMatching hπ) := by
  obtain ⟨hstep, hlab⟩ := (prop_ethiopian π).mpr hπ
  refine labeledDyckPath_ext ?_ fun i _ hi ↦ ?_
  · simp only [labeledDeltaA, deltaAPath_step, toLabeledDyckPathHatB, hatDeltaBPath_step]
    exact funext hstep
  · simp only [labeledDeltaA, toLabeledDyckPathHatB]
    exact hlab i (by simpa [toLabeledDyckPathHatB, hatDeltaBPath_step] using hi)

/-! ### Fairness, Proposition `p:ethiopian_order`, and Corollary `c:ethiopian_count` -/

/-- A permutation `π` is fair if Alice and Bob eat the same morsels regardless of who chooses
first (`arXiv1.tex:926`). -/
def IsFair {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) : Prop :=
  ∀ p : Fin (2 * n), ethiopianAlloc π p = bobFirstAlloc π p
theorem isFair_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    IsFair π ↔ ∀ p : Fin (2 * n), ethiopianAlloc π p = bobFirstAlloc π p := by rfl
instance instDecidableIsFair {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) : Decidable (IsFair π) :=
  decidable_of_iff (∀ p : Fin (2 * n), ethiopianAlloc π p = bobFirstAlloc π p) (isFair_def π).symm

/-- Deviation count `k` (`k`-fairness, `arXiv1.tex:972`): number of morsels Alice eats when going
first that Bob eats when Bob goes first. -/
def FairDeviationCount {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) : ℕ :=
  (Finset.univ.filter fun p : Fin (2 * n) ↦ ethiopianAlloc π p ≠ bobFirstAlloc π p).card / 2
theorem fairDeviationCount_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    FairDeviationCount π =
      (Finset.univ.filter fun p : Fin (2 * n) ↦
        ethiopianAlloc π p ≠ bobFirstAlloc π p).card / 2 := by rfl

theorem two_mul_fairDeviationCount {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    2 * FairDeviationCount π =
      (Finset.univ.filter fun p : Fin (2 * n) ↦ ethiopianAlloc π p ≠ bobFirstAlloc π p).card := by
  let S1 := Finset.univ.filter fun p : Fin (2 * n) ↦
    ethiopianAlloc π p = .alice ∧ bobFirstAlloc π p = .bob
  let S2 := Finset.univ.filter fun p : Fin (2 * n) ↦
    ethiopianAlloc π p = .bob ∧ bobFirstAlloc π p = .alice
  let S0 := Finset.univ.filter fun p : Fin (2 * n) ↦
    ethiopianAlloc π p = .alice ∧ bobFirstAlloc π p = .alice
  have hA1 : Finset.univ.filter (fun p ↦ ethiopianAlloc π p = .alice) = S0 ∪ S1 := by
    ext p; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases bobFirstAlloc π p <;> simp
  have hA2 : Finset.univ.filter (fun p ↦ bobFirstAlloc π p = .alice) = S0 ∪ S2 := by
    ext p; simp only [S0, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases ethiopianAlloc π p <;> simp
  have hd1 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have ha := (Finset.mem_filter.mp h1).2.2; have hb := (Finset.mem_filter.mp h2).2.2
    rw [ha] at hb; cases hb
  have hd2 : Disjoint S0 S2 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have ha := (Finset.mem_filter.mp h1).2.1; have hb := (Finset.mem_filter.mp h2).2.1
    rw [ha] at hb; cases hb
  have h12 : S1.card = S2.card := by
    have c1 := card_ethiopianAlloc_alice π; have c2 := card_bobFirstAlloc_alice π
    rw [hA1, Finset.card_union_of_disjoint hd1] at c1
    rw [hA2, Finset.card_union_of_disjoint hd2] at c2; omega
  have hne : (Finset.univ.filter fun p : Fin (2 * n) ↦
      ethiopianAlloc π p ≠ bobFirstAlloc π p) = S1 ∪ S2 := by
    ext p; simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h1 : ethiopianAlloc π p <;> cases h2 : bobFirstAlloc π p <;> simp
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 ↦ by
    have ha := (Finset.mem_filter.mp h1).2.1; have hb := (Finset.mem_filter.mp h2).2.1
    rw [ha] at hb; cases hb
  rw [fairDeviationCount_def, hne, Finset.card_union_of_disjoint hd12, h12]; omega

theorem fairDeviationCount_eq_zero_iff {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    FairDeviationCount π = 0 ↔ IsFair π := by
  have h := two_mul_fairDeviationCount π; rw [isFair_def]; constructor
  · intro h0 p; rw [h0, mul_zero] at h
    exact not_not.mp (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp h.symm)
      (Finset.mem_univ p))
  · intro hf
    have hem : (Finset.univ.filter fun p : Fin (2 * n) ↦
        ethiopianAlloc π p ≠ bobFirstAlloc π p) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p _ hc ↦ hc (hf p)
    rw [hem, Finset.card_empty] at h; omega

private lemma strictMono_eq_of_range_eq {n : ℕ} {f g : Fin n → Fin (2 * n)}
    (hf : StrictMono f) (hg : StrictMono g) (hr : Set.range f = Set.range g) : f = g := by
  suffices h : ∀ k (x : Fin n), x.val = k → f x = g x from funext fun x ↦ h x.val x rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro x hxk
    have hlt : ∀ z < x, f z = g z := fun z hz ↦ ih z.val (hxk ▸ hz) z rfl
    obtain ⟨j, hj⟩ : f x ∈ Set.range g := hr ▸ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ : g x ∈ Set.range f := hr.symm ▸ ⟨x, rfl⟩
    rcases lt_trichotomy j x with hjx | rfl | hxj
    · exfalso; exact hjx.ne (hf.injective (hj.symm.trans (hlt j hjx).symm)).symm
    · exact hj.symm
    · rcases lt_trichotomy i x with hix | rfl | hxi
      · exfalso; exact hix.ne (hg.injective (hi.symm.trans (hlt i hix))).symm
      · exact hi
      · exfalso; have h1 : f x < f i := hf hxi; have h2 : g x < g j := hg hxj
        rw [hi] at h1; rw [hj] at h2; exact lt_asymm h1 h2

/-- Remark (`arXiv1.tex:955`): `π` is fair iff Alice and Bob eat the same move sequences. -/
theorem isFair_iff_seq_eq {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    IsFair π ↔ aliceFirstAlicePos π = bobFirstAlicePos π ∧
      aliceFirstBobPos π = bobFirstBobPos π := by
  constructor
  · intro hf
    have hArange : Set.range (aliceFirstRevAlicePos π) = Set.range (bobFirstRevAlicePos π) := by
      ext p; rw [← mem_range_aliceFirstAlicePos_iff, ← ethiopianAlloc_eq_alice_iff,
        ← mem_range_bobFirstAlicePos_iff, ← bobFirstAlloc_eq_alice_iff, hf p]
    have hBrange : Set.range (fun r ↦ π (aliceFirstRevBobPos π r)) =
        Set.range (fun r ↦ π (bobFirstRevBobPos π r)) := by
      ext q; constructor
      · rintro ⟨r, rfl⟩
        have hb : bobFirstAlloc π (aliceFirstRevBobPos π r) = .bob := by
          rw [← hf, ethiopianAlloc_eq_bob_iff, mem_range_aliceFirstBobPos_iff]; exact ⟨r, rfl⟩
        rw [bobFirstAlloc_eq_bob_iff, mem_range_bobFirstBobPos_iff] at hb
        obtain ⟨s, hs⟩ := hb; exact ⟨s, by dsimp; rw [hs]⟩
      · rintro ⟨s, rfl⟩
        have hb : ethiopianAlloc π (bobFirstRevBobPos π s) = .bob := by
          rw [hf, bobFirstAlloc_eq_bob_iff, mem_range_bobFirstBobPos_iff]; exact ⟨s, rfl⟩
        rw [ethiopianAlloc_eq_bob_iff, mem_range_aliceFirstBobPos_iff] at hb
        obtain ⟨r, hr⟩ := hb; exact ⟨r, by dsimp; rw [hr]⟩
    have hrevA := strictMono_eq_of_range_eq (aliceFirstRevAlicePos_strictMono π)
      (bobFirstRevAlicePos_strictMono π) hArange
    have hrevB_pi := strictMono_eq_of_range_eq (pi_aliceFirstRevBobPos_strictMono π)
      (pi_bobFirstRevBobPos_strictMono π) hBrange
    refine ⟨funext fun m ↦ ?_, funext fun m ↦ ?_⟩
    · rw [aliceFirstAlicePos_def, bobFirstAlicePos_def, hrevA]
    · rw [aliceFirstBobPos_def, bobFirstBobPos_def]
      exact π.injective (congrFun hrevB_pi _)
  · rintro ⟨hA, _⟩ p
    have hiff : ethiopianAlloc π p = .alice ↔ bobFirstAlloc π p = .alice := by
      rw [ethiopianAlloc_eq_alice_iff, bobFirstAlloc_eq_alice_iff, hA]
    cases h1 : ethiopianAlloc π p <;> cases h2 : bobFirstAlloc π p <;> simp_all

private lemma isFair_iff_rev_alice_lt_bob {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    IsFair π ↔ ∀ r : Fin n, aliceFirstRevAlicePos π r < aliceFirstRevBobPos π r := by
  constructor
  · intro hf r; obtain ⟨hA, hB⟩ := (isFair_iff_seq_eq π).mp hf
    let m : Fin n := ⟨n - 1 - r.val, by omega⟩
    have hrm : (⟨n - 1 - m.val, by omega⟩ : Fin n) = r := Fin.ext (by dsimp [m]; omega)
    have hAm := congrFun hA m; have hBm := congrFun hB m
    rw [aliceFirstAlicePos_def, bobFirstAlicePos_def, hrm] at hAm
    rw [aliceFirstBobPos_def, bobFirstBobPos_def, hrm] at hBm
    rw [hAm, hBm]; exact bobFirstRevAlicePos_lt_bob π r
  · intro hlt
    have hind : ∀ r ≤ n, aliceFirstRem π r = bobFirstRem π r ∧
        ∀ rf : Fin n, rf.val < r →
          aliceFirstRevAlicePos π rf = bobFirstRevAlicePos π rf ∧
          aliceFirstRevBobPos π rf = bobFirstRevBobPos π rf := by
      intro r; induction r with
      | zero => intro _; exact ⟨by rw [aliceFirstRem_zero, bobFirstRem_zero],
          fun rf h ↦ absurd h (Nat.not_lt_zero _)⟩
      | succ r ih =>
        intro hr; obtain ⟨hrem, hprev⟩ := ih (Nat.le_of_succ_le hr)
        let rf : Fin n := ⟨r, hr⟩
        have hstep := aliceFirstReverseStep_spec π (aliceFirstRem π r)
          (aliceFirstRem_card_ge_two π rf)
        let a := aliceFirstRevAlicePos π rf; let b := aliceFirstRevBobPos π rf
        have ha_eq : a = (aliceFirstReverseStep π (aliceFirstRem π r)
            (aliceFirstRem_card_ge_two π rf)).1 := aliceFirstRevAlicePos_def π rf
        have hb_eq : b = (aliceFirstReverseStep π (aliceFirstRem π r)
            (aliceFirstRem_card_ge_two π rf)).2.1 := aliceFirstRevBobPos_def π rf
        have hab : a < b := hlt rf
        have ha_mem : a ∈ bobFirstRem π r := hrem ▸ aliceFirstRevAlicePos_mem π rf
        have hb_mem : b ∈ (bobFirstRem π r).erase a :=
          Finset.mem_erase.mpr ⟨hab.ne', hrem ▸ aliceFirstRevBobPos_mem π rf⟩
        have ha_min : ∀ q ∈ bobFirstRem π r, a ≤ q := fun q hq ↦ by
          rw [← hrem] at hq; by_cases hqb : q = b
          · exact hqb ▸ hab.le
          · have hq_er : q ∈ (aliceFirstRem π r).erase (aliceFirstReverseStep π
                (aliceFirstRem π r) (aliceFirstRem_card_ge_two π rf)).2.1 := by
              rw [← hb_eq]; exact Finset.mem_erase.mpr ⟨hqb, hq⟩
            rw [ha_eq]; exact hstep.2.2.2.1 q hq_er
        have hb_min : ∀ q ∈ (bobFirstRem π r).erase a, π b ≤ π q := fun q hq ↦ by
          rw [hb_eq]; exact hstep.2.2.1 q (hrem ▸ Finset.mem_of_mem_erase hq)
        have hbob := bobFirstReverseStep_eq_of_spec π (bobFirstRem_card_ge_two π rf)
          ha_mem ha_min hb_mem hb_min
        have ha' : bobFirstRevAlicePos π rf = a := by
          rw [bobFirstRevAlicePos_def]; exact congrArg Prod.fst hbob
        have hb' : bobFirstRevBobPos π rf = b := by
          rw [bobFirstRevBobPos_def]; exact congrArg (fun x ↦ x.2.1) hbob
        refine ⟨?_, fun rf' hlt' ↦ ?_⟩
        · change aliceFirstRem π (rf.val + 1) = bobFirstRem π (rf.val + 1)
          rw [aliceFirstRem_succ_eq, bobFirstRem_succ_eq, hrem, ha', hb']
          dsimp only [a, b, rf]; ext x; simp [Finset.mem_erase, and_left_comm]
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt') with h' | heq
          · exact hprev rf' h'
          · have hrf : rf' = rf := Fin.ext heq; subst hrf; exact ⟨ha'.symm, hb'.symm⟩
    have hA : aliceFirstAlicePos π = bobFirstAlicePos π := funext fun m ↦ by
      rw [aliceFirstAlicePos_def, bobFirstAlicePos_def]
      exact ((hind n le_rfl).2 ⟨n - 1 - m.val, by omega⟩ (by dsimp; omega)).1
    have hB : aliceFirstBobPos π = bobFirstBobPos π := funext fun m ↦ by
      rw [aliceFirstBobPos_def, bobFirstBobPos_def]
      exact ((hind n le_rfl).2 ⟨n - 1 - m.val, by omega⟩ (by dsimp; omega)).2
    exact (isFair_iff_seq_eq π).mpr ⟨hA, hB⟩

theorem isFair_iff_alice_lt_bob {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    IsFair π ↔ ∀ m : Fin n, aliceFirstAlicePos π m < aliceFirstBobPos π m := by
  rw [isFair_iff_rev_alice_lt_bob]; constructor
  · intro h m; rw [aliceFirstAlicePos_def, aliceFirstBobPos_def]; exact h _
  · intro h r; let m : Fin n := ⟨n - 1 - r.val, by omega⟩
    have hm := h m; rw [aliceFirstAlicePos_def, aliceFirstBobPos_def] at hm
    rwa [show (⟨n - 1 - m.val, by omega⟩ : Fin n) = r from Fin.ext (by dsimp [m]; omega)] at hm

/-- Proposition `p:ethiopian_order` (`arXiv1.tex:933`): `π` is fair if and only if `(δ̂^B(π), λ^B)`
is a valid labeled Dyck path. -/
theorem prop_ethiopian_order {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    IsFair π ↔ IsValidHatDeltaB π := by
  rw [isFair_iff_rev_alice_lt_bob, isValidHatDeltaB_def]; constructor
  · intro hlt; refine ⟨fun k _ ↦ ?_, fun p hp ↦ ?_⟩
    · simp_rw [hatDeltaBStep_eq_down_iff, hatDeltaBStep_eq_up_iff]
      rw [card_bij_pos π (fun q ↦ q.val < k) .bob, card_bij_pos π (fun q ↦ q.val < k) .alice]
      exact Finset.card_le_card fun r hr ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Nat.lt_trans (Fin.lt_def.mp (hlt r)) (Finset.mem_filter.mp hr).2⟩
    · rw [hatDeltaBStep_eq_down_iff, ethiopianAlloc_eq_bob_iff,
        mem_range_aliceFirstBobPos_iff] at hp
      obtain ⟨s, rfl⟩ := hp
      let p := aliceFirstRevBobPos π s
      simp_rw [hatDeltaBStep_eq_up_iff, hatDeltaBStep_eq_down_iff]
      rw [card_bij_pos π (· < p) .alice, card_bij_pos π (· < p) .bob, hatDeltaBLabel_eq_card_rev]
      let U1 := Finset.univ.filter fun t : Fin n ↦ aliceFirstRevBobPos π t < p
      let U2 := Finset.univ.filter fun t : Fin n ↦ p < aliceFirstRevBobPos π t ∧ t < s
      have hd : Disjoint U1 U2 := Finset.disjoint_left.mpr fun t h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
      have hsnot : s ∉ U1 ∪ U2 := fun h ↦ (Finset.mem_union.mp h).elim
        (fun h1 ↦ lt_irrefl p (Finset.mem_filter.mp h1).2)
        (fun h2 ↦ lt_irrefl p (Finset.mem_filter.mp h2).2.1)
      have hsub : insert s (U1 ∪ U2) ⊆
          Finset.univ.filter fun r : Fin n ↦ aliceFirstRevAlicePos π r < p := fun r hr ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_insert.mp hr).elim
          (fun h ↦ h ▸ hlt s) (fun h ↦ (Finset.mem_union.mp h).elim
            (fun h1 ↦ (hlt r).trans (Finset.mem_filter.mp h1).2)
            (fun h2 ↦ aliceFirstRevAlicePos_lt_bob_of_lt π (Finset.mem_filter.mp h2).2.2))⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hsnot, Finset.card_union_of_disjoint hd] at hle
      dsimp only [p, U1, U2] at *; omega
  · intro ⟨_, hlab⟩ s; by_contra hge
    have hbs : aliceFirstRevBobPos π s < aliceFirstRevAlicePos π s :=
      lt_of_le_of_ne (not_lt.mp hge) (aliceFirstRev_ne π s).symm
    have hp : hatDeltaBStep π (aliceFirstRevBobPos π s) = .down := by
      rw [hatDeltaBStep_eq_down_iff, ethiopianAlloc_eq_bob_iff, mem_range_aliceFirstBobPos_iff]
      exact ⟨s, rfl⟩
    have hlab_s := hlab (aliceFirstRevBobPos π s) hp
    simp_rw [hatDeltaBStep_eq_up_iff, hatDeltaBStep_eq_down_iff] at hlab_s
    rw [card_bij_pos π (· < aliceFirstRevBobPos π s) .alice,
      card_bij_pos π (· < aliceFirstRevBobPos π s) .bob, hatDeltaBLabel_eq_card_rev] at hlab_s
    dsimp only at hlab_s
    have hAeq : (Finset.univ.filter fun r : Fin n ↦
        aliceFirstRevAlicePos π r < aliceFirstRevBobPos π s) =
        Finset.univ.filter (· < s) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hr ↦ by_contra fun hrs ↦ not_lt_of_ge ((le_of_lt hbs).trans
          ((aliceFirstRevAlicePos_strictMono π).monotone (not_lt.mp hrs))) hr,
        fun hrs ↦ aliceFirstRevAlicePos_lt_bob_of_lt π hrs⟩
    have hsub : Finset.univ.filter (· < s) ⊆
        (Finset.univ.filter fun t : Fin n ↦ aliceFirstRevBobPos π t < aliceFirstRevBobPos π s) ∪
        (Finset.univ.filter fun t : Fin n ↦
          aliceFirstRevBobPos π s < aliceFirstRevBobPos π t ∧ t < s) := fun t ht ↦ by
      have hts := (Finset.mem_filter.mp ht).2
      have hne : aliceFirstRevBobPos π t ≠ aliceFirstRevBobPos π s :=
        fun heq ↦ hts.ne (aliceFirstRevBobPos_injective π heq)
      rcases lt_or_gt_of_ne hne with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, hts⟩)
    have hle' := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hAeq, card_lt_fin s] at hlab_s; rw [card_lt_fin s] at hle'; omega

/-- Every fixed-point-free involution is fair (`arXiv1.tex:927-928`). -/
theorem isFair_of_isPerfectMatching {n : ℕ} {π : Equiv.Perm (Fin (2 * n))}
    (hπ : TauCeti.IsPerfectMatching π) : IsFair π :=
  (prop_ethiopian_order π).mpr (isValidHatDeltaB_of_isPerfectMatching hπ)

end Papers.arxiv_2106_06021
