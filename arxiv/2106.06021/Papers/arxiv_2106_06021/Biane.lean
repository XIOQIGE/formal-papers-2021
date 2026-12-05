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

public import PaperLib.GroupTheory.Coxeter.InvolutionBruhat
public import Papers.arxiv_2106_06021.Motzkin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import all Papers.arxiv_2106_06021.Motzkin

/-!
# Biane's Bijection, Main Rank Identity, Weak Order, and Poset Examples

Formalizes Biane's bijection (`bianeEquiv`, `fpfBianeEquiv`), visible-inversion rank identities
(Theorem 1.1 and Corollary 1.2), Figure 2, weak-order covers (Figure 3), and Figure 1 dashed
Bruhat edges from Coopman–Hamaker (`arXiv:2106.06021v1`).
-/

public section

namespace Papers.arxiv_2106_06021

open Combinatorics Equiv Equiv.Perm
open TauCeti.BraidGroup (strand strandSucc transposition transposition_eq_swap
  transposition_apply_strand transposition_apply_strandSucc transposition_mul_self
  val_strand val_strandSucc strand_ne_strandSucc)

private lemma oneBasedLabel_eq {n : ℕ} (p : LabeledMotzkinPath n) (i : Fin n)
    (h : p.path.step i = .down) : p.oneBasedLabel i h = (p.label i h).val + 1 := rfl
private lemma fig2Label_val_eq (i : Fin 11) (h : fig2Path.step i = .down) : (fig2Label i h).val =
    if i = ⟨3, by decide⟩ then 1 else if i = ⟨8, by decide⟩ then 1 else 0 := by
  change ((if hi3 : i = ⟨3, by decide⟩ then (⟨1, by rw [hi3]; decide⟩ : Fin _)
    else if hi8 : i = ⟨8, by decide⟩ then ⟨1, by rw [hi8]; decide⟩
    else ⟨0, pos_stepHeight_of_down h⟩) : Fin _).val = _; split_ifs <;> rfl
private lemma labeling_heq {n : ℕ} {μ₁ : MotzkinPath n 0 0} (μ₂ : MotzkinPath n 0 0)
    (hpath : μ₁ = μ₂) {l₁ : MotzkinLabeling μ₁} {l₂ : MotzkinLabeling μ₂}
    (hval : ∀ i h₁ h₂, (l₁ i h₁).val = (l₂ i h₂).val) : l₁ ≍ l₂ := by
  cases hpath; exact heq_of_eq (funext fun i ↦ funext fun h ↦ Fin.ext (hval i h h))
private lemma label_val_of_eq {n : ℕ} {a b : LabeledMotzkinPath n} (h : a = b) (i : Fin n)
    (ha : a.path.step i = .down) (hb : b.path.step i = .down) :
    (a.label i ha).val = (b.label i hb).val := by subst h; rfl

/-! ### Section 1: Biane's bijection on involutions -/

/-- The Motzkin step at position `i` associated to an involution `σ`. -/
def bianeStep {n : ℕ} (σ : InvolutionBruhat n) (i : Fin n) : MotzkinStep :=
  if i < σ.val i then .up else if i = σ.val i then .level else .down
theorem bianeStep_def {n : ℕ} (σ : InvolutionBruhat n) (i : Fin n) : bianeStep σ i =
    if i < σ.val i then .up else if i = σ.val i then .level else .down := by rfl
private lemma bianeStep_lt_trich {n : ℕ} (σ : InvolutionBruhat n) (i : Fin n) :
    (bianeStep σ i = .up ↔ i < σ.val i) ∧ (bianeStep σ i = .level ↔ i = σ.val i) ∧
      (bianeStep σ i = .down ↔ σ.val i < i) := by
  rw [bianeStep_def]; rcases lt_trichotomy i (σ.val i) with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [← h]
  · simp [h, h.ne', h.not_gt]
@[simp] theorem bianeStep_eq_up_iff {n : ℕ} (σ : InvolutionBruhat n) (i : Fin n) :
    bianeStep σ i = .up ↔ i < σ.val i := (bianeStep_lt_trich σ i).1
@[simp] theorem bianeStep_eq_level_iff {n : ℕ} (σ : InvolutionBruhat n) (i : Fin n) :
    bianeStep σ i = .level ↔ i = σ.val i := (bianeStep_lt_trich σ i).2.1
@[simp] theorem bianeStep_eq_down_iff {n : ℕ} (σ : InvolutionBruhat n) (i : Fin n) :
    bianeStep σ i = .down ↔ σ.val i < i := (bianeStep_lt_trich σ i).2.2
theorem bianeStep_ne_down_iff {n : ℕ} (σ : InvolutionBruhat n) (i : Fin n) :
    bianeStep σ i ≠ .down ↔ i ≤ σ.val i := by simp

private def bianeOpenSet {n : ℕ} (σ : InvolutionBruhat n) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j.val < k ∧ k ≤ (σ.val j).val
private lemma mem_bianeOpenSet_iff {n : ℕ} (σ : InvolutionBruhat n) (k : ℕ) (j : Fin n) :
    j ∈ bianeOpenSet σ k ↔ j.val < k ∧ k ≤ (σ.val j).val := by simp [bianeOpenSet]
/-- Height of Biane's Motzkin path at `x`-coordinate `k`: number of open pairs crossing `k`. -/
def bianePrefixHeight {n : ℕ} (σ : InvolutionBruhat n) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ j.val < k ∧ k ≤ (σ.val j).val).card
theorem bianePrefixHeight_def {n : ℕ} (σ : InvolutionBruhat n) (k : ℕ) : bianePrefixHeight σ k =
    (Finset.univ.filter fun j : Fin n ↦ j.val < k ∧ k ≤ (σ.val j).val).card := by rfl
@[simp] theorem bianePrefixHeight_zero {n : ℕ} (σ : InvolutionBruhat n) :
    bianePrefixHeight σ 0 = 0 := by simp [bianePrefixHeight_def]
@[simp] theorem bianePrefixHeight_self {n : ℕ} (σ : InvolutionBruhat n) :
    bianePrefixHeight σ n = 0 := by
  rw [bianePrefixHeight_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun j _ h ↦ (σ.val j).isLt.not_ge h.2
private lemma mem_bianeOpenSet_succ_of_ne {n : ℕ} {σ : InvolutionBruhat n} {i j : Fin n}
    (hji : j ≠ i) : j ∈ bianeOpenSet σ (i.val + 1) ↔ j ∈ bianeOpenSet σ i.val ∧ j ≠ σ.val i := by
  simp only [mem_bianeOpenSet_iff]; have := Fin.val_ne_of_ne hji
  have h2 : (σ.val j).val = i.val ↔ j = σ.val i :=
    ⟨fun h ↦ by rw [← σ.involutive j, Fin.ext h], fun h ↦ by rw [h, σ.involutive i]⟩
  exact ⟨fun ⟨a, b⟩ ↦ ⟨⟨by omega, by omega⟩, fun h ↦ by rw [h2.mpr h] at b; omega⟩,
    fun ⟨⟨a, b⟩, c⟩ ↦ ⟨by omega, Nat.lt_of_le_of_ne b fun h ↦ (h2.not.mpr c) h.symm⟩⟩
private lemma bianeOpenSet_succ_of_up {n : ℕ} {σ : InvolutionBruhat n} {i : Fin n}
    (hi : i < σ.val i) : bianeOpenSet σ (i.val + 1) = insert i (bianeOpenSet σ i.val) ∧
      i ∉ bianeOpenSet σ i.val := by
  refine ⟨Finset.ext fun j ↦ ?_, fun h ↦ ((mem_bianeOpenSet_iff σ i.val i).mp h).1.false⟩
  rcases eq_or_ne j i with rfl | hji; · simp [mem_bianeOpenSet_iff, Fin.lt_def.mp hi]
  rw [Finset.mem_insert, mem_bianeOpenSet_succ_of_ne hji]
  exact ⟨(Or.inr ·.1), fun h ↦ ⟨h.resolve_left hji, fun e ↦ (Fin.lt_def.mp hi).asymm
    (e ▸ ((mem_bianeOpenSet_iff σ i.val j).mp (h.resolve_left hji)).1)⟩⟩
private lemma bianeOpenSet_succ_of_level {n : ℕ} {σ : InvolutionBruhat n} {i : Fin n}
    (hi : i = σ.val i) : bianeOpenSet σ (i.val + 1) = bianeOpenSet σ i.val := by
  ext j; rcases eq_or_ne j i with rfl | hji; · simp [mem_bianeOpenSet_iff, ← hi]
  rw [mem_bianeOpenSet_succ_of_ne hji, ← hi]; tauto
private lemma bianeOpenSet_succ_of_down {n : ℕ} {σ : InvolutionBruhat n} {i : Fin n}
    (hi : σ.val i < i) : bianeOpenSet σ i.val = insert (σ.val i) (bianeOpenSet σ (i.val + 1)) ∧
      σ.val i ∉ bianeOpenSet σ (i.val + 1) := by
  refine ⟨Finset.ext fun j ↦ ?_, fun h ↦ by
    have := ((mem_bianeOpenSet_iff σ (i.val + 1) (σ.val i)).mp h).2; rw [σ.involutive] at this
    omega⟩
  rcases eq_or_ne j i with rfl | hji; · simp [mem_bianeOpenSet_iff, hi.ne', hi.le]
  rw [Finset.mem_insert, mem_bianeOpenSet_succ_of_ne hji]
  exact ⟨fun h ↦ (eq_or_ne j (σ.val i)).imp id (⟨h, ·⟩), fun h ↦ h.elim (fun e ↦
    e ▸ (mem_bianeOpenSet_iff σ i.val _).mpr ⟨Fin.lt_def.mp hi, by rw [σ.involutive]⟩) And.left⟩
private lemma bianeStep_nextHeight {n : ℕ} (σ : InvolutionBruhat n) (i : Fin n) :
    (bianeStep σ i).nextHeight? (bianePrefixHeight σ i.val) =
      some (bianePrefixHeight σ (i.val + 1)) := by
  change (bianeStep σ i).nextHeight? (bianeOpenSet σ i.val).card =
    some (bianeOpenSet σ (i.val + 1)).card
  rcases lt_trichotomy i (σ.val i) with h | h | h
  · obtain ⟨e, hn⟩ := bianeOpenSet_succ_of_up h
    rw [(bianeStep_eq_up_iff σ i).mpr h, MotzkinStep.nextHeight?_up, e,
      Finset.card_insert_of_notMem hn]
  · rw [(bianeStep_eq_level_iff σ i).mpr h, MotzkinStep.nextHeight?_level,
      bianeOpenSet_succ_of_level h]
  · obtain ⟨e, hn⟩ := bianeOpenSet_succ_of_down h
    rw [(bianeStep_eq_down_iff σ i).mpr h, e, Finset.card_insert_of_notMem hn,
      MotzkinStep.nextHeight?_down_succ]

private def castStart {p j₁ j₂ l : ℕ} (h : j₁ = j₂) (ω : MotzkinPath p j₁ l) :
    MotzkinPath p j₂ l := h ▸ ω
private def bianePathAux {n : ℕ} (σ : InvolutionBruhat n) :
    ∀ m k : ℕ, k + m = n → MotzkinPath m (bianePrefixHeight σ k) 0
  | 0, k, h => castStart (by rw [show k = n from by omega, bianePrefixHeight_self]) (.nil 0)
  | m + 1, k, h => .cons (bianeStep σ ⟨k, by omega⟩) (bianeStep_nextHeight σ ⟨k, by omega⟩)
      (bianePathAux σ m (k + 1) (by omega))
private lemma bianePathAux_step {n : ℕ} (σ : InvolutionBruhat n) : ∀ (m k : ℕ) (h : k + m = n)
    (t : Fin m), (bianePathAux σ m k h).step t = bianeStep σ ⟨k + t.val, by omega⟩
  | 0, _, _, t => t.elim0
  | m + 1, k, h, t => Fin.cases rfl (fun t' ↦ by
      simp only [bianePathAux, MotzkinPath.step_cons_succ, bianePathAux_step]
      congr 1; ext; simp [Fin.val_succ]; omega) t
private lemma bianePathAux_height {n : ℕ} (σ : InvolutionBruhat n) : ∀ (m k : ℕ) (h : k + m = n)
    (t : Fin (m + 1)), (bianePathAux σ m k h).height t = bianePrefixHeight σ (k + t.val)
  | 0, k, h, t => by fin_cases t; simp [bianePathAux, castStart]
  | m + 1, k, h, t => Fin.cases rfl (fun t' ↦ by
      simp only [bianePathAux, MotzkinPath.height_cons_succ, bianePathAux_height]
      congr 1; simp [Fin.val_succ]; omega) t

/-- The Motzkin path `μ(σ)` associated to an involution `σ : InvolutionBruhat n`. -/
def bianePath {n : ℕ} (σ : InvolutionBruhat n) : MotzkinPath n 0 0 :=
  castStart (bianePrefixHeight_zero σ) (bianePathAux σ n 0 (zero_add n))
@[simp] theorem bianePath_step {n : ℕ} (σ : InvolutionBruhat n) (i : Fin n) :
    (bianePath σ).step i = bianeStep σ i := by
  have h : ∀ {j} (hj : j = 0) (ω : MotzkinPath n j 0), (castStart hj ω).step i = ω.step i :=
    fun hj _ ↦ by subst hj; rfl
  change (castStart (bianePrefixHeight_zero σ) (bianePathAux σ n 0 (zero_add n))).step i = _
  rw [h, bianePathAux_step]; congr 1; ext; simp
@[simp] theorem bianePath_height {n : ℕ} (σ : InvolutionBruhat n) (k : Fin (n + 1)) :
    (bianePath σ).height k = bianePrefixHeight σ k.val := by
  have h : ∀ {j} (hj : j = 0) (ω : MotzkinPath n j 0), (castStart hj ω).height k = ω.height k :=
    fun hj _ ↦ by subst hj; rfl
  change (castStart (bianePrefixHeight_zero σ) (bianePathAux σ n 0 (zero_add n))).height k = _
  rw [h, bianePathAux_height]; simp

private lemma card_filter_gt_lt_eq_openSet_filter {n : ℕ} (σ : InvolutionBruhat n) {i : Fin n}
    (hi : σ.val i < i) : (Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ.val j < σ.val i).card =
      ((bianeOpenSet σ i.val).filter (· < σ.val i)).card := by
  refine Finset.card_bij (fun j _ ↦ σ.val j) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ σ.val.injective h) fun u hu ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_bianeOpenSet_iff,
      σ.involutive j] at hj ⊢
    exact ⟨⟨Fin.lt_def.mp (hj.2.trans hi), Nat.le_of_lt (Fin.lt_def.mp hj.1)⟩, hj.2⟩
  · simp only [Finset.mem_filter, mem_bianeOpenSet_iff] at hu
    refine ⟨σ.val u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne
      (Fin.le_def.mpr hu.1.2) fun h ↦ hu.2.ne (by rw [← σ.involutive u, ← h]),
      by rw [σ.involutive u]; exact hu.2⟩, σ.involutive u⟩
private lemma card_filter_gt_lt_lt_stepHeight {n : ℕ} (σ : InvolutionBruhat n) {i : Fin n}
    (h : (bianePath σ).step i = .down) : (Finset.univ.filter fun j : Fin n ↦
      i < j ∧ σ.val j < σ.val i).card < stepHeight (bianePath σ) i := by
  rw [bianePath_step, bianeStep_eq_down_iff] at h
  rw [(stepHeight_of_down (μ := bianePath σ) (i := i) (by simp [h])).1, bianePath_height,
    Fin.val_castSucc, bianePrefixHeight_def]
  change (Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ.val j < σ.val i).card <
    (bianeOpenSet σ i.val).card
  rw [card_filter_gt_lt_eq_openSet_filter σ h]
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨σ.val i, (mem_bianeOpenSet_iff σ i.val (σ.val i)).mpr
      ⟨Fin.lt_def.mp h, by rw [σ.involutive]⟩, fun hm ↦ (Finset.mem_filter.mp hm).2.false⟩)

/-- Down-step labeling `λ(σ)` in Biane's bijection (`arXiv1.tex:332`). -/
def bianeLabel {n : ℕ} (σ : InvolutionBruhat n) : MotzkinLabeling (bianePath σ) :=
  fun i h ↦ ⟨(Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ.val j < σ.val i).card,
    card_filter_gt_lt_lt_stepHeight σ h⟩
@[simp] theorem bianeLabel_val {n : ℕ} (σ : InvolutionBruhat n) (i : Fin n)
    (h : (bianePath σ).step i = .down) : (bianeLabel σ i h).val =
      (Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ.val j < σ.val i).card := by rfl

private abbrev BianeInvState {n : ℕ} (μ : MotzkinPath n 0 0) (k : ℕ) (hk : k ≤ n) : Type :=
  { s : Finset (Fin n) × Perm (Fin n) //
    (∀ j ∈ s.1, j.val < k) ∧ s.1.card = μ.height ⟨k, Nat.lt_succ_of_le hk⟩ }
private lemma invol_mul_swap_of_fixed {n : ℕ} {f : Perm (Fin n)} (hf : Function.Involutive f)
    {u i : Fin n} (hu : f u = u) (hi : f i = i) : Function.Involutive (f * swap u i) := by
  intro x; simp only [Perm.mul_apply]
  rcases eq_or_ne x u with rfl | h1; · simp [swap_apply_left, hi, swap_apply_right, hu]
  rcases eq_or_ne x i with rfl | h2; · simp [swap_apply_right, hu, swap_apply_left, hi]
  simp [swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne (fun h ↦ h1 (f.injective
    (h.trans hu.symm))) (fun h ↦ h2 (f.injective (h.trans hi.symm))), hf x]
private def bianeInvRun {n : ℕ} (p : LabeledMotzkinPath n) :
    (k : ℕ) → (hk : k ≤ n) → BianeInvState p.path k hk
  | 0, _ => ⟨(∅, 1), by simp, by simp⟩
  | k + 1, hk =>
    let st := bianeInvRun p k (Nat.le_of_lt hk); let i : Fin n := ⟨k, hk⟩
    if hup : p.path.step i = .up then
      ⟨(insert i st.1.1, st.1.2), fun j hj ↦ (Finset.mem_insert.mp hj).elim
        (fun h ↦ h ▸ Nat.lt_succ_self _) fun h ↦ Nat.lt_succ_of_lt (st.2.1 j h),
        by rw [Finset.card_insert_of_notMem (fun h ↦ (st.2.1 i h).false), st.2.2]
           exact (stepHeight_of_up hup).2.symm⟩
    else if hlev : p.path.step i = .level then
      ⟨(st.1.1, st.1.2), fun j hj ↦ Nat.lt_succ_of_lt (st.2.1 j hj),
        by rw [st.2.2]; exact (stepHeight_of_level hlev).2.symm⟩
    else
      let hdn : p.path.step i = .down := by cases h : p.path.step i <;> simp_all
      let u := st.1.1.orderEmbOfFin (by rw [st.2.2, (stepHeight_of_down hdn).1]; rfl)
        (p.label i hdn)
      ⟨(st.1.1.erase u, st.1.2 * swap u i),
        fun j hj ↦ Nat.lt_succ_of_lt (st.2.1 j (Finset.mem_of_mem_erase hj)),
        by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ _ _), st.2.2]
           have := (stepHeight_of_down hdn).2
           change p.path.height i.castSucc - 1 = p.path.height i.succ; omega⟩
private def bianeDownElem {n : ℕ} (p : LabeledMotzkinPath n) {k : ℕ} (hk : k + 1 ≤ n)
    (hdn : p.path.step ⟨k, hk⟩ = .down) : Fin n :=
  (bianeInvRun p k (Nat.le_of_lt hk)).1.1.orderEmbOfFin
    (by rw [(bianeInvRun p k _).2.2, (stepHeight_of_down hdn).1]; rfl) (p.label ⟨k, hk⟩ hdn)
private lemma bianeDownElem_mem {n : ℕ} (p : LabeledMotzkinPath n) {k : ℕ} (hk : k + 1 ≤ n)
    (hdn : p.path.step ⟨k, hk⟩ = .down) :
    bianeDownElem p hk hdn ∈ (bianeInvRun p k (Nat.le_of_lt hk)).1.1 :=
  Finset.orderEmbOfFin_mem _ _ _
private lemma bianeInvRun_succ_up {n : ℕ} (p : LabeledMotzkinPath n) {k : ℕ} (hk : k + 1 ≤ n)
    (h : p.path.step ⟨k, hk⟩ = .up) :
    (bianeInvRun p (k + 1) hk).1.1 = insert ⟨k, hk⟩ (bianeInvRun p k (Nat.le_of_lt hk)).1.1 ∧
    (bianeInvRun p (k + 1) hk).1.2 = (bianeInvRun p k (Nat.le_of_lt hk)).1.2 := by
  dsimp only [bianeInvRun]; split_ifs; exact ⟨rfl, rfl⟩
private lemma bianeInvRun_succ_level {n : ℕ} (p : LabeledMotzkinPath n) {k : ℕ} (hk : k + 1 ≤ n)
    (h : p.path.step ⟨k, hk⟩ = .level) :
    (bianeInvRun p (k + 1) hk).1.1 = (bianeInvRun p k (Nat.le_of_lt hk)).1.1 ∧
    (bianeInvRun p (k + 1) hk).1.2 = (bianeInvRun p k (Nat.le_of_lt hk)).1.2 := by
  dsimp only [bianeInvRun]; split_ifs with h1
  · exact absurd (h1.symm.trans h) (by decide)
  · exact ⟨rfl, rfl⟩
private lemma bianeInvRun_succ_down {n : ℕ} (p : LabeledMotzkinPath n) {k : ℕ} (hk : k + 1 ≤ n)
    (h : p.path.step ⟨k, hk⟩ = .down) :
    (bianeInvRun p (k + 1) hk).1.1 =
      (bianeInvRun p k (Nat.le_of_lt hk)).1.1.erase (bianeDownElem p hk h) ∧
    (bianeInvRun p (k + 1) hk).1.2 =
      (bianeInvRun p k (Nat.le_of_lt hk)).1.2 * swap (bianeDownElem p hk h) ⟨k, hk⟩ := by
  dsimp only [bianeInvRun]; split_ifs with h1 h2
  · exact absurd (h1.symm.trans h) (by decide)
  · exact absurd (h2.symm.trans h) (by decide)
  · exact ⟨rfl, rfl⟩

private lemma bianeInvRun_spec {n : ℕ} (p : LabeledMotzkinPath n) :
    ∀ (k : ℕ) (hk : k ≤ n), let st := (bianeInvRun p k hk).1
      Function.Involutive st.2 ∧ (∀ j ∈ st.1, st.2 j = j) ∧
      (∀ j : Fin n, k ≤ j.val → st.2 j = j) ∧
      (∀ j : Fin n, j.val < k → j ∉ st.1 → (st.2 j).val < k)
  | 0, _ => ⟨fun _ ↦ rfl, fun _ h ↦ absurd h (Finset.notMem_empty _), fun _ _ ↦ rfl,
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
    obtain ⟨ih_inv, ih_open, ih_ge, ih_closed⟩ := bianeInvRun_spec p k (Nat.le_of_lt hk)
    rcases hs : p.path.step ⟨k, hk⟩ with _ | _ | _
    · obtain ⟨ho, hp⟩ := bianeInvRun_succ_up p hk hs
      refine ⟨hp ▸ ih_inv, fun j hj ↦ hp ▸ (Finset.mem_insert.mp (ho ▸ hj)).elim
          (fun h ↦ by rw [h]; exact ih_ge ⟨k, hk⟩ le_rfl) (ih_open j),
        fun j hj ↦ hp ▸ ih_ge j (Nat.le_of_succ_le hj), fun j hj hnot ↦ hp ▸ ?_⟩
      have hne : j ≠ ⟨k, hk⟩ := fun h ↦ hnot (ho ▸ h ▸ Finset.mem_insert_self _ _)
      exact Nat.lt_succ_of_lt (ih_closed j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj)
        (Fin.val_ne_of_ne hne)) fun h ↦ hnot (ho ▸ Finset.mem_insert_of_mem h))
    · obtain ⟨ho, hp⟩ := bianeInvRun_succ_level p hk hs
      refine ⟨hp ▸ ih_inv, fun j hj ↦ hp ▸ ih_open j (ho ▸ hj),
        fun j hj ↦ hp ▸ ih_ge j (Nat.le_of_succ_le hj), fun j hj hnot ↦ hp ▸ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | h2
      · exact Nat.lt_succ_of_lt (ih_closed j h1 (ho ▸ hnot))
      · obtain rfl : j = ⟨k, hk⟩ := Fin.ext h2; rw [ih_ge _ le_rfl]; exact Nat.lt_succ_self _
    · obtain ⟨ho, hp⟩ := bianeInvRun_succ_down p hk hs
      have hm : bianeDownElem p hk hs ∈ (bianeInvRun p k _).1.1 := Finset.orderEmbOfFin_mem _ _ _
      have hne (x : Fin n) : x ≠ bianeDownElem p hk hs → x ≠ ⟨k, hk⟩ →
          (bianeInvRun p (k + 1) hk).1.2 x = (bianeInvRun p k (Nat.le_of_lt hk)).1.2 x :=
        fun h1 h2 ↦ by rw [hp, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
      refine ⟨hp ▸ invol_mul_swap_of_fixed ih_inv (ih_open _ hm) (ih_ge ⟨k, hk⟩ le_rfl),
        fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj hnot ↦ ?_⟩
      · obtain ⟨hju, hjm⟩ := Finset.mem_erase.mp (ho ▸ hj)
        rw [hne j hju fun h ↦ ((bianeInvRun p k _).2.1 _ (h ▸ hjm)).false, ih_open j hjm]
      · rw [hne j (fun h ↦ ((bianeInvRun p k _).2.1 _ (h ▸ hm)).not_ge (Nat.le_of_succ_le hj))
          (fun h ↦ by rw [h] at hj; simp at hj), ih_ge j (Nat.le_of_succ_le hj)]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | h2
        · rcases eq_or_ne j (bianeDownElem p hk hs) with rfl | hju
          · rw [hp, Perm.mul_apply, swap_apply_left, ih_ge ⟨k, hk⟩ le_rfl]; simp
          · rw [hne j hju fun h ↦ (h ▸ h1).false]; exact Nat.lt_succ_of_lt
              (ih_closed j h1 fun h ↦ hnot (ho ▸ Finset.mem_erase.mpr ⟨hju, h⟩))
        · obtain rfl : j = ⟨k, hk⟩ := Fin.ext h2; rw [hp, Perm.mul_apply, swap_apply_right,
            ih_open _ hm]; exact Nat.lt_succ_of_lt ((bianeInvRun p k _).2.1 _ hm)

/-- Inverse of Biane's bijection, recovering an involution from a labeled Motzkin path. -/
def bianeInv (n : ℕ) (p : LabeledMotzkinPath n) : InvolutionBruhat n :=
  ⟨(bianeInvRun p n le_rfl).1.2, by ext x; simp [Perm.mul_apply, (bianeInvRun_spec p n le_rfl).1 x]⟩

private lemma card_filter_lt_orderEmbOfFin {n : ℕ} {S : Finset (Fin n)} {m : ℕ}
    (hm : S.card = m) (k : Fin m) : (S.filter (· < S.orderEmbOfFin hm k)).card = k.val := by
  have hmem : S.filter (· < S.orderEmbOfFin hm k) = (Finset.Iio k).image (S.orderEmbOfFin hm) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    refine ⟨fun ⟨hxS, hxk⟩ ↦ ?_, fun ⟨j, hj, e⟩ ↦ e ▸ ⟨Finset.orderEmbOfFin_mem _ _ j,
      (S.orderEmbOfFin hm).lt_iff_lt.mpr hj⟩⟩
    obtain ⟨j, rfl⟩ : x ∈ Set.range (S.orderEmbOfFin hm) :=
      (Finset.range_orderEmbOfFin S hm).symm ▸ Finset.mem_coe.mpr hxS
    exact ⟨j, (S.orderEmbOfFin hm).lt_iff_lt.mp hxk, rfl⟩
  rw [hmem, Finset.card_image_of_injective _ (S.orderEmbOfFin hm).injective, Fin.card_Iio]
private lemma card_filter_lt_inj {n : ℕ} {S : Finset (Fin n)} {x y : Fin n} (hx : x ∈ S)
    (hy : y ∈ S) (h : (S.filter (· < x)).card = (S.filter (· < y)).card) : x = y := by
  have hlt {a b : Fin n} (ha : a ∈ S) (hab : a < b) :
      (S.filter (· < a)).card < (S.filter (· < b)).card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hab⟩).mpr
      ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩, fun hm ↦ (Finset.mem_filter.mp hm).2.false⟩)
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact absurd h (hlt hx hxy).ne
  · rfl
  · exact absurd h.symm (hlt hy hyx).ne

private lemma bianeInvRun_step {n : ℕ} (p : LabeledMotzkinPath n) {m : ℕ} (hm : m + 1 ≤ n)
    {j : Fin n} :
    (j.val < m → j ∉ (bianeInvRun p m (Nat.le_of_lt hm)).1.1 →
      (bianeInvRun p (m + 1) hm).1.2 j = (bianeInvRun p m (Nat.le_of_lt hm)).1.2 j ∧
        j ∉ (bianeInvRun p (m + 1) hm).1.1) ∧
    (j ∈ (bianeInvRun p m (Nat.le_of_lt hm)).1.1 → j ∈ (bianeInvRun p (m + 1) hm).1.1 ∨
      (j ∉ (bianeInvRun p (m + 1) hm).1.1 ∧ (bianeInvRun p (m + 1) hm).1.2 j = ⟨m, hm⟩)) := by
  have hji (hj : j.val < m) : j ≠ ⟨m, hm⟩ := Fin.ne_of_lt (Fin.lt_def.mpr hj)
  rcases hs : p.path.step ⟨m, hm⟩ with _ | _ | _
  · obtain ⟨ho, hp⟩ := bianeInvRun_succ_up p hm hs
    exact ⟨fun hj hn ↦ ⟨hp ▸ rfl, fun h ↦ hn ((Finset.mem_insert.mp (ho ▸ h)).resolve_left
      (hji hj))⟩, fun hj ↦ Or.inl (ho ▸ Finset.mem_insert_of_mem hj)⟩
  · obtain ⟨ho, hp⟩ := bianeInvRun_succ_level p hm hs
    exact ⟨fun _ hn ↦ ⟨hp ▸ rfl, ho ▸ hn⟩, fun hj ↦ Or.inl (ho ▸ hj)⟩
  · obtain ⟨ho, hp⟩ := bianeInvRun_succ_down p hm hs
    refine ⟨fun hj hn ↦ ?_, fun hj ↦ ?_⟩
    · have hju : j ≠ bianeDownElem p hm hs := fun h ↦ hn (h ▸ bianeDownElem_mem p hm hs)
      exact ⟨by rw [hp, Perm.mul_apply, swap_apply_of_ne_of_ne hju (hji hj)],
        fun h ↦ hn (Finset.mem_of_mem_erase (ho ▸ h))⟩
    · rcases eq_or_ne j (bianeDownElem p hm hs) with rfl | hju
      · exact Or.inr ⟨ho ▸ Finset.notMem_erase _ _, by rw [hp, Perm.mul_apply, swap_apply_left,
          (bianeInvRun_spec p m (Nat.le_of_lt hm)).2.2.1 ⟨m, hm⟩ le_rfl]⟩
      · exact Or.inl (ho ▸ Finset.mem_erase.mpr ⟨hju, hj⟩)

private lemma bianeInvRun_future {n : ℕ} (p : LabeledMotzkinPath n) {k : ℕ} (hk : k ≤ n)
    {j : Fin n} : ∀ m (hm : m ≤ n), k ≤ m →
      (j.val < k → j ∉ (bianeInvRun p k hk).1.1 → (bianeInvRun p m hm).1.2 j =
        (bianeInvRun p k hk).1.2 j ∧ j ∉ (bianeInvRun p m hm).1.1) ∧
      (j ∈ (bianeInvRun p k hk).1.1 → j ∈ (bianeInvRun p m hm).1.1 ∨
        (j ∉ (bianeInvRun p m hm).1.1 ∧ k ≤ ((bianeInvRun p m hm).1.2 j).val)) := by
  intro m hm hkm; induction m, hkm using Nat.le_induction with
  | base => exact ⟨fun _ h ↦ ⟨rfl, h⟩, Or.inl⟩
  | succ m hkm ih =>
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_lt hm); refine ⟨fun hj hn ↦ ?_, fun hj ↦ ?_⟩
    · obtain ⟨h_p, h_n⟩ := ih1 hj hn
      have hst := (bianeInvRun_step p hm).1 (lt_of_lt_of_le hj hkm) h_n
      exact ⟨hst.1.trans h_p, hst.2⟩
    · rcases ih2 hj with hm_in | ⟨hm_out, hm_ge⟩
      · exact ((bianeInvRun_step p hm).2 hm_in).imp id fun ⟨h1, h2⟩ ↦ ⟨h1, h2 ▸ hkm⟩
      · have hst := (bianeInvRun_step p hm).1
          (lt_of_lt_of_le ((bianeInvRun p k hk).2.1 j hj) hkm) hm_out
        exact Or.inr ⟨hst.2, hst.1 ▸ hm_ge⟩

private lemma bianeInvRun_openSet_empty (n : ℕ) (p : LabeledMotzkinPath n) :
    (bianeInvRun p n le_rfl).1.1 = ∅ :=
  Finset.card_eq_zero.mp ((bianeInvRun p n le_rfl).2.2.trans
    ((congrArg p.path.height (Fin.ext rfl)).trans p.path.height_last))
private lemma bianeInvRun_openSet_eq {n : ℕ} (p : LabeledMotzkinPath n) (k : ℕ) (hk : k ≤ n) :
    (bianeInvRun p k hk).1.1 = bianeOpenSet (bianeInv n p) k := by
  ext j; rw [mem_bianeOpenSet_iff]
  refine ⟨fun hj ↦ ⟨(bianeInvRun p k hk).2.1 j hj, ?_⟩, fun ⟨hj1, hj2⟩ ↦ ?_⟩
  · rcases (bianeInvRun_future p hk n le_rfl hk).2 hj with hn | ⟨_, hge⟩
    · exact absurd ((bianeInvRun_openSet_empty n p) ▸ hn) (Finset.notMem_empty _)
    · exact hge
  · by_contra hnot; exact ((bianeInvRun_future p hk n le_rfl hk).1 hj1 hnot |>.1 ▸
      (bianeInvRun_spec p k hk).2.2.2 j hj1 hnot).not_ge hj2
private lemma bianeInv_apply_down {n : ℕ} (p : LabeledMotzkinPath n) {k : ℕ} (hk : k + 1 ≤ n)
    (hdn : p.path.step ⟨k, hk⟩ = .down) : (bianeInv n p).val ⟨k, hk⟩ = bianeDownElem p hk hdn := by
  obtain ⟨ho, hp⟩ := bianeInvRun_succ_down p hk hdn
  have hfix := (bianeInvRun_spec p k (Nat.le_of_lt hk)).2.1 _ (bianeDownElem_mem p hk hdn)
  have hnot : (⟨k, hk⟩ : Fin n) ∉ (bianeInvRun p (k + 1) hk).1.1 := fun hm ↦
    ((bianeInvRun p k (Nat.le_of_lt hk)).2.1 ⟨k, hk⟩ (Finset.mem_of_mem_erase (ho ▸ hm))).false
  change (bianeInvRun p n le_rfl).1.2 ⟨k, hk⟩ = _
  rw [((bianeInvRun_future p hk n le_rfl hk).1 (Nat.lt_succ_self k) hnot).1,
    hp, Perm.mul_apply, swap_apply_right, hfix]

/-- `bianeInv` is a right inverse to `σ ↦ ⟨bianePath σ, bianeLabel σ⟩`. -/
theorem bianeEquiv_bianeInv_right {n : ℕ} (p : LabeledMotzkinPath n) :
    (⟨bianePath (bianeInv n p), bianeLabel (bianeInv n p)⟩ : LabeledMotzkinPath n) = p := by
  set σ := bianeInv n p
  have hstep : bianePath σ = p.path := by
    apply MotzkinPath.step_injective; funext i; rcases i with ⟨k, hk⟩; rw [bianePath_step]
    cases hp : p.path.step ⟨k, hk⟩ with
    | up =>
      rcases (bianeInvRun_future p hk n le_rfl hk).2 ((bianeInvRun_succ_up p hk hp).1 ▸
          Finset.mem_insert_self _ _) with hm | ⟨_, h1⟩
      · exact absurd ((bianeInvRun_openSet_empty n p) ▸ hm) (Finset.notMem_empty _)
      · exact (bianeStep_eq_up_iff σ ⟨k, hk⟩).mpr (Fin.lt_def.mpr h1)
    | level =>
      obtain ⟨ho, hp'⟩ := bianeInvRun_succ_level p hk hp
      have hnot : (⟨k, hk⟩ : Fin n) ∉ (bianeInvRun p (k + 1) hk).1.1 := fun hm ↦
        ((bianeInvRun p k (Nat.le_of_lt hk)).2.1 ⟨k, hk⟩ (ho ▸ hm)).false
      rw [bianeStep_eq_level_iff]; exact Eq.symm (by
        change (bianeInvRun p n le_rfl).1.2 ⟨k, hk⟩ = ⟨k, hk⟩
        rw [((bianeInvRun_future p hk n le_rfl hk).1 (Nat.lt_succ_self k) hnot).1, hp',
          (bianeInvRun_spec p k (Nat.le_of_lt hk)).2.2.1 ⟨k, hk⟩ le_rfl])
    | down =>
      rw [bianeStep_eq_down_iff, bianeInv_apply_down p hk hp]
      exact Fin.lt_def.mpr ((bianeInvRun p k _).2.1 _ (bianeDownElem_mem p hk hp))
  refine LabeledMotzkinPath.ext hstep (labeling_heq p.path hstep fun ⟨k, hk⟩ h₁ h₂ ↦ ?_)
  have hdn_σ : σ.val ⟨k, hk⟩ < ⟨k, hk⟩ :=
    (bianeStep_eq_down_iff σ ⟨k, hk⟩).mp (bianePath_step σ ⟨k, hk⟩ ▸ h₁)
  rw [bianeLabel_val, card_filter_gt_lt_eq_openSet_filter σ hdn_σ,
    ← bianeInvRun_openSet_eq p k (Nat.le_of_lt hk), bianeInv_apply_down p hk h₂]
  exact card_filter_lt_orderEmbOfFin _ (p.label ⟨k, hk⟩ h₂)

private lemma biane_injective {n : ℕ} {τ σ : InvolutionBruhat n}
    (hp : bianePath τ = bianePath σ)
    (hl : ∀ i h₁ h₂, (bianeLabel τ i h₁).val = (bianeLabel σ i h₂).val) : τ = σ := by
  have hind : ∀ k ≤ n, bianeOpenSet τ k = bianeOpenSet σ k ∧
      ∀ x : Fin n, x.val < k → x ∉ bianeOpenSet τ k → τ.val x = σ.val x := by
    intro k hk; induction k with
    | zero => exact ⟨by ext j; simp [mem_bianeOpenSet_iff], fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨ih_open, ih_closed⟩ := ih (Nat.le_of_lt hk); let i : Fin n := ⟨k, hk⟩
      have hstep : bianeStep τ i = bianeStep σ i := by
        simpa [bianePath_step] using congrArg (·.step i) hp
      rcases lt_trichotomy i (τ.val i) with hlt | heq | hgt
      · have hσ := (bianeStep_eq_up_iff σ i).mp (hstep ▸ (bianeStep_eq_up_iff τ i).mpr hlt)
        refine ⟨by rw [(bianeOpenSet_succ_of_up hlt).1, (bianeOpenSet_succ_of_up hσ).1, ih_open],
          fun x hx hnot ↦ ?_⟩
        rcases eq_or_ne x i with rfl | hxi
        · exact absurd ((bianeOpenSet_succ_of_up hlt).1 ▸ Finset.mem_insert_self _ _) hnot
        have hxv : x.val ≠ k := Fin.val_ne_of_ne hxi
        exact ih_closed x (by omega) fun hm ↦
          hnot ((bianeOpenSet_succ_of_up hlt).1 ▸ Finset.mem_insert_of_mem hm)
      · have hσ := (bianeStep_eq_level_iff σ i).mp (hstep ▸ (bianeStep_eq_level_iff τ i).mpr heq)
        refine ⟨by rw [bianeOpenSet_succ_of_level heq, bianeOpenSet_succ_of_level hσ, ih_open],
          fun x hx hnot ↦ ?_⟩
        rcases eq_or_ne x i with rfl | hxi; · exact heq.symm.trans hσ
        have hxv : x.val ≠ k := Fin.val_ne_of_ne hxi
        exact ih_closed x (by omega) fun hm ↦ hnot (bianeOpenSet_succ_of_level heq ▸ hm)
      · have hσ := (bianeStep_eq_down_iff σ i).mp (hstep ▸ (bianeStep_eq_down_iff τ i).mpr hgt)
        have hcard := hl i (by simp [hgt]) (by simp [hσ])
        rw [bianeLabel_val, bianeLabel_val, card_filter_gt_lt_eq_openSet_filter τ hgt,
          card_filter_gt_lt_eq_openSet_filter σ hσ, ← ih_open] at hcard
        have hti := bianeOpenSet_succ_of_down hgt; have hsi := bianeOpenSet_succ_of_down hσ
        have heq_i : τ.val i = σ.val i := card_filter_lt_inj
          ((mem_bianeOpenSet_iff τ k _).mpr ⟨Fin.lt_def.mp hgt, by rw [τ.involutive]⟩)
          (ih_open ▸ (mem_bianeOpenSet_iff σ k _).mpr ⟨Fin.lt_def.mp hσ, by rw [σ.involutive]⟩)
          hcard
        refine ⟨by rw [← Finset.erase_insert hti.2, ← hti.1, ih_open, heq_i, hsi.1,
          Finset.erase_insert hsi.2], fun x hx hnot ↦ ?_⟩
        rcases eq_or_ne x i with rfl | hxi; · exact heq_i
        rcases eq_or_ne x (τ.val i) with rfl | hxτ; · rw [τ.involutive, heq_i, σ.involutive]
        have hxv : x.val ≠ k := Fin.val_ne_of_ne hxi
        exact ih_closed x (by omega) fun hm ↦
          hnot ((Finset.mem_insert.mp (hti.1 ▸ hm)).resolve_left hxτ)
  have hopen : bianeOpenSet τ n = ∅ := Finset.eq_empty_of_forall_notMem fun j hm ↦
    (τ.val j).isLt.not_ge ((mem_bianeOpenSet_iff τ n j).mp hm).2
  exact InvolutionBruhat.ext (Perm.ext fun x ↦ (hind n le_rfl).2 x x.isLt
    (hopen ▸ Finset.notMem_empty _))

/-- `bianeInv` is a left inverse to `σ ↦ ⟨bianePath σ, bianeLabel σ⟩`. -/
theorem bianeInv_bianeEquiv_left {n : ℕ} (σ : InvolutionBruhat n) :
    bianeInv n ⟨bianePath σ, bianeLabel σ⟩ = σ := by
  have h := bianeEquiv_bianeInv_right ⟨bianePath σ, bianeLabel σ⟩
  exact biane_injective (congrArg LabeledMotzkinPath.path h) (label_val_of_eq h)

/-- Biane's bijection `InvolutionBruhat n ≃ LabeledMotzkinPath n` (`arXiv1.tex:323-335`). -/
@[expose] def bianeEquiv (n : ℕ) : InvolutionBruhat n ≃ LabeledMotzkinPath n where
  toFun σ := ⟨bianePath σ, bianeLabel σ⟩; invFun := bianeInv n
  left_inv := bianeInv_bianeEquiv_left; right_inv := bianeEquiv_bianeInv_right
@[simp] theorem bianeEquiv_path {n : ℕ} (σ : InvolutionBruhat n) :
    (bianeEquiv n σ).path = bianePath σ := rfl
@[simp] theorem bianeEquiv_label {n : ℕ} (σ : InvolutionBruhat n) :
    (bianeEquiv n σ).label = bianeLabel σ := rfl
theorem bianeEquiv_label_val {n : ℕ} (σ : InvolutionBruhat n) (i : Fin n)
    (h : (bianeEquiv n σ).path.step i = .down) : ((bianeEquiv n σ).label i h).val =
      (Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ.val j < σ.val i).card := by rfl
theorem bianeEquiv_path_step {n : ℕ} (σ : InvolutionBruhat n) (i : Fin n) :
    (bianeEquiv n σ).path.step i = bianeStep σ i := by simp
@[simp] theorem bianeEquiv_oneBasedLabel {n : ℕ} (σ : InvolutionBruhat n) (i : Fin n)
    (h : (bianeEquiv n σ).path.step i = .down) : (bianeEquiv n σ).oneBasedLabel i h =
      (Finset.univ.filter fun j : Fin n ↦ i ≤ j ∧ σ.val j ≤ σ.val i).card := by
  rw [oneBasedLabel_eq, bianeEquiv_label_val]
  have hS : (Finset.univ.filter fun j : Fin n ↦ i ≤ j ∧ σ.val j ≤ σ.val i) =
      insert i (Finset.univ.filter fun j : Fin n ↦ i < j ∧ σ.val j < σ.val i) := by
    ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hij, hσji⟩ ↦ (eq_or_lt_of_le hij).elim (Or.inl ·.symm)
      fun hlt ↦ Or.inr ⟨hlt, lt_of_le_of_ne hσji fun heq ↦ hlt.ne' (σ.val.injective heq)⟩,
      fun h ↦ h.elim (· ▸ ⟨le_rfl, le_rfl⟩) fun ⟨a, b⟩ ↦ ⟨a.le, b.le⟩⟩
  rw [hS, Finset.card_insert_of_notMem (by simp)]

/-! ### Section 2: Fixed-point-free restriction to labeled Dyck paths -/

/-- The Motzkin path of an FPF involution has no level steps, hence is a Dyck path. -/
theorem isDyck_bianePath_toInvolutionBruhat {n : ℕ} (τ : FPFInvolutionBruhat n) :
    (bianePath (τ.toInvolutionBruhat n)).IsDyck := by
  rw [MotzkinPath.isDyck_iff]; intro i hi
  rw [bianePath_step, bianeStep_eq_level_iff,
    FPFInvolutionBruhat.toInvolutionBruhat_apply_val] at hi
  exact τ.isPerfectMatching.apply_ne i hi.symm

/-- An involution of `Fin (2 * n)` whose Biane path is a Dyck path is fixed-point-free. -/
theorem isPerfectMatching_of_isDyck_bianePath {n : ℕ} {σ : InvolutionBruhat (2 * n)}
    (hσ : (bianePath σ).IsDyck) : TauCeti.IsPerfectMatching σ.val := by
  rw [TauCeti.isPerfectMatching_iff]; refine ⟨σ.involutive, fun i hi ↦ ?_⟩
  have hne := (MotzkinPath.isDyck_iff (bianePath σ)).mp hσ i
  rw [bianePath_step] at hne; exact hne ((bianeStep_eq_level_iff σ i).mpr hi.symm)

private lemma fpfBianeEquiv_right_aux {n : ℕ} (p : LabeledDyckPath n)
    (hpm : TauCeti.IsPerfectMatching (bianeInv (2 * n) ⟨p.path.1, p.label⟩).val) :
    (⟨⟨bianePath ((⟨(bianeInv (2 * n) ⟨p.path.1, p.label⟩).val, hpm⟩ :
        FPFInvolutionBruhat n).toInvolutionBruhat n), isDyck_bianePath_toInvolutionBruhat _⟩,
      bianeLabel _⟩ : LabeledDyckPath n) = p := by
  set σ := bianeInv (2 * n) ⟨p.path.1, p.label⟩
  have hτ : (⟨σ.val, hpm⟩ : FPFInvolutionBruhat n).toInvolutionBruhat n = σ := by
    ext x; simp [FPFInvolutionBruhat.toInvolutionBruhat_apply_val]
  have h := bianeEquiv_bianeInv_right ⟨p.path.1, p.label⟩
  have hp : bianePath ((⟨σ.val, hpm⟩ : FPFInvolutionBruhat n).toInvolutionBruhat n) = p.path.1 := by
    rw [hτ]; exact congrArg LabeledMotzkinPath.path h
  refine LabeledDyckPath.ext (Subtype.ext hp) (labeling_heq p.path.1 hp fun i h₁ h₂ ↦ ?_)
  have h1 : (bianePath σ).step i = .down := by simpa [hτ] using h₁
  have hval : ∀ {a b : LabeledMotzkinPath (2 * n)}, a = b →
      ∀ i ha hb, (a.label i ha).val = (b.label i hb).val := by rintro a _ rfl; simp
  exact (by simp only [bianeLabel_val, hτ] :
    (bianeLabel _ i h₁).val = (bianeLabel σ i h1).val).trans (hval h i h1 h₂)

/-- Restriction of Biane's bijection to FPF involutions and labeled Dyck paths
(`arXiv1.tex:372-377, 450-454`). -/
@[expose] def fpfBianeEquiv (n : ℕ) : FPFInvolutionBruhat n ≃ LabeledDyckPath n where
  toFun τ := ⟨⟨bianePath (τ.toInvolutionBruhat n), isDyck_bianePath_toInvolutionBruhat τ⟩,
    bianeLabel (τ.toInvolutionBruhat n)⟩
  invFun p := ⟨(bianeInv (2 * n) ⟨p.path.1, p.label⟩).val,
    isPerfectMatching_of_isDyck_bianePath (by
      have h : bianePath (bianeInv (2 * n) ⟨p.path.1, p.label⟩) = p.path.1 :=
        congrArg LabeledMotzkinPath.path (bianeEquiv_bianeInv_right ⟨p.path.1, p.label⟩)
      rw [h]; exact p.path.2)⟩
  left_inv τ := by
    ext x; exact congrArg Fin.val ((DFunLike.congr_fun
      (congrArg InvolutionBruhat.val (bianeInv_bianeEquiv_left (τ.toInvolutionBruhat n))) x).trans
      (DFunLike.congr_fun (FPFInvolutionBruhat.toInvolutionBruhat_apply_val τ) x))
  right_inv p := by exact fpfBianeEquiv_right_aux p _
@[simp] theorem fpfBianeEquiv_path_coe {n : ℕ} (τ : FPFInvolutionBruhat n) :
    (fpfBianeEquiv n τ).path.1 = bianePath (τ.toInvolutionBruhat n) := rfl
@[simp] theorem fpfBianeEquiv_label {n : ℕ} (τ : FPFInvolutionBruhat n) :
    (fpfBianeEquiv n τ).label = bianeLabel (τ.toInvolutionBruhat n) := rfl

/-! ### Section 3: Class 1 / Class 2 visible inversions and main rank identity -/

/-- Class 1 visible inversions: `{(i, j) ∈ InvHat(σ) | i ≤ σ i}` (`arXiv1.tex:414`). -/
def visibleInversionsClass1 {n : ℕ} (σ : InvolutionBruhat n) : Finset (Fin n × Fin n) :=
  σ.val.visibleInversions.filter fun p ↦ p.1 ≤ σ.val p.1
theorem visibleInversionsClass1_def {n : ℕ} (σ : InvolutionBruhat n) : visibleInversionsClass1 σ =
    σ.val.visibleInversions.filter fun p ↦ p.1 ≤ σ.val p.1 := by rfl
@[simp] theorem mem_visibleInversionsClass1_iff {n : ℕ} (σ : InvolutionBruhat n)
    (p : Fin n × Fin n) : p ∈ visibleInversionsClass1 σ ↔
      p.1 < p.2 ∧ σ.val p.2 < σ.val p.1 ∧ σ.val p.2 ≤ p.1 ∧ p.1 ≤ σ.val p.1 := by
  rw [visibleInversionsClass1_def, Finset.mem_filter, mem_visibleInversions_iff]; tauto

/-- Class 2 visible inversions: `{(i, j) ∈ InvHat(σ) | σ i < i}` (`arXiv1.tex:421`). -/
def visibleInversionsClass2 {n : ℕ} (σ : InvolutionBruhat n) : Finset (Fin n × Fin n) :=
  σ.val.visibleInversions.filter fun p ↦ σ.val p.1 < p.1
theorem visibleInversionsClass2_def {n : ℕ} (σ : InvolutionBruhat n) : visibleInversionsClass2 σ =
    σ.val.visibleInversions.filter fun p ↦ σ.val p.1 < p.1 := by rfl
@[simp] theorem mem_visibleInversionsClass2_iff {n : ℕ} (σ : InvolutionBruhat n)
    (p : Fin n × Fin n) : p ∈ visibleInversionsClass2 σ ↔
      p.1 < p.2 ∧ σ.val p.2 < σ.val p.1 ∧ σ.val p.1 < p.1 := by
  rw [visibleInversionsClass2_def, Finset.mem_filter, mem_visibleInversions_iff]
  exact ⟨fun ⟨⟨a, b, _⟩, c⟩ ↦ ⟨a, b, c⟩, fun ⟨a, b, c⟩ ↦ ⟨⟨a, b, (b.trans c).le⟩, c⟩⟩

private lemma visibleInversions_disj_union {n : ℕ} (σ : InvolutionBruhat n) :
    Disjoint (visibleInversionsClass1 σ) (visibleInversionsClass2 σ) ∧
      visibleInversionsClass1 σ ∪ visibleInversionsClass2 σ = σ.val.visibleInversions := by
  refine ⟨Finset.disjoint_left.mpr fun p h1 h2 ↦
    not_lt_of_ge (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2, Finset.ext fun p ↦ ?_⟩
  simp only [visibleInversionsClass1_def, visibleInversionsClass2_def, Finset.mem_union,
    Finset.mem_filter]
  exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h,
    fun h ↦ (le_or_gt p.1 (σ.val p.1)).imp (⟨h, ·⟩) (⟨h, ·⟩)⟩

private lemma stepHeight_of_ne_down_eq {n : ℕ} (σ : InvolutionBruhat n) {i : Fin n}
    (hi : i ≤ σ.val i) : stepHeight (bianePath σ) i =
      (Finset.univ.filter fun u : Fin n ↦ u ≤ i ∧ i < σ.val u).card := by
  rcases eq_or_lt_of_le hi with heq | hlt
  · rw [(stepHeight_of_level (by simp [heq.symm] : (bianePath σ).step i = .level)).1,
      bianePath_height, Fin.val_castSucc, bianePrefixHeight_def]
    refine congrArg Finset.card (Finset.ext fun u ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.le, Nat.lt_of_le_of_ne h2 fun h ↦ by
      have : u = i := by rw [← σ.involutive u, Fin.ext h.symm, ← heq]
      omega⟩, fun ⟨h1, h2⟩ ↦ ⟨Nat.lt_of_le_of_ne h1 fun h ↦
        (by rw [Fin.ext h, ← heq] at h2; exact h2.false), h2.le⟩⟩
  · rw [(stepHeight_of_up (by simp [hlt] : (bianePath σ).step i = .up)).1,
      ← (stepHeight_of_up (by simp [hlt] : (bianePath σ).step i = .up)).2, bianePath_height,
      Fin.val_succ, bianePrefixHeight_def]
    refine congrArg Finset.card (Finset.ext fun u ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]; omega

/-- Class 1 visible inversions match the sum of heights of up and level steps (`arXiv1.tex:419`). -/
theorem visibleInversionsClass1_card_eq {n : ℕ} (σ : InvolutionBruhat n) :
    (visibleInversionsClass1 σ).card = ∑ i ∈ Finset.univ.filter
      (fun i : Fin n ↦ (bianePath σ).step i ≠ .down), stepHeight (bianePath σ) i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := visibleInversionsClass1 σ)
    (t := Finset.univ.filter (fun i : Fin n ↦ (bianePath σ).step i ≠ .down)) fun ⟨i, j⟩ hp ↦
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [(mem_visibleInversionsClass1_iff σ (i, j)).mp (Finset.mem_coe.mp hp) |>.2.2.2]⟩)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hii : i ≤ σ.val i := by
    simpa [bianePath_step, bianeStep_ne_down_iff] using (Finset.mem_filter.mp hi).2
  rw [stepHeight_of_ne_down_eq σ hii]
  refine Finset.card_bij (fun p _ ↦ σ.val p.2) (fun ⟨i', j⟩ hp ↦ ?_)
    (fun _ h1 _ h2 h ↦ Prod.ext ((Finset.mem_filter.mp h1).2.trans
      (Finset.mem_filter.mp h2).2.symm) (σ.val.injective h)) fun u hu ↦ ?_
  · obtain ⟨hp1, rfl⟩ := Finset.mem_filter.mp hp; rw [mem_visibleInversionsClass1_iff] at hp1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1.2.2.1, by rw [σ.involutive j]; exact hp1.1⟩
  · obtain ⟨_, hu1, hu2⟩ := Finset.mem_filter.mp hu
    refine ⟨(i, σ.val u), Finset.mem_filter.mpr ⟨?_, rfl⟩, σ.involutive u⟩
    rw [mem_visibleInversionsClass1_iff, σ.involutive u]
    exact ⟨hu2, lt_of_le_of_ne (hu1.trans hii) fun heq ↦
      (by rw [show σ.val u = i by rw [heq, σ.involutive i]] at hu2; exact hu2.false), hu1, hii⟩

/-- Class 2 visible inversions match the sum of `λ_i - 1` over down steps (`arXiv1.tex:428`). -/
theorem visibleInversionsClass2_card_eq {n : ℕ} (σ : InvolutionBruhat n) :
    (visibleInversionsClass2 σ).card = ∑ i ∈ Finset.univ.filter
      (fun i : Fin n ↦ (bianePath σ).step i = .down), statHStep (bianeEquiv n σ) i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := visibleInversionsClass2 σ)
    (t := Finset.univ.filter (fun i : Fin n ↦ (bianePath σ).step i = .down)) fun ⟨i, j⟩ hp ↦
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [(mem_visibleInversionsClass2_iff σ (i, j)).mp (Finset.mem_coe.mp hp) |>.2.2]⟩)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hd : (bianePath σ).step i = .down := (Finset.mem_filter.mp hi).2
  have hii : σ.val i < i := by simpa [bianePath_step, bianeStep_eq_down_iff] using hd
  rw [statHStep_of_down _ (by simpa using hd), bianeEquiv_label_val]
  refine Finset.card_bij (fun p _ ↦ p.2) (fun ⟨i', j⟩ hp ↦ ?_)
    (fun _ h1 _ h2 h ↦ Prod.ext ((Finset.mem_filter.mp h1).2.trans
      (Finset.mem_filter.mp h2).2.symm) h) fun j hj ↦ ?_
  · obtain ⟨hp1, rfl⟩ := Finset.mem_filter.mp hp; rw [mem_visibleInversionsClass2_iff] at hp1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1.1, hp1.2.1⟩
  · obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hj
    exact ⟨(i, j), Finset.mem_filter.mpr
      ⟨(mem_visibleInversionsClass2_iff σ (i, j)).mpr ⟨h1, h2, hii⟩, rfl⟩, rfl⟩

/-- Main rank identity (`arXiv1.tex:430`): `H(φ(σ)) = ellHat(σ)`. -/
theorem statH_bianeEquiv_eq_ellHat {n : ℕ} (σ : InvolutionBruhat n) :
    statH (bianeEquiv n σ) = σ.ellHat := by
  obtain ⟨hdisj, hunion⟩ := visibleInversions_disj_union σ
  rw [statH_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ (bianePath σ).step i = .down), add_comm,
    InvolutionBruhat.ellHat_eq_card_visibleInversions, ← hunion,
    Finset.card_union_of_disjoint hdisj, visibleInversionsClass1_card_eq,
    visibleInversionsClass2_card_eq]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i hi ↦
    statHStep_of_ne_down _ (by simpa using (Finset.mem_filter.mp hi).2))

/-- FPF rank shift (`arXiv1.tex:452`): `H(φ(τ)) = ellHatFPF(τ) + n`. -/
theorem ellHatFPF_eq_statH_sub {n : ℕ} (τ : FPFInvolutionBruhat n) :
    statH (bianeEquiv (2 * n) (τ.toInvolutionBruhat n)) = τ.ellHatFPF + n := by
  rw [statH_bianeEquiv_eq_ellHat, ← τ.ellHat_sub_n_eq_ellHatFPF]
  have heq := ellHatFPF_add_cycCount_eq_ellHat τ.involutive
  rw [cycCount_eq_of_isPerfectMatching τ.isPerfectMatching] at heq
  rw [InvolutionBruhat.ellHat_def, FPFInvolutionBruhat.toInvolutionBruhat_apply_val]; omega

/-- Theorem 1.1 (`t:main`, `arXiv1.tex:171-174`): `∑ μ, H[μ; q] = R_{I_n}(q)`. -/
theorem sum_polyH_eq_sum_ellHat (n : ℕ) {R : Type*} [CommSemiring R] (q : R) :
    (∑ μ : MotzkinPath n 0 0, polyH μ q) = ∑ σ : InvolutionBruhat n, q ^ σ.ellHat := by
  let e : (Σ μ : MotzkinPath n 0 0, MotzkinLabeling μ) ≃ LabeledMotzkinPath n :=
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun p ↦ ⟨p.path, p.label⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  simp_rw [polyH_def]
  rw [← Fintype.sum_sigma (f := fun x : Σ μ : MotzkinPath n 0 0, MotzkinLabeling μ ↦
    q ^ statH ⟨x.1, x.2⟩)]
  refine Fintype.sum_equiv (e.trans (bianeEquiv n).symm) _ _ fun ⟨μ, lam⟩ ↦ ?_
  have h := statH_bianeEquiv_eq_ellHat ((bianeEquiv n).symm ⟨μ, lam⟩)
  rw [(bianeEquiv n).apply_symm_apply ⟨μ, lam⟩] at h; exact congrArg (q ^ ·) h

/-- Corollary 1.2 (`c:watson`, `arXiv1.tex:181-187`):
`∑ δ ∈ D_{2n}, H[δ; q] = q ^ n * R_{I^{FPF}_{2n}}(q)`. -/
theorem sum_dyck_polyH_eq_sum_ellHatFPF (n : ℕ) {R : Type*} [CommSemiring R] (q : R) :
    (∑ δ : DyckPath (2 * n) 0 0, polyH δ.1 q) =
      q ^ n * ∑ τ : FPFInvolutionBruhat n, q ^ τ.ellHatFPF := by
  let e : (Σ δ : DyckPath (2 * n) 0 0, MotzkinLabeling δ.1) ≃ LabeledDyckPath n :=
    ⟨fun x ↦ ⟨x.1, x.2⟩, fun p ↦ ⟨p.path, p.label⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  simp_rw [polyH_def]
  rw [← Fintype.sum_sigma (f := fun x : Σ δ : DyckPath (2 * n) 0 0, MotzkinLabeling δ.1 ↦
    q ^ statH ⟨x.1.1, x.2⟩), Finset.mul_sum]
  refine Fintype.sum_equiv (e.trans (fpfBianeEquiv n).symm) _ _ fun ⟨δ, lam⟩ ↦ ?_
  have happ := (fpfBianeEquiv n).apply_symm_apply ⟨δ, lam⟩
  have h1 : (bianeEquiv (2 * n) (((fpfBianeEquiv n).symm ⟨δ, lam⟩).toInvolutionBruhat n)).path =
      δ.1 := congrArg (fun p : LabeledDyckPath n ↦ p.path.1) happ
  have hval : ∀ {a b : LabeledDyckPath n}, a = b →
      ∀ i ha hb, (a.label i ha).val = (b.label i hb).val := by rintro a _ rfl; simp
  have hs : bianeEquiv (2 * n) (((fpfBianeEquiv n).symm ⟨δ, lam⟩).toInvolutionBruhat n) =
      ⟨δ.1, lam⟩ := LabeledMotzkinPath.ext h1 (labeling_heq δ.1 h1 (hval happ))
  have h := ellHatFPF_eq_statH_sub ((fpfBianeEquiv n).symm ⟨δ, lam⟩)
  rw [hs] at h; simp only [Equiv.trans_apply, Equiv.coe_fn_mk, e]; rw [h, add_comm, pow_add]

/-! ### Section 4: Figure 2 example (`arXiv1.tex:381-405, 439-443`) -/

/-- The involution `σ = (0 9)(1 3)(4 8)(5 10)` (0-based `Fin 11`) of Figure 2. -/
def fig2Sigma : InvolutionBruhat 11 := ⟨swap 0 9 * swap 1 3 * swap 4 8 * swap 5 10, by decide⟩
theorem fig2Sigma_val : fig2Sigma.val = swap 0 9 * swap 1 3 * swap 4 8 * swap 5 10 := by rfl

/-- Biane's bijection maps `fig2Sigma` to `⟨fig2Path, fig2Label⟩` (`arXiv1.tex:381-405`). -/
theorem bianeEquiv_fig2Sigma : bianeEquiv 11 fig2Sigma = ⟨fig2Path, fig2Label⟩ := by
  have hpath : bianePath fig2Sigma = fig2Path := by
    apply MotzkinPath.step_injective; funext i
    rw [bianePath_step, bianeStep_def, fig2Sigma_val]; fin_cases i <;> decide
  refine LabeledMotzkinPath.ext hpath (labeling_heq fig2Path hpath fun i h₁ h₂ ↦ ?_)
  fin_cases i <;> first
    | exact absurd h₁ (by rw [bianePath_step, bianeStep_def, fig2Sigma_val]; decide)
    | (change (bianeLabel fig2Sigma _ h₁).val = (fig2Label _ h₂).val
       rw [bianeLabel_val, fig2Label_val_eq, fig2Sigma_val]; decide)

/-- Class 1 and Class 2 counts and `ellHat` for Figure 2 (`arXiv1.tex:439-443`). -/
theorem fig2Sigma_class_cards_and_ellHat :
    (visibleInversionsClass1 fig2Sigma).card = 16 ∧
      (visibleInversionsClass2 fig2Sigma).card = 2 ∧ fig2Sigma.ellHat = 18 := by
  have hell : fig2Sigma.ellHat = 18 := by
    rw [← statH_bianeEquiv_eq_ellHat, bianeEquiv_fig2Sigma]; exact (fig2_motzkin_witness (0 : ℕ)).1
  have hc2 : (visibleInversionsClass2 fig2Sigma).card = 2 := by
    have hp : bianePath fig2Sigma = fig2Path :=
      congrArg LabeledMotzkinPath.path bianeEquiv_fig2Sigma
    rw [visibleInversionsClass2_card_eq, bianeEquiv_fig2Sigma, hp, Finset.sum_filter,
      Fin.sum_univ_succ]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero]; rfl
  obtain ⟨hdisj, hunion⟩ := visibleInversions_disj_union fig2Sigma
  have hsum : (visibleInversionsClass1 fig2Sigma).card +
      (visibleInversionsClass2 fig2Sigma).card = 18 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion,
      ← InvolutionBruhat.ellHat_eq_card_visibleInversions, hell]
  exact ⟨by omega, hc2, hell⟩

/-! ### Section 5: Weak order on involutions, Figure 3, and Figure 1 -/

/-- Weak-order covering relation `τ ⋖_W σ` on `InvolutionBruhat n` (`arXiv1.tex:467-468`). -/
def InvolutionWeakCover {n : ℕ} (τ σ : InvolutionBruhat n) : Prop :=
  ∃ i : Fin (n - 1), ¬ (TauCeti.permCoxeterSystem n).IsRightDescent τ.val i ∧
    σ.val = if transposition i * τ.val = τ.val * transposition i then τ.val * transposition i
      else transposition i * τ.val * transposition i
theorem involutionWeakCover_def {n : ℕ} (τ σ : InvolutionBruhat n) : InvolutionWeakCover τ σ ↔
    ∃ i : Fin (n - 1), ¬ (TauCeti.permCoxeterSystem n).IsRightDescent τ.val i ∧
      σ.val = if transposition i * τ.val = τ.val * transposition i then τ.val * transposition i
        else transposition i * τ.val * transposition i := Iff.rfl

/-- Weak order `≤_W` on `InvolutionBruhat n`, defined as the reflexive-transitive closure of
`InvolutionWeakCover`. -/
def InvolutionWeakLE {n : ℕ} (τ σ : InvolutionBruhat n) : Prop :=
  Relation.ReflTransGen InvolutionWeakCover τ σ
theorem involutionWeakLE_def {n : ℕ} (τ σ : InvolutionBruhat n) :
    InvolutionWeakLE τ σ ↔ Relation.ReflTransGen InvolutionWeakCover τ σ := Iff.rfl

private lemma strand_lt_strandSucc {n : ℕ} (i : Fin (n - 1)) : strand i < strandSucc i :=
  Fin.lt_def.mpr (by rw [val_strand, val_strandSucc]; omega)
private lemma transposition_apply_ne {n : ℕ} (i : Fin (n - 1)) {x : Fin n}
    (ha : x ≠ strand i) (hb : x ≠ strandSucc i) : transposition i x = x := by
  rw [transposition_eq_swap, swap_apply_of_ne_of_ne ha hb]
private lemma val_transposition {n : ℕ} (i : Fin (n - 1)) (x : Fin n) :
    (transposition i x).val = if x = strand i then (strand i).val + 1
      else if x = strandSucc i then (strand i).val else x.val := by
  have := val_strand i; have := val_strandSucc i
  rcases eq_or_ne x (strand i) with rfl | h1; · simp [transposition_apply_strand]
  rcases eq_or_ne x (strandSucc i) with rfl | h2; · simp [h1, transposition_apply_strandSucc]
  simp [h1, h2, transposition_apply_ne i h1 h2]
private lemma lt_iff_lt_transposition {n : ℕ} {i : Fin (n - 1)} {x y : Fin n} (hxy : x < y) :
    transposition i x < transposition i y ↔ ¬ (x = strand i ∧ y = strandSucc i) := by
  simp only [Fin.lt_def, val_transposition] at hxy ⊢
  have := val_strand i; have := val_strandSucc i; split_ifs <;> simp_all [Fin.ext_iff] <;> omega
private lemma transposition_lt_iff_of_ne {n : ℕ} (i : Fin (n - 1)) {u v : Fin n}
    (ha : v ≠ strand i) (hb : v ≠ strandSucc i) : transposition i u < v ↔ u < v := by
  simp only [Fin.lt_def, val_transposition]; have := val_strand i; have := val_strandSucc i
  have := Fin.val_ne_of_ne ha; have := Fin.val_ne_of_ne hb
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega
private lemma commute_transposition_iff_fix {n : ℕ} {τ : InvolutionBruhat n} {i : Fin (n - 1)}
    (hnd : ¬ (TauCeti.permCoxeterSystem n).IsRightDescent τ.val i) :
    transposition i * τ.val = τ.val * transposition i ↔
      τ.val (strand i) = strand i ∧ τ.val (strandSucc i) = strandSucc i := by
  rw [TauCeti.isRightDescent_permCoxeterSystem_iff] at hnd
  have hlt : τ.val (strand i) < τ.val (strandSucc i) :=
    lt_of_le_of_ne (not_lt.mp hnd) (τ.val.injective.ne (strand_ne_strandSucc i))
  refine ⟨fun hc ↦ ?_, fun ⟨ha, hb⟩ ↦ by
    ext x; simp only [Perm.mul_apply]
    rcases eq_or_ne x (strand i) with rfl | h1; · simp [transposition_apply_strand, ha, hb]
    rcases eq_or_ne x (strandSucc i) with rfl | h2; · simp [transposition_apply_strandSucc, ha, hb]
    simp [transposition_apply_ne i h1 h2, transposition_apply_ne i
      (fun h ↦ h1 (τ.val.injective (h.trans ha.symm)))
      (fun h ↦ h2 (τ.val.injective (h.trans hb.symm)))]⟩
  have ha : transposition i (τ.val (strand i)) = τ.val (strandSucc i) := by
    simpa [Perm.mul_apply, transposition_apply_strand] using DFunLike.congr_fun hc (strand i)
  have hlt' : τ.val (strand i) < transposition i (τ.val (strand i)) := ha ▸ hlt
  have hfa : τ.val (strand i) = strand i := by
    by_contra hne; simp only [Fin.lt_def, val_transposition, hne, ↓reduceIte] at hlt'
    have := val_strand i; have := val_strandSucc i; split_ifs at hlt' <;> simp_all [Fin.ext_iff]
  exact ⟨hfa, by rw [← ha, hfa, transposition_apply_strand]⟩

/-- Every weak-order cover `τ ⋖_W σ` satisfies `τ < σ` in Bruhat order and increases `ellHat` by 1
(`arXiv1.tex:468`). -/
theorem InvolutionWeakCover.lt_and_ellHat {n : ℕ} {τ σ : InvolutionBruhat n}
    (h : InvolutionWeakCover τ σ) : τ < σ ∧ σ.ellHat = τ.ellHat + 1 := by
  obtain ⟨i, hnd, hσ⟩ := h; set cs := TauCeti.permCoxeterSystem n; set s := transposition i
  have hs : cs.simple i = s := TauCeti.permCoxeterSystem_simple i
  have hlen1 : cs.length (τ.val * s) = cs.length τ.val + 1 := hs ▸ cs.not_isRightDescent_iff.mp hnd
  have hstep1 : cs.BruhatStep τ.val (τ.val * s) :=
    hs ▸ cs.bruhatStep_mul_simple i (by rw [hs]; omega)
  have hlt : τ.val (strand i) < τ.val (strandSucc i) := lt_of_le_of_ne (not_lt.mp
    (mt (TauCeti.isRightDescent_permCoxeterSystem_iff ..).mpr hnd))
    (τ.val.injective.ne (strand_ne_strandSucc i))
  obtain ⟨m, hm⟩ := Equiv.Perm.even_card_inversions_add_cycCount_of_involutive τ.involutive
  rw [Finset.inversions_univ, ← TauCeti.permCoxeterSystem_length_eq_card_inversion] at hm
  change cs.length τ.val + τ.val.cycCount = m + m at hm
  have hfin (hl : cs.length σ.val + σ.val.cycCount = cs.length τ.val + τ.val.cycCount + 2) :
      σ.ellHat = τ.ellHat + 1 := by
    rw [InvolutionBruhat.ellHat_def, InvolutionBruhat.ellHat_def, ellHat_def, ellHat_def]
    change (cs.length σ.val + σ.val.cycCount) / 2 = (cs.length τ.val + τ.val.cycCount) / 2 + 1
    omega
  split_ifs at hσ with hc
  · obtain ⟨ha, hb⟩ := (commute_transposition_iff_fix hnd).mp hc
    have hcyc : σ.val.cycPairs = insert (strand i, strandSucc i) τ.val.cycPairs := by
      ext ⟨x, y⟩; simp only [Finset.mem_insert, mem_cycPairs_iff, hσ, Perm.mul_apply, Prod.mk.injEq]
      rcases eq_or_ne x (strand i) with rfl | h1
      · rw [transposition_apply_strand, hb, ha]; exact ⟨fun ⟨_, hy⟩ ↦ Or.inl ⟨rfl, hy.symm⟩,
          fun h ↦ h.elim (fun ⟨_, hy⟩ ↦ by subst hy; exact ⟨strand_lt_strandSucc i, rfl⟩)
            (fun h ↦ absurd h.2 h.1.ne)⟩
      rcases eq_or_ne x (strandSucc i) with rfl | h2
      · rw [transposition_apply_strandSucc, ha, hb]
        exact ⟨fun ⟨a, b⟩ ↦ ((b ▸ a).trans (strand_lt_strandSucc i)).false.elim,
          fun h ↦ h.elim (absurd ·.1 h1) (fun h ↦ absurd h.2 h.1.ne)⟩
      rw [transposition_apply_ne i h1 h2]; exact ⟨Or.inr, fun h ↦ h.elim (absurd ·.1 h1) id⟩
    have hcc : σ.val.cycCount = τ.val.cycCount + 1 := by
      rw [cycCount_def, cycCount_def, hcyc, Finset.card_insert_of_notMem fun hm ↦
        strand_ne_strandSucc i (ha ▸ (mem_cycPairs_iff.mp hm).2)]
    exact ⟨(InvolutionBruhat.lt_iff τ σ).mpr ⟨hσ ▸ hstep1.bruhatLE,
      fun e ↦ by have : τ.val = τ.val * s := e.trans hσ; rw [← this] at hlen1; omega⟩,
      hfin (by rw [hcc, hσ, hlen1]; omega)⟩
  · have hnld : ¬ cs.IsLeftDescent (τ.val * s) i := by
      rw [TauCeti.isLeftDescent_permCoxeterSystem_iff, show (τ.val * s)⁻¹ = s * τ.val by
        rw [mul_inv_rev, τ.inv_eq_self, inv_eq_of_mul_eq_one_right (transposition_mul_self i)],
        Perm.mul_apply, Perm.mul_apply]
      exact not_lt_of_gt ((lt_iff_lt_transposition hlt).mpr fun h ↦
        hc ((commute_transposition_iff_fix hnd).mpr h))
    have hlen2 : cs.length (s * τ.val * s) = cs.length (τ.val * s) + 1 := by
      simpa [hs, ← mul_assoc] using (cs.not_isLeftDescent_iff (w := τ.val * s) (i := i)).mp hnld
    have hstep2 : cs.BruhatStep (τ.val * s) σ.val := by
      rw [hσ, mul_assoc, ← hs]; exact cs.bruhatStep_simple_mul i (by rw [← mul_assoc, hs]; omega)
    have hss : ∀ z, s (s z) = z := fun z ↦ by
      rw [← Perm.mul_apply, transposition_mul_self i, Perm.one_apply]
    have hbad : τ.val (strandSucc i) = strand i → False := fun h ↦ by
      have h2 := τ.involutive (strandSucc i); rw [h] at h2; rw [h, h2] at hlt
      exact hlt.not_gt (strand_lt_strandSucc i)
    have heq {u v} : σ.val u = v ↔ τ.val (s u) = s v := ⟨fun h ↦ by
      have := congrArg s h; rwa [hσ, Perm.mul_apply, Perm.mul_apply, hss] at this,
      fun h ↦ by simp [hσ, Perm.mul_apply, h, hss]⟩
    have hcc : σ.val.cycCount = τ.val.cycCount := by
      rw [cycCount_def, cycCount_def]; refine Finset.card_bij (fun q _ ↦ (s q.1, s q.2))
        (fun ⟨u, v⟩ hq ↦ ?_) (fun _ _ _ _ h ↦ Prod.ext (s.injective (Prod.mk.inj h).1)
          (s.injective (Prod.mk.inj h).2)) fun ⟨u, v⟩ hq ↦ ?_
      · rw [mem_cycPairs_iff] at hq ⊢
        refine ⟨(lt_iff_lt_transposition hq.1).mpr ?_, heq.mp hq.2⟩; rintro ⟨rfl, rfl⟩
        have h1 := heq.mp hq.2
        rw [show s = transposition i from rfl, transposition_apply_strand,
          transposition_apply_strandSucc] at h1; exact hbad h1
      · rw [mem_cycPairs_iff] at hq
        refine ⟨(s u, s v), mem_cycPairs_iff.mpr ⟨?_, heq.mpr (by simpa [hss] using hq.2)⟩,
          Prod.ext (hss u) (hss v)⟩
        refine (lt_iff_lt_transposition hq.1).mpr fun ⟨h1, h2⟩ ↦ ?_
        rw [h1, h2] at hq; exact hbad (hq.2 ▸ τ.involutive (strand i))
    exact ⟨(InvolutionBruhat.lt_iff τ σ).mpr ⟨hstep1.bruhatLE.trans hstep2.bruhatLE,
      fun e ↦ by have : τ.val = s * τ.val * s := e.trans hσ; rw [← this] at hlen2; omega⟩,
      hfin (by rw [hcc, hσ, hlen2, hlen1]; omega)⟩

/-- Every weak-order cover increases the Motzkin statistic `H(φ(·))` by `1` (`arXiv1.tex:468`). -/
theorem InvolutionWeakCover.statH_bianeEquiv {n : ℕ} {τ σ : InvolutionBruhat n}
    (h : InvolutionWeakCover τ σ) : statH (bianeEquiv n σ) = statH (bianeEquiv n τ) + 1 := by
  rw [statH_bianeEquiv_eq_ellHat, statH_bianeEquiv_eq_ellHat]; exact h.lt_and_ellHat.2

/-! #### The six explicit weak-order transition rows of Figure 3 (`arXiv1.tex:497-809`) -/

private lemma conj_apply_strand {n : ℕ} (f : Perm (Fin n)) (i : Fin (n - 1)) :
    (transposition i * f * transposition i) (strand i) = transposition i (f (strandSucc i)) := by
  simp [Perm.mul_apply, transposition_apply_strand]
private lemma conj_apply_strandSucc {n : ℕ} (f : Perm (Fin n)) (i : Fin (n - 1)) :
    (transposition i * f * transposition i) (strandSucc i) = transposition i (f (strand i)) := by
  simp [Perm.mul_apply, transposition_apply_strandSucc]
private lemma conj_apply_ne {n : ℕ} (f : Perm (Fin n)) {i : Fin (n - 1)} {x : Fin n}
    (ha : x ≠ strand i) (hb : x ≠ strandSucc i) :
    (transposition i * f * transposition i) x = transposition i (f x) := by
  simp [Perm.mul_apply, transposition_apply_ne i ha hb]
private lemma filter_gt_conj_eq {n : ℕ} {τ σ : InvolutionBruhat n} {i : Fin (n - 1)}
    (hσ : σ.val = transposition i * τ.val * transposition i) {d : Fin n} (hd : strandSucc i ≤ d)
    (hva : σ.val d ≠ strand i) (hvb : σ.val d ≠ strandSucc i) :
    (Finset.univ.filter fun j : Fin n ↦ d < j ∧ σ.val j < σ.val d).card =
      (Finset.univ.filter fun j : Fin n ↦ d < j ∧ τ.val j < σ.val d).card := by
  congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun hdj ↦ ?_
  have hσj : σ.val j = transposition i (τ.val j) := by
    rw [hσ]; exact conj_apply_ne τ.val ((strand_lt_strandSucc i).trans_le hd |>.trans hdj).ne'
      (hd.trans_lt hdj).ne'
  rw [hσj, transposition_lt_iff_of_ne i hva hvb]
private lemma conj_oneBasedLabel_b_eq_a {n : ℕ} {τ σ : InvolutionBruhat n} {i : Fin (n - 1)}
    (hσ : σ.val = transposition i * τ.val * transposition i)
    (ha : τ.val (strand i) < strand i) (hb : τ.val (strand i) < τ.val (strandSucc i))
    (hτ : (bianeEquiv n τ).path.step (strand i) = .down)
    (hσd : (bianeEquiv n σ).path.step (strandSucc i) = .down) :
    (bianeEquiv n σ).oneBasedLabel (strandSucc i) hσd =
      (bianeEquiv n τ).oneBasedLabel (strand i) hτ := by
  have hab := strand_lt_strandSucc i
  have hσb : σ.val (strandSucc i) = τ.val (strand i) := by
    rw [hσ, conj_apply_strandSucc, transposition_apply_ne i ha.ne (ha.trans hab).ne]
  rw [oneBasedLabel_eq, oneBasedLabel_eq, bianeEquiv_label_val, bianeEquiv_label_val]; congr 1
  rw [filter_gt_conj_eq hσ le_rfl (hσb ▸ ha.ne) (hσb ▸ (ha.trans hab).ne), hσb]; congr 1; ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases eq_or_ne j (strandSucc i) with rfl | hjb; · simp [hb.not_gt]
  have := val_strand i; have := val_strandSucc i; have := Fin.val_ne_of_ne hjb
  exact and_congr_left fun _ ↦
    ⟨(hab.trans ·), fun h ↦ Fin.lt_def.mpr (by have := Fin.lt_def.mp h; omega)⟩
private lemma conj_oneBasedLabel_gt_b_eq {n : ℕ} {τ σ : InvolutionBruhat n} {i : Fin (n - 1)}
    {d : Fin n} (hσ : σ.val = transposition i * τ.val * transposition i) (hd : strandSucc i < d)
    (hτd : τ.val d = strandSucc i) (hσdv : σ.val d = strand i) (hτa : τ.val (strand i) < d)
    (hτ : (bianeEquiv n τ).path.step d = .down) (hσd : (bianeEquiv n σ).path.step d = .down) :
    (bianeEquiv n σ).oneBasedLabel d hσd = (bianeEquiv n τ).oneBasedLabel d hτ := by
  have hab := strand_lt_strandSucc i
  rw [oneBasedLabel_eq, oneBasedLabel_eq, bianeEquiv_label_val, bianeEquiv_label_val]
  congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hσdv, hτd]
  refine and_congr_right fun hj ↦ ?_
  have h1 : τ.val j ≠ strand i := fun h ↦ (hτa.trans hj).ne (h ▸ τ.involutive j)
  have h2 : τ.val j ≠ strandSucc i := fun h ↦ hj.ne' (τ.val.injective (h.trans hτd.symm))
  rw [hσ, conj_apply_ne τ.val (hab.trans (hd.trans hj)).ne' (hd.trans hj).ne',
    transposition_apply_ne i h1 h2]
  have := val_strand i; have := val_strandSucc i; have := Fin.val_ne_of_ne h1
  simp only [Fin.lt_def]; omega

/-- Figure 3 Row 1 (`arXiv1.tex:502-546`): `(L, L) ↦ (U, D)` at `(i, i + 1)`. -/
theorem involutionWeakCover_row1 {n : ℕ} {τ σ : InvolutionBruhat n} {i : Fin (n - 1)}
    (hσ : σ.val = τ.val * transposition i) (ha : τ.val (strand i) = strand i)
    (hb : τ.val (strandSucc i) = strandSucc i) :
    (bianeEquiv n τ).path.step (strand i) = .level ∧
      (bianeEquiv n τ).path.step (strandSucc i) = .level ∧
      (bianeEquiv n σ).path.step (strand i) = .up ∧
      (bianeEquiv n σ).path.step (strandSucc i) = .down ∧
      (∀ hd : (bianeEquiv n σ).path.step (strandSucc i) = .down,
        (bianeEquiv n σ).oneBasedLabel (strandSucc i) hd =
          bianePrefixHeight τ (strand i).val + 1) := by
  have hab := strand_lt_strandSucc i; have := val_strand i; have := val_strandSucc i
  have hσa : σ.val (strand i) = strandSucc i := by
    rw [hσ, Perm.mul_apply, transposition_apply_strand, hb]
  have hσb : σ.val (strandSucc i) = strand i := by
    rw [hσ, Perm.mul_apply, transposition_apply_strandSucc, ha]
  refine ⟨by simp [ha], by simp [hb], by simpa [hσa] using hab, by simpa [hσb] using hab, ?_⟩
  intro _; rw [oneBasedLabel_eq, bianeEquiv_label_val, bianePrefixHeight_def]; congr 1
  have huσ {u} (hua : u < strand i) : σ.val u = τ.val u := by
    rw [hσ, Perm.mul_apply, transposition_apply_ne i hua.ne (hua.trans hab).ne]
  refine Finset.card_bij (fun j _ ↦ σ.val j) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ σ.val.injective h) fun u hu ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hσb] at hj ⊢
    have hσu := σ.involutive j; rw [huσ hj.2] at hσu; have := Fin.lt_def.mp (hab.trans hj.1)
    rw [hσu]; exact ⟨Fin.lt_def.mp hj.2, by omega⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hua : u < strand i := Fin.lt_def.mpr hu.1
    have := Fin.val_ne_of_ne fun h ↦ hua.ne (τ.val.injective (h.trans ha.symm))
    have := Fin.val_ne_of_ne fun h ↦ (hua.trans hab).ne (τ.val.injective (h.trans hb.symm))
    refine ⟨τ.val u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by omega),
      by rw [hσb, ← huσ hua, σ.involutive u]; exact hua⟩, by rw [← huσ hua, σ.involutive u]⟩

/-- Figure 3 Row 2 (`arXiv1.tex:549-594`): `(D, L) ↦ (L, D)` preserving down-step label. -/
theorem involutionWeakCover_row2 {n : ℕ} {τ σ : InvolutionBruhat n} {i : Fin (n - 1)}
    (hσ : σ.val = transposition i * τ.val * transposition i)
    (ha : τ.val (strand i) < strand i) (hb : τ.val (strandSucc i) = strandSucc i) :
    (bianeEquiv n τ).path.step (strand i) = .down ∧
      (bianeEquiv n τ).path.step (strandSucc i) = .level ∧
      (bianeEquiv n σ).path.step (strand i) = .level ∧
      (bianeEquiv n σ).path.step (strandSucc i) = .down ∧
      (∀ hτ hσb, (bianeEquiv n σ).oneBasedLabel (strandSucc i) hσb =
        (bianeEquiv n τ).oneBasedLabel (strand i) hτ) := by
  have hab := strand_lt_strandSucc i
  exact ⟨by simpa using ha, by simp [hb],
    by simp [hσ, conj_apply_strand, hb, transposition_apply_strandSucc],
    by simpa [hσ, conj_apply_strandSucc, transposition_apply_ne i ha.ne (ha.trans hab).ne] using
      ha.trans hab,
    fun hτ hσd ↦ conj_oneBasedLabel_b_eq_a hσ ha (ha.trans (hab.trans_eq hb.symm)) hτ hσd⟩

/-- Figure 3 Row 3 (`arXiv1.tex:597-639`): `(L, U) ↦ (U, L)`, preserving down-step labels. -/
theorem involutionWeakCover_row3 {n : ℕ} {τ σ : InvolutionBruhat n} {i : Fin (n - 1)}
    (hσ : σ.val = transposition i * τ.val * transposition i)
    (ha : τ.val (strand i) = strand i) (hb : strandSucc i < τ.val (strandSucc i)) :
    (bianeEquiv n τ).path.step (strand i) = .level ∧
      (bianeEquiv n τ).path.step (strandSucc i) = .up ∧
      (bianeEquiv n σ).path.step (strand i) = .up ∧
      (bianeEquiv n σ).path.step (strandSucc i) = .level ∧
      (∀ hτ hσd, (bianeEquiv n σ).oneBasedLabel (τ.val (strandSucc i)) hσd =
        (bianeEquiv n τ).oneBasedLabel (τ.val (strandSucc i)) hτ) := by
  have hab := strand_lt_strandSucc i
  have hστb : σ.val (τ.val (strandSucc i)) = strand i := by
    rw [hσ, conj_apply_ne _ (hab.trans hb).ne' hb.ne', τ.involutive, transposition_apply_strandSucc]
  exact ⟨by simp [ha], by simpa using hb,
    by simpa [hσ, conj_apply_strand, transposition_apply_ne i (hab.trans hb).ne' hb.ne'] using
      hab.trans hb, by simp [hσ, conj_apply_strandSucc, ha, transposition_apply_strand],
    fun hτ hσd ↦ conj_oneBasedLabel_gt_b_eq hσ hb (τ.involutive _) hστb
      (by rw [ha]; exact hab.trans hb) hτ hσd⟩

/-- Figure 3 Row 4 (`arXiv1.tex:642-690`): `(D, U) ↦ (U, D)` preserving down-step label. -/
theorem involutionWeakCover_row4 {n : ℕ} {τ σ : InvolutionBruhat n} {i : Fin (n - 1)}
    (hσ : σ.val = transposition i * τ.val * transposition i)
    (ha : τ.val (strand i) < strand i) (hb : strandSucc i < τ.val (strandSucc i)) :
    (bianeEquiv n τ).path.step (strand i) = .down ∧
      (bianeEquiv n τ).path.step (strandSucc i) = .up ∧
      (bianeEquiv n σ).path.step (strand i) = .up ∧
      (bianeEquiv n σ).path.step (strandSucc i) = .down ∧
      (∀ hτ hσb, (bianeEquiv n σ).oneBasedLabel (strandSucc i) hσb =
        (bianeEquiv n τ).oneBasedLabel (strand i) hτ) := by
  have hab := strand_lt_strandSucc i
  exact ⟨by simpa using ha, by simpa using hb,
    by simpa [hσ, conj_apply_strand, transposition_apply_ne i (hab.trans hb).ne' hb.ne'] using
      hab.trans hb,
    by simpa [hσ, conj_apply_strandSucc, transposition_apply_ne i ha.ne (ha.trans hab).ne] using
      ha.trans hab,
    fun hτ hσd ↦ conj_oneBasedLabel_b_eq_a hσ ha (ha.trans (hab.trans hb)) hτ hσd⟩

/-- Figure 3 Row 5 (`arXiv1.tex:693-742`): `(D, D) ↦ (D, D)` with `τ a < τ b`, mapping
labels `(k, j) ↦ (j + 1, k)` at `(i, i + 1)`. -/
theorem involutionWeakCover_row5 {n : ℕ} {τ σ : InvolutionBruhat n} {i : Fin (n - 1)}
    (hσ : σ.val = transposition i * τ.val * transposition i)
    (ha : τ.val (strand i) < strand i) (hb : τ.val (strandSucc i) < strandSucc i)
    (hlt : τ.val (strand i) < τ.val (strandSucc i)) :
    (bianeEquiv n τ).path.step (strand i) = .down ∧
      (bianeEquiv n τ).path.step (strandSucc i) = .down ∧
      (bianeEquiv n σ).path.step (strand i) = .down ∧
      (bianeEquiv n σ).path.step (strandSucc i) = .down ∧
      (∀ hτb hσa, (bianeEquiv n σ).oneBasedLabel (strand i) hσa =
        (bianeEquiv n τ).oneBasedLabel (strandSucc i) hτb + 1) ∧
      (∀ hτa hσb, (bianeEquiv n σ).oneBasedLabel (strandSucc i) hσb =
        (bianeEquiv n τ).oneBasedLabel (strand i) hτa) := by
  have hab := strand_lt_strandSucc i; have h1 := val_strand i; have h2 := val_strandSucc i
  have hτba : τ.val (strandSucc i) < strand i :=
    lt_of_le_of_ne (Fin.le_def.mpr (by have := Fin.lt_def.mp hb; omega)) fun h ↦
      (hab.trans ((by rw [← h, τ.involutive] : τ.val (strand i) = strandSucc i) ▸ h ▸ hlt)).false
  have hσa : σ.val (strand i) = τ.val (strandSucc i) := by
    rw [hσ, conj_apply_strand, transposition_apply_ne i hτba.ne (hτba.trans hab).ne]
  have hσb : σ.val (strandSucc i) = τ.val (strand i) := by
    rw [hσ, conj_apply_strandSucc, transposition_apply_ne i ha.ne (ha.trans hab).ne]
  refine ⟨by simpa using ha, by simpa using hb, by simpa [hσa] using hτba,
    by simpa [hσb] using ha.trans hab, fun _ _ ↦ ?_,
    fun hτa hσb' ↦ conj_oneBasedLabel_b_eq_a hσ ha hlt hτa hσb'⟩
  rw [oneBasedLabel_eq, oneBasedLabel_eq, bianeEquiv_label_val, bianeEquiv_label_val]; congr 1
  rw [show (Finset.univ.filter fun j : Fin n ↦ strand i < j ∧ σ.val j < σ.val (strand i)) =
      insert (strandSucc i) (Finset.univ.filter fun j : Fin n ↦
        strandSucc i < j ∧ τ.val j < τ.val (strandSucc i)) by
    ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hσa]
    rcases eq_or_ne j (strandSucc i) with rfl | hjb; · simp [hab, hσb.symm ▸ hlt]
    have := Fin.val_ne_of_ne hjb
    have hbj : strand i < j ↔ strandSucc i < j := by simp only [Fin.lt_def, h1, h2]; omega
    simp only [hjb, false_or, hbj]; exact and_congr_right fun hj ↦ by
      rw [hσ, conj_apply_ne τ.val (hab.trans hj).ne' hj.ne']
      exact transposition_lt_iff_of_ne i hτba.ne (hτba.trans hab).ne,
    Finset.card_insert_of_notMem (by simp)]

/-- Figure 3 Row 6 (`arXiv1.tex:745-806`, repaired): `(U, U)` at `(a, b)` maps `(D, D)` at
`(l, m) = (τ a, τ b)` to `(D, D)` with `λ_l(σ) = λ_l(τ) + 1` and `λ_m(σ) = λ_m(τ)`. -/
theorem involutionWeakCover_row6 {n : ℕ} {τ σ : InvolutionBruhat n} {i : Fin (n - 1)}
    (hσ : σ.val = transposition i * τ.val * transposition i)
    (ha : strand i < τ.val (strand i)) (hb : strandSucc i < τ.val (strandSucc i))
    (hlt : τ.val (strand i) < τ.val (strandSucc i)) :
    (bianeEquiv n τ).path.step (τ.val (strand i)) = .down ∧
      (bianeEquiv n τ).path.step (τ.val (strandSucc i)) = .down ∧
      (bianeEquiv n σ).path.step (τ.val (strand i)) = .down ∧
      (bianeEquiv n σ).path.step (τ.val (strandSucc i)) = .down ∧
      (∀ hτl hσl, (bianeEquiv n σ).oneBasedLabel (τ.val (strand i)) hσl =
        (bianeEquiv n τ).oneBasedLabel (τ.val (strand i)) hτl + 1) ∧
      (∀ hτm hσm, (bianeEquiv n σ).oneBasedLabel (τ.val (strandSucc i)) hσm =
        (bianeEquiv n τ).oneBasedLabel (τ.val (strandSucc i)) hτm) := by
  have hab := strand_lt_strandSucc i; have h1 := val_strand i; have h2 := val_strandSucc i
  have hbl : strandSucc i < τ.val (strand i) :=
    lt_of_le_of_ne (Fin.le_def.mpr (by have := Fin.lt_def.mp ha; omega)) fun h ↦
      (hab.trans ((by rw [h, τ.involutive] : τ.val (strandSucc i) = strand i) ▸ h ▸ hlt)).false
  have hla := hab.trans hbl; have hma := hab.trans hb
  have hτl := τ.involutive (strand i); have hτm := τ.involutive (strandSucc i)
  have hσl : σ.val (τ.val (strand i)) = strandSucc i := by
    rw [hσ, conj_apply_ne _ hla.ne' hbl.ne', hτl, transposition_apply_strand]
  have hσm : σ.val (τ.val (strandSucc i)) = strand i := by
    rw [hσ, conj_apply_ne _ hma.ne' hb.ne', hτm, transposition_apply_strandSucc]
  refine ⟨by simpa [hτl] using hla, by simpa [hτm] using hb, by simpa [hσl] using hbl,
    by simpa [hσm] using hma, fun _ _ ↦ ?_,
    fun h1' h2' ↦ conj_oneBasedLabel_gt_b_eq hσ hb hτm hσm hlt h1' h2'⟩
  rw [oneBasedLabel_eq, oneBasedLabel_eq, bianeEquiv_label_val, bianeEquiv_label_val]; congr 1
  rw [show (Finset.univ.filter fun j : Fin n ↦
        τ.val (strand i) < j ∧ σ.val j < σ.val (τ.val (strand i))) =
      insert (τ.val (strandSucc i)) (Finset.univ.filter fun j : Fin n ↦
        τ.val (strand i) < j ∧ τ.val j < τ.val (τ.val (strand i))) by
    ext j; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hσl, hτl]
    rcases eq_or_ne j (τ.val (strandSucc i)) with rfl | hjm; · simp [hlt, hσm, hab]
    simp only [hjm, false_or]; refine and_congr_right fun hlj ↦ ?_
    have hτa : τ.val j ≠ strand i := fun h ↦ hlj.ne' (τ.val.injective (h.trans hτl.symm))
    have hτb : τ.val j ≠ strandSucc i := fun h ↦ hjm (τ.val.injective (h.trans hτm.symm))
    rw [hσ, conj_apply_ne τ.val (hla.trans hlj).ne' (hbl.trans hlj).ne',
      transposition_apply_ne i hτa hτb]
    have := Fin.val_ne_of_ne hτa; simp only [Fin.lt_def, h1, h2]; omega,
    Finset.card_insert_of_notMem (by simp [hτm, hτl, hab.le])]

/-- Counterexample witnessing that Figure 3 Row 6 (`arXiv1.tex:745-806`) can fail to swap labels
`(k, j) ↦ (j + 1, k)` when an arc crosses from `< a` into `(l, m)`: for
`τ = (0 4)(1 3)(2 5) ∈ I_6` and `σ = s_1 τ s_1 = (0 4)(1 5)(2 3)`, `τ ⋖_W σ` holds, `τ` has
1-based labels `(2, 1)` at `(3, 5)`, and `σ` has 1-based labels `(3, 1) ≠ (1 + 1, 2)`. -/
theorem figWeak_row6_counterexample :
    let τ : InvolutionBruhat 6 := ⟨swap 0 4 * swap 1 3 * swap 2 5, by decide⟩
    let σ : InvolutionBruhat 6 := ⟨swap 0 4 * swap 1 5 * swap 2 3, by decide⟩
    InvolutionWeakCover τ σ ∧
      (∃ (hτ3 : (bianeEquiv 6 τ).path.step 3 = .down)
         (hτ5 : (bianeEquiv 6 τ).path.step 5 = .down)
         (hσ3 : (bianeEquiv 6 σ).path.step 3 = .down)
         (hσ5 : (bianeEquiv 6 σ).path.step 5 = .down),
        (bianeEquiv 6 τ).oneBasedLabel 3 hτ3 = 2 ∧ (bianeEquiv 6 τ).oneBasedLabel 5 hτ5 = 1 ∧
        (bianeEquiv 6 σ).oneBasedLabel 3 hσ3 = 3 ∧ (bianeEquiv 6 σ).oneBasedLabel 5 hσ5 = 1) := by
  intro τ σ
  have hs1 : strand (1 : Fin 5) = (1 : Fin 6) := Fin.ext (val_strand (n := 6) 1)
  have hs2 : strandSucc (1 : Fin 5) = (2 : Fin 6) := Fin.ext (val_strandSucc (n := 6) 1)
  have ht1 : transposition (1 : Fin 5) = swap (1 : Fin 6) 2 := by
    rw [transposition_eq_swap, hs1, hs2]
  refine ⟨⟨1, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> first
    | (rw [TauCeti.isRightDescent_permCoxeterSystem_iff, hs1, hs2]; decide)
    | (simp only [ht1]; decide) | (rw [bianeEquiv_path_step, bianeStep_def]; decide)
    | (rw [bianeEquiv_oneBasedLabel]; decide)

private def vecApply4 (v : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 → Fin 4
  | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2.1 | 3 => v.2.2.2
/-- Cardinality of `InvolutionBruhat 4` (`arXiv1.tex:263-309`): `|I_4| = 10`. -/
theorem card_involutionBruhat_four : Fintype.card (InvolutionBruhat 4) = 10 := by
  let e : InvolutionBruhat 4 ≃
      { v : Fin 4 × Fin 4 × Fin 4 × Fin 4 // ∀ i : Fin 4, vecApply4 v (vecApply4 v i) = i } :=
    { toFun := fun σ ↦ ⟨(σ.val 0, σ.val 1, σ.val 2, σ.val 3), fun i ↦ by
        have hv : ∀ j : Fin 4, vecApply4 (σ.val 0, σ.val 1, σ.val 2, σ.val 3) j = σ.val j :=
          fun j ↦ by fin_cases j <;> rfl
        rw [hv, hv, σ.involutive]⟩
      invFun := fun v ↦ ⟨⟨vecApply4 v.1, vecApply4 v.1, v.2, v.2⟩, by ext x; simp [v.2 x]⟩
      left_inv := fun σ ↦ by ext x; fin_cases x <;> rfl
      right_inv := fun v ↦ by apply Subtype.ext; rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]; decide

private lemma transposition_fin4 :
    transposition (n := 4) = ![swap (0 : Fin 4) 1, swap 1 2, swap 2 3] :=
  funext fun k ↦ by
    fin_cases k <;> rw [transposition_eq_swap] <;>
      congr 1 <;> ext <;> simp [val_strand, val_strandSucc]
private lemma bruhatLT_word_4 (τ σ : InvolutionBruhat 4) (wσ wτ : List (Fin 3))
    (hsub : wτ.Sublist wσ := by decide)
    (hσ : (wσ.map ![swap (0 : Fin 4) 1, swap 1 2, swap 2 3]).prod = σ.val := by decide)
    (hlen : (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
      p.1 < p.2 ∧ σ.val p.2 < σ.val p.1).card = wσ.length := by decide)
    (hτ : (wτ.map ![swap (0 : Fin 4) 1, swap 1 2, swap 2 3]).prod = τ.val := by decide)
    (hne : τ.val ≠ σ.val := by decide) : τ < σ := by
  have h1 : (TauCeti.permCoxeterSystem 4).wordProd wσ = σ.val := by
    rw [TauCeti.permCoxeterSystem_wordProd, transposition_fin4, hσ]
  have h2 : (TauCeti.permCoxeterSystem 4).wordProd wτ = τ.val := by
    rw [TauCeti.permCoxeterSystem_wordProd, transposition_fin4, hτ]
  have hr : (TauCeti.permCoxeterSystem 4).IsReduced wσ := by
    change _ = _; rw [h1, TauCeti.permCoxeterSystem_length_eq_card_inversion, hlen]
  exact (InvolutionBruhat.lt_iff τ σ).mpr ⟨by
    rw [← h1, ← h2]; exact (TauCeti.permCoxeterSystem 4).bruhatLE_wordProd_of_sublist hr hsub, hne⟩
private lemma card_visibleInversions_fin4 (σ : InvolutionBruhat 4) :
    σ.ellHat = (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦
      p.1 < p.2 ∧ σ.val p.2 < σ.val p.1 ∧ σ.val p.2 ≤ p.1).card := by
  rw [InvolutionBruhat.ellHat_eq_card_visibleInversions]
  exact congrArg Finset.card (Finset.ext fun p ↦ by simp [mem_visibleInversions_iff])

/-- The three dashed Bruhat edges of Figure 1 (`arXiv1.tex:263-309`) in `InvolutionBruhat 4`:
`(0 2) < (0 2)(1 3)`, `(0 1)(2 3) < (0 3)`, and `(1 3) < (0 2)(1 3)` all satisfy
`τ < σ ∧ σ.ellHat = τ.ellHat + 1 ∧ ¬ InvolutionWeakCover τ σ`. -/
theorem figBruhat_dashed_edges :
    let e : InvolutionBruhat 4 := ⟨swap 0 2, by decide⟩
    let f : InvolutionBruhat 4 := ⟨swap 0 1 * swap 2 3, by decide⟩
    let g : InvolutionBruhat 4 := ⟨swap 1 3, by decide⟩
    let h : InvolutionBruhat 4 := ⟨swap 0 3, by decide⟩
    let i : InvolutionBruhat 4 := ⟨swap 0 2 * swap 1 3, by decide⟩
    (e < i ∧ i.ellHat = e.ellHat + 1 ∧ ¬ InvolutionWeakCover e i) ∧
    (f < h ∧ h.ellHat = f.ellHat + 1 ∧ ¬ InvolutionWeakCover f h) ∧
    (g < i ∧ i.ellHat = g.ellHat + 1 ∧ ¬ InvolutionWeakCover g i) := by
  intro e f g h_ i
  have hell : e.ellHat = 2 ∧ f.ellHat = 2 ∧ g.ellHat = 2 ∧ h_.ellHat = 3 ∧ i.ellHat = 3 := by
    simp only [card_visibleInversions_fin4]; decide
  refine ⟨⟨bruhatLT_word_4 e i [1, 0, 2, 1] [1, 0, 1], by omega, ?_⟩,
    ⟨bruhatLT_word_4 f h_ [0, 1, 2, 1, 0] [0, 2], by omega, ?_⟩,
    ⟨bruhatLT_word_4 g i [1, 0, 2, 1] [1, 2, 1], by omega, ?_⟩⟩ <;>
    · rintro ⟨k, -, hk⟩; simp only [transposition_fin4] at hk; fin_cases k <;> revert hk <;> decide

end Papers.arxiv_2106_06021
