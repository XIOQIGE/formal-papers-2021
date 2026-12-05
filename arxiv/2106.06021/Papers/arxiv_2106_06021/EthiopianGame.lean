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

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Ring

/-!
# The Ethiopian Dinner Game and Sequential Optimality

This module formalizes the Ethiopian dinner game (`\Ifpf_{2n} and the Ethiopian dinner game`)
and its subgame-perfect backward-induction optimality link (`[KC71, LS12]`) from Section 4.2 of
Coopman–Hamaker, *Involutions under Bruhat order and labeled Motzkin paths* (`arXiv:2106.06021v1`),
under standard Lean axioms. The Billera–Levine–Mészáros Dyck paths, fairness characterizations,
and enumeration `(2 * n - 1)‼ ^ 2` appear in `Papers.arxiv_2106_06021.EthiopianCount`.

## Main declarations

* `Papers.arxiv_2106_06021.Player`, `Papers.arxiv_2106_06021.aliceFirstReverseStep`,
  `Papers.arxiv_2106_06021.bobFirstReverseStep`, `Papers.arxiv_2106_06021.aliceFirstAlicePos`,
  `Papers.arxiv_2106_06021.aliceFirstBobPos`, `Papers.arxiv_2106_06021.bobFirstAlicePos`,
  `Papers.arxiv_2106_06021.bobFirstBobPos`, `Papers.arxiv_2106_06021.ethiopianAlloc`,
  `Papers.arxiv_2106_06021.bobFirstAlloc`: reverse-crossout optimal play and forward move
  sequences for the Ethiopian dinner game.
* `Papers.arxiv_2106_06021.aliceUtility`, `Papers.arxiv_2106_06021.bobUtility`,
  `Papers.arxiv_2106_06021.revOutcome`, `Papers.arxiv_2106_06021.IsSubgamePerfect`,
  `Papers.arxiv_2106_06021.isSubgamePerfect_iff_eq_revOutcome`,
  `Papers.arxiv_2106_06021.isSubgamePerfect_aliceFirst`,
  `Papers.arxiv_2106_06021.isSubgamePerfect_bobFirst`: backward-induction optimality proof
  linking exponential lexicographic utilities to reverse-crossout play (`[KC71, LS12]`).

## Source correspondence

* `arXiv1.tex:811-817, 936-958` (`\label{ss:blm}`).

## Formalization notes

None in this module (the Billera–Levine–Mészáros path formulas and Proposition errata are
verified in `Papers.arxiv_2106_06021.EthiopianCount`).
-/

public section

namespace Papers.arxiv_2106_06021

/-! ### Players, reverse-crossout play, and forward allocation -/

/-- Players in the Ethiopian dinner game. -/
inductive Player : Type | alice : Player | bob : Player deriving DecidableEq, Repr

namespace Player
instance instFintype : Fintype Player where
  elems := ⟨[alice, bob], by decide⟩
  complete p := by cases p <;> simp
/-- Opponent of a player. -/
def other : Player → Player | .alice => .bob | .bob => .alice
@[simp] theorem other_alice : other .alice = .bob := by rfl
@[simp] theorem other_bob : other .bob = .alice := by rfl
@[simp] theorem other_other (p : Player) : p.other.other = p := by cases p <;> rfl
end Player

private def pickMinPos {m : ℕ} (s : Finset (Fin m)) (hs : s.Nonempty) : Fin m := s.min' hs
private lemma pickMinPos_mem {m : ℕ} (s : Finset (Fin m)) (hs : s.Nonempty) :
    pickMinPos s hs ∈ s := Finset.min'_mem s hs
private lemma pickMinPos_le {m : ℕ} (s : Finset (Fin m)) (hs : s.Nonempty) {q : Fin m}
    (hq : q ∈ s) : pickMinPos s hs ≤ q := Finset.min'_le s q hq
private def pickMinVal {m : ℕ} (π : Equiv.Perm (Fin m)) (s : Finset (Fin m))
    (hs : s.Nonempty) : Fin m := π.symm ((s.image π).min' (Finset.image_nonempty.mpr hs))
private lemma pickMinVal_mem {m : ℕ} (π : Equiv.Perm (Fin m)) (s : Finset (Fin m))
    (hs : s.Nonempty) : pickMinVal π s hs ∈ s := by
  rcases Finset.mem_image.mp (Finset.min'_mem (s.image π) (Finset.image_nonempty.mpr hs)) with
    ⟨q, hqs, hq⟩
  rw [pickMinVal, ← hq, Equiv.symm_apply_apply]; exact hqs
private lemma pickMinVal_le {m : ℕ} (π : Equiv.Perm (Fin m)) (s : Finset (Fin m))
    (hs : s.Nonempty) {q : Fin m} (hq : q ∈ s) : π (pickMinVal π s hs) ≤ π q := by
  rw [pickMinVal, Equiv.apply_symm_apply]
  exact Finset.min'_le (s.image π) (π q) (Finset.mem_image_of_mem π hq)
private lemma pickMinVal_lt {m : ℕ} (π : Equiv.Perm (Fin m)) (s : Finset (Fin m))
    (hs : s.Nonempty) {q : Fin m} (hq : q ∈ s) (hne : q ≠ pickMinVal π s hs) :
    π (pickMinVal π s hs) < π q :=
  lt_of_le_of_ne (pickMinVal_le π s hs hq) (fun heq ↦ hne (π.injective heq).symm)
private lemma card_erase_ge_one {m : ℕ} {s : Finset (Fin m)} {x : Fin m}
    (h2 : 2 ≤ s.card) (hx : x ∈ s) : (s.erase x).Nonempty :=
  Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega)
private lemma pickMinPos_erase_of_ne {m : ℕ} {s : Finset (Fin m)} (hs : s.Nonempty) {x : Fin m}
    (hne : x ≠ pickMinPos s hs) (hsx : (s.erase x).Nonempty) :
    pickMinPos (s.erase x) hsx = pickMinPos s hs :=
  le_antisymm (pickMinPos_le _ hsx (Finset.mem_erase.mpr ⟨hne.symm, pickMinPos_mem s hs⟩))
    (pickMinPos_le s hs (Finset.mem_of_mem_erase (pickMinPos_mem _ hsx)))
private lemma pickMinVal_erase_of_ne {m : ℕ} (π : Equiv.Perm (Fin m)) {s : Finset (Fin m)}
    (hs : s.Nonempty) {x : Fin m} (hne : x ≠ pickMinVal π s hs) (hsx : (s.erase x).Nonempty) :
    pickMinVal π (s.erase x) hsx = pickMinVal π s hs :=
  π.injective (le_antisymm
    (pickMinVal_le π _ hsx (Finset.mem_erase.mpr ⟨hne.symm, pickMinVal_mem π s hs⟩))
    (pickMinVal_le π s hs (Finset.mem_of_mem_erase (pickMinVal_mem π _ hsx))))
private lemma finset_erase_comm {α : Type*} [DecidableEq α] (s : Finset α) (a b : α) :
    (s.erase a).erase b = (s.erase b).erase a := by ext x; simp [Finset.mem_erase, and_left_comm]

private def revStep (first : Player) {m : ℕ} (π : Equiv.Perm (Fin m)) (rem : Finset (Fin m))
    (h2 : 2 ≤ rem.card) : Fin m × Fin m × Finset (Fin m) :=
  let hne := Finset.card_pos.mp (by omega)
  match first with
  | .alice => let b := pickMinVal π rem hne; let r1 := rem.erase b
    let h1 := card_erase_ge_one h2 (pickMinVal_mem π rem hne)
    (pickMinPos r1 h1, b, r1.erase (pickMinPos r1 h1))
  | .bob => let a := pickMinPos rem hne; let r1 := rem.erase a
    let h1 := card_erase_ge_one h2 (pickMinPos_mem rem hne)
    (a, pickMinVal π r1 h1, r1.erase (pickMinVal π r1 h1))
private lemma revStep_mem_ne_card (first : Player) {m : ℕ} (π : Equiv.Perm (Fin m))
    (rem : Finset (Fin m)) (h2 : 2 ≤ rem.card) : let st := revStep first π rem h2
    st.1 ∈ rem ∧ st.2.1 ∈ rem ∧ st.1 ≠ st.2.1 ∧
      st.2.2 = (rem.erase st.1).erase st.2.1 ∧ st.2.2.card = rem.card - 2 := by
  have hne : rem.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by decide) h2)
  cases first <;> dsimp only [revStep]
  · have hb := pickMinVal_mem π rem hne; have ha := pickMinPos_mem _ (card_erase_ge_one h2 hb)
    exact ⟨Finset.mem_of_mem_erase ha, hb, Finset.ne_of_mem_erase ha, finset_erase_comm rem _ _,
      by rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem hb]; omega⟩
  · have ha := pickMinPos_mem rem hne; have hb := pickMinVal_mem π _ (card_erase_ge_one h2 ha)
    exact ⟨ha, Finset.mem_of_mem_erase hb, (Finset.ne_of_mem_erase hb).symm, rfl,
      by rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega⟩

/-- Single reverse-crossout round when Alice moves first in forward play. -/
def aliceFirstReverseStep {m : ℕ} (π : Equiv.Perm (Fin m)) (rem : Finset (Fin m))
    (h2 : 2 ≤ rem.card) : Fin m × Fin m × Finset (Fin m) := revStep .alice π rem h2
/-- Single reverse-crossout round when Bob moves first in forward play. -/
def bobFirstReverseStep {m : ℕ} (π : Equiv.Perm (Fin m)) (rem : Finset (Fin m))
    (h2 : 2 ≤ rem.card) : Fin m × Fin m × Finset (Fin m) := revStep .bob π rem h2
theorem aliceFirstReverseStep_spec {m : ℕ} (π : Equiv.Perm (Fin m)) (rem : Finset (Fin m))
    (h2 : 2 ≤ rem.card) : let step := aliceFirstReverseStep π rem h2
    step.2.1 ∈ rem ∧ step.1 ∈ rem.erase step.2.1 ∧ (∀ q ∈ rem, π step.2.1 ≤ π q) ∧
      (∀ q ∈ rem.erase step.2.1, step.1 ≤ q) ∧ step.2.2 = (rem.erase step.2.1).erase step.1 :=
  have hne := Finset.card_pos.mp (lt_of_lt_of_le (by decide) h2)
  have hb := pickMinVal_mem π rem hne; have hne1 := card_erase_ge_one h2 hb
  ⟨hb, pickMinPos_mem _ hne1, fun _ hq ↦ pickMinVal_le π rem hne hq,
    fun _ hq ↦ pickMinPos_le _ hne1 hq, rfl⟩
theorem aliceFirstReverseStep_eq_of_spec {m : ℕ} (π : Equiv.Perm (Fin m))
    {rem : Finset (Fin m)} (h2 : 2 ≤ rem.card) {a b : Fin m} (hb : b ∈ rem)
    (hbmin : ∀ q ∈ rem, π b ≤ π q) (ha : a ∈ rem.erase b) (hamin : ∀ q ∈ rem.erase b, a ≤ q) :
    aliceFirstReverseStep π rem h2 = (a, b, (rem.erase b).erase a) := by
  have hs := aliceFirstReverseStep_spec π rem h2
  have hb' := π.injective (le_antisymm (hs.2.2.1 b hb) (hbmin _ hs.1))
  have ha' := le_antisymm (hs.2.2.2.1 a (hb' ▸ ha)) (hamin _ (hb' ▸ hs.2.1))
  exact Prod.ext ha' (Prod.ext hb' (by rw [hs.2.2.2.2, ha', hb']))
theorem bobFirstReverseStep_spec {m : ℕ} (π : Equiv.Perm (Fin m)) (rem : Finset (Fin m))
    (h2 : 2 ≤ rem.card) : let step := bobFirstReverseStep π rem h2
    step.1 ∈ rem ∧ step.2.1 ∈ rem.erase step.1 ∧ (∀ q ∈ rem, step.1 ≤ q) ∧
      (∀ q ∈ rem.erase step.1, π step.2.1 ≤ π q) ∧ step.2.2 = (rem.erase step.1).erase step.2.1 :=
  have hne := Finset.card_pos.mp (lt_of_lt_of_le (by decide) h2)
  have ha := pickMinPos_mem rem hne; have hne1 := card_erase_ge_one h2 ha
  ⟨ha, pickMinVal_mem π _ hne1, fun _ hq ↦ pickMinPos_le rem hne hq,
    fun _ hq ↦ pickMinVal_le π _ hne1 hq, rfl⟩
theorem bobFirstReverseStep_eq_of_spec {m : ℕ} (π : Equiv.Perm (Fin m))
    {rem : Finset (Fin m)} (h2 : 2 ≤ rem.card) {a b : Fin m} (ha : a ∈ rem)
    (hamin : ∀ q ∈ rem, a ≤ q) (hb : b ∈ rem.erase a) (hbmin : ∀ q ∈ rem.erase a, π b ≤ π q) :
    bobFirstReverseStep π rem h2 = (a, b, (rem.erase a).erase b) := by
  have hs := bobFirstReverseStep_spec π rem h2
  have ha' := le_antisymm (hs.2.2.1 a ha) (hamin _ hs.1)
  have hb' := π.injective (le_antisymm (hs.2.2.2.1 b (ha' ▸ hb)) (hbmin _ (ha' ▸ hs.2.1)))
  exact Prod.ext ha' (Prod.ext hb' (by rw [hs.2.2.2.2, ha', hb']))

private def revRem (first : Player) {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    ℕ → Finset (Fin (2 * n))
  | 0 => Finset.univ
  | r + 1 => let rem := revRem first π r
    if h : 2 ≤ rem.card then (revStep first π rem h).2.2 else rem
private lemma revRem_card (first : Player) {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    {r : ℕ} (hr : r ≤ n) : (revRem first π r).card = 2 * (n - r) := by
  induction r with
  | zero => simp [revRem]
  | succ r ih =>
    have hc := ih (Nat.le_of_succ_le hr); rw [revRem]; split_ifs with h
    · rw [(revStep_mem_ne_card first π _ h).2.2.2.2, hc]; omega
    · omega
private lemma revRem_card_ge_two (first : Player) {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (r : Fin n) : 2 ≤ (revRem first π r.val).card :=
  have := revRem_card first π (Nat.le_of_lt r.isLt); by omega
private def revAlicePos (first : Player) {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    Fin (2 * n) := (revStep first π (revRem first π r.val) (revRem_card_ge_two first π r)).1
private def revBobPos (first : Player) {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    Fin (2 * n) := (revStep first π (revRem first π r.val) (revRem_card_ge_two first π r)).2.1
private lemma revRem_succ_eq (first : Player) {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    revRem first π (r.val + 1) =
      ((revRem first π r.val).erase (revAlicePos first π r)).erase (revBobPos first π r) := by
  have h2 := revRem_card_ge_two first π r; rw [revRem]; simp only [h2, ↓reduceDIte]
  exact (revStep_mem_ne_card first π (revRem first π r.val) h2).2.2.2.1
private lemma revRem_mono (first : Player) {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ n) : revRem first π s ⊆ revRem first π r := by
  induction s with
  | zero => rw [show r = 0 by omega]
  | succ s ih =>
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · exact Finset.Subset.rfl
    · have hsub : revRem first π (s + 1) ⊆ revRem first π s := by
        change revRem first π ((⟨s, hs⟩ : Fin n).val + 1) ⊆ _
        rw [revRem_succ_eq]; exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      exact hsub.trans (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_lt hs))
private lemma rev_cover (first : Player) {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) :
    p ∈ Set.range (revAlicePos first π) ∨ p ∈ Set.range (revBobPos first π) := by
  by_contra hnot
  have hmem : ∀ k ≤ n, p ∈ revRem first π k := fun k hk ↦ by
    induction k with
    | zero => rw [revRem]; exact Finset.mem_univ p
    | succ k ih =>
      let kf : Fin n := ⟨k, hk⟩; change p ∈ revRem first π (kf.val + 1); rw [revRem_succ_eq]
      exact Finset.mem_erase.mpr ⟨fun h ↦ hnot (Or.inr ⟨kf, h.symm⟩),
        Finset.mem_erase.mpr ⟨fun h ↦ hnot (Or.inl ⟨kf, h.symm⟩), ih (Nat.le_of_lt hk)⟩⟩
  have hc := revRem_card first π (r := n) le_rfl
  simp only [Nat.sub_self, mul_zero, Finset.card_eq_zero] at hc
  exact Finset.notMem_empty p (hc ▸ hmem n le_rfl)
private lemma revAlicePos_lt_of_mem_succ (first : Player) {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (r : Fin n) {q : Fin (2 * n)} (hq : q ∈ revRem first π (r.val + 1)) :
    revAlicePos first π r < q := by
  rw [revRem_succ_eq] at hq; have h2 := revRem_card_ge_two first π r
  have hne := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hq)).symm
  cases first
  · rw [finset_erase_comm] at hq; exact lt_of_le_of_ne ((aliceFirstReverseStep_spec π _ h2).2.2.2.1
      q (Finset.mem_of_mem_erase hq)) hne
  · exact lt_of_le_of_ne ((bobFirstReverseStep_spec π _ h2).2.2.1 q
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))) hne
private lemma pi_revBobPos_lt_of_mem_succ (first : Player) {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (r : Fin n) {q : Fin (2 * n)} (hq : q ∈ revRem first π (r.val + 1)) :
    π (revBobPos first π r) < π q := by
  rw [revRem_succ_eq] at hq; have h2 := revRem_card_ge_two first π r
  have hle : π (revBobPos first π r) ≤ π q := by
    cases first
    · exact (aliceFirstReverseStep_spec π _ h2).2.2.1 q
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))
    · exact (bobFirstReverseStep_spec π _ h2).2.2.2.1 q (Finset.mem_of_mem_erase hq)
  exact lt_of_le_of_ne hle fun heq ↦ Finset.ne_of_mem_erase hq (π.injective heq.symm)
private lemma revAlicePos_strictMono (first : Player) {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    StrictMono (revAlicePos first π) := fun r s hrs ↦
  revAlicePos_lt_of_mem_succ first π r (revRem_mono first π (Nat.succ_le_of_lt hrs)
    (Nat.le_of_lt s.isLt) (revStep_mem_ne_card first π _ _).1)
private lemma pi_revBobPos_strictMono (first : Player) {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    StrictMono (fun r ↦ π (revBobPos first π r)) := fun r s hrs ↦
  pi_revBobPos_lt_of_mem_succ first π r (revRem_mono first π (Nat.succ_le_of_lt hrs)
    (Nat.le_of_lt s.isLt) (revStep_mem_ne_card first π _ _).2.1)
private lemma rev_disjoint (first : Player) {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (r s : Fin n) : revAlicePos first π r ≠ revBobPos first π s := by
  rcases lt_trichotomy r s with hrs | rfl | hsr
  · exact (revAlicePos_lt_of_mem_succ first π r (revRem_mono first π (Nat.succ_le_of_lt hrs)
      (Nat.le_of_lt s.isLt) (revStep_mem_ne_card first π _ _).2.1)).ne
  · exact (revStep_mem_ne_card first π _ _).2.2.1
  · exact fun heq ↦ (pi_revBobPos_lt_of_mem_succ first π s (revRem_mono first π
      (Nat.succ_le_of_lt hsr) (Nat.le_of_lt r.isLt)
      (revStep_mem_ne_card first π _ _).1)).ne (congrArg π heq.symm)

/-- Remaining morsel set after `r` reverse-crossout rounds (Alice-first forward play). -/
def aliceFirstRem {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) : ℕ → Finset (Fin (2 * n)) :=
  revRem .alice π
/-- Remaining morsel set after `r` reverse-crossout rounds (Bob-first forward play). -/
def bobFirstRem {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) : ℕ → Finset (Fin (2 * n)) :=
  revRem .bob π
@[simp] theorem aliceFirstRem_zero {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    aliceFirstRem π 0 = Finset.univ := by rfl
@[simp] theorem bobFirstRem_zero {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    bobFirstRem π 0 = Finset.univ := by rfl
theorem aliceFirstRem_card {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) {r : ℕ} (hr : r ≤ n) :
    (aliceFirstRem π r).card = 2 * (n - r) := revRem_card .alice π hr
theorem bobFirstRem_card {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) {r : ℕ} (hr : r ≤ n) :
    (bobFirstRem π r).card = 2 * (n - r) := revRem_card .bob π hr
theorem aliceFirstRem_card_ge_two {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    2 ≤ (aliceFirstRem π r.val).card := revRem_card_ge_two .alice π r
theorem bobFirstRem_card_ge_two {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    2 ≤ (bobFirstRem π r.val).card := revRem_card_ge_two .bob π r
/-- Reverse-indexed morsel picked by Alice at reverse step `r` (Alice-first play). -/
def aliceFirstRevAlicePos {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) : Fin (2 * n) :=
  revAlicePos .alice π r
/-- Reverse-indexed morsel picked by Bob at reverse step `r` (Alice-first play). -/
def aliceFirstRevBobPos {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) : Fin (2 * n) :=
  revBobPos .alice π r
/-- Reverse-indexed morsel picked by Alice at reverse step `r` (Bob-first play). -/
def bobFirstRevAlicePos {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) : Fin (2 * n) :=
  revAlicePos .bob π r
/-- Reverse-indexed morsel picked by Bob at reverse step `r` (Bob-first play). -/
def bobFirstRevBobPos {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) : Fin (2 * n) :=
  revBobPos .bob π r
theorem aliceFirstRevAlicePos_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    aliceFirstRevAlicePos π r = (aliceFirstReverseStep π (aliceFirstRem π r.val)
      (aliceFirstRem_card_ge_two π r)).1 := by rfl
theorem aliceFirstRevBobPos_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    aliceFirstRevBobPos π r = (aliceFirstReverseStep π (aliceFirstRem π r.val)
      (aliceFirstRem_card_ge_two π r)).2.1 := by rfl
theorem bobFirstRevAlicePos_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    bobFirstRevAlicePos π r = (bobFirstReverseStep π (bobFirstRem π r.val)
      (bobFirstRem_card_ge_two π r)).1 := by rfl
theorem bobFirstRevBobPos_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    bobFirstRevBobPos π r = (bobFirstReverseStep π (bobFirstRem π r.val)
      (bobFirstRem_card_ge_two π r)).2.1 := by rfl
/-- Forward-indexed morsel `a_m` eaten by Alice on turn `m` (Alice-first play). -/
def aliceFirstAlicePos {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (m : Fin n) : Fin (2 * n) :=
  aliceFirstRevAlicePos π ⟨n - 1 - m.val, by omega⟩
/-- Forward-indexed morsel `b_m` eaten by Bob on turn `m` (Alice-first play). -/
def aliceFirstBobPos {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (m : Fin n) : Fin (2 * n) :=
  aliceFirstRevBobPos π ⟨n - 1 - m.val, by omega⟩
/-- Forward-indexed morsel `a'_m` eaten by Alice on turn `m` (Bob-first play). -/
def bobFirstAlicePos {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (m : Fin n) : Fin (2 * n) :=
  bobFirstRevAlicePos π ⟨n - 1 - m.val, by omega⟩
/-- Forward-indexed morsel `b'_m` eaten by Bob on turn `m` (Bob-first play). -/
def bobFirstBobPos {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (m : Fin n) : Fin (2 * n) :=
  bobFirstRevBobPos π ⟨n - 1 - m.val, by omega⟩
theorem aliceFirstAlicePos_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (m : Fin n) :
    aliceFirstAlicePos π m = aliceFirstRevAlicePos π ⟨n - 1 - m.val, by omega⟩ := by rfl
theorem aliceFirstBobPos_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (m : Fin n) :
    aliceFirstBobPos π m = aliceFirstRevBobPos π ⟨n - 1 - m.val, by omega⟩ := by rfl
theorem bobFirstAlicePos_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (m : Fin n) :
    bobFirstAlicePos π m = bobFirstRevAlicePos π ⟨n - 1 - m.val, by omega⟩ := by rfl
theorem bobFirstBobPos_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (m : Fin n) :
    bobFirstBobPos π m = bobFirstRevBobPos π ⟨n - 1 - m.val, by omega⟩ := by rfl
/-- Optimal player allocation `w : Fin (2 * n) → Player` for Alice-first play. -/
def ethiopianAlloc {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) : Player :=
  if p ∈ Finset.univ.image (aliceFirstAlicePos π) then .alice else .bob
/-- Optimal player allocation `w' : Fin (2 * n) → Player` for Bob-first play. -/
def bobFirstAlloc {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) : Player :=
  if p ∈ Finset.univ.image (bobFirstAlicePos π) then .alice else .bob
theorem ethiopianAlloc_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) :
    ethiopianAlloc π p =
      if p ∈ Finset.univ.image (aliceFirstAlicePos π) then .alice else .bob := by rfl
theorem bobFirstAlloc_def {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) :
    bobFirstAlloc π p =
      if p ∈ Finset.univ.image (bobFirstAlicePos π) then .alice else .bob := by rfl

private lemma alloc_eq_alice_iff_aux {n : ℕ} (f : Fin n → Fin (2 * n)) (p : Fin (2 * n)) :
    (if p ∈ Finset.univ.image f then Player.alice else .bob) = .alice ↔ p ∈ Set.range f := by
  split_ifs with h <;> simp only [Finset.mem_image, Finset.mem_univ, true_and] at h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h
@[simp] theorem ethiopianAlloc_eq_alice_iff {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (p : Fin (2 * n)) : ethiopianAlloc π p = .alice ↔ p ∈ Set.range (aliceFirstAlicePos π) :=
  alloc_eq_alice_iff_aux (aliceFirstAlicePos π) p
@[simp] theorem bobFirstAlloc_eq_alice_iff {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (p : Fin (2 * n)) : bobFirstAlloc π p = .alice ↔ p ∈ Set.range (bobFirstAlicePos π) :=
  alloc_eq_alice_iff_aux (bobFirstAlicePos π) p
private lemma mem_range_rev_iff {n : ℕ} (f : Fin n → Fin (2 * n)) (p : Fin (2 * n)) :
    p ∈ Set.range (fun m : Fin n ↦ f ⟨n - 1 - m.val, by omega⟩) ↔ p ∈ Set.range f :=
  ⟨fun ⟨_, hm⟩ ↦ ⟨_, hm⟩, fun ⟨r, hr⟩ ↦ ⟨⟨n - 1 - r.val, by omega⟩, by
    dsimp only; rw [← hr]; congr 1; ext; dsimp only; omega⟩⟩
theorem mem_range_aliceFirstAlicePos_iff {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) :
    p ∈ Set.range (aliceFirstAlicePos π) ↔ p ∈ Set.range (aliceFirstRevAlicePos π) :=
  mem_range_rev_iff _ p
theorem mem_range_aliceFirstBobPos_iff {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) :
    p ∈ Set.range (aliceFirstBobPos π) ↔ p ∈ Set.range (aliceFirstRevBobPos π) :=
  mem_range_rev_iff _ p
theorem mem_range_bobFirstAlicePos_iff {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) :
    p ∈ Set.range (bobFirstAlicePos π) ↔ p ∈ Set.range (bobFirstRevAlicePos π) :=
  mem_range_rev_iff _ p
theorem mem_range_bobFirstBobPos_iff {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) :
    p ∈ Set.range (bobFirstBobPos π) ↔ p ∈ Set.range (bobFirstRevBobPos π) :=
  mem_range_rev_iff _ p

theorem aliceFirstRem_succ_eq {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    aliceFirstRem π (r.val + 1) = ((aliceFirstRem π r.val).erase
      (aliceFirstRevBobPos π r)).erase (aliceFirstRevAlicePos π r) := by
  rw [aliceFirstRem, revRem_succ_eq, finset_erase_comm]; rfl
theorem bobFirstRem_succ_eq {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    bobFirstRem π (r.val + 1) = ((bobFirstRem π r.val).erase
      (bobFirstRevAlicePos π r)).erase (bobFirstRevBobPos π r) := revRem_succ_eq .bob π r
theorem aliceFirstRem_mono {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) {r s : ℕ}
    (hrs : r ≤ s) (hs : s ≤ n) : aliceFirstRem π s ⊆ aliceFirstRem π r :=
  revRem_mono .alice π hrs hs
theorem bobFirstRem_mono {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) {r s : ℕ}
    (hrs : r ≤ s) (hs : s ≤ n) : bobFirstRem π s ⊆ bobFirstRem π r := revRem_mono .bob π hrs hs
theorem aliceFirstRevBobPos_mem {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    aliceFirstRevBobPos π r ∈ aliceFirstRem π r.val := (revStep_mem_ne_card .alice π _ _).2.1
theorem aliceFirstRevAlicePos_mem {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    aliceFirstRevAlicePos π r ∈ aliceFirstRem π r.val := (revStep_mem_ne_card .alice π _ _).1
theorem aliceFirstRev_ne {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    aliceFirstRevAlicePos π r ≠ aliceFirstRevBobPos π r := (revStep_mem_ne_card .alice π _ _).2.2.1
theorem aliceFirstRevAlicePos_not_mem_succ {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    aliceFirstRevAlicePos π r ∉ aliceFirstRem π (r.val + 1) :=
  aliceFirstRem_succ_eq π r ▸ Finset.notMem_erase _ _
theorem aliceFirstRevBobPos_not_mem_succ {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    aliceFirstRevBobPos π r ∉ aliceFirstRem π (r.val + 1) := fun h ↦
  Finset.notMem_erase _ _ (Finset.mem_of_mem_erase (aliceFirstRem_succ_eq π r ▸ h))
theorem bobFirstRevAlicePos_mem {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    bobFirstRevAlicePos π r ∈ bobFirstRem π r.val := (revStep_mem_ne_card .bob π _ _).1
theorem bobFirstRevBobPos_mem {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    bobFirstRevBobPos π r ∈ bobFirstRem π r.val := (revStep_mem_ne_card .bob π _ _).2.1
theorem bobFirstRev_ne {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    bobFirstRevAlicePos π r ≠ bobFirstRevBobPos π r := (revStep_mem_ne_card .bob π _ _).2.2.1
theorem bobFirstRevAlicePos_not_mem_succ {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    bobFirstRevAlicePos π r ∉ bobFirstRem π (r.val + 1) := fun h ↦
  Finset.notMem_erase _ _ (Finset.mem_of_mem_erase (bobFirstRem_succ_eq π r ▸ h))
theorem bobFirstRevBobPos_not_mem_succ {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    bobFirstRevBobPos π r ∉ bobFirstRem π (r.val + 1) :=
  bobFirstRem_succ_eq π r ▸ Finset.notMem_erase _ _
theorem aliceFirstRevAlicePos_strictMono {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    StrictMono (aliceFirstRevAlicePos π) := revAlicePos_strictMono .alice π
theorem aliceFirstRevAlicePos_lt_bob_of_lt {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    {r s : Fin n} (hrs : r < s) : aliceFirstRevAlicePos π r < aliceFirstRevBobPos π s :=
  revAlicePos_lt_of_mem_succ .alice π r (aliceFirstRem_mono π (Nat.succ_le_of_lt hrs)
    (Nat.le_of_lt s.isLt) (aliceFirstRevBobPos_mem π s))
theorem pi_aliceFirstRevBobPos_strictMono {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    StrictMono (fun r ↦ π (aliceFirstRevBobPos π r)) := pi_revBobPos_strictMono .alice π
theorem aliceFirstRevBobPos_injective {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    Function.Injective (aliceFirstRevBobPos π) :=
  fun _ _ h ↦ (pi_aliceFirstRevBobPos_strictMono π).injective (congrArg π h)
theorem pi_aliceFirstRevBobPos_lt_alice {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    π (aliceFirstRevBobPos π r) < π (aliceFirstRevAlicePos π r) :=
  lt_of_le_of_ne ((aliceFirstReverseStep_spec π _ _).2.2.1 _ (aliceFirstRevAlicePos_mem π r))
    fun h ↦ aliceFirstRev_ne π r (π.injective h.symm)
theorem bobFirstRevAlicePos_strictMono {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    StrictMono (bobFirstRevAlicePos π) := revAlicePos_strictMono .bob π
theorem pi_bobFirstRevBobPos_strictMono {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    StrictMono (fun r ↦ π (bobFirstRevBobPos π r)) := pi_revBobPos_strictMono .bob π
theorem bobFirstRevBobPos_injective {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    Function.Injective (bobFirstRevBobPos π) :=
  fun _ _ h ↦ (pi_bobFirstRevBobPos_strictMono π).injective (congrArg π h)
theorem bobFirstRevAlicePos_lt_bob {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r : Fin n) :
    bobFirstRevAlicePos π r < bobFirstRevBobPos π r :=
  lt_of_le_of_ne ((bobFirstReverseStep_spec π _ _).2.2.1 _ (bobFirstRevBobPos_mem π r))
    (bobFirstRev_ne π r)
theorem aliceFirstRev_disjoint {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r s : Fin n) :
    aliceFirstRevAlicePos π r ≠ aliceFirstRevBobPos π s := rev_disjoint .alice π r s
theorem bobFirstRev_disjoint {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (r s : Fin n) :
    bobFirstRevAlicePos π r ≠ bobFirstRevBobPos π s := rev_disjoint .bob π r s
theorem aliceFirstRev_cover {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) :
    p ∈ Set.range (aliceFirstRevAlicePos π) ∨ p ∈ Set.range (aliceFirstRevBobPos π) :=
  rev_cover .alice π p
theorem bobFirstRev_cover {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) :
    p ∈ Set.range (bobFirstRevAlicePos π) ∨ p ∈ Set.range (bobFirstRevBobPos π) :=
  rev_cover .bob π p

private lemma alloc_eq_bob_iff_aux {n : ℕ} (f : Fin (2 * n) → Player)
    (gA gB : Fin n → Fin (2 * n)) (hA : ∀ p, f p = .alice ↔ p ∈ Set.range gA)
    (hdisj : ∀ r s, gA r ≠ gB s) (hcov : ∀ p, p ∈ Set.range gA ∨ p ∈ Set.range gB)
    (p : Fin (2 * n)) : f p = .bob ↔ p ∈ Set.range gB := by
  have hne : f p = .bob ↔ f p ≠ .alice := by cases h : f p <;> simp
  rw [hne, ne_eq, hA p]
  exact ⟨fun hp ↦ (hcov p).resolve_left hp, fun ⟨s, hs⟩ ⟨r, hr⟩ ↦ hdisj r s (hs ▸ hr)⟩
@[simp] theorem ethiopianAlloc_eq_bob_iff {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (p : Fin (2 * n)) : ethiopianAlloc π p = .bob ↔ p ∈ Set.range (aliceFirstBobPos π) :=
  (alloc_eq_bob_iff_aux (ethiopianAlloc π) (aliceFirstRevAlicePos π) (aliceFirstRevBobPos π)
    (fun q ↦ (ethiopianAlloc_eq_alice_iff π q).trans (mem_range_aliceFirstAlicePos_iff π q))
    (aliceFirstRev_disjoint π) (aliceFirstRev_cover π) p).trans
    (mem_range_aliceFirstBobPos_iff π p).symm
@[simp] theorem bobFirstAlloc_eq_bob_iff {n : ℕ} (π : Equiv.Perm (Fin (2 * n)))
    (p : Fin (2 * n)) : bobFirstAlloc π p = .bob ↔ p ∈ Set.range (bobFirstBobPos π) :=
  (alloc_eq_bob_iff_aux (bobFirstAlloc π) (bobFirstRevAlicePos π) (bobFirstRevBobPos π)
    (fun q ↦ (bobFirstAlloc_eq_alice_iff π q).trans (mem_range_bobFirstAlicePos_iff π q))
    (bobFirstRev_disjoint π) (bobFirstRev_cover π) p).trans
    (mem_range_bobFirstBobPos_iff π p).symm
/-- Alice eats her morsels from right to left (`arXiv1.tex:956`). -/
theorem aliceFirstAlicePos_strictAnti {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    StrictAnti (aliceFirstAlicePos π) := fun _ _ hm ↦
  aliceFirstRevAlicePos_strictMono π (Fin.mk_lt_mk.mpr (by omega))
/-- Alice eats her morsels from right to left in Bob-first play as well. -/
theorem bobFirstAlicePos_strictAnti {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    StrictAnti (bobFirstAlicePos π) := fun _ _ hm ↦
  bobFirstRevAlicePos_strictMono π (Fin.mk_lt_mk.mpr (by omega))
/-- Bob eats morsels in strictly decreasing `π`-value order (`arXiv1.tex:956`). -/
theorem pi_aliceFirstBobPos_strictAnti {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    StrictAnti (fun m ↦ π (aliceFirstBobPos π m)) := fun _ _ hm ↦
  pi_aliceFirstRevBobPos_strictMono π (Fin.mk_lt_mk.mpr (by omega))
/-- Bob eats morsels in strictly decreasing `π`-value order in Bob-first play as well. -/
theorem pi_bobFirstBobPos_strictAnti {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    StrictAnti (fun m ↦ π (bobFirstBobPos π m)) := fun _ _ hm ↦
  pi_bobFirstRevBobPos_strictMono π (Fin.mk_lt_mk.mpr (by omega))
private lemma card_filter_eq_of_inj {n : ℕ} (P : Fin (2 * n) → Prop) [DecidablePred P]
    (f : Fin n → Fin (2 * n)) (hf : Function.Injective f) (hiff : ∀ p, P p ↔ p ∈ Set.range f) :
    (Finset.univ.filter P).card = n := by
  conv_rhs => rw [← Fintype.card_fin n]
  refine (Finset.card_bij (fun r _ ↦ f r)
    (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff _).mpr ⟨r, rfl⟩⟩)
    (fun _ _ _ _ h ↦ hf h) fun p hp ↦ ?_).symm
  obtain ⟨r, rfl⟩ := (hiff p).mp (Finset.mem_filter.mp hp).2; exact ⟨r, Finset.mem_univ _, rfl⟩
theorem card_ethiopianAlloc_alice {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    (Finset.univ.filter fun p : Fin (2 * n) ↦ ethiopianAlloc π p = .alice).card = n :=
  card_filter_eq_of_inj _ (aliceFirstRevAlicePos π) (aliceFirstRevAlicePos_strictMono π).injective
    (fun p ↦ (ethiopianAlloc_eq_alice_iff π p).trans (mem_range_aliceFirstAlicePos_iff π p))
theorem card_ethiopianAlloc_bob {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    (Finset.univ.filter fun p : Fin (2 * n) ↦ ethiopianAlloc π p = .bob).card = n :=
  card_filter_eq_of_inj _ (aliceFirstRevBobPos π) (aliceFirstRevBobPos_injective π)
    (fun p ↦ (ethiopianAlloc_eq_bob_iff π p).trans (mem_range_aliceFirstBobPos_iff π p))
theorem card_bobFirstAlloc_alice {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    (Finset.univ.filter fun p : Fin (2 * n) ↦ bobFirstAlloc π p = .alice).card = n :=
  card_filter_eq_of_inj _ (bobFirstRevAlicePos π) (bobFirstRevAlicePos_strictMono π).injective
    (fun p ↦ (bobFirstAlloc_eq_alice_iff π p).trans (mem_range_bobFirstAlicePos_iff π p))
theorem card_bobFirstAlloc_bob {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    (Finset.univ.filter fun p : Fin (2 * n) ↦ bobFirstAlloc π p = .bob).card = n :=
  card_filter_eq_of_inj _ (bobFirstRevBobPos π) (bobFirstRevBobPos_injective π)
    (fun p ↦ (bobFirstAlloc_eq_bob_iff π p).trans (mem_range_bobFirstBobPos_iff π p))

/-! ### Backward-induction optimality link (`[KC71, LS12]`) -/

/-- Alice's exponential utility `∑ p ∈ A, 2 ^ (π p).val`, encoding strict lexicographic
preference for larger `π`-values (`[KC71, LS12]`). -/
def aliceUtility {m : ℕ} (π : Equiv.Perm (Fin m)) (A : Finset (Fin m)) : ℕ :=
  ∑ p ∈ A, 2 ^ (π p).val
/-- Bob's exponential utility `∑ p ∈ B, 2 ^ p.val`, encoding strict lexicographic preference for
larger positions (`[KC71, LS12]`). -/
def bobUtility {m : ℕ} (B : Finset (Fin m)) : ℕ := ∑ p ∈ B, 2 ^ p.val
theorem aliceUtility_def {m : ℕ} (π : Equiv.Perm (Fin m)) (A : Finset (Fin m)) :
    aliceUtility π A = ∑ p ∈ A, 2 ^ (π p).val := by rfl
theorem bobUtility_def {m : ℕ} (B : Finset (Fin m)) :
    bobUtility B = ∑ p ∈ B, 2 ^ p.val := by rfl

private lemma aliceUtility_eq_bobUtility_image {m : ℕ} (π : Equiv.Perm (Fin m))
    (A : Finset (Fin m)) : aliceUtility π A = bobUtility (A.image π) := by
  rw [aliceUtility_def, bobUtility_def, Finset.sum_image]; exact fun _ _ _ _ h ↦ π.injective h
private lemma aliceUtility_insert {m : ℕ} (π : Equiv.Perm (Fin m)) {a : Fin m}
    {A : Finset (Fin m)} (ha : a ∉ A) :
    aliceUtility π (insert a A) = 2 ^ (π a).val + aliceUtility π A := by
  rw [aliceUtility_def, aliceUtility_def, Finset.sum_insert ha]
private lemma sum_two_pow_range (k : ℕ) : (∑ i ∈ Finset.range k, 2 ^ i) + 1 = 2 ^ k := by
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

private lemma bobUtility_lt_of_max_symmDiff {m : ℕ} {A B : Finset (Fin m)} {x : Fin m}
    (hxB : x ∈ B) (hxA : x ∉ A) (hhi : ∀ y : Fin m, x < y → (y ∈ A ↔ y ∈ B)) :
    bobUtility A < bobUtility B := by
  let Bhi := B.filter (x < ·)
  have hnot : A.filter (fun y ↦ ¬ y < x) = Bhi := by
    ext y; simp only [Bhi, Finset.mem_filter, not_lt]
    exact ⟨fun ⟨hy, h⟩ ↦ have hlt := lt_of_le_of_ne h (fun e ↦ hxA (e ▸ hy));
        ⟨(hhi y hlt).mp hy, hlt⟩, fun ⟨hy, hxy⟩ ↦ ⟨(hhi y hxy).mpr hy, hxy.le⟩⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not A (· < x) (fun p ↦ 2 ^ p.val)
  rw [hnot] at hsplit
  have hAlo : ∑ p ∈ A.filter (· < x), 2 ^ p.val < 2 ^ x.val := by
    calc ∑ p ∈ A.filter (· < x), 2 ^ p.val
        ≤ ∑ p ∈ Finset.univ.filter (fun y : Fin m ↦ y.val < x.val), 2 ^ p.val :=
          Finset.sum_le_sum_of_subset fun y hy ↦
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩
      _ = ∑ k ∈ Finset.range x.val, 2 ^ k := Finset.sum_bij (fun p _ ↦ p.val)
          (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2) (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) x.isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩) (fun _ _ ↦ rfl)
      _ < 2 ^ x.val := by have := sum_two_pow_range x.val; omega
  have hBle : 2 ^ x.val + ∑ p ∈ Bhi, 2 ^ p.val ≤ bobUtility B := by
    have hsum := Finset.sum_le_sum_of_subset (f := fun p : Fin m ↦ 2 ^ p.val)
      (s := insert x Bhi) (t := B) fun y hy ↦
        (Finset.mem_insert.mp hy).elim (· ▸ hxB) fun h ↦ (Finset.mem_filter.mp h).1
    rwa [Finset.sum_insert fun h ↦ lt_irrefl x (Finset.mem_filter.mp h).2] at hsum
  rw [bobUtility_def, ← hsplit]; omega

private lemma sdiff_union_nonempty {α : Type*} [DecidableEq α] {A B : Finset α} (hne : A ≠ B) :
    ((A \ B) ∪ (B \ A)).Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun h ↦ hne (Finset.Subset.antisymm
    (Finset.sdiff_eq_empty_iff_subset.mp (Finset.union_eq_empty.mp h).1)
    (Finset.sdiff_eq_empty_iff_subset.mp (Finset.union_eq_empty.mp h).2))
private lemma sdiff_symmDiff_hi {m : ℕ} {A B : Finset (Fin m)} (hne : A ≠ B) :
    let x := ((A \ B) ∪ (B \ A)).max' (sdiff_union_nonempty hne)
    x ∈ (A \ B) ∪ (B \ A) ∧ ∀ y : Fin m, x < y → (y ∈ A ↔ y ∈ B) :=
  ⟨Finset.max'_mem _ _, fun y hy ↦ by_contra fun hiff ↦
    absurd (Finset.le_max' ((A \ B) ∪ (B \ A)) y
      (by simp only [Finset.mem_union, Finset.mem_sdiff]; tauto)) (not_le_of_gt hy)⟩

/-- Strictly monotonic lexicographic characterization of `bobUtility`: `A` has strictly lower
utility than `B` iff the largest position in the symmetric difference lies in `B`. -/
theorem bobUtility_lt_iff_max_mem {m : ℕ} {A B : Finset (Fin m)} (hne : A ≠ B) :
    bobUtility A < bobUtility B ↔ ((A \ B) ∪ (B \ A)).max' (Finset.nonempty_iff_ne_empty.mpr fun h ↦
      hne (Finset.Subset.antisymm
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.union_eq_empty.mp h).1)
        (Finset.sdiff_eq_empty_iff_subset.mp (Finset.union_eq_empty.mp h).2))) ∈ B := by
  obtain ⟨hxS, hhi⟩ := sdiff_symmDiff_hi hne
  set x := ((A \ B) ∪ (B \ A)).max' (sdiff_union_nonempty hne)
  refine ⟨fun hlt ↦ by_contra fun hxB ↦ ?_, fun hxB ↦ ?_⟩
  · have hxA : x ∈ A := by simp only [Finset.mem_union, Finset.mem_sdiff] at hxS; tauto
    have := bobUtility_lt_of_max_symmDiff hxA hxB (fun y hy ↦ (hhi y hy).symm); omega
  · have hxA : x ∉ A := by simp only [Finset.mem_union, Finset.mem_sdiff] at hxS; tauto
    exact bobUtility_lt_of_max_symmDiff hxB hxA hhi
theorem bobUtility_injective {m : ℕ} : Function.Injective (bobUtility (m := m)) := by
  intro A B h; by_contra hne
  obtain ⟨hxS, hhi⟩ := sdiff_symmDiff_hi hne
  set x := ((A \ B) ∪ (B \ A)).max' (sdiff_union_nonempty hne)
  by_cases hxB : x ∈ B
  · have := bobUtility_lt_of_max_symmDiff hxB
      (by simp only [Finset.mem_union, Finset.mem_sdiff] at hxS; tauto) hhi; omega
  · have := bobUtility_lt_of_max_symmDiff
      (by simp only [Finset.mem_union, Finset.mem_sdiff] at hxS; tauto)
      hxB (fun y hy ↦ (hhi y hy).symm); omega
theorem aliceUtility_injective {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Function.Injective (aliceUtility π) := fun _ _ h ↦ by
  rw [aliceUtility_eq_bobUtility_image, aliceUtility_eq_bobUtility_image] at h
  have himg := bobUtility_injective h; ext x; have hx := Finset.ext_iff.mp himg (π x)
  simpa only [Finset.mem_image, π.injective.eq_iff, exists_eq_right] using hx

/-- Player making the last move on a set of size `k` starting from `turn`. -/
def lastPlayer (turn : Player) (k : ℕ) : Player := if k % 2 = 1 then turn else turn.other
@[simp] theorem lastPlayer_even (turn : Player) {k : ℕ} (hk : Even k) :
    lastPlayer turn k = turn.other := by rcases hk with ⟨r, rfl⟩; simp [lastPlayer]; omega
@[simp] theorem lastPlayer_odd (turn : Player) {k : ℕ} (hk : Odd k) :
    lastPlayer turn k = turn := by
  rcases hk with ⟨r, rfl⟩; simp [lastPlayer, show (2 * r + 1) % 2 = 1 by omega]
private lemma lastPlayer_erase {turn : Player} {m : ℕ} {rem : Finset (Fin m)} {x : Fin m}
    (hx : x ∈ rem) : lastPlayer turn (rem.erase x).card = (lastPlayer turn rem.card).other := by
  rw [Finset.card_erase_of_mem hx]; have h1 : 1 ≤ rem.card := Finset.card_pos.mpr ⟨x, hx⟩
  cases turn <;> simp only [lastPlayer, Player.other] <;> split_ifs <;> first | rfl | omega

/-- One-step reverse-crossout outcome `(A, B)` starting from `(turn, rem)` (`[KC71, LS12]`). -/
def revOutcome {m : ℕ} (π : Equiv.Perm (Fin m)) (turn : Player)
    (rem : Finset (Fin m)) : Finset (Fin m) × Finset (Fin m) :=
  if h : rem.Nonempty then
    if lastPlayer turn rem.card = .bob then
      let b := pickMinVal π rem h; let r := revOutcome π turn (rem.erase b); (r.1, insert b r.2)
    else
      let a := pickMinPos rem h; let r := revOutcome π turn (rem.erase a); (insert a r.1, r.2)
  else (∅, ∅)
termination_by rem.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem (pickMinVal_mem π rem h)
  · exact Finset.card_erase_lt_of_mem (pickMinPos_mem rem h)

private lemma revOutcome_empty {m : ℕ} (π : Equiv.Perm (Fin m)) (turn : Player) :
    revOutcome π turn ∅ = (∅, ∅) := by rw [revOutcome]; simp
private lemma revOutcome_partition {m : ℕ} (π : Equiv.Perm (Fin m)) (turn : Player)
    (rem : Finset (Fin m)) : (revOutcome π turn rem).1 ∪ (revOutcome π turn rem).2 = rem ∧
      Disjoint (revOutcome π turn rem).1 (revOutcome π turn rem).2 := by
  induction hk : rem.card using Nat.strong_induction_on generalizing rem with
  | ind k ih =>
    rw [revOutcome]; split_ifs with hne hlast
    · have hb := pickMinVal_mem π rem hne
      obtain ⟨hun, hd⟩ := ih _ (hk ▸ Finset.card_erase_lt_of_mem hb) (rem.erase _) rfl
      exact ⟨by dsimp only; rw [Finset.union_insert, hun, Finset.insert_erase hb],
        Finset.disjoint_insert_right.mpr
          ⟨fun hm ↦ Finset.notMem_erase _ rem (hun ▸ Finset.mem_union_left _ hm), hd⟩⟩
    · have ha := pickMinPos_mem rem hne
      obtain ⟨hun, hd⟩ := ih _ (hk ▸ Finset.card_erase_lt_of_mem ha) (rem.erase _) rfl
      exact ⟨by dsimp only; rw [Finset.insert_union, hun, Finset.insert_erase ha],
        Finset.disjoint_insert_left.mpr
          ⟨fun hm ↦ Finset.notMem_erase _ rem (hun ▸ Finset.mem_union_right _ hm), hd⟩⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp only [Finset.empty_union, disjoint_self, Finset.bot_eq_empty, and_self]
private lemma revOutcome_subset {m : ℕ} (π : Equiv.Perm (Fin m)) (turn : Player)
    (rem : Finset (Fin m)) : (revOutcome π turn rem).1 ⊆ rem ∧ (revOutcome π turn rem).2 ⊆ rem :=
  have hp := revOutcome_partition π turn rem
  ⟨Finset.subset_union_left.trans hp.1.subset, Finset.subset_union_right.trans hp.1.subset⟩
private lemma not_mem_revOutcome_erase {m : ℕ} (π : Equiv.Perm (Fin m)) (t : Player)
    {rem : Finset (Fin m)} (x : Fin m) : x ∉ (revOutcome π t (rem.erase x)).1 := fun h ↦
  Finset.notMem_erase x rem ((revOutcome_subset π t _).1 h)
private lemma not_mem_revOutcome_erase2 {m : ℕ} (π : Equiv.Perm (Fin m)) (t : Player)
    {rem : Finset (Fin m)} (a b : Fin m) : a ∉ (revOutcome π t ((rem.erase a).erase b)).1 :=
  fun h ↦ Finset.notMem_erase a (rem.erase b)
    (finset_erase_comm rem b a ▸ (revOutcome_subset π t _).1 h)

private lemma revOutcome_step_bob_pick {m : ℕ} (π : Equiv.Perm (Fin m)) (turn : Player)
    {rem : Finset (Fin m)} (hne : rem.Nonempty) (hlast : lastPlayer turn rem.card = .bob) :
    revOutcome π turn rem = ((revOutcome π turn (rem.erase (pickMinVal π rem hne))).1,
      insert (pickMinVal π rem hne) (revOutcome π turn (rem.erase (pickMinVal π rem hne))).2) := by
  conv_lhs => rw [revOutcome]; simp only [hne, hlast, ↓reduceDIte, ↓reduceIte]
private lemma revOutcome_step_alice_pick {m : ℕ} (π : Equiv.Perm (Fin m)) (turn : Player)
    {rem : Finset (Fin m)} (hne : rem.Nonempty) (hlast : lastPlayer turn rem.card = .alice) :
    revOutcome π turn rem = (insert (pickMinPos rem hne)
      (revOutcome π turn (rem.erase (pickMinPos rem hne))).1,
      (revOutcome π turn (rem.erase (pickMinPos rem hne))).2) := by
  conv_lhs => rw [revOutcome]; simp only [hne, hlast, ↓reduceDIte, reduceCtorEq, ↓reduceIte]
private lemma revOutcome_fst_bob {m : ℕ} (π : Equiv.Perm (Fin m)) (t : Player)
    {rem : Finset (Fin m)} (hne : rem.Nonempty) (hl : lastPlayer t rem.card = .bob) :
    (revOutcome π t rem).1 = (revOutcome π t (rem.erase (pickMinVal π rem hne))).1 := by
  rw [revOutcome_step_bob_pick π t hne hl]
private lemma revOutcome_fst_alice {m : ℕ} (π : Equiv.Perm (Fin m)) (t : Player)
    {rem : Finset (Fin m)} (hne : rem.Nonempty) (hl : lastPlayer t rem.card = .alice) :
    (revOutcome π t rem).1 =
      insert (pickMinPos rem hne) (revOutcome π t (rem.erase (pickMinPos rem hne))).1 := by
  rw [revOutcome_step_alice_pick π t hne hl]
private lemma pi_pickMinVal_eq_pickMinPos {m : ℕ} (π : Equiv.Perm (Fin m)) (s : Finset (Fin m))
    (hs : s.Nonempty) :
    π (pickMinVal π s hs) = pickMinPos (s.image π) (Finset.image_nonempty.mpr hs) := by
  rw [pickMinVal, Equiv.apply_symm_apply]; rfl
private lemma pi_pickMinPos_eq_pickMinVal {m : ℕ} (π : Equiv.Perm (Fin m)) (s : Finset (Fin m))
    (hs : s.Nonempty) :
    π (pickMinPos s hs) = pickMinVal π.symm (s.image π) (Finset.image_nonempty.mpr hs) := by
  apply π.symm.injective; rw [Equiv.symm_apply_apply]
  have hs' : (s.image π).Nonempty := Finset.image_nonempty.mpr hs
  refine le_antisymm ?_ ?_
  · rcases Finset.mem_image.mp (pickMinVal_mem π.symm (s.image π) hs') with ⟨q, hq, hqeq⟩
    rw [← hqeq, Equiv.symm_apply_apply]; exact pickMinPos_le s hs hq
  · simpa [Equiv.symm_apply_apply] using
      pickMinVal_le π.symm (s.image π) hs' (Finset.mem_image_of_mem π (pickMinPos_mem s hs))
private lemma lastPlayer_other (turn : Player) (k : ℕ) :
    lastPlayer turn.other k = (lastPlayer turn k).other := by
  simp only [lastPlayer]; split_ifs <;> simp

private lemma revOutcome_dual {m : ℕ} (π : Equiv.Perm (Fin m)) (turn : Player)
    (rem : Finset (Fin m)) : revOutcome π.symm turn.other (rem.image π) =
      ((revOutcome π turn rem).2.image π, (revOutcome π turn rem).1.image π) := by
  induction hk : rem.card using Nat.strong_induction_on generalizing rem with
  | ind k ih =>
    by_cases hne : rem.Nonempty
    · have hne' : (rem.image π).Nonempty := Finset.image_nonempty.mpr hne
      have hcard := Finset.card_image_of_injective rem π.injective
      cases hlast : lastPlayer turn rem.card
      · rw [revOutcome_step_alice_pick π turn hne hlast, revOutcome_step_bob_pick π.symm turn.other
          hne' (by rw [hcard, lastPlayer_other, hlast, Player.other_alice]),
          (pi_pickMinPos_eq_pickMinVal π rem hne).symm, ← Finset.image_erase π.injective,
          ih _ (hk ▸ Finset.card_erase_lt_of_mem (pickMinPos_mem rem hne)) _ rfl,
          Finset.image_insert]
      · rw [revOutcome_step_bob_pick π turn hne hlast, revOutcome_step_alice_pick π.symm turn.other
          hne' (by rw [hcard, lastPlayer_other, hlast, Player.other_bob]),
          (pi_pickMinVal_eq_pickMinPos π rem hne).symm, ← Finset.image_erase π.injective,
          ih _ (hk ▸ Finset.card_erase_lt_of_mem (pickMinVal_mem π rem hne)) _ rfl,
          Finset.image_insert]
    · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.image_empty, revOutcome_empty]

private lemma revOutcome_even_step (first : Player) {m : ℕ} (π : Equiv.Perm (Fin m))
    (rem : Finset (Fin m)) (h2 : 2 ≤ rem.card) (heven : Even rem.card) :
    revOutcome π first rem =
      (insert (revStep first π rem h2).1 (revOutcome π first (revStep first π rem h2).2.2).1,
        insert (revStep first π rem h2).2.1
          (revOutcome π first (revStep first π rem h2).2.2).2) := by
  have hne : rem.Nonempty := Finset.card_pos.mp (by omega); rcases heven with ⟨k, hk⟩; cases first
  · have hb := pickMinVal_mem π rem hne
    rw [revOutcome_step_bob_pick π .alice hne (lastPlayer_even .alice ⟨k, hk⟩),
      revOutcome_step_alice_pick π .alice (card_erase_ge_one h2 hb)
        (lastPlayer_odd .alice (by rw [Finset.card_erase_of_mem hb]; exact ⟨k - 1, by omega⟩))]; rfl
  · have ha := pickMinPos_mem rem hne
    rw [revOutcome_step_alice_pick π .bob hne (lastPlayer_even .bob ⟨k, hk⟩),
      revOutcome_step_bob_pick π .bob (card_erase_ge_one h2 ha)
        (lastPlayer_odd .bob (by rw [Finset.card_erase_of_mem ha]; exact ⟨k - 1, by omega⟩))]; rfl

private lemma revOutcome_univ_eq (first : Player) {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    revOutcome π first Finset.univ =
      (Finset.univ.filter fun p ↦ p ∈ Set.range (revAlicePos first π),
        Finset.univ.filter fun p ↦ p ∈ Set.range (revBobPos first π)) := by
  have hA_sub : ∀ k ≤ n, (revOutcome π first (revRem first π (n - k))).1 =
      Finset.univ.filter fun p ↦ ∃ s : Fin n, n - k ≤ s.val ∧ p = revAlicePos first π s := by
    intro k hk; induction k with
    | zero =>
      have hc := revRem_card first π (r := n) le_rfl
      simp only [Nat.sub_self, mul_zero, Finset.card_eq_zero] at hc
      rw [Nat.sub_zero, hc, revOutcome_empty]; ext p
      simp [show ∀ s : Fin n, ¬(n ≤ s.val) from fun s ↦ Nat.not_le.mpr s.isLt]
    | succ k ih =>
      let rf : Fin n := ⟨n - (k + 1), by omega⟩; have h2 := revRem_card_ge_two first π rf
      have hev : Even (revRem first π rf.val).card := by
        rw [revRem_card first π (Nat.le_of_lt rf.isLt)]; exact ⟨n - rf.val, by omega⟩
      have hs := congrArg Prod.fst (revOutcome_even_step first π (revRem first π rf.val) h2 hev)
      have hsucc : (revStep first π (revRem first π rf.val) h2).2.2 = revRem first π (n - k) := by
        have hsub := (revStep_mem_ne_card first π (revRem first π rf.val) h2).2.2.2.1
        rw [show n - k = rf.val + 1 by dsimp [rf]; omega, revRem_succ_eq, hsub]; rfl
      dsimp only at hs; rw [hsucc, ih (Nat.le_of_succ_le hk)] at hs
      change (revOutcome π first (revRem first π rf.val)).1 = _ at hs
      rw [hs]; ext p; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h ↦ h.elim (⟨rf, le_rfl, ·⟩) fun ⟨s, hle, h'⟩ ↦ ⟨s, by dsimp [rf] at *; omega,
        h'⟩, fun ⟨s, hle, h'⟩ ↦ (eq_or_lt_of_le hle).elim
          (fun hEq ↦ Or.inl (h' ▸ congrArg _ (Fin.ext hEq.symm)))
          (fun hlt ↦ Or.inr ⟨s, by dsimp [rf] at *; omega, h'⟩)⟩
  have hA : (revOutcome π first Finset.univ).1 =
      Finset.univ.filter fun p ↦ p ∈ Set.range (revAlicePos first π) := by
    have h0 := hA_sub n le_rfl; rw [Nat.sub_self] at h0
    conv_lhs => rw [show (Finset.univ : Finset _) = revRem first π 0 from rfl, h0]
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_range]
    exact ⟨fun ⟨s, _, hs⟩ ↦ ⟨s, hs.symm⟩, fun ⟨s, hs⟩ ↦ ⟨s, Nat.zero_le _, hs.symm⟩⟩
  have hpart := revOutcome_partition π first (Finset.univ : Finset (Fin (2 * n)))
  refine Prod.ext hA ?_; ext p; have hdisj := Finset.disjoint_left.mp hpart.2
  have hun := Finset.ext_iff.mp hpart.1 p; rw [Finset.mem_union, hA] at hun; rw [hA] at hdisj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true] at hun hdisj ⊢
  exact ⟨fun hp ↦ (rev_cover first π p).resolve_left fun hc ↦ hdisj hc hp,
    fun ⟨s, hs⟩ ↦ hun.resolve_left fun ⟨r, hr⟩ ↦ rev_disjoint first π r s (hr.trans hs.symm)⟩
private lemma revOutcome_alice_univ_eq {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    revOutcome π .alice Finset.univ = (Finset.univ.filter fun p ↦ ethiopianAlloc π p = .alice,
      Finset.univ.filter fun p ↦ ethiopianAlloc π p = .bob) := by
  rw [revOutcome_univ_eq .alice π]; refine Prod.ext ?_ ?_ <;> ext p
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ethiopianAlloc_eq_alice_iff,
      mem_range_aliceFirstAlicePos_iff]; rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ethiopianAlloc_eq_bob_iff,
      mem_range_aliceFirstBobPos_iff]; rfl
private lemma revOutcome_bob_univ_eq {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    revOutcome π .bob Finset.univ = (Finset.univ.filter fun p ↦ bobFirstAlloc π p = .alice,
      Finset.univ.filter fun p ↦ bobFirstAlloc π p = .bob) := by
  rw [revOutcome_univ_eq .bob π]; refine Prod.ext ?_ ?_ <;> ext p
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, bobFirstAlloc_eq_alice_iff,
      mem_range_bobFirstAlicePos_iff]; rfl
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, bobFirstAlloc_eq_bob_iff,
      mem_range_bobFirstBobPos_iff]; rfl

private lemma aliceUtility_peel_two {m : ℕ} (π : Equiv.Perm (Fin m)) (turn : Player)
    {rem : Finset (Fin m)} (h2 : 2 ≤ rem.card) (hne : rem.Nonempty)
    (hne_ab : pickMinPos rem hne ≠ pickMinVal π rem hne) :
    aliceUtility π (revOutcome π turn rem).1 = 2 ^ (π (pickMinPos rem hne)).val +
      aliceUtility π (revOutcome π turn
        ((rem.erase (pickMinPos rem hne)).erase (pickMinVal π rem hne))).1 := by
  have ha₀ := pickMinPos_mem rem hne; have hb₀ := pickMinVal_mem π rem hne
  have hfst : (revOutcome π turn rem).1 = insert (pickMinPos rem hne)
      (revOutcome π turn ((rem.erase (pickMinPos rem hne)).erase (pickMinVal π rem hne))).1 := by
    cases hlast : lastPlayer turn rem.card
    · rw [revOutcome_fst_alice π turn hne hlast,
        revOutcome_fst_bob π turn (card_erase_ge_one h2 ha₀)
          (by rw [lastPlayer_erase ha₀, hlast]; rfl), pickMinVal_erase_of_ne π hne hne_ab]
    · rw [revOutcome_fst_bob π turn hne hlast,
        revOutcome_fst_alice π turn (card_erase_ge_one h2 hb₀)
          (by rw [lastPlayer_erase hb₀, hlast]; rfl), pickMinPos_erase_of_ne hne hne_ab.symm,
        finset_erase_comm]
  rw [hfst]; exact aliceUtility_insert π (not_mem_revOutcome_erase2 π turn _ _)
private lemma odd_card_erase {α : Type*} [DecidableEq α] {s : Finset α} {x : α}
    (hx : x ∈ s) (he : Even s.card) : Odd (s.erase x).card := by
  rw [Finset.card_erase_of_mem hx]; rcases he with ⟨r, _⟩
  have := Finset.card_pos.mpr ⟨x, hx⟩; exact ⟨r - 1, by omega⟩
private lemma even_card_erase {α : Type*} [DecidableEq α] {s : Finset α} {x : α}
    (hx : x ∈ s) (ho : Odd s.card) : Even (s.erase x).card := by
  rw [Finset.card_erase_of_mem hx]; rcases ho with ⟨r, _⟩; exact ⟨r, by omega⟩

private lemma revOutcome_alice_util_cmp {m : ℕ} (π : Equiv.Perm (Fin m)) :
    ∀ k (rem : Finset (Fin m)), rem.card = k →
      (Even k → aliceUtility π (revOutcome π .bob rem).1 ≤
        aliceUtility π (revOutcome π .alice rem).1) ∧
      (Odd k → ∀ b, b ∉ rem → (∀ x ∈ rem, π b < π x) →
        2 ^ (π b).val + aliceUtility π (revOutcome π .bob rem).1 <
          aliceUtility π (revOutcome π .alice rem).1) := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro rem hk; constructor
    · intro heven; by_cases hne : rem.Nonempty
      · have h2 : 2 ≤ rem.card := by
          rcases heven with ⟨r, _⟩; have := Finset.card_pos.mpr hne; omega
        let a₀ := pickMinPos rem hne; let b₀ := pickMinVal π rem hne
        have ha₀ := pickMinPos_mem rem hne; have hb₀ := pickMinVal_mem π rem hne
        by_cases heq : a₀ = b₀
        · rw [revOutcome_fst_bob π .alice hne (lastPlayer_even .alice (hk ▸ heven)),
            revOutcome_fst_alice π .bob hne (lastPlayer_even .bob (hk ▸ heven)),
            aliceUtility_insert π (not_mem_revOutcome_erase π .bob _),
            show pickMinPos rem hne = pickMinVal π rem hne from heq]
          exact le_of_lt ((ih _ (hk ▸ Finset.card_erase_lt_of_mem hb₀) (rem.erase b₀) rfl).2
            (odd_card_erase hb₀ (hk ▸ heven)) b₀ (Finset.notMem_erase _ _) fun x hx ↦
              pickMinVal_lt π rem hne (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
        · have hbm : b₀ ∈ rem.erase a₀ := Finset.mem_erase.mpr ⟨Ne.symm heq, hb₀⟩
          have hih := (ih _ (lt_trans (Finset.card_erase_lt_of_mem hbm)
            (hk ▸ Finset.card_erase_lt_of_mem ha₀)) _ rfl).1
            (even_card_erase hbm (odd_card_erase ha₀ (hk ▸ heven)))
          dsimp only [a₀, b₀] at hih
          rw [aliceUtility_peel_two π .alice h2 hne heq, aliceUtility_peel_two π .bob h2 hne heq]
          exact Nat.add_le_add_left hih _
      · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, revOutcome_empty, le_refl]
    · intro hodd b hb hblt
      have hne : rem.Nonempty := Finset.card_pos.mp (by rcases hodd with ⟨r, _⟩; omega)
      let a₀ := pickMinPos rem hne; let b₀ := pickMinVal π rem hne
      have ha₀ := pickMinPos_mem rem hne; have hb₀ := pickMinVal_mem π rem hne
      have hpow := Nat.pow_lt_pow_right (by decide : 1 < 2) (hblt a₀ ha₀)
      by_cases h1 : rem.card = 1
      · have hea : rem.erase a₀ = ∅ := by
          rw [← Finset.card_eq_zero, Finset.card_erase_of_mem ha₀, h1]
        have heb : rem.erase b₀ = ∅ := by
          rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hb₀, h1]
        dsimp only [a₀, b₀] at hea heb hpow
        rw [revOutcome_fst_alice π .alice hne (lastPlayer_odd .alice (hk ▸ hodd)),
          revOutcome_fst_bob π .bob hne (lastPlayer_odd .bob (hk ▸ hodd)),
          hea, heb, revOutcome_empty, revOutcome_empty,
          aliceUtility_insert π (Finset.notMem_empty _), aliceUtility_def]
        dsimp only; rw [Finset.sum_empty]; omega
      · have h2 : 2 ≤ rem.card := by rcases hodd with ⟨r, _⟩; omega
        by_cases heq : a₀ = b₀
        · rw [revOutcome_fst_alice π .alice hne (lastPlayer_odd .alice (hk ▸ hodd)),
            revOutcome_fst_bob π .bob hne (lastPlayer_odd .bob (hk ▸ hodd)),
            aliceUtility_insert π (not_mem_revOutcome_erase π .alice _),
            show pickMinVal π rem hne = pickMinPos rem hne from heq.symm]
          have hih := (ih _ (hk ▸ Finset.card_erase_lt_of_mem ha₀) (rem.erase a₀) rfl).1
            (even_card_erase ha₀ (hk ▸ hodd))
          dsimp only [a₀] at hih hpow; omega
        · have hbm : b₀ ∈ rem.erase a₀ := Finset.mem_erase.mpr ⟨Ne.symm heq, hb₀⟩
          have hih := (ih _ (lt_trans (Finset.card_erase_lt_of_mem hbm)
            (hk ▸ Finset.card_erase_lt_of_mem ha₀)) _ rfl).2
            (odd_card_erase hbm (even_card_erase ha₀ (hk ▸ hodd))) b
            (fun h ↦ hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
            (fun x hx ↦ hblt x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
          dsimp only [a₀, b₀] at hih
          rw [aliceUtility_peel_two π .alice h2 hne heq, aliceUtility_peel_two π .bob h2 hne heq]
          omega

/-- Backward-induction subgame-perfect equilibrium outcome `(A, B)` starting at `(turn, rem)`
for the finite 2-player alternating picking game with utilities `aliceUtility` and
`bobUtility` (`[KC71, LS12]`). -/
def IsSubgamePerfect {m : ℕ} (π : Equiv.Perm (Fin m)) (turn : Player)
    (rem A B : Finset (Fin m)) : Prop :=
  if rem = ∅ then A = ∅ ∧ B = ∅
  else match turn with
    | .alice => ∃ p : Fin m, if _hp : p ∈ rem then ∃ A',
        IsSubgamePerfect π .bob (rem.erase p) A' B ∧ A = insert p A' ∧
        ∀ q : Fin m, q ∈ rem → ∀ Aq Bq, IsSubgamePerfect π .bob (rem.erase q) Aq Bq →
          aliceUtility π (insert q Aq) ≤ aliceUtility π (insert p A')
      else False
    | .bob => ∃ p : Fin m, if _hp : p ∈ rem then ∃ B',
        IsSubgamePerfect π .alice (rem.erase p) A B' ∧ B = insert p B' ∧
        ∀ q : Fin m, q ∈ rem → ∀ Aq Bq, IsSubgamePerfect π .alice (rem.erase q) Aq Bq →
          bobUtility (insert q Bq) ≤ bobUtility (insert p B')
      else False
termination_by rem.card
decreasing_by all_goals exact Finset.card_erase_lt_of_mem ‹_›

@[simp] theorem isSubgamePerfect_empty {m : ℕ} (π : Equiv.Perm (Fin m)) (turn : Player)
    (A B : Finset (Fin m)) : IsSubgamePerfect π turn ∅ A B ↔ A = ∅ ∧ B = ∅ := by
  unfold IsSubgamePerfect; simp
theorem isSubgamePerfect_alice_iff {m : ℕ} (π : Equiv.Perm (Fin m))
    {rem : Finset (Fin m)} (hne : rem.Nonempty) (A B : Finset (Fin m)) :
    IsSubgamePerfect π .alice rem A B ↔ ∃ p ∈ rem, ∃ A',
      IsSubgamePerfect π .bob (rem.erase p) A' B ∧ A = insert p A' ∧
      ∀ q ∈ rem, ∀ Aq Bq, IsSubgamePerfect π .bob (rem.erase q) Aq Bq →
        aliceUtility π (insert q Aq) ≤ aliceUtility π (insert p A') := by
  conv_lhs => unfold IsSubgamePerfect; simp only [hne.ne_empty, ↓reduceIte]
  exact ⟨fun ⟨p, hp⟩ ↦ by split_ifs at hp with h; exact ⟨p, h, hp⟩,
         fun ⟨p, _, hp⟩ ↦ ⟨p, by split_ifs; exact hp⟩⟩
theorem isSubgamePerfect_bob_iff {m : ℕ} (π : Equiv.Perm (Fin m))
    {rem : Finset (Fin m)} (hne : rem.Nonempty) (A B : Finset (Fin m)) :
    IsSubgamePerfect π .bob rem A B ↔ ∃ p ∈ rem, ∃ B',
      IsSubgamePerfect π .alice (rem.erase p) A B' ∧ B = insert p B' ∧
      ∀ q ∈ rem, ∀ Aq Bq, IsSubgamePerfect π .alice (rem.erase q) Aq Bq →
        bobUtility (insert q Bq) ≤ bobUtility (insert p B') := by
  conv_lhs => unfold IsSubgamePerfect; simp only [hne.ne_empty, ↓reduceIte]
  exact ⟨fun ⟨p, hp⟩ ↦ by split_ifs at hp with h; exact ⟨p, h, hp⟩,
         fun ⟨p, _, hp⟩ ↦ ⟨p, by split_ifs; exact hp⟩⟩

private lemma isSubgamePerfect_partition {m : ℕ} {π : Equiv.Perm (Fin m)} (turn : Player)
    (rem A B : Finset (Fin m)) : IsSubgamePerfect π turn rem A B → A ∪ B = rem ∧ Disjoint A B := by
  induction hk : rem.card using Nat.strong_induction_on generalizing turn rem A B with
  | ind k ih =>
    intro hsp; rcases rem.eq_empty_or_nonempty with rfl | hne
    · rw [isSubgamePerfect_empty] at hsp; rcases hsp with ⟨rfl, rfl⟩; simp
    · cases turn
      · rw [isSubgamePerfect_alice_iff π hne] at hsp; rcases hsp with ⟨p, hp, A', hsub, rfl, _⟩
        obtain ⟨hun, hd⟩ := ih _ (hk ▸ Finset.card_erase_lt_of_mem hp) .bob _ A' B rfl hsub
        exact ⟨by rw [Finset.insert_union, hun, Finset.insert_erase hp],
          Finset.disjoint_insert_left.mpr
            ⟨fun h ↦ Finset.notMem_erase p rem (hun ▸ Finset.mem_union_right _ h), hd⟩⟩
      · rw [isSubgamePerfect_bob_iff π hne] at hsp; rcases hsp with ⟨p, hp, B', hsub, rfl, _⟩
        obtain ⟨hun, hd⟩ := ih _ (hk ▸ Finset.card_erase_lt_of_mem hp) .alice _ A B' rfl hsub
        exact ⟨by rw [Finset.union_insert, hun, Finset.insert_erase hp],
          Finset.disjoint_insert_right.mpr
            ⟨fun h ↦ Finset.notMem_erase p rem (hun ▸ Finset.mem_union_left _ h), hd⟩⟩
private lemma eq_of_union_disjoint {α : Type*} [DecidableEq α] {A B₀ B rem : Finset α}
    (h1 : A ∪ B = rem) (hd1 : Disjoint A B) (h2 : A ∪ B₀ = rem) (hd2 : Disjoint A B₀) :
    B = B₀ := by
  ext x; have hx1 := Finset.ext_iff.mp h1 x; have hx2 := Finset.ext_iff.mp h2 x
  have d1 : x ∈ A → x ∉ B := fun h ↦ Finset.disjoint_left.mp hd1 h
  have d2 : x ∈ A → x ∉ B₀ := fun h ↦ Finset.disjoint_left.mp hd2 h
  simp only [Finset.mem_union] at hx1 hx2; tauto
private lemma isSubgamePerfect_unique {m : ℕ} {π : Equiv.Perm (Fin m)} {turn : Player}
    {rem A₀ B₀ A B : Finset (Fin m)}
    (h0 : IsSubgamePerfect π turn rem A₀ B₀) (h : IsSubgamePerfect π turn rem A B) :
    (A, B) = (A₀, B₀) := by
  rcases rem.eq_empty_or_nonempty with rfl | hne
  · rw [isSubgamePerfect_empty] at h0 h; rcases h0 with ⟨rfl, rfl⟩; rcases h with ⟨rfl, rfl⟩; rfl
  · have hp0 := isSubgamePerfect_partition turn rem A₀ B₀ h0
    have hp := isSubgamePerfect_partition turn rem A B h
    cases turn
    · rw [isSubgamePerfect_alice_iff π hne] at h0 h
      rcases h0 with ⟨p₀, hp₀, A₀', hsub₀, rfl, hopt₀⟩; rcases h with ⟨p, hpm, A', hsub, rfl, hopt⟩
      have hA := aliceUtility_injective π
        (le_antisymm (hopt₀ p hpm A' B hsub) (hopt p₀ hp₀ A₀' B₀ hsub₀))
      exact Prod.ext hA (eq_of_union_disjoint (hA ▸ hp.1) (hA ▸ hp.2) hp0.1 hp0.2)
    · rw [isSubgamePerfect_bob_iff π hne] at h0 h
      rcases h0 with ⟨p₀, hp₀, B₀', hsub₀, rfl, hopt₀⟩; rcases h with ⟨p, hpm, B', hsub, rfl, hopt⟩
      have hB := bobUtility_injective
        (le_antisymm (hopt₀ p hpm A B' hsub) (hopt p₀ hp₀ A₀ B₀' hsub₀))
      exact Prod.ext (eq_of_union_disjoint (by rw [Finset.union_comm, ← hB, hp.1])
        (hB ▸ hp.2).symm (by rw [Finset.union_comm, hp0.1]) hp0.2.symm) hB

private lemma finset_image_symm_image {m : ℕ} (π : Equiv.Perm (Fin m)) (s : Finset (Fin m)) :
    (s.image π).image π.symm = s := by ext x; simp [Finset.mem_image]
private lemma finset_image_insert_symm {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin m)
    (S : Finset (Fin m)) : (insert (π x) S).image π.symm = insert x (S.image π.symm) := by
  rw [Finset.image_insert, Equiv.symm_apply_apply]
private lemma isSubgamePerfect_image_aux {m : ℕ} (π : Equiv.Perm (Fin m)) (turn : Player)
    (rem A B : Finset (Fin m)) : IsSubgamePerfect π turn rem A B →
      IsSubgamePerfect π.symm turn.other (rem.image π) (B.image π) (A.image π) := by
  induction hk : rem.card using Nat.strong_induction_on generalizing π turn rem A B with
  | ind k ih =>
    intro hsp; rcases rem.eq_empty_or_nonempty with rfl | hne
    · rw [isSubgamePerfect_empty] at hsp; rcases hsp with ⟨rfl, rfl⟩; simp
    · have hne' : (rem.image π).Nonempty := Finset.image_nonempty.mpr hne
      have hcard_er : ∀ {q : Fin m}, q ∈ rem → ((rem.image π).erase (π q)).card < k := fun hq ↦ by
        rw [← Finset.image_erase π.injective, Finset.card_image_of_injective _ π.injective]
        exact hk ▸ Finset.card_erase_lt_of_mem hq
      cases turn
      · rw [isSubgamePerfect_alice_iff π hne] at hsp; rcases hsp with ⟨p, hp, A', hsub, rfl, hopt⟩
        rw [Player.other_alice, isSubgamePerfect_bob_iff π.symm hne']
        have hsub' := ih _ (hk ▸ Finset.card_erase_lt_of_mem hp) π .bob _ A' B rfl hsub
        rw [Player.other_bob, Finset.image_erase π.injective] at hsub'
        refine ⟨π p, Finset.mem_image_of_mem π hp, A'.image π, hsub', Finset.image_insert π p A',
          fun q' hq' Aq' Bq' hsubq' ↦ ?_⟩
        rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
        have hinv := ih _ (hcard_er hq) π.symm .alice _ Aq' Bq' rfl hsubq'
        rw [Equiv.symm_symm, Player.other_alice, ← Finset.image_erase π.injective,
          finset_image_symm_image] at hinv
        have hle := hopt q hq (Bq'.image π.symm) (Aq'.image π.symm) hinv
        rwa [aliceUtility_eq_bobUtility_image, aliceUtility_eq_bobUtility_image,
          Finset.image_insert, Finset.image_insert, show (Bq'.image π.symm).image π = Bq' by
            simpa using finset_image_symm_image π.symm Bq'] at hle
      · rw [isSubgamePerfect_bob_iff π hne] at hsp; rcases hsp with ⟨p, hp, B', hsub, rfl, hopt⟩
        rw [Player.other_bob, isSubgamePerfect_alice_iff π.symm hne']
        have hsub' := ih _ (hk ▸ Finset.card_erase_lt_of_mem hp) π .alice _ A B' rfl hsub
        rw [Player.other_alice, Finset.image_erase π.injective] at hsub'
        refine ⟨π p, Finset.mem_image_of_mem π hp, B'.image π, hsub', Finset.image_insert π p B',
          fun q' hq' Aq' Bq' hsubq' ↦ ?_⟩
        rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
        have hinv := ih _ (hcard_er hq) π.symm .bob _ Aq' Bq' rfl hsubq'
        rw [Equiv.symm_symm, Player.other_bob, ← Finset.image_erase π.injective,
          finset_image_symm_image] at hinv
        have hle := hopt q hq (Bq'.image π.symm) (Aq'.image π.symm) hinv
        rwa [aliceUtility_eq_bobUtility_image, aliceUtility_eq_bobUtility_image,
          finset_image_insert_symm, finset_image_insert_symm, finset_image_symm_image]
private lemma isSubgamePerfect_dual {m : ℕ} (π : Equiv.Perm (Fin m)) (turn : Player)
    (rem A B : Finset (Fin m)) : IsSubgamePerfect π turn rem A B ↔
      IsSubgamePerfect π.symm turn.other (rem.image π) (B.image π) (A.image π) :=
  ⟨isSubgamePerfect_image_aux π turn rem A B, fun h ↦ by
    have h' := isSubgamePerfect_image_aux π.symm turn.other (rem.image π) (B.image π) (A.image π) h
    rwa [Equiv.symm_symm, Player.other_other, finset_image_symm_image, finset_image_symm_image,
      finset_image_symm_image] at h'⟩

private lemma revOutcome_bob_erase_of_even {m : ℕ} (π : Equiv.Perm (Fin m))
    {rem : Finset (Fin m)} (hne : rem.Nonempty) (heven : Even rem.card)
    {q : Fin m} (hq : q ∈ rem) (hqb : q ≠ pickMinVal π rem hne) :
    revOutcome π .bob (rem.erase q) =
      ((revOutcome π .bob ((rem.erase (pickMinVal π rem hne)).erase q)).1,
        insert (pickMinVal π rem hne)
          (revOutcome π .bob ((rem.erase (pickMinVal π rem hne)).erase q)).2) := by
  have _ := Finset.one_lt_card.mpr ⟨q, hq, _, pickMinVal_mem π rem hne, hqb⟩
  have hne_q : (rem.erase q).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hq]; omega)
  have hrev := revOutcome_step_bob_pick π .bob hne_q (lastPlayer_odd .bob (odd_card_erase hq heven))
  rwa [pickMinVal_erase_of_ne π hne hqb hne_q, finset_erase_comm] at hrev
private lemma revOutcome_bob_erase_of_odd {m : ℕ} (π : Equiv.Perm (Fin m))
    {rem : Finset (Fin m)} (hne : rem.Nonempty) (hodd : Odd rem.card)
    {q : Fin m} (hq : q ∈ rem) (hqa : q ≠ pickMinPos rem hne) :
    revOutcome π .bob (rem.erase q) =
      (insert (pickMinPos rem hne)
          (revOutcome π .bob ((rem.erase (pickMinPos rem hne)).erase q)).1,
        (revOutcome π .bob ((rem.erase (pickMinPos rem hne)).erase q)).2) := by
  have _ := Finset.one_lt_card.mpr ⟨q, hq, _, pickMinPos_mem rem hne, hqa⟩
  have hne_q : (rem.erase q).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hq]; omega)
  have hrev :=
    revOutcome_step_alice_pick π .bob hne_q (lastPlayer_even .bob (even_card_erase hq hodd))
  rwa [pickMinPos_erase_of_ne hne hqa hne_q, finset_erase_comm] at hrev

private lemma isSubgamePerfect_alice_even {m : ℕ} (π : Equiv.Perm (Fin m))
    (rem : Finset (Fin m)) (hne : rem.Nonempty) (heven : Even rem.card)
    (ih : ∀ (t : Player) (S : Finset (Fin m)), S.card < rem.card →
      IsSubgamePerfect π t S (revOutcome π t S).1 (revOutcome π t S).2) :
    IsSubgamePerfect π .alice rem (revOutcome π .alice rem).1 (revOutcome π .alice rem).2 := by
  set b₀ := pickMinVal π rem hne; have hb₀ := pickMinVal_mem π rem hne
  have hstep := revOutcome_step_bob_pick π .alice hne (lastPlayer_even .alice heven)
  have hcard_b : (rem.erase b₀).card < rem.card := Finset.card_erase_lt_of_mem hb₀
  have hc2 : 2 ≤ rem.card := by rcases heven with ⟨r, _⟩; have := Finset.card_pos.mpr hne; omega
  have hsp_b := ih .alice (rem.erase b₀) hcard_b
  rw [isSubgamePerfect_alice_iff π (card_erase_ge_one hc2 hb₀)] at hsp_b
  rcases hsp_b with ⟨p, hp_er, A', hsub_p, hA_eq, hopt_p⟩
  have hp := Finset.mem_of_mem_erase hp_er; have hne_p := Finset.ne_of_mem_erase hp_er
  have heq_p := isSubgamePerfect_unique (ih .bob ((rem.erase b₀).erase p)
    (lt_trans (Finset.card_erase_lt_of_mem hp_er) hcard_b)) hsub_p
  have hsp_p : IsSubgamePerfect π .bob (rem.erase p) A' (revOutcome π .alice rem).2 := by
    have hbase := ih .bob (rem.erase p) (Finset.card_erase_lt_of_mem hp)
    rw [revOutcome_bob_erase_of_even π hne heven hp hne_p, ← congrArg Prod.fst heq_p,
      ← congrArg Prod.snd heq_p] at hbase
    dsimp only at hbase; rwa [congrArg Prod.snd hstep]
  rw [isSubgamePerfect_alice_iff π hne]
  refine ⟨p, hp, A', hsp_p, by rw [congrArg Prod.fst hstep, hA_eq], fun q hq Aq Bq hsubq ↦ ?_⟩
  rw [show Aq = (revOutcome π .bob (rem.erase q)).1 from congrArg Prod.fst
    (isSubgamePerfect_unique (ih .bob (rem.erase q) (Finset.card_erase_lt_of_mem hq)) hsubq),
    ← hA_eq]
  by_cases hqb : q = b₀
  · subst hqb; rw [aliceUtility_insert π (not_mem_revOutcome_erase π .bob b₀)]
    exact le_of_lt ((revOutcome_alice_util_cmp π (rem.erase b₀).card (rem.erase b₀) rfl).2
      (odd_card_erase hb₀ heven) b₀ (Finset.notMem_erase _ _) fun x hx ↦
        pickMinVal_lt π rem hne (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx))
  · have hrev_q1 : (revOutcome π .bob (rem.erase q)).1 = _ :=
      congrArg Prod.fst (revOutcome_bob_erase_of_even π hne heven hq hqb)
    rw [hrev_q1, hA_eq]; have hqe := Finset.mem_erase.mpr ⟨hqb, hq⟩
    exact hopt_p q hqe _ _ (ih .bob ((rem.erase b₀).erase q)
      (lt_trans (Finset.card_erase_lt_of_mem hqe) hcard_b))

private lemma isSubgamePerfect_alice_odd {m : ℕ} (π : Equiv.Perm (Fin m))
    (rem : Finset (Fin m)) (hodd : Odd rem.card)
    (ih : ∀ (t : Player) (S : Finset (Fin m)), S.card < rem.card →
      IsSubgamePerfect π t S (revOutcome π t S).1 (revOutcome π t S).2) :
    IsSubgamePerfect π .alice rem (revOutcome π .alice rem).1 (revOutcome π .alice rem).2 := by
  have hne : rem.Nonempty := Finset.card_pos.mp (by rcases hodd with ⟨r, _⟩; omega)
  set a₀ := pickMinPos rem hne; have ha₀ := pickMinPos_mem rem hne
  have hstep := revOutcome_step_alice_pick π .alice hne (lastPlayer_odd .alice hodd)
  have hs1 : (revOutcome π .alice rem).1 = _ := congrArg Prod.fst hstep
  have hs2 : (revOutcome π .alice rem).2 = _ := congrArg Prod.snd hstep
  rw [isSubgamePerfect_alice_iff π hne]
  by_cases h1 : rem.card = 1
  · have hem : rem.erase a₀ = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem ha₀, h1]
    refine ⟨a₀, ha₀, ∅,
      by rw [hs2, hem, revOutcome_empty, isSubgamePerfect_empty]; exact ⟨rfl, rfl⟩,
      by rw [hs1, hem, revOutcome_empty], fun q hq Aq Bq hsubq ↦ ?_⟩
    have hqa : q = a₀ := by_contra fun hne_qa ↦
      have : 2 ≤ rem.card := Finset.one_lt_card.mpr ⟨q, hq, a₀, ha₀, hne_qa⟩; by omega
    rw [hqa, hem, isSubgamePerfect_empty] at hsubq; rcases hsubq with ⟨rfl, rfl⟩; rw [hqa]
  · have hc2 : 2 ≤ rem.card := by rcases hodd with ⟨r, _⟩; omega
    have hcard_a : (rem.erase a₀).card < rem.card := Finset.card_erase_lt_of_mem ha₀
    have hsp_a := ih .alice (rem.erase a₀) hcard_a
    rw [isSubgamePerfect_alice_iff π (card_erase_ge_one hc2 ha₀)] at hsp_a
    rcases hsp_a with ⟨p, hp_er, A', hsub_p, hA_eq, hopt_p⟩
    have hp := Finset.mem_of_mem_erase hp_er; have hne_p := Finset.ne_of_mem_erase hp_er
    have heq_p := isSubgamePerfect_unique (ih .bob ((rem.erase a₀).erase p)
      (lt_trans (Finset.card_erase_lt_of_mem hp_er) hcard_a)) hsub_p
    have hsp_p : IsSubgamePerfect π .bob (rem.erase p) (insert a₀ A')
        (revOutcome π .alice rem).2 := by
      have hbase := ih .bob (rem.erase p) (Finset.card_erase_lt_of_mem hp)
      rw [revOutcome_bob_erase_of_odd π hne hodd hp hne_p, ← congrArg Prod.fst heq_p,
        ← congrArg Prod.snd heq_p] at hbase
      dsimp only at hbase; rwa [hs2]
    refine ⟨p, hp, insert a₀ A', hsp_p, by rw [hs1, hA_eq, Finset.insert_comm],
      fun q hq Aq Bq hsubq ↦ ?_⟩
    have ha₀_not_pA' : a₀ ∉ insert p A' := fun h ↦ (Finset.mem_insert.mp h).elim
      (fun heq ↦ hne_p heq.symm) fun h' ↦ Finset.notMem_erase a₀ rem
        ((revOutcome_subset π .alice _).1 (by rw [hA_eq]; exact Finset.mem_insert_of_mem h'))
    rw [show Aq = (revOutcome π .bob (rem.erase q)).1 from congrArg Prod.fst
        (isSubgamePerfect_unique (ih .bob (rem.erase q) (Finset.card_erase_lt_of_mem hq)) hsubq),
      Finset.insert_comm p a₀ A', aliceUtility_insert π ha₀_not_pA']
    by_cases hqa : q = a₀
    · subst hqa; rw [aliceUtility_insert π (not_mem_revOutcome_erase π .bob a₀), ← hA_eq]
      have := (revOutcome_alice_util_cmp π (rem.erase a₀).card (rem.erase a₀) rfl).1
        (even_card_erase ha₀ hodd); omega
    · have hrev_q1 : (revOutcome π .bob (rem.erase q)).1 = _ :=
        congrArg Prod.fst (revOutcome_bob_erase_of_odd π hne hodd hq hqa)
      have ha₀_not_q : a₀ ∉ insert q (revOutcome π .bob ((rem.erase a₀).erase q)).1 := fun h ↦
        (Finset.mem_insert.mp h).elim (fun heq ↦ hqa heq.symm) fun h' ↦
          not_mem_revOutcome_erase2 π .bob a₀ q h'
      rw [hrev_q1, Finset.insert_comm q a₀ _, aliceUtility_insert π ha₀_not_q]
      have hqe := Finset.mem_erase.mpr ⟨hqa, hq⟩
      have hle := hopt_p q hqe _ _ (ih .bob ((rem.erase a₀).erase q)
        (lt_trans (Finset.card_erase_lt_of_mem hqe) hcard_a)); omega

private lemma isSubgamePerfect_of_revOutcome {m : ℕ} (π : Equiv.Perm (Fin m)) (turn : Player)
    (rem : Finset (Fin m)) :
    IsSubgamePerfect π turn rem (revOutcome π turn rem).1 (revOutcome π turn rem).2 := by
  induction hk : rem.card using Nat.strong_induction_on generalizing π turn rem with
  | ind k ih =>
    by_cases hne : rem.Nonempty
    · have h_alice : ∀ (π' : Equiv.Perm (Fin m)) (S : Finset (Fin m)), S.card = k → S.Nonempty →
          IsSubgamePerfect π' .alice S (revOutcome π' .alice S).1 (revOutcome π' .alice S).2 := by
        intro π' S hSk hSne; rcases Nat.even_or_odd S.card with heven | hodd
        · exact isSubgamePerfect_alice_even π' S hSne heven fun t T hT ↦ ih _ (hSk ▸ hT) π' t T rfl
        · exact isSubgamePerfect_alice_odd π' S hodd fun t T hT ↦ ih _ (hSk ▸ hT) π' t T rfl
      cases turn
      · exact h_alice π rem hk hne
      · rw [isSubgamePerfect_dual, Player.other_bob]
        have hdual := revOutcome_dual π .bob rem; rw [Player.other_bob] at hdual
        have h1 : (revOutcome π.symm .alice (rem.image π)).1 = (revOutcome π .bob rem).2.image π :=
          congrArg Prod.fst hdual
        have h2 : (revOutcome π.symm .alice (rem.image π)).2 = (revOutcome π .bob rem).1.image π :=
          congrArg Prod.snd hdual
        rw [← h1, ← h2]
        exact h_alice π.symm (rem.image π) ((Finset.card_image_of_injective rem π.injective).trans
          hk) (Finset.image_nonempty.mpr hne)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, revOutcome_empty, isSubgamePerfect_empty]
      exact ⟨rfl, rfl⟩

/-- Subgame-perfect backward-induction uniqueness (`[KC71, LS12]`): `(A, B)` is a subgame-perfect
equilibrium outcome starting from `(turn, rem)` if and only if `(A, B) = revOutcome π turn rem`. -/
theorem isSubgamePerfect_iff_eq_revOutcome {m : ℕ} (π : Equiv.Perm (Fin m)) (turn : Player)
    (rem A B : Finset (Fin m)) : IsSubgamePerfect π turn rem A B ↔ (A, B) = revOutcome π turn rem :=
  ⟨fun hsp ↦ isSubgamePerfect_unique (isSubgamePerfect_of_revOutcome π turn rem) hsp,
   fun heq ↦ by
     rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩; dsimp only at h1 h2; rw [h1, h2]
     exact isSubgamePerfect_of_revOutcome π turn rem⟩
/-- Backward-induction optimality link (`[KC71, LS12]`): subgame-perfect optimal play when Alice
moves first yields the exact `ethiopianAlloc` partition. -/
theorem isSubgamePerfect_aliceFirst {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    IsSubgamePerfect π .alice Finset.univ
      (Finset.univ.filter fun p ↦ ethiopianAlloc π p = .alice)
      (Finset.univ.filter fun p ↦ ethiopianAlloc π p = .bob) := by
  rw [isSubgamePerfect_iff_eq_revOutcome, revOutcome_alice_univ_eq]
/-- Backward-induction optimality link (`[KC71, LS12]`): subgame-perfect optimal play when Bob
moves first yields the exact `bobFirstAlloc` partition. -/
theorem isSubgamePerfect_bobFirst {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) :
    IsSubgamePerfect π .bob Finset.univ
      (Finset.univ.filter fun p ↦ bobFirstAlloc π p = .alice)
      (Finset.univ.filter fun p ↦ bobFirstAlloc π p = .bob) := by
  rw [isSubgamePerfect_iff_eq_revOutcome, revOutcome_bob_univ_eq]

end Papers.arxiv_2106_06021
