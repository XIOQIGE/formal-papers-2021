module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niccolò Castronuovo, "On the number of
   fixed points of the map $\gamma$", arXiv:2102.02739, https://arxiv.org/abs/2102.02739.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Image

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Iterative Construction of Castronuovo's Matrix $F$

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
Section 1 of Niccolò Castronuovo, *On the number of fixed points of the map $\gamma$*
(`arXiv:2102.02739`).

## Main declarations

* `literalStepChanged`, `literalStepState`, `literalStepF`, `literalStepF_zero_zero`: literal
  Section 1 iterative rule and non-stabilization at `(0, 0)`.
* `stepChanged`, `stepState`, `stepF`, `stepState_succ_ne_iff`, `stepChanged_bounds`,
  `stepF_mono`, `stepF_pos_iff_exists_stepChanged`, `stepF_eq_of_le_self`, `stepF_eq_of_le`:
  repaired iterative matrix process and stabilization for `i ≥ n + 1`.
* `F`, `isCreatedAtStep`, `F_rowSum`, `F_zero_zero`, `F_zero_pos_iff`, `F_eq_zero_of_lt`,
  `F_pos_zero`, `F_one_one`, `pos_of_F_pos`: stabilized matrix entries $F_{n,k}$ and row sums
  $F_n$.

## Source correspondence

* Section 1: `literalStepChanged`, `literalStepState`, `literalStepF`, `literalStepF_zero_zero`,
  `stepChanged`, `stepState`, `stepF`, `stepF_eq_of_le`, `F`, `isCreatedAtStep`, `F_rowSum`,
  `F_zero_zero`, `F_zero_pos_iff`, `F_eq_zero_of_lt`, `F_pos_zero`, `F_one_one`, `pos_of_F_pos`.

## Formalization notes

* Section 1, Step `i`: the literal wording increments `(n + k, k)` for every `(n, k)` that changed
  at Step `i - 1`, including `(0, 0)`, so `literalStepF i 0 0 = i + 1` (`literalStepF_zero_zero`).
  `stepChanged` / `stepState` / `stepF` restrict the `(n + k, k)` rule to `0 < k` so `(0, 0)` is
  set once at Step `0`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02739

/-- Set of coordinates modified at step `i` under the literal Section 1 rule. -/
def literalStepChanged : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0, 0)}
  | i + 1 => (literalStepChanged i).image (fun p ↦ (p.1 + p.2, p.2)) ∪
      (literalStepChanged i).image (fun p ↦ (3 * p.1 + 1 - 2 * p.2, 2 * p.1 + 1 - p.2))

@[simp] theorem literalStepChanged_zero : literalStepChanged 0 = {(0, 0)} := rfl
theorem literalStepChanged_succ (i : ℕ) : literalStepChanged (i + 1) =
    (literalStepChanged i).image (fun p ↦ (p.1 + p.2, p.2)) ∪
      (literalStepChanged i).image (fun p ↦ (3 * p.1 + 1 - 2 * p.2, 2 * p.1 + 1 - p.2)) := rfl

/-- Matrix state after `i` steps under the literal Section 1 rule. -/
def literalStepState : ℕ → ℕ × ℕ → ℕ
  | 0 => fun p ↦ if p = (0, 0) then 1 else 0
  | i + 1 => fun p ↦ literalStepState i p + ∑ ab ∈ literalStepChanged i,
      ((if (ab.1 + ab.2, ab.2) = p then 1 else 0) +
       (if (3 * ab.1 + 1 - 2 * ab.2, 2 * ab.1 + 1 - ab.2) = p then 1 else 0))

@[simp] theorem literalStepState_zero (p : ℕ × ℕ) :
    literalStepState 0 p = if p = (0, 0) then 1 else 0 := rfl
theorem literalStepState_succ (i : ℕ) (p : ℕ × ℕ) : literalStepState (i + 1) p =
    literalStepState i p + ∑ ab ∈ literalStepChanged i,
      ((if (ab.1 + ab.2, ab.2) = p then 1 else 0) +
       (if (3 * ab.1 + 1 - 2 * ab.2, 2 * ab.1 + 1 - ab.2) = p then 1 else 0)) := rfl

/-- Entry `(n, k)` at step `i` under the literal Section 1 update rule. -/
def literalStepF (i n k : ℕ) : ℕ := literalStepState i (n, k)
theorem literalStepF_def (i n k : ℕ) : literalStepF i n k = literalStepState i (n, k) := rfl

private lemma literalStepChanged_zero_zero_mem (i : ℕ) : (0, 0) ∈ literalStepChanged i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [literalStepChanged_succ]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(0, 0), ih, by simp⟩)

private lemma literalStepChanged_snd_le_fst {i : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ literalStepChanged i) : p.2 ≤ p.1 := by
  induction i generalizing p with
  | zero => rw [literalStepChanged_zero, Finset.mem_singleton] at hp; subst hp; exact le_rfl
  | succ i ih =>
    rw [literalStepChanged_succ, Finset.mem_union] at hp
    rcases hp with hp | hp <;> obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hp <;>
      have hle := ih hab <;> dsimp <;> omega

/-- Under the literal Section 1 rule, `(0, 0)` is incremented at every step, giving
`literalStepF i 0 0 = i + 1`. -/
theorem literalStepF_zero_zero (i : ℕ) : literalStepF i 0 0 = i + 1 := by
  rw [literalStepF_def]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [literalStepState_succ, ih]
    have hite : ∀ ab ∈ literalStepChanged i,
        ((if (ab.1 + ab.2, ab.2) = (0, 0) then 1 else 0) +
         (if (3 * ab.1 + 1 - 2 * ab.2, 2 * ab.1 + 1 - ab.2) = (0, 0) then 1 else 0)) =
          if ab = (0, 0) then 1 else 0 := by
      intro ab hab; have hle := literalStepChanged_snd_le_fst hab
      have h2 : (3 * ab.1 + 1 - 2 * ab.2, 2 * ab.1 + 1 - ab.2) ≠ (0, 0) := fun heq ↦ by
        have := congrArg Prod.snd heq; dsimp at this; omega
      rw [ite_eq_right h2, add_zero]
      by_cases h0 : ab = (0, 0)
      · subst h0; simp
      · have h1 : (ab.1 + ab.2, ab.2) ≠ (0, 0) := fun heq ↦ h0 (by
          have ha := congrArg Prod.fst heq; have hb := congrArg Prod.snd heq
          dsimp at ha hb; ext <;> omega)
        rw [ite_eq_right h1, ite_eq_right h0]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq',
      ite_eq_left (literalStepChanged_zero_zero_mem i)]

/-- Set of coordinates modified at step `i` of the repaired iterative process, where the shear
`(a, b) ↦ (a + b, b)` is applied only when `0 < b`. -/
def stepChanged : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0, 0)}
  | i + 1 => ((stepChanged i).filter (fun ab ↦ 0 < ab.2)).image (fun ab ↦ (ab.1 + ab.2, ab.2)) ∪
      (stepChanged i).image (fun ab ↦ (3 * ab.1 + 1 - 2 * ab.2, 2 * ab.1 + 1 - ab.2))

@[simp] theorem stepChanged_zero : stepChanged 0 = {(0, 0)} := rfl
theorem stepChanged_succ (i : ℕ) : stepChanged (i + 1) =
    ((stepChanged i).filter (fun ab ↦ 0 < ab.2)).image (fun ab ↦ (ab.1 + ab.2, ab.2)) ∪
      (stepChanged i).image (fun ab ↦ (3 * ab.1 + 1 - 2 * ab.2, 2 * ab.1 + 1 - ab.2)) := rfl

/-- Matrix state after `i` steps of the repaired iterative process. -/
def stepState : ℕ → ℕ × ℕ → ℕ
  | 0 => fun p ↦ if p = (0, 0) then 1 else 0
  | i + 1 => fun p ↦ stepState i p + ∑ ab ∈ stepChanged i,
      ((if 0 < ab.2 ∧ (ab.1 + ab.2, ab.2) = p then 1 else 0) +
       (if (3 * ab.1 + 1 - 2 * ab.2, 2 * ab.1 + 1 - ab.2) = p then 1 else 0))

@[simp] theorem stepState_zero (p : ℕ × ℕ) :
    stepState 0 p = if p = (0, 0) then 1 else 0 := rfl
theorem stepState_succ (i : ℕ) (p : ℕ × ℕ) : stepState (i + 1) p = stepState i p +
    ∑ ab ∈ stepChanged i, ((if 0 < ab.2 ∧ (ab.1 + ab.2, ab.2) = p then 1 else 0) +
      (if (3 * ab.1 + 1 - 2 * ab.2, 2 * ab.1 + 1 - ab.2) = p then 1 else 0)) := rfl

/-- Entry `(n, k)` after `i` steps of the repaired iterative process. -/
def stepF (i n k : ℕ) : ℕ := stepState i (n, k)
theorem stepF_def (i n k : ℕ) : stepF i n k = stepState i (n, k) := rfl

/-- An entry changes value at step `i + 1` if and only if it belongs to `stepChanged (i + 1)`. -/
theorem stepState_succ_ne_iff (i : ℕ) (p : ℕ × ℕ) :
    stepState (i + 1) p ≠ stepState i p ↔ p ∈ stepChanged (i + 1) := by
  rw [stepState_succ, ne_eq, Nat.add_eq_left, Finset.sum_eq_zero_iff]; constructor
  · intro h; by_contra hmem; apply h; intro ab hab
    rw [stepChanged_succ, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
    have h1 : ¬(0 < ab.2 ∧ (ab.1 + ab.2, ab.2) = p) := fun hc ↦
      hmem (Or.inl ⟨ab, Finset.mem_filter.mpr ⟨hab, hc.1⟩, hc.2⟩)
    have h2 : (3 * ab.1 + 1 - 2 * ab.2, 2 * ab.1 + 1 - ab.2) ≠ p := fun hc ↦
      hmem (Or.inr ⟨ab, hab, hc⟩)
    simp [h1, h2]
  · intro hmem hall
    rw [stepChanged_succ, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hmem
    rcases hmem with ⟨ab, hab, rfl⟩ | ⟨ab, hab, rfl⟩
    · rw [Finset.mem_filter] at hab; have := hall ab hab.1; simp [hab.2] at this
    · have := hall ab hab; simp at this

@[simp] theorem stepChanged_one : stepChanged 1 = {(1, 1)} := by
  rw [stepChanged_succ, stepChanged_zero]
  have hf : ({(0, 0)} : Finset (ℕ × ℕ)).filter (fun ab ↦ 0 < ab.2) = ∅ := by ext ⟨a, b⟩; simp
  rw [hf, Finset.image_empty, Finset.empty_union, Finset.image_singleton]; simp

/-- Coordinate bounds on `stepChanged i`. -/
theorem stepChanged_bounds (i : ℕ) {p : ℕ × ℕ} (hp : p ∈ stepChanged i) :
    (i = 0 ∧ p = (0, 0)) ∨ (0 < i ∧ i ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1) := by
  induction i generalizing p with
  | zero => rw [stepChanged_zero, Finset.mem_singleton] at hp; exact Or.inl ⟨rfl, hp⟩
  | succ i ih =>
    rw [stepChanged_succ, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hp
    rcases hp with ⟨ab, hab, rfl⟩ | ⟨ab, hab, rfl⟩
    · rw [Finset.mem_filter] at hab
      rcases ih hab.1 with ⟨rfl, rfl⟩ | ⟨hi, hia, hb1, hba⟩
      · exact absurd hab.2 (by decide)
      · refine Or.inr ⟨Nat.succ_pos i, ?_, ?_, ?_⟩ <;> dsimp <;> omega
    · rcases ih hab with ⟨rfl, rfl⟩ | ⟨hi, hia, hb1, hba⟩
      · exact Or.inr ⟨Nat.one_pos, by simp⟩
      · refine Or.inr ⟨Nat.succ_pos i, ?_, ?_, ?_⟩ <;> dsimp <;> omega

theorem stepF_mono {i j n k : ℕ} (hij : i ≤ j) : stepF i n k ≤ stepF j n k := by
  induction j with
  | zero => have : i = 0 := Nat.le_zero.mp hij; subst this; exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · refine (ih (Nat.lt_succ_iff.mp hlt)).trans ?_
      rw [stepF_def, stepF_def, stepState_succ]; exact Nat.le_add_right _ _

theorem stepF_pos_iff_exists_stepChanged (i n k : ℕ) :
    0 < stepF i n k ↔ ∃ j ≤ i, (n, k) ∈ stepChanged j := by
  rw [stepF_def]; induction i with
  | zero =>
    rw [stepState_zero]; constructor
    · intro h; by_cases h0 : (n, k) = (0, 0)
      · exact ⟨0, le_rfl, by simp [h0]⟩
      · simp [h0] at h
    · rintro ⟨j, hj, hmem⟩; have : j = 0 := Nat.le_zero.mp hj; subst this
      rw [stepChanged_zero, Finset.mem_singleton] at hmem; simp [hmem]
  | succ i ih =>
    constructor
    · intro h; by_cases hchg : (n, k) ∈ stepChanged (i + 1)
      · exact ⟨i + 1, le_rfl, hchg⟩
      · have heq : stepState (i + 1) (n, k) = stepState i (n, k) := by
          by_contra hne; exact hchg ((stepState_succ_ne_iff i (n, k)).mp hne)
        obtain ⟨j, hj, hmem⟩ := ih.mp (heq ▸ h); exact ⟨j, hj.trans (Nat.le_succ i), hmem⟩
    · rintro ⟨j, hj, hmem⟩; rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hne := (stepState_succ_ne_iff i (n, k)).mpr hmem; rw [stepState_succ] at hne ⊢; omega
      · have hpos := ih.mpr ⟨j, Nat.lt_succ_iff.mp hlt, hmem⟩; rw [stepState_succ]; omega

theorem stepF_eq_of_le_self {i n k : ℕ} (hi : n ≤ i) : stepF i n k = stepF n n k := by
  rw [stepF_def, stepF_def]; induction i with
  | zero => have : n = 0 := Nat.le_zero.mp hi; subst this; rfl
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · rfl
    · have hnot : (n, k) ∉ stepChanged (i + 1) := fun hmem ↦ by
        rcases stepChanged_bounds (i + 1) hmem with ⟨h0, _⟩ | ⟨_, hia, _, _⟩
        · exact Nat.succ_ne_zero i h0
        · dsimp at hia; omega
      have hst : stepState (i + 1) (n, k) = stepState i (n, k) := by
        by_contra hne; exact hnot ((stepState_succ_ne_iff i (n, k)).mp hne)
      exact hst.trans (ih (Nat.lt_succ_iff.mp hlt))

/-- Stabilization of the iterative matrix: `stepF i n k = stepF (n + 1) n k` for `i ≥ n + 1`. -/
theorem stepF_eq_of_le {i n k : ℕ} (hi : n + 1 ≤ i) : stepF i n k = stepF (n + 1) n k :=
  (stepF_eq_of_le_self ((Nat.le_succ n).trans hi)).trans
    (stepF_eq_of_le_self (Nat.le_succ n)).symm

/-- Stabilized entry `F_{n,k}` of Castronuovo's matrix `F`. -/
def F (n k : ℕ) : ℕ := stepF (n + 1) n k
theorem F_def (n k : ℕ) : F n k = stepF (n + 1) n k := rfl

/-- Predicate saying that `F_{n,k}` is created at step `i`. -/
def isCreatedAtStep (i n k : ℕ) : Prop := 0 < F n k ∧ (n, k) ∈ stepChanged i
theorem isCreatedAtStep_def (i n k : ℕ) :
    isCreatedAtStep i n k = (0 < F n k ∧ (n, k) ∈ stepChanged i) := rfl
@[simp] theorem isCreatedAtStep_iff {i n k : ℕ} :
    isCreatedAtStep i n k ↔ 0 < F n k ∧ (n, k) ∈ stepChanged i := Iff.rfl

theorem isCreatedAtStep_iff_mem_stepChanged {i n k : ℕ} :
    isCreatedAtStep i n k ↔ (n, k) ∈ stepChanged i := by
  refine ⟨fun h ↦ h.2, fun hmem ↦ ⟨?_, hmem⟩⟩
  have hin : i ≤ n + 1 := by
    rcases stepChanged_bounds i hmem with ⟨rfl, _⟩ | ⟨_, hle, _, _⟩
    · exact Nat.zero_le _
    · dsimp at hle; omega
  rw [F_def]
  exact lt_of_lt_of_le ((stepF_pos_iff_exists_stepChanged i n k).mpr ⟨i, le_rfl, hmem⟩)
    (stepF_mono hin)

instance instDecidableIsCreatedAtStep (i n k : ℕ) : Decidable (isCreatedAtStep i n k) :=
  decidable_of_iff ((n, k) ∈ stepChanged i) isCreatedAtStep_iff_mem_stepChanged.symm

/-- Row sum `F_n = ∑_{k=0}^n F_{n,k}`. -/
def F_rowSum (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), F n k
theorem F_rowSum_def (n : ℕ) : F_rowSum n = ∑ k ∈ Finset.range (n + 1), F n k := rfl

@[simp] theorem F_zero_zero : F 0 0 = 1 := by
  rw [F_def, stepF_eq_of_le_self (Nat.zero_le 1), stepF_def, stepState_zero]; simp

theorem F_zero_pos_iff (k : ℕ) : 0 < F 0 k ↔ k = 0 := by
  rw [F_def, stepF_eq_of_le_self (Nat.zero_le 1), stepF_def, stepState_zero]
  by_cases hk : k = 0 <;> simp [hk]

@[simp] theorem F_zero_succ (k : ℕ) : F 0 (k + 1) = 0 := by
  by_contra hne
  have h0 := (F_zero_pos_iff (k + 1)).mp (Nat.pos_of_ne_zero hne)
  omega

theorem F_eq_zero_of_lt {n k : ℕ} (hk : n < k) : F n k = 0 := by
  by_contra hne
  obtain ⟨j, _, hmem⟩ :=
    (stepF_pos_iff_exists_stepChanged (n + 1) n k).mp (Nat.pos_of_ne_zero hne)
  rcases stepChanged_bounds j hmem with ⟨_, heq⟩ | ⟨_, _, _, hle⟩
  · have hn : n = 0 := congrArg Prod.fst heq; have hk0 : k = 0 := congrArg Prod.snd heq; omega
  · dsimp at hle; omega

theorem F_pos_zero {n : ℕ} (hn : 0 < n) : F n 0 = 0 := by
  by_contra hne
  obtain ⟨j, _, hmem⟩ :=
    (stepF_pos_iff_exists_stepChanged (n + 1) n 0).mp (Nat.pos_of_ne_zero hne)
  rcases stepChanged_bounds j hmem with ⟨_, heq⟩ | ⟨_, _, hk1, _⟩
  · have : n = 0 := congrArg Prod.fst heq; omega
  · dsimp at hk1; omega

@[simp] theorem F_one_one : F 1 1 = 1 := by
  rw [F_def, stepF_eq_of_le_self (by decide : 1 ≤ 2), stepF_def, stepState_succ,
    stepState_zero, stepChanged_zero]; simp

theorem pos_of_F_pos {n k : ℕ} (h : 0 < F n k) : (n = 0 ∧ k = 0) ∨ (1 ≤ k ∧ k ≤ n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Or.inl ⟨rfl, (F_zero_pos_iff k).mp h⟩
  · refine Or.inr ⟨?_, ?_⟩
    · by_contra hk0; have hk : k = 0 := by omega
      subst hk; rw [F_pos_zero hn] at h; omega
    · by_contra hlt; rw [F_eq_zero_of_lt (by omega : n < k)] at h; omega

end Papers.arxiv_2102_02739
