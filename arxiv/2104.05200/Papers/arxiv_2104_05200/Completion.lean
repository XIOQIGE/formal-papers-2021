module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeriu Motroi, Stefan Ciobaca, "A Note on
   the Performance of Algorithms for Solving Linear Diophantine Equations in the Naturals",
   arXiv:2104.05200, https://arxiv.org/abs/2104.05200. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2104_05200.Bounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The Completion Procedure and Guckenbiehl-Herold Uniqueness

This module formalizes Section 2.2 (`sec:CompProc`) and Figure 2 (`fig:compalg`) of Valeriu
Motroi and Stefan Ciobaca, *"A Note on the Performance of Algorithms for Solving Linear
Diophantine Equations in the Naturals"* (`arXiv:2104.05200`, `main.tex:211-291`):

- Fortenbacher's completion step preserves the proposal invariant `-max(b) ≤ d(p) ≤ max(a)`
  (`isProposal_of_completionStep`).
- Non-minimal proposals can never be extended to a minimal solution
  (`not_le_minimalSolution_of_not_irreducible`, `main.tex:228-230`).
- Any completion step from an irreducible proposal hitting defect `0` automatically yields a
  minimal solution without further minimality testing
  (`isMinimalSolution_of_irreducible_step_zero`, `main.tex:227-228`).
- The Guckenbiehl-Herold uniqueness optimization (`GHStep`, `GHDerivation`): starting from
  positive-weight unit proposals `{e_i | w_i > 0}`, every minimal solution (and indeed every
  GH-reachable proposal) has a unique derivation (`exists_ghDerivation_of_minimal`,
  `ghDerivation_unique`).
- Executable repaired breadth-first completion procedure (`compAlg`), proved terminating,
  sound, complete, and duplicate-free (`compAlg_mem_iff`, `compAlg_nodup`).
- Concrete counterexamples documenting two statement discrepancies in Section 2.2:
  1. The prose omission of `p_k > 0` in the Guckenbiehl-Herold rule (`main.tex:237-240`),
     which makes minimal solution `(1, 0, 1)` of `x_0 + x_1 - x_2 = 0` unreachable
     (`prose_gh_rule_incomplete_counterexample`).
  2. Figure 2's dual initialization with all unit vectors `e_i` (`main.tex:253-257`), which
     generates `(1, 1)` twice for `x_0 - x_1 = 0` (`fig2_dual_init_duplicates_counterexample`).

## Main definitions

- `Papers.arxiv_2104_05200.CompletionStep`: Fortenbacher's sign-directed completion step.
- `Papers.arxiv_2104_05200.GHStep`: Guckenbiehl-Herold canonical completion step.
- `Papers.arxiv_2104_05200.GHDerivation`: Guckenbiehl-Herold derivation starting from a
  positive-weight unit vector.
- `Papers.arxiv_2104_05200.compAlg`: executable repaired breadth-first completion algorithm.

## Main results

- `Papers.arxiv_2104_05200.isProposal_of_completionStep`: proposal preservation.
- `Papers.arxiv_2104_05200.not_le_minimalSolution_of_not_irreducible`: pruning soundness.
- `Papers.arxiv_2104_05200.isMinimalSolution_of_irreducible_step_zero`: automatic minimality
  of defect-zero completions of irreducible proposals.
- `Papers.arxiv_2104_05200.exists_ghDerivation_of_minimal`,
  `Papers.arxiv_2104_05200.ghDerivation_unique`: existence and uniqueness of Guckenbiehl-
  Herold derivations.
- `Papers.arxiv_2104_05200.compAlg_mem_iff`, `Papers.arxiv_2104_05200.compAlg_nodup`:
  soundness, completeness, and single-computation uniqueness of `compAlg`.
- `Papers.arxiv_2104_05200.prose_gh_rule_incomplete_counterexample`,
  `Papers.arxiv_2104_05200.fig2_dual_init_duplicates_counterexample`: Section 2.2
  formalization-note counterexamples.
-/

public section

namespace Papers.arxiv_2104_05200

section FortenbacherCompletion

variable {n : ℕ}

/-- One Fortenbacher completion step (`main.tex:222-227`): from `p` with negative defect,
increment an index `i` with `w i > 0`; from `p` with positive defect, increment `i` with
`w i < 0`. -/
def CompletionStep (w : Fin n → ℤ) (p : Fin n → ℕ) (i : Fin n) (q : Fin n → ℕ) : Prop :=
  q = incAt p i ∧ ((defect w p < 0 ∧ 0 < w i) ∨ (0 < defect w p ∧ w i < 0))

/-- Characterization of `CompletionStep`. -/
theorem completionStep_iff (w : Fin n → ℤ) (p : Fin n → ℕ) (i : Fin n) (q : Fin n → ℕ) :
    CompletionStep w p i q ↔
      q = incAt p i ∧ ((defect w p < 0 ∧ 0 < w i) ∨ (0 < defect w p ∧ w i < 0)) := by
  rfl

/-- Every Fortenbacher completion step preserves the proposal invariant `-max(b) ≤ d(p) ≤ max(a)`
(`main.tex:219-227`). -/
theorem isProposal_of_completionStep {w : Fin n → ℤ} {p q : Fin n → ℕ} {i : Fin n}
    (hp : IsProposal w p) (hstep : CompletionStep w p i q) :
    IsProposal w q := by
  rcases (isProposal_iff w p).mp hp with ⟨hlo, hhi⟩
  rcases (completionStep_iff w p i q).mp hstep with ⟨rfl, ⟨hdef, hwi⟩ | ⟨hdef, hwi⟩⟩
  · have hwi_hi : w i ≤ (maxPosWeight w : ℤ) := weight_le_maxPosWeight w i
    rw [isProposal_iff, defect_incAt]
    omega
  · have hwi_lo : -(maxNegWeight w : ℤ) ≤ w i := neg_maxNegWeight_le_weight w i
    rw [isProposal_iff, defect_incAt]
    omega

/-- Pruning soundness (`main.tex:228-230`): if `p` has nonzero defect and already dominates a
nonzero solution, then no minimal solution can dominate `p`. -/
theorem not_le_minimalSolution_of_not_irreducible {w : Fin n → ℤ} {p : Fin n → ℕ}
    (hdef : defect w p ≠ 0) (hred : ∃ s, IsNonzeroSolution w s ∧ s ≤ p)
    {m : Fin n → ℕ} (hm : IsMinimalSolution w m) : ¬(p ≤ m) := by
  intro hpm
  rcases hred with ⟨s, hs, hsp⟩
  have hsm_eq : s = m := hm.eq_of_le hs (le_trans hsp hpm)
  have hpm_eq : p = m := le_antisymm hpm (hsm_eq ▸ hsp)
  have hm_def : defect w m = 0 := (isWeightSolution_iff w m).mp hm.isSolution
  rw [hpm_eq] at hdef
  exact hdef hm_def

/-- Automatic minimality at defect zero (`main.tex:227-228`): if `p` is an irreducible
proposal and incrementing `p` at `i` produces defect `0`, then `incAt p i` is automatically a
minimal solution. -/
theorem isMinimalSolution_of_irreducible_step_zero {w : Fin n → ℤ} {p : Fin n → ℕ} {i : Fin n}
    (hp : IsIrreducibleProposal w p) (hzero : defect w (incAt p i) = 0) :
    IsMinimalSolution w (incAt p i) := by
  have hnodom := ((isIrreducibleProposal_iff w p).mp hp).2
  rw [isMinimalSolution_iff]
  refine ⟨IsNonzeroSolution.mk ((isWeightSolution_iff w _).mpr hzero) (incAt_ne_zero p i), ?_⟩
  intro s hs hsq
  by_contra hne
  have hnotle : ¬(s ≤ p) := hnodom s hs
  have hex : ∃ j : Fin n, p j < s j := by
    by_contra hall
    push Not at hall
    exact hnotle hall
  rcases hex with ⟨j, hj⟩
  have hji : j = i := by
    by_contra hneji
    have hsj : s j ≤ p j := by simpa [incAt_apply_ne p hneji] using hsq j
    omega
  subst hji
  have hsi_eq : s j = p j + 1 := by
    have h1 : s j ≤ p j + 1 := by simpa [incAt_apply_self] using hsq j
    omega
  let r : Fin n → ℕ := incAt p j - s
  have hr_sol : IsWeightSolution w r :=
    isWeightSolution_sub_of_le ((isWeightSolution_iff w _).mpr hzero) hs.isSolution hsq
  have hr_ne0 : r ≠ 0 := by
    intro hr0
    apply hne
    ext k
    have hsub0 : incAt p j k - s k = 0 := congrFun hr0 k
    have hle : s k ≤ incAt p j k := hsq k
    omega
  have hr_le_p : r ≤ p := by
    intro k
    change incAt p j k - s k ≤ p k
    by_cases hkj : k = j
    · subst hkj
      rw [incAt_apply_self, hsi_eq]
      omega
    · rw [incAt_apply_ne p hkj]
      exact Nat.sub_le _ _
  exact hnodom r (IsNonzeroSolution.mk hr_sol hr_ne0) hr_le_p

end FortenbacherCompletion

section GuckenbiehlHerold

variable {n : ℕ}

/-- The Guckenbiehl-Herold canonical completion step (`main.tex:234-241`, Figure 2): a
completion step at index `i` requiring `p k = 0` for all `k > i` of matching weight sign. -/
def GHStep (w : Fin n → ℤ) (p : Fin n → ℕ) (i : Fin n) (q : Fin n → ℕ) : Prop :=
  q = incAt p i ∧
    ((defect w p < 0 ∧ 0 < w i ∧ ∀ k : Fin n, i < k → 0 < w k → p k = 0) ∨
     (0 < defect w p ∧ w i < 0 ∧ ∀ k : Fin n, i < k → w k < 0 → p k = 0))

/-- Characterization of `GHStep`. -/
theorem ghStep_iff (w : Fin n → ℤ) (p : Fin n → ℕ) (i : Fin n) (q : Fin n → ℕ) :
    GHStep w p i q ↔
      q = incAt p i ∧
        ((defect w p < 0 ∧ 0 < w i ∧ ∀ k : Fin n, i < k → 0 < w k → p k = 0) ∨
         (0 < defect w p ∧ w i < 0 ∧ ∀ k : Fin n, i < k → w k < 0 → p k = 0)) := by
  rfl

/-- Every `GHStep` is a Fortenbacher `CompletionStep`. -/
theorem GHStep.toCompletionStep {w : Fin n → ℤ} {p q : Fin n → ℕ} {i : Fin n}
    (h : GHStep w p i q) : CompletionStep w p i q := by
  rcases (ghStep_iff w p i q).mp h with ⟨rfl, ⟨hd, hw, _⟩ | ⟨hd, hw, _⟩⟩
  · exact (completionStep_iff w p i _).mpr ⟨rfl, Or.inl ⟨hd, hw⟩⟩
  · exact (completionStep_iff w p i _).mpr ⟨rfl, Or.inr ⟨hd, hw⟩⟩

/-- A Guckenbiehl-Herold derivation of a target vector `s : Fin n → ℕ` starting from a
positive-weight unit vector `Pi.single startIdx 1`. -/
@[ext]
structure GHDerivation (w : Fin n → ℤ) (s : Fin n → ℕ) where
  /-- Number of `GHStep` transitions after the initial unit vector. -/
  len : ℕ
  /-- Initial positive-weight coordinate. -/
  startIdx : Fin n
  /-- Positivity of the initial weight. -/
  start_pos : 0 < w startIdx
  /-- Sequence of proposals `vec 0, ..., vec len = s`. -/
  vec : Fin (len + 1) → (Fin n → ℕ)
  /-- Index incremented at each transition. -/
  idx : Fin len → Fin n
  /-- Starts at `Pi.single startIdx 1`. -/
  start_eq : vec 0 = Pi.single startIdx 1
  /-- Ends at `s`. -/
  end_eq : vec ⟨len, Nat.lt_succ_self len⟩ = s
  /-- Each transition satisfies `GHStep`. -/
  step_gh : ∀ t : Fin len, GHStep w (vec t.castSucc) (idx t) (vec t.succ)

/-- Every intermediate vector in a `GHDerivation` is a valid proposal. -/
theorem GHDerivation.isProposal_vec {w : Fin n → ℤ} {s : Fin n → ℕ} (d : GHDerivation w s)
    (t : Fin (d.len + 1)) : IsProposal w (d.vec t) := by
  rcases t with ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 : (⟨0, hk⟩ : Fin (d.len + 1)) = 0 := rfl
    rw [h0, d.start_eq]
    exact isProposal_single w d.startIdx
  | succ k ih =>
    have hk' : k < d.len := by omega
    exact isProposal_of_completionStep (ih (by omega)) (d.step_gh ⟨k, hk'⟩).toCompletionStep

/-- The `L^1`-norm of `d.vec t` equals `t + 1`. -/
theorem GHDerivation.sum_vec {w : Fin n → ℤ} {s : Fin n → ℕ} (d : GHDerivation w s)
    (t : Fin (d.len + 1)) : (∑ i : Fin n, d.vec t i) = t.1 + 1 := by
  rcases t with ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 : (⟨0, hk⟩ : Fin (d.len + 1)) = 0 := rfl
    rw [h0, d.start_eq, ← incAt_zero, sum_incAt]
    simp
  | succ k ih =>
    have hk' : k < d.len := by omega
    have hstep : d.vec ⟨k + 1, hk⟩ = incAt (d.vec ⟨k, by omega⟩) (d.idx ⟨k, hk'⟩) :=
      ((ghStep_iff w _ _ _).mp (d.step_gh ⟨k, hk'⟩)).1
    rw [hstep, sum_incAt, ih (by omega)]

/-- Monotonicity of partial vectors along a `GHDerivation`. -/
theorem GHDerivation.vec_mono {w : Fin n → ℤ} {s : Fin n → ℕ} (d : GHDerivation w s)
    {a b : Fin (d.len + 1)} (hab : a ≤ b) : d.vec a ≤ d.vec b := by
  have haux : ∀ k : ℕ, ∀ (a : Fin (d.len + 1)) (h : a.1 + k < d.len + 1),
      d.vec a ≤ d.vec ⟨a.1 + k, h⟩ := by
    intro k
    induction k with
    | zero => intro a _; exact le_rfl
    | succ k ih =>
      intro a h
      have h' : a.1 + k < d.len := by omega
      have h1 : d.vec a ≤ d.vec ⟨a.1 + k, by omega⟩ := ih a (by omega)
      have hstep : d.vec ⟨a.1 + k + 1, h⟩ =
          incAt (d.vec ⟨a.1 + k, by omega⟩) (d.idx ⟨a.1 + k, h'⟩) :=
        ((ghStep_iff w _ _ _).mp (d.step_gh ⟨a.1 + k, h'⟩)).1
      exact le_trans h1 (hstep ▸ le_incAt _ _)
  have hEq : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (d.len + 1)) = b := by
    ext
    dsimp
    omega
  rw [← hEq]
  exact haux (b.1 - a.1) a (by omega)

/-- Any coordinate strictly increasing between step `a` and the end `d.len` must be incremented
at some step `r ≥ a`. -/
private theorem GHDerivation.exists_step_ge_of_lt {w : Fin n → ℤ} {s : Fin n → ℕ}
    (d : GHDerivation w s) {a : Fin (d.len + 1)} {i : Fin n} (hlt : d.vec a i < s i) :
    ∃ r : Fin d.len, a.1 ≤ r.1 ∧ d.idx r = i := by
  suffices ∀ k : ℕ, (hk : a.1 + k ≤ d.len) →
      d.vec a i < d.vec ⟨a.1 + k, Nat.lt_succ_of_le hk⟩ i →
      ∃ r : Fin d.len, a.1 ≤ r.1 ∧ d.idx r = i by
    have hEq : (⟨a.1 + (d.len - a.1), Nat.lt_succ_of_le (by omega)⟩ : Fin (d.len + 1)) =
        ⟨d.len, Nat.lt_succ_self d.len⟩ := by ext; dsimp; omega
    refine this (d.len - a.1) (by omega) ?_
    rw [hEq, d.end_eq]
    exact hlt
  intro k
  induction k with
  | zero =>
    intro _ h
    exact absurd h (Nat.lt_irrefl _)
  | succ k ih =>
    intro hk h
    have hr : a.1 + k < d.len := by omega
    have hstep : d.vec ⟨a.1 + (k + 1), Nat.lt_succ_of_le hk⟩ =
        incAt (d.vec ⟨a.1 + k, by omega⟩) (d.idx ⟨a.1 + k, hr⟩) :=
      ((ghStep_iff w _ _ _).mp (d.step_gh ⟨a.1 + k, hr⟩)).1
    by_cases heq : d.idx ⟨a.1 + k, hr⟩ = i
    · exact ⟨⟨a.1 + k, hr⟩, Nat.le_add_right _ _, heq⟩
    · have hne : i ≠ d.idx ⟨a.1 + k, hr⟩ := Ne.symm heq
      rw [hstep, incAt_apply_ne _ hne] at h
      exact ih (by omega) h

/-- Prefix-filled invariant satisfied automatically by every `GHDerivation`. -/
private theorem GHDerivation.prefix_filled {w : Fin n → ℤ} {s : Fin n → ℕ}
    (d : GHDerivation w s) (t : Fin (d.len + 1)) {i k : Fin n} (hik : i < k)
    (hkpos : 0 < d.vec t k)
    (hsame : (0 < w i ∧ 0 < w k) ∨ (w i < 0 ∧ w k < 0)) :
    d.vec t i = s i := by
  have hle : d.vec t i ≤ s i := by
    have := d.vec_mono (show t ≤ ⟨d.len, Nat.lt_succ_self _⟩ from Nat.le_of_lt_succ t.2) i
    simpa [d.end_eq] using this
  by_contra hne
  have hlt : d.vec t i < s i := Nat.lt_of_le_of_ne hle hne
  rcases d.exists_step_ge_of_lt hlt with ⟨r, htr, hidx⟩
  have hr_k_pos : 0 < d.vec r.castSucc k :=
    lt_of_lt_of_le hkpos (d.vec_mono (show t ≤ r.castSucc from htr) k)
  have hgh := ((ghStep_iff w _ _ _).mp (d.step_gh r)).2
  rw [hidx] at hgh
  rcases hsame with ⟨hwi, hwk⟩ | ⟨hwi, hwk⟩
  · rcases hgh with ⟨_, _, hzero⟩ | ⟨_, hneg, _⟩
    · have := hzero k hik hwk
      omega
    · omega
  · rcases hgh with ⟨_, hpos, _⟩ | ⟨_, _, hzero⟩
    · omega
    · have := hzero k hik hwk
      omega

private theorem ghDerivation_idx_not_lt {w : Fin n → ℤ} {s : Fin n → ℕ}
    (d₁ d₂ : GHDerivation w s) {k : ℕ} (hk₁ : k + 1 < d₁.len + 1) (hk₂ : k + 1 < d₂.len + 1)
    (hk₁' : k < d₁.len) (hk₂' : k < d₂.len)
    (hveq : d₁.vec ⟨k, by omega⟩ = d₂.vec ⟨k, by omega⟩) :
    ¬(d₁.idx ⟨k, hk₁'⟩ < d₂.idx ⟨k, hk₂'⟩) := by
  intro hlt_idx
  have hgh₁ := ((ghStep_iff w _ _ _).mp (d₁.step_gh ⟨k, hk₁'⟩)).2
  have hgh₂ := ((ghStep_iff w _ _ _).mp (d₂.step_gh ⟨k, hk₂'⟩)).2
  have hdef_eq : defect w (d₁.vec (⟨k, hk₁'⟩ : Fin d₁.len).castSucc) =
      defect w (d₂.vec (⟨k, hk₂'⟩ : Fin d₂.len).castSucc) := congrArg (defect w) hveq
  have hsame : (0 < w (d₁.idx ⟨k, hk₁'⟩) ∧ 0 < w (d₂.idx ⟨k, hk₂'⟩)) ∨
      (w (d₁.idx ⟨k, hk₁'⟩) < 0 ∧ w (d₂.idx ⟨k, hk₂'⟩) < 0) := by
    rcases hgh₁ with ⟨hd₁, hw₁, _⟩ | ⟨hd₁, hw₁, _⟩ <;>
      rcases hgh₂ with ⟨hd₂, hw₂, _⟩ | ⟨hd₂, hw₂, _⟩
    · exact Or.inl ⟨hw₁, hw₂⟩
    · omega
    · omega
    · exact Or.inr ⟨hw₁, hw₂⟩
  have hstep₂ : d₂.vec ⟨k + 1, hk₂⟩ = incAt (d₂.vec ⟨k, by omega⟩) (d₂.idx ⟨k, hk₂'⟩) :=
    ((ghStep_iff w _ _ _).mp (d₂.step_gh ⟨k, hk₂'⟩)).1
  have hstep₁ : d₁.vec ⟨k + 1, hk₁⟩ = incAt (d₁.vec ⟨k, by omega⟩) (d₁.idx ⟨k, hk₁'⟩) :=
    ((ghStep_iff w _ _ _).mp (d₁.step_gh ⟨k, hk₁'⟩)).1
  have hkpos₂ : 0 < d₂.vec ⟨k + 1, hk₂⟩ (d₂.idx ⟨k, hk₂'⟩) := by
    rw [hstep₂, incAt_apply_self]
    omega
  have hfill₂ := d₂.prefix_filled ⟨k + 1, hk₂⟩ hlt_idx hkpos₂ hsame
  rw [hstep₂, incAt_apply_ne _ (ne_of_lt hlt_idx)] at hfill₂
  have hlt_s : d₁.vec ⟨k, by omega⟩ (d₁.idx ⟨k, hk₁'⟩) < s (d₁.idx ⟨k, hk₁'⟩) := by
    have hm : d₁.vec ⟨k + 1, hk₁⟩ (d₁.idx ⟨k, hk₁'⟩) ≤
        d₁.vec ⟨d₁.len, Nat.lt_succ_self d₁.len⟩ (d₁.idx ⟨k, hk₁'⟩) :=
      d₁.vec_mono (show (⟨k + 1, hk₁⟩ : Fin (d₁.len + 1)) ≤
        ⟨d₁.len, Nat.lt_succ_self d₁.len⟩ from Nat.le_of_lt_succ hk₁) (d₁.idx ⟨k, hk₁'⟩)
    rw [d₁.end_eq, hstep₁, incAt_apply_self] at hm
    exact Nat.lt_of_succ_le hm
  rw [hveq] at hlt_s
  omega

/-- Uniqueness of Guckenbiehl-Herold derivations (`main.tex:234-241`): for any target vector
`s : Fin n → ℕ`, there is at most one `GHDerivation w s`. -/
theorem ghDerivation_unique {w : Fin n → ℤ} {s : Fin n → ℕ}
    (d₁ d₂ : GHDerivation w s) : d₁ = d₂ := by
  have hlen : d₁.len = d₂.len := by
    have h1 : (∑ i : Fin n, s i) = d₁.len + 1 := by
      simpa [d₁.end_eq] using d₁.sum_vec ⟨d₁.len, Nat.lt_succ_self d₁.len⟩
    have h2 : (∑ i : Fin n, s i) = d₂.len + 1 := by
      simpa [d₂.end_eq] using d₂.sum_vec ⟨d₂.len, Nat.lt_succ_self d₂.len⟩
    omega
  have hstart : d₁.startIdx = d₂.startIdx := by
    by_contra hne
    wlog hlt : d₁.startIdx < d₂.startIdx generalizing d₁ d₂
    · exact this d₂ d₁ hlen.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    have hkpos : 0 < d₂.vec 0 d₂.startIdx := by simp [d₂.start_eq]
    have hfill := d₂.prefix_filled 0 hlt hkpos (Or.inl ⟨d₁.start_pos, d₂.start_pos⟩)
    have h0 : d₂.vec 0 d₁.startIdx = 0 := by
      rw [d₂.start_eq, Pi.single_eq_of_ne (ne_of_lt hlt)]
    have h1 : 1 ≤ s d₁.startIdx := by
      have hm := d₁.vec_mono (show (0 : Fin (d₁.len + 1)) ≤ ⟨d₁.len, Nat.lt_succ_self _⟩ from
        Nat.zero_le _) d₁.startIdx
      simpa [d₁.start_eq, d₁.end_eq] using hm
    omega
  have hvec_idx : ∀ k : ℕ, (hk₁ : k < d₁.len + 1) → (hk₂ : k < d₂.len + 1) →
      d₁.vec ⟨k, hk₁⟩ = d₂.vec ⟨k, hk₂⟩ := by
    intro k
    induction k with
    | zero =>
      intro _ _
      change d₁.vec 0 = d₂.vec 0
      rw [d₁.start_eq, d₂.start_eq, hstart]
    | succ k ih =>
      intro hk₁ hk₂
      have hk₁' : k < d₁.len := by omega
      have hk₂' : k < d₂.len := by omega
      have hveq : d₁.vec ⟨k, by omega⟩ = d₂.vec ⟨k, by omega⟩ := ih (by omega) (by omega)
      have hidx_eq : d₁.idx ⟨k, hk₁'⟩ = d₂.idx ⟨k, hk₂'⟩ := by
        have h12 := ghDerivation_idx_not_lt d₁ d₂ hk₁ hk₂ hk₁' hk₂' hveq
        have h21 := ghDerivation_idx_not_lt d₂ d₁ hk₂ hk₁ hk₂' hk₁' hveq.symm
        exact le_antisymm (le_of_not_gt h21) (le_of_not_gt h12)
      have hstep₁ : d₁.vec ⟨k + 1, hk₁⟩ = incAt (d₁.vec ⟨k, by omega⟩) (d₁.idx ⟨k, hk₁'⟩) :=
        ((ghStep_iff w _ _ _).mp (d₁.step_gh ⟨k, hk₁'⟩)).1
      have hstep₂ : d₂.vec ⟨k + 1, hk₂⟩ = incAt (d₂.vec ⟨k, by omega⟩) (d₂.idx ⟨k, hk₂'⟩) :=
        ((ghStep_iff w _ _ _).mp (d₂.step_gh ⟨k, hk₂'⟩)).1
      rw [hstep₁, hstep₂, hveq, hidx_eq]
  rcases d₁ with ⟨len₁, start₁, sp₁, vec₁, idx₁, se₁, ee₁, sg₁⟩
  rcases d₂ with ⟨len₂, start₂, sp₂, vec₂, idx₂, se₂, ee₂, sg₂⟩
  dsimp at hlen hstart hvec_idx
  subst hlen
  subst hstart
  have hvec_eq : vec₁ = vec₂ := funext fun ⟨k, hk⟩ ↦ hvec_idx k hk hk
  subst hvec_eq
  have hidx_eq : idx₁ = idx₂ := by
    funext t
    have h1 : vec₁ t.succ = incAt (vec₁ t.castSucc) (idx₁ t) := ((ghStep_iff w _ _ _).mp (sg₁ t)).1
    have h2 : vec₁ t.succ = incAt (vec₁ t.castSucc) (idx₂ t) := ((ghStep_iff w _ _ _).mp (sg₂ t)).1
    by_contra hne
    have hval := congrFun (h1.symm.trans h2) (idx₁ t)
    rw [incAt_apply_self, incAt_apply_ne _ hne] at hval
    omega
  subst hidx_eq
  rfl

/-- Helper building a prefix-filled `GHDerivation` tail from a prefix `p ≤ s` to `s`. -/
private theorem exists_gh_tail {w : Fin n → ℤ} {s : Fin n → ℕ}
    (hs : IsMinimalSolution w s) :
    ∀ m : ℕ, ∀ p : Fin n → ℕ, p ≤ s → p ≠ 0 → (∑ i : Fin n, (s - p) i) = m →
      (∀ i k : Fin n, i < k → 0 < p k →
        ((0 < w i ∧ 0 < w k) ∨ (w i < 0 ∧ w k < 0)) → p i = s i) →
      ∃ (vec : Fin (m + 1) → (Fin n → ℕ)) (idx : Fin m → Fin n),
        vec 0 = p ∧
        vec ⟨m, Nat.lt_succ_self m⟩ = s ∧
        (∀ t : Fin m, GHStep w (vec t.castSucc) (idx t) (vec t.succ)) := by
  intro m
  induction m with
  | zero =>
    intro p hps _ hsum _
    have hsp : s = p := by
      ext i
      have hsub0 : (s - p) i = 0 := by
        have hle := Finset.single_le_sum (f := fun j ↦ (s - p) j)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hp_le : p i ≤ s i := hps i
      change s i - p i = 0 at hsub0
      omega
    exact ⟨fun _ ↦ p, Fin.elim0, rfl, hsp.symm, fun t ↦ t.elim0⟩
  | succ m ih =>
    intro p hps hp0 hsum hfill
    have hp_ne_s : p ≠ s := by
      intro hEq
      subst hEq
      simp at hsum
    have hdef_ne : defect w p ≠ 0 := by
      intro h0
      exact hp_ne_s (hs.eq_of_le (IsNonzeroSolution.mk ((isWeightSolution_iff w p).mpr h0) hp0) hps)
    have hdef_rem : defect w (s - p) = -defect w p := by
      rw [defect_sub_of_le w hps, (isWeightSolution_iff w s).mp hs.isSolution, zero_sub]
    have hpick : ∃ i₀ : Fin n, p i₀ < s i₀ ∧ GHStep w p i₀ (incAt p i₀) ∧
        (∀ i : Fin n, i < i₀ →
          ((0 < w i ∧ 0 < w i₀) ∨ (w i < 0 ∧ w i₀ < 0)) → p i = s i) := by
      rcases lt_or_gt_of_ne hdef_ne with hneg | hpos
      · let cand : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 < w i ∧ p i < s i
        have hne_cand : cand.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hle : defect w (s - p) ≤ 0 := by
            rw [defect_eq_sum]
            refine Finset.sum_nonpos (f := fun i : Fin n ↦ w i * ((s - p) i : ℤ)) fun i _ ↦ ?_
            by_cases hwi : 0 < w i
            · have hi : i ∉ cand := hemp ▸ Finset.notMem_empty i
              simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and, hwi] at hi
              have hsub0 : (s - p) i = 0 := by
                change s i - p i = 0
                have := hps i
                omega
              simp [hsub0]
            · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hwi) (Nat.cast_nonneg _)
          omega
        set i₀ : Fin n := cand.min' hne_cand
        have hi₀_mem := Finset.mem_filter.mp (Finset.min'_mem cand hne_cand)
        refine ⟨i₀, hi₀_mem.2.2, ?_, ?_⟩
        · refine (ghStep_iff w p i₀ (incAt p i₀)).mpr ⟨rfl, Or.inl ⟨hneg, hi₀_mem.2.1, ?_⟩⟩
          intro k hik hwk
          by_contra hpk
          have h1 := hfill i₀ k hik (Nat.pos_of_ne_zero hpk) (Or.inl ⟨hi₀_mem.2.1, hwk⟩)
          have h2 : p i₀ < s i₀ := hi₀_mem.2.2
          omega
        · intro i hii hsame
          rcases hsame with ⟨hwi, _⟩ | ⟨_, hwi₀⟩
          · have hnot : i ∉ cand := fun hm ↦ not_le_of_gt hii (Finset.min'_le cand i hm)
            simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and, hwi] at hnot
            exact le_antisymm (hps i) (le_of_not_gt hnot)
          · have h1 : 0 < w i₀ := hi₀_mem.2.1
            omega
      · let cand : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ w j < 0 ∧ p j < s j
        have hne_cand : cand.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hge : 0 ≤ defect w (s - p) := by
            rw [defect_eq_sum]
            refine Finset.sum_nonneg (f := fun j : Fin n ↦ w j * ((s - p) j : ℤ)) fun j _ ↦ ?_
            by_cases hwj : w j < 0
            · have hj : j ∉ cand := hemp ▸ Finset.notMem_empty j
              simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and, hwj] at hj
              have hsub0 : (s - p) j = 0 := by
                change s j - p j = 0
                have := hps j
                omega
              simp [hsub0]
            · exact mul_nonneg (le_of_not_gt hwj) (Nat.cast_nonneg _)
          omega
        set j₀ : Fin n := cand.min' hne_cand
        have hj₀_mem := Finset.mem_filter.mp (Finset.min'_mem cand hne_cand)
        refine ⟨j₀, hj₀_mem.2.2, ?_, ?_⟩
        · refine (ghStep_iff w p j₀ (incAt p j₀)).mpr ⟨rfl, Or.inr ⟨hpos, hj₀_mem.2.1, ?_⟩⟩
          intro k hjk hwk
          by_contra hpk
          have h1 := hfill j₀ k hjk (Nat.pos_of_ne_zero hpk) (Or.inr ⟨hj₀_mem.2.1, hwk⟩)
          have h2 : p j₀ < s j₀ := hj₀_mem.2.2
          omega
        · intro i hij hsame
          rcases hsame with ⟨_, hwj₀⟩ | ⟨hwi, _⟩
          · have h1 : w j₀ < 0 := hj₀_mem.2.1
            omega
          · have hnot : i ∉ cand := fun hm ↦ not_le_of_gt hij (Finset.min'_le cand i hm)
            simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and, hwi] at hnot
            exact le_antisymm (hps i) (le_of_not_gt hnot)
    rcases hpick with ⟨i₀, hi₀_lt, hgh₀, hmin₀⟩
    let p' : Fin n → ℕ := incAt p i₀
    have hp'_le : p' ≤ s := by
      intro j
      by_cases hj : j = i₀
      · subst hj
        rw [show p' j = p j + 1 from incAt_apply_self p j]
        exact Nat.succ_le_of_lt hi₀_lt
      · rw [show p' j = p j from incAt_apply_ne p hj]
        exact hps j
    have hsum' : (∑ j : Fin n, (s - p') j) = m := by
      have h1 : (∑ j : Fin n, (s - p) j) + (∑ j : Fin n, p j) = ∑ j : Fin n, s j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hps j)
      have h2 : (∑ j : Fin n, (s - p') j) + (∑ j : Fin n, p' j) = ∑ j : Fin n, s j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hp'_le j)
      have h3 : (∑ j : Fin n, p' j) = (∑ j : Fin n, p j) + 1 := sum_incAt p i₀
      omega
    have hfill' : ∀ i k : Fin n, i < k → 0 < p' k →
        ((0 < w i ∧ 0 < w k) ∨ (w i < 0 ∧ w k < 0)) → p' i = s i := by
      intro i k hik hpk' hsame
      by_cases hki : k = i₀
      · subst hki
        have hne_i : i ≠ k := ne_of_lt hik
        rw [show p' i = p i from incAt_apply_ne p hne_i]
        exact hmin₀ i hik hsame
      · have hpk : 0 < p k := by simpa [p', incAt_apply_ne p hki] using hpk'
        have hpi : p i = s i := hfill i k hik hpk hsame
        have hle_i : p' i ≤ s i := hp'_le i
        have hge_i : p i ≤ p' i := le_incAt p i₀ i
        omega
    rcases ih p' hp'_le (incAt_ne_zero p i₀) hsum' hfill' with ⟨vec', idx', hstart', hend', hgh'⟩
    refine ⟨Fin.cons p vec', Fin.cons i₀ idx', rfl, ?_, ?_⟩
    · simpa [Fin.cons] using hend'
    · intro t
      refine Fin.cases ?_ (fun r ↦ ?_) t
      · change GHStep w p i₀ (vec' 0)
        rw [hstart']
        exact hgh₀
      · simpa [Fin.cons] using hgh' r

/-- Existence of a Guckenbiehl-Herold derivation for every minimal solution supported on
nonzero weights (`main.tex:234-241`). -/
theorem exists_ghDerivation_of_minimal {w : Fin n → ℤ} {s : Fin n → ℕ}
    (hs : IsMinimalSolution w s) (hsupp : ∀ i, s i ≠ 0 → w i ≠ 0) :
    Nonempty (GHDerivation w s) := by
  let posCand : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ 0 < w i ∧ 0 < s i
  have hne_pos : posCand.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle : defect w s ≤ 0 := by
      rw [defect_eq_sum]
      refine Finset.sum_nonpos (f := fun i : Fin n ↦ w i * (s i : ℤ)) fun i _ ↦ ?_
      by_cases hwi : 0 < w i
      · have hi : i ∉ posCand := hemp ▸ Finset.notMem_empty i
        simp only [posCand, Finset.mem_filter, Finset.mem_univ, true_and, hwi] at hi
        have hs0 : s i = 0 := Nat.le_zero.mp (le_of_not_gt hi)
        simp [hs0]
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hwi) (Nat.cast_nonneg _)
    have hex : ∃ k : Fin n, 0 < s k := by
      by_contra hall
      push Not at hall
      apply hs.ne_zero
      ext k
      exact Nat.le_zero.mp (hall k)
    rcases hex with ⟨k, hk⟩
    have hwk : w k ≠ 0 := hsupp k (Nat.ne_of_gt hk)
    have hwk_neg : w k < 0 := by
      by_contra hge
      have hpos : 0 < w k := lt_of_le_of_ne (le_of_not_gt hge) hwk.symm
      have : k ∈ posCand := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos, hk⟩
      rw [hemp] at this
      exact Finset.notMem_empty k this
    have hterm : w k * (s k : ℤ) < 0 := mul_neg_of_neg_of_pos hwk_neg (Nat.cast_pos.mpr hk)
    have hle' : ∀ i ∈ Finset.univ, w i * (s i : ℤ) ≤ 0 := fun i _ ↦ by
      by_cases hwi : 0 < w i
      · have hi : i ∉ posCand := hemp ▸ Finset.notMem_empty i
        simp only [posCand, Finset.mem_filter, Finset.mem_univ, true_and, hwi] at hi
        have hs0 : s i = 0 := Nat.le_zero.mp (le_of_not_gt hi)
        simp [hs0]
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hwi) (Nat.cast_nonneg _)
    have hsum_neg : ∑ i : Fin n, w i * (s i : ℤ) < ∑ _i : Fin n, (0 : ℤ) :=
      Finset.sum_lt_sum hle' ⟨k, Finset.mem_univ k, hterm⟩
    have hsol : defect w s = 0 := (isWeightSolution_iff w s).mp hs.isSolution
    rw [defect_eq_sum] at hsol
    simp only [Finset.sum_const_zero] at hsum_neg
    omega
  set i₀ : Fin n := posCand.min' hne_pos
  have hi₀_mem := Finset.mem_filter.mp (Finset.min'_mem posCand hne_pos)
  let p₀ : Fin n → ℕ := Pi.single i₀ 1
  have hp₀_le : p₀ ≤ s := by
    intro j
    by_cases hj : j = i₀
    · subst hj
      simpa [p₀] using Nat.succ_le_of_lt hi₀_mem.2.2
    · simp [p₀, Pi.single_eq_of_ne hj]
  have hp₀_ne : p₀ ≠ 0 := by
    rw [show p₀ = incAt 0 i₀ from (incAt_zero i₀).symm]
    exact incAt_ne_zero 0 i₀
  have hfill₀ : ∀ i k : Fin n, i < k → 0 < p₀ k →
      ((0 < w i ∧ 0 < w k) ∨ (w i < 0 ∧ w k < 0)) → p₀ i = s i := by
    intro i k hik hpk hsame
    have hki₀ : k = i₀ := by
      by_contra hne
      simp [p₀, Pi.single_eq_of_ne hne] at hpk
    subst hki₀
    rcases hsame with ⟨hwi, _⟩ | ⟨_, hwi₀⟩
    · have hnot : i ∉ posCand := fun hm ↦ not_le_of_gt hik (Finset.min'_le posCand i hm)
      simp only [posCand, Finset.mem_filter, Finset.mem_univ, true_and, hwi] at hnot
      have hsi0 : s i = 0 := Nat.le_zero.mp (le_of_not_gt hnot)
      simp [p₀, Pi.single_eq_of_ne (ne_of_lt hik), hsi0]
    · have h1 : 0 < w i₀ := hi₀_mem.2.1
      omega
  let m : ℕ := ∑ i : Fin n, (s - p₀) i
  rcases exists_gh_tail hs m p₀ hp₀_le hp₀_ne rfl hfill₀ with ⟨vec, idx, hstart, hend, hgh⟩
  exact ⟨{
    len := m
    startIdx := i₀
    start_pos := hi₀_mem.2.1
    vec := vec
    idx := idx
    start_eq := hstart
    end_eq := hend
    step_gh := hgh
  }⟩

/-- Every intermediate vector of a `GHDerivation` of a minimal solution `s` is an irreducible
proposal with nonzero defect. -/
theorem GHDerivation.mid_irreducible_of_minimal {w : Fin n → ℤ} {s : Fin n → ℕ}
    (hs : IsMinimalSolution w s) (d : GHDerivation w s) (t : Fin d.len) :
    IsIrreducibleProposal w (d.vec t.castSucc) ∧ defect w (d.vec t.castSucc) ≠ 0 := by
  have hlt_len : t.1 < d.len := t.2
  have hle_s : d.vec t.castSucc ≤ s := by
    simpa [d.end_eq] using
      d.vec_mono (show t.castSucc ≤ ⟨d.len, Nat.lt_succ_self _⟩ from Nat.le_of_lt hlt_len)
  have hne_s : d.vec t.castSucc ≠ s := by
    intro hEq
    have hsum1 : (∑ i : Fin n, d.vec t.castSucc i) = t.1 + 1 := d.sum_vec t.castSucc
    have hsum2 : (∑ i : Fin n, s i) = d.len + 1 := by
      simpa [d.end_eq] using d.sum_vec ⟨d.len, Nat.lt_succ_self d.len⟩
    rw [hEq] at hsum1
    omega
  have hdef_ne : defect w (d.vec t.castSucc) ≠ 0 := by
    rcases ((ghStep_iff w _ _ _).mp (d.step_gh t)).2 with ⟨hneg, _, _⟩ | ⟨hpos, _, _⟩ <;> omega
  refine ⟨(isIrreducibleProposal_iff w _).mpr ⟨d.isProposal_vec t.castSucc, ?_⟩, hdef_ne⟩
  intro r hr hrt
  have hreq : r = s := hs.eq_of_le hr (le_trans hrt hle_s)
  exact hne_s (le_antisymm hle_s (hreq ▸ hrt))

/-- Extending a `GHDerivation` by one `GHStep`. -/
def GHDerivation.snoc {w : Fin n → ℤ} {p q : Fin n → ℕ} {i : Fin n}
    (d : GHDerivation w p) (hstep : GHStep w p i q) : GHDerivation w q where
  len := d.len + 1
  startIdx := d.startIdx
  start_pos := d.start_pos
  vec := Fin.snoc (α := fun _ ↦ (Fin n → ℕ)) d.vec q
  idx := Fin.snoc (α := fun _ ↦ Fin n) d.idx i
  start_eq := by
    change Fin.snoc (α := fun _ ↦ (Fin n → ℕ)) d.vec q (0 : Fin (d.len + 1)).castSucc =
      Pi.single d.startIdx 1
    rw [Fin.snoc_castSucc]
    exact d.start_eq
  end_eq := by
    change Fin.snoc (α := fun _ ↦ (Fin n → ℕ)) d.vec q (Fin.last (d.len + 1)) = q
    exact Fin.snoc_last (α := fun _ ↦ (Fin n → ℕ)) q d.vec
  step_gh := fun t ↦ by
    refine Fin.lastCases ?_ (fun r ↦ ?_) t
    · change GHStep w
        (Fin.snoc (α := fun _ ↦ (Fin n → ℕ)) d.vec q (Fin.last d.len).castSucc)
        (Fin.snoc (α := fun _ ↦ Fin n) d.idx i (Fin.last d.len))
        (Fin.snoc (α := fun _ ↦ (Fin n → ℕ)) d.vec q (Fin.last (d.len + 1)))
      rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]
      have hend : d.vec (Fin.last d.len) = p := d.end_eq
      rw [hend]
      exact hstep
    · change GHStep w
        (Fin.snoc (α := fun _ ↦ (Fin n → ℕ)) d.vec q r.castSucc.castSucc)
        (Fin.snoc (α := fun _ ↦ Fin n) d.idx i r.castSucc)
        (Fin.snoc (α := fun _ ↦ (Fin n → ℕ)) d.vec q r.succ.castSucc)
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact d.step_gh r

/-- Last step index of a `GHDerivation` (defaulting to `startIdx` when `len = 0`). -/
private def GHDerivation.lastStepIdx {w : Fin n → ℤ} {q : Fin n → ℕ} (d : GHDerivation w q) :
    Fin n :=
  if h : 0 < d.len then d.idx ⟨d.len - 1, Nat.sub_lt h Nat.zero_lt_one⟩ else d.startIdx

private theorem GHDerivation.lastStepIdx_snoc {w : Fin n → ℤ} {p q : Fin n → ℕ} {i : Fin n}
    (d : GHDerivation w p) (hstep : GHStep w p i q) :
    (d.snoc hstep).lastStepIdx = i := by
  simp only [GHDerivation.lastStepIdx, GHDerivation.snoc, Nat.succ_pos, ↓reduceDIte,
    Nat.add_sub_cancel]
  exact Fin.snoc_last (α := fun _ ↦ Fin n) i d.idx

/-- Unique parent theorem: two GH-derivable proposals cannot step via `GHStep` to the same
target vector unless they and their step indices coincide. -/
theorem ghStep_parent_unique {w : Fin n → ℤ} {p₁ p₂ q : Fin n → ℕ} {i₁ i₂ : Fin n}
    (d₁ : GHDerivation w p₁) (d₂ : GHDerivation w p₂)
    (h₁ : GHStep w p₁ i₁ q) (h₂ : GHStep w p₂ i₂ q) :
    p₁ = p₂ ∧ i₁ = i₂ := by
  have heq : d₁.snoc h₁ = d₂.snoc h₂ := ghDerivation_unique (d₁.snoc h₁) (d₂.snoc h₂)
  have hi : i₁ = i₂ := by
    have hlast := congrArg GHDerivation.lastStepIdx heq
    rwa [GHDerivation.lastStepIdx_snoc, GHDerivation.lastStepIdx_snoc] at hlast
  have hp : p₁ = p₂ := by
    have h1 := ((ghStep_iff w _ _ _).mp h₁).1
    have h2 := ((ghStep_iff w _ _ _).mp h₂).1
    subst hi
    ext j
    have hval := congrFun (h1.symm.trans h2) j
    by_cases hj : j = i₁
    · subst hj
      rw [incAt_apply_self, incAt_apply_self] at hval
      omega
    · rwa [incAt_apply_ne _ hj, incAt_apply_ne _ hj] at hval
  exact ⟨hp, hi⟩

end GuckenbiehlHerold

section ExecutableCompletionAlgorithm

variable {n : ℕ}

/-- Decreasing-index scan computing all Guckenbiehl-Herold successors of `p`, matching the
inner loop of Figure 2 (`main.tex:263-280`, with `if p[i] > 0 then break`). -/
def ghExpandAux (w : Fin n → ℤ) (p : Fin n → ℕ) :
    (k : ℕ) → k ≤ n → List (Fin n → ℕ)
  | 0, _ => []
  | k + 1, hk =>
    let i : Fin n := ⟨k, hk⟩
    let d := defect w p
    if (d < 0 ∧ 0 < w i) ∨ (0 < d ∧ w i < 0) then
      let q := incAt p i
      if p i > 0 then [q]
      else q :: ghExpandAux w p k (Nat.le_of_lt hk)
    else
      ghExpandAux w p k (Nat.le_of_lt hk)

/-- All Guckenbiehl-Herold successors of a proposal `p` (Figure 2, `main.tex:263-280`). -/
def ghExpand (w : Fin n → ℤ) (p : Fin n → ℕ) : List (Fin n → ℕ) :=
  ghExpandAux w p n le_rfl

/-- Base equation for `ghExpandAux` at `k = 0`. -/
theorem ghExpandAux_zero (w : Fin n → ℤ) (p : Fin n → ℕ) (h : 0 ≤ n) :
    ghExpandAux w p 0 h = [] := by
  rfl

/-- Recursive step equation for `ghExpandAux`. -/
theorem ghExpandAux_succ (w : Fin n → ℤ) (p : Fin n → ℕ) (k : ℕ) (hk : k + 1 ≤ n) :
    ghExpandAux w p (k + 1) hk =
      let i : Fin n := ⟨k, hk⟩
      if (defect w p < 0 ∧ 0 < w i) ∨ (0 < defect w p ∧ w i < 0) then
        let q := incAt p i
        if p i > 0 then [q]
        else q :: ghExpandAux w p k (Nat.le_of_lt hk)
      else
        ghExpandAux w p k (Nat.le_of_lt hk) := by
  rfl

/-- Equation relating `ghExpand` to `ghExpandAux`. -/
theorem ghExpand_eq_aux (w : Fin n → ℤ) (p : Fin n → ℕ) :
    ghExpand w p = ghExpandAux w p n le_rfl := by
  rfl

private theorem mem_ghExpandAux_iff (w : Fin n → ℤ) (p : Fin n → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n) (q : Fin n → ℕ),
      q ∈ ghExpandAux w p k hk ↔
        ∃ i : Fin n, i.1 < k ∧ q = incAt p i ∧
          ((defect w p < 0 ∧ 0 < w i ∧
              ∀ j : Fin n, i < j → j.1 < k → 0 < w j → p j = 0) ∨
           (0 < defect w p ∧ w i < 0 ∧
              ∀ j : Fin n, i < j → j.1 < k → w j < 0 → p j = 0))
  | 0, _, q => by simp [ghExpandAux]
  | k + 1, hk, q => by
    simp only [ghExpandAux]
    set i₀ : Fin n := ⟨k, hk⟩
    by_cases hcond : (defect w p < 0 ∧ 0 < w i₀) ∨ (0 < defect w p ∧ w i₀ < 0)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      by_cases hp0 : p i₀ > 0
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp0 h, List.mem_singleton]
        constructor
        · rintro rfl
          refine ⟨i₀, Nat.lt_succ_self k, rfl, ?_⟩
          rcases hcond with ⟨hd, hw⟩ | ⟨hd, hw⟩
          · exact Or.inl ⟨hd, hw, fun j hj hjk _ ↦ by change k < j.1 at hj; omega⟩
          · exact Or.inr ⟨hd, hw, fun j hj hjk _ ↦ by change k < j.1 at hj; omega⟩
        · rintro ⟨i, hik, rfl, hdir⟩
          have hik_eq : i = i₀ := by
            by_contra hne
            have hlt : i < i₀ := by
              change i.1 < k
              have : i.1 ≠ k := fun h ↦ hne (Fin.ext h)
              omega
            rcases hdir with ⟨hd, _, hzero⟩ | ⟨hd, _, hzero⟩
            · rcases hcond with ⟨_, hw₀⟩ | ⟨hd', _⟩
              · have := hzero i₀ hlt (Nat.lt_succ_self k) hw₀
                omega
              · omega
            · rcases hcond with ⟨hd', _⟩ | ⟨_, hw₀⟩
              · omega
              · have := hzero i₀ hlt (Nat.lt_succ_self k) hw₀
                omega
          rw [hik_eq]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp0, List.mem_cons,
          mem_ghExpandAux_iff w p k (Nat.le_of_lt hk) q]
        have hpi0 : p i₀ = 0 := Nat.le_zero.mp (le_of_not_gt hp0)
        constructor
        · rintro (rfl | ⟨i, hik, rfl, hdir⟩)
          · refine ⟨i₀, Nat.lt_succ_self k, rfl, ?_⟩
            rcases hcond with ⟨hd, hw⟩ | ⟨hd, hw⟩
            · exact Or.inl ⟨hd, hw, fun j hj hjk _ ↦ by change k < j.1 at hj; omega⟩
            · exact Or.inr ⟨hd, hw, fun j hj hjk _ ↦ by change k < j.1 at hj; omega⟩
          · refine ⟨i, Nat.lt_succ_of_lt hik, rfl, ?_⟩
            rcases hdir with ⟨hd, hw, hzero⟩ | ⟨hd, hw, hzero⟩
            · refine Or.inl ⟨hd, hw, fun j hij hjk hwj ↦ ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hjk' | heq
              · exact hzero j hij hjk' hwj
              · have hj_eq : j = i₀ := Fin.ext heq
                exact hj_eq ▸ hpi0
            · refine Or.inr ⟨hd, hw, fun j hij hjk hwj ↦ ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hjk' | heq
              · exact hzero j hij hjk' hwj
              · have hj_eq : j = i₀ := Fin.ext heq
                exact hj_eq ▸ hpi0
        · rintro ⟨i, hik, rfl, hdir⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hik' | heq
          · refine Or.inr ⟨i, hik', rfl, ?_⟩
            rcases hdir with ⟨hd, hw, hzero⟩ | ⟨hd, hw, hzero⟩
            · exact Or.inl ⟨hd, hw, fun j hij hjk hwj ↦ hzero j hij (Nat.lt_succ_of_lt hjk) hwj⟩
            · exact Or.inr ⟨hd, hw, fun j hij hjk hwj ↦ hzero j hij (Nat.lt_succ_of_lt hjk) hwj⟩
          · exact Or.inl (congrArg (incAt p) (Fin.ext heq))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcond,
        mem_ghExpandAux_iff w p k (Nat.le_of_lt hk) q]
      constructor
      · rintro ⟨i, hik, rfl, hdir⟩
        refine ⟨i, Nat.lt_succ_of_lt hik, rfl, ?_⟩
        rcases hdir with ⟨hd, hw, hzero⟩ | ⟨hd, hw, hzero⟩
        · refine Or.inl ⟨hd, hw, fun j hij hjk hwj ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hjk' | heq
          · exact hzero j hij hjk' hwj
          · have hj_eq : j = i₀ := Fin.ext heq
            subst hj_eq
            exact absurd (Or.inl ⟨hd, hwj⟩) hcond
        · refine Or.inr ⟨hd, hw, fun j hij hjk hwj ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hjk' | heq
          · exact hzero j hij hjk' hwj
          · have hj_eq : j = i₀ := Fin.ext heq
            subst hj_eq
            exact absurd (Or.inr ⟨hd, hwj⟩) hcond
      · rintro ⟨i, hik, rfl, hdir⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hik' | heq
        · refine ⟨i, hik', rfl, ?_⟩
          rcases hdir with ⟨hd, hw, hzero⟩ | ⟨hd, hw, hzero⟩
          · exact Or.inl ⟨hd, hw, fun j hij hjk hwj ↦ hzero j hij (Nat.lt_succ_of_lt hjk) hwj⟩
          · exact Or.inr ⟨hd, hw, fun j hij hjk hwj ↦ hzero j hij (Nat.lt_succ_of_lt hjk) hwj⟩
        · have hi_eq : i = i₀ := Fin.ext heq
          subst hi_eq
          rcases hdir with ⟨hd, hw, _⟩ | ⟨hd, hw, _⟩
          · exact absurd (Or.inl ⟨hd, hw⟩) hcond
          · exact absurd (Or.inr ⟨hd, hw⟩) hcond

/-- Exact membership characterization of `ghExpand`: `q ∈ ghExpand w p` iff `∃ i, GHStep w p i q`.
-/
theorem mem_ghExpand_iff (w : Fin n → ℤ) (p q : Fin n → ℕ) :
    q ∈ ghExpand w p ↔ ∃ i : Fin n, GHStep w p i q := by
  rw [ghExpand, mem_ghExpandAux_iff]
  constructor
  · rintro ⟨i, _, rfl, hdir⟩
    refine ⟨i, (ghStep_iff w p i (incAt p i)).mpr ⟨rfl, ?_⟩⟩
    rcases hdir with ⟨hd, hw, hzero⟩ | ⟨hd, hw, hzero⟩
    · exact Or.inl ⟨hd, hw, fun j hij hwj ↦ hzero j hij j.2 hwj⟩
    · exact Or.inr ⟨hd, hw, fun j hij hwj ↦ hzero j hij j.2 hwj⟩
  · rintro ⟨i, hgh⟩
    rcases (ghStep_iff w p i q).mp hgh with ⟨rfl, hdir⟩
    refine ⟨i, i.2, rfl, ?_⟩
    rcases hdir with ⟨hd, hw, hzero⟩ | ⟨hd, hw, hzero⟩
    · exact Or.inl ⟨hd, hw, fun j hij _ hwj ↦ hzero j hij hwj⟩
    · exact Or.inr ⟨hd, hw, fun j hij _ hwj ↦ hzero j hij hwj⟩

private theorem ghExpandAux_nodup (w : Fin n → ℤ) (p : Fin n → ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n), (ghExpandAux w p k hk).Nodup
  | 0, _ => List.nodup_nil
  | k + 1, hk => by
    simp only [ghExpandAux]
    split_ifs
    · exact List.nodup_singleton _
    · rw [List.nodup_cons]
      refine ⟨?_, ghExpandAux_nodup w p k (Nat.le_of_lt hk)⟩
      intro hmem
      rcases (mem_ghExpandAux_iff w p k (Nat.le_of_lt hk) _).mp hmem with ⟨i, hik, hEq, _⟩
      have hne : (⟨k, hk⟩ : Fin n) ≠ i := fun h ↦ by
        have hval := congrArg Fin.val h
        dsimp at hval
        omega
      have hval := congrFun hEq ⟨k, hk⟩
      rw [incAt_apply_self, incAt_apply_ne _ hne] at hval
      omega
    · exact ghExpandAux_nodup w p k (Nat.le_of_lt hk)

/-- Duplicate-freeness of `ghExpand`. -/
theorem ghExpand_nodup (w : Fin n → ℤ) (p : Fin n → ℕ) : (ghExpand w p).Nodup :=
  ghExpandAux_nodup w p n le_rfl

/-- One breadth-first completion round (`main.tex:259-283`), partitioning all Guckenbiehl-Herold
successors of `pSet` into newly discovered zero-defect solutions and irreducible proposals. -/
def compRound (w : Fin n → ℤ) (sols pSet : List (Fin n → ℕ)) :
    List (Fin n → ℕ) × List (Fin n → ℕ) :=
  let allNext : List (Fin n → ℕ) := pSet.flatMap (ghExpand w)
  let newSols : List (Fin n → ℕ) := allNext.filter fun q ↦ decide (defect w q = 0)
  let newProps : List (Fin n → ℕ) := allNext.filter fun q ↦
    decide (defect w q ≠ 0) && !sols.any fun s ↦ decide (s ≤ q)
  (sols ++ newSols, newProps)

/-- Iterative breadth-first loop for `compAlg` running `fuel` completion rounds. -/
def compLoop (w : Fin n → ℤ) :
    ℕ → List (Fin n → ℕ) → List (Fin n → ℕ) → List (Fin n → ℕ)
  | 0, sols, _ => sols
  | fuel + 1, sols, pSet =>
    if pSet.isEmpty then sols
    else
      let (sols', pSet') := compRound w sols pSet
      compLoop w fuel sols' pSet'

/-- Repaired Guckenbiehl-Herold Completion Procedure (Figure 2, `main.tex:250-284`, initialized
strictly with positive-weight unit vectors `{e_i | w_i > 0}` so every minimal solution is
generated exactly once). -/
def compAlg (w : Fin n → ℤ) : List (Fin n → ℕ) :=
  let initProps : List (Fin n → ℕ) :=
    ((List.finRange n).filter fun i ↦ decide (0 < w i)).map fun i ↦ Pi.single i 1
  compLoop w (maxNegWeight w + maxPosWeight w) [] initProps

/-- Base equation for `compLoop` at `fuel = 0`. -/
theorem compLoop_zero (w : Fin n → ℤ) (sols pSet : List (Fin n → ℕ)) :
    compLoop w 0 sols pSet = sols := by
  rfl

/-- Step equation for `compLoop`. -/
theorem compLoop_succ (w : Fin n → ℤ) (fuel : ℕ) (sols pSet : List (Fin n → ℕ)) :
    compLoop w (fuel + 1) sols pSet =
      if pSet.isEmpty then sols
      else
        let allNext := pSet.flatMap (ghExpand w)
        let newSols := allNext.filter fun q ↦ decide (defect w q = 0)
        let newProps := allNext.filter fun q ↦
          decide (defect w q ≠ 0) && !sols.any fun s ↦ decide (s ≤ q)
        compLoop w fuel (sols ++ newSols) newProps := by
  rfl

/-- Expansion of `compAlg` in terms of `compLoop`. -/
theorem compAlg_eq_compLoop (w : Fin n → ℤ) :
    compAlg w =
      compLoop w (maxNegWeight w + maxPosWeight w) []
        (((List.finRange n).filter fun i ↦ decide (0 < w i)).map fun i ↦ Pi.single i 1) := by
  rfl

private theorem flatMap_ghExpand_nodup {w : Fin n → ℤ} {pSet : List (Fin n → ℕ)}
    (hnd : pSet.Nodup) (hder : ∀ p ∈ pSet, Nonempty (GHDerivation w p)) :
    (pSet.flatMap (ghExpand w)).Nodup := by
  induction pSet with
  | nil => simp
  | cons p ps ih =>
    rcases List.nodup_cons.mp hnd with ⟨hp_not, hps_nd⟩
    simp only [List.flatMap_cons, List.nodup_append]
    refine ⟨ghExpand_nodup w p, ih hps_nd fun q hq ↦ hder q (List.mem_cons_of_mem p hq), ?_⟩
    intro q hqp q' hq' hEq
    subst hEq
    rcases List.mem_flatMap.mp hq' with ⟨p', hp', hqp'⟩
    rcases (mem_ghExpand_iff w p q).mp hqp with ⟨i, hstep⟩
    rcases (mem_ghExpand_iff w p' q).mp hqp' with ⟨i', hstep'⟩
    rcases hder p (List.mem_cons_self ..) with ⟨dp⟩
    rcases hder p' (List.mem_cons_of_mem p hp') with ⟨dp'⟩
    have hp_eq : p = p' := (ghStep_parent_unique dp dp' hstep hstep').1
    exact hp_not (hp_eq ▸ hp')

private theorem compLoop_inv {w : Fin n → ℤ} (hwnz : ∀ i : Fin n, w i ≠ 0) :
    ∀ (fuel r : ℕ) (sols pSet : List (Fin n → ℕ)),
      1 ≤ r →
      sols.Nodup →
      (∀ s, s ∈ sols ↔ IsMinimalSolution w s ∧ (∑ i : Fin n, s i) ≤ r) →
      pSet.Nodup →
      (∀ p, p ∈ pSet ↔
        IsIrreducibleProposal w p ∧ defect w p ≠ 0 ∧ (∑ i : Fin n, p i) = r ∧
          Nonempty (GHDerivation w p)) →
      (compLoop w fuel sols pSet).Nodup ∧
        ∀ s, s ∈ compLoop w fuel sols pSet ↔
          IsMinimalSolution w s ∧ (∑ i : Fin n, s i) ≤ r + fuel := by
  intro fuel
  induction fuel with
  | zero =>
    intro r sols pSet _ hs_nd hs_mem _ _
    simpa [compLoop] using ⟨hs_nd, hs_mem⟩
  | succ fuel ih =>
    intro r sols pSet hr hs_nd hs_mem hp_nd hp_mem
    simp only [compLoop]
    split_ifs with hemp
    · have hp_nil : pSet = [] := List.isEmpty_iff.mp hemp
      refine ⟨hs_nd, fun s ↦ ?_⟩
      rw [hs_mem]
      constructor
      · exact fun ⟨hmin, hle⟩ ↦ ⟨hmin, by omega⟩
      · rintro ⟨hmin, _⟩
        refine ⟨hmin, ?_⟩
        by_contra hgt
        push Not at hgt
        rcases exists_ghDerivation_of_minimal hmin (fun i _ ↦ hwnz i) with ⟨d⟩
        have hlen_eq : d.len + 1 = ∑ i : Fin n, s i := by
          simpa [d.end_eq] using (d.sum_vec ⟨d.len, Nat.lt_succ_self d.len⟩).symm
        have hr_lt : r - 1 < d.len := by omega
        let t : Fin d.len := ⟨r - 1, hr_lt⟩
        have hmid := d.mid_irreducible_of_minimal hmin t
        set p : Fin n → ℕ := d.vec t.castSucc
        have hp_sum : (∑ i : Fin n, p i) = r := by
          have h1 : (∑ i : Fin n, p i) = (t.castSucc).1 + 1 := d.sum_vec t.castSucc
          have h2 : (t.castSucc).1 = r - 1 := rfl
          omega
        have hp_der : Nonempty (GHDerivation w p) := by
          exact ⟨{
            len := r - 1
            startIdx := d.startIdx
            start_pos := d.start_pos
            vec := fun u ↦ d.vec ⟨u.1, by omega⟩
            idx := fun u ↦ d.idx ⟨u.1, by omega⟩
            start_eq := d.start_eq
            end_eq := rfl
            step_gh := fun u ↦ d.step_gh ⟨u.1, by omega⟩
          }⟩
        have hp_in : p ∈ pSet := (hp_mem p).mpr ⟨hmid.1, hmid.2, hp_sum, hp_der⟩
        rw [hp_nil] at hp_in
        exact List.not_mem_nil hp_in
    · dsimp only [compRound]
      set allNext : List (Fin n → ℕ) := pSet.flatMap (ghExpand w)
      set newSols : List (Fin n → ℕ) := allNext.filter fun q ↦ decide (defect w q = 0)
      set newProps : List (Fin n → ℕ) := allNext.filter fun q ↦
        decide (defect w q ≠ 0) && !sols.any fun s ↦ decide (s ≤ q)
      have hall_nd : allNext.Nodup :=
        flatMap_ghExpand_nodup hp_nd fun p hp ↦ ((hp_mem p).mp hp).2.2.2
      have hall_sum : ∀ q ∈ allNext, (∑ i : Fin n, q i) = r + 1 := by
        intro q hq
        rcases List.mem_flatMap.mp hq with ⟨p, hp, hqp⟩
        rcases (mem_ghExpand_iff w p q).mp hqp with ⟨i, hstep⟩
        have hpeq := ((ghStep_iff w p i q).mp hstep).1
        rw [hpeq, sum_incAt, ((hp_mem p).mp hp).2.2.1]
      have hnewSols_nd : newSols.Nodup := hall_nd.filter _
      have hsols'_nd : (sols ++ newSols).Nodup := by
        rw [List.nodup_append]
        refine ⟨hs_nd, hnewSols_nd, fun a ha b hb hEq ↦ ?_⟩
        subst hEq
        have ha_le : (∑ i : Fin n, a i) ≤ r := ((hs_mem a).mp ha).2
        have hb_eq : (∑ i : Fin n, a i) = r + 1 := hall_sum a (List.mem_filter.mp hb).1
        omega
      have hsols'_mem : ∀ s, s ∈ sols ++ newSols ↔
          IsMinimalSolution w s ∧ (∑ i : Fin n, s i) ≤ r + 1 := by
        intro s
        rw [List.mem_append, hs_mem]
        constructor
        · rintro (⟨hmin, hle⟩ | hnew)
          · exact ⟨hmin, Nat.le_succ_of_le hle⟩
          · rcases List.mem_filter.mp hnew with ⟨hall, hdef0⟩
            have hdef : defect w s = 0 := of_decide_eq_true hdef0
            rcases List.mem_flatMap.mp hall with ⟨p, hp, hps⟩
            rcases (mem_ghExpand_iff w p s).mp hps with ⟨i, hstep⟩
            have hseq := ((ghStep_iff w p i s).mp hstep).1
            have hirr := ((hp_mem p).mp hp).1
            have hmin : IsMinimalSolution w s :=
              hseq ▸ isMinimalSolution_of_irreducible_step_zero hirr (hseq ▸ hdef)
            exact ⟨hmin, le_of_eq (hall_sum s hall)⟩
        · rintro ⟨hmin, hle⟩
          rcases Nat.lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨hmin, Nat.lt_succ_iff.mp hlt⟩
          · refine Or.inr (List.mem_filter.mpr ⟨?_,
              decide_eq_true ((isWeightSolution_iff w s).mp hmin.isSolution)⟩)
            rcases exists_ghDerivation_of_minimal hmin (fun i _ ↦ hwnz i) with ⟨d⟩
            have hlen_eq : d.len + 1 = ∑ i : Fin n, s i := by
              simpa [d.end_eq] using (d.sum_vec ⟨d.len, Nat.lt_succ_self d.len⟩).symm
            have hlen_pos : 0 < d.len := by omega
            let lastT : Fin d.len := ⟨d.len - 1, Nat.sub_lt hlen_pos (Nat.succ_pos 0)⟩
            have hmid := d.mid_irreducible_of_minimal hmin lastT
            set p : Fin n → ℕ := d.vec lastT.castSucc
            have hp_sum : (∑ i : Fin n, p i) = r := by
              have h1 : (∑ i : Fin n, p i) = (lastT.castSucc).1 + 1 := d.sum_vec lastT.castSucc
              have h2 : (lastT.castSucc).1 = d.len - 1 := rfl
              omega
            have hp_der : Nonempty (GHDerivation w p) := by
              exact ⟨{
                len := d.len - 1
                startIdx := d.startIdx
                start_pos := d.start_pos
                vec := fun u ↦ d.vec ⟨u.1, by omega⟩
                idx := fun u ↦ d.idx ⟨u.1, by omega⟩
                start_eq := d.start_eq
                end_eq := rfl
                step_gh := fun u ↦ d.step_gh ⟨u.1, by omega⟩
              }⟩
            have hp_in : p ∈ pSet := (hp_mem p).mpr ⟨hmid.1, hmid.2, hp_sum, hp_der⟩
            have hstep_s : GHStep w p (d.idx lastT) s := by
              have hEqEnd : lastT.succ = ⟨d.len, Nat.lt_succ_self d.len⟩ := by
                ext; dsimp [lastT]; omega
              have hst := d.step_gh lastT
              rw [hEqEnd, d.end_eq] at hst
              exact hst
            exact List.mem_flatMap.mpr
              ⟨p, hp_in, (mem_ghExpand_iff w p s).mpr ⟨d.idx lastT, hstep_s⟩⟩
      have hnewProps_nd : newProps.Nodup := hall_nd.filter _
      have hnewProps_mem : ∀ q, q ∈ newProps ↔
          IsIrreducibleProposal w q ∧ defect w q ≠ 0 ∧ (∑ i : Fin n, q i) = r + 1 ∧
            Nonempty (GHDerivation w q) := by
        intro q
        simp only [newProps, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, List.any_eq_false]
        constructor
        · rintro ⟨hq_all, hdef_ne, hnodom⟩
          rcases List.mem_flatMap.mp hq_all with ⟨p, hp, hqp⟩
          rcases (mem_ghExpand_iff w p q).mp hqp with ⟨i, hstep⟩
          rcases (hp_mem p).mp hp with ⟨hp_irr, _, hp_sum, ⟨dp⟩⟩
          have hq_prop : IsProposal w q :=
            isProposal_of_completionStep ((isIrreducibleProposal_iff w p).mp hp_irr).1
              hstep.toCompletionStep
          have hq_sum : (∑ j : Fin n, q j) = r + 1 := hall_sum q hq_all
          have hq_irr : IsIrreducibleProposal w q := by
            refine (isIrreducibleProposal_iff w q).mpr ⟨hq_prop, fun s hs hsq ↦ ?_⟩
            rcases exists_minimal_le_of_isNonzeroSolution hs with ⟨m, hm, hms⟩
            have hmq : m ≤ q := le_trans hms hsq
            have hne_mq : m ≠ q := fun hEq ↦
              hdef_ne (hEq ▸ (isWeightSolution_iff w m).mp hm.isSolution)
            have hlt_sum : (∑ j : Fin n, m j) < ∑ j : Fin n, q j := by
              have hex : ∃ j : Fin n, m j < q j := by
                by_contra hall
                push Not at hall
                exact hne_mq (funext fun j ↦ le_antisymm (hmq j) (hall j))
              rcases hex with ⟨j, hj⟩
              exact Finset.sum_lt_sum (fun k _ ↦ hmq k) ⟨j, Finset.mem_univ j, hj⟩
            have hm_le : (∑ j : Fin n, m j) ≤ r := by omega
            have hm_sols : m ∈ sols := (hs_mem m).mpr ⟨hm, hm_le⟩
            have hfalse := hnodom m hm_sols
            exact absurd (decide_eq_true hmq) (by simp [hfalse])
          exact ⟨hq_irr, hdef_ne, hq_sum, ⟨dp.snoc hstep⟩⟩
        · rintro ⟨hq_irr, hdef_ne, hq_sum, ⟨dq⟩⟩
          have hlen_eq : dq.len + 1 = ∑ j : Fin n, q j := by
            simpa [dq.end_eq] using (dq.sum_vec ⟨dq.len, Nat.lt_succ_self dq.len⟩).symm
          have hlen_pos : 0 < dq.len := by omega
          let lastT : Fin dq.len := ⟨dq.len - 1, Nat.sub_lt hlen_pos (Nat.succ_pos 0)⟩
          set p : Fin n → ℕ := dq.vec lastT.castSucc
          have hstep_q : GHStep w p (dq.idx lastT) q := by
            have hEqEnd : lastT.succ = ⟨dq.len, Nat.lt_succ_self dq.len⟩ := by
              ext; dsimp [lastT]; omega
            have hst := dq.step_gh lastT
            rw [hEqEnd, dq.end_eq] at hst
            exact hst
          have hp_le_q : p ≤ q := ((ghStep_iff w _ _ _).mp hstep_q).1 ▸ le_incAt p (dq.idx lastT)
          have hp_irr : IsIrreducibleProposal w p := by
            refine (isIrreducibleProposal_iff w p).mpr ⟨dq.isProposal_vec lastT.castSucc, ?_⟩
            intro s hs hsp
            exact ((isIrreducibleProposal_iff w q).mp hq_irr).2 s hs (le_trans hsp hp_le_q)
          have hp_def : defect w p ≠ 0 := by
            rcases ((ghStep_iff w _ _ _).mp hstep_q).2 with ⟨hneg, _, _⟩ | ⟨hpos, _, _⟩ <;> omega
          have hp_sum : (∑ j : Fin n, p j) = r := by
            have h1 : (∑ j : Fin n, p j) = (lastT.castSucc).1 + 1 := dq.sum_vec lastT.castSucc
            have h2 : (lastT.castSucc).1 = dq.len - 1 := rfl
            omega
          have hp_der : Nonempty (GHDerivation w p) := by
            exact ⟨{
              len := dq.len - 1
              startIdx := dq.startIdx
              start_pos := dq.start_pos
              vec := fun u ↦ dq.vec ⟨u.1, by omega⟩
              idx := fun u ↦ dq.idx ⟨u.1, by omega⟩
              start_eq := dq.start_eq
              end_eq := rfl
              step_gh := fun u ↦ dq.step_gh ⟨u.1, by omega⟩
            }⟩
          have hp_in : p ∈ pSet := (hp_mem p).mpr ⟨hp_irr, hp_def, hp_sum, hp_der⟩
          have hq_all : q ∈ allNext :=
            List.mem_flatMap.mpr ⟨p, hp_in, (mem_ghExpand_iff w p q).mpr ⟨dq.idx lastT, hstep_q⟩⟩
          refine ⟨hq_all, hdef_ne, fun s hs ↦ ?_⟩
          have hs_min : IsMinimalSolution w s := ((hs_mem s).mp hs).1
          exact ((isIrreducibleProposal_iff w q).mp hq_irr).2 s hs_min.isNonzero
      have hrec := ih (r + 1) (sols ++ newSols) newProps (by omega) hsols'_nd hsols'_mem
        hnewProps_nd hnewProps_mem
      have hrw : r + 1 + fuel = r + (fuel + 1) := by omega
      rwa [hrw] at hrec

private theorem compAlg_spec {w : Fin n → ℤ} (hwnz : ∀ i : Fin n, w i ≠ 0) :
    (compAlg w).Nodup ∧ ∀ s, s ∈ compAlg w ↔ IsMinimalSolution w s := by
  let initProps : List (Fin n → ℕ) :=
    ((List.finRange n).filter fun i ↦ decide (0 < w i)).map fun i ↦ Pi.single i 1
  have hinit_nd : initProps.Nodup := by
    refine List.Nodup.map ?_ ((List.nodup_finRange n).filter _)
    intro i j hEq
    by_contra hne
    have hval := congrFun hEq i
    simp [Pi.single_eq_of_ne hne] at hval
  have hinit_mem : ∀ p, p ∈ initProps ↔
      IsIrreducibleProposal w p ∧ defect w p ≠ 0 ∧ (∑ i : Fin n, p i) = 1 ∧
        Nonempty (GHDerivation w p) := by
    intro p
    simp only [initProps, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    constructor
    · rintro ⟨i, hwi, rfl⟩
      have hdef : defect w (Pi.single i 1) = w i := by simp [defect_single]
      have hsum : (∑ j : Fin n, (Pi.single i (1 : ℕ) : Fin n → ℕ) j) = 1 := by
        rw [← incAt_zero, sum_incAt]
        simp
      have hirr : IsIrreducibleProposal w (Pi.single i 1) := by
        refine (isIrreducibleProposal_iff w _).mpr ⟨isProposal_single w i, fun s hs hsp ↦ ?_⟩
        have hs_le : ∀ j, j ≠ i → s j = 0 := fun j hj ↦ by
          have h1 := hsp j
          simp only [Pi.single_eq_of_ne hj, Nat.le_zero] at h1
          exact h1
        have hsi : s i = 1 := by
          have h1 : s i ≤ 1 := by simpa using hsp i
          by_contra hne1
          have hs0 : s i = 0 := by omega
          apply hs.ne_zero
          ext j
          by_cases hj : j = i
          · subst hj; exact hs0
          · exact hs_le j hj
        have hseq : s = Pi.single i 1 := by
          ext j
          by_cases hj : j = i
          · subst hj; simp [hsi]
          · simp [Pi.single_eq_of_ne hj, hs_le j hj]
        have hds0 : defect w s = 0 := (isWeightSolution_iff w s).mp hs.isSolution
        rw [hseq, hdef] at hds0
        omega
      refine ⟨hirr, by omega, hsum, ⟨{
        len := 0
        startIdx := i
        start_pos := hwi
        vec := fun _ ↦ Pi.single i 1
        idx := Fin.elim0
        start_eq := rfl
        end_eq := rfl
        step_gh := fun t ↦ t.elim0
      }⟩⟩
    · rintro ⟨_, _, hsum, ⟨d⟩⟩
      have hlen0 : d.len = 0 := by
        have h1 : (∑ i : Fin n, p i) = d.len + 1 := by
          simpa [d.end_eq] using d.sum_vec ⟨d.len, Nat.lt_succ_self d.len⟩
        omega
      have hp_eq : p = Pi.single d.startIdx 1 :=
        d.end_eq.symm.trans (by
          have h0 : (⟨d.len, Nat.lt_succ_self d.len⟩ : Fin (d.len + 1)) = 0 := Fin.ext hlen0
          rw [h0, d.start_eq])
      exact ⟨d.startIdx, d.start_pos, hp_eq.symm⟩
  have hs0_mem : ∀ s, s ∈ ([] : List (Fin n → ℕ)) ↔
      IsMinimalSolution w s ∧ (∑ i : Fin n, s i) ≤ 1 := by
    intro s
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hmin hle
    have hsum_pos : 0 < ∑ i : Fin n, s i := by
      rcases exists_ghDerivation_of_minimal hmin (fun i _ ↦ hwnz i) with ⟨d⟩
      have h1 : (∑ i : Fin n, s i) = d.len + 1 := by
        simpa [d.end_eq] using d.sum_vec ⟨d.len, Nat.lt_succ_self d.len⟩
      omega
    have hsum1 : (∑ i : Fin n, s i) = 1 := by omega
    rcases exists_ghDerivation_of_minimal hmin (fun i _ ↦ hwnz i) with ⟨d⟩
    have h1 : (∑ i : Fin n, s i) = d.len + 1 := by
      simpa [d.end_eq] using d.sum_vec ⟨d.len, Nat.lt_succ_self d.len⟩
    have hlen0 : d.len = 0 := by omega
    have hs_eq : s = Pi.single d.startIdx 1 :=
      d.end_eq.symm.trans (by
        have h0 : (⟨d.len, Nat.lt_succ_self d.len⟩ : Fin (d.len + 1)) = 0 := Fin.ext hlen0
        rw [h0, d.start_eq])
    have hdef0 : defect w s = 0 := (isWeightSolution_iff w s).mp hmin.isSolution
    rw [hs_eq, defect_single] at hdef0
    have := d.start_pos
    omega
  have hloop := compLoop_inv hwnz (maxNegWeight w + maxPosWeight w) 1 [] initProps le_rfl
    List.nodup_nil hs0_mem hinit_nd hinit_mem
  refine ⟨hloop.1, fun s ↦ ?_⟩
  rw [compAlg, hloop.2 s]
  constructor
  · exact And.left
  · intro hmin
    refine ⟨hmin, ?_⟩
    have hsum_eq : (∑ i : Fin n, s i) = posCoordSum w s + negCoordSum w s :=
      sum_eq_posCoordSum_add_negCoordSum hwnz s
    have hp := lambert_bound_pos hmin (fun i _ ↦ hwnz i)
    have hn := lambert_bound_neg hmin (fun i _ ↦ hwnz i)
    omega

/-- Soundness and completeness of the repaired Guckenbiehl-Herold completion procedure
`compAlg` (Figure 2, `main.tex:250-284`): for every weight vector with nonzero weights,
`s ∈ compAlg w ↔ IsMinimalSolution w s`. -/
theorem compAlg_mem_iff {w : Fin n → ℤ} (hwnz : ∀ i : Fin n, w i ≠ 0) (s : Fin n → ℕ) :
    s ∈ compAlg w ↔ IsMinimalSolution w s :=
  (compAlg_spec hwnz).2 s

/-- Single-computation uniqueness (`Nodup`) of `compAlg`: every minimal solution is generated
exactly once. -/
theorem compAlg_nodup {w : Fin n → ℤ} (hwnz : ∀ i : Fin n, w i ≠ 0) :
    (compAlg w).Nodup :=
  (compAlg_spec hwnz).1

end ExecutableCompletionAlgorithm

section Section22FormalizationNotes

/-- The literal prose rule in `main.tex:237-240` (which omits `p k > 0`): forbids incrementing
index `i` whenever there exists any `k > i` of the same weight sign. -/
def LiteralProseGHStep {n : ℕ} (w : Fin n → ℤ) (p : Fin n → ℕ) (i : Fin n) (q : Fin n → ℕ) :
    Prop :=
  q = incAt p i ∧
    ((defect w p < 0 ∧ 0 < w i ∧ ∀ k : Fin n, i < k → ¬(0 < w k)) ∨
     (0 < defect w p ∧ w i < 0 ∧ ∀ k : Fin n, i < k → ¬(w k < 0)))

/-- Counterexample to the literal prose Guckenbiehl-Herold rule (`main.tex:237-240`):
for `w = ![1, 1, -1]` (i.e. `x_0 + x_1 = x_2`), the vector `s = ![1, 0, 1]` is a minimal
solution, yet no literal-prose step can ever increment coordinate `0` (since `1 > 0` has
`w 1 = 1 > 0`). In particular, `s` cannot be obtained from `![0, 0, 1]` by `LiteralProseGHStep`,
nor can any minimal solution with `s 0 > 1` be reached at all. -/
theorem prose_gh_rule_incomplete_counterexample :
    let w : Fin 3 → ℤ := ![1, 1, -1]
    let s : Fin 3 → ℕ := ![1, 0, 1]
    IsMinimalSolution w s ∧
      ∀ p q : Fin 3 → ℕ, ¬LiteralProseGHStep w p 0 q := by
  intro w s
  constructor
  · rw [isMinimalSolution_iff]
    refine ⟨IsNonzeroSolution.mk ((isWeightSolution_iff w s).mpr ?_) ?_, ?_⟩
    · rw [defect_eq_sum]
      decide
    · intro h
      have h0 := congrFun h 0
      simp [s] at h0
    · intro y hy hys
      have hy0 : y 0 ≤ 1 := hys 0
      have hy1 : y 1 = 0 := Nat.le_zero.mp (hys 1)
      have hy2 : y 2 ≤ 1 := hys 2
      have hdef : defect w y = 0 := (isWeightSolution_iff w y).mp hy.isSolution
      rw [defect_eq_sum, Fin.sum_univ_three] at hdef
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hy1] at hdef
      have hne0 : y 0 ≠ 0 ∨ y 2 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hy.ne_zero
        ext i
        fin_cases i <;> simp [hboth.1, hy1, hboth.2]
      ext i
      fin_cases i <;> simp [s] <;> omega
  · intro p q hstep
    rcases hstep with ⟨_, ⟨_, _, hforbid⟩ | ⟨_, hneg, _⟩⟩
    · exact hforbid 1 (by decide) (by decide)
    · exact absurd hneg (by decide)

/-- Counterexample to Figure 2's literal initialization with all unit vectors (`main.tex:253-257`):
for `w = ![1, -1]` (i.e. `x_0 = x_1`), starting from both `Pi.single 0 1` and `Pi.single 1 1`
yields two distinct `GHStep` derivations reaching the same minimal solution `![1, 1]`, so the
one-round solution output `[!(1, 1), !(1, 1)]` is not duplicate-free. -/
theorem fig2_dual_init_duplicates_counterexample :
    let w : Fin 2 → ℤ := ![1, -1]
    let s : Fin 2 → ℕ := ![1, 1]
    let initAll : List (Fin 2 → ℕ) := (List.finRange 2).map fun i ↦ Pi.single i 1
    IsMinimalSolution w s ∧
      GHStep w (Pi.single 0 1) 1 s ∧
      GHStep w (Pi.single 1 1) 0 s ∧
      ¬((compRound w [] initAll).1).Nodup := by
  intro w s initAll
  have hmin : IsMinimalSolution w s := by
    rw [isMinimalSolution_iff]
    refine ⟨IsNonzeroSolution.mk ((isWeightSolution_iff w s).mpr ?_) ?_, ?_⟩
    · rw [defect_eq_sum]; decide
    · intro h; have h0 := congrFun h 0; simp [s] at h0
    · intro y hy hys
      have hy0 : y 0 ≤ 1 := hys 0
      have hy1 : y 1 ≤ 1 := hys 1
      have hdef : defect w y = 0 := (isWeightSolution_iff w y).mp hy.isSolution
      rw [defect_eq_sum, Fin.sum_univ_two] at hdef
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one] at hdef
      have hne0 : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hy.ne_zero
        ext i
        fin_cases i <;> simp [hboth.1, hboth.2]
      ext i
      fin_cases i <;> simp [s] <;> omega
  have hstep0 : GHStep w (Pi.single 0 1) 1 s := by
    refine (ghStep_iff w _ _ _).mpr ⟨?_, Or.inr ⟨?_, by decide, ?_⟩⟩
    · ext i; fin_cases i <;> simp [s, incAt_apply_self, incAt_apply_ne]
    · rw [defect_single]; decide
    · intro k hk; fin_cases k <;> simp at hk
  have hstep1 : GHStep w (Pi.single 1 1) 0 s := by
    refine (ghStep_iff w _ _ _).mpr ⟨?_, Or.inl ⟨?_, by decide, ?_⟩⟩
    · ext i; fin_cases i <;> simp [s, incAt_apply_self, incAt_apply_ne]
    · rw [defect_single]; decide
    · intro k hk hwk; fin_cases k <;> simp [w] at hk hwk
  have hnot_nd : ¬((compRound w [] initAll).1).Nodup := by
    have h0 : s ∈ ghExpand w (Pi.single 0 1) := (mem_ghExpand_iff w _ _).mpr ⟨1, hstep0⟩
    have h1 : s ∈ ghExpand w (Pi.single 1 1) := (mem_ghExpand_iff w _ _).mpr ⟨0, hstep1⟩
    have hsdef : defect w s = 0 := (isWeightSolution_iff w s).mp hmin.isSolution
    intro hnd
    have hinit_eq : initAll = [Pi.single 0 1, Pi.single 1 1] := by
      simp [initAll, List.finRange]
    simp only [compRound, hinit_eq, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.filter_append, List.nodup_append] at hnd
    have hs_left : s ∈ (ghExpand w (Pi.single 0 1)).filter (fun q ↦ decide (defect w q = 0)) :=
      List.mem_filter.mpr ⟨h0, decide_eq_true hsdef⟩
    have hs_right : s ∈ (ghExpand w (Pi.single 1 1)).filter (fun q ↦ decide (defect w q = 0)) :=
      List.mem_filter.mpr ⟨h1, decide_eq_true hsdef⟩
    exact hnd.2.2 s hs_left s hs_right rfl
  exact ⟨hmin, hstep0, hstep1, hnot_nd⟩

end Section22FormalizationNotes

end Papers.arxiv_2104_05200
