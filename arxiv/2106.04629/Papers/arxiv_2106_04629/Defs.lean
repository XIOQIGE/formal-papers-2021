module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debasis Dwibedy, Rakesh Mohanty, "New
   Competitive Semi-online Scheduling Algorithms for Small Number of Identical Machines",
   arXiv:2106.04629v1, https://arxiv.org/abs/2106.04629v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Scheduling.IdenticalMachines
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Semi-online Scheduling on Two and Three Identical Machines: Core Definitions

Core definitions and semantic API for the formalization of Debasis Dwibedy and Rakesh Mohanty,
*New Competitive Semi-online Scheduling Algorithms for Small Number of Identical Machines*
(`arXiv:2106.04629v1`, `main.tex`).

Machine loads (`load`, `prefixLoad`), makespan (`makespan`), optimal offline makespan
(`optMakespan`), and Graham's list scheduling (`IsListSchedule`, `listSchedule`) are imported
directly from `CslibFrontier.Algorithms.Lean.Scheduling.IdenticalMachines`.

## Main definitions

* `Papers.arxiv_2106_04629.fractionalLowerBound`: the fractional lower bound
  `max ((∑ j, p j) / m) (max_j p j)` written in Table 1 (`main.tex:81`), proved `≤ optMakespan`.
* `Papers.arxiv_2106_04629.SemiOnlineAlg`: deterministic semi-online scheduling algorithms on
  `m` identical machines with prior knowledge of total job sum `Sum`.
* `Papers.arxiv_2106_04629.listScheduleAlg`: Graham's list scheduling wrapped as a
  `SemiOnlineAlg`, agreeing pointwise with `Cslib.Algorithms.Lean.Scheduling.listSchedule`.
* `Papers.arxiv_2106_04629.threshold2Alg`, `alg2DS`, `algI2DS`: Algorithms `2DS`
  (`main.tex:170-187`) and `I2DS` (`main.tex:239-256`) for two identical machines.
* `Papers.arxiv_2106_04629.Is3DSSchedule`, `alg3DS`: tie-breaking-agnostic specification and
  computable implementation of Algorithm `3DS` (`main.tex:302-320`) for three identical machines.
* `Papers.arxiv_2106_04629.algI3DS`, `algI3DSIntended`: literal (`main.tex:354-377`, line 364)
  and proof-implied (`main.tex:389`) variants of Algorithm `I3DS` for three identical machines.
-/

public section

namespace Papers.arxiv_2106_04629

open Finset
open Cslib.Algorithms.Lean.Scheduling

variable {α : Type*} {n m : ℕ}

section FractionalLowerBound

variable [Field α] [LinearOrder α]

variable (m) in
/-- The standard fractional makespan lower bound `max ((∑ j, p j) / m) (max_j p j)`, which
Table 1 (`main.tex:81`) lists as `C_{OPT}`. For `n = 0` it equals `0`. -/
def fractionalLowerBound (p : Fin n → α) : α :=
  if h : n = 0 then 0
  else max ((∑ j, p j) / m) (univ.sup' (by
    have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩
    exact univ_nonempty) p)

/-- The fractional lower bound is at least the average load `(∑ j, p j) / m`. -/
theorem div_sum_le_fractionalLowerBound (p : Fin n → α) (hn : 0 < n) :
    (∑ j, p j) / m ≤ fractionalLowerBound m p := by
  unfold fractionalLowerBound
  rw [dite_eq_right hn.ne']
  exact le_max_left _ _

/-- The fractional lower bound is at least every job's processing time. -/
theorem le_fractionalLowerBound (p : Fin n → α) (j : Fin n) :
    p j ≤ fractionalLowerBound m p := by
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  unfold fractionalLowerBound
  rw [dite_eq_right hn]
  exact le_trans (le_sup' p (mem_univ j)) (le_max_right _ _)

/-- Nonnegativity of `fractionalLowerBound` for nonnegative job sizes. -/
theorem fractionalLowerBound_nonneg (p : Fin n → α) (hp : ∀ j, 0 ≤ p j) :
    0 ≤ fractionalLowerBound m p := by
  by_cases hn : n = 0
  · simp [fractionalLowerBound, hn]
  · exact le_trans (hp ⟨0, Nat.pos_of_ne_zero hn⟩) (le_fractionalLowerBound p _)

/-- Positivity of `fractionalLowerBound` when there is a job of positive size. -/
theorem fractionalLowerBound_pos (p : Fin n → α) (j : Fin n) (hpj : 0 < p j) :
    0 < fractionalLowerBound m p :=
  lt_of_lt_of_le hpj (le_fractionalLowerBound p j)

/-- Upper bound characterization of `fractionalLowerBound` for `n > 0`. -/
theorem fractionalLowerBound_le_iff (p : Fin n → α) (hn : 0 < n) {B : α} :
    fractionalLowerBound m p ≤ B ↔ (∑ j, p j) / m ≤ B ∧ ∀ j, p j ≤ B := by
  unfold fractionalLowerBound
  rw [dite_eq_right hn.ne', max_le_iff, sup'_le_iff]
  simp

/-- The fractional lower bound from Table 1 is always at most the true optimal offline makespan
`optMakespan m p` (`main.tex:54, 81`). -/
theorem fractionalLowerBound_le_optMakespan [IsStrictOrderedRing α] [NeZero m]
    (p : Fin n → α) (hp : ∀ j, 0 ≤ p j) :
    fractionalLowerBound m p ≤ optMakespan m p := by
  unfold fractionalLowerBound
  split_ifs with hn
  · subst hn
    have h0 : makespan p (fun j : Fin 0 ↦ (j.elim0 : Fin m)) = 0 := by
      rw [makespan_def]
      refine le_antisymm ?_ ?_
      · rw [sup'_le_iff]
        intro i _
        simp [load_def]
      · refine le_trans ?_ (le_sup' _ (mem_univ (0 : Fin m)))
        simp [load_def]
    have hle : optMakespan m p ≤ 0 := h0 ▸ optMakespan_le p (fun j : Fin 0 ↦ (j.elim0 : Fin m))
    have hge : 0 ≤ optMakespan m p := by
      obtain ⟨σ, hσ⟩ := exists_makespan_eq_optMakespan m p
      rw [← hσ]
      exact le_trans (by simp [load_def]) (load_le_makespan p σ (0 : Fin m))
    linarith
  · rw [max_le_iff]
    refine ⟨?_, ?_⟩
    · have hmpos : (0 : α) < m := Nat.cast_pos.mpr (NeZero.pos m)
      rw [div_le_iff₀ hmpos]
      have hsum := sum_le_card_nsmul_optMakespan (m := m) p
      rw [nsmul_eq_mul, mul_comm] at hsum
      exact hsum
    · rw [sup'_le_iff]
      intro j _
      exact le_optMakespan p hp j

/-- Positivity of `optMakespan` when there is a job of positive size. -/
theorem optMakespan_pos [IsStrictOrderedRing α] [NeZero m]
    (p : Fin n → α) (hp : ∀ k, 0 ≤ p k) (j : Fin n) (hpj : 0 < p j) :
    0 < optMakespan m p :=
  lt_of_lt_of_le hpj (le_optMakespan p hp j)

end FractionalLowerBound

section LoadHelpers

variable [AddCommMonoid α]

/-- Makespan on two identical machines equals `max (load p σ 0) (load p σ 1)`. -/
theorem makespan_two_eq [LinearOrder α] (p : Fin n → α) (σ : Fin n → Fin 2) :
    makespan p σ = max (load p σ 0) (load p σ 1) := by
  refine le_antisymm ?_ ?_
  · rw [makespan_le_iff]
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (load_le_makespan p σ 0) (load_le_makespan p σ 1)

/-- Makespan on three identical machines equals `max (load p σ 0) (max (load p σ 1) (load p σ 2))`.
-/
theorem makespan_three_eq [LinearOrder α] (p : Fin n → α) (σ : Fin n → Fin 3) :
    makespan p σ = max (load p σ 0) (max (load p σ 1) (load p σ 2)) := by
  refine le_antisymm ?_ ?_
  · rw [makespan_le_iff]
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · exact max_le (load_le_makespan p σ 0)
      (max_le (load_le_makespan p σ 1) (load_le_makespan p σ 2))

/-- Monotonicity of `prefixLoad` in the prefix length for nonnegative job sizes. -/
theorem prefixLoad_mono [LinearOrder α] [IsOrderedAddMonoid α] (p : Fin n → α)
    (hp : ∀ j, 0 ≤ p j) (σ : Fin n → Fin m) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (i : Fin m) :
    prefixLoad p σ k₁ i ≤ prefixLoad p σ k₂ i := by
  rw [prefixLoad_def, prefixLoad_def]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ ↦ hp j)
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact ⟨lt_of_lt_of_le hj.1 hk, hj.2⟩

/-- Every prefix load is at most the final load for nonnegative job sizes. -/
theorem prefixLoad_le_load [LinearOrder α] [IsOrderedAddMonoid α] (p : Fin n → α)
    (hp : ∀ j, 0 ≤ p j) (σ : Fin n → Fin m) (k : ℕ) (i : Fin m) :
    prefixLoad p σ k i ≤ load p σ i := by
  rw [← prefixLoad_of_le p σ (le_max_left n k) i]
  exact prefixLoad_mono p hp σ (le_max_right n k) i

end LoadHelpers

section SemiOnline

/-- A deterministic semi-online scheduling algorithm on `m` identical machines with known total
processing time `Sum` (`main.tex:55-58, 131-138`). Upon arrival of job `cur` after previous jobs
`prev`, the algorithm irrevocably chooses a machine in `Fin m` using only `totalSum`, `prev`,
and `cur`. -/
@[ext]
structure SemiOnlineAlg (m : ℕ) (α : Type*) where
  /-- Machine assigned to job `cur` given total sum `totalSum` and previously arrived jobs
  `prev`. -/
  choose : (totalSum : α) → (prev : List α) → (cur : α) → Fin m

/-- The job-to-machine schedule produced by a deterministic semi-online algorithm `alg` on the
job sequence `p : Fin n → α`, supplying `totalSum = ∑ k, p k` and the exact prefix seen before
each job. -/
def SemiOnlineAlg.schedule [AddCommMonoid α] (alg : SemiOnlineAlg m α) (p : Fin n → α)
    (j : Fin n) : Fin m :=
  alg.choose (∑ k, p k) (List.ofFn fun i : Fin j.val ↦ p ⟨i.val, i.isLt.trans j.isLt⟩) (p j)

/-- Non-anticipativity (causality): if two job sequences have the same total sum and agree on
their first `k + 1` jobs, any deterministic semi-online algorithm assigns job `k` to the same
machine on both sequences. -/
theorem SemiOnlineAlg.schedule_eq_of_prefix [AddCommMonoid α] (alg : SemiOnlineAlg m α)
    {n₁ n₂ : ℕ} {p : Fin n₁ → α} {q : Fin n₂ → α} {k : ℕ} (hk₁ : k < n₁) (hk₂ : k < n₂)
    (hsum : ∑ j, p j = ∑ j, q j)
    (hpref : ∀ i (hi : i ≤ k), p ⟨i, lt_of_le_of_lt hi hk₁⟩ = q ⟨i, lt_of_le_of_lt hi hk₂⟩) :
    alg.schedule p ⟨k, hk₁⟩ = alg.schedule q ⟨k, hk₂⟩ := by
  unfold SemiOnlineAlg.schedule
  have hlist :
      (List.ofFn fun i : Fin k ↦ p ⟨i.val, i.isLt.trans hk₁⟩) =
      (List.ofFn fun i : Fin k ↦ q ⟨i.val, i.isLt.trans hk₂⟩) := by
    congr 1
    funext i
    exact hpref i.val i.isLt.le
  rw [hsum, hlist, hpref k le_rfl]

end SemiOnline

private theorem prefixList_succ (p : Fin n → α) (j : Fin n) :
    (List.ofFn fun i : Fin (j.val + 1) ↦ p ⟨i.val, Nat.lt_of_lt_of_le i.isLt j.isLt⟩) =
      (List.ofFn fun i : Fin j.val ↦ p ⟨i.val, i.isLt.trans j.isLt⟩) ++ [p j] := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn, List.getElem_singleton]
    split_ifs with h
    · rfl
    · have hij : i = j.val := by
        simp only [List.length_ofFn] at hi₁
        omega
      congr 1
      exact Fin.ext hij

section ListScheduleSemiOnline

/-- Graham's list scheduling (`Cslib.Algorithms.Lean.Scheduling.listSchedule`) viewed as a
deterministic semi-online algorithm (it ignores `totalSum` and `cur`, picking the lowest-indexed
least-loaded machine over `prev`). -/
def listScheduleAlg (m : ℕ) (α : Type*) [AddCommMonoid α] [LinearOrder α] [NeZero m] :
    SemiOnlineAlg m α where
  choose := fun _ prev _ ↦
    let pPrev : Fin prev.length → α := fun i ↦ prev[i]
    argminFin (load pPrev (listSchedule (m := m) pPrev))

private theorem load_listSchedule_cast [AddCommMonoid α] [LinearOrder α] [NeZero m]
    {n₁ n₂ : ℕ} (h : n₁ = n₂) (p₁ : Fin n₁ → α) (p₂ : Fin n₂ → α)
    (hp : ∀ i : Fin n₁, p₁ i = p₂ (Fin.cast h i)) :
    load p₁ (listSchedule (m := m) p₁) = load p₂ (listSchedule (m := m) p₂) := by
  subst h
  have hfun : p₁ = p₂ := funext hp
  rw [hfun]

/-- `listScheduleAlg` produces the exact same schedule as
`Cslib.Algorithms.Lean.Scheduling.listSchedule`. -/
theorem listScheduleAlg_schedule_eq [AddCommMonoid α] [LinearOrder α] [NeZero m]
    (p : Fin n → α) :
    (listScheduleAlg m α).schedule p = listSchedule (m := m) p := by
  induction n with
  | zero =>
    funext j
    exact j.elim0
  | succ n ih =>
    funext j
    rw [listSchedule_succ]
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last]
      conv_lhs => unfold SemiOnlineAlg.schedule listScheduleAlg
      dsimp only [Fin.val_last]
      set l : List α := List.ofFn fun i : Fin n ↦ p ⟨i.val, i.isLt.trans (Nat.lt_succ_self n)⟩
      have hlen : l.length = n := List.length_ofFn
      have hload : load (fun i : Fin l.length ↦ l[i])
          (listSchedule (m := m) (fun i : Fin l.length ↦ l[i])) =
          load (Fin.init p) (listSchedule (m := m) (Fin.init p)) := by
        refine load_listSchedule_cast hlen _ _ fun i ↦ ?_
        simp only [l, Fin.getElem_fin, List.getElem_ofFn, Fin.init]
        rfl
      rw [hload]
    | cast j =>
      rw [Fin.snoc_castSucc, ← ih (Fin.init p)]
      unfold SemiOnlineAlg.schedule listScheduleAlg
      dsimp only [Fin.val_castSucc, Fin.init, Fin.castSucc]
      rfl

end ListScheduleSemiOnline

section TwoMachineThreshold

variable [Semiring α] [LinearOrder α]

/-- Single-step load update for machine `0` under the two-machine threshold rule with cap `B`. -/
def threshold2Step (B : α) (l₁ x : α) : α :=
  if l₁ + x ≤ B then l₁ + x else l₁

/-- Load of machine `0` after processing prefix `prev` under threshold cap `B`. -/
def threshold2Load0 (B : α) (prev : List α) : α :=
  prev.foldl (threshold2Step B) 0

/-- Generic two-machine threshold semi-online algorithm with ratio `θ`: assigns job `J_i` to `M₁`
(`0`) if `l₁ + pᵢ ≤ θ * Sum`, and to `M₂` (`1`) otherwise. -/
def threshold2Alg (θ : α) : SemiOnlineAlg 2 α where
  choose := fun totalSum prev cur ↦
    if threshold2Load0 (θ * totalSum) prev + cur ≤ θ * totalSum then 0 else 1

/-- The internal load tracker `threshold2Load0` equals `prefixLoad` on machine `0` at every step
of `threshold2Alg`. -/
theorem threshold2Load0_eq_prefixLoad (θ : α) (p : Fin n → α) (k : ℕ) (hk : k ≤ n) :
    threshold2Load0 (θ * ∑ j, p j)
      (List.ofFn fun i : Fin k ↦ p ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
      prefixLoad p ((threshold2Alg θ).schedule p) k 0 := by
  induction k with
  | zero =>
    simp [threshold2Load0, prefixLoad_zero]
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    have hpref := prefixList_succ p j
    have hstep := prefixLoad_succ p ((threshold2Alg θ).schedule p) j 0
    have hih := ih (Nat.le_of_succ_le hk)
    rw [hpref, threshold2Load0, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change threshold2Step (θ * ∑ i, p i)
        (threshold2Load0 (θ * ∑ i, p i)
          (List.ofFn fun i : Fin j.val ↦ p ⟨i.val, i.isLt.trans j.isLt⟩)) (p j) =
        prefixLoad p ((threshold2Alg θ).schedule p) (j.val + 1) 0
    rw [hstep, hih]
    have hsched : (threshold2Alg θ).schedule p j =
        if prefixLoad p ((threshold2Alg θ).schedule p) k 0 + p j ≤ θ * ∑ i, p i then 0
        else 1 := by
      conv_lhs => unfold SemiOnlineAlg.schedule threshold2Alg
      dsimp only
      exact congrArg (fun x ↦ if x + p j ≤ θ * ∑ i, p i then (0 : Fin 2) else 1) hih
    rw [hsched]
    unfold threshold2Step
    by_cases hcond : prefixLoad p ((threshold2Alg θ).schedule p) k 0 + p j ≤ θ * ∑ i, p i
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      simp [j]
    · rw [ite_eq_right hcond, ite_eq_right hcond]
      simp [j]

/-- Exact step rule of `threshold2Alg` for machine `0` (`M₁`). -/
theorem threshold2Alg_schedule_eq_zero_iff (θ : α) (p : Fin n → α) (j : Fin n) :
    (threshold2Alg θ).schedule p j = 0 ↔
      prefixLoad p ((threshold2Alg θ).schedule p) j 0 + p j ≤ θ * ∑ k, p k := by
  have hsched : (threshold2Alg θ).schedule p j =
      if prefixLoad p ((threshold2Alg θ).schedule p) j 0 + p j ≤ θ * ∑ k, p k then 0 else 1 := by
    conv_lhs => unfold SemiOnlineAlg.schedule threshold2Alg
    dsimp only
    rw [threshold2Load0_eq_prefixLoad θ p j.val j.isLt.le]
  rw [hsched]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Exact step rule of `threshold2Alg` for machine `1` (`M₂`). -/
theorem threshold2Alg_schedule_eq_one_iff (θ : α) (p : Fin n → α) (j : Fin n) :
    (threshold2Alg θ).schedule p j = 1 ↔
      θ * ∑ k, p k < prefixLoad p ((threshold2Alg θ).schedule p) j 0 + p j := by
  have hsched : (threshold2Alg θ).schedule p j =
      if prefixLoad p ((threshold2Alg θ).schedule p) j 0 + p j ≤ θ * ∑ k, p k then 0 else 1 := by
    conv_lhs => unfold SemiOnlineAlg.schedule threshold2Alg
    dsimp only
    rw [threshold2Load0_eq_prefixLoad θ p j.val j.isLt.le]
  rw [hsched]
  split_ifs with h
  · simp [not_lt.mpr h]
  · simp [lt_of_not_ge h]

/-- At every prefix step `k ≤ n`, machine `0`'s load under `threshold2Alg θ` is at most
`θ * ∑ j, p j`. -/
theorem prefixLoad_zero_threshold2Alg_le (θ : α) (p : Fin n → α) (hB : 0 ≤ θ * ∑ k, p k)
    (k : ℕ) (hk : k ≤ n) :
    prefixLoad p ((threshold2Alg θ).schedule p) k 0 ≤ θ * ∑ j, p j := by
  induction k with
  | zero => simpa [prefixLoad_zero] using hB
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    have hstep := prefixLoad_succ p ((threshold2Alg θ).schedule p) j 0
    change prefixLoad p ((threshold2Alg θ).schedule p) (j.val + 1) 0 ≤ _
    rw [hstep]
    split_ifs with h0
    · exact (threshold2Alg_schedule_eq_zero_iff θ p j).mp h0
    · simpa using ih (Nat.le_of_succ_le hk)

/-- Final load of machine `0` under `threshold2Alg θ` is at most `θ * ∑ k, p k`. -/
theorem load_zero_threshold2Alg_le (θ : α) (p : Fin n → α) (hB : 0 ≤ θ * ∑ k, p k) :
    load p ((threshold2Alg θ).schedule p) 0 ≤ θ * ∑ k, p k := by
  rw [← prefixLoad_of_le p _ le_rfl 0]
  exact prefixLoad_zero_threshold2Alg_le θ p hB n le_rfl

end TwoMachineThreshold

section TwoMachineAlgs

variable [Field α] [LinearOrder α]

/-- Algorithm `2DS` (`main.tex:170-187`): assigns `J_i` to `M₁` (`0`) if `l₁ + pᵢ ≤ (1 / 2) * Sum`,
and to `M₂` (`1`) otherwise. -/
def alg2DS : SemiOnlineAlg 2 α :=
  threshold2Alg (1 / 2 : α)

/-- Algorithm `I2DS` (`main.tex:239-256`): assigns `J_i` to `M₁` (`0`) if
`l₁ + pᵢ ≤ (7 / 12) * Sum`, and to `M₂` (`1`) otherwise. -/
def algI2DS : SemiOnlineAlg 2 α :=
  threshold2Alg (7 / 12 : α)

/-- Exact step rule of `alg2DS` for machine `0` (`M₁`). -/
theorem alg2DS_schedule_eq_zero_iff (p : Fin n → α) (j : Fin n) :
    alg2DS.schedule p j = 0 ↔
      prefixLoad p (alg2DS.schedule p) j 0 + p j ≤ (1 / 2 : α) * ∑ k, p k :=
  threshold2Alg_schedule_eq_zero_iff (1 / 2 : α) p j

/-- Exact step rule of `alg2DS` for machine `1` (`M₂`). -/
theorem alg2DS_schedule_eq_one_iff (p : Fin n → α) (j : Fin n) :
    alg2DS.schedule p j = 1 ↔
      (1 / 2 : α) * ∑ k, p k < prefixLoad p (alg2DS.schedule p) j 0 + p j :=
  threshold2Alg_schedule_eq_one_iff (1 / 2 : α) p j

/-- Exact step rule of `algI2DS` for machine `0` (`M₁`). -/
theorem algI2DS_schedule_eq_zero_iff (p : Fin n → α) (j : Fin n) :
    algI2DS.schedule p j = 0 ↔
      prefixLoad p (algI2DS.schedule p) j 0 + p j ≤ (7 / 12 : α) * ∑ k, p k :=
  threshold2Alg_schedule_eq_zero_iff (7 / 12 : α) p j

/-- Exact step rule of `algI2DS` for machine `1` (`M₂`). -/
theorem algI2DS_schedule_eq_one_iff (p : Fin n → α) (j : Fin n) :
    algI2DS.schedule p j = 1 ↔
      (7 / 12 : α) * ∑ k, p k < prefixLoad p (algI2DS.schedule p) j 0 + p j :=
  threshold2Alg_schedule_eq_one_iff (7 / 12 : α) p j

/-- Machine `0` load under `alg2DS` is at most `(1 / 2) * ∑ k, p k`. -/
theorem load_zero_alg2DS_le [IsStrictOrderedRing α] (p : Fin n → α) (hp : ∀ j, 0 ≤ p j) :
    load p (alg2DS.schedule p) 0 ≤ (1 / 2 : α) * ∑ k, p k :=
  load_zero_threshold2Alg_le (1 / 2 : α) p
    (mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ hp j))

/-- Machine `0` load under `algI2DS` is at most `(7 / 12) * ∑ k, p k`. -/
theorem load_zero_algI2DS_le [IsStrictOrderedRing α] (p : Fin n → α) (hp : ∀ j, 0 ≤ p j) :
    load p (algI2DS.schedule p) 0 ≤ (7 / 12 : α) * ∑ k, p k :=
  load_zero_threshold2Alg_le (7 / 12 : α) p
    (mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ hp j))

end TwoMachineAlgs

section ThreeMachineAlgs

variable [Field α] [LinearOrder α]

/-- Tie-breaking-agnostic specification of Algorithm `3DS` (`main.tex:302-320`):
each job `j` goes to `M₁` (`0`) if `l₁ + p j ≤ (1 / 3) * Sum`, and otherwise to whichever of
`M₂` (`1`) or `M₃` (`2`) currently has the smaller load (with arbitrary tie-breaking when
`l₂ = l₃`). -/
def Is3DSSchedule (p : Fin n → α) (σ : Fin n → Fin 3) : Prop :=
  ∀ j : Fin n,
    if prefixLoad p σ j 0 + p j ≤ (1 / 3 : α) * ∑ k, p k then
      σ j = 0
    else
      (σ j = 1 ∨ σ j = 2) ∧
        ∀ i : Fin 3, i ≠ 0 → prefixLoad p σ j (σ j) ≤ prefixLoad p σ j i

/-- Unfolding characterization of `Is3DSSchedule`. -/
theorem is3DSSchedule_iff (p : Fin n → α) (σ : Fin n → Fin 3) :
    Is3DSSchedule p σ ↔
      ∀ j : Fin n,
        if prefixLoad p σ j 0 + p j ≤ (1 / 3 : α) * ∑ k, p k then
          σ j = 0
        else
          (σ j = 1 ∨ σ j = 2) ∧
            ∀ i : Fin 3, i ≠ 0 → prefixLoad p σ j (σ j) ≤ prefixLoad p σ j i :=
  Iff.rfl

/-- Load of machine `0` never exceeds `(1 / 3) * ∑ k, p k` in any `3DS` schedule. -/
theorem Is3DSSchedule.prefixLoad_zero_le [IsStrictOrderedRing α] {p : Fin n → α}
    {σ : Fin n → Fin 3} (hσ : Is3DSSchedule p σ) (hp : ∀ j, 0 ≤ p j) (k : ℕ) (hk : k ≤ n) :
    prefixLoad p σ k 0 ≤ (1 / 3 : α) * ∑ j, p j := by
  induction k with
  | zero =>
    rw [prefixLoad_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ hp j)
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    have hstep := prefixLoad_succ p σ j 0
    change prefixLoad p σ (j.val + 1) 0 ≤ _
    rw [hstep]
    have hj := hσ j
    split_ifs at hj with hle
    · rw [ite_eq_left hj]
      exact hle
    · have hne : σ j ≠ 0 := by
        rcases hj.1 with h1 | h2
        · rw [h1]; decide
        · rw [h2]; decide
      rw [ite_eq_right hne, add_zero]
      exact ih (Nat.le_of_succ_le hk)

/-- Final load of machine `0` is at most `(1 / 3) * ∑ k, p k` in any `3DS` schedule. -/
theorem Is3DSSchedule.load_zero_le [IsStrictOrderedRing α] {p : Fin n → α}
    {σ : Fin n → Fin 3} (hσ : Is3DSSchedule p σ) (hp : ∀ j, 0 ≤ p j) :
    load p σ 0 ≤ (1 / 3 : α) * ∑ j, p j := by
  rw [← prefixLoad_of_le p σ le_rfl 0]
  exact hσ.prefixLoad_zero_le hp n le_rfl

/-- Single-step load state `(l₁, l₂, l₃)` update for `alg3DS` (breaking `l₂ = l₃` ties in favor
of `M₂` = `1`). -/
def step3DS (B : α) (st : α × α × α) (x : α) : α × α × α :=
  let (l₁, l₂, l₃) := st
  if l₁ + x ≤ B then (l₁ + x, l₂, l₃)
  else if l₂ ≤ l₃ then (l₁, l₂ + x, l₃)
  else (l₁, l₂, l₃ + x)

/-- Machine loads `(l₁, l₂, l₃)` after scanning `prev` under `alg3DS` with cap `B`. -/
def loads3DS (B : α) (prev : List α) : α × α × α :=
  prev.foldl (step3DS B) (0, 0, 0)

/-- Computable deterministic implementation of Algorithm `3DS` (`main.tex:302-320`), breaking ties
`l₂ = l₃` in favor of `M₂` (`1`). -/
def alg3DS : SemiOnlineAlg 3 α where
  choose := fun totalSum prev cur ↦
    let B := (1 / 3 : α) * totalSum
    let (l₁, l₂, l₃) := loads3DS B prev
    if l₁ + cur ≤ B then 0
    else if l₂ ≤ l₃ then 1
    else 2

/-- Internal load tracker `loads3DS` matches `prefixLoad` on all three machines at every step. -/
theorem loads3DS_eq_prefixLoad (p : Fin n → α) (k : ℕ) (hk : k ≤ n) :
    loads3DS ((1 / 3 : α) * ∑ j, p j)
      (List.ofFn fun i : Fin k ↦ p ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
      (prefixLoad p (alg3DS.schedule p) k 0,
       prefixLoad p (alg3DS.schedule p) k 1,
       prefixLoad p (alg3DS.schedule p) k 2) := by
  induction k with
  | zero =>
    simp [loads3DS, prefixLoad_zero]
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    have hpref := prefixList_succ p j
    have h0 := prefixLoad_succ p (alg3DS.schedule p) j 0
    have h1 := prefixLoad_succ p (alg3DS.schedule p) j 1
    have h2 := prefixLoad_succ p (alg3DS.schedule p) j 2
    have hih := ih (Nat.le_of_succ_le hk)
    rw [hpref, loads3DS, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change step3DS ((1 / 3 : α) * ∑ i, p i)
        (loads3DS ((1 / 3 : α) * ∑ i, p i)
          (List.ofFn fun i : Fin j.val ↦ p ⟨i.val, i.isLt.trans j.isLt⟩)) (p j) =
        (prefixLoad p (alg3DS.schedule p) (j.val + 1) 0,
         prefixLoad p (alg3DS.schedule p) (j.val + 1) 1,
         prefixLoad p (alg3DS.schedule p) (j.val + 1) 2)
    rw [h0, h1, h2, hih]
    have hsched : alg3DS.schedule p j =
        if prefixLoad p (alg3DS.schedule p) k 0 + p j ≤ (1 / 3 : α) * ∑ i, p i then 0
        else if prefixLoad p (alg3DS.schedule p) k 1 ≤
          prefixLoad p (alg3DS.schedule p) k 2 then 1
        else 2 := by
      conv_lhs => unfold SemiOnlineAlg.schedule alg3DS
      dsimp only
      rw [hih]
    rw [hsched]
    unfold step3DS
    dsimp only [j]
    by_cases hcond1 : prefixLoad p (alg3DS.schedule p) k 0 + p j ≤ (1 / 3 : α) * ∑ i, p i
    · rw [ite_eq_left hcond1, ite_eq_left hcond1]
      simp
    · rw [ite_eq_right hcond1, ite_eq_right hcond1]
      by_cases hcond2 : prefixLoad p (alg3DS.schedule p) k 1 ≤ prefixLoad p (alg3DS.schedule p) k 2
      · rw [ite_eq_left hcond2, ite_eq_left hcond2]
        simp
      · rw [ite_eq_right hcond2, ite_eq_right hcond2]
        simp

/-- `alg3DS` satisfies the tie-breaking-agnostic `Is3DSSchedule` specification on every instance. -/
theorem is3DSSchedule_alg3DS (p : Fin n → α) :
    Is3DSSchedule p (alg3DS.schedule p) := by
  intro j
  have hsched : alg3DS.schedule p j =
      if prefixLoad p (alg3DS.schedule p) j 0 + p j ≤ (1 / 3 : α) * ∑ k, p k then 0
      else if prefixLoad p (alg3DS.schedule p) j 1 ≤ prefixLoad p (alg3DS.schedule p) j 2 then 1
      else 2 := by
    conv_lhs => unfold SemiOnlineAlg.schedule alg3DS
    dsimp only
    rw [loads3DS_eq_prefixLoad p j.val j.isLt.le]
  rw [hsched]
  split_ifs with h1 h2
  · rfl
  · refine ⟨Or.inl rfl, fun i hi ↦ ?_⟩
    fin_cases i
    · exact absurd rfl hi
    · exact le_rfl
    · exact h2
  · refine ⟨Or.inr rfl, fun i hi ↦ ?_⟩
    fin_cases i
    · exact absurd rfl hi
    · exact le_of_not_ge h2
    · exact le_rfl

/-- Single-step load state update for literal Algorithm `I3DS` (`main.tex:354-377`, line 364:
`ELSE IF l₁ + pᵢ ≤ (10 / 27) * Sum`). -/
def stepI3DS (B₁ B₂ : α) (st : α × α × α) (x : α) : α × α × α :=
  let (l₁, l₂, l₃) := st
  if l₁ + x ≤ B₁ then (l₁ + x, l₂, l₃)
  else if l₁ + x ≤ B₂ then (l₁, l₂ + x, l₃)
  else (l₁, l₂, l₃ + x)

/-- Machine loads `(l₁, l₂, l₃)` after scanning `prev` under literal `I3DS`. -/
def loadsI3DS (B₁ B₂ : α) (prev : List α) : α × α × α :=
  prev.foldl (stepI3DS B₁ B₂) (0, 0, 0)

/-- Literal Algorithm `I3DS` (`main.tex:354-377`): assigns `J_i` to `M₁` if
`l₁ + pᵢ ≤ (1 / 3) * Sum`, else to `M₂` if `l₁ + pᵢ ≤ (10 / 27) * Sum` (`main.tex:364`),
else to `M₃`. -/
def algI3DS : SemiOnlineAlg 3 α where
  choose := fun totalSum prev cur ↦
    let B₁ := (1 / 3 : α) * totalSum
    let B₂ := (10 / 27 : α) * totalSum
    let (l₁, _, _) := loadsI3DS B₁ B₂ prev
    if l₁ + cur ≤ B₁ then 0
    else if l₁ + cur ≤ B₂ then 1
    else 2

/-- Single-step load state update for proof-implied `I3DS` (`main.tex:389`:
`ELSE IF l₂ + pᵢ ≤ (10 / 27) * Sum`). -/
def stepI3DSIntended (B₁ B₂ : α) (st : α × α × α) (x : α) : α × α × α :=
  let (l₁, l₂, l₃) := st
  if l₁ + x ≤ B₁ then (l₁ + x, l₂, l₃)
  else if l₂ + x ≤ B₂ then (l₁, l₂ + x, l₃)
  else (l₁, l₂, l₃ + x)

/-- Machine loads `(l₁, l₂, l₃)` after scanning `prev` under proof-implied `I3DS`. -/
def loadsI3DSIntended (B₁ B₂ : α) (prev : List α) : α × α × α :=
  prev.foldl (stepI3DSIntended B₁ B₂) (0, 0, 0)

/-- Proof-implied variant of Algorithm `I3DS` (`main.tex:389`), testing `l₂ + pᵢ ≤ (10 / 27) * Sum`
in the `ELSE IF` branch instead of the literal `l₁ + pᵢ ≤ (10 / 27) * Sum` on `main.tex:364`. -/
def algI3DSIntended : SemiOnlineAlg 3 α where
  choose := fun totalSum prev cur ↦
    let B₁ := (1 / 3 : α) * totalSum
    let B₂ := (10 / 27 : α) * totalSum
    let (l₁, l₂, _) := loadsI3DSIntended B₁ B₂ prev
    if l₁ + cur ≤ B₁ then 0
    else if l₂ + cur ≤ B₂ then 1
    else 2

/-- Internal load tracker `loadsI3DS` agrees with `prefixLoad` on all three machines. -/
theorem loadsI3DS_eq_prefixLoad (p : Fin n → α) (k : ℕ) (hk : k ≤ n) :
    loadsI3DS ((1 / 3 : α) * ∑ j, p j) ((10 / 27 : α) * ∑ j, p j)
      (List.ofFn fun i : Fin k ↦ p ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
      (prefixLoad p (algI3DS.schedule p) k 0,
       prefixLoad p (algI3DS.schedule p) k 1,
       prefixLoad p (algI3DS.schedule p) k 2) := by
  induction k with
  | zero =>
    simp [loadsI3DS, prefixLoad_zero]
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    have hpref := prefixList_succ p j
    have h0 := prefixLoad_succ p (algI3DS.schedule p) j 0
    have h1 := prefixLoad_succ p (algI3DS.schedule p) j 1
    have h2 := prefixLoad_succ p (algI3DS.schedule p) j 2
    have hih := ih (Nat.le_of_succ_le hk)
    rw [hpref, loadsI3DS, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change stepI3DS ((1 / 3 : α) * ∑ i, p i) ((10 / 27 : α) * ∑ i, p i)
        (loadsI3DS ((1 / 3 : α) * ∑ i, p i) ((10 / 27 : α) * ∑ i, p i)
          (List.ofFn fun i : Fin j.val ↦ p ⟨i.val, i.isLt.trans j.isLt⟩)) (p j) =
        (prefixLoad p (algI3DS.schedule p) (j.val + 1) 0,
         prefixLoad p (algI3DS.schedule p) (j.val + 1) 1,
         prefixLoad p (algI3DS.schedule p) (j.val + 1) 2)
    rw [h0, h1, h2, hih]
    have hsched : algI3DS.schedule p j =
        if prefixLoad p (algI3DS.schedule p) k 0 + p j ≤ (1 / 3 : α) * ∑ i, p i then 0
        else if prefixLoad p (algI3DS.schedule p) k 0 + p j ≤ (10 / 27 : α) * ∑ i, p i then 1
        else 2 := by
      conv_lhs => unfold SemiOnlineAlg.schedule algI3DS
      dsimp only
      rw [hih]
    rw [hsched]
    unfold stepI3DS
    dsimp only [j]
    by_cases hcond1 : prefixLoad p (algI3DS.schedule p) k 0 + p j ≤ (1 / 3 : α) * ∑ i, p i
    · rw [ite_eq_left hcond1, ite_eq_left hcond1]
      simp
    · rw [ite_eq_right hcond1, ite_eq_right hcond1]
      by_cases hcond2 : prefixLoad p (algI3DS.schedule p) k 0 + p j ≤ (10 / 27 : α) * ∑ i, p i
      · rw [ite_eq_left hcond2, ite_eq_left hcond2]
        simp
      · rw [ite_eq_right hcond2, ite_eq_right hcond2]
        simp

/-- Internal load tracker `loadsI3DSIntended` agrees with `prefixLoad` on all three machines. -/
theorem loadsI3DSIntended_eq_prefixLoad (p : Fin n → α) (k : ℕ) (hk : k ≤ n) :
    loadsI3DSIntended ((1 / 3 : α) * ∑ j, p j) ((10 / 27 : α) * ∑ j, p j)
      (List.ofFn fun i : Fin k ↦ p ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) =
      (prefixLoad p (algI3DSIntended.schedule p) k 0,
       prefixLoad p (algI3DSIntended.schedule p) k 1,
       prefixLoad p (algI3DSIntended.schedule p) k 2) := by
  induction k with
  | zero =>
    simp [loadsI3DSIntended, prefixLoad_zero]
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    have hpref := prefixList_succ p j
    have h0 := prefixLoad_succ p (algI3DSIntended.schedule p) j 0
    have h1 := prefixLoad_succ p (algI3DSIntended.schedule p) j 1
    have h2 := prefixLoad_succ p (algI3DSIntended.schedule p) j 2
    have hih := ih (Nat.le_of_succ_le hk)
    rw [hpref, loadsI3DSIntended, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change stepI3DSIntended ((1 / 3 : α) * ∑ i, p i) ((10 / 27 : α) * ∑ i, p i)
        (loadsI3DSIntended ((1 / 3 : α) * ∑ i, p i) ((10 / 27 : α) * ∑ i, p i)
          (List.ofFn fun i : Fin j.val ↦ p ⟨i.val, i.isLt.trans j.isLt⟩)) (p j) =
        (prefixLoad p (algI3DSIntended.schedule p) (j.val + 1) 0,
         prefixLoad p (algI3DSIntended.schedule p) (j.val + 1) 1,
         prefixLoad p (algI3DSIntended.schedule p) (j.val + 1) 2)
    rw [h0, h1, h2, hih]
    have hsched : algI3DSIntended.schedule p j =
        if prefixLoad p (algI3DSIntended.schedule p) k 0 + p j ≤ (1 / 3 : α) * ∑ i, p i then 0
        else if prefixLoad p (algI3DSIntended.schedule p) k 1 + p j ≤
          (10 / 27 : α) * ∑ i, p i then 1
        else 2 := by
      conv_lhs => unfold SemiOnlineAlg.schedule algI3DSIntended
      dsimp only
      rw [hih]
    rw [hsched]
    unfold stepI3DSIntended
    dsimp only [j]
    by_cases hcond1 :
        prefixLoad p (algI3DSIntended.schedule p) k 0 + p j ≤ (1 / 3 : α) * ∑ i, p i
    · rw [ite_eq_left hcond1, ite_eq_left hcond1]
      simp
    · rw [ite_eq_right hcond1, ite_eq_right hcond1]
      by_cases hcond2 :
          prefixLoad p (algI3DSIntended.schedule p) k 1 + p j ≤ (10 / 27 : α) * ∑ i, p i
      · rw [ite_eq_left hcond2, ite_eq_left hcond2]
        simp
      · rw [ite_eq_right hcond2, ite_eq_right hcond2]
        simp

/-- Exact step rule of literal `algI3DS`. -/
theorem algI3DS_schedule_eq (p : Fin n → α) (j : Fin n) :
    algI3DS.schedule p j =
      if prefixLoad p (algI3DS.schedule p) j 0 + p j ≤ (1 / 3 : α) * ∑ k, p k then 0
      else if prefixLoad p (algI3DS.schedule p) j 0 + p j ≤ (10 / 27 : α) * ∑ k, p k then 1
      else 2 := by
  conv_lhs => unfold SemiOnlineAlg.schedule algI3DS
  dsimp only
  rw [loadsI3DS_eq_prefixLoad p j.val j.isLt.le]

/-- Exact step rule of proof-implied `algI3DSIntended`. -/
theorem algI3DSIntended_schedule_eq (p : Fin n → α) (j : Fin n) :
    algI3DSIntended.schedule p j =
      if prefixLoad p (algI3DSIntended.schedule p) j 0 + p j ≤ (1 / 3 : α) * ∑ k, p k then 0
      else if prefixLoad p (algI3DSIntended.schedule p) j 1 + p j ≤ (10 / 27 : α) * ∑ k, p k then 1
      else 2 := by
  conv_lhs => unfold SemiOnlineAlg.schedule algI3DSIntended
  dsimp only
  rw [loadsI3DSIntended_eq_prefixLoad p j.val j.isLt.le]

end ThreeMachineAlgs

end Papers.arxiv_2106_04629
