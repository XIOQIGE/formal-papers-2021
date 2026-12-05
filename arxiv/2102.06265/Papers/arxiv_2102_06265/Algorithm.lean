module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Malencia, Vijay Kumar, George
   Pappas, Amanda Prorok, "Fair Robust Assignment using Redundancy", arXiv:2102.06265v1,
   https://arxiv.org/abs/2102.06265v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Greedy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2102_06265.Problem
import CslibFrontier.Foundations.Data.List.EraseDups
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1 (FSRA), Greedy Redundant Assignment, and Wolsey Cover Bounds

Formalization of Algorithm 1 (`\label{a1}`, `main.tex:302-323`), the Greedy Redundant Assignment
(GRA) sub-problem solver (`main.tex:274`), the exact binary-search iteration and function-evaluation
counts (`main.tex:286, 298`), the SATURATE binary-search meta-theorem, and Wolsey's unconstrained
supermodular-cover bound (`main.tex:291-296`) for *Fair Robust Assignment using Redundancy*
(`arXiv:2102.06265`).

## Main definitions

* `Papers.«arxiv-2102.06265».IsGreedyCoverRun`: tie-breaking-independent characterization of a
  greedy cover execution minimizing `g` over a ground set `U` subject to a feasibility predicate
  `P` until reaching threshold `ξ` or exhausting feasible candidates.
* `Papers.«arxiv-2102.06265».greedyCover` and `gra`: concrete greedy cover algorithm built on
  `Cslib.Algorithms.Lean.Submodular.scanCandidates` and its instantiation for GRA under
  `RespectsAgentCap O`.
* `Papers.«arxiv-2102.06265».fsraWhile`, `fsraWhileIters`, `fsraFuel`, and `fsraAlgorithm`:
  Algorithm 1 (`\label{a1}`, `main.tex:302-323`).

## Main results

* `greedyCover_isGreedyCoverRun`: the concrete `greedyCover` produces a valid `IsGreedyCoverRun`.
* `fsraAlgorithm_card_le` and `fsraAlgorithm_total_card_le`: unconditional size guarantees
  `|A_f| ≤ α (N_d - M)` and `|A_f ∪ O| ≤ α N_d` (`main.tex:276, 284`).
* `fsraWhileIters_eq_log_add_one` and `fsraAlgorithm_evals_le`: exact half-interval iteration
  count `⌊log₂(M max_j J_j(∅))⌋ + 1 ≤ 1 + log₂(M max_j J_j(∅))` and evaluation count bound
  (`main.tex:286, 298`).
* `fsraAlgorithm_sound_of_oracle`: SATURATE binary-search soundness theorem for integer-valued
  costs given any `α`-bicriteria sub-problem solver.
* `wolsey_greedyCoverRun_real` and `wolsey_greedyCoverRun_int`: Wolsey's unconstrained
  supermodular-cover bounds (real-valued penultimate-step form and `M`-scaled integer form).
-/

public section

namespace Papers.arxiv_2102_06265

open Cslib.Algorithms.Lean.Submodular (scanCandidates scanCandidates_fst_mem scanCandidates_snd_eq
  le_scanCandidates_snd forall_le_scanCandidates_snd)

/-! ## Tie-breaking-independent and concrete greedy cover (GRA) -/

section GreedyCover

variable {E : Type*} [DecidableEq E]

/-- A tie-breaking-independent execution of greedy supermodular cover on ground set `U` under
hereditary feasibility predicate `P`, minimizing `g : Finset E → ℝ` until `g (S k) ≤ ξ` or no
feasible candidate remains (`main.tex:274, 291`). -/
structure IsGreedyCoverRun (U : Finset E) (P : Finset E → Prop) (g : Finset E → ℝ) (ξ : ℝ)
    (S : ℕ → Finset E) (k : ℕ) : Prop where
  /-- Starts from the empty assignment. -/
  init : S 0 = ∅
  /-- Each step `t < k` occurs while `g (S t) > ξ` and inserts a feasible element `e ∈ U \ S t`
  minimizing `g (insert e (S t))` (maximizing marginal decrease). -/
  step : ∀ t < k,
    ξ < g (S t) ∧
    ∃ e ∈ U, e ∉ S t ∧ P (insert e (S t)) ∧ S (t + 1) = insert e (S t) ∧
      ∀ x ∈ U, x ∉ S t → P (insert x (S t)) → g (insert e (S t)) ≤ g (insert x (S t))
  /-- Stops at step `k` either upon reaching `g (S k) ≤ ξ` or when no feasible element remains. -/
  stop : g (S k) ≤ ξ ∨ ∀ x ∈ U, x ∉ S k → ¬ P (insert x (S k))

/-- Every prefix `S t` (`t ≤ k`) of a greedy cover run is a subset of `U`. -/
theorem IsGreedyCoverRun.subset_ground {U : Finset E} {P : Finset E → Prop} {g : Finset E → ℝ}
    {ξ : ℝ} {S : ℕ → Finset E} {k : ℕ} (hrun : IsGreedyCoverRun U P g ξ S k) :
    ∀ t ≤ k, S t ⊆ U := by
  intro t ht
  induction t with
  | zero =>
    rw [hrun.init]
    exact Finset.empty_subset U
  | succ t ih =>
    obtain ⟨-, e, heU, -, -, hSt, -⟩ := hrun.step t (Nat.lt_of_succ_le ht)
    rw [hSt]
    exact Finset.insert_subset heU (ih (Nat.le_of_succ_le ht))

/-- Every prefix `S t` (`t ≤ k`) of a greedy cover run has cardinality exactly `t`. -/
theorem IsGreedyCoverRun.card_eq {U : Finset E} {P : Finset E → Prop} {g : Finset E → ℝ}
    {ξ : ℝ} {S : ℕ → Finset E} {k : ℕ} (hrun : IsGreedyCoverRun U P g ξ S k) :
    ∀ t ≤ k, (S t).card = t := by
  intro t ht
  induction t with
  | zero =>
    rw [hrun.init, Finset.card_empty]
  | succ t ih =>
    obtain ⟨-, e, -, heS, -, hSt, -⟩ := hrun.step t (Nat.lt_of_succ_le ht)
    rw [hSt, Finset.card_insert_of_notMem heS, ih (Nat.le_of_succ_le ht)]

/-- Every prefix `S t` (`t ≤ k`) of a greedy cover run satisfies `P` whenever `P ∅` holds. -/
theorem IsGreedyCoverRun.feas {U : Finset E} {P : Finset E → Prop} {g : Finset E → ℝ}
    {ξ : ℝ} {S : ℕ → Finset E} {k : ℕ} (hrun : IsGreedyCoverRun U P g ξ S k) (hP0 : P ∅) :
    ∀ t ≤ k, P (S t) := by
  intro t ht
  cases t with
  | zero =>
    rw [hrun.init]
    exact hP0
  | succ t =>
    obtain ⟨-, e, -, -, hPe, hSt, -⟩ := hrun.step t (Nat.lt_of_succ_le ht)
    rw [hSt]
    exact hPe

/-- The prefix chain of a greedy cover run is monotone (`a ≤ b ≤ k → S a ⊆ S b`). -/
theorem IsGreedyCoverRun.mono {U : Finset E} {P : Finset E → Prop} {g : Finset E → ℝ}
    {ξ : ℝ} {S : ℕ → Finset E} {k : ℕ} (hrun : IsGreedyCoverRun U P g ξ S k)
    {a b : ℕ} (hab : a ≤ b) (hbk : b ≤ k) : S a ⊆ S b := by
  induction b with
  | zero =>
    have ha0 : a = 0 := Nat.le_zero.mp hab
    subst ha0
    exact Finset.Subset.refl _
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with heq | hlt
    · rw [heq]
    · obtain ⟨-, e, -, -, -, hSb, -⟩ := hrun.step b (Nat.lt_of_succ_le hbk)
      rw [hSb]
      exact (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hbk)).trans (Finset.subset_insert e _)

/-- One concrete greedy cover step over deduplicated ground list `u`, using
`Cslib.Algorithms.Lean.Submodular.scanCandidates` on `-g` to select the feasible element
minimizing `g (insert c A)` (maximizing marginal decrease). -/
noncomputable def greedyCoverStep (g : Finset E → ℝ) (feas : Finset E → Bool) (ξ : ℝ)
    (u : List E) (A : Finset E) : Option (Finset E) :=
  if g A ≤ ξ then
    none
  else
    match (u.filter (· ∉ A)).filter (fun c ↦ feas (insert c A)) with
    | [] => none
    | c₀ :: cs =>
      some (insert (scanCandidates (fun S ↦ -g S) A c₀ (-g (insert c₀ A)) cs).1 A)

/-- Concrete greedy cover loop with explicit fuel `n`, stopping on `none`. -/
noncomputable def greedyCoverLoop (g : Finset E → ℝ) (feas : Finset E → Bool) (ξ : ℝ)
    (u : List E) : ℕ → Finset E → Finset E
  | 0, A => A
  | n + 1, A =>
    match greedyCoverStep g feas ξ u A with
    | none => A
    | some A' => greedyCoverLoop g feas ξ u n A'

/-- Concrete greedy cover chain `S_0 = ∅ ⊆ S_1 ⊆ ⋯`, stabilizing once `greedyCoverStep` returns
`none`. -/
noncomputable def greedyCoverChain (g : Finset E → ℝ) (feas : Finset E → Bool) (ξ : ℝ)
    (u : List E) : ℕ → Finset E
  | 0 => ∅
  | t + 1 =>
    (greedyCoverStep g feas ξ u (greedyCoverChain g feas ξ u t)).getD
      (greedyCoverChain g feas ξ u t)

/-- Concrete greedy cover algorithm running for at most `u.eraseDups.length` steps starting from
`∅`. -/
noncomputable def greedyCover (g : Finset E → ℝ) (feas : Finset E → Bool) (ξ : ℝ)
    (u : List E) : Finset E :=
  greedyCoverLoop g feas ξ u.eraseDups u.eraseDups.length ∅

private theorem greedyCoverStep_eq_some_spec {g : Finset E → ℝ} {feas : Finset E → Bool}
    {ξ : ℝ} {u : List E} {A A' : Finset E}
    (h : greedyCoverStep g feas ξ u A = some A') :
    ξ < g A ∧
    ∃ e ∈ u.toFinset, e ∉ A ∧ feas (insert e A) = true ∧ A' = insert e A ∧
      ∀ x ∈ u.toFinset, x ∉ A → feas (insert x A) = true → g (insert e A) ≤ g (insert x A) := by
  unfold greedyCoverStep at h
  by_cases hle : g A ≤ ξ
  · simp only [hle, ↓reduceIte, reduceCtorEq] at h
  · simp only [hle, ↓reduceIte] at h
    push Not at hle
    rcases hc : (u.filter (· ∉ A)).filter (fun c ↦ feas (insert c A)) with _ | ⟨c₀, cs⟩
    · simp only [hc, reduceCtorEq] at h
    · simp only [hc, Option.some.injEq] at h
      subst h
      set p := scanCandidates (fun S ↦ -g S) A c₀ (-g (insert c₀ A)) cs
      have hp_mem : p.1 ∈ c₀ :: cs := scanCandidates_fst_mem _ A c₀ _ cs
      rw [← hc, List.mem_filter, List.mem_filter] at hp_mem
      refine ⟨hle, p.1, List.mem_toFinset.mpr hp_mem.1.1, of_decide_eq_true hp_mem.1.2,
        hp_mem.2, rfl, fun x hx hxA hxf ↦ ?_⟩
      have hx_cand : x ∈ c₀ :: cs := by
        rw [← hc, List.mem_filter, List.mem_filter]
        exact ⟨⟨List.mem_toFinset.mp hx, decide_eq_true hxA⟩, hxf⟩
      have hsnd : p.2 = -g (insert p.1 A) := scanCandidates_snd_eq _ A rfl cs
      have hneg : -g (insert x A) ≤ -g (insert p.1 A) := by
        rw [← hsnd]
        rcases List.mem_cons.mp hx_cand with rfl | hx_cs
        · exact le_scanCandidates_snd (fun S ↦ -g S) A x (-g (insert x A)) cs
        · exact forall_le_scanCandidates_snd (fun S ↦ -g S) A c₀ (-g (insert c₀ A)) cs x hx_cs
      exact neg_le_neg_iff.mp hneg

private theorem greedyCoverStep_eq_none_spec {g : Finset E → ℝ} {feas : Finset E → Bool}
    {ξ : ℝ} {u : List E} {A : Finset E}
    (h : greedyCoverStep g feas ξ u A = none) :
    g A ≤ ξ ∨ ∀ x ∈ u.toFinset, x ∉ A → feas (insert x A) ≠ true := by
  unfold greedyCoverStep at h
  split_ifs at h with hle
  · exact Or.inl hle
  · right
    rcases hc : (u.filter (· ∉ A)).filter (fun c ↦ feas (insert c A)) with _ | ⟨c₀, cs⟩
    · intro x hx hxA hxf
      have hmem : x ∈ (u.filter (· ∉ A)).filter (fun c ↦ feas (insert c A)) := by
        rw [List.mem_filter, List.mem_filter]
        exact ⟨⟨List.mem_toFinset.mp hx, decide_eq_true hxA⟩, hxf⟩
      rw [hc] at hmem
      cases hmem
    · simp only [hc, reduceCtorEq] at h

private theorem greedyCoverChain_add_of_none {g : Finset E → ℝ} {feas : Finset E → Bool}
    {ξ : ℝ} {u : List E} {t : ℕ}
    (h : greedyCoverStep g feas ξ u (greedyCoverChain g feas ξ u t) = none) (m : ℕ) :
    greedyCoverChain g feas ξ u (t + m) = greedyCoverChain g feas ξ u t := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, greedyCoverChain, ih, h, Option.getD_none]

private theorem greedyCoverLoop_chain (g : Finset E → ℝ) (feas : Finset E → Bool) (ξ : ℝ)
    (u : List E) (n t : ℕ) :
    greedyCoverLoop g feas ξ u n (greedyCoverChain g feas ξ u t) =
      greedyCoverChain g feas ξ u (t + n) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [greedyCoverLoop]
    rcases h : greedyCoverStep g feas ξ u (greedyCoverChain g feas ξ u t) with _ | A'
    · exact (greedyCoverChain_add_of_none h (n + 1)).symm
    · have hA' : A' = greedyCoverChain g feas ξ u (t + 1) := by
        rw [greedyCoverChain, h, Option.getD_some]
      dsimp only
      rw [hA', ih (t + 1), Nat.add_right_comm, Nat.add_assoc]

private theorem greedyCoverChain_subset_toFinset (g : Finset E → ℝ) (feas : Finset E → Bool)
    (ξ : ℝ) (u : List E) (t : ℕ) :
    greedyCoverChain g feas ξ u t ⊆ u.toFinset := by
  induction t with
  | zero => exact Finset.empty_subset _
  | succ t ih =>
    rw [greedyCoverChain]
    rcases h : greedyCoverStep g feas ξ u (greedyCoverChain g feas ξ u t) with _ | A'
    · exact ih
    · obtain ⟨-, e, heu, -, -, rfl, -⟩ := greedyCoverStep_eq_some_spec h
      rw [Option.getD_some]
      exact Finset.insert_subset heu ih

private theorem greedyCoverChain_card_or_none (g : Finset E → ℝ) (feas : Finset E → Bool)
    (ξ : ℝ) (u : List E) (t : ℕ) :
    (greedyCoverChain g feas ξ u t).card = t ∨
      greedyCoverStep g feas ξ u (greedyCoverChain g feas ξ u t) = none := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rcases h : greedyCoverStep g feas ξ u (greedyCoverChain g feas ξ u t) with _ | A'
    · rw [greedyCoverChain, h, Option.getD_none]
      exact Or.inr h
    · refine ih.elim (fun hcard ↦ Or.inl ?_) fun hnone ↦ absurd (h.symm.trans hnone) (by simp)
      obtain ⟨-, e, -, heS, -, rfl, -⟩ := greedyCoverStep_eq_some_spec h
      rw [greedyCoverChain, h, Option.getD_some, Finset.card_insert_of_notMem heS, hcard]

private theorem greedyCoverStep_chain_length_eq_none (g : Finset E → ℝ) (feas : Finset E → Bool)
    (ξ : ℝ) (u : List E) :
    greedyCoverStep g feas ξ u (greedyCoverChain g feas ξ u u.toFinset.card) = none := by
  refine (greedyCoverChain_card_or_none g feas ξ u u.toFinset.card).elim (fun hcard ↦ ?_) id
  have hall : greedyCoverChain g feas ξ u u.toFinset.card = u.toFinset :=
    Finset.eq_of_subset_of_card_le (greedyCoverChain_subset_toFinset g feas ξ u _) hcard.ge
  unfold greedyCoverStep
  split_ifs with hle
  · rfl
  · have hnil : (u.filter (· ∉ greedyCoverChain g feas ξ u u.toFinset.card)).filter
        (fun c ↦ feas (insert c (greedyCoverChain g feas ξ u u.toFinset.card))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro c hc
      rw [List.mem_filter] at hc
      have hmem : c ∈ greedyCoverChain g feas ξ u u.toFinset.card :=
        hall.symm ▸ List.mem_toFinset.mpr hc.1
      exact absurd hmem (of_decide_eq_true hc.2)
    rw [hnil]

/-- The concrete `greedyCover` output is realized by a tie-breaking-independent `IsGreedyCoverRun`
of some length `k ≤ u.toFinset.card`. -/
theorem greedyCover_isGreedyCoverRun (g : Finset E → ℝ) (feas : Finset E → Bool) (ξ : ℝ)
    (u : List E) :
    ∃ k ≤ u.toFinset.card,
      greedyCover g feas ξ u = greedyCoverChain g feas ξ u.eraseDups k ∧
      IsGreedyCoverRun u.toFinset (fun A ↦ feas A = true) g ξ
        (greedyCoverChain g feas ξ u.eraseDups) k := by
  classical
  set v := u.eraseDups
  have hv_fin : v.toFinset = u.toFinset := List.toFinset_eraseDups u
  have hv_len : v.length = v.toFinset.card := by
    simp only [v, List.length_eraseDups, List.toFinset_eraseDups]
  have hex : ∃ t, greedyCoverStep g feas ξ v (greedyCoverChain g feas ξ v t) = none :=
    ⟨v.toFinset.card, greedyCoverStep_chain_length_eq_none g feas ξ v⟩
  let k := Nat.find hex
  have hk_spec : greedyCoverStep g feas ξ v (greedyCoverChain g feas ξ v k) = none :=
    Nat.find_spec hex
  have hk_le : k ≤ v.toFinset.card :=
    Nat.find_min' hex (greedyCoverStep_chain_length_eq_none g feas ξ v)
  refine ⟨k, hv_fin ▸ hk_le, ?_, ?_⟩
  · have hloop : greedyCover g feas ξ u = greedyCoverChain g feas ξ v v.length := by
      simpa only [greedyCover, v, greedyCoverChain, Nat.zero_add] using
        greedyCoverLoop_chain g feas ξ v v.length 0
    rw [hloop, hv_len]
    have hsplit : v.toFinset.card = k + (v.toFinset.card - k) := (Nat.add_sub_of_le hk_le).symm
    rw [hsplit, greedyCoverChain_add_of_none hk_spec]
  · refine ⟨rfl, fun t ht ↦ ?_, ?_⟩
    · have hne : greedyCoverStep g feas ξ v (greedyCoverChain g feas ξ v t) ≠ none :=
        Nat.find_min hex ht
      rcases h : greedyCoverStep g feas ξ v (greedyCoverChain g feas ξ v t) with _ | A'
      · exact absurd h hne
      · obtain ⟨hgt, e, hev, heS, hfe, rfl, hmin⟩ := greedyCoverStep_eq_some_spec h
        refine ⟨hgt, e, hv_fin ▸ hev, heS, hfe, ?_, fun x hx hxS hxf ↦
          hmin x (hv_fin.symm ▸ hx) hxS hxf⟩
        rw [greedyCoverChain, h, Option.getD_some]
    · rcases greedyCoverStep_eq_none_spec hk_spec with hle | hnone
      · exact Or.inl hle
      · exact Or.inr fun x hx hxS ↦ hnone x (hv_fin.symm ▸ hx) hxS

/-- Concrete Greedy Redundant Assignment (`GRA`, `main.tex:274, 313`): runs `greedyCover` on
`avgTruncatedCost J ξ` over candidate list `u` subject to the partition-matroid agent-exclusivity
constraint `RespectsAgentCap O`. -/
noncomputable def gra {α τ : Type*} [DecidableEq α] [DecidableEq τ] [Fintype α] [Fintype τ]
    (J : τ → Finset (α × τ) → ℝ) (O : Finset (α × τ)) (u : List (α × τ)) (ξ : ℝ) :
    Finset (α × τ) :=
  greedyCover (avgTruncatedCost J ξ) (respectsAgentCapBool O) ξ u

/-- Unconstrained greedy supermodular cover on `avgTruncatedCost J ξ` over candidate list `u`. -/
noncomputable def unconstrainedGreedy {τ : Type*} [Fintype τ]
    (J : τ → Finset E → ℝ) (u : List E) (ξ : ℝ) : Finset E :=
  greedyCover (avgTruncatedCost J ξ) (fun _ ↦ true) ξ u

/-- Every execution of `gra` is realized by a tie-breaking-independent `IsGreedyCoverRun` under
`RespectsAgentCap O`. -/
theorem gra_isGreedyCoverRun {α τ : Type*} [DecidableEq α] [DecidableEq τ] [Fintype α] [Fintype τ]
    (J : τ → Finset (α × τ) → ℝ) (O : Finset (α × τ)) (u : List (α × τ)) (ξ : ℝ) :
    ∃ (S : ℕ → Finset (α × τ)) (k : ℕ),
      k ≤ u.toFinset.card ∧
      gra J O u ξ = S k ∧
      IsGreedyCoverRun u.toFinset (RespectsAgentCap O) (avgTruncatedCost J ξ) ξ S k := by
  obtain ⟨k, hk, heq, hrun⟩ :=
    greedyCover_isGreedyCoverRun (avgTruncatedCost J ξ) (respectsAgentCapBool O) ξ u
  refine ⟨greedyCoverChain (avgTruncatedCost J ξ) (respectsAgentCapBool O) ξ
    u.eraseDups, k, hk, ?_, ?_⟩
  · simpa only [gra] using heq
  · refine ⟨hrun.init, fun t ht ↦ ?_, ?_⟩
    · obtain ⟨hgt, e, heu, heS, hfe, hSt, hmin⟩ := hrun.step t ht
      exact ⟨hgt, e, heu, heS, respectsAgentCapBool_eq_true_iff.mp hfe, hSt, fun x hx hxS hxP ↦
        hmin x hx hxS (respectsAgentCapBool_eq_true_iff.mpr hxP)⟩
    · rcases hrun.stop with hle | hnone
      · exact Or.inl hle
      · exact Or.inr fun x hx hxS hxP ↦ hnone x hx hxS (respectsAgentCapBool_eq_true_iff.mpr hxP)

/-- Every execution of `unconstrainedGreedy` is realized by an unconstrained `IsGreedyCoverRun`. -/
theorem unconstrainedGreedy_isGreedyCoverRun {τ : Type*} [Fintype τ]
    (J : τ → Finset E → ℝ) (u : List E) (ξ : ℝ) :
    ∃ (S : ℕ → Finset E) (k : ℕ),
      k ≤ u.toFinset.card ∧
      unconstrainedGreedy J u ξ = S k ∧
      IsGreedyCoverRun u.toFinset (fun _ ↦ True) (avgTruncatedCost J ξ) ξ S k := by
  obtain ⟨k, hk, heq, hrun⟩ :=
    greedyCover_isGreedyCoverRun (avgTruncatedCost J ξ) (fun _ ↦ true) ξ u
  refine ⟨greedyCoverChain (avgTruncatedCost J ξ) (fun _ ↦ true) ξ u.eraseDups, k, hk, heq, ?_⟩
  refine ⟨hrun.init, fun t ht ↦ ?_, ?_⟩
  · obtain ⟨hgt, e, heu, heS, -, hSt, hmin⟩ := hrun.step t ht
    exact ⟨hgt, e, heu, heS, trivial, hSt, fun x hx hxS _ ↦ hmin x hx hxS rfl⟩
  · rcases hrun.stop with hle | hnone
    · exact Or.inl hle
    · exact Or.inr fun x hx hxS _ ↦ hnone x hx hxS rfl

end GreedyCover

/-! ## Algorithm 1: Fair Supermodular Redundant Assignment (`main.tex:302-323`, `\label{a1}`) -/

section Algorithm1

variable {E τ : Type*} [Fintype τ]

/-- Explicit sufficient fuel `⌊log₂(M * ⌈V⌉)⌋ + 1` for Algorithm 1's half-interval search loop
`while ξ_max - ξ_min ≥ 1 / M` (`main.tex:286, 311`). -/
noncomputable def fsraFuel (M : ℕ) (V : ℝ) : ℕ :=
  Nat.log 2 (M * Nat.ceil V) + 1

/-- Fuel-bounded half-interval search loop of Algorithm 1 (`main.tex:311-320`). Returns the final
triple `(ξ_min, ξ_max, A_f)`. -/
noncomputable def fsraWhile (J : τ → Finset E → ℝ) (sub : ℝ → Finset E) (budget : ℝ) :
    ℕ → ℝ → ℝ → Finset E → ℝ × ℝ × Finset E
  | 0, lo, hi, best => (lo, hi, best)
  | fuel + 1, lo, hi, best =>
    if (1 : ℝ) / Fintype.card τ ≤ hi - lo then
      let ξ := (lo + hi) / 2
      let A_s := sub ξ
      if avgTruncatedCost J ξ A_s ≤ ξ ∧ (A_s.card : ℝ) ≤ budget then
        fsraWhile J sub budget fuel lo ξ A_s
      else
        fsraWhile J sub budget fuel ξ hi best
    else
      (lo, hi, best)

/-- Exact number of half-interval iterations executed by `fsraWhile`. -/
noncomputable def fsraWhileIters (J : τ → Finset E → ℝ) (sub : ℝ → Finset E) (budget : ℝ) :
    ℕ → ℝ → ℝ → Finset E → ℕ
  | 0, _, _, _ => 0
  | fuel + 1, lo, hi, best =>
    if (1 : ℝ) / Fintype.card τ ≤ hi - lo then
      let ξ := (lo + hi) / 2
      let A_s := sub ξ
      if avgTruncatedCost J ξ A_s ≤ ξ ∧ (A_s.card : ℝ) ≤ budget then
        1 + fsraWhileIters J sub budget fuel lo ξ A_s
      else
        1 + fsraWhileIters J sub budget fuel ξ hi best
    else
      0

/-- **Algorithm 1** (*Fair Supermodular Redundant Assignment*, `\label{a1}`, `main.tex:302-323`):
runs half-interval search over `[0, max_j J_j(∅)]` using sub-problem solver `sub` and relaxed
redundant cardinality budget `r * (N_d - M)`. -/
noncomputable def fsraAlgorithm [Nonempty τ] (J : τ → Finset E → ℝ) (sub : ℝ → Finset E)
    (N_d : ℕ) (r : ℝ) : Finset E :=
  let V := maxCost J ∅
  (fsraWhile J sub (r * ((N_d - Fintype.card τ : ℕ) : ℝ)) (fsraFuel (Fintype.card τ) V)
    0 V ∅).2.2

/-- Exact half-interval iteration count of `fsraAlgorithm`. -/
noncomputable def fsraAlgorithmIters [Nonempty τ] (J : τ → Finset E → ℝ) (sub : ℝ → Finset E)
    (N_d : ℕ) (r : ℝ) : ℕ :=
  let V := maxCost J ∅
  fsraWhileIters J sub (r * ((N_d - Fintype.card τ : ℕ) : ℝ)) (fsraFuel (Fintype.card τ) V)
    0 V ∅

/-- Paper's stated relaxation factor `α = 1 + log(max_j J_j(∅) - 1)` (`main.tex:285, 293`,
eq. `\label{alpha}`). -/
noncomputable def paperAlpha [Nonempty τ] (J : τ → Finset E → ℝ) : ℝ :=
  1 + Real.log (maxCost J ∅ - 1)

/-- Formula evaluation lemma for `paperAlpha`. -/
theorem paperAlpha_eq [Nonempty τ] (J : τ → Finset E → ℝ) :
    paperAlpha J = 1 + Real.log (maxCost J ∅ - 1) := by
  rfl

/-- Sharp unconstrained relaxation factor `α = 1 + log(M * (max_j J_j(∅) - 1))`. -/
noncomputable def sharpUnconstrainedAlpha [Nonempty τ] (J : τ → Finset E → ℝ) : ℝ :=
  1 + Real.log (Fintype.card τ * (maxCost J ∅ - 1))

/-- Formula evaluation lemma for `sharpUnconstrainedAlpha`. -/
theorem sharpUnconstrainedAlpha_eq [Nonempty τ] (J : τ → Finset E → ℝ) :
    sharpUnconstrainedAlpha J = 1 + Real.log (Fintype.card τ * (maxCost J ∅ - 1)) := by
  rfl

/-- Loop invariant for `fsraWhile`: width halves at every step, and any predicate `Q` preserved by
accepted `sub ξ` outputs holds on the returned set. -/
private theorem fsraWhile_inv [Nonempty τ] (J : τ → Finset E → ℝ) (sub : ℝ → Finset E)
    (budget : ℝ) (Q : Finset E → Prop) (hQsub : ∀ ξ, Q (sub ξ)) :
    ∀ (fuel : ℕ) (lo hi : ℝ) (best : Finset E),
      Q best →
      (best.card : ℝ) ≤ budget →
      maxCost J best ≤ hi →
      let res := fsraWhile J sub budget fuel lo hi best
      Q res.2.2 ∧
        (res.2.2.card : ℝ) ≤ budget ∧
        maxCost J res.2.2 ≤ res.2.1 ∧
        (hi - lo < (2 : ℝ) ^ fuel / Fintype.card τ → res.2.1 - res.1 < 1 / Fintype.card τ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi best hQ hcard hcost
    refine ⟨hQ, hcard, hcost, fun hlt ↦ ?_⟩
    simpa only [fsraWhile, pow_zero] using hlt
  | succ fuel ih =>
    intro lo hi best hQ hcard hcost
    simp only [fsraWhile]
    split_ifs with hgap hacc
    · have hmax_sub : maxCost J (sub ((lo + hi) / 2)) ≤ (lo + hi) / 2 :=
        (avgTruncatedCost_le_iff_maxCost_le J _ _).mp hacc.1
      have hrec := ih lo ((lo + hi) / 2) (sub ((lo + hi) / 2)) (hQsub _) hacc.2 hmax_sub
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun hlt ↦ hrec.2.2.2 ?_⟩
      have hhalf : (lo + hi) / 2 - lo = (hi - lo) / 2 := by ring
      rw [hhalf, div_lt_iff₀ (by positivity : (0 : ℝ) < 2)]
      calc hi - lo < (2 : ℝ) ^ (fuel + 1) / Fintype.card τ := hlt
        _ = (2 : ℝ) ^ fuel / Fintype.card τ * 2 := by rw [pow_succ]; ring
    · have hrec := ih ((lo + hi) / 2) hi best hQ hcard hcost
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, fun hlt ↦ hrec.2.2.2 ?_⟩
      have hhalf : hi - (lo + hi) / 2 = (hi - lo) / 2 := by ring
      rw [hhalf, div_lt_iff₀ (by positivity : (0 : ℝ) < 2)]
      calc hi - lo < (2 : ℝ) ^ (fuel + 1) / Fintype.card τ := hlt
        _ = (2 : ℝ) ^ fuel / Fintype.card τ * 2 := by rw [pow_succ]; ring
    · push Not at hgap
      exact ⟨hQ, hcard, hcost, fun _ ↦ hgap⟩

/-- Unconditional size guarantee of Algorithm 1 (`main.tex:276`):
`|A_f| ≤ r * (N_d - M)` whenever `0 ≤ r`. -/
theorem fsraAlgorithm_card_le [Nonempty τ] (J : τ → Finset E → ℝ) (sub : ℝ → Finset E)
    (N_d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ((fsraAlgorithm J sub N_d r).card : ℝ) ≤ r * ((N_d - Fintype.card τ : ℕ) : ℝ) := by
  have h := fsraWhile_inv J sub (r * ((N_d - Fintype.card τ : ℕ) : ℝ)) (fun _ ↦ True)
    (fun _ ↦ trivial) (fsraFuel (Fintype.card τ) (maxCost J ∅)) 0 (maxCost J ∅) ∅
    trivial (by simp only [Finset.card_empty, Nat.cast_zero]; positivity) le_rfl
  exact h.2.1

/-- Total deployment size guarantee (`main.tex:284`): for `1 ≤ r` and `M ≤ N_d`, both
`|A_f| ≤ r * N_d` and `|A_f ∪ O| ≤ r * N_d` when `O` has cardinality `M`. -/
theorem fsraAlgorithm_total_card_le [DecidableEq E] [Nonempty τ] (J : τ → Finset E → ℝ)
    (sub : ℝ → Finset E) (O : Finset E) (hOcard : O.card = Fintype.card τ)
    {N_d : ℕ} (hNd : Fintype.card τ ≤ N_d) {r : ℝ} (hr : 1 ≤ r) :
    ((fsraAlgorithm J sub N_d r).card : ℝ) ≤ r * (N_d : ℝ) ∧
      ((fsraAlgorithm J sub N_d r ∪ O).card : ℝ) ≤ r * (N_d : ℝ) := by
  have h1 := fsraAlgorithm_card_le J sub N_d (by linarith : 0 ≤ r)
  have hsub : ((N_d - Fintype.card τ : ℕ) : ℝ) = (N_d : ℝ) - (Fintype.card τ : ℝ) :=
    Nat.cast_sub hNd
  have hunion : ((fsraAlgorithm J sub N_d r ∪ O).card : ℝ) ≤
      (fsraAlgorithm J sub N_d r).card + O.card := by
    exact_mod_cast Finset.card_union_le _ _
  have hM : (0 : ℝ) ≤ Fintype.card τ := Nat.cast_nonneg _
  rw [hsub] at h1
  rw [hOcard] at hunion
  constructor <;> nlinarith

/-- Feasibility preservation: if `sub ξ` always stays inside `groundSet O` and satisfies
`RespectsAgentCap O`, then so does `fsraAlgorithm`. -/
theorem fsraAlgorithm_feasible {α : Type*} [DecidableEq α] [DecidableEq τ] [Fintype α]
    [Nonempty τ] (J : τ → Finset (α × τ) → ℝ) (O : Finset (α × τ))
    (hOcap : ∀ i, (assignedTasks O i).card ≤ 1)
    (sub : ℝ → Finset (α × τ))
    (hsub_ground : ∀ ξ, sub ξ ⊆ groundSet O)
    (hsub_cap : ∀ ξ, RespectsAgentCap O (sub ξ))
    (N_d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    fsraAlgorithm J sub N_d r ⊆ groundSet O ∧ RespectsAgentCap O (fsraAlgorithm J sub N_d r) := by
  have h := fsraWhile_inv J sub (r * ((N_d - Fintype.card τ : ℕ) : ℝ))
    (fun A ↦ A ⊆ groundSet O ∧ RespectsAgentCap O A)
    (fun ξ ↦ ⟨hsub_ground ξ, hsub_cap ξ⟩)
    (fsraFuel (Fintype.card τ) (maxCost J ∅)) 0 (maxCost J ∅) ∅
    ⟨Finset.empty_subset _, respectsAgentCap_empty hOcap⟩
    (by simp only [Finset.card_empty, Nat.cast_zero]; positivity) le_rfl
  exact h.1

/-- Feasibility preservation: if `sub ξ` always stays inside `groundSet O` and satisfies
`RespectsAgentCap O`, then `fsraAlgorithm` returns a relaxed-FSRA-feasible assignment
(eq. `\label{relaxed}`, `main.tex:238-245, 276`). -/
theorem fsraAlgorithm_isRelaxedFSRAFeasible {α : Type*} [DecidableEq α] [DecidableEq τ] [Fintype α]
    [Nonempty τ] (J : τ → Finset (α × τ) → ℝ) (O : Finset (α × τ))
    (hOcap : ∀ i, (assignedTasks O i).card ≤ 1)
    (sub : ℝ → Finset (α × τ))
    (hsub_ground : ∀ ξ, sub ξ ⊆ groundSet O)
    (hsub_cap : ∀ ξ, RespectsAgentCap O (sub ξ))
    (N_d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    IsRelaxedFSRAFeasible O N_d r (fsraAlgorithm J sub N_d r) := by
  have hfeas := fsraAlgorithm_feasible J O hOcap sub hsub_ground hsub_cap N_d hr
  exact ⟨hfeas.1, fsraAlgorithm_card_le J sub N_d hr, hfeas.2⟩

/-- Helper lemma: exact iteration count of `fsraWhile` when `hi - lo` has width `W`. -/
private theorem fsraWhileIters_eq_of_width (J : τ → Finset E → ℝ)
    (sub : ℝ → Finset E) (budget : ℝ) :
    ∀ (fuel k : ℕ) (lo hi : ℝ) (best : Finset E),
      k ≤ fuel →
      (∀ t < k, (1 : ℝ) / Fintype.card τ ≤ (hi - lo) / (2 : ℝ) ^ t) →
      (hi - lo) / (2 : ℝ) ^ k < (1 : ℝ) / Fintype.card τ →
      fsraWhileIters J sub budget fuel lo hi best = k := by
  intro fuel
  induction fuel with
  | zero =>
    intro k lo hi best hkf _ _
    have hk0 : k = 0 := Nat.le_zero.mp hkf
    subst hk0
    rfl
  | succ fuel ih =>
    intro k lo hi best hkf hge hlt
    cases k with
    | zero =>
      simp only [pow_zero, div_one] at hlt
      simp only [fsraWhileIters, not_le.mpr hlt, ↓reduceIte]
    | succ k =>
      have h0 : (1 : ℝ) / Fintype.card τ ≤ hi - lo := by
        simpa only [pow_zero, div_one] using hge 0 (Nat.zero_lt_succ k)
      have hge' : ∀ t < k, (1 : ℝ) / Fintype.card τ ≤ ((hi - lo) / 2) / (2 : ℝ) ^ t := by
        intro t ht
        have hstep := hge (t + 1) (Nat.succ_lt_succ ht)
        rwa [pow_succ', ← div_div] at hstep
      have hlt' : ((hi - lo) / 2) / (2 : ℝ) ^ k < (1 : ℝ) / Fintype.card τ := by
        rwa [pow_succ', ← div_div] at hlt
      simp only [fsraWhileIters, h0, ↓reduceIte]
      split_ifs
      · have hhalf : (lo + hi) / 2 - lo = (hi - lo) / 2 := by ring
        rw [ih k lo ((lo + hi) / 2) _ (Nat.le_of_succ_le_succ hkf) (by rwa [hhalf])
          (by rwa [hhalf])]
        omega
      · have hhalf : hi - (lo + hi) / 2 = (hi - lo) / 2 := by ring
        rw [ih k ((lo + hi) / 2) hi _ (Nat.le_of_succ_le_succ hkf) (by rwa [hhalf])
          (by rwa [hhalf])]
        omega

/-- **Exact half-interval iteration count (`main.tex:286, 298`)**: when `max_j J_j(∅) = V` is a
positive integer (`1 ≤ V`), Algorithm 1 executes **exactly** `Nat.log 2 (M * V) + 1` iterations,
which is at most `1 + log₂(M * V)`. -/
theorem fsraAlgorithmIters_eq_log_add_one [Nonempty τ] (J : τ → Finset E → ℝ)
    (sub : ℝ → Finset E) (N_d : ℕ) (r : ℝ) {V : ℕ} (hVpos : 1 ≤ V) (hV : maxCost J ∅ = V) :
    fsraAlgorithmIters J sub N_d r = Nat.log 2 (Fintype.card τ * V) + 1 ∧
      (fsraAlgorithmIters J sub N_d r : ℝ) ≤ 1 + Real.logb 2 (Fintype.card τ * V) := by
  have hMpos : 0 < Fintype.card τ := Fintype.card_pos
  have hMV_pos : 0 < Fintype.card τ * V := Nat.mul_pos hMpos (by omega)
  have hceil : Nat.ceil (maxCost J ∅) = V := by
    rw [hV]
    exact Nat.ceil_natCast V
  have hfuel : fsraFuel (Fintype.card τ) (maxCost J ∅) = Nat.log 2 (Fintype.card τ * V) + 1 := by
    simp only [fsraFuel, hceil]
  have hiters : fsraAlgorithmIters J sub N_d r = Nat.log 2 (Fintype.card τ * V) + 1 := by
    dsimp only [fsraAlgorithmIters]
    rw [hfuel]
    refine fsraWhileIters_eq_of_width J sub _ _ (Nat.log 2 (Fintype.card τ * V) + 1) 0
      (maxCost J ∅) ∅ le_rfl ?_ ?_
    · intro t ht
      rw [sub_zero, hV]
      have hpow_le : 2 ^ t ≤ Fintype.card τ * V := by
        have ht_le : t ≤ Nat.log 2 (Fintype.card τ * V) := Nat.lt_succ_iff.mp ht
        exact (Nat.pow_le_pow_right (by omega : 1 ≤ 2) ht_le).trans
          (Nat.pow_log_le_self 2 hMV_pos.ne')
      have hM_r : (0 : ℝ) < Fintype.card τ := Nat.cast_pos.mpr hMpos
      have h2_r : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
      rw [div_le_div_iff₀ hM_r h2_r, one_mul, mul_comm]
      exact_mod_cast hpow_le
    · rw [sub_zero, hV]
      have hpow_gt : Fintype.card τ * V < 2 ^ (Nat.log 2 (Fintype.card τ * V) + 1) :=
        Nat.lt_pow_succ_log_self (by omega : 1 < 2) (Fintype.card τ * V)
      have hM_r : (0 : ℝ) < Fintype.card τ := Nat.cast_pos.mpr hMpos
      have h2_r : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (Fintype.card τ * V) + 1) := by positivity
      rw [div_lt_div_iff₀ h2_r hM_r, one_mul, mul_comm]
      exact_mod_cast hpow_gt
  refine ⟨hiters, ?_⟩
  rw [hiters]
  have hlog : (Nat.log 2 (Fintype.card τ * V) : ℝ) ≤ Real.logb 2 (Fintype.card τ * V) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)]
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 hMV_pos.ne'
  push_cast
  linarith

/-- **Function-evaluation complexity bound (`main.tex:286, 298`)**: when `max_j J_j(∅) = V ≥ 1` is
an integer and each inner-loop sub-problem call performs at most `B * N * M * S` sample evaluations
(where `B` is the inner step bound, e.g., `N_d - M`, `N` is the number of agents, `M` is the number
of tasks, and `S` is the sample count), the total evaluation count across Algorithm 1 is bounded by
`(1 + log₂(M * V)) * B * N * M * S`. -/
theorem fsraAlgorithm_evals_le [Nonempty τ] (J : τ → Finset E → ℝ) (sub : ℝ → Finset E)
    (N_d B N S : ℕ) (r : ℝ) {V : ℕ} (hVpos : 1 ≤ V) (hV : maxCost J ∅ = V) :
    ((fsraAlgorithmIters J sub N_d r * (B * N * Fintype.card τ * S) : ℕ) : ℝ) ≤
      (1 + Real.logb 2 (Fintype.card τ * V)) * (B * N * Fintype.card τ * S : ℕ) := by
  have h := (fsraAlgorithmIters_eq_log_add_one J sub N_d r hVpos hV).2
  push_cast
  exact mul_le_mul_of_nonneg_right h (by positivity)

/-- **SATURATE binary-search soundness meta-theorem**: for positive integer-valued costs `J_j`,
if the sub-problem solver `sub` is an `r`-bicriteria cover approximation with respect to feasible
family `P` and cardinality budget `k`, then `fsraWhile` with budget `r * k` returns a set `A_f`
achieving `max_j J_j(A_f) ≤ max_j J_j(A*)` for every `P`-feasible `A*` with `|A*| ≤ k`, and
`|A_f| ≤ r * k`. -/
theorem fsraWhile_sound_of_oracle [Nonempty τ] (J : τ → Finset E → ℝ)
    (hJint : ∀ j A, ∃ n : ℕ, 1 ≤ n ∧ J j A = n)
    (P : Finset E → Prop) (sub : ℝ → Finset E) (k : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (horacle : ∀ ξ A_opt, P A_opt → A_opt.card ≤ k → (∀ j, J j A_opt ≤ ξ) →
      (∀ j, J j (sub ξ) ≤ ξ) ∧ ((sub ξ).card : ℝ) ≤ r * k) :
    let V := maxCost J ∅
    let A_f := (fsraWhile J sub (r * k) (fsraFuel (Fintype.card τ) V) 0 V ∅).2.2
    (∀ A_opt, P A_opt → A_opt.card ≤ k → maxCost J A_f ≤ maxCost J A_opt) ∧
      (A_f.card : ℝ) ≤ r * k := by
  have hmaxInt : ∀ A : Finset E, ∃ n : ℕ, 1 ≤ n ∧ maxCost J A = n := fun A ↦ by
    obtain ⟨j, hj⟩ := exists_eq_maxCost J A
    obtain ⟨n, hn, hJn⟩ := hJint j A
    exact ⟨n, hn, hj ▸ hJn⟩
  have hlo_inv : ∀ (fuel : ℕ) (lo hi : ℝ) (best : Finset E),
      (∀ A_opt, P A_opt → A_opt.card ≤ k → lo < maxCost J A_opt) →
      ∀ A_opt, P A_opt → A_opt.card ≤ k →
        (fsraWhile J sub (r * k) fuel lo hi best).1 < maxCost J A_opt := by
    intro fuel
    induction fuel with
    | zero =>
      intro lo hi best hlo A_opt hP hcard
      exact hlo A_opt hP hcard
    | succ fuel ih =>
      intro lo hi best hlo A_opt hP hcard
      simp only [fsraWhile]
      split_ifs with hgap hacc
      · exact ih lo ((lo + hi) / 2) _ hlo A_opt hP hcard
      · refine ih ((lo + hi) / 2) hi best (fun B hPB hBcard ↦ ?_) A_opt hP hcard
        by_contra hle
        push Not at hle
        have hspec := horacle ((lo + hi) / 2) B hPB hBcard ((maxCost_le_iff J B _).mp hle)
        exact hacc ⟨(avgTruncatedCost_le_iff J _ _).mpr hspec.1, hspec.2⟩
      · exact hlo A_opt hP hcard
  set V := maxCost J ∅
  set fuel := fsraFuel (Fintype.card τ) V
  have hVpos : ∃ n : ℕ, 1 ≤ n ∧ V = n := hmaxInt ∅
  obtain ⟨Vnat, hVnat1, hVeq⟩ := hVpos
  have hgap_init : V - 0 < (2 : ℝ) ^ fuel / Fintype.card τ := by
    rw [sub_zero]
    have hceil : Nat.ceil V = Vnat := by rw [hVeq]; exact Nat.ceil_natCast Vnat
    have hlt_nat : Fintype.card τ * Vnat < 2 ^ fuel := by
      simp only [fuel, fsraFuel, hceil]
      exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) (Fintype.card τ * Vnat)
    have hM_r : (0 : ℝ) < Fintype.card τ := Nat.cast_pos.mpr Fintype.card_pos
    rw [lt_div_iff₀ hM_r, hVeq, mul_comm]
    exact_mod_cast hlt_nat
  have hmain := fsraWhile_inv J sub (r * k) (fun _ ↦ True) (fun _ ↦ trivial)
    fuel 0 V ∅ trivial (by simp only [Finset.card_empty, Nat.cast_zero]; positivity) le_rfl
  have hwidth : (fsraWhile J sub (r * k) fuel 0 V ∅).2.1 -
      (fsraWhile J sub (r * k) fuel 0 V ∅).1 < 1 / Fintype.card τ :=
    hmain.2.2.2 hgap_init
  refine ⟨fun A_opt hP hcard ↦ ?_, hmain.2.1⟩
  have hlo0 : ∀ B, P B → B.card ≤ k → (0 : ℝ) < maxCost J B := fun B _ _ ↦ by
    obtain ⟨m, hm1, hm⟩ := hmaxInt B
    rw [hm]
    exact_mod_cast (by omega : 0 < m)
  have hlo_lt : (fsraWhile J sub (r * k) fuel 0 V ∅).1 < maxCost J A_opt :=
    hlo_inv fuel 0 V ∅ hlo0 A_opt hP hcard
  have hinv_le : (1 : ℝ) / Fintype.card τ ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
    exact_mod_cast Fintype.card_pos (α := τ)
  have hlt_add_one : maxCost J (fsraWhile J sub (r * k) fuel 0 V ∅).2.2 < maxCost J A_opt + 1 :=
    calc maxCost J (fsraWhile J sub (r * k) fuel 0 V ∅).2.2
        ≤ (fsraWhile J sub (r * k) fuel 0 V ∅).2.1 := hmain.2.2.1
      _ < (fsraWhile J sub (r * k) fuel 0 V ∅).1 + 1 / Fintype.card τ := by linarith
      _ ≤ (fsraWhile J sub (r * k) fuel 0 V ∅).1 + 1 := by linarith
      _ < maxCost J A_opt + 1 := by linarith
  obtain ⟨nf, _, hnf⟩ := hmaxInt (fsraWhile J sub (r * k) fuel 0 V ∅).2.2
  obtain ⟨no, _, hno⟩ := hmaxInt A_opt
  rw [hnf, hno] at hlt_add_one ⊢
  have hnat_lt : nf < no + 1 := by exact_mod_cast hlt_add_one
  exact_mod_cast Nat.lt_succ_iff.mp hnat_lt

/-- Any property `Q` that holds of `∅` and of every accepted sub-problem output `sub ξ`
(i.e. whenever `avgTruncatedCost J ξ (sub ξ) ≤ ξ` and `(sub ξ).card ≤ r * (N_d - M)`) is
preserved by `fsraAlgorithm J sub N_d r`. -/
theorem fsraAlgorithm_prop_of_accepted [Nonempty τ] (J : τ → Finset E → ℝ) (sub : ℝ → Finset E)
    (N_d : ℕ) (r : ℝ) (Q : Finset E → Prop) (hQ0 : Q ∅)
    (hQacc : ∀ ξ, avgTruncatedCost J ξ (sub ξ) ≤ ξ →
      ((sub ξ).card : ℝ) ≤ r * ((N_d - Fintype.card τ : ℕ) : ℝ) → Q (sub ξ)) :
    Q (fsraAlgorithm J sub N_d r) := by
  have hloop : ∀ (fuel : ℕ) (lo hi : ℝ) (best : Finset E), Q best →
      Q (fsraWhile J sub (r * ((N_d - Fintype.card τ : ℕ) : ℝ)) fuel lo hi best).2.2 := by
    intro fuel
    induction fuel with
    | zero =>
      intro _ _ _ hQ
      exact hQ
    | succ fuel ih =>
      intro lo hi best hQ
      simp only [fsraWhile]
      split_ifs with hgap hacc
      · exact ih _ _ _ (hQacc _ hacc.1 hacc.2)
      · exact ih _ _ _ hQ
      · exact hQ
  exact hloop _ _ _ ∅ hQ0

/-- **SATURATE binary-search soundness meta-theorem** stated directly on `fsraAlgorithm`. -/
theorem fsraAlgorithm_sound_of_oracle [Nonempty τ] (J : τ → Finset E → ℝ)
    (hJint : ∀ j A, ∃ n : ℕ, 1 ≤ n ∧ J j A = n)
    (P : Finset E → Prop) (sub : ℝ → Finset E) (N_d : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (horacle : ∀ ξ A_opt, P A_opt → A_opt.card ≤ N_d - Fintype.card τ → (∀ j, J j A_opt ≤ ξ) →
      (∀ j, J j (sub ξ) ≤ ξ) ∧ ((sub ξ).card : ℝ) ≤ r * ((N_d - Fintype.card τ : ℕ) : ℝ)) :
    (∀ A_opt, P A_opt → A_opt.card ≤ N_d - Fintype.card τ →
        maxCost J (fsraAlgorithm J sub N_d r) ≤ maxCost J A_opt) ∧
      ((fsraAlgorithm J sub N_d r).card : ℝ) ≤ r * ((N_d - Fintype.card τ : ℕ) : ℝ) :=
  fsraWhile_sound_of_oracle J hJint P sub (N_d - Fintype.card τ) hr horacle

end Algorithm1

/-! ## Wolsey's unconstrained supermodular-cover greedy bounds (`main.tex:291-296`) -/

section WolseyBound

variable {E : Type*} [DecidableEq E]

/-- Single-step residual contraction for unconstrained greedy supermodular cover: if `g` is
antitone and supermodular with `g O* ≤ ξ ≤ g (S t)`, then one greedy step shrinks the gap
`g (S t) - ξ` by a factor of at most `1 - 1 / |O*|`. -/
private theorem wolsey_step_contraction {U O_opt : Finset E} {g : Finset E → ℝ} {ξ : ℝ}
    {S : ℕ → Finset E} {k : ℕ}
    (hsup : IsSupermodular g) (hanti : Antitone g)
    (hOsub : O_opt ⊆ U) (hOopt : g O_opt ≤ ξ) (hOpos : 0 < O_opt.card)
    (hrun : IsGreedyCoverRun U (fun _ ↦ True) g ξ S k) {t : ℕ} (ht : t < k) :
    g (S (t + 1)) - ξ ≤ (1 - 1 / (O_opt.card : ℝ)) * (g (S t) - ξ) := by
  obtain ⟨_, e, _, _, _, hSt, hmin⟩ := hrun.step t ht
  have hk_pos : (0 : ℝ) < O_opt.card := Nat.cast_pos.mpr hOpos
  have hstep_nonneg : 0 ≤ g (S t) - g (S (t + 1)) := by
    rw [hSt]
    exact sub_nonneg.mpr (hanti (Finset.subset_insert e (S t)))
  have hsum_le : g (S t) - ξ ≤ (O_opt.card : ℝ) * (g (S t) - g (S (t + 1))) := calc
    g (S t) - ξ ≤ g (S t) - g O_opt := sub_le_sub_left hOopt _
    _ ≤ ∑ x ∈ O_opt \ S t, marginalDecrease g (S t) x :=
      hsup.sub_le_sum_marginalDecrease_of_antitone hanti (S t) O_opt
    _ ≤ ∑ _x ∈ O_opt \ S t, (g (S t) - g (S (t + 1))) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      rw [hSt]
      exact marginalDecrease_le_sub_of_le
        (hmin x (hOsub (Finset.mem_sdiff.mp hx).1) (Finset.mem_sdiff.mp hx).2 trivial)
    _ = ((O_opt \ S t).card : ℝ) * (g (S t) - g (S (t + 1))) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (O_opt.card : ℝ) * (g (S t) - g (S (t + 1))) := by
      gcongr
      exact Finset.sdiff_subset
  have hdiv : (g (S t) - ξ) / O_opt.card ≤ g (S t) - g (S (t + 1)) :=
    (div_le_iff₀' hk_pos).2 hsum_le
  rw [one_sub_mul, one_div_mul_eq_div]
  linarith

/-- Unconstrained greedy supermodular cover always reaches `g (S k) ≤ ξ` whenever some `O* ⊆ U`
does. -/
theorem wolsey_greedyCoverRun_achieves {U O_opt : Finset E} {g : Finset E → ℝ} {ξ : ℝ}
    {S : ℕ → Finset E} {k : ℕ} (hanti : Antitone g)
    (hOsub : O_opt ⊆ U) (hOopt : g O_opt ≤ ξ)
    (hrun : IsGreedyCoverRun U (fun _ ↦ True) g ξ S k) :
    g (S k) ≤ ξ := by
  rcases hrun.stop with hle | hnone
  · exact hle
  · have hUsub : U ⊆ S k := fun x hx ↦ by
      by_contra hxS
      exact hnone x hx hxS trivial
    exact (hanti (hOsub.trans hUsub)).trans hOopt

/-- **Wolsey's real-valued unconstrained supermodular-cover bound** (`main.tex:291`): for any
antitone supermodular `g : Finset E → ℝ`, any cover `O* ⊆ U` with `g O* ≤ ξ`, and any
unconstrained greedy cover run of length `k ≥ 1`,
`k ≤ |O*| * (1 + log ((g ∅ - ξ) / (g (S (k - 1)) - ξ)))`. -/
theorem wolsey_greedyCoverRun_real {U O_opt : Finset E} {g : Finset E → ℝ} {ξ : ℝ}
    {S : ℕ → Finset E} {k : ℕ}
    (hsup : IsSupermodular g) (hanti : Antitone g)
    (hOsub : O_opt ⊆ U) (hOopt : g O_opt ≤ ξ)
    (hrun : IsGreedyCoverRun U (fun _ ↦ True) g ξ S k) (hk : 1 ≤ k) :
    (k : ℝ) ≤ (O_opt.card : ℝ) * (1 + Real.log ((g ∅ - ξ) / (g (S (k - 1)) - ξ))) := by
  have hOpos : 0 < O_opt.card := by
    by_contra h0
    have hOempty : O_opt = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    have hgt : ξ < g ∅ := hrun.init ▸ (hrun.step 0 (by omega)).1
    rw [hOempty] at hOopt
    linarith
  have hgap_pen : 0 < g (S (k - 1)) - ξ :=
    sub_pos.mpr (hrun.step (k - 1) (by omega)).1
  have hgap_init : 0 < g ∅ - ξ :=
    sub_pos.mpr (hrun.init ▸ (hrun.step 0 (by omega)).1)
  have hfactor_nonneg : (0 : ℝ) ≤ 1 - 1 / (O_opt.card : ℝ) :=
    Nat.one_sub_one_div_cast_nonneg O_opt.card
  have hind : ∀ t ≤ k, g (S t) - ξ ≤ (1 - 1 / (O_opt.card : ℝ)) ^ t * (g ∅ - ξ) := by
    intro t ht
    induction t with
    | zero =>
      simp only [hrun.init, pow_zero, one_mul, le_rfl]
    | succ t ih =>
      rw [pow_succ', mul_assoc]
      exact (wolsey_step_contraction hsup hanti hOsub hOopt hOpos hrun
        (Nat.lt_of_succ_le ht)).trans
        (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le ht)) hfactor_nonneg)
  have hpow_le : (1 - 1 / (O_opt.card : ℝ)) ^ (k - 1) ≤
      Real.exp (-((k - 1 : ℕ) : ℝ) / (O_opt.card : ℝ)) := by
    calc (1 - 1 / (O_opt.card : ℝ)) ^ (k - 1)
        ≤ (Real.exp (-(1 / (O_opt.card : ℝ)))) ^ (k - 1) :=
          pow_le_pow_left₀ hfactor_nonneg (Real.one_sub_le_exp_neg (1 / (O_opt.card : ℝ))) (k - 1)
      _ = Real.exp (((k - 1 : ℕ) : ℝ) * -(1 / (O_opt.card : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp (-((k - 1 : ℕ) : ℝ) / (O_opt.card : ℝ)) := by ring_nf
  have hbound : g (S (k - 1)) - ξ ≤
      Real.exp (-((k - 1 : ℕ) : ℝ) / (O_opt.card : ℝ)) * (g ∅ - ξ) :=
    (hind (k - 1) (by omega)).trans (mul_le_mul_of_nonneg_right hpow_le hgap_init.le)
  have hexp_le : Real.exp (((k - 1 : ℕ) : ℝ) / (O_opt.card : ℝ)) ≤
      (g ∅ - ξ) / (g (S (k - 1)) - ξ) := by
    rw [le_div_iff₀ hgap_pen]
    have hmul := mul_le_mul_of_nonneg_left hbound
      (Real.exp_pos (((k - 1 : ℕ) : ℝ) / (O_opt.card : ℝ))).le
    have hcancel : Real.exp (((k - 1 : ℕ) : ℝ) / (O_opt.card : ℝ)) *
        Real.exp (-((k - 1 : ℕ) : ℝ) / (O_opt.card : ℝ)) = 1 := by
      rw [← Real.exp_add]
      have hz : ((k - 1 : ℕ) : ℝ) / (O_opt.card : ℝ) +
          -((k - 1 : ℕ) : ℝ) / (O_opt.card : ℝ) = 0 := by ring
      rw [hz, Real.exp_zero]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  have hlog_le : ((k - 1 : ℕ) : ℝ) / (O_opt.card : ℝ) ≤
      Real.log ((g ∅ - ξ) / (g (S (k - 1)) - ξ)) := by
    rw [Real.le_log_iff_exp_le (div_pos hgap_init hgap_pen)]
    exact hexp_le
  have hk_mul : ((k - 1 : ℕ) : ℝ) ≤
      (O_opt.card : ℝ) * Real.log ((g ∅ - ξ) / (g (S (k - 1)) - ξ)) := by
    rwa [div_le_iff₀' (Nat.cast_pos.mpr hOpos)] at hlog_le
  have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
    have : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    exact_mod_cast this
  have hO1 : (1 : ℝ) ≤ (O_opt.card : ℝ) := by exact_mod_cast hOpos
  linarith

/-- **Wolsey's integer-scaled unconstrained supermodular-cover bound**: if `M * (g S - ξ)` is a
natural number for every `S ⊆ U` (`M ≥ 1`), then any unconstrained greedy run covers `ξ` in at most
`|O*| * (1 + log (M * (g ∅ - ξ)))` steps (or `0` steps if `g ∅ ≤ ξ`). -/
theorem wolsey_greedyCoverRun_int {U O_opt : Finset E} {g : Finset E → ℝ} {ξ : ℝ} {M : ℕ}
    {S : ℕ → Finset E} {k : ℕ} (hM : 0 < M)
    (hsup : IsSupermodular g) (hanti : Antitone g)
    (hint : ∀ A ⊆ U, ∃ n : ℕ, (M : ℝ) * (g A - ξ) = n)
    (hOsub : O_opt ⊆ U) (hOopt : g O_opt ≤ ξ)
    (hrun : IsGreedyCoverRun U (fun _ ↦ True) g ξ S k)
    {B : ℝ} (hB1 : 1 ≤ B) (hB : (M : ℝ) * (g ∅ - ξ) ≤ B) :
    (k : ℝ) ≤ (O_opt.card : ℝ) * (1 + Real.log B) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hlog : 0 ≤ Real.log B := Real.log_nonneg hB1
    simp only [Nat.cast_zero]
    positivity
  · have hreal := wolsey_greedyCoverRun_real hsup hanti hOsub hOopt hrun hk
    have hgap_pen : 0 < g (S (k - 1)) - ξ :=
      sub_pos.mpr (hrun.step (k - 1) (by omega)).1
    have hgap_init : 0 < g ∅ - ξ :=
      sub_pos.mpr (hrun.init ▸ (hrun.step 0 (by omega)).1)
    obtain ⟨n, hn⟩ := hint (S (k - 1)) (hrun.subset_ground (k - 1) (by omega))
    have hn_pos : 1 ≤ n := by
      have hpos : (0 : ℝ) < (n : ℝ) := hn ▸ mul_pos (Nat.cast_pos.mpr hM) hgap_pen
      exact Nat.succ_le_of_lt (by exact_mod_cast hpos)
    have hinv_le : 1 / (M : ℝ) ≤ g (S (k - 1)) - ξ := by
      rw [div_le_iff₀' (Nat.cast_pos.mpr hM), hn]
      exact_mod_cast hn_pos
    have hratio : (g ∅ - ξ) / (g (S (k - 1)) - ξ) ≤ B := by
      calc (g ∅ - ξ) / (g (S (k - 1)) - ξ)
          ≤ (g ∅ - ξ) / (1 / (M : ℝ)) :=
            div_le_div_of_nonneg_left hgap_init.le (by positivity) hinv_le
        _ = (M : ℝ) * (g ∅ - ξ) := by rw [one_div, div_inv_eq_mul, mul_comm]
        _ ≤ B := hB
    have hlog_mono : Real.log ((g ∅ - ξ) / (g (S (k - 1)) - ξ)) ≤ Real.log B :=
      Real.log_le_log (div_pos hgap_init hgap_pen) hratio
    have hmul : (O_opt.card : ℝ) * (1 + Real.log ((g ∅ - ξ) / (g (S (k - 1)) - ξ))) ≤
        (O_opt.card : ℝ) * (1 + Real.log B) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    exact hreal.trans hmul

end WolseyBound

end Papers.arxiv_2102_06265
