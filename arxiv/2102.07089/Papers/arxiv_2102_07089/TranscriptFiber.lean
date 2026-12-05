module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jackson Morris, Fang Song, "Simple vertex
   coloring algorithms", arXiv:2102.07089, https://arxiv.org/abs/2102.07089. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_07089.Switching

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Query Transcripts and Exact Product Fibers on the Hard Instance Family

This module develops the query-transcript state machine, exact 4-way product fiber
characterization, and clean-edge step accounting for deterministic adaptive query strategies
running against the random 3-part instance family `HardInst d` from `Switching.lean`.

## Main definitions

* `Papers.arxiv_2102_07089.runTranscript`: the query transcript observed during `k` steps.
* `Papers.arxiv_2102_07089.TranscriptState`: discovered cross-part edges, queried non-edges,
  and queried neighbor slots extracted from a transcript.
* `Papers.arxiv_2102_07089.fiberSet`: the exact 4-way product fiber of `HardInst d` matching
  a `TranscriptState`.
* `Papers.arxiv_2102_07089.isLightNbrHit` and `Papers.arxiv_2102_07089.isLightPairHit`:
  light discovery event indicators at step `k`.

## Main results

* `Papers.arxiv_2102_07089.runTranscript_eq_iff_mem_fiberSet`: exact product fiber theorem.
* `Papers.arxiv_2102_07089.stateOfHistory_N_card_le` and
  `Papers.arxiv_2102_07089.stateOfHistory_slotQ_sum_le`: total non-edge and slot query budgets.
* `Papers.arxiv_2102_07089.stateOfHistory_step_clean_inc`: step-by-step accounting of newly
  discovered clean cross-part edges via light neighbor hits and light pair hits.
-/

public section

namespace Papers.arxiv_2102_07089

open Finset

/-! ### Query Transcripts -/

/-- Run a deterministic strategy `S` for at most `k` steps against `O` starting from history `h`,
returning the observed `QueryHistory n` upon halting or reaching `k` steps. -/
noncomputable def runTranscriptFrom {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) : ℕ → QueryHistory n → QueryHistory n
  | 0, h => h
  | k + 1, h =>
    match S h with
    | .inl _ => h
    | .inr q => runTranscriptFrom S O k (h ++ [⟨q, O.answer q⟩])

/-- The query transcript observed by `S` on `O` during its first `k` steps. -/
noncomputable def runTranscript {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) (k : ℕ) : QueryHistory n :=
  runTranscriptFrom S O k []

private theorem runTranscriptFrom_length_le {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) :
    ∀ (k : ℕ) (h : QueryHistory n), (runTranscriptFrom S O k h).length ≤ h.length + k
  | 0, h => by simp [runTranscriptFrom]
  | k + 1, h => by
    simp only [runTranscriptFrom]
    cases hS : S h with
    | inl _ => dsimp only; omega
    | inr q =>
      dsimp only
      have ih := runTranscriptFrom_length_le S O k (h ++ [⟨q, O.answer q⟩])
      simp only [List.length_append, List.length_singleton] at ih
      omega

/-- A `k`-step transcript contains at most `k` queries. -/
theorem runTranscript_length_le {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) (k : ℕ) :
    (runTranscript S O k).length ≤ k := by
  simpa [runTranscript] using runTranscriptFrom_length_le S O k []

/-- The 0-step transcript is empty. -/
theorem runTranscript_zero {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) :
    runTranscript S O 0 = [] := by
  unfold runTranscript runTranscriptFrom
  rfl

private theorem runTranscriptFrom_step {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) :
    ∀ (k : ℕ) (h : QueryHistory n),
      runTranscriptFrom S O (k + 1) h =
        match S (runTranscriptFrom S O k h) with
        | .inl _ => runTranscriptFrom S O k h
        | .inr q => runTranscriptFrom S O k h ++ [⟨q, O.answer q⟩]
  | 0, h => by
    simp only [runTranscriptFrom]
  | k + 1, h => by
    simp only [runTranscriptFrom]
    cases hS : S h with
    | inl a => simp [hS]
    | inr q => exact runTranscriptFrom_step S O k (h ++ [⟨q, O.answer q⟩])

/-- One-step recurrence for `runTranscript`. -/
theorem runTranscript_succ {n : ℕ} {α : Type*} {G : SimpleGraph (Fin n)}
    (S : QueryStrategy n α) (O : GraphOracle G) (k : ℕ) :
    runTranscript S O (k + 1) =
      match S (runTranscript S O k) with
      | .inl _ => runTranscript S O k
      | .inr q => runTranscript S O k ++ [⟨q, O.answer q⟩] :=
  runTranscriptFrom_step S O k []

private theorem runStepsFrom_eq_of_runTranscriptFrom_eq {n : ℕ} {α : Type*}
    {G₁ G₂ : SimpleGraph (Fin n)} (S : QueryStrategy n α)
    (O₁ : GraphOracle G₁) (O₂ : GraphOracle G₂) :
    ∀ (k : ℕ) (h : QueryHistory n),
      runTranscriptFrom S O₁ k h = runTranscriptFrom S O₂ k h →
      runStepsFrom S O₁ k h = runStepsFrom S O₂ k h
  | 0, h, _ => by
    cases hS : S h with
    | inl a => rw [runStepsFrom_of_inl S O₁ 0 h hS, runStepsFrom_of_inl S O₂ 0 h hS]
    | inr q => rw [runStepsFrom_zero_of_inr S O₁ h hS, runStepsFrom_zero_of_inr S O₂ h hS]
  | k + 1, h, htr => by
    simp only [runTranscriptFrom] at htr
    cases hS : S h with
    | inl a =>
      rw [runStepsFrom_of_inl S O₁ _ h hS, runStepsFrom_of_inl S O₂ _ h hS]
    | inr q =>
      simp only [hS] at htr
      have hpref : ∀ {G : SimpleGraph (Fin n)} (m : ℕ) (O : GraphOracle G)
          (hist : QueryHistory n), hist <+: runTranscriptFrom S O m hist := by
        intro G m O hist
        induction m generalizing hist with
        | zero => exact List.prefix_refl _
        | succ m ihm =>
          simp only [runTranscriptFrom]
          cases S hist with
          | inl _ => exact List.prefix_refl _
          | inr q' => exact (List.prefix_append hist _).trans (ihm _)
      have hans : O₁.answer q = O₂.answer q := by
        have hp1 := hpref k O₁ (h ++ [⟨q, O₁.answer q⟩])
        have hp2 := hpref k O₂ (h ++ [⟨q, O₂.answer q⟩])
        rw [htr] at hp1
        have hlen1 : h.length < (h ++ [(⟨q, O₁.answer q⟩ : (q : GraphQuery n) ×
            graphOracleSpec n q)]).length := by simp
        have hlen2 : h.length < (h ++ [(⟨q, O₂.answer q⟩ : (q : GraphQuery n) ×
            graphOracleSpec n q)]).length := by simp
        have he1 := List.IsPrefix.getElem hp1 hlen1
        have he2 := List.IsPrefix.getElem hp2 hlen2
        have hget1 : (h ++ [(⟨q, O₁.answer q⟩ : (q : GraphQuery n) ×
            graphOracleSpec n q)])[h.length]'hlen1 = ⟨q, O₁.answer q⟩ := by simp
        have hget2 : (h ++ [(⟨q, O₂.answer q⟩ : (q : GraphQuery n) ×
            graphOracleSpec n q)])[h.length]'hlen2 = ⟨q, O₂.answer q⟩ := by simp
        have heq : (⟨q, O₁.answer q⟩ : (q : GraphQuery n) × graphOracleSpec n q) =
            ⟨q, O₂.answer q⟩ := by
          rw [← hget1, ← hget2, he1, he2]
        exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
      rw [runStepsFrom_succ_of_inr S O₁ _ h hS, runStepsFrom_succ_of_inr S O₂ _ h hS, hans]
      exact runStepsFrom_eq_of_runTranscriptFrom_eq S O₁ O₂ k (h ++ [⟨q, O₂.answer q⟩])
        (by simpa [hans] using htr)

/-- Two oracles producing the same `k`-step transcript produce the exact same `k`-step
execution result. -/
theorem runSteps_eq_of_runTranscript_eq {n : ℕ} {α : Type*}
    {G₁ G₂ : SimpleGraph (Fin n)} (S : QueryStrategy n α)
    (O₁ : GraphOracle G₁) (O₂ : GraphOracle G₂) (k : ℕ)
    (htr : runTranscript S O₁ k = runTranscript S O₂ k) :
    runSteps S O₁ k = runSteps S O₂ k := by
  rw [runSteps_eq_runStepsFrom, runSteps_eq_runStepsFrom]
  exact runStepsFrom_eq_of_runTranscriptFrom_eq S O₁ O₂ k [] htr

/-! ### Transcript State and Exact 4-Way Product Fibers -/

/-- Constraints on `(π01, π12, π20, slot)` extracted from a query history on `HardInst d`. -/
public structure TranscriptState (d : ℕ) where
  /-- Discovered edges of `π01`. -/
  D01 : Finset (PartVert d × PartVert d)
  /-- Queried non-edges of `π01`. -/
  N01 : Finset (PartVert d × PartVert d)
  /-- Discovered edges of `π12`. -/
  D12 : Finset (PartVert d × PartVert d)
  /-- Queried non-edges of `π12`. -/
  N12 : Finset (PartVert d × PartVert d)
  /-- Discovered edges of `π20`. -/
  D20 : Finset (PartVert d × PartVert d)
  /-- Queried non-edges of `π20`. -/
  N20 : Finset (PartVert d × PartVert d)
  /-- Queried neighbor slot indices at each active vertex. -/
  slotQ : (Fin 3 × PartVert d) → Finset (Fin (d + 2))
  /-- Observed unpermuted slot codes at each queried slot. -/
  slotVal : (Fin 3 × PartVert d) → Fin (d + 2) → Fin (d + 2)

/-- Empty transcript state with no constraints. -/
def TranscriptState.empty (d : ℕ) : TranscriptState d where
  D01 := ∅
  N01 := ∅
  D12 := ∅
  N12 := ∅
  D20 := ∅
  N20 := ∅
  slotQ := fun _ => ∅
  slotVal := fun _ _ => ⟨0, by omega⟩

/-- Total number of discovered cross-part edges across all three bijections. -/
def TranscriptState.totalDiscovered {d : ℕ} (ts : TranscriptState d) : ℕ :=
  ts.D01.card + ts.D12.card + ts.D20.card

/-- Equation lemma for `TranscriptState.totalDiscovered`. -/
theorem TranscriptState.totalDiscovered_eq {d : ℕ} (ts : TranscriptState d) :
    ts.totalDiscovered = ts.D01.card + ts.D12.card + ts.D20.card := by
  unfold TranscriptState.totalDiscovered
  rfl

/-- Slot permutations at active vertex `a` consistent with `ts`. -/
def slotPermsAt {d : ℕ} (ts : TranscriptState d) (a : Fin 3 × PartVert d) :
    Finset (Equiv.Perm (Fin (d + 2))) :=
  univ.filter fun τ => ∀ k ∈ ts.slotQ a, τ k = ts.slotVal a k

/-- Membership characterization for `slotPermsAt`. -/
theorem mem_slotPermsAt {d : ℕ} {ts : TranscriptState d} {a : Fin 3 × PartVert d}
    {τ : Equiv.Perm (Fin (d + 2))} :
    τ ∈ slotPermsAt ts a ↔ ∀ k ∈ ts.slotQ a, τ k = ts.slotVal a k := by
  unfold slotPermsAt
  simp

/-- All `slot` assignments consistent with `ts` (exact product `Fintype.piFinset`). -/
def slotPerms {d : ℕ} (ts : TranscriptState d) :
    Finset ((Fin 3 × PartVert d) → Equiv.Perm (Fin (d + 2))) :=
  Fintype.piFinset (slotPermsAt ts)

/-- Membership characterization for `slotPerms`. -/
theorem mem_slotPerms {d : ℕ} {ts : TranscriptState d}
    {s : (Fin 3 × PartVert d) → Equiv.Perm (Fin (d + 2))} :
    s ∈ slotPerms ts ↔ ∀ a, s a ∈ slotPermsAt ts a := by
  unfold slotPerms
  exact Fintype.mem_piFinset

/-- The exact 4-way product fiber of `HardInst d` matching `ts`. -/
def fiberSet {d : ℕ} (ts : TranscriptState d) : Finset (HardInst d) :=
  univ.filter fun I =>
    I.π01 ∈ validPerms ts.D01 ts.N01 ∧
    I.π12 ∈ validPerms ts.D12 ts.N12 ∧
    I.π20 ∈ validPerms ts.D20 ts.N20 ∧
    I.slot ∈ slotPerms ts

/-- Membership characterization for `fiberSet`. -/
theorem mem_fiberSet {d : ℕ} {ts : TranscriptState d} {I : HardInst d} :
    I ∈ fiberSet ts ↔
      I.π01 ∈ validPerms ts.D01 ts.N01 ∧
      I.π12 ∈ validPerms ts.D12 ts.N12 ∧
      I.π20 ∈ validPerms ts.D20 ts.N20 ∧
      I.slot ∈ slotPerms ts := by
  unfold fiberSet
  simp

private theorem card_hardInst_product {d : ℕ}
    (A B C : Finset (Equiv.Perm (PartVert d)))
    (S : Finset ((Fin 3 × PartVert d) → Equiv.Perm (Fin (d + 2)))) :
    (univ.filter fun I : HardInst d => I.π01 ∈ A ∧ I.π12 ∈ B ∧ I.π20 ∈ C ∧ I.slot ∈ S).card =
      A.card * B.card * C.card * S.card := by
  let P := A ×ˢ (B ×ˢ (C ×ˢ S))
  have heq : (univ.filter fun I : HardInst d =>
      I.π01 ∈ A ∧ I.π12 ∈ B ∧ I.π20 ∈ C ∧ I.slot ∈ S).card = P.card := by
    refine card_bij (fun I _ => hardInstEquiv d I) ?_ ?_ ?_
    · intro I hI
      simp only [mem_filter, mem_univ, true_and] at hI
      simp only [P, mem_product, hardInstEquiv_apply]
      exact ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2⟩
    · intro I₁ _ I₂ _ h; exact (hardInstEquiv d).injective h
    · intro t ht
      simp only [P, mem_product] at ht
      refine ⟨(hardInstEquiv d).symm t, ?_, Equiv.apply_symm_apply _ _⟩
      simp only [mem_filter, mem_univ, true_and, hardInstEquiv_symm_apply]
      exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩
  rw [heq]; simp only [P, card_product, mul_assoc]

/-- Exact cardinality formula for `fiberSet ts`. -/
theorem card_fiberSet {d : ℕ} (ts : TranscriptState d) :
    (fiberSet ts).card =
      (validPerms ts.D01 ts.N01).card * (validPerms ts.D12 ts.N12).card *
        (validPerms ts.D20 ts.N20).card * (slotPerms ts).card :=
  card_hardInst_product _ _ _ _

/-- Product-factor filtering lemma for `fiberSet` on the `π01` coordinate. -/
theorem card_fiberSet_filter_π01 {d : ℕ} (ts : TranscriptState d)
    (P : Equiv.Perm (PartVert d) → Prop) [DecidablePred P] :
    ((fiberSet ts).filter fun I => P I.π01).card =
      ((validPerms ts.D01 ts.N01).filter P).card * (validPerms ts.D12 ts.N12).card *
        (validPerms ts.D20 ts.N20).card * (slotPerms ts).card := by
  rw [← card_hardInst_product]; congr 1; ext I
  simp only [mem_filter, mem_fiberSet, mem_univ, true_and]; tauto

/-- Product-factor filtering lemma for `fiberSet` on the `π12` coordinate. -/
theorem card_fiberSet_filter_π12 {d : ℕ} (ts : TranscriptState d)
    (P : Equiv.Perm (PartVert d) → Prop) [DecidablePred P] :
    ((fiberSet ts).filter fun I => P I.π12).card =
      (validPerms ts.D01 ts.N01).card * ((validPerms ts.D12 ts.N12).filter P).card *
        (validPerms ts.D20 ts.N20).card * (slotPerms ts).card := by
  rw [← card_hardInst_product]; congr 1; ext I
  simp only [mem_filter, mem_fiberSet, mem_univ, true_and]; tauto

/-- Product-factor filtering lemma for `fiberSet` on the `π20` coordinate. -/
theorem card_fiberSet_filter_π20 {d : ℕ} (ts : TranscriptState d)
    (P : Equiv.Perm (PartVert d) → Prop) [DecidablePred P] :
    ((fiberSet ts).filter fun I => P I.π20).card =
      (validPerms ts.D01 ts.N01).card * (validPerms ts.D12 ts.N12).card *
        ((validPerms ts.D20 ts.N20).filter P).card * (slotPerms ts).card := by
  rw [← card_hardInst_product]; congr 1; ext I
  simp only [mem_filter, mem_fiberSet, mem_univ, true_and]; tauto

/-- Product-factor filtering lemma for `fiberSet` on a single active vertex's `slot a₀`. -/
theorem card_fiberSet_filter_slot {d : ℕ} (ts : TranscriptState d)
    (a₀ : Fin 3 × PartVert d) (P : Equiv.Perm (Fin (d + 2)) → Prop) [DecidablePred P] :
    ((fiberSet ts).filter fun I => P (I.slot a₀)).card * (slotPermsAt ts a₀).card =
      (fiberSet ts).card * ((slotPermsAt ts a₀).filter P).card := by
  let F : (Fin 3 × PartVert d) → Finset (Equiv.Perm (Fin (d + 2))) := fun a =>
    if a = a₀ then (slotPermsAt ts a₀).filter P else slotPermsAt ts a
  have hslot_eq : ((slotPerms ts).filter fun s => P (s a₀)) = Fintype.piFinset F := by
    ext s
    simp only [slotPerms, mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hs, hP⟩ a
      by_cases ha : a = a₀
      · subst ha; simp [F, hs a, hP]
      · simp [F, ha, hs a]
    · intro hF
      refine ⟨fun a => ?_, ?_⟩
      · have h := hF a
        by_cases ha : a = a₀
        · subst ha; simp only [F, ↓reduceIte, mem_filter] at h; exact h.1
        · simpa [F, ha] using h
      · have h := hF a₀
        simp only [F, ↓reduceIte, mem_filter] at h
        exact h.2
  have hcard_filt : ((fiberSet ts).filter fun I => P (I.slot a₀)).card =
      (validPerms ts.D01 ts.N01).card * (validPerms ts.D12 ts.N12).card *
        (validPerms ts.D20 ts.N20).card * ((slotPerms ts).filter fun s => P (s a₀)).card := by
    rw [← card_hardInst_product]; congr 1; ext I
    simp only [mem_filter, mem_fiberSet, mem_univ, true_and]; tauto
  have hpi : (Fintype.piFinset F).card * (slotPermsAt ts a₀).card =
      (slotPerms ts).card * ((slotPermsAt ts a₀).filter P).card := by
    rw [slotPerms, Fintype.card_piFinset, Fintype.card_piFinset,
      ← Finset.mul_prod_erase _ _ (mem_univ a₀), ← Finset.mul_prod_erase _ _ (mem_univ a₀)]
    have hrest : ∏ a ∈ univ.erase a₀, (F a).card = ∏ a ∈ univ.erase a₀, (slotPermsAt ts a).card :=
      prod_congr rfl fun a ha => by simp [F, ne_of_mem_erase ha]
    rw [hrest]; simp only [F, ↓reduceIte]; ring
  rw [hcard_filt, hslot_eq, card_fiberSet]
  linarith [congrArg ((validPerms ts.D01 ts.N01).card * (validPerms ts.D12 ts.N12).card *
    (validPerms ts.D20 ts.N20).card * ·) hpi]

/-! ### State Update and Exact Product Fiber Theorem -/

/-- Extract the slot code `s : Fin (d + 2)` of active neighbor `b` from active vertex `a`
(returning `none` if `b` cannot be a neighbor of `a` in any `HardInst d`). -/
noncomputable def slotCodeOfPair {d : ℕ} (a b : Fin 3 × PartVert d) : Option (Fin (d + 2)) :=
  if _h1 : a.1 = b.1 then
    if _h2 : a.2.1 = b.2.1 then
      if h3 : a.2.2 ≠ b.2.2 then
        some ⟨(Fin.exists_succAbove_eq h3.symm).choose.val,
          lt_trans (Fin.exists_succAbove_eq h3.symm).choose.isLt (by omega)⟩
      else none
    else none
  else
    if (a.1 = 0 ∧ b.1 = 1) ∨ (a.1 = 1 ∧ b.1 = 2) ∨ (a.1 = 2 ∧ b.1 = 0) then
      some ⟨d, by omega⟩
    else
      some ⟨d + 1, by omega⟩

private theorem slotCodeOfPair_hardNeighborByCode {d : ℕ} (I : HardInst d)
    (a : Fin 3 × PartVert d) (s : Fin (d + 2)) :
    slotCodeOfPair a (hardNeighborByCode I a s) = some s := by
  by_cases hs : s.val < d
  · rw [hardNeighborByCode_of_lt I a hs]
    have hne : a.2.2 ≠ a.2.2.succAbove ⟨s.val, hs⟩ := (Fin.succAbove_ne a.2.2 ⟨s.val, hs⟩).symm
    have hspec := (Fin.exists_succAbove_eq hne.symm).choose_spec
    have hk := Fin.succAbove_right_injective hspec
    simp only [slotCodeOfPair, ↓reduceDIte]
    rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact congrArg some (Fin.ext (by simp))
  · by_cases hs2 : s.val = d
    · rw [hardNeighborByCode_of_eq_d I a hs2]
      rcases a with ⟨p, x⟩
      fin_cases p <;> simp [slotCodeOfPair, Fin.ext_iff, hs2]
    · have hs3 : s.val = d + 1 := by have := s.isLt; omega
      rw [hardNeighborByCode_of_eq_succ I a hs3]
      rcases a with ⟨p, x⟩
      fin_cases p <;> simp [slotCodeOfPair, Fin.ext_iff, hs3]

/-- Record an observed cross-part edge between active vertices `a` and `b` in `ts`. -/
def insertCrossEdge {d : ℕ} (ts : TranscriptState d) (a b : Fin 3 × PartVert d) :
    TranscriptState d :=
  if a.1 = 0 ∧ b.1 = 1 then { ts with D01 := insert (a.2, b.2) ts.D01 }
  else if a.1 = 1 ∧ b.1 = 0 then { ts with D01 := insert (b.2, a.2) ts.D01 }
  else if a.1 = 1 ∧ b.1 = 2 then { ts with D12 := insert (a.2, b.2) ts.D12 }
  else if a.1 = 2 ∧ b.1 = 1 then { ts with D12 := insert (b.2, a.2) ts.D12 }
  else if a.1 = 2 ∧ b.1 = 0 then { ts with D20 := insert (a.2, b.2) ts.D20 }
  else if a.1 = 0 ∧ b.1 = 2 then { ts with D20 := insert (b.2, a.2) ts.D20 }
  else ts

/-- Record an observed cross-part non-edge between active vertices `a` and `b` in `ts`. -/
def insertCrossNonEdge {d : ℕ} (ts : TranscriptState d) (a b : Fin 3 × PartVert d) :
    TranscriptState d :=
  if a.1 = 0 ∧ b.1 = 1 then { ts with N01 := insert (a.2, b.2) ts.N01 }
  else if a.1 = 1 ∧ b.1 = 0 then { ts with N01 := insert (b.2, a.2) ts.N01 }
  else if a.1 = 1 ∧ b.1 = 2 then { ts with N12 := insert (a.2, b.2) ts.N12 }
  else if a.1 = 2 ∧ b.1 = 1 then { ts with N12 := insert (b.2, a.2) ts.N12 }
  else if a.1 = 2 ∧ b.1 = 0 then { ts with N20 := insert (a.2, b.2) ts.N20 }
  else if a.1 = 0 ∧ b.1 = 2 then { ts with N20 := insert (b.2, a.2) ts.N20 }
  else ts

private theorem insertCrossEdge_slotQ {d : ℕ} (ts : TranscriptState d) (a b : Fin 3 × PartVert d) :
    (insertCrossEdge ts a b).slotQ = ts.slotQ := by
  unfold insertCrossEdge; split_ifs <;> rfl

private theorem insertCrossNonEdge_slotQ {d : ℕ} (ts : TranscriptState d)
    (a b : Fin 3 × PartVert d) :
    (insertCrossNonEdge ts a b).slotQ = ts.slotQ := by
  unfold insertCrossNonEdge; split_ifs <;> rfl

private theorem insertCrossEdge_N {d : ℕ} (ts : TranscriptState d) (a b : Fin 3 × PartVert d) :
    (insertCrossEdge ts a b).N01 = ts.N01 ∧ (insertCrossEdge ts a b).N12 = ts.N12 ∧
      (insertCrossEdge ts a b).N20 = ts.N20 := by
  unfold insertCrossEdge; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

private theorem insertCrossNonEdge_D {d : ℕ} (ts : TranscriptState d) (a b : Fin 3 × PartVert d) :
    (insertCrossNonEdge ts a b).D01 = ts.D01 ∧ (insertCrossNonEdge ts a b).D12 = ts.D12 ∧
      (insertCrossNonEdge ts a b).D20 = ts.D20 := by
  unfold insertCrossNonEdge; split_ifs <;> exact ⟨rfl, rfl, rfl⟩

/-- Update a `TranscriptState d` with one observed `(query, answer)` pair. -/
noncomputable def updateState {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n)
    (ts : TranscriptState d) (step : (q : GraphQuery n) × graphOracleSpec n q) :
    TranscriptState d :=
  match step with
  | ⟨.pair u v, ans⟩ =>
    match decodeVert h3m u, decodeVert h3m v with
    | some a, some b =>
      match ans with
      | true => insertCrossEdge ts a b
      | false => insertCrossNonEdge ts a b
    | _, _ => ts
  | ⟨.neighbor v j, ans⟩ =>
    match decodeVert h3m v with
    | none => ts
    | some a =>
      if hj : j.val < d + 2 then
        match ans with
        | none => ts
        | some w =>
          match decodeVert h3m w with
          | none => ts
          | some b =>
            match slotCodeOfPair a b with
            | none => ts
            | some s =>
              let j' : Fin (d + 2) := ⟨j.val, hj⟩
              let ts1 : TranscriptState d :=
                { ts with
                  slotQ := Function.update ts.slotQ a (insert j' (ts.slotQ a))
                  slotVal := Function.update ts.slotVal a (Function.update (ts.slotVal a) j' s) }
              insertCrossEdge ts1 a b
      else ts

/-- Fold `updateState` over an entire query history `H`. -/
noncomputable def stateOfHistory {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n)
    (H : QueryHistory n) : TranscriptState d :=
  H.foldl (updateState h3m) (TranscriptState.empty d)

/-- The state of an empty history has zero discovered edges. -/
theorem stateOfHistory_nil_D {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) :
    (stateOfHistory h3m []).D01 = ∅ ∧ (stateOfHistory h3m []).D12 = ∅ ∧
      (stateOfHistory h3m []).D20 = ∅ := by
  simp [stateOfHistory, TranscriptState.empty]

private theorem mem_validPerms_insert_D {α : Type*} [Fintype α] [DecidableEq α]
    {D N : Finset (α × α)} {e : α × α} {σ : Equiv.Perm α} :
    σ ∈ validPerms (insert e D) N ↔ σ ∈ validPerms D N ∧ σ e.1 = e.2 := by
  simp only [mem_validPerms, mem_insert, forall_eq_or_imp]; tauto

private theorem mem_validPerms_insert_N {α : Type*} [Fintype α] [DecidableEq α]
    {D N : Finset (α × α)} {e : α × α} {σ : Equiv.Perm α} :
    σ ∈ validPerms D (insert e N) ↔ σ ∈ validPerms D N ∧ σ e.1 ≠ e.2 := by
  simp only [mem_validPerms, mem_insert, forall_eq_or_imp]; tauto

private theorem mem_fiberSet_updateState_iff {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n)
    (ts : TranscriptState d) (I₀ I : HardInst d) (q : GraphQuery n)
    (hI₀ : I₀ ∈ fiberSet ts) :
    I ∈ fiberSet (updateState h3m ts ⟨q, (hardOracle h3m I₀).answer q⟩) ↔
      I ∈ fiberSet ts ∧ (hardOracle h3m I).answer q = (hardOracle h3m I₀).answer q := by
  have h1 : ∀ {A B C D E : Prop}, (A ∧ E ∧ B ∧ C ∧ D) ↔ (A ∧ B ∧ C ∧ D ∧ E) :=
    fun {_ _ _ _ _} => ⟨fun h => ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h.2.1⟩,
      fun h => ⟨h.1, h.2.2.2.2, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩
  have h2 : ∀ {A B C D E : Prop}, (A ∧ B ∧ E ∧ C ∧ D) ↔ (A ∧ B ∧ C ∧ D ∧ E) :=
    fun {_ _ _ _ _} => ⟨fun h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2, h.2.2.1⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.2.2, h.2.2.1, h.2.2.2.1⟩⟩
  have h3 : ∀ {A B C D E : Prop}, (A ∧ B ∧ C ∧ E ∧ D) ↔ (A ∧ B ∧ C ∧ D ∧ E) :=
    fun {_ _ _ _ _} => ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2, h.2.2.2.1⟩⟩
  have h1s : ∀ {A B C D E F : Prop},
      (A ∧ E ∧ B ∧ C ∧ D ∧ F) ↔ (A ∧ B ∧ C ∧ D ∧ F ∧ E) :=
    fun {_ _ _ _ _ _} => ⟨fun h => ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.1⟩,
      fun h => ⟨h.1, h.2.2.2.2.2, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩⟩
  have h2s : ∀ {A B C D E F : Prop},
      (A ∧ B ∧ E ∧ C ∧ D ∧ F) ↔ (A ∧ B ∧ C ∧ D ∧ F ∧ E) :=
    fun {_ _ _ _ _ _} => ⟨fun h => ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.1⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.2.2.2, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩⟩
  have h3s : ∀ {A B C D E F : Prop},
      (A ∧ B ∧ C ∧ E ∧ D ∧ F) ↔ (A ∧ B ∧ C ∧ D ∧ F ∧ E) :=
    fun {_ _ _ _ _ _} => ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.2.1⟩,
      fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.1, h.2.2.2.2.1⟩⟩
  cases q with
  | pair u v =>
    have hans_eq : ∀ (J : HardInst d),
        (hardOracle h3m J).answer (.pair u v) = true ↔ (hardGraph h3m J).Adj u v :=
      fun J => GraphOracle.answer_pair_eq_true_iff _ u v
    have hbool_eq : (hardOracle h3m I).answer (.pair u v) =
        (hardOracle h3m I₀).answer (.pair u v) ↔
        ((hardGraph h3m I).Adj u v ↔ (hardGraph h3m I₀).Adj u v) := by
      rw [← hans_eq I, ← hans_eq I₀]
      cases (hardOracle h3m I).answer (.pair u v) <;>
      cases (hardOracle h3m I₀).answer (.pair u v) <;> simp <;> rfl
    rw [hbool_eq, hardGraph_adj_iff, hardGraph_adj_iff]
    cases hu : decodeVert h3m u with
    | none => simp [updateState, hu]
    | some a =>
      cases hv : decodeVert h3m v with
      | none => simp [updateState, hu, hv]
      | some b =>
        rcases a with ⟨pa, xa⟩
        rcases b with ⟨pb, xb⟩
        cases h0 : (hardOracle h3m I₀).answer (.pair u v) with
        | true =>
          have hadj₀ : hardAdjActive I₀ (pa, xa) (pb, xb) := by
            have := (hans_eq I₀).mp h0
            rwa [hardGraph_adj_iff, hu, hv] at this
          fin_cases pa <;> fin_cases pb <;>
            simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
              updateState, insertCrossEdge, hu, hv, mem_fiberSet, mem_validPerms_insert_D,
              hardAdjActive_iff, and_self, and_false, false_and, ↓reduceIte, or_false, false_or,
              true_and, and_true, and_assoc] at hadj₀ ⊢ <;>
            (simp only [hadj₀, iff_true];
             first | exact h1 | exact h2 | exact h3)
        | false =>
          have hnadj₀ : ¬ hardAdjActive I₀ (pa, xa) (pb, xb) := by
            intro h
            have := (hans_eq I₀).mpr (by rw [hardGraph_adj_iff, hu, hv]; exact h)
            rw [h0] at this; cases this
          fin_cases pa <;> fin_cases pb <;>
            simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq,
              updateState, insertCrossNonEdge, hu, hv, mem_fiberSet, mem_validPerms_insert_N,
              hardAdjActive_iff, and_self, and_false, false_and, ↓reduceIte, or_false, false_or,
              true_and, and_true, and_assoc] at hnadj₀ ⊢ <;>
            (simp only [hnadj₀, iff_false];
             first | exact h1 | exact h2 | exact h3)
  | neighbor v j =>
    rw [hardOracle_answer_neighbor, hardOracle_answer_neighbor]
    cases hv : decodeVert h3m v with
    | none => simp only [updateState, hv]; exact ⟨fun h => ⟨h, rfl⟩, And.left⟩
    | some a =>
      by_cases hj : j.val < d + 2
      · let j' : Fin (d + 2) := ⟨j.val, hj⟩
        let s₀ : Fin (d + 2) := I₀.slot a j'
        let b₀ : Fin 3 × PartVert d := hardNeighborByCode I₀ a s₀
        have hcode : slotCodeOfPair a b₀ = some s₀ := slotCodeOfPair_hardNeighborByCode I₀ a s₀
        have hslot_update : ∀ (D01' D12' D20' : Finset (PartVert d × PartVert d)) (J : HardInst d),
            J.slot ∈ slotPerms { ts with
              D01 := D01', D12 := D12', D20 := D20'
              slotQ := Function.update ts.slotQ a (insert j' (ts.slotQ a))
              slotVal := Function.update ts.slotVal a (Function.update (ts.slotVal a) j' s₀) } ↔
            J.slot ∈ slotPerms ts ∧ J.slot a j' = s₀ := by
          intro _ _ _ J
          simp only [mem_slotPerms, mem_slotPermsAt]
          constructor
          · intro h
            refine ⟨fun x k hk => ?_, ?_⟩
            · by_cases hxa : x = a
              · subst hxa
                have hk' := h x k (by simp [hk])
                by_cases hkj : k = j'
                · subst hkj
                  have hI₀s : I₀.slot x j' = ts.slotVal x j' := by
                    rw [mem_fiberSet, mem_slotPerms] at hI₀
                    exact (mem_slotPermsAt.mp (hI₀.2.2.2 x)) j' hk
                  simpa [s₀, j', hI₀s] using hk'
                · simpa [hkj] using hk'
              · simpa [hxa] using h x k (by simpa [hxa] using hk)
            · simpa using h a j' (by simp)
          · rintro ⟨h, hJj'⟩ x k hk
            by_cases hxa : x = a
            · subst hxa
              simp only [Function.update_self, mem_insert] at hk ⊢
              rcases hk with rfl | hk'
              · simpa using hJj'
              · by_cases hkj : k = j'
                · subst hkj; simpa using hJj'
                · simpa [hkj] using h x k hk'
            · simp only [Function.update_of_ne hxa] at hk ⊢
              exact h x k hk
        simp only [hj, ↓reduceDIte]
        change I ∈ fiberSet (updateState h3m ts ⟨.neighbor v j, some (activeVert h3m b₀)⟩) ↔
          I ∈ fiberSet ts ∧ some (activeVert h3m (hardNeighborByCode I a (I.slot a j'))) =
            some (activeVert h3m b₀)
        have hopt : (some (activeVert h3m (hardNeighborByCode I a (I.slot a j'))) =
            some (activeVert h3m b₀)) ↔ hardNeighborByCode I a (I.slot a j') = b₀ := by
          simp
        rw [hopt]
        have hupd : updateState h3m ts ⟨.neighbor v j, some (activeVert h3m b₀)⟩ =
            insertCrossEdge
              { ts with
                slotQ := Function.update ts.slotQ a (insert j' (ts.slotQ a))
                slotVal := Function.update ts.slotVal a (Function.update (ts.slotVal a) j' s₀) }
              a b₀ := by
          simp [updateState, hv, hj, decodeVert_activeVert, hcode, j']
        rw [hupd]
        have hslot_eq : ∀ {x : Fin 3 × PartVert d},
            hardNeighborByCode I a (I.slot a j') = x →
            slotCodeOfPair a x = some s₀ → I.slot a j' = s₀ := by
          intro x heq hsc
          have h := congrArg (slotCodeOfPair a) heq
          rw [slotCodeOfPair_hardNeighborByCode, hsc] at h
          exact Option.some.inj h
        by_cases hs : s₀.val < d
        · have hb₀ := hardNeighborByCode_of_lt I₀ a hs
          have hmatch : hardNeighborByCode I a (I.slot a j') = b₀ ↔ I.slot a j' = s₀ :=
            ⟨fun heq => hslot_eq heq hcode,
             fun hseq => by rw [hseq, hardNeighborByCode_of_lt I _ hs, ← hb₀]⟩
          rw [hmatch]
          rcases a with ⟨pa, xa⟩
          rcases (show pa = 0 ∨ pa = 1 ∨ pa = 2 by fin_cases pa <;> decide) with rfl | rfl | rfl <;>
            simp [b₀, hb₀, insertCrossEdge, mem_fiberSet, hslot_update, and_assoc]
        · by_cases hs2 : s₀.val = d
          · have hb₀ := hardNeighborByCode_of_eq_d I₀ a hs2
            rcases a with ⟨pa, xa⟩
            have hm_d : ∀ (pb : Fin 3) (π π₀ : Equiv.Perm (PartVert d)),
                b₀ = (pb, π₀ xa) →
                hardNeighborByCode I (pa, xa) s₀ = (pb, π xa) →
                (hardNeighborByCode I (pa, xa) (I.slot (pa, xa) j') = b₀ ↔
                  I.slot (pa, xa) j' = s₀ ∧ π xa = π₀ xa) := by
              intro pb π π₀ hb hI
              refine ⟨fun heq => ⟨hslot_eq heq hcode, ?_⟩, fun ⟨hs, hπ⟩ => by rw [hs, hI, hb, hπ]⟩
              have hseq := hslot_eq heq hcode
              rw [hseq, hI, hb] at heq; exact (Prod.mk.inj heq).2
            rcases (show pa = 0 ∨ pa = 1 ∨ pa = 2 by fin_cases pa <;> decide) with rfl | rfl | rfl
            · have hb0' : b₀ = (1, I₀.π01 xa) := hb₀
              rw [hm_d 1 I.π01 I₀.π01 hb0' (hardNeighborByCode_of_eq_d I (0, xa) hs2)]
              simp only [hb0', insertCrossEdge, and_self, ↓reduceIte, mem_fiberSet,
                mem_validPerms_insert_D, hslot_update, and_assoc]; exact h1s
            · have hb0' : b₀ = (2, I₀.π12 xa) := hb₀
              rw [hm_d 2 I.π12 I₀.π12 hb0' (hardNeighborByCode_of_eq_d I (1, xa) hs2)]
              simp only [hb0', insertCrossEdge, Fin.reduceEq, and_self, and_false,
                ↓reduceIte, mem_fiberSet, mem_validPerms_insert_D, hslot_update, and_assoc]
              exact h2s
            · have hb0' : b₀ = (0, I₀.π20 xa) := hb₀
              rw [hm_d 0 I.π20 I₀.π20 hb0' (hardNeighborByCode_of_eq_d I (2, xa) hs2)]
              simp only [hb0', insertCrossEdge, Fin.reduceEq, and_self, and_false, false_and,
                ↓reduceIte, mem_fiberSet, mem_validPerms_insert_D, hslot_update, and_assoc]
              exact h3s
          · have hs3 : s₀.val = d + 1 := by have := s₀.isLt; omega
            have hb₀ := hardNeighborByCode_of_eq_succ I₀ a hs3
            rcases a with ⟨pa, xa⟩
            have hm_s : ∀ (pb : Fin 3) (π π₀ : Equiv.Perm (PartVert d)),
                b₀ = (pb, π₀.symm xa) →
                hardNeighborByCode I (pa, xa) s₀ = (pb, π.symm xa) →
                (hardNeighborByCode I (pa, xa) (I.slot (pa, xa) j') = b₀ ↔
                  I.slot (pa, xa) j' = s₀ ∧ π (π₀.symm xa) = xa) := by
              intro pb π π₀ hb hI
              refine ⟨fun heq => ⟨hslot_eq heq hcode, ?_⟩, fun ⟨hs, hπ⟩ => by
                rw [hs, hI, hb]; exact Prod.ext rfl (π.injective (by simpa using hπ.symm))⟩
              have hseq := hslot_eq heq hcode
              rw [hseq, hI, hb] at heq; rw [← (Prod.mk.inj heq).2, Equiv.apply_symm_apply]
            rcases (show pa = 0 ∨ pa = 1 ∨ pa = 2 by fin_cases pa <;> decide) with rfl | rfl | rfl
            · have hb0' : b₀ = (2, I₀.π20.symm xa) := hb₀
              rw [hm_s 2 I.π20 I₀.π20 hb0' (hardNeighborByCode_of_eq_succ I (0, xa) hs3)]
              simp only [hb0', insertCrossEdge, Fin.reduceEq, and_self, and_false, false_and,
                ↓reduceIte, mem_fiberSet, mem_validPerms_insert_D, hslot_update, and_assoc]
              exact h3s
            · have hb0' : b₀ = (0, I₀.π01.symm xa) := hb₀
              rw [hm_s 0 I.π01 I₀.π01 hb0' (hardNeighborByCode_of_eq_succ I (1, xa) hs3)]
              simp only [hb0', insertCrossEdge, Fin.reduceEq, and_self,
                ↓reduceIte, mem_fiberSet, mem_validPerms_insert_D, hslot_update, and_assoc]
              exact h1s
            · have hb0' : b₀ = (1, I₀.π12.symm xa) := hb₀
              rw [hm_s 1 I.π12 I₀.π12 hb0' (hardNeighborByCode_of_eq_succ I (2, xa) hs3)]
              simp only [hb0', insertCrossEdge, Fin.reduceEq, and_self, false_and,
                ↓reduceIte, mem_fiberSet, mem_validPerms_insert_D, hslot_update, and_assoc]
              exact h2s
      · simp only [updateState, hv, hj, ↓reduceDIte]; exact ⟨fun h => ⟨h, rfl⟩, And.left⟩

private theorem runTranscriptFrom_length_eq_of_inr {n : ℕ} {α : Type*}
    {G : SimpleGraph (Fin n)} (S : QueryStrategy n α) (O : GraphOracle G) :
    ∀ (m : ℕ) (hist : QueryHistory n),
      (∃ q', S (runTranscriptFrom S O m hist) = .inr q') →
      (runTranscriptFrom S O m hist).length = hist.length + m
  | 0, hist, _ => by simp [runTranscriptFrom]
  | m + 1, hist, hq => by
    simp only [runTranscriptFrom] at hq ⊢
    cases hSh : S hist with
    | inl _ =>
      simp only [hSh] at hq
      rcases hq with ⟨_, hq'⟩
      cases hq'
    | inr q0 =>
      simp only [hSh] at hq ⊢
      have := runTranscriptFrom_length_eq_of_inr S O m (hist ++ [⟨q0, O.answer q0⟩]) hq
      simp only [List.length_append, List.length_singleton] at this
      omega

/-- **Exact Product Fiber Theorem**: two instances produce the same `k`-step transcript under
`S` if and only if the second belongs to the product fiber `fiberSet` of the first's transcript
state. -/
theorem runTranscript_eq_iff_mem_fiberSet {n d : ℕ} {α : Type*}
    (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (S : QueryStrategy n α)
    (k : ℕ) (I₀ I : HardInst d) :
    runTranscript S (hardOracle h3m I) k = runTranscript S (hardOracle h3m I₀) k ↔
      I ∈ fiberSet (stateOfHistory h3m (runTranscript S (hardOracle h3m I₀) k)) := by
  induction k generalizing I with
  | zero =>
    simp [runTranscript, runTranscriptFrom, stateOfHistory, TranscriptState.empty,
      mem_fiberSet, mem_validPerms, mem_slotPerms, mem_slotPermsAt]
  | succ k ih =>
    have hI₀_mem : I₀ ∈ fiberSet (stateOfHistory h3m (runTranscript S (hardOracle h3m I₀) k)) :=
      (ih I₀).mp rfl
    rw [runTranscript_succ S (hardOracle h3m I₀) k]
    cases hS : S (runTranscript S (hardOracle h3m I₀) k) with
    | inl a =>
      constructor
      · intro h
        rw [runTranscript_succ S (hardOracle h3m I) k] at h
        cases hSI : S (runTranscript S (hardOracle h3m I) k) with
        | inl _ =>
          simp only [hSI] at h
          exact (ih I).mp h
        | inr q =>
          simp only [hSI] at h
          have hk1 : (runTranscript S (hardOracle h3m I) k).length = k := by
            simpa [runTranscript] using
              runTranscriptFrom_length_eq_of_inr S (hardOracle h3m I) k [] ⟨q, hSI⟩
          have hk2 : (runTranscript S (hardOracle h3m I₀) k).length ≤ k :=
            runTranscript_length_le S (hardOracle h3m I₀) k
          have hlen := congrArg List.length h
          simp only [List.length_append, List.length_singleton] at hlen
          omega
      · intro hmem
        have hprev : runTranscript S (hardOracle h3m I) k =
            runTranscript S (hardOracle h3m I₀) k := (ih I).mpr hmem
        rw [runTranscript_succ S (hardOracle h3m I) k, hprev, hS]
    | inr q =>
      have hfold : stateOfHistory h3m
          (runTranscript S (hardOracle h3m I₀) k ++ [⟨q, (hardOracle h3m I₀).answer q⟩]) =
          updateState h3m (stateOfHistory h3m (runTranscript S (hardOracle h3m I₀) k))
            ⟨q, (hardOracle h3m I₀).answer q⟩ := by
        simp [stateOfHistory, List.foldl_append]
      rw [hfold, mem_fiberSet_updateState_iff h3m _ I₀ I q hI₀_mem, ← ih I]
      constructor
      · intro h
        have hk0 : (runTranscript S (hardOracle h3m I₀) k).length = k := by
          simpa [runTranscript] using
            runTranscriptFrom_length_eq_of_inr S (hardOracle h3m I₀) k [] ⟨q, hS⟩
        rw [runTranscript_succ S (hardOracle h3m I) k] at h
        cases hSI : S (runTranscript S (hardOracle h3m I) k) with
        | inl _ =>
          simp only [hSI] at h
          have hlen := congrArg List.length h
          simp only [List.length_append, List.length_singleton, hk0] at hlen
          have hle := runTranscript_length_le S (hardOracle h3m I) k
          omega
        | inr q' =>
          simp only [hSI] at h
          have hpref : runTranscript S (hardOracle h3m I) k =
              runTranscript S (hardOracle h3m I₀) k ∧
              (⟨q', (hardOracle h3m I).answer q'⟩ : (q : GraphQuery n) × graphOracleSpec n q) =
              ⟨q, (hardOracle h3m I₀).answer q⟩ := by
            have := List.append_inj_right' h rfl
            exact ⟨List.append_inj_left' h rfl, List.singleton_inj.mp this⟩
          refine ⟨hpref.1, ?_⟩
          have hqq : q' = q := by
            rw [hpref.1, hS] at hSI
            exact (Sum.inr.inj hSI).symm
          subst hqq
          exact eq_of_heq (Sigma.mk.inj_iff.mp hpref.2).2
      · rintro ⟨hprev, hans⟩
        rw [runTranscript_succ S (hardOracle h3m I) k, hprev, hS]
        dsimp only
        rw [hans]

/-! ### Budget Counts and Monotonicity -/

private theorem card_updateState_N_le {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n)
    (ts : TranscriptState d) (step : (q : GraphQuery n) × graphOracleSpec n q) :
    (updateState h3m ts step).N01.card + (updateState h3m ts step).N12.card +
      (updateState h3m ts step).N20.card ≤
      ts.N01.card + ts.N12.card + ts.N20.card + 1 := by
  rcases step with ⟨q, ans⟩
  cases q with
  | pair u v =>
    cases hu : decodeVert h3m u with
    | none => simp [updateState, hu]
    | some a =>
      cases hv : decodeVert h3m v with
      | none => simp [updateState, hu, hv]
      | some b =>
        cases ans with
        | true =>
          have hN := insertCrossEdge_N ts a b
          simp only [updateState, hu, hv, hN.1, hN.2.1, hN.2.2]; omega
        | false =>
          simp only [updateState, hu, hv, insertCrossNonEdge]
          split_ifs <;>
            (try dsimp only [];
             have := card_insert_le (a := (a.2, b.2)) (s := ts.N01);
             have := card_insert_le (a := (b.2, a.2)) (s := ts.N01);
             have := card_insert_le (a := (a.2, b.2)) (s := ts.N12);
             have := card_insert_le (a := (b.2, a.2)) (s := ts.N12);
             have := card_insert_le (a := (a.2, b.2)) (s := ts.N20);
             have := card_insert_le (a := (b.2, a.2)) (s := ts.N20); omega)
  | neighbor v j =>
    cases hv : decodeVert h3m v with
    | none => simp [updateState, hv]
    | some a =>
      by_cases hj : j.val < d + 2
      · cases ans with
        | none => simp [updateState, hv, hj]
        | some w =>
          cases hw : decodeVert h3m w with
          | none => simp [updateState, hv, hj, hw]
          | some b =>
            cases hs : slotCodeOfPair a b with
            | none => simp [updateState, hv, hj, hw, hs]
            | some s =>
              simp only [updateState, hv, hj, ↓reduceDIte, hw, hs]
              have hN := insertCrossEdge_N
                { ts with
                  slotQ := Function.update ts.slotQ a (insert ⟨j.val, hj⟩ (ts.slotQ a))
                  slotVal := Function.update ts.slotVal a
                    (Function.update (ts.slotVal a) ⟨j.val, hj⟩ s) } a b
              simp only [hN.1, hN.2.1, hN.2.2]; omega
      · simp [updateState, hv, hj]

/-- Total number of recorded non-edges in `stateOfHistory h3m H` is at most `H.length`. -/
theorem stateOfHistory_N_card_le {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n)
    (H : QueryHistory n) :
    (stateOfHistory h3m H).N01.card + (stateOfHistory h3m H).N12.card +
      (stateOfHistory h3m H).N20.card ≤ H.length := by
  suffices ∀ (ts : TranscriptState d) (L : QueryHistory n),
      (L.foldl (updateState h3m) ts).N01.card + (L.foldl (updateState h3m) ts).N12.card +
        (L.foldl (updateState h3m) ts).N20.card ≤
        ts.N01.card + ts.N12.card + ts.N20.card + L.length by
    simpa [stateOfHistory, TranscriptState.empty] using this (TranscriptState.empty d) H
  intro ts L
  induction L generalizing ts with
  | nil => simp
  | cons step rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (updateState h3m ts step)
    have h2 := card_updateState_N_le h3m ts step
    omega

/-- Total number of recorded neighbor slot queries across all active vertices is at most
`H.length`. -/
theorem stateOfHistory_slotQ_sum_le {n d : ℕ} (h3m : 3 * ((d + 2) * (d + 1)) ≤ n)
    (H : QueryHistory n) :
    ∑ a : Fin 3 × PartVert d, ((stateOfHistory h3m H).slotQ a).card ≤ H.length := by
  have hstep_slot : ∀ (ts : TranscriptState d) (st : (q : GraphQuery n) × graphOracleSpec n q),
      ∑ a, ((updateState h3m ts st).slotQ a).card ≤ (∑ a, (ts.slotQ a).card) + 1 := by
    intro ts st
    rcases st with ⟨q, ans⟩
    cases q with
    | pair u v =>
      cases hu : decodeVert h3m u with
      | none => simp [updateState, hu]
      | some a =>
        cases hv : decodeVert h3m v with
        | none => simp [updateState, hu, hv]
        | some b =>
          cases ans <;>
            simp [updateState, hu, hv, insertCrossEdge_slotQ, insertCrossNonEdge_slotQ]
    | neighbor v j =>
      cases hv : decodeVert h3m v with
      | none => simp [updateState, hv]
      | some a =>
        by_cases hj : j.val < d + 2
        · cases ans with
          | none => simp [updateState, hv, hj]
          | some w =>
            cases hw : decodeVert h3m w with
            | none => simp [updateState, hv, hj, hw]
            | some b =>
              cases hs : slotCodeOfPair a b with
              | none => simp [updateState, hv, hj, hw, hs]
              | some s =>
                simp only [updateState, hv, hj, ↓reduceDIte, hw, hs, insertCrossEdge_slotQ]
                rw [← Finset.add_sum_erase _ _ (mem_univ a),
                  ← Finset.add_sum_erase _ _ (mem_univ a)]
                have hrest : ∑ x ∈ univ.erase a,
                    (Function.update ts.slotQ a (insert ⟨j.val, hj⟩ (ts.slotQ a)) x).card =
                    ∑ x ∈ univ.erase a, (ts.slotQ x).card :=
                  sum_congr rfl fun x hx => by simp [ne_of_mem_erase hx]
                rw [hrest, Function.update_self]
                have := card_insert_le ⟨j.val, hj⟩ (ts.slotQ a)
                omega
        · simp [updateState, hv, hj]
  suffices ∀ (ts : TranscriptState d) (L : QueryHistory n),
      ∑ a, ((L.foldl (updateState h3m) ts).slotQ a).card ≤
        (∑ a, (ts.slotQ a).card) + L.length by
    simpa [stateOfHistory, TranscriptState.empty] using this (TranscriptState.empty d) H
  intro ts L
  induction L generalizing ts with
  | nil => simp
  | cons st rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (updateState h3m ts st)
    have h2 := hstep_slot ts st
    omega

/-- Monotonicity of `slotQ`, `N*`, and `D*` along increasing transcript lengths. -/
theorem stateOfHistory_runTranscript_mono {n d : ℕ} {α : Type*}
    (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (S : QueryStrategy n α) (I : HardInst d)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    let ts₁ := stateOfHistory h3m (runTranscript S (hardOracle h3m I) k₁)
    let ts₂ := stateOfHistory h3m (runTranscript S (hardOracle h3m I) k₂)
    (∀ a, ts₁.slotQ a ⊆ ts₂.slotQ a) ∧
    ts₁.N01 ⊆ ts₂.N01 ∧ ts₁.N12 ⊆ ts₂.N12 ∧ ts₁.N20 ⊆ ts₂.N20 ∧
    ts₁.D01 ⊆ ts₂.D01 ∧ ts₁.D12 ⊆ ts₂.D12 ∧ ts₁.D20 ⊆ ts₂.D20 := by
  have hfold : ∀ (ts : TranscriptState d) (st : (q : GraphQuery n) × graphOracleSpec n q),
      (∀ a, ts.slotQ a ⊆ (updateState h3m ts st).slotQ a) ∧
      ts.N01 ⊆ (updateState h3m ts st).N01 ∧ ts.N12 ⊆ (updateState h3m ts st).N12 ∧
      ts.N20 ⊆ (updateState h3m ts st).N20 ∧ ts.D01 ⊆ (updateState h3m ts st).D01 ∧
      ts.D12 ⊆ (updateState h3m ts st).D12 ∧ ts.D20 ⊆ (updateState h3m ts st).D20 := by
    intro ts st
    rcases st with ⟨q, ans⟩
    cases q with
    | pair u v =>
      cases hu : decodeVert h3m u with
      | none => simp [updateState, hu]
      | some a =>
        cases hv : decodeVert h3m v with
        | none => simp [updateState, hu, hv]
        | some b =>
          cases ans <;>
            simp only [updateState, hu, hv, insertCrossEdge, insertCrossNonEdge] <;>
            split_ifs <;> simp [subset_insert]
    | neighbor v j =>
      cases hv : decodeVert h3m v with
      | none => simp [updateState, hv]
      | some a =>
        by_cases hj : j.val < d + 2
        · cases ans with
          | none => simp [updateState, hv, hj]
          | some w =>
            cases hw : decodeVert h3m w with
            | none => simp [updateState, hv, hj, hw]
            | some b =>
              cases hs : slotCodeOfPair a b with
              | none => simp [updateState, hv, hj, hw, hs]
              | some s =>
                have hsq : ∀ x, ts.slotQ x ⊆
                    Function.update ts.slotQ a (insert ⟨j.val, hj⟩ (ts.slotQ a)) x := by
                  intro x
                  by_cases hx : x = a
                  · subst hx; simp [subset_insert]
                  · simp [hx]
                simp only [updateState, hv, hj, ↓reduceDIte, hw, hs, insertCrossEdge]
                split_ifs <;> simp [hsq, subset_insert]
        · simp [updateState, hv, hj]
  induction k₂, hle using Nat.le_induction with
  | base =>
    exact ⟨fun _ => Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
      Subset.rfl, Subset.rfl, Subset.rfl⟩
  | succ k _ ih =>
    have hstep :
        let ts₁ := stateOfHistory h3m (runTranscript S (hardOracle h3m I) k)
        let ts₂ := stateOfHistory h3m (runTranscript S (hardOracle h3m I) (k + 1))
        (∀ a, ts₁.slotQ a ⊆ ts₂.slotQ a) ∧
        ts₁.N01 ⊆ ts₂.N01 ∧ ts₁.N12 ⊆ ts₂.N12 ∧ ts₁.N20 ⊆ ts₂.N20 ∧
        ts₁.D01 ⊆ ts₂.D01 ∧ ts₁.D12 ⊆ ts₂.D12 ∧ ts₁.D20 ⊆ ts₂.D20 := by
      dsimp only
      rw [runTranscript_succ S (hardOracle h3m I) k]
      cases S (runTranscript S (hardOracle h3m I) k) with
      | inl _ => exact ⟨fun _ => Subset.rfl, Subset.rfl, Subset.rfl, Subset.rfl,
          Subset.rfl, Subset.rfl, Subset.rfl⟩
      | inr q =>
        simp only [stateOfHistory, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact hfold _ _
    exact ⟨fun a => (ih.1 a).trans (hstep.1 a), ih.2.1.trans hstep.2.1,
      ih.2.2.1.trans hstep.2.2.1, ih.2.2.2.1.trans hstep.2.2.2.1,
      ih.2.2.2.2.1.trans hstep.2.2.2.2.1, ih.2.2.2.2.2.1.trans hstep.2.2.2.2.2.1,
      ih.2.2.2.2.2.2.trans hstep.2.2.2.2.2.2⟩

/-! ### Light Discovery Predicates and Clean-Edge Step Accounting -/

/-- Indicator for whether step `k` of `S` on `I` makes a "light" hidden-slot neighbor discovery
(an unqueried slot of an active vertex with `< (d + 2) / 2` previously queried slots that
lands on a hidden cross-part neighbor `d ≤ slot a j`). -/
noncomputable def isLightNbrHit {n d : ℕ} {α : Type*}
    (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (S : QueryStrategy n α)
    (k : ℕ) (I : HardInst d) : Prop :=
  let H := runTranscript S (hardOracle h3m I) k
  let ts := stateOfHistory h3m H
  match S H with
  | .inr (.neighbor v j) =>
    match decodeVert h3m v with
    | some a =>
      if hj : j.val < d + 2 then
        let j' : Fin (d + 2) := ⟨j.val, hj⟩
        j' ∉ ts.slotQ a ∧ (ts.slotQ a).card < (d + 2) / 2 ∧ d ≤ (I.slot a j').val
      else False
    | none => False
  | _ => False

/-- Semantic characterization of `isLightNbrHit`. -/
theorem isLightNbrHit_iff {n d : ℕ} {α : Type*}
    (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (S : QueryStrategy n α) (k : ℕ) (I : HardInst d) :
    isLightNbrHit h3m S k I ↔
      ∃ (v : Fin n) (j : Fin n) (a : Fin 3 × PartVert d) (hj : j.val < d + 2),
        S (runTranscript S (hardOracle h3m I) k) = .inr (.neighbor v j) ∧
        decodeVert h3m v = some a ∧
        let ts := stateOfHistory h3m (runTranscript S (hardOracle h3m I) k)
        (⟨j.val, hj⟩ : Fin (d + 2)) ∉ ts.slotQ a ∧
        (ts.slotQ a).card < (d + 2) / 2 ∧ d ≤ (I.slot a ⟨j.val, hj⟩).val := by
  unfold isLightNbrHit
  cases hS : S (runTranscript S (hardOracle h3m I) k) with
  | inl _ => simp [hS]
  | inr q =>
    cases q with
    | pair _ _ => simp [hS]
    | neighbor v j =>
      cases hv : decodeVert h3m v with
      | none => simp [hS, hv]
      | some a => rcases a with ⟨p, c, r⟩; by_cases hj : j.val < d + 2 <;> simp [hS, hv, hj]

/-- Light pair-query hit predicate for a single cross-part bijection `(D, N, σ)`. -/
def pairHitCond {d : ℕ} (D N : Finset (PartVert d × PartVert d))
    (σ : Equiv.Perm (PartVert d)) (x y : PartVert d) : Prop :=
  let m := (d + 2) * (d + 1)
  (∀ p ∈ D, p.1 ≠ x ∧ p.2 ≠ y) ∧
  (N.filter fun p => p.1 = x).card < m / 4 ∧
  (N.filter fun p => p.2 = y).card < m / 4 ∧ σ x = y

/-- Characterization of `pairHitCond`. -/
theorem pairHitCond_iff {d : ℕ} (D N : Finset (PartVert d × PartVert d))
    (σ : Equiv.Perm (PartVert d)) (x y : PartVert d) :
    pairHitCond D N σ x y ↔
      (∀ p ∈ D, p.1 ≠ x ∧ p.2 ≠ y) ∧
      (N.filter fun p => p.1 = x).card < (d + 2) * (d + 1) / 4 ∧
      (N.filter fun p => p.2 = y).card < (d + 2) * (d + 1) / 4 ∧ σ x = y := Iff.rfl

/-- Indicator for whether step `k` of `S` on `I` makes a "light" cross-part pair-query discovery. -/
noncomputable def isLightPairHit {n d : ℕ} {α : Type*}
    (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (S : QueryStrategy n α)
    (k : ℕ) (I : HardInst d) : Prop :=
  let m := (d + 2) * (d + 1)
  let H := runTranscript S (hardOracle h3m I) k
  let ts := stateOfHistory h3m H
  ts.totalDiscovered < m / 12 ∧
  match S H with
  | .inr (.pair u v) =>
    match decodeVert h3m u, decodeVert h3m v with
    | some a, some b =>
      if a.1 = 0 ∧ b.1 = 1 then pairHitCond ts.D01 ts.N01 I.π01 a.2 b.2
      else if a.1 = 1 ∧ b.1 = 0 then pairHitCond ts.D01 ts.N01 I.π01 b.2 a.2
      else if a.1 = 1 ∧ b.1 = 2 then pairHitCond ts.D12 ts.N12 I.π12 a.2 b.2
      else if a.1 = 2 ∧ b.1 = 1 then pairHitCond ts.D12 ts.N12 I.π12 b.2 a.2
      else if a.1 = 2 ∧ b.1 = 0 then pairHitCond ts.D20 ts.N20 I.π20 a.2 b.2
      else if a.1 = 0 ∧ b.1 = 2 then pairHitCond ts.D20 ts.N20 I.π20 b.2 a.2
      else False
    | _, _ => False
  | _ => False

/-- Structural elimination lemma for `isLightPairHit`. -/
theorem isLightPairHit_elim {n d : ℕ} {α : Type*}
    (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (S : QueryStrategy n α) (k : ℕ) (I : HardInst d)
    (hh : isLightPairHit h3m S k I) :
    let m := (d + 2) * (d + 1)
    let ts := stateOfHistory h3m (runTranscript S (hardOracle h3m I) k)
    ts.totalDiscovered < m / 12 ∧
    ∃ u v a b, S (runTranscript S (hardOracle h3m I) k) = .inr (.pair u v) ∧
      decodeVert h3m u = some a ∧ decodeVert h3m v = some b ∧
      ((a.1 = 0 ∧ b.1 = 1 ∧ pairHitCond ts.D01 ts.N01 I.π01 a.2 b.2) ∨
       (a.1 = 1 ∧ b.1 = 0 ∧ pairHitCond ts.D01 ts.N01 I.π01 b.2 a.2) ∨
       (a.1 = 1 ∧ b.1 = 2 ∧ pairHitCond ts.D12 ts.N12 I.π12 a.2 b.2) ∨
       (a.1 = 2 ∧ b.1 = 1 ∧ pairHitCond ts.D12 ts.N12 I.π12 b.2 a.2) ∨
       (a.1 = 2 ∧ b.1 = 0 ∧ pairHitCond ts.D20 ts.N20 I.π20 a.2 b.2) ∨
       (a.1 = 0 ∧ b.1 = 2 ∧ pairHitCond ts.D20 ts.N20 I.π20 b.2 a.2)) := by
  unfold isLightPairHit at hh
  refine ⟨hh.1, ?_⟩
  have h2 := hh.2
  cases hS : S (runTranscript S (hardOracle h3m I) k) with
  | inl _ => simp [hS] at h2
  | inr q => cases q with
    | neighbor _ _ => simp [hS] at h2
    | pair u v =>
      simp only [hS] at h2
      cases hu : decodeVert h3m u with
      | none => simp [hu] at h2
      | some a => cases hv : decodeVert h3m v with
        | none => simp [hu, hv] at h2
        | some b =>
          simp only [hu, hv] at h2
          rcases a with ⟨pa, xa⟩; rcases b with ⟨pb, xb⟩
          refine ⟨u, v, (pa, xa), (pb, xb), rfl, hu, hv, ?_⟩
          fin_cases pa <;> fin_cases pb <;> simp_all

private theorem stateOfHistory_slotQ_discovered {n d : ℕ} {α : Type*}
    (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (S : QueryStrategy n α) (I : HardInst d) (k : ℕ) :
    let ts := stateOfHistory h3m (runTranscript S (hardOracle h3m I) k)
    ∀ (a : Fin 3 × PartVert d) (j' : Fin (d + 2)), j' ∈ ts.slotQ a →
      ((I.slot a j').val = d →
        (a.1 = 0 → (a.2, I.π01 a.2) ∈ ts.D01) ∧
        (a.1 = 1 → (a.2, I.π12 a.2) ∈ ts.D12) ∧
        (a.1 = 2 → (a.2, I.π20 a.2) ∈ ts.D20)) ∧
      ((I.slot a j').val = d + 1 →
        (a.1 = 0 → (I.π20.symm a.2, a.2) ∈ ts.D20) ∧
        (a.1 = 1 → (I.π01.symm a.2, a.2) ∈ ts.D01) ∧
        (a.1 = 2 → (I.π12.symm a.2, a.2) ∈ ts.D12)) := by
  induction k with
  | zero =>
    dsimp only
    intro a j' hj
    simp [runTranscript_zero, stateOfHistory, TranscriptState.empty] at hj
  | succ k ih =>
    dsimp only at ih ⊢
    have hmono := stateOfHistory_runTranscript_mono h3m S I (Nat.le_succ k)
    dsimp only at hmono
    rw [runTranscript_succ S (hardOracle h3m I) k]
    cases hS : S (runTranscript S (hardOracle h3m I) k) with
    | inl _ => exact ih
    | inr q =>
      set ts := stateOfHistory h3m (runTranscript S (hardOracle h3m I) k)
      have hfold : stateOfHistory h3m
          (runTranscript S (hardOracle h3m I) k ++ [⟨q, (hardOracle h3m I).answer q⟩]) =
          updateState h3m ts ⟨q, (hardOracle h3m I).answer q⟩ := by
        simp [stateOfHistory, List.foldl_append, ts]
      rw [hfold]
      have hstep_eq : stateOfHistory h3m (runTranscript S (hardOracle h3m I) (k + 1)) =
          updateState h3m ts ⟨q, (hardOracle h3m I).answer q⟩ := by
        rw [runTranscript_succ, hS]; exact hfold
      rw [hstep_eq] at hmono
      have hlift : ∀ a j', j' ∈ ts.slotQ a →
          let ts' := updateState h3m ts ⟨q, (hardOracle h3m I).answer q⟩
          ((I.slot a j').val = d →
            (a.1 = 0 → (a.2, I.π01 a.2) ∈ ts'.D01) ∧
            (a.1 = 1 → (a.2, I.π12 a.2) ∈ ts'.D12) ∧
            (a.1 = 2 → (a.2, I.π20 a.2) ∈ ts'.D20)) ∧
          ((I.slot a j').val = d + 1 →
            (a.1 = 0 → (I.π20.symm a.2, a.2) ∈ ts'.D20) ∧
            (a.1 = 1 → (I.π01.symm a.2, a.2) ∈ ts'.D01) ∧
            (a.1 = 2 → (I.π12.symm a.2, a.2) ∈ ts'.D12)) := by
        intro a j' hj
        have hp := ih a j' hj
        exact ⟨fun h => ⟨fun h0 => hmono.2.2.2.2.1 ((hp.1 h).1 h0),
            fun h1 => hmono.2.2.2.2.2.1 ((hp.1 h).2.1 h1),
            fun h2 => hmono.2.2.2.2.2.2 ((hp.1 h).2.2 h2)⟩,
          fun h => ⟨fun h0 => hmono.2.2.2.2.2.2 ((hp.2 h).1 h0),
            fun h1 => hmono.2.2.2.2.1 ((hp.2 h).2.1 h1),
            fun h2 => hmono.2.2.2.2.2.1 ((hp.2 h).2.2 h2)⟩⟩
      cases q with
      | pair u v =>
        have hsq_eq : (updateState h3m ts
            ⟨.pair u v, (hardOracle h3m I).answer (.pair u v)⟩).slotQ = ts.slotQ := by
          cases hu : decodeVert h3m u with
          | none => simp [updateState, hu]
          | some a =>
            cases hv : decodeVert h3m v with
            | none => simp [updateState, hu, hv]
            | some b =>
              cases (hardOracle h3m I).answer (.pair u v) <;>
                simp [updateState, hu, hv, insertCrossEdge_slotQ, insertCrossNonEdge_slotQ]
        intro a j' hj
        rw [hsq_eq] at hj
        exact hlift a j' hj
      | neighbor v j =>
        rw [hardOracle_answer_neighbor]
        cases hv : decodeVert h3m v with
        | none =>
          intro a j' hj
          simp only [updateState, hv] at hj ⊢
          exact ih a j' hj
        | some a₀ =>
          by_cases hjlt : j.val < d + 2
          · let j0 : Fin (d + 2) := ⟨j.val, hjlt⟩
            let s0 : Fin (d + 2) := I.slot a₀ j0
            let b0 : Fin 3 × PartVert d := hardNeighborByCode I a₀ s0
            have hcode : slotCodeOfPair a₀ b0 = some s0 := slotCodeOfPair_hardNeighborByCode I a₀ s0
            have hupd : updateState h3m ts
                ⟨.neighbor v j, some (activeVert h3m b0)⟩ =
                insertCrossEdge
                  { ts with
                    slotQ := Function.update ts.slotQ a₀ (insert j0 (ts.slotQ a₀))
                    slotVal := Function.update ts.slotVal a₀
                      (Function.update (ts.slotVal a₀) j0 s0) }
                  a₀ b0 := by
              simp [updateState, hv, hjlt, decodeVert_activeVert, hcode, j0]
            simp only [hjlt, ↓reduceDIte]
            intro a j' hj
            rw [hupd, insertCrossEdge_slotQ] at hj
            by_cases ha : a = a₀
            · subst ha
              simp only [Function.update_self, mem_insert] at hj
              rcases hj with rfl | hjold
              · constructor
                · intro hsd
                  have hb0 := hardNeighborByCode_of_eq_d I a hsd
                  rw [hupd]
                  rcases a with ⟨pa, xa⟩
                  fin_cases pa <;> simp [b0, s0, hb0, insertCrossEdge]
                · intro hss
                  have hb0 := hardNeighborByCode_of_eq_succ I a hss
                  rw [hupd]
                  rcases a with ⟨pa, xa⟩
                  fin_cases pa <;> simp [b0, s0, hb0, insertCrossEdge]
              · have hl := hlift a j' hjold
                rw [hardOracle_answer_neighbor, hv] at hl
                simpa [hjlt] using hl
            · simp only [Function.update_of_ne ha] at hj
              have hl := hlift a j' hj
              rw [hardOracle_answer_neighbor, hv] at hl
              simpa [hjlt] using hl
          · intro a j' hj
            simp only [updateState, hv, hjlt, ↓reduceDIte] at hj ⊢
            exact ih a j' hj

/-- **Stepwise clean-edge increment lemma**: at any step `k ≤ B` with `totalDiscovered < m / 12`,
the number of clean discovered edges (both endpoints light in `slotQ` and `N`-degree at step `B`)
increases by at most `1`, and can increase only when `isLightNbrHit` or `isLightPairHit` occurs. -/
theorem stateOfHistory_step_clean_inc {n d B : ℕ} {α : Type*}
    (h3m : 3 * ((d + 2) * (d + 1)) ≤ n) (S : QueryStrategy n α) (I : HardInst d)
    (k : ℕ) (hkB : k ≤ B)
    (hDlt : (stateOfHistory h3m (runTranscript S (hardOracle h3m I) k)).totalDiscovered <
      (d + 2) * (d + 1) / 12) :
    let m := (d + 2) * (d + 1)
    let tsB := stateOfHistory h3m (runTranscript S (hardOracle h3m I) B)
    let ts := stateOfHistory h3m (runTranscript S (hardOracle h3m I) k)
    let ts' := stateOfHistory h3m (runTranscript S (hardOracle h3m I) (k + 1))
    let clean01 (s : TranscriptState d) := s.D01.filter fun p =>
      ((tsB.slotQ (0, p.1)).card < (d + 2) / 2) ∧ ((tsB.slotQ (1, p.2)).card < (d + 2) / 2) ∧
      ((tsB.N01.filter fun q => q.1 = p.1).card < m / 4) ∧
      ((tsB.N01.filter fun q => q.2 = p.2).card < m / 4)
    let clean12 (s : TranscriptState d) := s.D12.filter fun p =>
      ((tsB.slotQ (1, p.1)).card < (d + 2) / 2) ∧ ((tsB.slotQ (2, p.2)).card < (d + 2) / 2) ∧
      ((tsB.N12.filter fun q => q.1 = p.1).card < m / 4) ∧
      ((tsB.N12.filter fun q => q.2 = p.2).card < m / 4)
    let clean20 (s : TranscriptState d) := s.D20.filter fun p =>
      ((tsB.slotQ (2, p.1)).card < (d + 2) / 2) ∧ ((tsB.slotQ (0, p.2)).card < (d + 2) / 2) ∧
      ((tsB.N20.filter fun q => q.1 = p.1).card < m / 4) ∧
      ((tsB.N20.filter fun q => q.2 = p.2).card < m / 4)
    ((clean01 ts').card + (clean12 ts').card + (clean20 ts').card ≤
      (clean01 ts).card + (clean12 ts).card + (clean20 ts).card + 1) ∧
    ((clean01 ts).card + (clean12 ts).card + (clean20 ts).card <
      (clean01 ts').card + (clean12 ts').card + (clean20 ts').card →
      isLightNbrHit h3m S k I ∨ isLightPairHit h3m S k I) := by
  classical
  dsimp only
  set m : ℕ := (d + 2) * (d + 1)
  set tsB := stateOfHistory h3m (runTranscript S (hardOracle h3m I) B)
  set ts := stateOfHistory h3m (runTranscript S (hardOracle h3m I) k)
  have hI_mem : I ∈ fiberSet ts :=
    (runTranscript_eq_iff_mem_fiberSet h3m S k I I).mp rfl
  rw [mem_fiberSet] at hI_mem
  have hmonoB := stateOfHistory_runTranscript_mono h3m S I hkB
  dsimp only at hmonoB
  have hslot_le : ∀ a, (ts.slotQ a).card ≤ (tsB.slotQ a).card := fun a => card_le_card (hmonoB.1 a)
  have hflt_le : ∀ {s t : Finset (PartVert d × PartVert d)} (p : PartVert d × PartVert d → Prop)
      [DecidablePred p], s ⊆ t → (s.filter p).card ≤ (t.filter p).card :=
    fun p _ h => card_le_card (filter_subset_filter p h)
  have hdisc := stateOfHistory_slotQ_discovered h3m S I k
  dsimp only at hdisc
  let P01 : PartVert d × PartVert d → Prop := fun p =>
    ((tsB.slotQ (0, p.1)).card < (d + 2) / 2) ∧ ((tsB.slotQ (1, p.2)).card < (d + 2) / 2) ∧
    ((tsB.N01.filter fun q => q.1 = p.1).card < m / 4) ∧
    ((tsB.N01.filter fun q => q.2 = p.2).card < m / 4)
  let P12 : PartVert d × PartVert d → Prop := fun p =>
    ((tsB.slotQ (1, p.1)).card < (d + 2) / 2) ∧ ((tsB.slotQ (2, p.2)).card < (d + 2) / 2) ∧
    ((tsB.N12.filter fun q => q.1 = p.1).card < m / 4) ∧
    ((tsB.N12.filter fun q => q.2 = p.2).card < m / 4)
  let P20 : PartVert d × PartVert d → Prop := fun p =>
    ((tsB.slotQ (2, p.1)).card < (d + 2) / 2) ∧ ((tsB.slotQ (0, p.2)).card < (d + 2) / 2) ∧
    ((tsB.N20.filter fun q => q.1 = p.1).card < m / 4) ∧
    ((tsB.N20.filter fun q => q.2 = p.2).card < m / 4)
  have hcard_ins : ∀ (s : Finset (PartVert d × PartVert d))
      (P : PartVert d × PartVert d → Prop) [DecidablePred P]
      (e : PartVert d × PartVert d) (Q : Prop),
      (e ∉ s → P e → Q) →
      ((insert e s).filter P).card ≤ (s.filter P).card + 1 ∧
      ((s.filter P).card < ((insert e s).filter P).card → Q) := by
    intro s P _ e Q himp
    by_cases hP : P e
    · simp only [filter_insert, hP, ↓reduceIte]
      by_cases he : e ∈ s
      · have : e ∈ s.filter P := mem_filter.mpr ⟨he, hP⟩
        rw [insert_eq_of_mem this]; exact ⟨by omega, fun h => by omega⟩
      · rw [card_insert_of_notMem (fun h => he (mem_filter.mp h).1)]
        exact ⟨by omega, fun _ => himp he hP⟩
    · simp only [filter_insert, hP, ↓reduceIte]
      exact ⟨by omega, fun h => by omega⟩
  have hstep_eq : stateOfHistory h3m (runTranscript S (hardOracle h3m I) (k + 1)) =
      match S (runTranscript S (hardOracle h3m I) k) with
      | .inl _ => ts
      | .inr q => updateState h3m ts ⟨q, (hardOracle h3m I).answer q⟩ := by
    rw [runTranscript_succ S (hardOracle h3m I) k]
    cases S (runTranscript S (hardOracle h3m I) k) with
    | inl _ => rfl
    | inr q => simp [stateOfHistory, List.foldl_append, ts]
  rw [hstep_eq]
  cases hS : S (runTranscript S (hardOracle h3m I) k) with
  | inl _ => dsimp only; exact ⟨by omega, fun h => by omega⟩
  | inr q =>
    dsimp only
    cases q with
    | pair u v =>
      have hans_iff := GraphOracle.answer_pair_eq_true_iff (hardOracle h3m I) u v
      cases hu : decodeVert h3m u with
      | none => simp only [updateState, hu]; exact ⟨by omega, fun h => by omega⟩
      | some a =>
        cases hv : decodeVert h3m v with
        | none => simp only [updateState, hu, hv]; exact ⟨by omega, fun h => by omega⟩
        | some b =>
          rcases a with ⟨pa, xa⟩; rcases b with ⟨pb, xb⟩
          cases hans : (hardOracle h3m I).answer (.pair u v) with
          | false =>
            have hD := insertCrossNonEdge_D ts (pa, xa) (pb, xb)
            simp only [updateState, hu, hv, hD.1, hD.2.1, hD.2.2]
            exact ⟨by omega, fun h => by omega⟩
          | true =>
            have hadj : hardAdjActive I (pa, xa) (pb, xb) := by
              have := hans_iff.mp hans
              rwa [hardGraph_adj_iff, hu, hv] at this
            have hunmatched : ∀ (π : Equiv.Perm (PartVert d))
                (D N : Finset (PartVert d × PartVert d)) (x y : PartVert d),
                π ∈ validPerms D N → π x = y → (x, y) ∉ D →
                ∀ p ∈ D, p.1 ≠ x ∧ p.2 ≠ y := by
              intro π D N x y hπ hxy hnot p hp
              rw [mem_validPerms] at hπ
              have hpπ := hπ.1 p hp
              refine ⟨fun h1 => hnot ?_, fun h2 => hnot ?_⟩
              · have : p = (x, y) := Prod.ext h1 (by rw [← hpπ, h1, hxy]); rwa [← this]
              · have : p.1 = x := π.injective (by rw [hpπ, h2, hxy])
                have : p = (x, y) := Prod.ext this h2; rwa [← this]
            fin_cases pa <;> fin_cases pb
            · rw [show updateState h3m ts ⟨.pair u v, true⟩ = ts by
                simp [updateState, hu, hv, insertCrossEdge]]
              exact ⟨by omega, fun h => by omega⟩
            · have hπ : I.π01 xa = xb := by simpa [hardAdjActive_iff] using hadj
              rw [show updateState h3m ts ⟨.pair u v, true⟩ =
                { ts with D01 := insert (xa, xb) ts.D01 } by
                simp [updateState, hu, hv, insertCrossEdge]]
              have hinc := hcard_ins ts.D01 P01 (xa, xb) (isLightPairHit h3m S k I) fun hn hP => by
                simp only [isLightPairHit, pairHitCond, hS, hu, hv]
                exact ⟨hDlt, hunmatched I.π01 ts.D01 ts.N01 xa xb hI_mem.1 hπ hn,
                  lt_of_le_of_lt (hflt_le _ hmonoB.2.1) hP.2.2.1,
                  lt_of_le_of_lt (hflt_le _ hmonoB.2.1) hP.2.2.2, hπ⟩
              dsimp only [P01] at hinc ⊢; exact ⟨by omega, fun h => Or.inr (hinc.2 (by omega))⟩
            · have hπ : I.π20 xb = xa := by simpa [hardAdjActive_iff] using hadj
              rw [show updateState h3m ts ⟨.pair u v, true⟩ =
                { ts with D20 := insert (xb, xa) ts.D20 } by
                simp [updateState, hu, hv, insertCrossEdge]]
              have hinc := hcard_ins ts.D20 P20 (xb, xa) (isLightPairHit h3m S k I) fun hn hP => by
                simp only [isLightPairHit, pairHitCond, hS, hu, hv]
                exact ⟨hDlt, hunmatched I.π20 ts.D20 ts.N20 xb xa hI_mem.2.2.1 hπ hn,
                  lt_of_le_of_lt (hflt_le _ hmonoB.2.2.2.1) hP.2.2.1,
                  lt_of_le_of_lt (hflt_le _ hmonoB.2.2.2.1) hP.2.2.2, hπ⟩
              dsimp only [P20] at hinc ⊢; exact ⟨by omega, fun h => Or.inr (hinc.2 (by omega))⟩
            · have hπ : I.π01 xb = xa := by simpa [hardAdjActive_iff] using hadj
              rw [show updateState h3m ts ⟨.pair u v, true⟩ =
                { ts with D01 := insert (xb, xa) ts.D01 } by
                simp [updateState, hu, hv, insertCrossEdge]]
              have hinc := hcard_ins ts.D01 P01 (xb, xa) (isLightPairHit h3m S k I) fun hn hP => by
                simp only [isLightPairHit, pairHitCond, hS, hu, hv]
                exact ⟨hDlt, hunmatched I.π01 ts.D01 ts.N01 xb xa hI_mem.1 hπ hn,
                  lt_of_le_of_lt (hflt_le _ hmonoB.2.1) hP.2.2.1,
                  lt_of_le_of_lt (hflt_le _ hmonoB.2.1) hP.2.2.2, hπ⟩
              dsimp only [P01] at hinc ⊢; exact ⟨by omega, fun h => Or.inr (hinc.2 (by omega))⟩
            · rw [show updateState h3m ts ⟨.pair u v, true⟩ = ts by
                simp [updateState, hu, hv, insertCrossEdge]]
              exact ⟨by omega, fun h => by omega⟩
            · have hπ : I.π12 xa = xb := by simpa [hardAdjActive_iff] using hadj
              rw [show updateState h3m ts ⟨.pair u v, true⟩ =
                { ts with D12 := insert (xa, xb) ts.D12 } by
                simp [updateState, hu, hv, insertCrossEdge]]
              have hinc := hcard_ins ts.D12 P12 (xa, xb) (isLightPairHit h3m S k I) fun hn hP => by
                simp only [isLightPairHit, pairHitCond, hS, hu, hv]
                exact ⟨hDlt, hunmatched I.π12 ts.D12 ts.N12 xa xb hI_mem.2.1 hπ hn,
                  lt_of_le_of_lt (hflt_le _ hmonoB.2.2.1) hP.2.2.1,
                  lt_of_le_of_lt (hflt_le _ hmonoB.2.2.1) hP.2.2.2, hπ⟩
              dsimp only [P12] at hinc ⊢; exact ⟨by omega, fun h => Or.inr (hinc.2 (by omega))⟩
            · have hπ : I.π20 xa = xb := by simpa [hardAdjActive_iff] using hadj
              rw [show updateState h3m ts ⟨.pair u v, true⟩ =
                { ts with D20 := insert (xa, xb) ts.D20 } by
                simp [updateState, hu, hv, insertCrossEdge]]
              have hinc := hcard_ins ts.D20 P20 (xa, xb) (isLightPairHit h3m S k I) fun hn hP => by
                simp only [isLightPairHit, pairHitCond, hS, hu, hv]
                exact ⟨hDlt, hunmatched I.π20 ts.D20 ts.N20 xa xb hI_mem.2.2.1 hπ hn,
                  lt_of_le_of_lt (hflt_le _ hmonoB.2.2.2.1) hP.2.2.1,
                  lt_of_le_of_lt (hflt_le _ hmonoB.2.2.2.1) hP.2.2.2, hπ⟩
              dsimp only [P20] at hinc ⊢; exact ⟨by omega, fun h => Or.inr (hinc.2 (by omega))⟩
            · have hπ : I.π12 xb = xa := by simpa [hardAdjActive_iff] using hadj
              rw [show updateState h3m ts ⟨.pair u v, true⟩ =
                { ts with D12 := insert (xb, xa) ts.D12 } by
                simp [updateState, hu, hv, insertCrossEdge]]
              have hinc := hcard_ins ts.D12 P12 (xb, xa) (isLightPairHit h3m S k I) fun hn hP => by
                simp only [isLightPairHit, pairHitCond, hS, hu, hv]
                exact ⟨hDlt, hunmatched I.π12 ts.D12 ts.N12 xb xa hI_mem.2.1 hπ hn,
                  lt_of_le_of_lt (hflt_le _ hmonoB.2.2.1) hP.2.2.1,
                  lt_of_le_of_lt (hflt_le _ hmonoB.2.2.1) hP.2.2.2, hπ⟩
              dsimp only [P12] at hinc ⊢; exact ⟨by omega, fun h => Or.inr (hinc.2 (by omega))⟩
            · rw [show updateState h3m ts ⟨.pair u v, true⟩ = ts by
                simp [updateState, hu, hv, insertCrossEdge]]
              exact ⟨by omega, fun h => by omega⟩
    | neighbor v j =>
      rw [hardOracle_answer_neighbor]
      cases hv : decodeVert h3m v with
      | none => simp only [updateState, hv]; exact ⟨by omega, fun h => by omega⟩
      | some a =>
        by_cases hj : j.val < d + 2
        · let j' : Fin (d + 2) := ⟨j.val, hj⟩
          let s0 : Fin (d + 2) := I.slot a j'
          let b0 : Fin 3 × PartVert d := hardNeighborByCode I a s0
          let ts1 : TranscriptState d :=
            { ts with
              slotQ := Function.update ts.slotQ a (insert j' (ts.slotQ a))
              slotVal := Function.update ts.slotVal a (Function.update (ts.slotVal a) j' s0) }
          have hcode : slotCodeOfPair a b0 = some s0 := slotCodeOfPair_hardNeighborByCode I a s0
          have hupd : updateState h3m ts ⟨.neighbor v j, some (activeVert h3m b0)⟩ =
              insertCrossEdge ts1 a b0 := by
            simp [updateState, hv, hj, decodeVert_activeVert, hcode, j', ts1]
          simp only [hj, ↓reduceDIte]
          rw [hupd]
          have hnbr_hit : j' ∉ ts.slotQ a → (ts.slotQ a).card < (d + 2) / 2 →
              d ≤ (I.slot a j').val → isLightNbrHit h3m S k I := fun h1 h2 h3 => by
            simp only [isLightNbrHit, hS, hv, hj, ↓reduceDIte]; exact ⟨h1, h2, h3⟩
          by_cases hs : s0.val < d
          · have hb0 := hardNeighborByCode_of_lt I a hs
            rcases a with ⟨pa, xa⟩
            have hD : (insertCrossEdge ts1 (pa, xa) b0).D01 = ts.D01 ∧
                (insertCrossEdge ts1 (pa, xa) b0).D12 = ts.D12 ∧
                (insertCrossEdge ts1 (pa, xa) b0).D20 = ts.D20 := by
              fin_cases pa <;> simp [b0, s0, hb0, insertCrossEdge, ts1]
            simp only [hD.1, hD.2.1, hD.2.2]; exact ⟨by omega, fun h => by omega⟩
          · by_cases hs2 : s0.val = d
            · have hb0 := hardNeighborByCode_of_eq_d I a hs2
              have hge : d ≤ (I.slot a j').val := by omega
              rcases a with ⟨pa, xa⟩
              rcases (show pa = 0 ∨ pa = 1 ∨ pa = 2 by fin_cases pa <;> decide) with rfl | rfl | rfl
              · rw [show insertCrossEdge ts1 (0, xa) b0 =
                  { ts1 with D01 := insert (xa, I.π01 xa) ts.D01 } by
                  simp [b0, s0, hb0, insertCrossEdge, ts1]]
                have hinc := hcard_ins ts.D01 P01 (xa, I.π01 xa) (isLightNbrHit h3m S k I)
                  fun hnot hP => hnbr_hit (fun hm => hnot (((hdisc (0, xa) j' hm).1 hs2).1 rfl))
                    (lt_of_le_of_lt (hslot_le (0, xa)) hP.1) hge
                dsimp only [P01, ts1] at hinc ⊢; exact ⟨by omega, fun _ => .inl (hinc.2 (by omega))⟩
              · rw [show insertCrossEdge ts1 (1, xa) b0 =
                  { ts1 with D12 := insert (xa, I.π12 xa) ts.D12 } by
                  simp [b0, s0, hb0, insertCrossEdge, ts1]]
                have hinc := hcard_ins ts.D12 P12 (xa, I.π12 xa) (isLightNbrHit h3m S k I)
                  fun hnot hP => hnbr_hit (fun hm => hnot (((hdisc (1, xa) j' hm).1 hs2).2.1 rfl))
                    (lt_of_le_of_lt (hslot_le (1, xa)) hP.1) hge
                dsimp only [P12, ts1] at hinc ⊢; exact ⟨by omega, fun _ => .inl (hinc.2 (by omega))⟩
              · rw [show insertCrossEdge ts1 (2, xa) b0 =
                  { ts1 with D20 := insert (xa, I.π20 xa) ts.D20 } by
                  simp [b0, s0, hb0, insertCrossEdge, ts1]]
                have hinc := hcard_ins ts.D20 P20 (xa, I.π20 xa) (isLightNbrHit h3m S k I)
                  fun hnot hP => hnbr_hit (fun hm => hnot (((hdisc (2, xa) j' hm).1 hs2).2.2 rfl))
                    (lt_of_le_of_lt (hslot_le (2, xa)) hP.1) hge
                dsimp only [P20, ts1] at hinc ⊢; exact ⟨by omega, fun _ => .inl (hinc.2 (by omega))⟩
            · have hs3 : s0.val = d + 1 := by have := s0.isLt; omega
              have hb0 := hardNeighborByCode_of_eq_succ I a hs3
              have hge : d ≤ (I.slot a j').val := by omega
              rcases a with ⟨pa, xa⟩
              rcases (show pa = 0 ∨ pa = 1 ∨ pa = 2 by fin_cases pa <;> decide) with rfl | rfl | rfl
              · rw [show insertCrossEdge ts1 (0, xa) b0 =
                  { ts1 with D20 := insert (I.π20.symm xa, xa) ts.D20 } by
                  simp [b0, s0, hb0, insertCrossEdge, ts1]]
                have hinc := hcard_ins ts.D20 P20 (I.π20.symm xa, xa) (isLightNbrHit h3m S k I)
                  fun hnot hP => hnbr_hit (fun hm => hnot (((hdisc (0, xa) j' hm).2 hs3).1 rfl))
                    (lt_of_le_of_lt (hslot_le (0, xa)) hP.2.1) hge
                dsimp only [P20, ts1] at hinc ⊢; exact ⟨by omega, fun _ => .inl (hinc.2 (by omega))⟩
              · rw [show insertCrossEdge ts1 (1, xa) b0 =
                  { ts1 with D01 := insert (I.π01.symm xa, xa) ts.D01 } by
                  simp [b0, s0, hb0, insertCrossEdge, ts1]]
                have hinc := hcard_ins ts.D01 P01 (I.π01.symm xa, xa) (isLightNbrHit h3m S k I)
                  fun hnot hP => hnbr_hit (fun hm => hnot (((hdisc (1, xa) j' hm).2 hs3).2.1 rfl))
                    (lt_of_le_of_lt (hslot_le (1, xa)) hP.2.1) hge
                dsimp only [P01, ts1] at hinc ⊢; exact ⟨by omega, fun _ => .inl (hinc.2 (by omega))⟩
              · rw [show insertCrossEdge ts1 (2, xa) b0 =
                  { ts1 with D12 := insert (I.π12.symm xa, xa) ts.D12 } by
                  simp [b0, s0, hb0, insertCrossEdge, ts1]]
                have hinc := hcard_ins ts.D12 P12 (I.π12.symm xa, xa) (isLightNbrHit h3m S k I)
                  fun hnot hP => hnbr_hit (fun hm => hnot (((hdisc (2, xa) j' hm).2 hs3).2.2 rfl))
                    (lt_of_le_of_lt (hslot_le (2, xa)) hP.2.1) hge
                dsimp only [P12, ts1] at hinc ⊢; exact ⟨by omega, fun _ => .inl (hinc.2 (by omega))⟩
        · simp only [updateState, hv, hj, ↓reduceDIte]; exact ⟨by omega, fun h => by omega⟩

end Papers.arxiv_2102_07089
