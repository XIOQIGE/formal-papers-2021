module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Cohen, Guillaume Thiran, Homa
   Esfahanizadeh, Muriel Médard, "Stream Distributed Coded Computing", arXiv:2103.01921 (v1),
   https://arxiv.org/abs/2103.01921. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2103_01921.SystemModel

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Stream Distributed Coded Computing: Worker Selection, Joint Scheduling, and PolyDot Integration

Formalization of Section 4.2 (``, ``, and
``) of Cohen, Thiran, Esfahanizadeh, and Médard,
*Stream Distributed Coded Computing* (`arXiv:2103.01921v1`), under standard Lean axioms.

## Main declarations

- **Worker selection (Optimization Problem 2)**: `validWorkerIndices`,
  `prefixValidScaledCompRate`, `prefixValidScaledCompRate_length_eq_sum`,
  `IsWorkerPrefixFeasible`, `selectedWorkerCount`, `selectedWorkerCount_le_valid_length`,
  `selectedWorkers`, `existsUnique_min_workerPrefix`,
  `selectedWorkerCount_le_card_of_valid_subset`, `noBottleneck_selectedWorkers`,
  `isSystemStable_selectedWorkers`, `isSystemStable_selectedWorkers_of_redundancy`,
  `strict_systemStable_selectedWorkers`, `strict_systemStable_selectedWorkers_of_redundancy`,
  `existsUnique_optSplit_on_selectedWorkers`.
- **Joint code-and-split optimization (Algorithm 1)**: `selectedWorkerPhiLo`,
  `IsCodeOptionFeasible`, `isCodeOptionFeasible_of_pos_margin`, `isCodeOptionFeasible_zero_phiLo`,
  `IsCodeOptSplit`, `codeOptSplit`, `codeOptExecDelay`,
  `existsUnique_codeOptSplit_of_feasible`, `codeOptSplit_isCodeOptSplit`,
  `codeOptSplit_eq_of_isCodeOptSplit`, `codeOptExecDelay_le_of_feasible`,
  `codeOptExecDelay_eq_of_optSplitSum`, `exists_alg1_optCode`, `alg1_joint_optimality`.
- **PolyDot end-to-end integration (Example 2)**: `polyDotWorkerPool`,
  `polyDotWorkerPool_serviceRate`, `polyDotWorkerPool_scaledCompRate`, `polyDotWorkerPool_sorted`,
  `isAdmissibleWorker_polyDotWorkerPool_iff`, `exists_polyDot_alg1_optimal`,
  `polyDot_scheduling_end_to_end_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2103.01921v1`, lines 493–537):
- **Optimization Problem `` (lines 495–501)**:
  `validWorkerIndices`, `prefixValidScaledCompRate`, `IsWorkerPrefixFeasible`,
  `selectedWorkerCount`, `selectedWorkers`, `existsUnique_min_workerPrefix`, cardinality
  optimality `selectedWorkerCount_le_card_of_valid_subset`, bottleneck admissibility
  `noBottleneck_selectedWorkers`, cluster stability `isSystemStable_selectedWorkers` and
  `strict_systemStable_selectedWorkers`, and optimal load-split bridge
  `existsUnique_optSplit_on_selectedWorkers`.
- **Algorithm `` (lines 503–521)**:
  `selectedWorkerPhiLo`, `IsCodeOptionFeasible`, `IsCodeOptSplit`, `codeOptSplit`,
  `codeOptExecDelay`, `exists_alg1_optCode`, and two-stage optimality `alg1_joint_optimality`.
- **Example 2 (``, lines 523–537)**:
  `polyDotWorkerPool`, `isAdmissibleWorker_polyDotWorkerPool_iff`, `exists_polyDot_alg1_optimal`,
  and the end-to-end heterogeneous $M/M/1$ + Pollaczek–Khinchin + Lagrange decoding witness
  `polyDot_scheduling_end_to_end_witness`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2103_01921

/-! ### Worker Selection (Optimization Problem 2) -/

section WorkerSelection

/-- Indices in `Fin M` of admissible workers for job specification `j`, preserving pool order. -/
noncomputable def validWorkerIndices {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec) :
    List (Fin M) :=
  (List.finRange M).filter
    (fun i => @decide (IsAdmissibleWorker (w i) j) (Classical.propDecidable _))

lemma validWorkerIndices_def {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec) :
    validWorkerIndices w j =
      (List.finRange M).filter
        (fun i => @decide (IsAdmissibleWorker (w i) j) (Classical.propDecidable _)) := rfl

@[simp, grind =]
lemma mem_validWorkerIndices {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec) (i : Fin M) :
    i ∈ validWorkerIndices w j ↔ IsAdmissibleWorker (w i) j := by
  classical
  simp [validWorkerIndices_def, decide_eq_true_eq]

private lemma pairwise_lt_finRange (M : ℕ) : (List.finRange M).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simpa using hij

private lemma pairwise_lt_validWorkerIndices {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec) :
    (validWorkerIndices w j).Pairwise (· < ·) := by
  rw [validWorkerIndices_def]
  exact (pairwise_lt_finRange M).filter _

private lemma nodup_validWorkerIndices {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec) :
    (validWorkerIndices w j).Nodup :=
  (pairwise_lt_validWorkerIndices w j).imp (fun h => h.ne)

private lemma validWorkerIndices_length_le {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec) :
    (validWorkerIndices w j).length ≤ M := by
  rw [validWorkerIndices_def]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

private lemma validWorkerIndices_getElem_admissible {M : ℕ} (w : Fin M → WorkerNode)
    (j : JobSpec) {k : ℕ} (hk : k < (validWorkerIndices w j).length) :
    IsAdmissibleWorker (w (validWorkerIndices w j)[k]) j :=
  (mem_validWorkerIndices w j _).mp (List.getElem_mem hk)

private lemma validWorkerIndices_getElem_le {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    {a b : ℕ} (hab : a ≤ b) (hb : b < (validWorkerIndices w j).length) :
    (validWorkerIndices w j)[a]'(lt_of_le_of_lt hab hb) ≤ (validWorkerIndices w j)[b] := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact ((List.pairwise_iff_getElem.mp (pairwise_lt_validWorkerIndices w j))
      a b (lt_trans hlt hb) hb hlt).le

private lemma scaledCompRate_eq_serviceRate_div' (w : WorkerNode) (lam : ℝ) :
    w.scaledCompRate lam = w.serviceRate / lam := by
  rw [WorkerNode.scaledCompRate_def, WorkerNode.serviceRate_def]
  ring

private lemma scaledCompRate_pos_of_mean_pos {w : WorkerNode} {lam : ℝ}
    (hlam : 0 < lam) (hm : 0 < w.meanServiceTime) :
    0 < w.scaledCompRate lam := by
  rw [WorkerNode.scaledCompRate_def]
  positivity

/-- Cumulative scaled computation rate of the first `P` admissible workers in
`validWorkerIndices w j`. -/
noncomputable def prefixValidScaledCompRate {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    (lam : ℝ) (P : ℕ) : ℝ :=
  (((validWorkerIndices w j).take P).map (fun i => (w i).scaledCompRate lam)).sum

lemma prefixValidScaledCompRate_def {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    (lam : ℝ) (P : ℕ) :
    prefixValidScaledCompRate w j lam P =
      (((validWorkerIndices w j).take P).map (fun i => (w i).scaledCompRate lam)).sum := rfl

@[simp, grind =]
lemma prefixValidScaledCompRate_zero {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec) (lam : ℝ) :
    prefixValidScaledCompRate w j lam 0 = 0 := by
  simp [prefixValidScaledCompRate_def]

private lemma list_take_map_sum_succ {α : Type*} (L : List α) (f : α → ℝ) {P : ℕ}
    (hP : P < L.length) :
    ((L.take (P + 1)).map f).sum = ((L.take P).map f).sum + f L[P] := by
  have htake : L.take (P + 1) = L.take P ++ [L[P]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hP]
    rfl
  rw [htake, List.map_append, List.sum_append]
  simp

private lemma list_take_map_sum_eq_sum_fin {α : Type*} (L : List α) (f : α → ℝ) :
    ∀ {P : ℕ} (hP : P ≤ L.length),
      ((L.take P).map f).sum = ∑ p : Fin P, f (GetElem.getElem L p.1 (lt_of_lt_of_le p.2 hP))
  | 0, _ => by simp
  | P + 1, hP => by
    rw [list_take_map_sum_succ L f (Nat.lt_of_succ_le hP),
      list_take_map_sum_eq_sum_fin L f (Nat.le_of_succ_le hP), Fin.sum_univ_castSucc]
    rfl

private lemma prefixValidScaledCompRate_eq_sum_fin {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    (lam : ℝ) {P : ℕ} (hP : P ≤ (validWorkerIndices w j).length) :
    prefixValidScaledCompRate w j lam P =
      ∑ p : Fin P,
        (w (GetElem.getElem (validWorkerIndices w j) p.1
          (lt_of_lt_of_le p.2 hP))).scaledCompRate lam :=
  list_take_map_sum_eq_sum_fin (validWorkerIndices w j) (fun i => (w i).scaledCompRate lam) hP

private lemma prefixValidScaledCompRate_strictMonoOn {M : ℕ} (w : Fin M → WorkerNode)
    (j : JobSpec) {lam : ℝ} (hlam : 0 < lam)
    (hm : ∀ i : Fin M, IsAdmissibleWorker (w i) j → 0 < (w i).meanServiceTime) :
    StrictMonoOn (prefixValidScaledCompRate w j lam) (Set.Iic (validWorkerIndices w j).length) := by
  intro a _ b hb hab
  have hstep : ∀ m : ℕ, m < (validWorkerIndices w j).length →
      prefixValidScaledCompRate w j lam m < prefixValidScaledCompRate w j lam (m + 1) := by
    intro m hm_lt
    have hterm : 0 < (w (validWorkerIndices w j)[m]).scaledCompRate lam :=
      scaledCompRate_pos_of_mean_pos hlam (hm _ (validWorkerIndices_getElem_admissible w j hm_lt))
    have heq : prefixValidScaledCompRate w j lam (m + 1) =
        prefixValidScaledCompRate w j lam m +
          (w (validWorkerIndices w j)[m]).scaledCompRate lam := by
      simpa [prefixValidScaledCompRate_def] using
        list_take_map_sum_succ (validWorkerIndices w j) (fun i => (w i).scaledCompRate lam) hm_lt
    linarith
  have hle_b : a + 1 ≤ b := hab
  have hchain : ∀ m : ℕ, a + 1 ≤ m → m ≤ (validWorkerIndices w j).length →
      prefixValidScaledCompRate w j lam a < prefixValidScaledCompRate w j lam m := by
    intro m ham
    induction m, ham using Nat.le_induction with
    | base => intro hlen; exact hstep a (Nat.lt_of_succ_le hlen)
    | succ k _ ih =>
      intro hlen
      exact (ih (Nat.le_of_succ_le hlen)).trans (hstep k (Nat.lt_of_succ_le hlen))
  exact hchain b hle_b hb

/-- Feasibility predicate for selecting the first `P` admissible workers with cumulative scaled
computation rate at least `1 + Θ`. -/
def IsWorkerPrefixFeasible {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    (lam Θ : ℝ) (P : ℕ) : Prop :=
  1 ≤ P ∧ P ≤ (validWorkerIndices w j).length ∧ 1 + Θ ≤ prefixValidScaledCompRate w j lam P

lemma isWorkerPrefixFeasible_def {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    (lam Θ : ℝ) (P : ℕ) :
    IsWorkerPrefixFeasible w j lam Θ P ↔
      1 ≤ P ∧ P ≤ (validWorkerIndices w j).length ∧
        1 + Θ ≤ prefixValidScaledCompRate w j lam P := Iff.rfl

private lemma one_le_of_prefix_rate_ge {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    {lam Θ : ℝ} (hΘ : 0 ≤ Θ) {P : ℕ}
    (hrate : 1 + Θ ≤ prefixValidScaledCompRate w j lam P) : 1 ≤ P := by
  by_contra hlt
  have hP0 : P = 0 := by omega
  rw [hP0, prefixValidScaledCompRate_zero] at hrate
  linarith

/-- Minimal number `P*` of leading admissible workers achieving scaled computation rate
at least `1 + Θ` (defaulting to `0` when infeasible). -/
noncomputable def selectedWorkerCount {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    (lam Θ : ℝ) : ℕ := by
  classical
  exact if h : ∃ P : ℕ, IsWorkerPrefixFeasible w j lam Θ P then Nat.find h else 0

lemma selectedWorkerCount_def {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec) (lam Θ : ℝ) :
    selectedWorkerCount w j lam Θ =
      @dite ℕ (∃ P : ℕ, IsWorkerPrefixFeasible w j lam Θ P) (Classical.propDecidable _)
        (fun h => @Nat.find _ (Classical.decPred _) h) (fun _ => 0) := by
  classical
  rfl

theorem selectedWorkerCount_le_valid_length {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    (lam Θ : ℝ) : selectedWorkerCount w j lam Θ ≤ (validWorkerIndices w j).length := by
  classical
  rw [selectedWorkerCount_def]
  split_ifs with h
  · exact (@Nat.find_spec _ (Classical.decPred _) h).2.1
  · exact Nat.zero_le _

private lemma isWorkerPrefixFeasible_selectedWorkerCount {M : ℕ} (w : Fin M → WorkerNode)
    (j : JobSpec) (lam Θ : ℝ) (h : ∃ P : ℕ, IsWorkerPrefixFeasible w j lam Θ P) :
    IsWorkerPrefixFeasible w j lam Θ (selectedWorkerCount w j lam Θ) := by
  classical
  rw [selectedWorkerCount_def, dite_eq_left h]
  exact @Nat.find_spec _ (Classical.decPred _) h

private lemma selectedWorkerCount_le_of_feasible {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    (lam Θ : ℝ) {P : ℕ} (hP : IsWorkerPrefixFeasible w j lam Θ P) :
    selectedWorkerCount w j lam Θ ≤ P := by
  classical
  have h : ∃ Q : ℕ, IsWorkerPrefixFeasible w j lam Θ Q := ⟨P, hP⟩
  rw [selectedWorkerCount_def, dite_eq_left h]
  exact @Nat.find_min' _ (Classical.decPred _) h _ hP

/-- Family of `P* = selectedWorkerCount w j lam Θ` admissible workers selected by taking the
leading feasible prefix of `validWorkerIndices w j`. -/
noncomputable def selectedWorkers {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    (lam Θ : ℝ) (p : Fin (selectedWorkerCount w j lam Θ)) : WorkerNode :=
  w (GetElem.getElem (validWorkerIndices w j) p.1
    (lt_of_lt_of_le p.2 (selectedWorkerCount_le_valid_length w j lam Θ)))

lemma selectedWorkers_def {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    (lam Θ : ℝ) (p : Fin (selectedWorkerCount w j lam Θ)) :
    selectedWorkers w j lam Θ p =
      w (GetElem.getElem (validWorkerIndices w j) p.1
        (lt_of_lt_of_le p.2 (selectedWorkerCount_le_valid_length w j lam Θ))) := rfl

private lemma sum_selectedWorkers_scaledCompRate {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    (lam Θ : ℝ) :
    ∑ p : Fin (selectedWorkerCount w j lam Θ), (selectedWorkers w j lam Θ p).scaledCompRate lam =
      prefixValidScaledCompRate w j lam (selectedWorkerCount w j lam Θ) := by
  symm
  exact prefixValidScaledCompRate_eq_sum_fin w j lam (selectedWorkerCount_le_valid_length w j lam Θ)

/-- Existence and uniqueness of the minimal feasible worker prefix length `P*` when `0 ≤ Θ`,
`0 < lam`, admissible workers have positive mean service time, and total admissible scaled
computation rate is at least `1 + Θ`. -/
theorem existsUnique_min_workerPrefix {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    {lam Θ : ℝ} (hΘ : 0 ≤ Θ) (hlam : 0 < lam)
    (hm : ∀ i : Fin M, IsAdmissibleWorker (w i) j → 0 < (w i).meanServiceTime)
    (htot : 1 + Θ ≤ prefixValidScaledCompRate w j lam (validWorkerIndices w j).length) :
    ∃! PStar : ℕ, IsWorkerPrefixFeasible w j lam Θ PStar ∧
      (∀ P : ℕ, IsWorkerPrefixFeasible w j lam Θ P → PStar ≤ P) ∧
      StrictMonoOn (prefixValidScaledCompRate w j lam)
        (Set.Iic (validWorkerIndices w j).length) := by
  have h1 : 1 ≤ (validWorkerIndices w j).length := one_le_of_prefix_rate_ge w j hΘ htot
  have hex : ∃ P : ℕ, IsWorkerPrefixFeasible w j lam Θ P :=
    ⟨(validWorkerIndices w j).length, h1, le_rfl, htot⟩
  refine ⟨selectedWorkerCount w j lam Θ,
    ⟨isWorkerPrefixFeasible_selectedWorkerCount w j lam Θ hex,
      fun P hP => selectedWorkerCount_le_of_feasible w j lam Θ hP,
      prefixValidScaledCompRate_strictMonoOn w j hlam hm⟩, ?_⟩
  rintro P ⟨hP, hmin, _⟩
  exact le_antisymm (hmin _ (isWorkerPrefixFeasible_selectedWorkerCount w j lam Θ hex))
    (selectedWorkerCount_le_of_feasible w j lam Θ hP)

private lemma getElem_le_of_pairwise_lt_subset {α : Type*} [LinearOrder α] :
    ∀ {A B : List α}, A.Pairwise (· < ·) → B.Pairwise (· < ·) → (∀ x ∈ A, x ∈ B) →
      ∀ (k : ℕ) (hkA : k < A.length) (hkB : k < B.length), B[k] ≤ A[k]
  | [], _, _, _, _, _, hkA, _ => absurd hkA (Nat.not_lt_zero _)
  | a :: _, [], _, _, hsub, _, _, _ => by
    have hmem := hsub a List.mem_cons_self
    simp at hmem
  | a :: A', b :: B', hA, hB, hsub, k, hkA, hkB => by
    have hba : b ≤ a := by
      rcases List.mem_cons.mp (hsub a List.mem_cons_self) with rfl | haB'
      · exact le_rfl
      · exact ((List.pairwise_cons.mp hB).1 a haB').le
    cases k with
    | zero => exact hba
    | succ k' =>
      have hA' : A'.Pairwise (· < ·) := (List.pairwise_cons.mp hA).2
      have hB' : B'.Pairwise (· < ·) := (List.pairwise_cons.mp hB).2
      have hsub' : ∀ x ∈ A', x ∈ B' := fun x hx => by
        have hax : a < x := (List.pairwise_cons.mp hA).1 x hx
        rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx)) with rfl | hxB'
        · exact absurd (lt_of_le_of_lt hba hax) (lt_irrefl _)
        · exact hxB'
      exact getElem_le_of_pairwise_lt_subset hA' hB' hsub' k'
        (Nat.lt_of_succ_lt_succ hkA) (Nat.lt_of_succ_lt_succ hkB)

private lemma sum_valid_subset_le_prefix {M : ℕ} (w : Fin M → WorkerNode)
    (hsort : ∀ i k : Fin M, i ≤ k → (w k).serviceRate ≤ (w i).serviceRate)
    (j : JobSpec) {lam : ℝ} (hlam : 0 < lam) (S : Finset (Fin M))
    (hS : ∀ i ∈ S, IsAdmissibleWorker (w i) j) :
    S.card ≤ (validWorkerIndices w j).length ∧
      ∑ i ∈ S, (w i).scaledCompRate lam ≤ prefixValidScaledCompRate w j lam S.card := by
  classical
  let A : List (Fin M) := S.sort (· ≤ ·)
  let B : List (Fin M) := validWorkerIndices w j
  have hA_len : A.length = S.card := Finset.length_sort (· ≤ ·)
  have hA_nodup : A.Nodup := S.sort_nodup (· ≤ ·)
  have hA_sorted : A.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
  have hA_lt : A.Pairwise (· < ·) :=
    (hA_sorted.and hA_nodup).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have hB_lt : B.Pairwise (· < ·) := pairwise_lt_validWorkerIndices w j
  have hsub : ∀ x ∈ A, x ∈ B := fun x hx =>
    (mem_validWorkerIndices w j x).mpr (hS x ((Finset.mem_sort (· ≤ ·)).mp hx))
  have hcard_le : S.card ≤ B.length := by
    have hsub_fin : S ⊆ B.toFinset := fun x hx => List.mem_toFinset.mpr
      ((mem_validWorkerIndices w j x).mpr (hS x hx))
    exact (Finset.card_le_card hsub_fin).trans
      ((List.toFinset_card_of_nodup (nodup_validWorkerIndices w j)).le)
  have hsum_A : ∑ i ∈ S, (w i).scaledCompRate lam =
      (A.map (fun i => (w i).scaledCompRate lam)).sum := by
    have hto : A.toFinset = S := S.sort_toFinset (· ≤ ·)
    rw [← hto, List.sum_toFinset _ hA_nodup]
  have hA_eq : (A.map (fun i => (w i).scaledCompRate lam)).sum =
      ∑ p : Fin S.card, (w (GetElem.getElem A p.1 (hA_len.symm ▸ p.2))).scaledCompRate lam := by
    have htake : A.take S.card = A := List.take_of_length_le hA_len.le
    have heq := list_take_map_sum_eq_sum_fin A (fun i => (w i).scaledCompRate lam) hA_len.symm.le
    rwa [htake] at heq
  refine ⟨hcard_le, ?_⟩
  rw [hsum_A, hA_eq, prefixValidScaledCompRate_eq_sum_fin w j lam hcard_le]
  refine Finset.sum_le_sum fun p _ => ?_
  have hidx_le : GetElem.getElem B p.1 (lt_of_lt_of_le p.2 hcard_le) ≤
      GetElem.getElem A p.1 (hA_len.symm ▸ p.2) :=
    getElem_le_of_pairwise_lt_subset hA_lt hB_lt hsub p.1 (hA_len.symm ▸ p.2)
      (lt_of_lt_of_le p.2 hcard_le)
  rw [scaledCompRate_eq_serviceRate_div', scaledCompRate_eq_serviceRate_div']
  exact div_le_div_of_nonneg_right (hsort _ _ hidx_le) hlam.le

/-- Cardinality optimality of Optimization Problem 2: any subset `S` of admissible workers with
cumulative scaled computation rate at least `1 + Θ` has at least `selectedWorkerCount w j lam Θ`
workers, and among subsets of size `selectedWorkerCount w j lam Θ` the selected prefix achieves
maximum cumulative scaled computation rate. -/
theorem selectedWorkerCount_le_card_of_valid_subset {M : ℕ} (w : Fin M → WorkerNode)
    (hsort : ∀ i k : Fin M, i ≤ k → (w k).serviceRate ≤ (w i).serviceRate)
    (j : JobSpec) {lam Θ : ℝ} (hΘ : 0 ≤ Θ) (hlam : 0 < lam)
    (S : Finset (Fin M)) (hS_valid : ∀ i ∈ S, IsAdmissibleWorker (w i) j)
    (hS_rate : 1 + Θ ≤ ∑ i ∈ S, (w i).scaledCompRate lam) :
    selectedWorkerCount w j lam Θ ≤ S.card ∧
      (S.card = selectedWorkerCount w j lam Θ →
        ∑ i ∈ S, (w i).scaledCompRate lam ≤
          prefixValidScaledCompRate w j lam (selectedWorkerCount w j lam Θ)) := by
  obtain ⟨hcard_le, hsum_le⟩ := sum_valid_subset_le_prefix w hsort j hlam S hS_valid
  have hrate_pref : 1 + Θ ≤ prefixValidScaledCompRate w j lam S.card := hS_rate.trans hsum_le
  have h1 : 1 ≤ S.card := one_le_of_prefix_rate_ge w j hΘ hrate_pref
  have hfeas : IsWorkerPrefixFeasible w j lam Θ S.card := ⟨h1, hcard_le, hrate_pref⟩
  exact ⟨selectedWorkerCount_le_of_feasible w j lam Θ hfeas, fun hcard => hcard ▸ hsum_le⟩

/-- Selected workers satisfy the no-bottleneck admissibility condition. -/
theorem noBottleneck_selectedWorkers {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    (lam Θ : ℝ) :
    NoBottleneck Finset.univ (selectedWorkers w j lam Θ) j := by
  intro p _
  rw [selectedWorkers_def]
  exact validWorkerIndices_getElem_admissible w j
    (lt_of_lt_of_le p.2 (selectedWorkerCount_le_valid_length w j lam Θ))

/-- Selected workers satisfy cluster-wide stability `lam ≤ ∑ p, (selectedWorkers ... p).serviceRate`
when `0 ≤ Θ` and `0 < lam`. -/
theorem isSystemStable_selectedWorkers {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    {lam Θ : ℝ} (hΘ : 0 ≤ Θ) (hlam : 0 < lam)
    (htot : 1 + Θ ≤ prefixValidScaledCompRate w j lam (validWorkerIndices w j).length) :
    IsSystemStable Finset.univ (selectedWorkers w j lam Θ) lam := by
  have h1 : 1 ≤ (validWorkerIndices w j).length := one_le_of_prefix_rate_ge w j hΘ htot
  have hex : ∃ P : ℕ, IsWorkerPrefixFeasible w j lam Θ P :=
    ⟨(validWorkerIndices w j).length, h1, le_rfl, htot⟩
  have hfeas := isWorkerPrefixFeasible_selectedWorkerCount w j lam Θ hex
  have hsum : 1 ≤ ∑ p : Fin (selectedWorkerCount w j lam Θ),
      (selectedWorkers w j lam Θ p).scaledCompRate lam := by
    rw [sum_selectedWorkers_scaledCompRate]
    linarith [hfeas.2.2]
  rw [isSystemStable_def]
  have hdiv : (∑ p : Fin (selectedWorkerCount w j lam Θ),
      (selectedWorkers w j lam Θ p).scaledCompRate lam) =
      (∑ p : Fin (selectedWorkerCount w j lam Θ),
        (selectedWorkers w j lam Θ p).serviceRate) / lam := by
    simp_rw [scaledCompRate_eq_serviceRate_div', ← Finset.sum_div]
  rw [hdiv, le_div_iff₀ hlam, one_mul] at hsum
  exact hsum

/-- Total scaled computation rate over all admissible workers equals the filtered Finset sum. -/
theorem prefixValidScaledCompRate_length_eq_sum {M : ℕ} (w : Fin M → WorkerNode)
    (j : JobSpec) (lam : ℝ) [DecidablePred fun i => IsAdmissibleWorker (w i) j] :
    prefixValidScaledCompRate w j lam (validWorkerIndices w j).length =
      ∑ i ∈ Finset.univ.filter (fun i => IsAdmissibleWorker (w i) j),
        (w i).scaledCompRate lam := by
  rw [prefixValidScaledCompRate_def, List.take_length,
    ← List.sum_toFinset _ (nodup_validWorkerIndices w j)]
  congr 1; ext i; simp [mem_validWorkerIndices]

/-- Selected workers satisfy cluster-wide stability `lam ≤ ∑ p, (selectedWorkers ... p).serviceRate`
when `1 ≤ j.redundancyRatio` and `j.redundancyRatio - 1 ≤ Θ`. -/
theorem isSystemStable_selectedWorkers_of_redundancy {M : ℕ} (w : Fin M → WorkerNode)
    (j : JobSpec) {lam Θ : ℝ} (hΩ : 1 ≤ j.redundancyRatio)
    (hΘ : j.redundancyRatio - 1 ≤ Θ) (hlam : 0 < lam)
    (htot : 1 + Θ ≤ prefixValidScaledCompRate w j lam (validWorkerIndices w j).length) :
    IsSystemStable Finset.univ (selectedWorkers w j lam Θ) lam :=
  isSystemStable_selectedWorkers w j (by linarith) hlam htot

/-- Selected workers satisfy strict cluster-wide stability
`lam < ∑ p, (selectedWorkers ... p).serviceRate` when `0 < Θ` and `0 < lam`. -/
theorem strict_systemStable_selectedWorkers {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    {lam Θ : ℝ} (hΘ : 0 < Θ) (hlam : 0 < lam)
    (htot : 1 + Θ ≤ prefixValidScaledCompRate w j lam (validWorkerIndices w j).length) :
    lam < ∑ p : Fin (selectedWorkerCount w j lam Θ),
      (selectedWorkers w j lam Θ p).serviceRate := by
  have h1 : 1 ≤ (validWorkerIndices w j).length := one_le_of_prefix_rate_ge w j hΘ.le htot
  have hex : ∃ P : ℕ, IsWorkerPrefixFeasible w j lam Θ P :=
    ⟨(validWorkerIndices w j).length, h1, le_rfl, htot⟩
  have hfeas := isWorkerPrefixFeasible_selectedWorkerCount w j lam Θ hex
  have hsum : 1 < ∑ p : Fin (selectedWorkerCount w j lam Θ),
      (selectedWorkers w j lam Θ p).scaledCompRate lam := by
    rw [sum_selectedWorkers_scaledCompRate]
    linarith [hfeas.2.2]
  exact (one_lt_sum_scaledCompRate_iff Finset.univ (selectedWorkers w j lam Θ) hlam).mp hsum

/-- Selected workers satisfy strict cluster-wide stability
`lam < ∑ p, (selectedWorkers ... p).serviceRate` when `1 < j.redundancyRatio` and
`j.redundancyRatio - 1 ≤ Θ`. -/
theorem strict_systemStable_selectedWorkers_of_redundancy {M : ℕ} (w : Fin M → WorkerNode)
    (j : JobSpec) {lam Θ : ℝ} (hΩ : 1 < j.redundancyRatio)
    (hΘ : j.redundancyRatio - 1 ≤ Θ) (hlam : 0 < lam)
    (htot : 1 + Θ ≤ prefixValidScaledCompRate w j lam (validWorkerIndices w j).length) :
    lam < ∑ p : Fin (selectedWorkerCount w j lam Θ),
      (selectedWorkers w j lam Θ p).serviceRate :=
  strict_systemStable_selectedWorkers w j (by linarith) hlam htot

/-- Existence and uniqueness of the optimal load split minimizing `clusterAvgExecDelay` on the
workers selected by Optimization Problem 2. -/
theorem existsUnique_optSplit_on_selectedWorkers {M : ℕ} (w : Fin M → WorkerNode)
    (j : JobSpec) {lam Θ : ℝ} (hΘ : 0 < Θ) (hlam : 0 < lam)
    (hProb : ∀ i : Fin M, IsAdmissibleWorker (w i) j → IsProbabilityMeasure (w i).serviceLaw)
    (hS2 : ∀ i : Fin M, IsAdmissibleWorker (w i) j → MemLp id 2 (w i).serviceLaw)
    (hm : ∀ i : Fin M, IsAdmissibleWorker (w i) j → 0 < (w i).meanServiceTime)
    (htot : 1 + Θ ≤ prefixValidScaledCompRate w j lam (validWorkerIndices w j).length)
    {φLo : Fin (selectedWorkerCount w j lam Θ) → ℝ}
    (hLo : ∀ p, 0 ≤ φLo p ∧ φLo p < (selectedWorkers w j lam Θ p).scaledCompRate lam)
    (hsumLo : ∑ p, φLo p ≤ 1) :
    let wSel := selectedWorkers w j lam Θ
    ∃ φStar : Fin (selectedWorkerCount w j lam Θ) → ℝ,
      IsSplitFeasible Finset.univ (fun p => (wSel p).scaledCompRate lam) φLo φStar ∧
      IsMinOn (clusterAvgExecDelay Finset.univ wSel j lam)
        {φ | IsSplitFeasible Finset.univ (fun p => (wSel p).scaledCompRate lam) φLo φ} φStar ∧
      ∀ φ, IsSplitFeasible Finset.univ (fun p => (wSel p).scaledCompRate lam) φLo φ →
        IsMinOn (clusterAvgExecDelay Finset.univ wSel j lam)
          {ψ | IsSplitFeasible Finset.univ (fun p => (wSel p).scaledCompRate lam) φLo ψ} φ →
        φ = φStar := by
  intro wSel
  have h1 : 1 ≤ (validWorkerIndices w j).length := one_le_of_prefix_rate_ge w j hΘ.le htot
  have hex : ∃ P : ℕ, IsWorkerPrefixFeasible w j lam Θ P :=
    ⟨(validWorkerIndices w j).length, h1, le_rfl, htot⟩
  have hfeas := isWorkerPrefixFeasible_selectedWorkerCount w j lam Θ hex
  have hpos : 0 < selectedWorkerCount w j lam Θ := Nat.lt_of_lt_of_le Nat.zero_lt_one hfeas.1
  let _ : Nonempty (Fin (selectedWorkerCount w j lam Θ)) := Fin.pos_iff_nonempty.mp hpos
  have hs : (Finset.univ : Finset (Fin (selectedWorkerCount w j lam Θ))).Nonempty :=
    Finset.univ_nonempty
  have hadm : ∀ p : Fin (selectedWorkerCount w j lam Θ), IsAdmissibleWorker (wSel p) j :=
    fun p => noBottleneck_selectedWorkers w j lam Θ p (Finset.mem_univ p)
  have hstab := strict_systemStable_selectedWorkers w j hΘ hlam htot
  obtain ⟨φStar, hφStar, hmin, huniq⟩ := existsUnique_min_clusterAvgExecDelay hs wSel j hlam
    (fun p _ => hProb _ (hadm p)) (fun p _ => hS2 _ (hadm p)) (fun p _ => hm _ (hadm p))
    (fun p _ => hLo p) hsumLo hstab
  exact ⟨φStar, hφStar, hmin, fun φ hφ hφmin => funext fun p =>
    huniq φ hφ hφmin (Finset.mem_univ p)⟩

end WorkerSelection

/-! ### Joint Code Selection and Load Splitting (Algorithm 1) -/

section AlgorithmOne

/-- Restriction of a pool-level lower load bound `φLo : Fin M → ℝ` to the selected worker prefix
`p : Fin (selectedWorkerCount w j lam Θ)`. -/
noncomputable def selectedWorkerPhiLo {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    (lam Θ : ℝ) (φLo : Fin M → ℝ) (p : Fin (selectedWorkerCount w j lam Θ)) : ℝ :=
  φLo (GetElem.getElem (validWorkerIndices w j) p.1
    (lt_of_lt_of_le p.2 (selectedWorkerCount_le_valid_length w j lam Θ)))

lemma selectedWorkerPhiLo_def {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    (lam Θ : ℝ) (φLo : Fin M → ℝ) (p : Fin (selectedWorkerCount w j lam Θ)) :
    selectedWorkerPhiLo w j lam Θ φLo p =
      φLo (GetElem.getElem (validWorkerIndices w j) p.1
        (lt_of_lt_of_le p.2 (selectedWorkerCount_le_valid_length w j lam Θ))) := rfl

@[simp]
lemma selectedWorkerPhiLo_zero {M : ℕ} (w : Fin M → WorkerNode) (j : JobSpec)
    (lam Θ : ℝ) (p : Fin (selectedWorkerCount w j lam Θ)) :
    selectedWorkerPhiLo w j lam Θ (fun _ => 0) p = 0 := rfl

/-- Feasibility of a code option `c` under worker pool `w c`: Optimization Problem 2 selects a
strictly stable worker prefix (`1 < ∑ r_p^comp`) compatible with per-worker lower bounds `φLo c`. -/
def IsCodeOptionFeasible {M : ℕ} {α : Type*} (w : α → Fin M → WorkerNode) (lam : ℝ)
    (spec : α → JobSpec) (margin : α → ℝ) (φLo : α → Fin M → ℝ) (c : α) : Prop :=
  let P := selectedWorkerCount (w c) (spec c) lam (margin c)
  let wSel := selectedWorkers (w c) (spec c) lam (margin c)
  let φLoSel := selectedWorkerPhiLo (w c) (spec c) lam (margin c) (φLo c)
  IsWorkerPrefixFeasible (w c) (spec c) lam (margin c) P ∧
    1 < prefixValidScaledCompRate (w c) (spec c) lam P ∧
    (∀ p : Fin P, 0 ≤ φLoSel p ∧ φLoSel p < (wSel p).scaledCompRate lam) ∧
    ∑ p : Fin P, φLoSel p ≤ 1

lemma isCodeOptionFeasible_def {M : ℕ} {α : Type*} (w : α → Fin M → WorkerNode) (lam : ℝ)
    (spec : α → JobSpec) (margin : α → ℝ) (φLo : α → Fin M → ℝ) (c : α) :
    IsCodeOptionFeasible w lam spec margin φLo c ↔
      let P := selectedWorkerCount (w c) (spec c) lam (margin c)
      let wSel := selectedWorkers (w c) (spec c) lam (margin c)
      let φLoSel := selectedWorkerPhiLo (w c) (spec c) lam (margin c) (φLo c)
      IsWorkerPrefixFeasible (w c) (spec c) lam (margin c) P ∧
        1 < prefixValidScaledCompRate (w c) (spec c) lam P ∧
        (∀ p : Fin P, 0 ≤ φLoSel p ∧ φLoSel p < (wSel p).scaledCompRate lam) ∧
        ∑ p : Fin P, φLoSel p ≤ 1 := Iff.rfl

/-- Sufficient condition for `IsCodeOptionFeasible` when the redundancy margin `margin c` is
strictly positive and total admissible computation rate meets `1 + margin c`. -/
theorem isCodeOptionFeasible_of_pos_margin {M : ℕ} {α : Type*} (w : α → Fin M → WorkerNode)
    (lam : ℝ) (spec : α → JobSpec) (margin : α → ℝ) (φLo : α → Fin M → ℝ) (c : α)
    (hΘ : 0 < margin c)
    (htot : 1 + margin c ≤
      prefixValidScaledCompRate (w c) (spec c) lam (validWorkerIndices (w c) (spec c)).length)
    (hLo : ∀ p : Fin (selectedWorkerCount (w c) (spec c) lam (margin c)),
      0 ≤ selectedWorkerPhiLo (w c) (spec c) lam (margin c) (φLo c) p ∧
        selectedWorkerPhiLo (w c) (spec c) lam (margin c) (φLo c) p <
          (selectedWorkers (w c) (spec c) lam (margin c) p).scaledCompRate lam)
    (hsumLo : ∑ p : Fin (selectedWorkerCount (w c) (spec c) lam (margin c)),
      selectedWorkerPhiLo (w c) (spec c) lam (margin c) (φLo c) p ≤ 1) :
    IsCodeOptionFeasible w lam spec margin φLo c := by
  have h1 : 1 ≤ (validWorkerIndices (w c) (spec c)).length :=
    one_le_of_prefix_rate_ge (w c) (spec c) hΘ.le htot
  have hex : ∃ P : ℕ, IsWorkerPrefixFeasible (w c) (spec c) lam (margin c) P :=
    ⟨(validWorkerIndices (w c) (spec c)).length, h1, le_rfl, htot⟩
  have hpref := isWorkerPrefixFeasible_selectedWorkerCount (w c) (spec c) lam (margin c) hex
  refine ⟨hpref, ?_, hLo, hsumLo⟩
  linarith [hpref.2.2]

/-- Sufficient condition for `IsCodeOptionFeasible` with zero minimum load (`φLo = 0`) and
strictly positive margin `margin c`. -/
theorem isCodeOptionFeasible_zero_phiLo {M : ℕ} {α : Type*} (w : α → Fin M → WorkerNode)
    {lam : ℝ} (hlam : 0 < lam) (spec : α → JobSpec) (margin : α → ℝ) (c : α)
    (hΘ : 0 < margin c)
    (hm : ∀ i : Fin M, IsAdmissibleWorker (w c i) (spec c) → 0 < (w c i).meanServiceTime)
    (htot : 1 + margin c ≤
      prefixValidScaledCompRate (w c) (spec c) lam (validWorkerIndices (w c) (spec c)).length) :
    IsCodeOptionFeasible w lam spec margin (fun _ _ => 0) c := by
  refine isCodeOptionFeasible_of_pos_margin w lam spec margin (fun _ _ => 0) c hΘ htot
    (fun p => ⟨le_rfl, ?_⟩) (by simp)
  have hadm := noBottleneck_selectedWorkers (w c) (spec c) lam (margin c) p (Finset.mem_univ p)
  exact scaledCompRate_pos_of_mean_pos hlam (hm _ hadm)

/-- Predicate asserting that `φ` is a feasible load split minimizing `clusterAvgExecDelay`
on the workers selected for code option `c`. -/
def IsCodeOptSplit {M : ℕ} {α : Type*} (w : α → Fin M → WorkerNode) (lam : ℝ)
    (spec : α → JobSpec) (margin : α → ℝ) (φLo : α → Fin M → ℝ) (c : α)
    (φ : Fin (selectedWorkerCount (w c) (spec c) lam (margin c)) → ℝ) : Prop :=
  let wSel := selectedWorkers (w c) (spec c) lam (margin c)
  let φLoSel := selectedWorkerPhiLo (w c) (spec c) lam (margin c) (φLo c)
  IsSplitFeasible Finset.univ (fun p => (wSel p).scaledCompRate lam) φLoSel φ ∧
    IsMinOn (clusterAvgExecDelay Finset.univ wSel (spec c) lam)
      {ψ | IsSplitFeasible Finset.univ (fun p => (wSel p).scaledCompRate lam) φLoSel ψ} φ

lemma isCodeOptSplit_def {M : ℕ} {α : Type*} (w : α → Fin M → WorkerNode) (lam : ℝ)
    (spec : α → JobSpec) (margin : α → ℝ) (φLo : α → Fin M → ℝ) (c : α)
    (φ : Fin (selectedWorkerCount (w c) (spec c) lam (margin c)) → ℝ) :
    IsCodeOptSplit w lam spec margin φLo c φ ↔
      let wSel := selectedWorkers (w c) (spec c) lam (margin c)
      let φLoSel := selectedWorkerPhiLo (w c) (spec c) lam (margin c) (φLo c)
      IsSplitFeasible Finset.univ (fun p => (wSel p).scaledCompRate lam) φLoSel φ ∧
        IsMinOn (clusterAvgExecDelay Finset.univ wSel (spec c) lam)
          {ψ | IsSplitFeasible Finset.univ (fun p => (wSel p).scaledCompRate lam) φLoSel ψ} φ :=
  Iff.rfl

/-- Optimal load split on the workers selected for code option `c` (defaulting to `0` when
infeasible). -/
noncomputable def codeOptSplit {M : ℕ} {α : Type*} (w : α → Fin M → WorkerNode) (lam : ℝ)
    (spec : α → JobSpec) (margin : α → ℝ) (φLo : α → Fin M → ℝ) (c : α) :
    Fin (selectedWorkerCount (w c) (spec c) lam (margin c)) → ℝ := by
  classical
  exact if h : ∃ φ, IsCodeOptSplit w lam spec margin φLo c φ then Classical.choose h else fun _ => 0

lemma codeOptSplit_def {M : ℕ} {α : Type*} (w : α → Fin M → WorkerNode) (lam : ℝ)
    (spec : α → JobSpec) (margin : α → ℝ) (φLo : α → Fin M → ℝ) (c : α) :
    codeOptSplit w lam spec margin φLo c =
      @dite (Fin (selectedWorkerCount (w c) (spec c) lam (margin c)) → ℝ)
        (∃ φ, IsCodeOptSplit w lam spec margin φLo c φ) (Classical.propDecidable _)
        (fun h => Classical.choose h) (fun _ _ => 0) := by
  classical
  rfl

/-- Minimum average job execution delay `D_exe` achieved by code option `c` under Optimization
Problem 2 worker selection and Optimization Problem 1 optimal load splitting. -/
noncomputable def codeOptExecDelay {M : ℕ} {α : Type*} (w : α → Fin M → WorkerNode) (lam : ℝ)
    (spec : α → JobSpec) (margin : α → ℝ) (φLo : α → Fin M → ℝ) (c : α) : ℝ :=
  clusterAvgExecDelay Finset.univ (selectedWorkers (w c) (spec c) lam (margin c)) (spec c) lam
    (codeOptSplit w lam spec margin φLo c)

lemma codeOptExecDelay_def {M : ℕ} {α : Type*} (w : α → Fin M → WorkerNode) (lam : ℝ)
    (spec : α → JobSpec) (margin : α → ℝ) (φLo : α → Fin M → ℝ) (c : α) :
    codeOptExecDelay w lam spec margin φLo c =
      clusterAvgExecDelay Finset.univ (selectedWorkers (w c) (spec c) lam (margin c))
        (spec c) lam (codeOptSplit w lam spec margin φLo c) := rfl

/-- Existence and uniqueness of the optimal load split for any feasible code option `c`. -/
theorem existsUnique_codeOptSplit_of_feasible {M : ℕ} {α : Type*} (w : α → Fin M → WorkerNode)
    {lam : ℝ} (hlam : 0 < lam) (spec : α → JobSpec) (margin : α → ℝ) (φLo : α → Fin M → ℝ)
    (c : α)
    (hProb : ∀ i : Fin M, IsAdmissibleWorker (w c i) (spec c) →
      IsProbabilityMeasure (w c i).serviceLaw)
    (hS2 : ∀ i : Fin M, IsAdmissibleWorker (w c i) (spec c) →
      MemLp id 2 (w c i).serviceLaw)
    (hm : ∀ i : Fin M, IsAdmissibleWorker (w c i) (spec c) → 0 < (w c i).meanServiceTime)
    (hc : IsCodeOptionFeasible w lam spec margin φLo c) :
    ∃ φStar, IsCodeOptSplit w lam spec margin φLo c φStar ∧
      ∀ φ, IsCodeOptSplit w lam spec margin φLo c φ → φ = φStar := by
  obtain ⟨hpref, hlt, hLo, hsumLo⟩ := hc
  let wSel := selectedWorkers (w c) (spec c) lam (margin c)
  have hpos : 0 < selectedWorkerCount (w c) (spec c) lam (margin c) :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one hpref.1
  let _ : Nonempty (Fin (selectedWorkerCount (w c) (spec c) lam (margin c))) :=
    Fin.pos_iff_nonempty.mp hpos
  have hs :
      (Finset.univ : Finset (Fin (selectedWorkerCount (w c) (spec c) lam (margin c)))).Nonempty :=
    Finset.univ_nonempty
  have hadm : ∀ p : Fin (selectedWorkerCount (w c) (spec c) lam (margin c)),
      IsAdmissibleWorker (wSel p) (spec c) :=
    fun p => noBottleneck_selectedWorkers (w c) (spec c) lam (margin c) p (Finset.mem_univ p)
  have hsum_gt : 1 < ∑ p : Fin (selectedWorkerCount (w c) (spec c) lam (margin c)),
      (wSel p).scaledCompRate lam := by
    rw [sum_selectedWorkers_scaledCompRate]
    exact hlt
  have hstab : lam < ∑ p : Fin (selectedWorkerCount (w c) (spec c) lam (margin c)),
      (wSel p).serviceRate :=
    (one_lt_sum_scaledCompRate_iff Finset.univ wSel hlam).mp hsum_gt
  obtain ⟨φStar, hφStar, hmin, huniq⟩ := existsUnique_min_clusterAvgExecDelay hs wSel (spec c)
    hlam (fun p _ => hProb _ (hadm p)) (fun p _ => hS2 _ (hadm p)) (fun p _ => hm _ (hadm p))
    (fun p _ => hLo p) hsumLo hstab
  exact ⟨φStar, ⟨hφStar, hmin⟩, fun φ hφ => funext fun p =>
    huniq φ hφ.1 hφ.2 (Finset.mem_univ p)⟩

/-- `codeOptSplit` satisfies `IsCodeOptSplit` for every feasible code option `c`. -/
theorem codeOptSplit_isCodeOptSplit {M : ℕ} {α : Type*} (w : α → Fin M → WorkerNode)
    {lam : ℝ} (hlam : 0 < lam) (spec : α → JobSpec) (margin : α → ℝ) (φLo : α → Fin M → ℝ)
    (c : α)
    (hProb : ∀ i : Fin M, IsAdmissibleWorker (w c i) (spec c) →
      IsProbabilityMeasure (w c i).serviceLaw)
    (hS2 : ∀ i : Fin M, IsAdmissibleWorker (w c i) (spec c) →
      MemLp id 2 (w c i).serviceLaw)
    (hm : ∀ i : Fin M, IsAdmissibleWorker (w c i) (spec c) → 0 < (w c i).meanServiceTime)
    (hc : IsCodeOptionFeasible w lam spec margin φLo c) :
    IsCodeOptSplit w lam spec margin φLo c (codeOptSplit w lam spec margin φLo c) := by
  classical
  obtain ⟨φStar, hφStar, _⟩ :=
    existsUnique_codeOptSplit_of_feasible w hlam spec margin φLo c hProb hS2 hm hc
  have hex : ∃ φ, IsCodeOptSplit w lam spec margin φLo c φ := ⟨φStar, hφStar⟩
  rw [codeOptSplit_def, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Any feasible optimal split for code option `c` equals `codeOptSplit`. -/
theorem codeOptSplit_eq_of_isCodeOptSplit {M : ℕ} {α : Type*} (w : α → Fin M → WorkerNode)
    {lam : ℝ} (hlam : 0 < lam) (spec : α → JobSpec) (margin : α → ℝ) (φLo : α → Fin M → ℝ)
    (c : α)
    (hProb : ∀ i : Fin M, IsAdmissibleWorker (w c i) (spec c) →
      IsProbabilityMeasure (w c i).serviceLaw)
    (hS2 : ∀ i : Fin M, IsAdmissibleWorker (w c i) (spec c) →
      MemLp id 2 (w c i).serviceLaw)
    (hm : ∀ i : Fin M, IsAdmissibleWorker (w c i) (spec c) → 0 < (w c i).meanServiceTime)
    (hc : IsCodeOptionFeasible w lam spec margin φLo c)
    {φ : Fin (selectedWorkerCount (w c) (spec c) lam (margin c)) → ℝ}
    (hφ : IsCodeOptSplit w lam spec margin φLo c φ) :
    φ = codeOptSplit w lam spec margin φLo c := by
  obtain ⟨φStar, _, huniq⟩ :=
    existsUnique_codeOptSplit_of_feasible w hlam spec margin φLo c hProb hS2 hm hc
  exact (huniq φ hφ).trans
    (huniq _ (codeOptSplit_isCodeOptSplit w hlam spec margin φLo c hProb hS2 hm hc)).symm

/-- `codeOptExecDelay` lower-bounds `clusterAvgExecDelay` over every feasible load split on the
selected workers for code option `c`. -/
theorem codeOptExecDelay_le_of_feasible {M : ℕ} {α : Type*} (w : α → Fin M → WorkerNode)
    {lam : ℝ} (hlam : 0 < lam) (spec : α → JobSpec) (margin : α → ℝ) (φLo : α → Fin M → ℝ)
    (c : α)
    (hProb : ∀ i : Fin M, IsAdmissibleWorker (w c i) (spec c) →
      IsProbabilityMeasure (w c i).serviceLaw)
    (hS2 : ∀ i : Fin M, IsAdmissibleWorker (w c i) (spec c) →
      MemLp id 2 (w c i).serviceLaw)
    (hm : ∀ i : Fin M, IsAdmissibleWorker (w c i) (spec c) → 0 < (w c i).meanServiceTime)
    (hc : IsCodeOptionFeasible w lam spec margin φLo c)
    {φ : Fin (selectedWorkerCount (w c) (spec c) lam (margin c)) → ℝ}
    (hφ : IsSplitFeasible Finset.univ
      (fun p => (selectedWorkers (w c) (spec c) lam (margin c) p).scaledCompRate lam)
      (selectedWorkerPhiLo (w c) (spec c) lam (margin c) (φLo c)) φ) :
    codeOptExecDelay w lam spec margin φLo c ≤
      clusterAvgExecDelay Finset.univ (selectedWorkers (w c) (spec c) lam (margin c))
        (spec c) lam φ :=
  (codeOptSplit_isCodeOptSplit w hlam spec margin φLo c hProb hS2 hm hc).2 hφ

/-- Identification of `codeOptSplit` and `codeOptExecDelay` via any KKT multiplier `η` achieving
unit water-filling sum `optSplitSum ... η = 1`. -/
theorem codeOptExecDelay_eq_of_optSplitSum {M : ℕ} {α : Type*} (w : α → Fin M → WorkerNode)
    {lam : ℝ} (hlam : 0 < lam) (spec : α → JobSpec) (margin : α → ℝ) (φLo : α → Fin M → ℝ)
    (c : α)
    (hProb : ∀ i : Fin M, IsAdmissibleWorker (w c i) (spec c) →
      IsProbabilityMeasure (w c i).serviceLaw)
    (hS2 : ∀ i : Fin M, IsAdmissibleWorker (w c i) (spec c) →
      MemLp id 2 (w c i).serviceLaw)
    (hm : ∀ i : Fin M, IsAdmissibleWorker (w c i) (spec c) → 0 < (w c i).meanServiceTime)
    (hc : IsCodeOptionFeasible w lam spec margin φLo c) {η : ℝ}
    (hsum : optSplitSum Finset.univ
      (fun p => (selectedWorkers (w c) (spec c) lam (margin c) p).scaledCompRate lam)
      (fun p => (selectedWorkers (w c) (spec c) lam (margin c) p).scaledCommRate (spec c) lam)
      (fun p => (selectedWorkers (w c) (spec c) lam (margin c) p).secondMomentCoeff lam)
      (selectedWorkerPhiLo (w c) (spec c) lam (margin c) (φLo c)) η = 1) :
    let wSel := selectedWorkers (w c) (spec c) lam (margin c)
    let φEta := fun p => optSplitCoord ((wSel p).scaledCompRate lam)
      ((wSel p).scaledCommRate (spec c) lam) ((wSel p).secondMomentCoeff lam)
      (selectedWorkerPhiLo (w c) (spec c) lam (margin c) (φLo c) p) η
    codeOptSplit w lam spec margin φLo c = φEta ∧
      codeOptExecDelay w lam spec margin φLo c =
        clusterAvgExecDelay Finset.univ wSel (spec c) lam φEta := by
  intro wSel φEta
  have hpref := hc.1
  have hLo := hc.2.2.1
  have hpos : 0 < selectedWorkerCount (w c) (spec c) lam (margin c) :=
    Nat.lt_of_lt_of_le Nat.zero_lt_one hpref.1
  let _ : Nonempty (Fin (selectedWorkerCount (w c) (spec c) lam (margin c))) :=
    Fin.pos_iff_nonempty.mp hpos
  have hs :
      (Finset.univ : Finset (Fin (selectedWorkerCount (w c) (spec c) lam (margin c)))).Nonempty :=
    Finset.univ_nonempty
  have hadm : ∀ p : Fin (selectedWorkerCount (w c) (spec c) lam (margin c)),
      IsAdmissibleWorker (wSel p) (spec c) :=
    fun p => noBottleneck_selectedWorkers (w c) (spec c) lam (margin c) p (Finset.mem_univ p)
  have hkkt := isMinOn_clusterAvgExecDelay_of_sum_eq_one hs wSel (spec c) hlam
    (fun p _ => hProb _ (hadm p)) (fun p _ => hS2 _ (hadm p)) (fun p _ => hm _ (hadm p))
    (fun p _ => hLo p) hsum
  have heq : φEta = codeOptSplit w lam spec margin φLo c :=
    codeOptSplit_eq_of_isCodeOptSplit w hlam spec margin φLo c hProb hS2 hm hc hkkt
  exact ⟨heq.symm, by rw [codeOptExecDelay_def, heq]⟩

/-- Existence of an optimal code option `c* ∈ C` minimizing `codeOptExecDelay` over all feasible
candidates in `C` (Algorithm 1 outer loop). -/
theorem exists_alg1_optCode {M : ℕ} {α : Type*} (C : Finset α)
    (w : α → Fin M → WorkerNode) (lam : ℝ) (spec : α → JobSpec) (margin : α → ℝ)
    (φLo : α → Fin M → ℝ)
    (hFeas : ∃ c ∈ C, IsCodeOptionFeasible w lam spec margin φLo c) :
    ∃ cStar ∈ C, IsCodeOptionFeasible w lam spec margin φLo cStar ∧
      ∀ c ∈ C, IsCodeOptionFeasible w lam spec margin φLo c →
        codeOptExecDelay w lam spec margin φLo cStar ≤
          codeOptExecDelay w lam spec margin φLo c := by
  classical
  let Cfeas := C.filter (fun c => decide (IsCodeOptionFeasible w lam spec margin φLo c))
  have hne : Cfeas.Nonempty := by
    obtain ⟨c₀, hc₀, hfc₀⟩ := hFeas
    exact ⟨c₀, Finset.mem_filter.mpr ⟨hc₀, decide_eq_true hfc₀⟩⟩
  obtain ⟨cStar, hcStar_mem, hcStar_min⟩ :=
    Finset.exists_min_image Cfeas (codeOptExecDelay w lam spec margin φLo) hne
  rw [Finset.mem_filter, decide_eq_true_eq] at hcStar_mem
  refine ⟨cStar, hcStar_mem.1, hcStar_mem.2, fun c hc hfc => ?_⟩
  exact hcStar_min c (Finset.mem_filter.mpr ⟨hc, decide_eq_true hfc⟩)

/-- Joint two-stage optimality of Algorithm 1: there exists a feasible code choice `c* ∈ C` whose
selected worker prefix `w*` and optimal split `φ*` satisfy bottleneck admissibility, cluster
stability, split feasibility, and minimize `clusterAvgExecDelay` jointly over all feasible `(c, φ)`
pairs on the Optimization Problem 2 selected worker prefixes. -/
theorem alg1_joint_optimality {M : ℕ} {α : Type*} (C : Finset α)
    (w : α → Fin M → WorkerNode) {lam : ℝ} (hlam : 0 < lam)
    (spec : α → JobSpec) (margin : α → ℝ) (φLo : α → Fin M → ℝ)
    (hProb : ∀ c ∈ C, ∀ i : Fin M, IsProbabilityMeasure (w c i).serviceLaw)
    (hS2 : ∀ c ∈ C, ∀ i : Fin M, MemLp id 2 (w c i).serviceLaw)
    (hm : ∀ c ∈ C, ∀ i : Fin M, 0 < (w c i).meanServiceTime)
    (hFeas : ∃ c ∈ C, IsCodeOptionFeasible w lam spec margin φLo c) :
    ∃ cStar ∈ C,
      IsCodeOptionFeasible w lam spec margin φLo cStar ∧
      let wStar := selectedWorkers (w cStar) (spec cStar) lam (margin cStar)
      let φStar := codeOptSplit w lam spec margin φLo cStar
      NoBottleneck Finset.univ wStar (spec cStar) ∧
      IsSystemStable Finset.univ wStar lam ∧
      IsSplitFeasible Finset.univ (fun p => (wStar p).scaledCompRate lam)
        (selectedWorkerPhiLo (w cStar) (spec cStar) lam (margin cStar) (φLo cStar)) φStar ∧
      ∀ c ∈ C, IsCodeOptionFeasible w lam spec margin φLo c →
        ∀ φ : Fin (selectedWorkerCount (w c) (spec c) lam (margin c)) → ℝ,
          IsSplitFeasible Finset.univ
            (fun p => (selectedWorkers (w c) (spec c) lam (margin c) p).scaledCompRate lam)
            (selectedWorkerPhiLo (w c) (spec c) lam (margin c) (φLo c)) φ →
          clusterAvgExecDelay Finset.univ wStar (spec cStar) lam φStar ≤
            clusterAvgExecDelay Finset.univ
              (selectedWorkers (w c) (spec c) lam (margin c)) (spec c) lam φ := by
  obtain ⟨cStar, hcStar_mem, hcStar_feas, hcStar_min⟩ :=
    exists_alg1_optCode C w lam spec margin φLo hFeas
  let wStar := selectedWorkers (w cStar) (spec cStar) lam (margin cStar)
  let φStar := codeOptSplit w lam spec margin φLo cStar
  have hoptStar := codeOptSplit_isCodeOptSplit w hlam spec margin φLo cStar
    (fun i _ => hProb cStar hcStar_mem i) (fun i _ => hS2 cStar hcStar_mem i)
    (fun i _ => hm cStar hcStar_mem i) hcStar_feas
  have hstabStar : IsSystemStable Finset.univ wStar lam :=
    isSystemStable_of_isWorkerStable wStar hlam hoptStar.1.2
      (fun p hp => (hoptStar.1.1 p hp).2.le)
  refine ⟨cStar, hcStar_mem, hcStar_feas,
    noBottleneck_selectedWorkers (w cStar) (spec cStar) lam (margin cStar),
    hstabStar, hoptStar.1, fun c hc hfc φ hφ => ?_⟩
  calc clusterAvgExecDelay Finset.univ wStar (spec cStar) lam φStar
      = codeOptExecDelay w lam spec margin φLo cStar := rfl
    _ ≤ codeOptExecDelay w lam spec margin φLo c := hcStar_min c hc hfc
    _ ≤ clusterAvgExecDelay Finset.univ
          (selectedWorkers (w c) (spec c) lam (margin c)) (spec c) lam φ :=
        codeOptExecDelay_le_of_feasible w hlam spec margin φLo c
          (fun i _ => hProb c hc i) (fun i _ => hS2 c hc i) (fun i _ => hm c hc i) hfc hφ

end AlgorithmOne

/-! ### PolyDot End-to-End Integration (Example 2) -/

section PolyDotIntegration

/-- Heterogeneous `M/M/1` worker pool induced by operation rates `μ`, communication rates `c`,
matrix dimension `N`, redundancy ratio `Ω`, and PolyDot split parameters `(s, t)`. -/
noncomputable def polyDotWorkerPool {M : ℕ} (μ c : Fin M → ℝ) (N : ℕ) (Ω : ℝ)
    (code : ℕ × ℕ) : Fin M → WorkerNode :=
  fun i => mm1Worker (μ i / polyDotComplexity code.1 code.2 N Ω) (c i)

lemma polyDotWorkerPool_def {M : ℕ} (μ c : Fin M → ℝ) (N : ℕ) (Ω : ℝ) (code : ℕ × ℕ) :
    polyDotWorkerPool μ c N Ω code =
      fun i => mm1Worker (μ i / polyDotComplexity code.1 code.2 N Ω) (c i) := rfl

/-- Full-job service rate `μ_i / C(s, t)` of worker `i` in `polyDotWorkerPool`. -/
theorem polyDotWorkerPool_serviceRate {M : ℕ} (μ c : Fin M → ℝ) {s t N : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hN : 0 < N) {Ω : ℝ} (hΩ : 0 < Ω) (i : Fin M)
    (hμ : 0 < μ i) :
    (polyDotWorkerPool μ c N Ω (s, t) i).serviceRate =
      μ i / polyDotComplexity s t N Ω := by
  have hC : 0 < polyDotComplexity s t N Ω := polyDotComplexity_pos hs ht hN hΩ
  rw [polyDotWorkerPool_def]
  exact mm1Worker_serviceRate (div_pos hμ hC) (c i)

/-- Scaled computation rate `(μ_i / C(s, t)) / lam` of worker `i` in `polyDotWorkerPool`. -/
theorem polyDotWorkerPool_scaledCompRate {M : ℕ} (μ c : Fin M → ℝ) {s t N : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hN : 0 < N) {Ω : ℝ} (hΩ : 0 < Ω) (i : Fin M)
    (hμ : 0 < μ i) (lam : ℝ) :
    (polyDotWorkerPool μ c N Ω (s, t) i).scaledCompRate lam =
      (μ i / polyDotComplexity s t N Ω) / lam := by
  have hC : 0 < polyDotComplexity s t N Ω := polyDotComplexity_pos hs ht hN hΩ
  rw [polyDotWorkerPool_def]
  exact mm1Worker_scaledCompRate (div_pos hμ hC) (c i) lam

/-- Non-increasing operation rates `μ` induce non-increasing service rates in
`polyDotWorkerPool`. -/
theorem polyDotWorkerPool_sorted {M : ℕ} (μ c : Fin M → ℝ) {s t N : ℕ}
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hN : 0 < N) {Ω : ℝ} (hΩ : 0 < Ω)
    (hμ : ∀ i : Fin M, 0 < μ i)
    (hsort : ∀ i k : Fin M, i ≤ k → μ k ≤ μ i) :
    ∀ i k : Fin M, i ≤ k →
      (polyDotWorkerPool μ c N Ω (s, t) k).serviceRate ≤
        (polyDotWorkerPool μ c N Ω (s, t) i).serviceRate := by
  intro i k hik
  have hC : 0 < polyDotComplexity s t N Ω := polyDotComplexity_pos hs ht hN hΩ
  rw [polyDotWorkerPool_serviceRate μ c hs ht hN hΩ i (hμ i),
    polyDotWorkerPool_serviceRate μ c hs ht hN hΩ k (hμ k)]
  exact div_le_div_of_nonneg_right (hsort i k hik) hC.le

private lemma mul_le_mul_iff_of_eq_pos (f : ℝ) {A B x y : ℝ} (hf : 0 < f)
    (hA : A = f * x) (hB : B = f * y) : A ≤ B ↔ x ≤ y := by
  rw [hA, hB, mul_le_mul_iff_of_pos_left hf]

/-- Algebraic characterization of worker admissibility for `polyDotWorkerPool` under
`polyDotJobSpec`. -/
theorem isAdmissibleWorker_polyDotWorkerPool_iff {M m s t N : ℕ}
    (μ c : Fin M → ℝ) (hcode : (s, t) ∈ polyDotCodePairs m) (hN : 0 < N)
    {Ω μEnc μDec : ℝ} (hΩ : 0 < Ω) (hμEnc : 0 < μEnc) (hμDec : 0 < μDec)
    (i : Fin M) (hμ : 0 < μ i) :
    IsAdmissibleWorker (polyDotWorkerPool μ c N Ω (s, t) i)
        (polyDotJobSpec s t N Ω μEnc μDec) ↔
      (s : ℝ) * (t : ℝ) ^ 2 * μ i ≤ μEnc * (N : ℝ) ∧
        2 * (t : ℝ) * μ i ≤ c i * (N : ℝ) ∧
        (s : ℝ) * μ i ≤ c i * (N : ℝ) ∧
        (s : ℝ) * (t : ℝ) ^ 2 * ((N : ℝ) ^ 2 + (polyDotCriticalTasks s t : ℝ) ^ 2) * μ i ≤
          μDec * Ω * (N : ℝ) ^ 3 := by
  obtain ⟨hs, _, ht, _, _⟩ := mem_polyDotCodePairs.mp hcode
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hK_pos : (0 : ℝ) < polyDotCriticalTasks s t :=
    Nat.cast_pos.mpr (polyDotCriticalTasks_pos hs ht)
  have hC_pos : 0 < polyDotComplexity s t N Ω := polyDotComplexity_pos hs ht hN hΩ
  have hIin_pos : 0 < polyDotInputSize s t N Ω := polyDotInputSize_pos hs ht hN hΩ
  have hIout_pos : 0 < polyDotOutputSize s t N Ω := polyDotOutputSize_pos hs ht hN hΩ
  have hTenc_pos : 0 < polyDotEncTime s t N Ω μEnc := polyDotEncTime_pos hs ht hN hΩ hμEnc
  have hTdec_pos : 0 < polyDotDecTime s t N μDec := polyDotDecTime_pos hs ht N hμDec
  have hsrate : (polyDotWorkerPool μ c N Ω (s, t) i).serviceRate =
      μ i / polyDotComplexity s t N Ω :=
    polyDotWorkerPool_serviceRate μ c hs ht hN hΩ i hμ
  have hcomm : (polyDotWorkerPool μ c N Ω (s, t) i).commRate = c i := rfl
  rw [isAdmissibleWorker_def, hsrate, JobSpec.encRate_def, WorkerNode.incomingRate_def,
    WorkerNode.outgoingRate_def, JobSpec.decRate_def, hcomm,
    polyDotJobSpec_encTime, polyDotJobSpec_inputSize, polyDotJobSpec_outputSize,
    polyDotJobSpec_decTime]
  have h1 : μ i / polyDotComplexity s t N Ω ≤ 1 / polyDotEncTime s t N Ω μEnc ↔
      (s : ℝ) * (t : ℝ) ^ 2 * μ i ≤ μEnc * (N : ℝ) := by
    rw [div_le_div_iff₀ hC_pos hTenc_pos, one_mul, polyDotEncTime_def, polyDotComplexity_def,
      ← mul_div_assoc, div_le_div_iff₀ hμEnc (by positivity)]
    exact mul_le_mul_iff_of_eq_pos ((polyDotCriticalTasks s t : ℝ) * Ω * (N : ℝ) ^ 2)
      (by positivity) (by ring) (by ring)
  have h2 : μ i / polyDotComplexity s t N Ω ≤ c i / polyDotInputSize s t N Ω ↔
      2 * (t : ℝ) * μ i ≤ c i * (N : ℝ) := by
    rw [div_le_div_iff₀ hC_pos hIin_pos, polyDotInputSize_def, polyDotComplexity_def,
      ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_iff_of_eq_pos
      ((polyDotCriticalTasks s t : ℝ) * Ω * (N : ℝ) ^ 2 * ((s : ℝ) * (t : ℝ)))
      (by positivity) (by ring) (by ring)
  have h3 : μ i / polyDotComplexity s t N Ω ≤ c i / polyDotOutputSize s t N Ω ↔
      (s : ℝ) * μ i ≤ c i * (N : ℝ) := by
    rw [div_le_div_iff₀ hC_pos hIout_pos, polyDotOutputSize_def, polyDotComplexity_def,
      ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_iff_of_eq_pos
      ((polyDotCriticalTasks s t : ℝ) * Ω * (N : ℝ) ^ 2 * (t : ℝ) ^ 2)
      (by positivity) (by ring) (by ring)
  have h4 : μ i / polyDotComplexity s t N Ω ≤ 1 / polyDotDecTime s t N μDec ↔
      (s : ℝ) * (t : ℝ) ^ 2 * ((N : ℝ) ^ 2 + (polyDotCriticalTasks s t : ℝ) ^ 2) * μ i ≤
        μDec * Ω * (N : ℝ) ^ 3 := by
    rw [div_le_div_iff₀ hC_pos hTdec_pos, one_mul, polyDotDecTime_def, polyDotComplexity_def,
      ← mul_div_assoc, div_le_div_iff₀ hμDec (by positivity)]
    exact mul_le_mul_iff_of_eq_pos (polyDotCriticalTasks s t : ℝ) hK_pos (by ring) (by ring)
  rw [h1, h2, h3, h4]

/-- End-to-end Algorithm 1 existence and matrix-multiplication recovery for PolyDot codes
`polyDotCodePairs m` (`1 ≤ m`, `m ∣ N`): produces an optimal `(s*, t*) ∈ polyDotCodePairs m`,
selected workers `w*`, and load split `φ*` minimizing `clusterAvgExecDelay` across all feasible
code pairs and splits, together with exact Lagrange decoding of `A * B` over any field `F`. -/
theorem exists_polyDot_alg1_optimal {M m N : ℕ} (hmN : m ∣ N) (hN : 0 < N)
    (μ c : Fin M → ℝ) (hμ : ∀ i : Fin M, 0 < μ i) {Ω μEnc μDec lam : ℝ}
    (hΩ : 0 < Ω) (hlam : 0 < lam) (margin : ℕ × ℕ → ℝ) (φLo : ℕ × ℕ → Fin M → ℝ)
    (hFeas : ∃ code ∈ polyDotCodePairs m,
      IsCodeOptionFeasible (polyDotWorkerPool μ c N Ω) lam
        (fun p => polyDotJobSpec p.1 p.2 N Ω μEnc μDec) margin φLo code) :
    let w := polyDotWorkerPool μ c N Ω
    let spec : ℕ × ℕ → JobSpec := fun p => polyDotJobSpec p.1 p.2 N Ω μEnc μDec
    ∃ codeStar ∈ polyDotCodePairs m,
      IsCodeOptionFeasible w lam spec margin φLo codeStar ∧
      let wStar := selectedWorkers (w codeStar) (spec codeStar) lam (margin codeStar)
      let φStar := codeOptSplit w lam spec margin φLo codeStar
      NoBottleneck Finset.univ wStar (spec codeStar) ∧
      IsSystemStable Finset.univ wStar lam ∧
      IsSplitFeasible Finset.univ (fun p => (wStar p).scaledCompRate lam)
        (selectedWorkerPhiLo (w codeStar) (spec codeStar) lam (margin codeStar) (φLo codeStar))
        φStar ∧
      (∀ code ∈ polyDotCodePairs m, IsCodeOptionFeasible w lam spec margin φLo code →
        ∀ φ : Fin (selectedWorkerCount (w code) (spec code) lam (margin code)) → ℝ,
          IsSplitFeasible Finset.univ
            (fun p => (selectedWorkers (w code) (spec code) lam (margin code) p).scaledCompRate lam)
            (selectedWorkerPhiLo (w code) (spec code) lam (margin code) (φLo code)) φ →
          clusterAvgExecDelay Finset.univ wStar (spec codeStar) lam φStar ≤
            clusterAvgExecDelay Finset.univ
              (selectedWorkers (w code) (spec code) lam (margin code)) (spec code) lam φ) ∧
      ∃ (d₁ d₂ : ℕ) (ht : codeStar.2 * d₁ = N) (hs : codeStar.1 * d₂ = N),
        ∀ (F : Type*) [Field F] (A B : Matrix (Fin N) (Fin N) F)
          (x : Fin (polyDotCriticalTasks codeStar.1 codeStar.2) → F),
          Function.Injective x →
          (polyDotDecode codeStar.1 codeStar.2 x
              (fun idx =>
                evalMatrixPoly (polyDotA codeStar.1 codeStar.2
                  (splitSquareMatrix ht hs A)) (x idx) *
                evalMatrixPoly (polyDotB codeStar.1 codeStar.2
                  (splitSquareMatrix hs ht B)) (x idx))).submatrix
              (finCongr ht.symm) (finCongr ht.symm) = A * B := by
  intro w spec
  have hProb : ∀ code ∈ polyDotCodePairs m, ∀ i : Fin M,
      IsProbabilityMeasure (w code i).serviceLaw := fun code hcode i => by
    obtain ⟨hs, _, ht, _, _⟩ := mem_polyDotCodePairs.mp hcode
    exact mm1Worker_isProbabilityMeasure (div_pos (hμ i) (polyDotComplexity_pos hs ht hN hΩ)) _
  have hS2 : ∀ code ∈ polyDotCodePairs m, ∀ i : Fin M,
      MemLp id 2 (w code i).serviceLaw := fun code hcode i => by
    obtain ⟨hs, _, ht, _, _⟩ := mem_polyDotCodePairs.mp hcode
    dsimp only [w]
    rw [polyDotWorkerPool_def, mm1Worker_serviceLaw]
    exact TauCeti.Probability.memLp_id_expMeasure
      (div_pos (hμ i) (polyDotComplexity_pos hs ht hN hΩ))
  have hm : ∀ code ∈ polyDotCodePairs m, ∀ i : Fin M,
      0 < (w code i).meanServiceTime := fun code hcode i => by
    obtain ⟨hs, _, ht, _, _⟩ := mem_polyDotCodePairs.mp hcode
    dsimp only [w]
    rw [polyDotWorkerPool_def,
      mm1Worker_meanServiceTime (div_pos (hμ i) (polyDotComplexity_pos hs ht hN hΩ))]
    exact inv_pos.mpr (div_pos (hμ i) (polyDotComplexity_pos hs ht hN hΩ))
  obtain ⟨codeStar, hcStar_mem, hcStar_feas, hno, hstab, hsplit, hjoint⟩ :=
    alg1_joint_optimality (polyDotCodePairs m) w hlam spec margin φLo hProb hS2 hm hFeas
  obtain ⟨hs_dim, ht_dim⟩ := block_dims_of_mem_polyDotCodePairs hcStar_mem hmN
  exact ⟨codeStar, hcStar_mem, hcStar_feas, hno, hstab, hsplit, hjoint,
    N / codeStar.2, N / codeStar.1, ht_dim, hs_dim,
    fun F _ A B x hx => polyDotDecode_square_eq_mul ht_dim hs_dim A B x hx⟩

private def witnessMu : Fin 3 → ℝ
  | ⟨0, _⟩ => 2160
  | ⟨1, _⟩ => 960
  | ⟨2, _⟩ => 540

private def witnessComm : Fin 3 → ℝ := fun _ => 1500

private noncomputable def witnessPool : ℕ × ℕ → Fin 3 → WorkerNode :=
  polyDotWorkerPool witnessMu witnessComm 10 (3 / 2)

private noncomputable def witnessSpec : ℕ × ℕ → JobSpec :=
  fun p => polyDotJobSpec p.1 p.2 10 (3 / 2) 10000 10000

private lemma sum_fin_of_eq {n m : ℕ} (h : n = m) (f : Fin n → ℝ) :
    ∑ p : Fin n, f p = ∑ q : Fin m, f (q.cast h.symm) := by subst h; rfl

private lemma witness_codePairs_cases {p : ℕ × ℕ} (hp : p ∈ polyDotCodePairs 2) :
    p = (1, 2) ∨ p = (2, 1) := by
  rcases p with ⟨s, t⟩
  obtain ⟨hs, hsm, ht, htm, hst⟩ := mem_polyDotCodePairs.mp hp
  interval_cases s <;> interval_cases t <;> simp_all

private lemma witness_hc12 : (1, 2) ∈ polyDotCodePairs 2 :=
    mem_polyDotCodePairs_of_mul le_rfl (by decide) (by decide)
private lemma witness_hc21 : (2, 1) ∈ polyDotCodePairs 2 :=
    mem_polyDotCodePairs_of_mul (by decide) le_rfl (by decide)

private lemma witness_admissible {code : ℕ × ℕ} (hcode : code ∈ polyDotCodePairs 2) (i : Fin 3) :
    IsAdmissibleWorker (witnessPool code i) (witnessSpec code) := by
  have hμ : 0 < witnessMu i := by fin_cases i <;> norm_num [witnessMu]
  rcases witness_codePairs_cases hcode with rfl | rfl <;>
    (rw [witnessPool, witnessSpec, isAdmissibleWorker_polyDotWorkerPool_iff witnessMu witnessComm
      (by first | exact witness_hc12 | exact witness_hc21) (by decide) (by norm_num) (by norm_num)
      (by norm_num) i hμ]
     fin_cases i <;> norm_num [witnessMu, witnessComm, polyDotCriticalTasks_def])

private lemma witness_validIndices {code : ℕ × ℕ} (hcode : code ∈ polyDotCodePairs 2) :
    validWorkerIndices (witnessPool code) (witnessSpec code) = [0, 1, 2] := by
  classical
  have hfr : List.finRange 3 = [0, 1, 2] := by decide
  rw [validWorkerIndices_def, hfr]; simp [witness_admissible hcode]

private lemma mm1_scaledCompRate_one {μ c : ℝ} (hμ : 0 < μ) :
    (mm1Worker μ c).scaledCompRate 1 = μ := by rw [mm1Worker_scaledCompRate hμ, div_one]

private lemma mm1_secondMomentCoeff_one {μ c : ℝ} (hμ : 0 < μ) :
    (mm1Worker μ c).secondMomentCoeff 1 = 1 / μ := by rw [mm1Worker_secondMomentCoeff hμ, one_div]

private lemma mm1_scaledCommRate_one (μ c : ℝ) (j : JobSpec) :
    (mm1Worker μ c).scaledCommRate j 1 = c / (j.inputSize + j.outputSize) := by
  rw [WorkerNode.scaledCommRate_def, mm1Worker_commRate, mul_one]

private lemma optSplitCoord_mm1_at_one {μ : ℝ} (hμ : 0 < μ) (j : JobSpec) {η : ℝ} (q : ℝ)
    (hq : 0 ≤ q) (hcomm : 1 / (1500 / (j.inputSize + j.outputSize)) < η)
    (harg : (1 / μ) / (η - 1 / (1500 / (j.inputSize + j.outputSize))) = q ^ 2) :
    optSplitCoord ((mm1Worker μ 1500).scaledCompRate 1)
      ((mm1Worker μ 1500).scaledCommRate j 1)
      ((mm1Worker μ 1500).secondMomentCoeff 1) 0 η = max (μ * (1 - q)) 0 := by
  rw [optSplitCoord_mm1Worker hμ, mm1_scaledCompRate_one hμ, mm1_scaledCommRate_one]
  split_ifs; rw [harg, Real.sqrt_sq hq]

private lemma witness_worker_12 (i : Fin 3) :
    witnessPool (1, 2) i = mm1Worker (witnessMu i / 1500) 1500 := by
  rw [witnessPool, polyDotWorkerPool_def, show polyDotComplexity 1 2 10 (3 / 2 : ℝ) = 1500 by
    norm_num [polyDotComplexity_def, polyDotCriticalTasks_def]]; rfl

private lemma witness_worker_21 (i : Fin 3) :
    witnessPool (2, 1) i = mm1Worker (witnessMu i / 2250) 1500 := by
  rw [witnessPool, polyDotWorkerPool_def, show polyDotComplexity 2 1 10 (3 / 2 : ℝ) = 2250 by
    norm_num [polyDotComplexity_def, polyDotCriticalTasks_def]]; rfl

private lemma witness_prefix_12 :
    prefixValidScaledCompRate (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 1 = 36 / 25 ∧
      prefixValidScaledCompRate (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 2 = 52 / 25 ∧
      prefixValidScaledCompRate (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 3 = 61 / 25 := by
  have hr : ∀ i : Fin 3, (witnessPool (1, 2) i).scaledCompRate 1 = witnessMu i / 1500 := fun i => by
    rw [witness_worker_12 i, mm1_scaledCompRate_one (by fin_cases i <;> norm_num [witnessMu])]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [prefixValidScaledCompRate_def, witness_validIndices witness_hc12] <;>
    simp [hr, witnessMu] <;> norm_num

private lemma witness_prefix_21 :
    prefixValidScaledCompRate (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 1 = 24 / 25 ∧
      prefixValidScaledCompRate (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 2 = 104 / 75 ∧
      prefixValidScaledCompRate (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 3 = 122 / 75 := by
  have hr : ∀ i : Fin 3, (witnessPool (2, 1) i).scaledCompRate 1 = witnessMu i / 2250 := fun i => by
    rw [witness_worker_21 i, mm1_scaledCompRate_one (by fin_cases i <;> norm_num [witnessMu])]
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [prefixValidScaledCompRate_def, witness_validIndices witness_hc21] <;>
    simp [hr, witnessMu] <;> norm_num

private lemma witness_selectedCount_12 :
    selectedWorkerCount (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2) = 2 := by
  have hfeas2 : IsWorkerPrefixFeasible (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2) 2 :=
    ⟨by decide, by rw [witness_validIndices witness_hc12]; decide,
      by rw [witness_prefix_12.2.1]; norm_num⟩
  have hle := selectedWorkerCount_le_of_feasible _ _ _ _ hfeas2
  rcases isWorkerPrefixFeasible_selectedWorkerCount (witnessPool (1, 2)) (witnessSpec (1, 2))
    1 (1 / 2) ⟨2, hfeas2⟩ with ⟨_, _, hrate⟩
  have hne1 : selectedWorkerCount (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2) ≠ 1 := by
    intro heq; rw [heq, witness_prefix_12.1] at hrate; norm_num at hrate
  omega

private lemma witness_selectedCount_21 :
    selectedWorkerCount (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 (1 / 2) = 3 := by
  have hfeas3 : IsWorkerPrefixFeasible (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 (1 / 2) 3 :=
    ⟨by decide, by rw [witness_validIndices witness_hc21]; decide,
      by rw [witness_prefix_21.2.2]; norm_num⟩
  have hle := selectedWorkerCount_le_of_feasible _ _ _ _ hfeas3
  rcases isWorkerPrefixFeasible_selectedWorkerCount (witnessPool (2, 1)) (witnessSpec (2, 1))
    1 (1 / 2) ⟨3, hfeas3⟩ with ⟨_, _, hrate⟩
  have hne1 : selectedWorkerCount (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 (1 / 2) ≠ 1 := by
    intro heq; rw [heq, witness_prefix_21.1] at hrate; norm_num at hrate
  have hne2 : selectedWorkerCount (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 (1 / 2) ≠ 2 := by
    intro heq; rw [heq, witness_prefix_21.2.1] at hrate; norm_num at hrate
  omega

private lemma mm1Worker_regular {μ : ℝ} (hμ : 0 < μ) (c : ℝ) :
    IsProbabilityMeasure (mm1Worker μ c).serviceLaw ∧
      MemLp id 2 (mm1Worker μ c).serviceLaw ∧
      0 < (mm1Worker μ c).meanServiceTime :=
  ⟨mm1Worker_isProbabilityMeasure hμ c,
    by rw [mm1Worker_serviceLaw]; exact TauCeti.Probability.memLp_id_expMeasure hμ,
    by rw [mm1Worker_meanServiceTime hμ]; exact inv_pos.mpr hμ⟩

private lemma witness_regular {code : ℕ × ℕ} (hcode : code ∈ polyDotCodePairs 2) (i : Fin 3) :
    IsProbabilityMeasure (witnessPool code i).serviceLaw ∧
      MemLp id 2 (witnessPool code i).serviceLaw ∧
      0 < (witnessPool code i).meanServiceTime := by
  rcases witness_codePairs_cases hcode with rfl | rfl
  · rw [witness_worker_12 i]; exact mm1Worker_regular (by fin_cases i <;> norm_num [witnessMu]) 1500
  · rw [witness_worker_21 i]; exact mm1Worker_regular (by fin_cases i <;> norm_num [witnessMu]) 1500

private lemma witness_feasible_12 :
    IsCodeOptionFeasible witnessPool 1 witnessSpec (fun _ => 1 / 2) (fun _ _ => 0) (1, 2) := by
  refine isCodeOptionFeasible_zero_phiLo witnessPool one_pos witnessSpec (fun _ => 1 / 2)
    (1, 2) (by norm_num) (fun i _ => (witness_regular witness_hc12 i).2.2) ?_
  rw [witness_validIndices witness_hc12]; simp [witness_prefix_12.2.2]; norm_num

private lemma witness_feasible_21 :
    IsCodeOptionFeasible witnessPool 1 witnessSpec (fun _ => 1 / 2) (fun _ _ => 0) (2, 1) := by
  refine isCodeOptionFeasible_zero_phiLo witnessPool one_pos witnessSpec (fun _ => 1 / 2)
    (2, 1) (by norm_num) (fun i _ => (witness_regular witness_hc21 i).2.2) ?_
  rw [witness_validIndices witness_hc21]; simp [witness_prefix_21.2.2]; norm_num

private lemma getElem_eq_of_eq_list {α : Type*} {L M : List α} (hL : L = M) {i : ℕ}
    (hi : i < L.length) : GetElem.getElem L i hi = GetElem.getElem M i (hL ▸ hi) := by
  subst hL; rfl

private lemma witness_selected_12_at
    (p : Fin (selectedWorkerCount (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2))) :
    (p.1 = 0 → selectedWorkers (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2) p =
      mm1Worker (36 / 25) 1500) ∧
    (p.1 = 1 → selectedWorkers (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2) p =
      mm1Worker (16 / 25) 1500) := by
  constructor <;> intro hp <;>
    rw [selectedWorkers_def, getElem_eq_of_eq_list (witness_validIndices witness_hc12)]
  · simp only [hp]; change witnessPool (1, 2) 0 = _; rw [witness_worker_12 0]; norm_num [witnessMu]
  · simp only [hp]; change witnessPool (1, 2) 1 = _; rw [witness_worker_12 1]; norm_num [witnessMu]

private lemma witness_selected_21_at
    (p : Fin (selectedWorkerCount (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 (1 / 2))) :
    (p.1 = 0 → selectedWorkers (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 (1 / 2) p =
      mm1Worker (24 / 25) 1500) ∧
    (p.1 = 1 → selectedWorkers (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 (1 / 2) p =
      mm1Worker (32 / 75) 1500) ∧
    (p.1 = 2 → selectedWorkers (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 (1 / 2) p =
      mm1Worker (6 / 25) 1500) := by
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩ <;>
    rw [selectedWorkers_def, getElem_eq_of_eq_list (witness_validIndices witness_hc21)]
  · simp only [hp]; change witnessPool (2, 1) 0 = _; rw [witness_worker_21 0]; norm_num [witnessMu]
  · simp only [hp]; change witnessPool (2, 1) 1 = _; rw [witness_worker_21 1]; norm_num [witnessMu]
  · simp only [hp]; change witnessPool (2, 1) 2 = _; rw [witness_worker_21 2]; norm_num [witnessMu]

private lemma witness_spec_12 :
    (witnessSpec (1, 2)).inputSize + (witnessSpec (1, 2)).outputSize = 750 ∧
      (witnessSpec (1, 2)).encTime = 600 / 10000 ∧
      (witnessSpec (1, 2)).decTime = 464 / 10000 := by
  norm_num [witnessSpec, polyDotJobSpec_inputSize, polyDotJobSpec_outputSize,
    polyDotJobSpec_encTime, polyDotJobSpec_decTime, polyDotInputSize_def, polyDotOutputSize_def,
    polyDotEncTime_def, polyDotDecTime_def, polyDotCriticalTasks_def]

private lemma witness_spec_21 :
    (witnessSpec (2, 1)).inputSize + (witnessSpec (2, 1)).outputSize = 900 ∧
      (witnessSpec (2, 1)).encTime = 450 / 10000 ∧
      (witnessSpec (2, 1)).decTime = 327 / 10000 := by
  norm_num [witnessSpec, polyDotJobSpec_inputSize, polyDotJobSpec_outputSize,
    polyDotJobSpec_encTime, polyDotJobSpec_decTime, polyDotInputSize_def, polyDotOutputSize_def,
    polyDotEncTime_def, polyDotDecTime_def, polyDotCriticalTasks_def]

private lemma witness_split_12
    (p : Fin (selectedWorkerCount (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2))) :
    codeOptSplit witnessPool 1 witnessSpec (fun _ => 1 / 2) (fun _ _ => 0) (1, 2) p =
      if p.1 = 0 then (99 / 125 : ℝ) else 26 / 125 := by
  let η12 : ℝ := (50 / 27 : ℝ) ^ 2 + 1 / 2
  have hcoord : ∀ q : Fin (selectedWorkerCount (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2)),
      optSplitCoord
        ((selectedWorkers (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2) q).scaledCompRate 1)
        ((selectedWorkers (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2) q).scaledCommRate
          (witnessSpec (1, 2)) 1)
        ((selectedWorkers (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2) q).secondMomentCoeff
          1) 0 η12 = if q.1 = 0 then (99 / 125 : ℝ) else 26 / 125 := by
    intro q
    have hlt2 : q.1 < 2 := by linarith [q.2, witness_selectedCount_12]
    have hcomm12 :
        1 / (1500 / ((witnessSpec (1, 2)).inputSize + (witnessSpec (1, 2)).outputSize)) < η12 := by
      rw [witness_spec_12.1]; dsimp [η12]; norm_num
    rcases (by omega : q.1 = 0 ∨ q.1 = 1) with hq | hq
    · rw [(witness_selected_12_at q).1 hq, optSplitCoord_mm1_at_one (by norm_num)
        (witnessSpec (1, 2)) (9 / 20) (by norm_num) hcomm12
        (by rw [witness_spec_12.1]; dsimp [η12]; norm_num)]
      split_ifs; norm_num
    · rw [(witness_selected_12_at q).2 hq, optSplitCoord_mm1_at_one (by norm_num)
        (witnessSpec (1, 2)) (27 / 40) (by norm_num) hcomm12
        (by rw [witness_spec_12.1]; dsimp [η12]; norm_num)]
      split_ifs <;> first | omega | norm_num
  have hsum : optSplitSum Finset.univ
      (fun q => (selectedWorkers (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2)
        q).scaledCompRate 1)
      (fun q => (selectedWorkers (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2)
        q).scaledCommRate (witnessSpec (1, 2)) 1)
      (fun q => (selectedWorkers (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2)
        q).secondMomentCoeff 1) (fun _ => 0) η12 = 1 := by
    rw [optSplitSum_def, Finset.sum_congr rfl fun q _ => hcoord q,
      sum_fin_of_eq witness_selectedCount_12, Fin.sum_univ_two]
    norm_num
  have hopt := codeOptExecDelay_eq_of_optSplitSum witnessPool one_pos witnessSpec (fun _ => 1 / 2)
    (fun _ _ => 0) (1, 2) (fun i _ => (witness_regular witness_hc12 i).1)
    (fun i _ => (witness_regular witness_hc12 i).2.1)
    (fun i _ => (witness_regular witness_hc12 i).2.2) witness_feasible_12 hsum
  rw [hopt.1]; exact hcoord p

private lemma witness_split_21
    (p : Fin (selectedWorkerCount (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 (1 / 2))) :
    codeOptSplit witnessPool 1 witnessSpec (fun _ => 1 / 2) (fun _ _ => 0) (2, 1) p =
      if p.1 = 0 then (218 / 325 : ℝ) else if p.1 = 1 then 76 / 325 else 31 / 325 := by
  let η21 : ℝ := 6 * (65 / 47 : ℝ) ^ 2 + 3 / 5
  have hcoord : ∀ q : Fin (selectedWorkerCount (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 (1 / 2)),
      optSplitCoord
        ((selectedWorkers (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 (1 / 2) q).scaledCompRate 1)
        ((selectedWorkers (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 (1 / 2) q).scaledCommRate
          (witnessSpec (2, 1)) 1)
        ((selectedWorkers (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 (1 / 2) q).secondMomentCoeff
          1) 0 η21 =
        if q.1 = 0 then (218 / 325 : ℝ) else if q.1 = 1 then 76 / 325 else 31 / 325 := by
    intro q
    have hlt3 : q.1 < 3 := by linarith [q.2, witness_selectedCount_21]
    have hcomm21 :
        1 / (1500 / ((witnessSpec (2, 1)).inputSize + (witnessSpec (2, 1)).outputSize)) < η21 := by
      rw [witness_spec_21.1]; dsimp [η21]; norm_num
    rcases (by omega : q.1 = 0 ∨ q.1 = 1 ∨ q.1 = 2) with hq | hq | hq
    · rw [(witness_selected_21_at q).1 hq, optSplitCoord_mm1_at_one (by norm_num)
        (witnessSpec (2, 1)) (47 / 156) (by norm_num) hcomm21
        (by rw [witness_spec_21.1]; dsimp [η21]; norm_num)]
      split_ifs; norm_num
    · rw [(witness_selected_21_at q).2.1 hq, optSplitCoord_mm1_at_one (by norm_num)
        (witnessSpec (2, 1)) (47 / 104) (by norm_num) hcomm21
        (by rw [witness_spec_21.1]; dsimp [η21]; norm_num)]
      split_ifs <;> first | omega | norm_num
    · rw [(witness_selected_21_at q).2.2 hq, optSplitCoord_mm1_at_one (by norm_num)
        (witnessSpec (2, 1)) (47 / 78) (by norm_num) hcomm21
        (by rw [witness_spec_21.1]; dsimp [η21]; norm_num)]
      split_ifs <;> first | omega | norm_num
  have hsum : optSplitSum Finset.univ
      (fun q => (selectedWorkers (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 (1 / 2)
        q).scaledCompRate 1)
      (fun q => (selectedWorkers (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 (1 / 2)
        q).scaledCommRate (witnessSpec (2, 1)) 1)
      (fun q => (selectedWorkers (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 (1 / 2)
        q).secondMomentCoeff 1) (fun _ => 0) η21 = 1 := by
    rw [optSplitSum_def, Finset.sum_congr rfl fun q _ => hcoord q,
      sum_fin_of_eq witness_selectedCount_21, Fin.sum_univ_three]
    norm_num
  have hopt := codeOptExecDelay_eq_of_optSplitSum witnessPool one_pos witnessSpec (fun _ => 1 / 2)
    (fun _ _ => 0) (2, 1) (fun i _ => (witness_regular witness_hc21 i).1)
    (fun i _ => (witness_regular witness_hc21 i).2.1)
    (fun i _ => (witness_regular witness_hc21 i).2.2) witness_feasible_21 hsum
  rw [hopt.1]; exact hcoord p

private lemma witness_split_12_at
    (p : Fin (selectedWorkerCount (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2))) :
    (p.1 = 0 → codeOptSplit witnessPool 1 witnessSpec (fun _ => 1 / 2) (fun _ _ => 0) (1, 2) p =
      99 / 125) ∧
    (p.1 = 1 → codeOptSplit witnessPool 1 witnessSpec (fun _ => 1 / 2) (fun _ _ => 0) (1, 2) p =
      26 / 125) := by
  constructor <;> intro hp <;> rw [witness_split_12 p] <;> split_ifs <;> first | rfl | omega

private lemma witness_split_21_at
    (p : Fin (selectedWorkerCount (witnessPool (2, 1)) (witnessSpec (2, 1)) 1 (1 / 2))) :
    (p.1 = 0 → codeOptSplit witnessPool 1 witnessSpec (fun _ => 1 / 2) (fun _ _ => 0) (2, 1) p =
      218 / 325) ∧
    (p.1 = 1 → codeOptSplit witnessPool 1 witnessSpec (fun _ => 1 / 2) (fun _ _ => 0) (2, 1) p =
      76 / 325) ∧
    (p.1 = 2 → codeOptSplit witnessPool 1 witnessSpec (fun _ => 1 / 2) (fun _ _ => 0) (2, 1) p =
      31 / 325) := by
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩ <;> rw [witness_split_21 p] <;>
    split_ifs <;> first | rfl | omega

private lemma witness_delay_12 :
    codeOptExecDelay witnessPool 1 witnessSpec (fun _ => 1 / 2) (fun _ _ => 0) (1, 2) =
      81557 / 67500 := by
  rw [codeOptExecDelay_def, clusterAvgExecDelay_def, clusterAvgCompDelay_def, avgCompDelay_def,
    clusterAvgCommDelay_def, avgCommDelay_def]
  have hcard : ((Finset.univ : Finset (Fin (selectedWorkerCount (witnessPool (1, 2))
      (witnessSpec (1, 2)) 1 (1 / 2)))).card : ℝ) = 2 := by
    rw [Finset.card_univ, Fintype.card_fin, witness_selectedCount_12]; norm_num
  rw [hcard, witness_spec_12.2.1, witness_spec_12.2.2, sum_fin_of_eq witness_selectedCount_12,
    Fin.sum_univ_two, sum_fin_of_eq witness_selectedCount_12, Fin.sum_univ_two,
    (witness_split_12_at _).1 rfl, (witness_split_12_at _).2 rfl,
    (witness_selected_12_at _).1 rfl, (witness_selected_12_at _).2 rfl,
    workerCompDelayTerm_def, workerCompDelayTerm_def, mm1_scaledCompRate_one (by norm_num),
    mm1_scaledCompRate_one (by norm_num), mm1_secondMomentCoeff_one (by norm_num),
    mm1_secondMomentCoeff_one (by norm_num), mm1_scaledCommRate_one, mm1_scaledCommRate_one,
    witness_spec_12.1]
  norm_num

private lemma witness_delay_21 :
    codeOptExecDelay witnessPool 1 witnessSpec (fun _ => 1 / 2) (fun _ _ => 0) (2, 1) =
      2361557 / 1410000 := by
  rw [codeOptExecDelay_def, clusterAvgExecDelay_def, clusterAvgCompDelay_def, avgCompDelay_def,
    clusterAvgCommDelay_def, avgCommDelay_def]
  have hcard : ((Finset.univ : Finset (Fin (selectedWorkerCount (witnessPool (2, 1))
      (witnessSpec (2, 1)) 1 (1 / 2)))).card : ℝ) = 3 := by
    rw [Finset.card_univ, Fintype.card_fin, witness_selectedCount_21]; norm_num
  rw [hcard, witness_spec_21.2.1, witness_spec_21.2.2, sum_fin_of_eq witness_selectedCount_21,
    Fin.sum_univ_three, sum_fin_of_eq witness_selectedCount_21, Fin.sum_univ_three,
    (witness_split_21_at _).1 rfl, (witness_split_21_at _).2.1 rfl,
    (witness_split_21_at _).2.2 rfl, (witness_selected_21_at _).1 rfl,
    (witness_selected_21_at _).2.1 rfl, (witness_selected_21_at _).2.2 rfl,
    workerCompDelayTerm_def, workerCompDelayTerm_def, workerCompDelayTerm_def,
    mm1_scaledCompRate_one (by norm_num), mm1_scaledCompRate_one (by norm_num),
    mm1_scaledCompRate_one (by norm_num), mm1_secondMomentCoeff_one (by norm_num),
    mm1_secondMomentCoeff_one (by norm_num), mm1_secondMomentCoeff_one (by norm_num),
    mm1_scaledCommRate_one, mm1_scaledCommRate_one, mm1_scaledCommRate_one, witness_spec_21.1]
  norm_num

/-- Concrete end-to-end witness instantiating Algorithm 1 on `polyDotCodePairs 2` with a
heterogeneous 3-worker `mm1Worker` pool (`μ = (2160, 960, 540)` ops/step, `c = 1500` symbols/step),
matrix dimension `N = 10`, redundancy ratio `Ω = 3 / 2`, margin `Θ = 1 / 2`, and `lam = 1`:
verifies worker admissibility, worker prefix selection (`P*(1, 2) = 2` vs `P*(2, 1) = 3`),
exact rational optimal load splits `(99/125, 26/125)` and `(218/325, 76/325, 31/325)`,
strict execution-delay superiority of `(1, 2)` (`81557 / 67500 < 2361557 / 1410000`),
Pollaczek–Khinchin stationary waiting-time integral identities, and exact `10 × 10` matrix
multiplication recovery via `polyDotDecode_square_eq_mul`. -/
theorem polyDot_scheduling_end_to_end_witness :
    let C := polyDotCodePairs 2
    let μ : Fin 3 → ℝ := fun | ⟨0, _⟩ => 2160 | ⟨1, _⟩ => 960 | ⟨2, _⟩ => 540
    let c : Fin 3 → ℝ := fun _ => 1500
    let w := polyDotWorkerPool μ c 10 (3 / 2)
    let spec : ℕ × ℕ → JobSpec := fun p => polyDotJobSpec p.1 p.2 10 (3 / 2) 10000 10000
    let margin : ℕ × ℕ → ℝ := fun _ => 1 / 2
    let φLo : ℕ × ℕ → Fin 3 → ℝ := fun _ _ => 0
    (1, 2) ∈ C ∧ (2, 1) ∈ C ∧ (∀ code ∈ C, code = (1, 2) ∨ code = (2, 1)) ∧
    IsCodeOptionFeasible w 1 spec margin φLo (1, 2) ∧
    IsCodeOptionFeasible w 1 spec margin φLo (2, 1) ∧
    selectedWorkerCount (w (1, 2)) (spec (1, 2)) 1 (1 / 2) = 2 ∧
    selectedWorkerCount (w (2, 1)) (spec (2, 1)) 1 (1 / 2) = 3 ∧
    (∀ p : Fin (selectedWorkerCount (w (1, 2)) (spec (1, 2)) 1 (1 / 2)),
      codeOptSplit w 1 spec margin φLo (1, 2) p =
        if p.1 = 0 then (99 / 125 : ℝ) else 26 / 125) ∧
    (∀ p : Fin (selectedWorkerCount (w (2, 1)) (spec (2, 1)) 1 (1 / 2)),
      codeOptSplit w 1 spec margin φLo (2, 1) p =
        if p.1 = 0 then (218 / 325 : ℝ) else if p.1 = 1 then 76 / 325 else 31 / 325) ∧
    codeOptExecDelay w 1 spec margin φLo (1, 2) = 81557 / 67500 ∧
    codeOptExecDelay w 1 spec margin φLo (2, 1) = 2361557 / 1410000 ∧
    codeOptExecDelay w 1 spec margin φLo (1, 2) <
      codeOptExecDelay w 1 spec margin φLo (2, 1) ∧
    (let wStar := selectedWorkers (w (1, 2)) (spec (1, 2)) 1 (1 / 2)
     let φStar := codeOptSplit w 1 spec margin φLo (1, 2)
     NoBottleneck Finset.univ wStar (spec (1, 2)) ∧
     IsSystemStable Finset.univ wStar 1 ∧
     IsSplitFeasible Finset.univ (fun p => (wStar p).scaledCompRate 1) (fun _ => 0) φStar ∧
     (∀ code ∈ C, IsCodeOptionFeasible w 1 spec margin φLo code →
       ∀ φ : Fin (selectedWorkerCount (w code) (spec code) 1 (1 / 2)) → ℝ,
         IsSplitFeasible Finset.univ
           (fun p => (selectedWorkers (w code) (spec code) 1 (1 / 2) p).scaledCompRate 1)
           (fun _ => 0) φ →
         clusterAvgExecDelay Finset.univ wStar (spec (1, 2)) 1 φStar ≤
           clusterAvgExecDelay Finset.univ
             (selectedWorkers (w code) (spec code) 1 (1 / 2)) (spec code) 1 φ) ∧
     (∀ p : Fin (selectedWorkerCount (w (1, 2)) (spec (1, 2)) 1 (1 / 2)),
       (∫ x, x ∂(mg1StationaryWait (1 * φStar p) (wStar p).serviceLaw)) +
         (wStar p).meanServiceTime =
         if p.1 = 0 then (125 / 81 : ℝ) else 125 / 54)) ∧
    ∀ (F : Type*) [Field F] (A B : Matrix (Fin 10) (Fin 10) F)
      (x : Fin (polyDotCriticalTasks 1 2) → F), Function.Injective x →
      (polyDotDecode 1 2 x
          (fun idx =>
            evalMatrixPoly (polyDotA 1 2
              (splitSquareMatrix (by norm_num : 2 * 5 = 10)
                (by norm_num : 1 * 10 = 10) A)) (x idx) *
            evalMatrixPoly (polyDotB 1 2
              (splitSquareMatrix (by norm_num : 1 * 10 = 10)
                (by norm_num : 2 * 5 = 10) B)) (x idx))).submatrix
          (finCongr (by norm_num : 2 * 5 = 10).symm)
          (finCongr (by norm_num : 2 * 5 = 10).symm) = A * B := by
  intro C μ c w spec margin φLo
  have hc12 : (1, 2) ∈ C := witness_hc12
  have hc21 : (2, 1) ∈ C := witness_hc21
  have hdelay_lt : codeOptExecDelay w 1 spec margin φLo (1, 2) <
      codeOptExecDelay w 1 spec margin φLo (2, 1) := by
    change codeOptExecDelay witnessPool 1 witnessSpec (fun _ => 1 / 2) (fun _ _ => 0) (1, 2) <
      codeOptExecDelay witnessPool 1 witnessSpec (fun _ => 1 / 2) (fun _ _ => 0) (2, 1)
    rw [witness_delay_12, witness_delay_21]; norm_num
  have hopt12_is := codeOptSplit_isCodeOptSplit witnessPool one_pos witnessSpec (fun _ => 1 / 2)
    (fun _ _ => 0) (1, 2) (fun i _ => (witness_regular hc12 i).1)
    (fun i _ => (witness_regular hc12 i).2.1) (fun i _ => (witness_regular hc12 i).2.2)
    witness_feasible_12
  refine ⟨hc12, hc21, fun _ hp => witness_codePairs_cases hp, witness_feasible_12,
    witness_feasible_21, witness_selectedCount_12, witness_selectedCount_21, witness_split_12,
    witness_split_21, witness_delay_12, witness_delay_21, hdelay_lt, ?_, ?_⟩
  · refine ⟨noBottleneck_selectedWorkers _ _ _ _,
      isSystemStable_of_isWorkerStable _ one_pos hopt12_is.1.2
        (fun p hp => (hopt12_is.1.1 p hp).2.le),
      hopt12_is.1, fun code hcode hfeasCode φ hφ => ?_, fun p => ?_⟩
    · calc clusterAvgExecDelay Finset.univ
            (selectedWorkers (w (1, 2)) (spec (1, 2)) 1 (1 / 2)) (spec (1, 2)) 1
            (codeOptSplit w 1 spec margin φLo (1, 2))
          = codeOptExecDelay w 1 spec margin φLo (1, 2) := rfl
        _ ≤ codeOptExecDelay w 1 spec margin φLo code := by
            rcases witness_codePairs_cases hcode with rfl | rfl
            exacts [le_rfl, hdelay_lt.le]
        _ ≤ clusterAvgExecDelay Finset.univ
              (selectedWorkers (w code) (spec code) 1 (1 / 2)) (spec code) 1 φ :=
            codeOptExecDelay_le_of_feasible witnessPool one_pos witnessSpec
              (fun _ => 1 / 2) (fun _ _ => 0) code (fun i _ => (witness_regular hcode i).1)
              (fun i _ => (witness_regular hcode i).2.1) (fun i _ => (witness_regular hcode i).2.2)
              hfeasCode hφ
    · have hp2 : p.1 < selectedWorkerCount (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2) :=
        p.2
      have hlt2 : p.1 < 2 := by linarith [hp2, witness_selectedCount_12]
      rcases (by omega : p.1 = 0 ∨ p.1 = 1) with hp | hp <;>
        change (∫ x, x ∂(mg1StationaryWait
            (1 * codeOptSplit witnessPool 1 witnessSpec (fun _ => 1 / 2) (fun _ _ => 0) (1, 2) p)
            (selectedWorkers (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2) p).serviceLaw)) +
          (selectedWorkers (witnessPool (1, 2)) (witnessSpec (1, 2)) 1 (1 / 2) p).meanServiceTime =
          if p.1 = 0 then (125 / 81 : ℝ) else 125 / 54
      · rw [(witness_selected_12_at p).1 hp, (witness_split_12_at p).1 hp]; split_ifs
        rw [integral_id_add_mg1StationaryWait_mm1Worker (by norm_num : (0 : ℝ) < 36 / 25)
          one_pos (by norm_num) (by rw [mm1_scaledCompRate_one (by norm_num)]; norm_num)]
        norm_num
      · rw [(witness_selected_12_at p).2 hp, (witness_split_12_at p).2 hp]; split_ifs
        · omega
        · rw [integral_id_add_mg1StationaryWait_mm1Worker (by norm_num : (0 : ℝ) < 16 / 25)
            one_pos (by norm_num) (by rw [mm1_scaledCompRate_one (by norm_num)]; norm_num)]
          norm_num
  · intro F _ A B x hx
    exact polyDotDecode_square_eq_mul (by norm_num : 2 * 5 = 10)
      (by norm_num : 1 * 10 = 10) A B x hx

end PolyDotIntegration

end Papers.arxiv_2103_01921
