module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rami Atar, Isaac Keslassy, Gal Mendelson,
   Ariel Orda, Shay Vargaftik, "On the Persistent-Idle Load Distribution Policy Under Batch
   Arrivals and Random Service Capacity", arXiv:2103.12140v1, https://arxiv.org/abs/2103.12140v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_12140.Model

/-!
# Communication Overhead of PI and PI-Split

Formalization of Proposition 3.1 of `arXiv:2103.12140v1`: under Persistent-Idle (PI), the
number of token messages sent from servers to the dispatcher over any horizon is at most the
number of initially busy servers plus the number of non-empty arriving batches (at most one
message per batch when starting empty). Under batch-splitting Persistent-Idle (PI-Split), the
number of token messages is at most the number of initially busy servers plus the total number of
non-empty sub-batches dispatched (at most one message per sub-batch when starting empty).

## Main declarations

* `slotMessages`, `busyServerCount`, `activeSubBatchCount`: Per-slot token message count,
  number of busy servers, and number of dispatched sub-batches.
* `slotMessages_add_busyServerCount_le`: Single-slot token conservation inequality.
* `pi_communication_overhead`, `pi_communication_overhead_of_empty`: Upper bound of at most one
  message per arriving batch under PI.
* `piSplit_communication_overhead`, `piSplit_rule_communication_overhead`,
  `piSplit_communication_overhead_of_empty`: Upper bound of at most one message per dispatched
  sub-batch under PI-Split.

## Source correspondence

* `main.tex` (`arXiv:2103.12140v1`), Section 2.1 (token mechanism) and Section 3.1,
  Proposition 3.1.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2103_12140

/-- Number of servers that had jobs to process during a slot ($q_i + a^{\mathrm{vec}}_i > 0$)
and became idle at the end of the slot ($q'_i = 0$), sending one token message each. -/
def slotMessages {n : ℕ} (q aVec q' : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter (fun i ↦ 0 < q i + aVec i ∧ q' i = 0)).card

theorem slotMessages_def {n : ℕ} (q aVec q' : Fin n → ℕ) :
    slotMessages q aVec q' =
      (Finset.univ.filter (fun i ↦ 0 < q i + aVec i ∧ q' i = 0)).card := by
  rfl

/-- Number of busy servers ($q_i > 0$) at a queue configuration $q$. -/
def busyServerCount {n : ℕ} (q : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter (fun i ↦ 0 < q i)).card

theorem busyServerCount_def {n : ℕ} (q : Fin n → ℕ) :
    busyServerCount q = (Finset.univ.filter (fun i ↦ 0 < q i)).card := by
  rfl

@[simp] theorem busyServerCount_zero (n : ℕ) :
    busyServerCount (fun _ : Fin n ↦ 0) = 0 := by
  simp [busyServerCount]

/-- Number of servers receiving a strictly positive sub-batch ($a^{\mathrm{vec}}_i > 0$). -/
def activeSubBatchCount {n : ℕ} (aVec : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter (fun i ↦ 0 < aVec i)).card

theorem activeSubBatchCount_def {n : ℕ} (aVec : Fin n → ℕ) :
    activeSubBatchCount aVec = (Finset.univ.filter (fun i ↦ 0 < aVec i)).card := by
  rfl

@[simp] theorem activeSubBatchCount_piArrVec {n : ℕ} (l' : Fin n) (a : ℕ) :
    activeSubBatchCount (piArrVec l' a) = if 0 < a then 1 else 0 := by
  rw [activeSubBatchCount_def]
  split_ifs with ha
  · have hfilter :
        Finset.univ.filter (fun i : Fin n ↦ 0 < piArrVec l' a i) = {l'} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, piArrVec_apply,
        Finset.mem_singleton]
      split_ifs with hli
      · exact ⟨fun _ ↦ hli.symm, fun _ ↦ ha⟩
      · exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h.symm hli⟩
    rw [hfilter, Finset.card_singleton]
  · have hfilter :
        Finset.univ.filter (fun i : Fin n ↦ 0 < piArrVec l' a i) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, piArrVec_apply,
        Finset.notMem_empty, iff_false, not_lt]
      split_ifs
      · omega
      · exact le_rfl
    rw [hfilter, Finset.card_empty]

/-- Single-slot token conservation: the number of token messages sent plus the number of busy
servers at the end of a slot never exceeds the number of busy servers at the start of the slot
plus the number of non-empty sub-batches dispatched during the slot. -/
theorem slotMessages_add_busyServerCount_le {n : ℕ} (q aVec s : Fin n → ℕ) :
    slotMessages q aVec (fun i ↦ q i + aVec i - s i) +
      busyServerCount (fun i ↦ q i + aVec i - s i) ≤
    busyServerCount q + activeSubBatchCount aVec := by
  simp only [slotMessages_def, busyServerCount_def, activeSubBatchCount_def, Finset.card_filter,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  split_ifs <;> omega

/-- Multi-slot telescoping token bound over $T$ consecutive slots. -/
theorem sum_slotMessages_add_busyServerCount_le {n : ℕ}
    (Q : ℕ → Fin n → ℕ) (aVec s : ℕ → Fin n → ℕ)
    (hstep : ∀ t, Q (t + 1) = fun i ↦ Q t i + aVec (t + 1) i - s (t + 1) i) (T : ℕ) :
    ∑ t ∈ Finset.range T, slotMessages (Q t) (aVec (t + 1)) (Q (t + 1)) +
      busyServerCount (Q T) ≤
    busyServerCount (Q 0) + ∑ t ∈ Finset.range T, activeSubBatchCount (aVec (t + 1)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hstep T]
    have h1 := slotMessages_add_busyServerCount_le (Q T) (aVec (T + 1)) (s (T + 1))
    omega

/-- Proposition 3.1 (PI part): along any PI sample path of length $T$, the total number
of token messages sent from servers to the dispatcher is at most the number of initially busy
servers plus the number of non-empty batches arriving during slots $1, \dots, T$. -/
theorem pi_communication_overhead {n : ℕ}
    (Q : ℕ → Fin n → ℕ) (LI : ℕ → Fin n) (a : ℕ → ℕ) (s : ℕ → Fin n → ℕ)
    (hstep : ∀ t, Q (t + 1) = (piStep (Q t) (LI (t + 1)) (a (t + 1)) (s (t + 1))).1)
    (T : ℕ) :
    ∑ t ∈ Finset.range T,
        slotMessages (Q t) (piArrVec (LI (t + 1)) (a (t + 1))) (Q (t + 1)) ≤
      (Finset.univ.filter (fun i ↦ 0 < Q 0 i)).card +
        ((Finset.range T).filter (fun t ↦ 0 < a (t + 1))).card := by
  have hstep' : ∀ t,
      Q (t + 1) = fun i ↦ Q t i + piArrVec (LI (t + 1)) (a (t + 1)) i - s (t + 1) i := by
    intro t
    ext i
    simpa [piArrVec_apply, fst_piStep] using congr_fun (hstep t) i
  have hbound := sum_slotMessages_add_busyServerCount_le Q
    (fun t ↦ piArrVec (LI t) (a t)) s hstep' T
  simp only [busyServerCount_def, activeSubBatchCount_piArrVec, ← Finset.card_filter] at hbound
  omega

/-- Corollary of Proposition 3.1 for PI starting from an empty system ($Q(0) = 0$): at most one
token message is sent per arriving batch. -/
theorem pi_communication_overhead_of_empty {n : ℕ}
    (Q : ℕ → Fin n → ℕ) (LI : ℕ → Fin n) (a : ℕ → ℕ) (s : ℕ → Fin n → ℕ)
    (h0 : Q 0 = fun _ ↦ 0)
    (hstep : ∀ t, Q (t + 1) = (piStep (Q t) (LI (t + 1)) (a (t + 1)) (s (t + 1))).1)
    (T : ℕ) :
    ∑ t ∈ Finset.range T,
        slotMessages (Q t) (piArrVec (LI (t + 1)) (a (t + 1))) (Q (t + 1)) ≤
      ((Finset.range T).filter (fun t ↦ 0 < a (t + 1))).card := by
  simpa [h0] using pi_communication_overhead Q LI a s hstep T

/-- Proposition 3.1 (PI-Split part): along any sample path of length $T$ with per-slot
sub-batch routing vectors $a^{\mathrm{vec}}(t)$, the total number of token messages sent from
servers to the dispatcher is at most the number of initially busy servers plus the total number
of non-empty sub-batches dispatched during slots $1, \dots, T$. -/
theorem piSplit_communication_overhead {n : ℕ}
    (Q : ℕ → Fin n → ℕ) (aVec s : ℕ → Fin n → ℕ)
    (hstep : ∀ t, Q (t + 1) = fun i ↦ Q t i + aVec (t + 1) i - s (t + 1) i)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, slotMessages (Q t) (aVec (t + 1)) (Q (t + 1)) ≤
      (Finset.univ.filter (fun i ↦ 0 < Q 0 i)).card +
        ∑ t ∈ Finset.range T, (Finset.univ.filter (fun i ↦ 0 < aVec (t + 1) i)).card := by
  have hbound := sum_slotMessages_add_busyServerCount_le Q aVec s hstep T
  simp only [busyServerCount_def, activeSubBatchCount_def] at hbound
  omega

/-- Proposition 3.1 (PI-Split rule formulation): specialization of
`piSplit_communication_overhead` to the PI-Split step update `piSplitStep`. -/
theorem piSplit_rule_communication_overhead {n : ℕ}
    (f : (Fin n → ℕ) → ℕ → ℝ → (Fin n → ℕ))
    (Q : ℕ → Fin n → ℕ) (LI : ℕ → Fin n) (a : ℕ → ℕ) (B : ℕ → ℝ) (s : ℕ → Fin n → ℕ)
    (hstep : ∀ t,
      Q (t + 1) = (piSplitStep f (Q t) (LI (t + 1)) (a (t + 1)) (B (t + 1)) (s (t + 1))).1)
    (T : ℕ) :
    ∑ t ∈ Finset.range T,
        slotMessages (Q t) (piSplitArrVec f (Q t) (LI (t + 1)) (a (t + 1)) (B (t + 1)))
          (Q (t + 1)) ≤
      (Finset.univ.filter (fun i ↦ 0 < Q 0 i)).card +
        ∑ t ∈ Finset.range T,
          (Finset.univ.filter (fun i ↦
            0 < piSplitArrVec f (Q t) (LI (t + 1)) (a (t + 1)) (B (t + 1)) i)).card := by
  have hstep' : ∀ t,
      Q (t + 1) = fun i ↦
        Q t i + piSplitArrVec f (Q t) (LI (t + 1)) (a (t + 1)) (B (t + 1)) i - s (t + 1) i := by
    intro t
    ext i
    simpa [fst_piSplitStep] using congr_fun (hstep t) i
  exact piSplit_communication_overhead Q
    (fun t ↦ piSplitArrVec f (Q (t - 1)) (LI t) (a t) (B t)) s hstep' T

/-- Corollary of Proposition 3.1 for PI-Split starting from an empty system ($Q(0) = 0$): at most
one token message is sent per non-empty sub-batch dispatched. -/
theorem piSplit_communication_overhead_of_empty {n : ℕ}
    (Q : ℕ → Fin n → ℕ) (aVec s : ℕ → Fin n → ℕ)
    (h0 : Q 0 = fun _ ↦ 0)
    (hstep : ∀ t, Q (t + 1) = fun i ↦ Q t i + aVec (t + 1) i - s (t + 1) i)
    (T : ℕ) :
    ∑ t ∈ Finset.range T, slotMessages (Q t) (aVec (t + 1)) (Q (t + 1)) ≤
      ∑ t ∈ Finset.range T, (Finset.univ.filter (fun i ↦ 0 < aVec (t + 1) i)).card := by
  simpa [h0] using piSplit_communication_overhead Q aVec s hstep T

end Papers.arxiv_2103_12140
