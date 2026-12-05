module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew M. Mironov, "Verification of MPI
   programs", arXiv:2110.08537, https://arxiv.org/abs/2110.08537. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_08537.MatMulAug

/-!
# Phase Invariants and Manager Transition Preservation for `matMulAugDP`

This module defines the computation-phase invariant `Phase1Inv` (`at_{P_0} ∈ {0, 1, 2}`), the
shutdown-phase invariant `Phase2Inv` (`at_{P_0} ∈ {3, 4}`), their disjunction `FullInv`, and the
exact monotone step counter `totalSteps = p0Steps + workerSteps`. It establishes initialization
(`phase1Inv_init`, `fullInv_init`) and step preservation for all manager transitions during the
computation phase.

## Main definitions

- `workerTokens`: per-worker token conservation counter.
- `rowTokens`: per-row-index token conservation counter.
- `Phase1Inv`, `Phase2Inv`, `FullInv`: full inductive state invariant of `matMulAugDP`.
- `p0Steps`, `workerSteps`, `totalSteps`: exact monotone step counter on reachable states.

## Main results

- `phase1Inv_init`, `fullInv_init`: every initial state of `matMulAugDP` satisfies `Phase1Inv`.
- `totalSteps_init`, `totalSteps_le_bound`: initial value `0` and explicit upper bound
  `totalSteps s ≤ 4 * nRows s + 3 * n + min n (nRows s) + 3` on every `FullInv` state.
- `phase1Inv_step_m00`, `phase1Inv_step_m01`, `phase1Inv_step_m12`, `phase1Inv_step_m21Gt`,
  `phase1Inv_step_m21Le`, `phase1Inv_step_m13`: preservation of `FullInv` and exact `+1`
  increment of `totalSteps` across all manager Phase-1 transitions.
-/

namespace Papers.arxiv_2110_08537

public section

universe u

section Definitions

variable {R : Type u} [Semiring R] {L M n : ℕ}

/-- Conservation counter for worker `r`: total number of active locations (pending message in
`α`, busy at worker node `1`, completed result in `c_0`, or selected `p` at manager node `2`)
currently occupied by worker `r`. -/
def workerTokens (s : MMState R L M n) (r : Fin n) : ℕ :=
  (if r.val + 1 ∈ alpha s then 1 else 0) +
  (if atW s r = 1 then 1 else 0) +
  (s.chan (.indexed 0)).countP (fun m ↦ decide (dynMsgSender m = some (r.val + 1))) +
  (if at0 s = 2 ∧ pVal s = r.val + 1 then 1 else 0)

/-- Conservation counter for row index `j`: total number of active locations (pending in some
worker channel `c_{r+1}`, being computed at some worker node `1`, waiting in `c_0`, or recorded in
`γ`) currently holding row `j`. -/
def rowTokens (s : MMState R L M n) (j : ℕ) : ℕ :=
  (∑ r : Fin n,
    (s.chan (.indexed (r.val + 1))).countP (fun m ↦ decide (dynMsgTag m = some j))) +
  (Finset.univ.filter (fun r : Fin n ↦ atW s r = 1 ∧ jW s r = j)).card +
  (s.chan (.indexed 0)).countP (fun m ↦ decide (dynMsgTag m = some j)) +
  (if j ∈ gamma s then 1 else 0)

/-- Inductive invariant during the computation phase (`at_{P_0}^s ∈ {0, 1, 2}`), strengthening all
12 statements of Theorem 2. -/
structure Phase1Inv (s : MMState R L M n) : Prop where
  /-- Manager is at control location `0`, `1`, or `2`. -/
  at0_lt : (at0 s).val < 3
  /-- Row count `N ≥ 1`. -/
  nRows_pos : 1 ≤ nRows s
  /-- Worker count variable matches `n`. -/
  nWorkers_eq : nWorkersVar s = n
  /-- Shutdown counter `l` remains `1` throughout the computation phase. -/
  lVal_eq : lVal s = 1
  /-- Next-row index `i ≥ 1`. -/
  iVal_pos : 1 ≤ iVal s
  /-- `i - 1 ≤ N` (Theorem 2(2)). -/
  iVal_le : iVal s - 1 ≤ nRows s
  /-- `k ≤ N` (Theorem 2(3)). -/
  kVal_le : kVal s ≤ nRows s
  /-- At node `0`, `i - 1 ≤ min n N` and `k = 0`. -/
  at0_zero_bounds : at0 s = 0 → iVal s - 1 ≤ min n (nRows s) ∧ kVal s = 0
  /-- At node `1` with `n ≥ 1` and `k < N`, `k < i - 1` (Theorem 2(4)). -/
  at0_one_lt : 1 ≤ n → at0 s = 1 → kVal s < nRows s → kVal s < iVal s - 1
  /-- At node `2`, `p ∈ {1, ..., min n (i - 1)}` (Theorem 2(7)). -/
  at0_two_p : at0 s = 2 → 1 ≤ pVal s ∧ pVal s ≤ n ∧ pVal s ≤ iVal s - 1
  /-- No worker has terminated during the computation phase. -/
  atW_ne_two : ∀ r : Fin n, atW s r ≠ 2
  /-- `α ⊆ {1, ..., min n (i - 1)}` (Theorem 2(1)). -/
  alpha_sub : alpha s ⊆ Finset.Icc 1 (min n (iVal s - 1))
  /-- `|γ| = k` (Theorem 2(3)). -/
  gamma_card : (gamma s).card = kVal s
  /-- `β` equals the set of row indices currently held by busy workers. -/
  beta_eq : beta s = (Finset.univ.filter (fun r : Fin n ↦ atW s r = 1)).image (jW s)
  /-- Every worker occupies at most one active location. -/
  workerTokens_le : ∀ r : Fin n, workerTokens s r ≤ 1
  /-- Workers with rank `≥ i` have not yet received any task. -/
  workerTokens_zero_ge : ∀ r : Fin n, iVal s ≤ r.val + 1 → workerTokens s r = 0
  /-- Every row index `1 ≤ j < i` occupies exactly one active location; all others occupy zero. -/
  rowTokens_eq : ∀ j : ℕ, rowTokens s j = if 1 ≤ j ∧ j < iVal s then 1 else 0
  /-- Worker channel `c_{r+1}` holds a single valid row message iff `r + 1 ∈ α`. -/
  workerChan_spec : ∀ r : Fin n,
    if r.val + 1 ∈ alpha s then
      ∃ idx, 1 ≤ idx ∧ idx < iVal s ∧
        s.chan (.indexed (r.val + 1)) = [mkWorkerMsg (some (rowA s idx)) 0 idx]
    else
      s.chan (.indexed (r.val + 1)) = []
  /-- Every busy worker holds a valid row `A_{j_r}` with `1 ≤ j_r < i`. -/
  workerActive_spec : ∀ r : Fin n, atW s r = 1 →
    1 ≤ jW s r ∧ jW s r < iVal s ∧ yW s r = some (rowA s (jW s r))
  /-- Every message in `c_0` has the form `(A_idx B, r + 1, idx)` with `1 ≤ idx < i`. -/
  managerChan_spec : ∀ m ∈ s.chan (.indexed 0),
    ∃ (idx : ℕ) (r : Fin n), 1 ≤ idx ∧ idx < iVal s ∧
      m = mkManagerMsg (Matrix.vecMul (rowA s idx) (matB s)) (r.val + 1) idx
  /-- Every row recorded in `γ` equals `A_j B` (Theorem 2(11)). -/
  rowC_spec : ∀ j ∈ gamma s, rowC s j = Matrix.vecMul (rowA s j) (matB s)

/-- Inductive invariant during the shutdown phase (`at_{P_0}^s ∈ {3, 4}`), tracking completion of
all `N` rows of `C = A B` and the termination messages sent to workers `1, ..., n`. -/
structure Phase2Inv (s : MMState R L M n) : Prop where
  /-- Manager is at control location `3` or `4`. -/
  at0_ge : 3 ≤ (at0 s).val
  /-- Row count `N ≥ 1`. -/
  nRows_pos : 1 ≤ nRows s
  /-- Worker count variable matches `n`. -/
  nWorkers_eq : nWorkersVar s = n
  /-- All `N` rows have been received (`k = N`). -/
  kVal_eq : kVal s = nRows s
  /-- Next-row index reached `N + 1`. -/
  iVal_eq : iVal s = nRows s + 1
  /-- Shutdown counter `l ≥ 1`. -/
  lVal_pos : 1 ≤ lVal s
  /-- Shutdown counter `l ≤ n + 1`. -/
  lVal_le : lVal s ≤ n + 1
  /-- At node `4`, all `n` shutdown messages have been sent (`l = n + 1`). -/
  at0_four_l : at0 s = 4 → lVal s = n + 1
  /-- `γ = {1, ..., N}`. -/
  gamma_eq : gamma s = Finset.Icc 1 (nRows s)
  /-- Every output row `C_j` (`1 ≤ j ≤ N`) equals `A_j B`. -/
  rowC_complete : ∀ j ∈ Finset.Icc 1 (nRows s), rowC s j = Matrix.vecMul (rowA s j) (matB s)
  /-- Manager channel `c_0` is empty. -/
  managerChan_empty : s.chan (.indexed 0) = []
  /-- Workers not yet sent a shutdown message sit at node `0` with empty channel. -/
  worker_unsent : ∀ r : Fin n, lVal s ≤ r.val + 1 →
    atW s r = 0 ∧ s.chan (.indexed (r.val + 1)) = []
  /-- Workers already sent a shutdown message are either waiting to receive `(none, 0, 0)`,
  processing `j_r = 0` at node `1`, or terminated at node `2`. -/
  worker_sent : ∀ r : Fin n, r.val + 1 < lVal s →
    (atW s r = 0 ∧ s.chan (.indexed (r.val + 1)) = [mkWorkerMsg none 0 0]) ∨
    (atW s r = 1 ∧ jW s r = 0 ∧ s.chan (.indexed (r.val + 1)) = []) ∨
    (atW s r = 2 ∧ s.chan (.indexed (r.val + 1)) = [])

/-- Full inductive state invariant of `matMulAugDP`: either `Phase1Inv` or `Phase2Inv`. -/
@[expose]
def FullInv (s : MMState R L M n) : Prop :=
  Phase1Inv s ∨ Phase2Inv s

/-- Exact step count contributed by manager `P_0` transitions from initialization to state `s`. -/
def p0Steps (s : MMState R L M n) : ℕ :=
  match (at0 s).val with
  | 0 => iVal s - 1
  | 1 => min n (nRows s) + 1 + 2 * kVal s
  | 2 => min n (nRows s) + 2 * kVal s
  | 3 => min n (nRows s) + 2 + 2 * nRows s + (lVal s - 1)
  | _ => min n (nRows s) + 3 + 2 * nRows s + n

/-- Exact step count contributed by worker `P_1, ..., P_n` transitions from initialization
to state `s`. -/
def workerSteps (s : MMState R L M n) : ℕ :=
  if (at0 s).val < 3 then
    (beta s).card + 2 * ((s.chan (.indexed 0)).length + (gamma s).card)
  else
    2 * nRows s + ∑ r : Fin n, (atW s r).val

/-- Total exact transition count from initialization to state `s`. -/
def totalSteps (s : MMState R L M n) : ℕ :=
  p0Steps s + workerSteps s

end Definitions

section PhaseHelpers

variable {R : Type u} [Semiring R] {L M n : ℕ}

/-- Sum change identity when modifying a `Fin m → ℕ` function at a single index `r₀`. -/
theorem sum_update_single {m : ℕ} (f g : Fin m → ℕ) (r₀ : Fin m)
    (h : ∀ r, r ≠ r₀ → g r = f r) :
    (∑ r, g r) + f r₀ = (∑ r, f r) + g r₀ := by
  have hsum : ∑ r ∈ Finset.univ.erase r₀, g r = ∑ r ∈ Finset.univ.erase r₀, f r :=
    Finset.sum_congr rfl (fun r hr ↦ h r (Finset.ne_of_mem_erase hr))
  have hf := Finset.add_sum_erase Finset.univ f (Finset.mem_univ r₀)
  have hg := Finset.add_sum_erase Finset.univ g (Finset.mem_univ r₀)
  omega

/-- Cardinality change identity for a predicate on `Fin m` modified at a single index `r₀`. -/
theorem card_filter_update_single {m : ℕ} (P Q : Fin m → Prop)
    [DecidablePred P] [DecidablePred Q] (r₀ : Fin m) (h : ∀ r, r ≠ r₀ → (Q r ↔ P r)) :
    (Finset.univ.filter Q).card + (if P r₀ then 1 else 0) =
    (Finset.univ.filter P).card + (if Q r₀ then 1 else 0) := by
  simp only [Finset.card_filter]
  exact sum_update_single (fun r ↦ if P r then 1 else 0) (fun r ↦ if Q r then 1 else 0) r₀
    (fun r hr ↦ by simp [h r hr])

/-- Tag-match count on a singleton worker message queue. -/
theorem countP_singleton_tag_worker (y : Option (Fin L → R)) (src tag j : ℕ) :
    ([mkWorkerMsg (R := R) (L := L) (M := M) (n := n) y src tag]).countP
      (fun m ↦ decide (dynMsgTag m = some j)) = if tag = j then 1 else 0 := by
  simp [List.countP_cons]

/-- Sender-match count on a `cons` manager queue. -/
theorem countP_cons_sender_manager (row : Fin M → R) (src tag p : ℕ)
    (rest : Queue (matMulSig R L M n)) :
    (mkManagerMsg (R := R) (L := L) (M := M) (n := n) row src tag :: rest).countP
      (fun m ↦ decide (dynMsgSender m = some p)) =
      (if src = p then 1 else 0) + rest.countP (fun m ↦ decide (dynMsgSender m = some p)) := by
  simp only [List.countP_cons, dynMsgSender_mkManagerMsg, Option.some.injEq]
  by_cases h : src = p <;> simp [h, Nat.add_comm]

/-- Tag-match count on a `cons` manager queue. -/
theorem countP_cons_tag_manager (row : Fin M → R) (src tag j : ℕ)
    (rest : Queue (matMulSig R L M n)) :
    (mkManagerMsg (R := R) (L := L) (M := M) (n := n) row src tag :: rest).countP
      (fun m ↦ decide (dynMsgTag m = some j)) =
      (if tag = j then 1 else 0) + rest.countP (fun m ↦ decide (dynMsgTag m = some j)) := by
  simp only [List.countP_cons, dynMsgTag_mkManagerMsg, Option.some.injEq]
  by_cases h : tag = j <;> simp [h, Nat.add_comm]

/-- Sender-match count after appending a manager message to a queue. -/
theorem countP_append_sender_manager (q : Queue (matMulSig R L M n))
    (row : Fin M → R) (src tag p : ℕ) :
    (q ++ [mkManagerMsg (R := R) (L := L) (M := M) (n := n) row src tag]).countP
      (fun m ↦ decide (dynMsgSender m = some p)) =
      q.countP (fun m ↦ decide (dynMsgSender m = some p)) + (if src = p then 1 else 0) := by
  rw [List.countP_append, countP_cons_sender_manager, List.countP_nil]
  omega

/-- Tag-match count after appending a manager message to a queue. -/
theorem countP_append_tag_manager (q : Queue (matMulSig R L M n))
    (row : Fin M → R) (src tag j : ℕ) :
    (q ++ [mkManagerMsg (R := R) (L := L) (M := M) (n := n) row src tag]).countP
      (fun m ↦ decide (dynMsgTag m = some j)) =
      q.countP (fun m ↦ decide (dynMsgTag m = some j)) + (if tag = j then 1 else 0) := by
  rw [List.countP_append, countP_cons_tag_manager, List.countP_nil]
  omega

/-- Every element of `γ` lies in `{1, ..., i - 1}` during the computation phase. -/
theorem phase1_gamma_sub {s : MMState R L M n} (h : Phase1Inv s) :
    gamma s ⊆ Finset.Icc 1 (iVal s - 1) := by
  intro j hj
  have hrt := h.rowTokens_eq j
  unfold rowTokens at hrt
  by_cases hrange : 1 ≤ j ∧ j < iVal s
  · exact Finset.mem_Icc.mpr ⟨hrange.1, by omega⟩
  · simp only [hrange, hj, ↓reduceIte] at hrt
    omega

/-- `k ≤ i - 1` throughout the computation phase. -/
theorem phase1_kVal_le_iVal_pred {s : MMState R L M n} (h : Phase1Inv s) :
    kVal s ≤ iVal s - 1 := by
  rw [← h.gamma_card]
  have hcard := Finset.card_le_card (phase1_gamma_sub h)
  simpa [Nat.card_Icc] using hcard

/-- Once `k = N` in Phase 1, `i = N + 1`, `γ = {1, ..., N}`, `β = ∅`, all channels are empty,
and all workers sit at node `0`. -/
theorem phase1_kVal_eq_nRows_imp {s : MMState R L M n} (h : Phase1Inv s)
    (hk : kVal s = nRows s) :
    iVal s = nRows s + 1 ∧ gamma s = Finset.Icc 1 (nRows s) ∧
    s.chan (.indexed 0) = [] ∧ beta s = ∅ ∧
    (∀ r : Fin n, atW s r = 0 ∧ s.chan (.indexed (r.val + 1)) = []) := by
  have hi_ge : nRows s ≤ iVal s - 1 := hk ▸ phase1_kVal_le_iVal_pred h
  have hi_eq : iVal s = nRows s + 1 := by have := h.iVal_pos; have := h.iVal_le; omega
  have hγ_sub : gamma s ⊆ Finset.Icc 1 (nRows s) := by
    have hs := phase1_gamma_sub h
    simpa [hi_eq] using hs
  have hγ_eq : gamma s = Finset.Icc 1 (nRows s) :=
    Finset.eq_of_subset_of_card_le hγ_sub (by simp [h.gamma_card, hk])
  have hall_zero : ∀ j : ℕ,
      (∑ r : Fin n,
        (s.chan (.indexed (r.val + 1))).countP (fun m ↦ decide (dynMsgTag m = some j))) = 0 ∧
      (Finset.univ.filter (fun r : Fin n ↦ atW s r = 1 ∧ jW s r = j)).card = 0 ∧
      (s.chan (.indexed 0)).countP (fun m ↦ decide (dynMsgTag m = some j)) = 0 := by
    intro j
    have hrt := h.rowTokens_eq j
    unfold rowTokens at hrt
    rw [hi_eq, hγ_eq] at hrt
    by_cases hj : 1 ≤ j ∧ j < nRows s + 1
    · have hjmem : j ∈ Finset.Icc 1 (nRows s) := Finset.mem_Icc.mpr ⟨hj.1, by omega⟩
      simp only [hj, and_self, hjmem, ↓reduceIte] at hrt
      omega
    · have hjmem : j ∉ Finset.Icc 1 (nRows s) := by
        rw [Finset.mem_Icc]; omega
      simp only [hj, hjmem, ↓reduceIte] at hrt
      omega
  have hc0 : s.chan (.indexed 0) = [] := by
    cases hq : s.chan (.indexed 0) with
    | nil => rfl
    | cons m rest =>
      obtain ⟨idx, r, _, _, rfl⟩ := h.managerChan_spec m (by simp [hq])
      have hc := (hall_zero idx).2.2
      rw [hq, countP_cons_tag_manager] at hc
      simp at hc
  have hatW0 : ∀ r : Fin n, atW s r = 0 := by
    intro r
    have hne2 := h.atW_ne_two r
    have hne1 : atW s r ≠ 1 := by
      intro h1
      have hcard := (hall_zero (jW s r)).2.1
      have hmem : r ∈ Finset.univ.filter (fun q : Fin n ↦ atW s q = 1 ∧ jW s q = jW s r) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, h1, rfl⟩
      have hpos : 0 < (Finset.univ.filter (fun q : Fin n ↦ atW s q = 1 ∧ jW s q = jW s r)).card :=
        Finset.card_pos.mpr ⟨r, hmem⟩
      omega
    rcases hv : atW s r with ⟨v, hvlt⟩
    match v with
    | 0 => rfl
    | 1 => exact absurd (Fin.ext (by simpa using congrArg Fin.val hv)) hne1
    | 2 => exact absurd (Fin.ext (by simpa using congrArg Fin.val hv)) hne2
  have hβ : beta s = ∅ := by
    rw [h.beta_eq]
    ext j
    simp [hatW0]
  have hchW : ∀ r : Fin n, s.chan (.indexed (r.val + 1)) = [] := by
    intro r
    have hspec := h.workerChan_spec r
    split_ifs at hspec with hα
    · obtain ⟨idx, _, _, hq⟩ := hspec
      have hsum := (hall_zero idx).1
      have hle := Finset.single_le_sum (f := fun q : Fin n ↦
        (s.chan (.indexed (q.val + 1))).countP (fun m ↦ decide (dynMsgTag m = some idx)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
      rw [hq, countP_singleton_tag_worker] at hle
      simp at hle
      omega
    · exact hspec
  exact ⟨hi_eq, hγ_eq, hc0, hβ, fun r ↦ ⟨hatW0 r, hchW r⟩⟩

private theorem length_eq_sum_countP_tag {q : Queue (matMulSig R L M n)} {S : Finset ℕ}
    (hmem : ∀ m ∈ q, ∃ j ∈ S, dynMsgTag m = some j) :
    q.length = ∑ j ∈ S, q.countP (fun m ↦ decide (dynMsgTag m = some j)) := by
  induction q with
  | nil => simp
  | cons m rest ih =>
    rw [List.length_cons]
    obtain ⟨j₀, hj₀, htag⟩ := hmem m List.mem_cons_self
    have hsum_cons :
        ∑ j ∈ S, (m :: rest).countP (fun x ↦ decide (dynMsgTag x = some j)) =
        (∑ j ∈ S, if j₀ = j then 1 else 0) +
        ∑ j ∈ S, rest.countP (fun x ↦ decide (dynMsgTag x = some j)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [List.countP_cons, htag, Option.some.injEq]
      by_cases heq : j₀ = j <;> simp [heq, Nat.add_comm]
    rw [hsum_cons]
    have h1 : (∑ j ∈ S, if j₀ = j then 1 else 0) = 1 := by simp [hj₀]
    rw [h1, ih (fun x hx ↦ hmem x (List.mem_cons_of_mem m hx))]
    omega

/-- Bound `|β| + |[c_0]| + |γ| ≤ N` during the computation phase. -/
theorem phase1_beta_c0_gamma_le {s : MMState R L M n} (h : Phase1Inv s) :
    (beta s).card + (s.chan (.indexed 0)).length + (gamma s).card ≤ nRows s := by
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 (iVal s - 1), rowTokens s j = iVal s - 1 := by
    have h1 : ∀ j ∈ Finset.Icc 1 (iVal s - 1), rowTokens s j = 1 := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [h.rowTokens_eq j]
      have hpos := h.iVal_pos
      have : 1 ≤ j ∧ j < iVal s := ⟨hj.1, by omega⟩
      simp [this]
    rw [Finset.sum_congr rfl h1]
    simp [Nat.card_Icc]
  have hβ_le : (beta s).card ≤
      ∑ j ∈ Finset.Icc 1 (iVal s - 1),
        (Finset.univ.filter (fun r : Fin n ↦ atW s r = 1 ∧ jW s r = j)).card := by
    have hsub : beta s ⊆ Finset.Icc 1 (iVal s - 1) := by
      intro j hj
      rw [h.beta_eq, Finset.mem_image] at hj
      obtain ⟨r, hr, rfl⟩ := hj
      rw [Finset.mem_filter] at hr
      obtain ⟨h1, h2, _⟩ := h.workerActive_spec r hr.2
      exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    calc (beta s).card = ∑ j ∈ beta s, 1 := by simp
      _ ≤ ∑ j ∈ beta s,
            (Finset.univ.filter (fun r : Fin n ↦ atW s r = 1 ∧ jW s r = j)).card := by
          apply Finset.sum_le_sum
          intro j hj
          rw [h.beta_eq, Finset.mem_image] at hj
          obtain ⟨r, hr, rfl⟩ := hj
          rw [Finset.mem_filter] at hr
          exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr.2, rfl⟩⟩
      _ ≤ ∑ j ∈ Finset.Icc 1 (iVal s - 1),
            (Finset.univ.filter (fun r : Fin n ↦ atW s r = 1 ∧ jW s r = j)).card :=
          Finset.sum_le_sum_of_subset hsub
  have hc0_eq : (s.chan (.indexed 0)).length =
      ∑ j ∈ Finset.Icc 1 (iVal s - 1),
        (s.chan (.indexed 0)).countP (fun m ↦ decide (dynMsgTag m = some j)) :=
    length_eq_sum_countP_tag fun m hm ↦ by
      obtain ⟨idx, r, h1, h2, rfl⟩ := h.managerChan_spec m hm
      exact ⟨idx, Finset.mem_Icc.mpr ⟨h1, by omega⟩, dynMsgTag_mkManagerMsg _ _ _⟩
  have hγ_eq : (gamma s).card =
      ∑ j ∈ Finset.Icc 1 (iVal s - 1), if j ∈ gamma s then 1 else 0 := by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (phase1_gamma_sub h)]
  have hsum_split :
      (∑ j ∈ Finset.Icc 1 (iVal s - 1),
        (Finset.univ.filter (fun r : Fin n ↦ atW s r = 1 ∧ jW s r = j)).card) +
      (∑ j ∈ Finset.Icc 1 (iVal s - 1),
        (s.chan (.indexed 0)).countP (fun m ↦ decide (dynMsgTag m = some j))) +
      (∑ j ∈ Finset.Icc 1 (iVal s - 1), if j ∈ gamma s then 1 else 0) ≤
      ∑ j ∈ Finset.Icc 1 (iVal s - 1), rowTokens s j := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    unfold rowTokens
    omega
  have hile := h.iVal_le
  omega

/-- A worker with `workerTokens ≤ 1` cannot simultaneously be in `α` and active at node `1`. -/
theorem workerTokens_alpha_atW_false {s : MMState R L M n} {r : Fin n}
    (hwt : workerTokens s r ≤ 1) (hα : r.val + 1 ∈ alpha s) (h1 : atW s r = 1) : False := by
  unfold workerTokens at hwt
  simp only [hα, h1, ↓reduceIte] at hwt
  omega

/-- A worker with `workerTokens ≤ 1` cannot simultaneously be in `α` and have a message in `c_0`. -/
theorem workerTokens_alpha_chan0_false {s : MMState R L M n} {r : Fin n}
    (hwt : workerTokens s r ≤ 1) (hα : r.val + 1 ∈ alpha s)
    (hc : 1 ≤ (s.chan (.indexed 0)).countP (fun x ↦ decide (dynMsgSender x = some (r.val + 1)))) :
    False := by
  unfold workerTokens at hwt
  simp only [hα, ↓reduceIte] at hwt
  omega

/-- A worker with `workerTokens ≤ 1` cannot simultaneously be in `α` and selected as `p` at
manager node `2`. -/
theorem workerTokens_alpha_at0_two_false {s : MMState R L M n} {r : Fin n}
    (hwt : workerTokens s r ≤ 1) (hα : r.val + 1 ∈ alpha s)
    (h2 : at0 s = 2) (hp : pVal s = r.val + 1) : False := by
  unfold workerTokens at hwt
  simp only [hα, h2, hp, and_self, ↓reduceIte] at hwt
  omega

/-- `workerTokens` is preserved under worker transition `0 → 1` during Phase 1. -/
theorem workerTokens_eq_of_w01 {s s' : MMState R L M n} {r : Fin n}
    (hα_mem : r.val + 1 ∈ alpha s) (hat : atW s r = 0)
    (hα' : alpha s' = (alpha s).erase (r.val + 1))
    (hatW' : ∀ q : Fin n, atW s' q = if q = r then 1 else atW s q)
    (hc0' : s'.chan (.indexed 0) = s.chan (.indexed 0))
    (hat0' : at0 s' = at0 s) (hp' : pVal s' = pVal s) (q : Fin n) :
    workerTokens s' q = workerTokens s q := by
  unfold workerTokens
  rw [hα', hatW' q, hc0', hat0', hp']
  by_cases hqr : q = r
  · subst hqr
    simp only [Finset.notMem_erase, ↓reduceIte, hα_mem, hat, show ¬ ((0 : Fin 3) = 1) by decide]
  · have hne : q.val ≠ r.val := fun heq ↦ hqr (Fin.ext heq)
    simp [hqr, Finset.mem_erase, hne]

/-- `workerTokens` is preserved under worker transition `1 → 0` during Phase 1. -/
theorem workerTokens_eq_of_w10 {s s' : MMState R L M n} {r : Fin n}
    (hat : atW s r = 1) (hα' : alpha s' = alpha s)
    (hatW' : ∀ q : Fin n, atW s' q = if q = r then 0 else atW s q)
    {row : Fin M → R} {tag : ℕ}
    (hc0' : s'.chan (.indexed 0) = s.chan (.indexed 0) ++ [mkManagerMsg row (r.val + 1) tag])
    (hat0' : at0 s' = at0 s) (hp' : pVal s' = pVal s) (q : Fin n) :
    workerTokens s' q = workerTokens s q := by
  unfold workerTokens
  rw [hα', hatW' q, hc0', countP_append_sender_manager, hat0', hp']
  by_cases hqr : q = r
  · subst hqr; simp [hat]; omega
  · have hne_val : r.val ≠ q.val := fun heq ↦ hqr (Fin.ext heq.symm)
    simp [hqr, hne_val]

/-- `rowTokens` is preserved under worker transition `0 → 1` during Phase 1. -/
theorem rowTokens_eq_of_w01 {s s' : MMState R L M n} {r : Fin n}
    {yNew : Option (Fin L → R)} {idx : ℕ}
    (hat : atW s r = 0)
    (hch : s.chan (.indexed (r.val + 1)) = [mkWorkerMsg yNew 0 idx])
    (hcW' : ∀ q : Fin n, s'.chan (.indexed (q.val + 1)) =
      if q = r then [] else s.chan (.indexed (q.val + 1)))
    (hatW' : ∀ q : Fin n, atW s' q = if q = r then 1 else atW s q)
    (hjW' : ∀ q : Fin n, jW s' q = if q = r then idx else jW s q)
    (hc0' : s'.chan (.indexed 0) = s.chan (.indexed 0))
    (hγ' : gamma s' = gamma s) (j : ℕ) :
    rowTokens s' j = rowTokens s j := by
  unfold rowTokens
  have hsum := sum_update_single
    (fun q : Fin n ↦ (s.chan (.indexed (q.val + 1))).countP
      (fun m ↦ decide (dynMsgTag m = some j)))
    (fun q : Fin n ↦ (s'.chan (.indexed (q.val + 1))).countP
      (fun m ↦ decide (dynMsgTag m = some j)))
    r (fun q hqr ↦ by rw [hcW' q]; simp [hqr])
  rw [hcW' r] at hsum
  simp only [↓reduceIte, List.countP_nil, hch, countP_singleton_tag_worker] at hsum
  have hcard := card_filter_update_single
    (fun q : Fin n ↦ atW s q = 1 ∧ jW s q = j)
    (fun q : Fin n ↦ atW s' q = 1 ∧ jW s' q = j)
    r (fun q hqr ↦ by simp [hatW' q, hjW' q, hqr])
  simp only [hat, show ¬ ((0 : Fin 3) = 1) by decide, false_and, ↓reduceIte,
    hatW' r, hjW' r, true_and] at hcard
  rw [hc0', hγ']
  omega

/-- `rowTokens` is preserved under worker transition `1 → 0` during Phase 1. -/
theorem rowTokens_eq_of_w10 {s s' : MMState R L M n} {r : Fin n}
    (hat : atW s r = 1)
    (hcW' : ∀ q : Fin n, s'.chan (.indexed (q.val + 1)) = s.chan (.indexed (q.val + 1)))
    (hatW' : ∀ q : Fin n, atW s' q = if q = r then 0 else atW s q)
    (hjW' : ∀ q : Fin n, jW s' q = jW s q)
    {row : Fin M → R}
    (hc0' : s'.chan (.indexed 0) = s.chan (.indexed 0) ++ [mkManagerMsg row (r.val + 1) (jW s r)])
    (hγ' : gamma s' = gamma s) (j : ℕ) :
    rowTokens s' j = rowTokens s j := by
  unfold rowTokens
  have hcard := card_filter_update_single
    (fun q : Fin n ↦ atW s q = 1 ∧ jW s q = j)
    (fun q : Fin n ↦ atW s' q = 1 ∧ jW s' q = j)
    r (fun q hqr ↦ by simp [hatW' q, hjW' q, hqr])
  simp only [hat, true_and, hatW' r, ↓reduceIte, show ¬ ((0 : Fin 3) = 1) by decide,
    false_and] at hcard
  simp only [hcW', hc0', countP_append_tag_manager, hγ']
  omega

private theorem countP_tag_pos_of_mem_chanTags {s : MMState R L M n} {c : Channel} {j : ℕ}
    (hj : j ∈ chanTags s c) :
    1 ≤ (s.chan c).countP (fun m ↦ decide (dynMsgTag m = some j)) := by
  obtain ⟨m, hm, ht⟩ := (mem_chanTags_iff s c j).mp hj
  exact List.countP_pos_iff.mpr ⟨m, hm, by simp [ht]⟩

private theorem countP_tag_worker_le_sum (s : MMState R L M n) (r : Fin n) (j : ℕ) :
    (s.chan (.indexed (r.val + 1))).countP (fun m ↦ decide (dynMsgTag m = some j)) ≤
    ∑ q : Fin n,
      (s.chan (.indexed (q.val + 1))).countP (fun m ↦ decide (dynMsgTag m = some j)) :=
  Finset.single_le_sum (f := fun q : Fin n ↦
    (s.chan (.indexed (q.val + 1))).countP (fun m ↦ decide (dynMsgTag m = some j)))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)

/-- When `rowTokens s j ≤ 1`, distinct worker channels cannot both carry tag `j`. -/
theorem rowTokens_le_one_disjoint_workerChans {s : MMState R L M n} {j : ℕ}
    {r₁ r₂ : Fin n} (hne : r₁ ≠ r₂) (hle : rowTokens s j ≤ 1)
    (h1 : j ∈ chanTags s (.indexed (r₁.val + 1)))
    (h2 : j ∈ chanTags s (.indexed (r₂.val + 1))) : False := by
  have hc1 := countP_tag_pos_of_mem_chanTags h1
  have hc2 := countP_tag_pos_of_mem_chanTags h2
  have hsum :
      (s.chan (.indexed (r₁.val + 1))).countP (fun m ↦ decide (dynMsgTag m = some j)) +
      (s.chan (.indexed (r₂.val + 1))).countP (fun m ↦ decide (dynMsgTag m = some j)) ≤
      ∑ r : Fin n,
        (s.chan (.indexed (r.val + 1))).countP (fun m ↦ decide (dynMsgTag m = some j)) := by
    calc _ = ∑ r ∈ ({r₁, r₂} : Finset (Fin n)),
            (s.chan (.indexed (r.val + 1))).countP (fun m ↦ decide (dynMsgTag m = some j)) := by
          rw [Finset.sum_pair hne]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  unfold rowTokens at hle
  omega

/-- When `rowTokens s j ≤ 1`, a tag in a worker channel cannot also be held by a busy worker. -/
theorem rowTokens_le_one_not_workerChan_and_busy {s : MMState R L M n} {j : ℕ}
    {r r' : Fin n} (hle : rowTokens s j ≤ 1)
    (hch : j ∈ chanTags s (.indexed (r.val + 1))) (hact : atW s r' = 1) (hj : jW s r' = j) :
    False := by
  have hc := countP_tag_pos_of_mem_chanTags hch
  have hsum := countP_tag_worker_le_sum s r j
  have hcard : 1 ≤ (Finset.univ.filter (fun q : Fin n ↦ atW s q = 1 ∧ jW s q = j)).card :=
    Finset.card_pos.mpr ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ r', hact, hj⟩⟩
  unfold rowTokens at hle
  omega

/-- When `rowTokens s j ≤ 1`, a tag in a worker channel cannot also appear in `c_0`. -/
theorem rowTokens_le_one_not_workerChan_and_managerChan {s : MMState R L M n} {j : ℕ}
    {r : Fin n} (hle : rowTokens s j ≤ 1)
    (hch : j ∈ chanTags s (.indexed (r.val + 1))) (hc0 : j ∈ chanTags s (.indexed 0)) :
    False := by
  have hc := countP_tag_pos_of_mem_chanTags hch
  have hsum := countP_tag_worker_le_sum s r j
  have h0 := countP_tag_pos_of_mem_chanTags hc0
  unfold rowTokens at hle
  omega

/-- When `rowTokens s j ≤ 1`, a tag in a worker channel cannot also lie in `γ`. -/
theorem rowTokens_le_one_not_workerChan_and_gamma {s : MMState R L M n} {j : ℕ}
    {r : Fin n} (hle : rowTokens s j ≤ 1)
    (hch : j ∈ chanTags s (.indexed (r.val + 1))) (hγ : j ∈ gamma s) : False := by
  have hc := countP_tag_pos_of_mem_chanTags hch
  have hsum := countP_tag_worker_le_sum s r j
  unfold rowTokens at hle
  simp only [hγ, ↓reduceIte] at hle
  omega

/-- When `rowTokens s j ≤ 1`, a row held by a busy worker cannot also appear in `c_0`. -/
theorem rowTokens_le_one_not_busy_and_managerChan {s : MMState R L M n} {j : ℕ}
    {r : Fin n} (hle : rowTokens s j ≤ 1) (hact : atW s r = 1) (hj : jW s r = j)
    (hc0 : j ∈ chanTags s (.indexed 0)) : False := by
  have hcard : 1 ≤ (Finset.univ.filter (fun q : Fin n ↦ atW s q = 1 ∧ jW s q = j)).card :=
    Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hact, hj⟩⟩
  have h0 := countP_tag_pos_of_mem_chanTags hc0
  unfold rowTokens at hle
  omega

/-- When `rowTokens s j ≤ 1`, a row held by a busy worker cannot also lie in `γ`. -/
theorem rowTokens_le_one_not_busy_and_gamma {s : MMState R L M n} {j : ℕ}
    {r : Fin n} (hle : rowTokens s j ≤ 1) (hact : atW s r = 1) (hj : jW s r = j)
    (hγ : j ∈ gamma s) : False := by
  have hcard : 1 ≤ (Finset.univ.filter (fun q : Fin n ↦ atW s q = 1 ∧ jW s q = j)).card :=
    Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hact, hj⟩⟩
  unfold rowTokens at hle
  simp only [hγ, ↓reduceIte] at hle
  omega

/-- When `rowTokens s j ≤ 1`, a tag in `c_0` cannot also lie in `γ`. -/
theorem rowTokens_le_one_not_managerChan_and_gamma {s : MMState R L M n} {j : ℕ}
    (hle : rowTokens s j ≤ 1) (hc0 : j ∈ chanTags s (.indexed 0)) (hγ : j ∈ gamma s) : False := by
  have h0 := countP_tag_pos_of_mem_chanTags hc0
  unfold rowTokens at hle
  simp only [hγ, ↓reduceIte] at hle
  omega

/-- When `rowTokens s j ≤ 1`, at most one busy worker can hold row tag `j`. -/
theorem rowTokens_le_one_unique_busy {s : MMState R L M n} {j : ℕ} {r q : Fin n}
    (hle : rowTokens s j ≤ 1) (hqr : q ≠ r)
    (hr : atW s r = 1) (hjr : jW s r = j) (hq : atW s q = 1) (hjq : jW s q = j) : False := by
  have hsub : {r, q} ⊆ Finset.univ.filter (fun u : Fin n ↦ atW s u = 1 ∧ jW s u = j) := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu
    · rw [hu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr, hjr⟩
    · rw [hu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq, hjq⟩
  have hcard : 2 ≤ (Finset.univ.filter (fun u : Fin n ↦ atW s u = 1 ∧ jW s u = j)).card := by
    calc 2 = ({r, q} : Finset (Fin n)).card := (Finset.card_pair hqr.symm).symm
      _ ≤ _ := Finset.card_le_card hsub
  unfold rowTokens at hle
  omega

/-- Any tag in a worker channel contributes at least `1` to `rowTokens`. -/
theorem rowTokens_pos_of_workerChan {s : MMState R L M n} {r : Fin n} {j : ℕ}
    (h : j ∈ chanTags s (.indexed (r.val + 1))) : 1 ≤ rowTokens s j := by
  have hc := countP_tag_pos_of_mem_chanTags h
  have hsum := countP_tag_worker_le_sum s r j
  unfold rowTokens
  omega

/-- Any busy worker holding tag `j` contributes at least `1` to `rowTokens`. -/
theorem rowTokens_pos_of_busy {s : MMState R L M n} {r : Fin n} {j : ℕ}
    (hact : atW s r = 1) (hj : jW s r = j) : 1 ≤ rowTokens s j := by
  have hcard : 1 ≤ (Finset.univ.filter (fun q : Fin n ↦ atW s q = 1 ∧ jW s q = j)).card :=
    Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hact, hj⟩⟩
  unfold rowTokens
  omega

/-- Any tag in `c_0` contributes at least `1` to `rowTokens`. -/
theorem rowTokens_pos_of_managerChan {s : MMState R L M n} {j : ℕ}
    (h : j ∈ chanTags s (.indexed 0)) : 1 ≤ rowTokens s j := by
  have h0 := countP_tag_pos_of_mem_chanTags h
  unfold rowTokens
  omega

/-- Any element of `γ` contributes at least `1` to `rowTokens`. -/
theorem rowTokens_pos_of_gamma {s : MMState R L M n} {j : ℕ}
    (h : j ∈ gamma s) : 1 ≤ rowTokens s j := by
  unfold rowTokens
  simp only [h, ↓reduceIte]
  omega

/-- If `rowTokens s j = 1`, tag `j` resides in a worker channel, a busy worker, `c_0`, or `γ`. -/
theorem rowTokens_eq_one_cases {s : MMState R L M n} {j : ℕ} (hrt : rowTokens s j = 1) :
    (∃ r : Fin n, j ∈ chanTags s (.indexed (r.val + 1))) ∨
    (∃ r : Fin n, atW s r = 1 ∧ jW s r = j) ∨
    j ∈ chanTags s (.indexed 0) ∨
    j ∈ gamma s := by
  unfold rowTokens at hrt
  by_cases hγ : j ∈ gamma s
  · exact Or.inr (Or.inr (Or.inr hγ))
  · simp only [hγ, ↓reduceIte, Nat.add_zero] at hrt
    by_cases hc0 : 0 < (s.chan (.indexed 0)).countP (fun m ↦ decide (dynMsgTag m = some j))
    · obtain ⟨m, hm, ht⟩ := List.countP_pos_iff.mp hc0
      exact Or.inr (Or.inr (Or.inl
        ((mem_chanTags_iff s (.indexed 0) j).mpr ⟨m, hm, by simpa using ht⟩)))
    · by_cases hβ :
          0 < (Finset.univ.filter (fun r : Fin n ↦ atW s r = 1 ∧ jW s r = j)).card
      · obtain ⟨r, hr⟩ := Finset.card_pos.mp hβ
        rw [Finset.mem_filter] at hr
        exact Or.inr (Or.inl ⟨r, hr.2.1, hr.2.2⟩)
      · have hsum_pos : 0 < ∑ r : Fin n,
            (s.chan (.indexed (r.val + 1))).countP (fun m ↦ decide (dynMsgTag m = some j)) := by
          omega
        obtain ⟨r, _, hr_pos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hsum_pos)
        obtain ⟨m, hm, ht⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero hr_pos)
        exact Or.inl ⟨r, (mem_chanTags_iff s (.indexed (r.val + 1)) j).mpr
          ⟨m, hm, by simpa using ht⟩⟩

/-- Every initial state of `matMulAugDP` has `totalSteps = 0`. -/
theorem totalSteps_init {s₀ : MMState R L M n}
    (hinit : (matMulAugDP R L M n).IsInitial s₀) : totalSteps s₀ = 0 := by
  rw [matMulAugDP_isInitial_iff] at hinit
  obtain ⟨hch, _, hi, _, _, _, hat0, _, _, hβ, hγ⟩ := hinit
  unfold totalSteps p0Steps workerSteps
  rw [hat0, hi, hβ, hch, hγ]
  simp

/-- Every `FullInv` state satisfies the explicit step-count upper bound
`totalSteps s ≤ 4 * nRows s + 3 * n + min n (nRows s) + 3`. -/
theorem totalSteps_le_bound {s : MMState R L M n} (hinv : FullInv s) :
    totalSteps s ≤ 4 * nRows s + 3 * n + min n (nRows s) + 3 := by
  unfold totalSteps workerSteps
  rcases hinv with h1 | h2
  · have hlt := h1.at0_lt
    have hw := phase1_beta_c0_gamma_le h1
    have hk := h1.kVal_le
    simp only [hlt, ↓reduceIte]
    rcases hv : at0 s with ⟨v, hvlt⟩
    match v with
    | 0 =>
      have hp : p0Steps s = iVal s - 1 := by unfold p0Steps; rw [hv]; rfl
      have hb := (h1.at0_zero_bounds (by rw [hv]; rfl)).1
      omega
    | 1 =>
      have hp : p0Steps s = min n (nRows s) + 1 + 2 * kVal s := by unfold p0Steps; rw [hv]; rfl
      omega
    | 2 =>
      have hp : p0Steps s = min n (nRows s) + 2 * kVal s := by unfold p0Steps; rw [hv]; rfl
      omega
    | _ + 3 => rw [hv] at hlt; simp at hlt
  · have hge := h2.at0_ge
    have hl := h2.lVal_le
    have hnotlt : ¬ (at0 s).val < 3 := by omega
    have hsum_le : ∑ r : Fin n, (atW s r).val ≤ 2 * n := by
      calc ∑ r : Fin n, (atW s r).val
          ≤ ∑ _r : Fin n, 2 := Finset.sum_le_sum (fun r _ ↦ by have := (atW s r).isLt; omega)
        _ = 2 * n := by simp [Nat.mul_comm]
    simp only [hnotlt, ↓reduceIte]
    rcases hv : at0 s with ⟨v, hvlt⟩
    match v with
    | 0 => rw [hv] at hge; simp at hge
    | 1 => rw [hv] at hge; simp at hge
    | 2 => rw [hv] at hge; simp at hge
    | 3 =>
      have hp : p0Steps s = min n (nRows s) + 2 + 2 * nRows s + (lVal s - 1) := by
        unfold p0Steps; rw [hv]; rfl
      omega
    | 4 =>
      have hp : p0Steps s = min n (nRows s) + 3 + 2 * nRows s + n := by
        unfold p0Steps; rw [hv]; rfl
      omega

/-- Exact `+1` step increment for Phase-1 worker transitions. -/
theorem totalSteps_add_one_of_phase1_worker {s s' : MMState R L M n}
    (hlt : (at0 s).val < 3) (hat0 : at0 s' = at0 s) (hN : nRows s' = nRows s)
    (hi : iVal s' = iVal s) (hk : kVal s' = kVal s) (hl : lVal s' = lVal s)
    (hinc : (beta s').card + 2 * ((s'.chan (.indexed 0)).length + (gamma s').card) =
      (beta s).card + 2 * ((s.chan (.indexed 0)).length + (gamma s).card) + 1) :
    totalSteps s' = totalSteps s + 1 := by
  unfold totalSteps p0Steps workerSteps
  rw [hat0, hN, hi, hk, hl]
  simp only [hlt, ↓reduceIte]
  omega

/-- Exact `+1` step increment for Phase-2 manager shutdown loop transition `3 → 3`. -/
theorem totalSteps_add_one_of_phase2_m33 {s s' : MMState R L M n}
    (hat : at0 s = 3) (hat' : at0 s' = 3) (hN : nRows s' = nRows s)
    (hl1 : 1 ≤ lVal s) (hl' : lVal s' = lVal s + 1)
    (hatW : ∀ q : Fin n, atW s' q = atW s q) :
    totalSteps s' = totalSteps s + 1 := by
  unfold totalSteps p0Steps workerSteps
  rw [hat', hat, hN, hl']
  simp only [show (3 : Fin 5).val = 3 from rfl, show ¬ (3 < 3) by omega, ↓reduceIte, hatW]
  omega

/-- Exact `+1` step increment for Phase-2 manager termination transition `3 → 4`. -/
theorem totalSteps_add_one_of_phase2_m34 {s s' : MMState R L M n}
    (hat : at0 s = 3) (hat' : at0 s' = 4) (hN : nRows s' = nRows s)
    (hl : lVal s = n + 1) (hatW : ∀ q : Fin n, atW s' q = atW s q) :
    totalSteps s' = totalSteps s + 1 := by
  unfold totalSteps p0Steps workerSteps
  rw [hat', hat, hN, hl]
  simp only [show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
    show ¬ (3 < 3) by omega, show ¬ (4 < 3) by omega, ↓reduceIte, hatW]
  omega

/-- Exact `+1` step increment for Phase-2 worker transitions advancing one worker node by `1`. -/
theorem totalSteps_add_one_of_phase2_worker {s s' : MMState R L M n}
    (hge : 3 ≤ (at0 s).val) (hat' : at0 s' = at0 s) (hN : nRows s' = nRows s)
    (hi : iVal s' = iVal s) (hk : kVal s' = kVal s) (hl : lVal s' = lVal s)
    (hsum : ∑ q : Fin n, (atW s' q).val = (∑ q : Fin n, (atW s q).val) + 1) :
    totalSteps s' = totalSteps s + 1 := by
  unfold totalSteps p0Steps workerSteps
  rw [hat', hN, hi, hk, hl]
  have hnotlt : ¬ (at0 s).val < 3 := by omega
  simp only [hnotlt, ↓reduceIte]
  omega

end PhaseHelpers

section InitAndManagerSteps

variable {R : Type u} [Semiring R] {L M n : ℕ}

/-- Every initial state of `matMulAugDP` satisfies `Phase1Inv` (hence `FullInv`). -/
theorem phase1Inv_init {s₀ : MMState R L M n}
    (hinit : (matMulAugDP R L M n).IsInitial s₀) : Phase1Inv s₀ := by
  rw [matMulAugDP_isInitial_iff] at hinit
  obtain ⟨hch, hN, hi, hk, hl, hn, hat0, hatW, hα, hβ, hγ⟩ := hinit
  refine {
    at0_lt := by simp [hat0]
    nRows_pos := hN
    nWorkers_eq := hn
    lVal_eq := hl
    iVal_pos := by omega
    iVal_le := by omega
    kVal_le := by omega
    at0_zero_bounds := fun _ ↦ ⟨by omega, hk⟩
    at0_one_lt := fun _ h1 _ ↦ absurd (hat0.symm.trans h1) (by decide)
    at0_two_p := fun h2 ↦ absurd (hat0.symm.trans h2) (by decide)
    atW_ne_two := fun r h2 ↦ absurd ((hatW r).symm.trans h2) (by decide)
    alpha_sub := by simp [hα]
    gamma_card := by simp [hγ, hk]
    beta_eq := by
      rw [hβ]
      ext j
      simp [hatW]
    workerTokens_le := fun r ↦ by
      unfold workerTokens
      simp [hα, hatW r, hch, hat0]
    workerTokens_zero_ge := fun r _ ↦ by
      unfold workerTokens
      simp [hα, hatW r, hch, hat0]
    rowTokens_eq := fun j ↦ by
      unfold rowTokens
      have hnot : ¬ (1 ≤ j ∧ j < iVal s₀) := by omega
      simp [hch, hatW, hγ, hnot]
    workerChan_spec := fun r ↦ by
      simp [hα, hch]
    workerActive_spec := fun r h1 ↦ absurd ((hatW r).symm.trans h1) (by decide)
    managerChan_spec := fun m hm ↦ by simp [hch] at hm
    rowC_spec := fun j hj ↦ by simp [hγ] at hj
  }

/-- Every initial state of `matMulAugDP` satisfies `FullInv`. -/
theorem fullInv_init {s₀ : MMState R L M n}
    (hinit : (matMulAugDP R L M n).IsInitial s₀) : FullInv s₀ :=
  Or.inl (phase1Inv_init hinit)

/-- Preservation of `Phase1Inv` and `+1` step count under manager edge `0 → 0`. -/
theorem phase1Inv_step_m00 {s s' : MMState R L M n} (hinv : Phase1Inv s)
    (hat : at0 s = 0) (hg : iVal s ≤ min (nWorkersVar s) (nRows s))
    (hs' : s' = ((s.updateChan (.indexed (iVal s))
      (s.chan (.indexed (iVal s)) ++ [mkWorkerMsg (some (rowA s (iVal s))) 0 (iVal s)]))
      |>.updateVal .varAlpha ⟨insert (iVal s) (alpha s)⟩
      |>.updateVal .varI ⟨iVal s + 1⟩
      |>.updateVal .varAt0 ⟨0⟩)) :
    Phase1Inv s' ∧ totalSteps s' = totalSteps s + 1 := by
  have h1 : 1 ≤ iVal s := hinv.iVal_pos
  have hn : nWorkersVar s = n := hinv.nWorkers_eq
  have hi_le_min : iVal s ≤ min n (nRows s) := by omega
  have hi_le_n : iVal s ≤ n := le_trans hi_le_min (Nat.min_le_left _ _)
  have hi_le_N : iVal s ≤ nRows s := le_trans hi_le_min (Nat.min_le_right _ _)
  let r₀ : Fin n := ⟨iVal s - 1, by omega⟩
  have hr₀_val : r₀.val + 1 = iVal s := by dsimp [r₀]; omega
  have hwt0 : workerTokens s r₀ = 0 := hinv.workerTokens_zero_ge r₀ (by omega)
  have hnotα : iVal s ∉ alpha s := by
    intro hmem
    unfold workerTokens at hwt0
    rw [hr₀_val] at hwt0
    simp [hmem] at hwt0
  have hch_r₀ : s.chan (.indexed (iVal s)) = [] := by
    have hsp := hinv.workerChan_spec r₀
    rw [hr₀_val] at hsp
    simpa [hnotα] using hsp
  have ⟨hA', hB', hN', hn', hC', hi', hk', hl', hat0', hα', hβ', hγ'⟩ :
      rowA s' = rowA s ∧ matB s' = matB s ∧ nRows s' = nRows s ∧
      nWorkersVar s' = nWorkersVar s ∧ rowC s' = rowC s ∧ iVal s' = iVal s + 1 ∧
      kVal s' = kVal s ∧ lVal s' = lVal s ∧ at0 s' = 0 ∧
      alpha s' = insert (iVal s) (alpha s) ∧ beta s' = beta s ∧ gamma s' = gamma s := by
    simp [hs']
  have hyW' : ∀ r, yW s' r = yW s r := fun r ↦ by simp [hs']
  have hjW' : jW s' = jW s := funext fun r ↦ by simp [hs']
  have hatW' : ∀ r, atW s' r = atW s r := fun r ↦ by simp [hs']
  have hc0' : s'.chan (.indexed 0) = s.chan (.indexed 0) := by
    have hne : Channel.indexed 0 ≠ Channel.indexed (iVal s) := by
      intro h; have := Channel.indexed.inj h; omega
    rw [hs']; simp [Function.update_of_ne hne]
  have hcW' : ∀ r : Fin n, s'.chan (.indexed (r.val + 1)) =
      if r = r₀ then [mkWorkerMsg (some (rowA s (iVal s))) 0 (iVal s)]
      else s.chan (.indexed (r.val + 1)) := by
    intro r
    rw [hs']
    simp only [ProcessState.updateVal_chan, ProcessState.updateChan_chan]
    by_cases hrr : r = r₀
    · subst hrr
      rw [hr₀_val, Function.update_self, hch_r₀, List.nil_append]
      simp
    · have hne : Channel.indexed (r.val + 1) ≠ Channel.indexed (iVal s) := by
        intro heq; apply hrr; exact Fin.ext (by have := Channel.indexed.inj heq; omega)
      rw [Function.update_of_ne hne]
      simp [hrr]
  have hwt' : ∀ r : Fin n,
      workerTokens s' r = workerTokens s r + (if r = r₀ then 1 else 0) := by
    intro r
    unfold workerTokens
    rw [hα', hatW', hc0', hat0', hat]
    by_cases hrr : r = r₀
    · subst hrr
      rw [hr₀_val]
      simp only [Finset.mem_insert_self, ↓reduceIte, hnotα,
        show ¬ ((0 : Fin 5) = 2) by decide, false_and]
      omega
    · have hne : r.val + 1 ≠ iVal s := fun heq ↦ hrr (Fin.ext (by omega))
      simp [hne, hrr]
  have hrt' : ∀ j : ℕ, rowTokens s' j = if 1 ≤ j ∧ j < iVal s' then 1 else 0 := by
    intro j
    unfold rowTokens
    have hsum := sum_update_single
      (fun r : Fin n ↦ (s.chan (.indexed (r.val + 1))).countP
        (fun m ↦ decide (dynMsgTag m = some j)))
      (fun r : Fin n ↦ (s'.chan (.indexed (r.val + 1))).countP
        (fun m ↦ decide (dynMsgTag m = some j)))
      r₀ (fun r hr ↦ by rw [hcW' r]; simp [hr])
    rw [hcW' r₀] at hsum
    simp only [↓reduceIte, countP_singleton_tag_worker, hr₀_val, hch_r₀, List.countP_nil] at hsum
    have hold := hinv.rowTokens_eq j
    unfold rowTokens at hold
    simp only [hatW', hjW', hc0', hγ', hi']
    by_cases hlt : 1 ≤ j ∧ j < iVal s
    · have hlt' : 1 ≤ j ∧ j < iVal s + 1 := ⟨hlt.1, by omega⟩
      have hne : iVal s ≠ j := by omega
      simp only [hlt, hlt', and_self, hne, ↓reduceIte] at hold hsum ⊢
      omega
    · by_cases heq : iVal s = j
      · subst heq
        simp only [lt_self_iff_false, and_false, ↓reduceIte] at hold
        simp only [show 1 ≤ iVal s by omega, Nat.lt_succ_self, and_self, ↓reduceIte] at hsum ⊢
        omega
      · have hlt' : ¬ (1 ≤ j ∧ j < iVal s + 1) := by omega
        simp only [hlt, hlt', heq, ↓reduceIte] at hold hsum ⊢
        omega
  refine ⟨{
    at0_lt := by simp [hat0']
    nRows_pos := hN' ▸ hinv.nRows_pos
    nWorkers_eq := hn' ▸ hinv.nWorkers_eq
    lVal_eq := hl' ▸ hinv.lVal_eq
    iVal_pos := by omega
    iVal_le := by omega
    kVal_le := by rw [hk', hN']; exact hinv.kVal_le
    at0_zero_bounds := fun _ ↦ ⟨by omega, hk' ▸ (hinv.at0_zero_bounds hat).2⟩
    at0_one_lt := fun _ h1 _ ↦ absurd (hat0'.symm.trans h1) (by decide)
    at0_two_p := fun h2 ↦ absurd (hat0'.symm.trans h2) (by decide)
    atW_ne_two := fun r ↦ hatW' r ▸ hinv.atW_ne_two r
    alpha_sub := by
      rw [hα', hi']
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
      · have hm := Finset.mem_Icc.mp (hinv.alpha_sub hx)
        exact Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
    gamma_card := by rw [hγ', hk']; exact hinv.gamma_card
    beta_eq := by simp [hβ', hatW', hjW', hinv.beta_eq]
    workerTokens_le := fun r ↦ by
      rw [hwt' r]
      by_cases hrr : r = r₀
      · subst hrr; simp [hwt0]
      · simp [hrr, hinv.workerTokens_le r]
    workerTokens_zero_ge := fun r hge ↦ by
      rw [hi'] at hge
      rw [hwt' r]
      have hne : r ≠ r₀ := fun heq ↦ by subst heq; omega
      simp [hne, hinv.workerTokens_zero_ge r (by omega)]
    rowTokens_eq := hrt'
    workerChan_spec := fun r ↦ by
      rw [hα', hcW' r]
      by_cases hrr : r = r₀
      · subst hrr
        simp only [↓reduceIte, hr₀_val, Finset.mem_insert_self]
        exact ⟨iVal s, h1, by omega, by rw [hA']⟩
      · have hne : r.val + 1 ≠ iVal s := fun heq ↦ hrr (Fin.ext (by omega))
        simp only [hrr, ↓reduceIte, Finset.mem_insert, hne, false_or]
        have hsp := hinv.workerChan_spec r
        split_ifs at hsp ⊢ with hmem
        · obtain ⟨idx, ha, hb, hq⟩ := hsp
          exact ⟨idx, ha, by omega, by rw [hA', hq]⟩
        · exact hsp
    workerActive_spec := fun r hact ↦ by
      rw [hatW'] at hact
      obtain ⟨ha, hb, hc⟩ := hinv.workerActive_spec r hact
      exact ⟨by rw [hjW']; exact ha, by rw [hjW', hi']; omega, by rw [hyW', hA', hjW']; exact hc⟩
    managerChan_spec := fun m hm ↦ by
      rw [hc0'] at hm
      obtain ⟨idx, r, ha, hb, heq⟩ := hinv.managerChan_spec m hm
      exact ⟨idx, r, ha, by omega, by rw [hA', hB']; exact heq⟩
    rowC_spec := fun j hj ↦ by
      rw [hγ'] at hj
      rw [hC', hA', hB']
      exact hinv.rowC_spec j hj
  }, ?_⟩
  unfold totalSteps p0Steps workerSteps
  rw [hat0', hat, hi', hβ', hc0', hγ']
  simp only [Fin.val_zero, show (0 : ℕ) < 3 by omega, ↓reduceIte]
  omega

private theorem phase1Inv_update_at0_one {s s' : MMState R L M n} (hinv : Phase1Inv s)
    (hs' : s' = s.updateVal .varAt0 ⟨1⟩)
    (h1lt : 1 ≤ n → kVal s < nRows s → kVal s < iVal s - 1) :
    Phase1Inv s' := by
  have ⟨hA', hB', hN', hn', hC', hi', hk', hl', hat0', hα', hβ', hγ'⟩ :
      rowA s' = rowA s ∧ matB s' = matB s ∧ nRows s' = nRows s ∧
      nWorkersVar s' = nWorkersVar s ∧ rowC s' = rowC s ∧ iVal s' = iVal s ∧
      kVal s' = kVal s ∧ lVal s' = lVal s ∧ at0 s' = 1 ∧
      alpha s' = alpha s ∧ beta s' = beta s ∧ gamma s' = gamma s := by
    simp [hs']
  have hyW' : ∀ r, yW s' r = yW s r := fun r ↦ by simp [hs']
  have hjW' : jW s' = jW s := funext fun r ↦ by simp [hs']
  have hatW' : ∀ r, atW s' r = atW s r := fun r ↦ by simp [hs']
  have hch' : s'.chan = s.chan := by rw [hs']; simp
  have hwt_le : ∀ r, workerTokens s' r ≤ workerTokens s r := fun r ↦ by
    unfold workerTokens
    rw [hα', hatW', hch', hat0']
    simp only [show ¬ ((1 : Fin 5) = 2) by decide, false_and, ↓reduceIte]
    omega
  have hrt' : ∀ j, rowTokens s' j = rowTokens s j := fun j ↦ by
    unfold rowTokens; simp [hch', hatW', hjW', hγ']
  exact {
    at0_lt := by simp [hat0']
    nRows_pos := hN' ▸ hinv.nRows_pos
    nWorkers_eq := hn' ▸ hinv.nWorkers_eq
    lVal_eq := hl' ▸ hinv.lVal_eq
    iVal_pos := hi' ▸ hinv.iVal_pos
    iVal_le := by rw [hi', hN']; exact hinv.iVal_le
    kVal_le := by rw [hk', hN']; exact hinv.kVal_le
    at0_zero_bounds := fun h0 ↦ absurd (hat0'.symm.trans h0) (by decide)
    at0_one_lt := fun hn1 _ hlt ↦ by rw [hk', hN'] at hlt; rw [hk', hi']; exact h1lt hn1 hlt
    at0_two_p := fun h2 ↦ absurd (hat0'.symm.trans h2) (by decide)
    atW_ne_two := fun r ↦ hatW' r ▸ hinv.atW_ne_two r
    alpha_sub := by rw [hα', hi']; exact hinv.alpha_sub
    gamma_card := by rw [hγ', hk']; exact hinv.gamma_card
    beta_eq := by simp [hβ', hatW', hjW', hinv.beta_eq]
    workerTokens_le := fun r ↦ le_trans (hwt_le r) (hinv.workerTokens_le r)
    workerTokens_zero_ge := fun r hge ↦
      Nat.eq_zero_of_le_zero
        (le_trans (hwt_le r) (le_of_eq (hinv.workerTokens_zero_ge r (hi' ▸ hge))))
    rowTokens_eq := fun j ↦ by rw [hrt', hi']; exact hinv.rowTokens_eq j
    workerChan_spec := fun r ↦ by simpa [hα', hch', hi', hA'] using hinv.workerChan_spec r
    workerActive_spec := fun r hact ↦ by
      simpa [hatW', hjW', hi', hyW', hA'] using hinv.workerActive_spec r (hatW' r ▸ hact)
    managerChan_spec := fun m hm ↦ by
      simpa [hch', hi', hA', hB'] using hinv.managerChan_spec m (hch' ▸ hm)
    rowC_spec := fun j hj ↦ by
      simpa [hγ', hC', hA', hB'] using hinv.rowC_spec j (hγ' ▸ hj)
  }

/-- Preservation of `Phase1Inv` and `+1` step count under manager edge `0 → 1`. -/
theorem phase1Inv_step_m01 {s s' : MMState R L M n} (hinv : Phase1Inv s)
    (hat : at0 s = 0) (hg : iVal s > min (nWorkersVar s) (nRows s))
    (hs' : s' = s.updateVal .varAt0 ⟨1⟩) :
    Phase1Inv s' ∧ totalSteps s' = totalSteps s + 1 := by
  have hb := hinv.at0_zero_bounds hat
  have hn := hinv.nWorkers_eq
  have hi_eq : iVal s - 1 = min n (nRows s) := by omega
  refine ⟨phase1Inv_update_at0_one hinv hs' (fun hn1 _ ↦ by
    have hN1 := hinv.nRows_pos; rw [hb.2]; omega), ?_⟩
  unfold totalSteps p0Steps workerSteps
  simp only [hs', at0_updateVal_self, nRows_updateVal_of_ne, kVal_updateVal_of_ne,
    beta_updateVal_of_ne, gamma_updateVal_of_ne, ProcessState.updateVal_chan, ne_eq,
    Sigma.mk.injEq, reduceCtorEq, false_and, not_false_eq_true, hat, hb.2, Fin.val_zero,
    Fin.val_one, show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega, ↓reduceIte]
  omega

/-- Preservation of `Phase1Inv` and `+1` step count under manager edge `1 → 2`. -/
theorem phase1Inv_step_m12 {s s' : MMState R L M n} (hinv : Phase1Inv s)
    (hat : at0 s = 1) (hg : kVal s < nRows s)
    (row : Fin M → R) (pNew jNew : ℕ) (rest : Queue (matMulSig R L M n))
    (hch : s.chan (.indexed 0) = mkManagerMsg row pNew jNew :: rest)
    (hs' : s' = {
      val := (((((s.val.update .varP ⟨pNew⟩).update .varJ ⟨jNew⟩).update .varC
        (Function.update (rowC s) jNew row)).update .varGamma ⟨insert jNew (gamma s)⟩).update
        .varK ⟨kVal s + 1⟩).update .varAt0 ⟨2⟩
      chan := Function.update s.chan (.indexed 0) rest
    }) :
    Phase1Inv s' ∧ totalSteps s' = totalSteps s + 1 := by
  obtain ⟨idx, r₀, hidx1, hidx2, hmsg⟩ :=
    hinv.managerChan_spec _ (by rw [hch]; exact List.mem_cons_self)
  obtain ⟨hrow, hpNew, hjNew⟩ := mkManagerMsg_inj hmsg
  subst jNew; subst pNew
  have hwt_r₀ : workerTokens s r₀ ≤ 1 := hinv.workerTokens_le r₀
  have hc0_r₀ : 1 ≤ (s.chan (.indexed 0)).countP
      (fun m ↦ decide (dynMsgSender m = some (r₀.val + 1))) := by
    rw [hch, countP_cons_sender_manager]; simp
  have hr₀_lt_i : r₀.val + 1 < iVal s := by
    by_contra hge
    have hz := hinv.workerTokens_zero_ge r₀ (by omega)
    unfold workerTokens at hz
    omega
  have hnotγ : idx ∉ gamma s := by
    intro hmem
    have hrt := hinv.rowTokens_eq idx
    unfold rowTokens at hrt
    rw [hch, countP_cons_tag_manager] at hrt
    simp only [↓reduceIte, hmem] at hrt
    have hle : (if 1 ≤ idx ∧ idx < iVal s then 1 else 0) ≤ 1 := by split_ifs <;> omega
    omega
  have hs'_eq : s' = ((((((s.updateChan (.indexed 0) rest).updateVal .varP ⟨r₀.val + 1⟩).updateVal
      .varJ ⟨idx⟩).updateVal .varC (Function.update (rowC s) idx row)).updateVal
      .varGamma ⟨insert idx (gamma s)⟩).updateVal .varK ⟨kVal s + 1⟩).updateVal .varAt0 ⟨2⟩ := by
    rw [hs']; rfl
  have ⟨hA', hB', hN', hn', hC', hi', hk', hl', hp', hat0', hα', hβ', hγ'⟩ :
      rowA s' = rowA s ∧ matB s' = matB s ∧ nRows s' = nRows s ∧
      nWorkersVar s' = nWorkersVar s ∧ rowC s' = Function.update (rowC s) idx row ∧
      iVal s' = iVal s ∧ kVal s' = kVal s + 1 ∧ lVal s' = lVal s ∧ pVal s' = r₀.val + 1 ∧
      at0 s' = 2 ∧ alpha s' = alpha s ∧ beta s' = beta s ∧
      gamma s' = insert idx (gamma s) := by
    simp [hs'_eq]
  have hyW' : ∀ r, yW s' r = yW s r := fun r ↦ by simp [hs'_eq]
  have hjW' : jW s' = jW s := funext fun r ↦ by simp [hs'_eq]
  have hatW' : ∀ r, atW s' r = atW s r := fun r ↦ by simp [hs'_eq]
  have hc0' : s'.chan (.indexed 0) = rest := by rw [hs']; simp
  have hcW' : ∀ r : Fin n, s'.chan (.indexed (r.val + 1)) = s.chan (.indexed (r.val + 1)) := by
    intro r
    rw [hs']; simp
  have hwt' : ∀ r : Fin n, workerTokens s' r = workerTokens s r := by
    intro r
    unfold workerTokens
    rw [hα', hatW', hc0', hat0', hp', hat, hch, countP_cons_sender_manager]
    by_cases hrr : r₀.val = r.val
    · simp [hrr]; omega
    · simp [hrr]
  have hrt' : ∀ j : ℕ, rowTokens s' j = rowTokens s j := by
    intro j
    unfold rowTokens
    simp only [hcW', hatW', hjW', hc0', hγ', hch, countP_cons_tag_manager]
    by_cases heq : idx = j
    · subst heq
      simp only [↓reduceIte, Finset.mem_insert_self, hnotγ]
      omega
    · have hne : j ≠ idx := Ne.symm heq
      simp [heq, Finset.mem_insert, hne]
  refine ⟨{
    at0_lt := by simp [hat0']
    nRows_pos := hN' ▸ hinv.nRows_pos
    nWorkers_eq := hn' ▸ hinv.nWorkers_eq
    lVal_eq := hl' ▸ hinv.lVal_eq
    iVal_pos := hi' ▸ hinv.iVal_pos
    iVal_le := by rw [hi', hN']; exact hinv.iVal_le
    kVal_le := by rw [hk', hN']; omega
    at0_zero_bounds := fun h0 ↦ absurd (hat0'.symm.trans h0) (by decide)
    at0_one_lt := fun _ h1 _ ↦ absurd (hat0'.symm.trans h1) (by decide)
    at0_two_p := fun _ ↦ ⟨by rw [hp']; omega, by rw [hp']; exact r₀.isLt, by rw [hp', hi']; omega⟩
    atW_ne_two := fun r ↦ hatW' r ▸ hinv.atW_ne_two r
    alpha_sub := by rw [hα', hi']; exact hinv.alpha_sub
    gamma_card := by rw [hγ', hk', Finset.card_insert_of_notMem hnotγ, hinv.gamma_card]
    beta_eq := by simp [hβ', hatW', hjW', hinv.beta_eq]
    workerTokens_le := fun r ↦ by rw [hwt']; exact hinv.workerTokens_le r
    workerTokens_zero_ge := fun r hge ↦ by rw [hwt']; exact hinv.workerTokens_zero_ge r (hi' ▸ hge)
    rowTokens_eq := fun j ↦ by rw [hrt', hi']; exact hinv.rowTokens_eq j
    workerChan_spec := fun r ↦ by
      simpa [hα', hcW', hi', hA'] using hinv.workerChan_spec r
    workerActive_spec := fun r hact ↦ by
      simpa [hatW', hjW', hi', hyW', hA'] using hinv.workerActive_spec r (hatW' r ▸ hact)
    managerChan_spec := fun m hm ↦ by
      rw [hc0'] at hm
      obtain ⟨j, r, ha, hb, heq⟩ :=
        hinv.managerChan_spec m (by rw [hch]; exact List.mem_cons_of_mem _ hm)
      exact ⟨j, r, ha, hi' ▸ hb, by rw [hA', hB']; exact heq⟩
    rowC_spec := fun j hj ↦ by
      rw [hγ', Finset.mem_insert] at hj
      rw [hC', hA', hB']
      rcases hj with rfl | hj
      · rw [Function.update_self, hrow]
      · have hne : j ≠ idx := fun heq ↦ hnotγ (heq ▸ hj)
        rw [Function.update_of_ne hne]
        exact hinv.rowC_spec j hj
  }, ?_⟩
  unfold totalSteps p0Steps workerSteps
  rw [hat0', hat, hN', hk', hβ', hc0', hγ', hch, List.length_cons,
    Finset.card_insert_of_notMem hnotγ]
  simp only [Fin.val_one, Fin.val_two, show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega,
    ↓reduceIte]
  omega

/-- Preservation of `Phase1Inv` and `+1` step count under manager edge `2 → 1` (`i > N`). -/
theorem phase1Inv_step_m21Gt {s s' : MMState R L M n} (hinv : Phase1Inv s)
    (hat : at0 s = 2) (hg : iVal s > nRows s) (hs' : s' = s.updateVal .varAt0 ⟨1⟩) :
    Phase1Inv s' ∧ totalSteps s' = totalSteps s + 1 := by
  have hi_eq : iVal s - 1 = nRows s := by have := hinv.iVal_le; omega
  refine ⟨phase1Inv_update_at0_one hinv hs' (fun _ hlt ↦ by omega), ?_⟩
  unfold totalSteps p0Steps workerSteps
  simp only [hs', at0_updateVal_self, nRows_updateVal_of_ne, kVal_updateVal_of_ne,
    beta_updateVal_of_ne, gamma_updateVal_of_ne, ProcessState.updateVal_chan, ne_eq,
    Sigma.mk.injEq, reduceCtorEq, false_and, not_false_eq_true, hat, Fin.val_one, Fin.val_two,
    show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega, ↓reduceIte]
  omega

/-- Preservation of `Phase1Inv` and `+1` step count under manager edge `2 → 1` (`i ≤ N`). -/
theorem phase1Inv_step_m21Le {s s' : MMState R L M n} (hinv : Phase1Inv s)
    (hat : at0 s = 2) (hg : iVal s ≤ nRows s)
    (hs' : s' = ((s.updateChan (.indexed (pVal s))
      (s.chan (.indexed (pVal s)) ++ [mkWorkerMsg (some (rowA s (iVal s))) 0 (iVal s)]))
      |>.updateVal .varAlpha ⟨insert (pVal s) (alpha s)⟩
      |>.updateVal .varI ⟨iVal s + 1⟩
      |>.updateVal .varAt0 ⟨1⟩)) :
    Phase1Inv s' ∧ totalSteps s' = totalSteps s + 1 := by
  obtain ⟨hp1, hpn, hpi⟩ := hinv.at0_two_p hat
  let r₀ : Fin n := ⟨pVal s - 1, by omega⟩
  have hr₀_val : r₀.val + 1 = pVal s := by dsimp [r₀]; omega
  have hwt_r₀ : workerTokens s r₀ ≤ 1 := hinv.workerTokens_le r₀
  have hnotα : pVal s ∉ alpha s := by
    intro hmem
    unfold workerTokens at hwt_r₀
    rw [hr₀_val] at hwt_r₀
    simp [hmem, hat] at hwt_r₀
  have hch_r₀ : s.chan (.indexed (pVal s)) = [] := by
    have hsp := hinv.workerChan_spec r₀
    rw [hr₀_val] at hsp
    simpa [hnotα] using hsp
  have ⟨hA', hB', hN', hn', hC', hi', hk', hl', hat0', hα', hβ', hγ'⟩ :
      rowA s' = rowA s ∧ matB s' = matB s ∧ nRows s' = nRows s ∧
      nWorkersVar s' = nWorkersVar s ∧ rowC s' = rowC s ∧ iVal s' = iVal s + 1 ∧
      kVal s' = kVal s ∧ lVal s' = lVal s ∧ at0 s' = 1 ∧
      alpha s' = insert (pVal s) (alpha s) ∧ beta s' = beta s ∧ gamma s' = gamma s := by
    simp [hs']
  have hyW' : ∀ r, yW s' r = yW s r := fun r ↦ by simp [hs']
  have hjW' : jW s' = jW s := funext fun r ↦ by simp [hs']
  have hatW' : ∀ r, atW s' r = atW s r := fun r ↦ by simp [hs']
  have hc0' : s'.chan (.indexed 0) = s.chan (.indexed 0) := by
    have hne : Channel.indexed 0 ≠ Channel.indexed (pVal s) := by
      intro h; have := Channel.indexed.inj h; omega
    rw [hs']; simp [Function.update_of_ne hne]
  have hcW' : ∀ r : Fin n, s'.chan (.indexed (r.val + 1)) =
      if r = r₀ then [mkWorkerMsg (some (rowA s (iVal s))) 0 (iVal s)]
      else s.chan (.indexed (r.val + 1)) := by
    intro r
    rw [hs']
    simp only [ProcessState.updateVal_chan, ProcessState.updateChan_chan]
    by_cases hrr : r = r₀
    · subst hrr
      rw [hr₀_val, Function.update_self, hch_r₀, List.nil_append]
      simp
    · have hne : Channel.indexed (r.val + 1) ≠ Channel.indexed (pVal s) := by
        intro heq; apply hrr; exact Fin.ext (by have := Channel.indexed.inj heq; omega)
      rw [Function.update_of_ne hne]
      simp [hrr]
  have hwt' : ∀ r : Fin n, workerTokens s' r = workerTokens s r := by
    intro r
    unfold workerTokens
    rw [hα', hatW', hc0', hat0', hat]
    by_cases hrr : r = r₀
    · subst hrr
      rw [hr₀_val]
      simp only [Finset.mem_insert_self, ↓reduceIte, hnotα,
        show ¬ ((1 : Fin 5) = 2) by decide, false_and, true_and]
      omega
    · have hne : r.val + 1 ≠ pVal s := fun heq ↦ hrr (Fin.ext (by omega))
      simp [hne, show ¬ ((1 : Fin 5) = 2) by decide, show ¬ (pVal s = r.val + 1) from Ne.symm hne]
  have hrt' : ∀ j : ℕ, rowTokens s' j = if 1 ≤ j ∧ j < iVal s' then 1 else 0 := by
    intro j
    unfold rowTokens
    have hsum := sum_update_single
      (fun r : Fin n ↦ (s.chan (.indexed (r.val + 1))).countP
        (fun m ↦ decide (dynMsgTag m = some j)))
      (fun r : Fin n ↦ (s'.chan (.indexed (r.val + 1))).countP
        (fun m ↦ decide (dynMsgTag m = some j)))
      r₀ (fun r hr ↦ by rw [hcW' r]; simp [hr])
    rw [hcW' r₀] at hsum
    simp only [↓reduceIte, countP_singleton_tag_worker, hr₀_val, hch_r₀, List.countP_nil] at hsum
    have hold := hinv.rowTokens_eq j
    unfold rowTokens at hold
    simp only [hatW', hjW', hc0', hγ', hi']
    have h1 := hinv.iVal_pos
    by_cases hlt : 1 ≤ j ∧ j < iVal s
    · have hlt' : 1 ≤ j ∧ j < iVal s + 1 := ⟨hlt.1, by omega⟩
      have hne : iVal s ≠ j := by omega
      simp only [hlt, hlt', and_self, hne, ↓reduceIte] at hold hsum ⊢
      omega
    · by_cases heq : iVal s = j
      · subst heq
        simp only [lt_self_iff_false, and_false, ↓reduceIte] at hold
        simp only [show 1 ≤ iVal s by omega, Nat.lt_succ_self, and_self, ↓reduceIte] at hsum ⊢
        omega
      · have hlt' : ¬ (1 ≤ j ∧ j < iVal s + 1) := by omega
        simp only [hlt, hlt', heq, ↓reduceIte] at hold hsum ⊢
        omega
  have hk_le_i := phase1_kVal_le_iVal_pred hinv
  refine ⟨{
    at0_lt := by simp [hat0']
    nRows_pos := hN' ▸ hinv.nRows_pos
    nWorkers_eq := hn' ▸ hinv.nWorkers_eq
    lVal_eq := hl' ▸ hinv.lVal_eq
    iVal_pos := by omega
    iVal_le := by rw [hi', hN']; omega
    kVal_le := by rw [hk', hN']; exact hinv.kVal_le
    at0_zero_bounds := fun h0 ↦ absurd (hat0'.symm.trans h0) (by decide)
    at0_one_lt := fun _ _ _ ↦ by rw [hk', hi']; omega
    at0_two_p := fun h2 ↦ absurd (hat0'.symm.trans h2) (by decide)
    atW_ne_two := fun r ↦ hatW' r ▸ hinv.atW_ne_two r
    alpha_sub := by
      rw [hα', hi']
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_Icc.mpr ⟨hp1, by omega⟩
      · have hm := Finset.mem_Icc.mp (hinv.alpha_sub hx)
        exact Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
    gamma_card := by rw [hγ', hk']; exact hinv.gamma_card
    beta_eq := by simp [hβ', hatW', hjW', hinv.beta_eq]
    workerTokens_le := fun r ↦ by rw [hwt']; exact hinv.workerTokens_le r
    workerTokens_zero_ge := fun r hge ↦ by
      rw [hwt']; exact hinv.workerTokens_zero_ge r (by rw [hi'] at hge; omega)
    rowTokens_eq := hrt'
    workerChan_spec := fun r ↦ by
      rw [hα', hcW' r]
      by_cases hrr : r = r₀
      · subst hrr
        simp only [↓reduceIte, hr₀_val, Finset.mem_insert_self]
        exact ⟨iVal s, hinv.iVal_pos, by omega, by rw [hA']⟩
      · have hne : r.val + 1 ≠ pVal s := fun heq ↦ hrr (Fin.ext (by omega))
        simp only [hrr, ↓reduceIte, Finset.mem_insert, hne, false_or]
        have hsp := hinv.workerChan_spec r
        split_ifs at hsp ⊢ with hmem
        · obtain ⟨idx, ha, hb, hq⟩ := hsp
          exact ⟨idx, ha, by omega, by rw [hA', hq]⟩
        · exact hsp
    workerActive_spec := fun r hact ↦ by
      rw [hatW'] at hact
      obtain ⟨ha, hb, hc⟩ := hinv.workerActive_spec r hact
      exact ⟨by rw [hjW']; exact ha, by rw [hjW', hi']; omega, by rw [hyW', hA', hjW']; exact hc⟩
    managerChan_spec := fun m hm ↦ by
      rw [hc0'] at hm
      obtain ⟨idx, r, ha, hb, heq⟩ := hinv.managerChan_spec m hm
      exact ⟨idx, r, ha, by omega, by rw [hA', hB']; exact heq⟩
    rowC_spec := fun j hj ↦ by
      rw [hγ'] at hj
      rw [hC', hA', hB']
      exact hinv.rowC_spec j hj
  }, ?_⟩
  unfold totalSteps p0Steps workerSteps
  rw [hat0', hat, hN', hk', hβ', hc0', hγ']
  simp only [Fin.val_one, Fin.val_two, show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega,
    ↓reduceIte]
  omega

/-- Transition from `Phase1Inv` to `Phase2Inv` and `+1` step count under manager edge `1 → 3`. -/
theorem phase1Inv_step_m13 {s s' : MMState R L M n} (hinv : Phase1Inv s)
    (hat : at0 s = 1) (hg : kVal s ≥ nRows s) (hs' : s' = s.updateVal .varAt0 ⟨3⟩) :
    Phase2Inv s' ∧ totalSteps s' = totalSteps s + 1 := by
  have hk_eq : kVal s = nRows s := le_antisymm hinv.kVal_le hg
  obtain ⟨hi_eq, hγ_eq, hc0, hβ, hW⟩ := phase1_kVal_eq_nRows_imp hinv hk_eq
  have ⟨hA', hB', hN', hn', hC', hi', hk', hl', hat0', hγ'⟩ :
      rowA s' = rowA s ∧ matB s' = matB s ∧ nRows s' = nRows s ∧
      nWorkersVar s' = nWorkersVar s ∧ rowC s' = rowC s ∧ iVal s' = iVal s ∧
      kVal s' = kVal s ∧ lVal s' = lVal s ∧ at0 s' = 3 ∧ gamma s' = gamma s := by
    simp [hs']
  have hatW' : ∀ r, atW s' r = atW s r := fun r ↦ by simp [hs']
  have hch' : s'.chan = s.chan := by rw [hs']; simp
  refine ⟨{
    at0_ge := by simp [hat0']
    nRows_pos := hN' ▸ hinv.nRows_pos
    nWorkers_eq := hn' ▸ hinv.nWorkers_eq
    kVal_eq := by rw [hk', hN', hk_eq]
    iVal_eq := by rw [hi', hN', hi_eq]
    lVal_pos := by rw [hl', hinv.lVal_eq]
    lVal_le := by rw [hl', hinv.lVal_eq]; omega
    at0_four_l := fun h4 ↦ absurd (hat0'.symm.trans h4) (by decide)
    gamma_eq := by rw [hγ', hN', hγ_eq]
    rowC_complete := fun j hj ↦ by
      rw [hN'] at hj
      rw [hC', hA', hB']
      exact hinv.rowC_spec j (hγ_eq ▸ hj)
    managerChan_empty := by rw [hch', hc0]
    worker_unsent := fun r _ ↦ ⟨hatW' r ▸ (hW r).1, by rw [hch']; exact (hW r).2⟩
    worker_sent := fun r hlt ↦ by rw [hl', hinv.lVal_eq] at hlt; omega
  }, ?_⟩
  unfold totalSteps p0Steps workerSteps
  have hsum0 : ∑ r : Fin n, (atW s' r).val = 0 :=
    Finset.sum_eq_zero (fun r _ ↦ by rw [hatW' r, (hW r).1]; rfl)
  rw [hat0', hat, hN', hl', hinv.lVal_eq, hk_eq, hβ, hc0, hinv.gamma_card, hk_eq, hsum0]
  simp only [Fin.val_one, show (3 : Fin 5).val = 3 from rfl, show (1 : ℕ) < 3 by omega,
    show ¬ (3 < 3) by omega, ↓reduceIte, Finset.card_empty, List.length_nil]
  omega

end InitAndManagerSteps

end

end Papers.arxiv_2110_08537
