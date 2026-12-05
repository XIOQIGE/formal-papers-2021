module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fufa Beyene, Roberto Mantaci, "Merging-Free
   Partitions and Run-Sorted Permutations", arXiv:2101.07081, https://arxiv.org/abs/2101.07081.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07081.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-!
# Run Distribution in Run-Sorted Permutations

Enumeration of run-sorted permutations of `Fin n` by number of runs (`r_{n,k}`), bounds on the
number of runs, the case split `RSP^(1)(n, k) ⊔ RSP^(2)(n, k)`, and bijections `φ` and `ψ`
proving the recurrence `r_{n,k} = k * r_{n-1,k} + (n - 2) * r_{n-2,k-1}` from Fufa Beyene and
Roberto Mantaci, *Merging-Free Partitions and Run-Sorted Permutations* (`arXiv:2101.07081v2`).

## Main declarations

* `Papers.arxiv_2101_07081.runSortedCount`: the count `r_{n,k}` of run-sorted permutations of
  `Fin n` with `k` runs, base values, and `runCount_bounds_of_isRunSorted` (`1 ≤ k ≤ ⌈n/2⌉`).
* `Papers.arxiv_2101_07081.eraseMaxPerm`, `Papers.arxiv_2101_07081.IsCaseOneRSP`, and
  `Papers.arxiv_2101_07081.IsCaseTwoRSP`: removal of the maximum entry and partition of
  `RSP(n, k)` into `RSP^(1)(n, k)` and `RSP^(2)(n, k)`.
* `Papers.arxiv_2101_07081.phiMap`, `Papers.arxiv_2101_07081.phiEquiv`,
  `Papers.arxiv_2101_07081.psiMap`, `Papers.arxiv_2101_07081.psiEquiv`, and
  `Papers.arxiv_2101_07081.runSortedCount_recurrence`: bijections `φ`, `ψ` and the recurrence
  `r_{n,k} = k * r_{n-1,k} + (n - 2) * r_{n-2,k-1}`.

## Source correspondence

* Section 3 (`MFPRSP.tex`, lines 241–300, `arXiv:2101.07081v2`): Table 1, Remark 22, Theorem 23
  (``), Example 24, Lemma 25 (``), and Proposition 26
  (``).

## Formalization notes

None.
-/

namespace Papers.arxiv_2101_07081

open Finset

public section

/-! ### Private Helpers on `Fin.succAbove`, `Finset.sort`, and Run Starts -/
private lemma val_succAbove {n : ℕ} (p : Fin (n + 1)) (j : Fin n) :
    (p.succAbove j).1 = if j.1 < p.1 then j.1 else j.1 + 1 := by
  by_cases hj : j.castSucc < p
  · rw [p.succAbove_of_castSucc_lt j hj]; simp [show j.1 < p.1 from hj]
  · rw [p.succAbove_of_le_castSucc j (le_of_not_gt hj), Fin.val_succ, eq_comm, ite_eq_right_iff]
    exact fun h => absurd (Fin.lt_def.2 h) hj
private lemma strictMono_succAbove {n : ℕ} (p : Fin (n + 1)) : StrictMono p.succAbove :=
  fun _ _ h => by
    rw [Fin.lt_def, val_succAbove, val_succAbove]; have : _ < _ := h; split_ifs <;> omega
private lemma pairwise_lt_sort_fin {n : ℕ} (S : Finset (Fin n)) :
    (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj hij
  exact lt_of_le_of_ne ((List.pairwise_iff_getElem.1 (S.pairwise_sort (· ≤ ·))) i j hi hj hij)
    fun h => Nat.ne_of_lt hij <| congrArg Fin.val <| (List.nodup_iff_injective_getElem.1
      (S.sort_nodup (· ≤ ·))) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
private lemma zero_mem_runStarts {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    (⟨0, hn⟩ : Fin n) ∈ runStarts π := (mem_runStarts_iff).2 fun h => (Nat.not_lt_zero 0 h).elim
private lemma sort_zero_runStarts {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    ((runStarts π).sort (· ≤ ·))[0]'(by
      rw [length_sort]; exact card_pos.2 ⟨_, zero_mem_runStarts hn π⟩) = ⟨0, hn⟩ := by
  have hl : 0 < ((runStarts π).sort (· ≤ ·)).length := by
    rw [length_sort]; exact card_pos.2 ⟨_, zero_mem_runStarts hn π⟩
  obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.1 ((mem_sort (· ≤ ·)).2 (zero_mem_runStarts hn π))
  rcases Nat.eq_zero_or_pos q with rfl | hqp; · exact hqe
  · have := (List.pairwise_iff_getElem.1 (pairwise_lt_sort_fin _)) 0 q hl hq hqp
    rw [hqe] at this; exact (Nat.not_lt_zero _ this).elim
private lemma apply_le_of_runStart_le {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π)
    {s r : Fin n} (hs : s ∈ runStarts π) (hsr : s ≤ r) : π s ≤ π r := by
  set S := {t ∈ runStarts π | t ≤ r}; have hSne : S.Nonempty := ⟨s, mem_filter.2 ⟨hs, hsr⟩⟩
  set t := S.max' hSne; have htS := max'_mem S hSne; refine le_trans (b := π t) ?_ ?_
  · rcases eq_or_lt_of_le (le_max' S s (mem_filter.2 ⟨hs, hsr⟩)) with heq | hlt; · rw [heq]
    · exact le_of_lt ((isRunSorted_iff.1 hπ) s hs t (mem_filter.1 htS).1 hlt)
  · rcases eq_or_lt_of_le (mem_filter.1 htS).2 with heq | hlt; · exact le_of_eq (congrArg π heq)
    · suffices ∀ d (j : Fin n), t < j → j.1 = t.1 + (d + 1) →
          (∀ k, t < k → k ≤ j → k ∉ runStarts π) → π t < π j from
        le_of_lt (this (r.1 - t.1 - 1) r hlt (by have : t.1 < r.1 := hlt; omega)
          fun k htk hkr hk => not_lt_of_ge (le_max' S k (mem_filter.2 ⟨hk, hkr⟩)) htk)
      have hp : ∀ {u : Fin n}, u ∉ runStarts π → ∃ _ : 0 < u.1,
          π ⟨u.1 - 1, by omega⟩ < π u := fun hu => by
        rw [mem_runStarts_iff] at hu; push Not at hu; exact ⟨hu.1, lt_of_le_of_ne hu.2
          fun h => (Nat.sub_lt hu.1 Nat.one_pos).ne (congrArg Fin.val (π.injective h))⟩
      intro d; induction d with
      | zero => intro j hij _ hno; obtain ⟨_, hlt⟩ := hp (hno j hij le_rfl)
                exact (Fin.ext (by dsimp; omega) : t = ⟨j.1 - 1, by omega⟩) ▸ hlt
      | succ d ih =>
        intro j hij _ hno; let j' : Fin n := ⟨t.1 + (d + 1), by omega⟩
        have h1 := ih j' (Fin.lt_def.2 (by dsimp [j']; omega)) rfl fun k hik hkj =>
          hno k hik (le_trans hkj (le_of_lt (Fin.lt_def.2 (by dsimp [j']; omega))))
        obtain ⟨_, h2⟩ := hp (hno j hij le_rfl)
        exact lt_trans h1 ((Fin.ext (by dsimp [j']; omega) : j' = ⟨j.1 - 1, by omega⟩) ▸ h2)

/-! ### Section 1: Run Distribution Counts and Bounds -/
/-- The number `r_{n,k}` of run-sorted permutations of `Fin n` having `k` runs. -/
def runSortedCount (n k : ℕ) : ℕ :=
  Fintype.card {π : Equiv.Perm (Fin n) // IsRunSorted π ∧ runCount π = k}
lemma runSortedCount_def (n k : ℕ) : runSortedCount n k = Fintype.card
    {π : Equiv.Perm (Fin n) // IsRunSorted π ∧ runCount π = k} := by rw [runSortedCount]
/-- Base value `r_{0,0} = 1`. -/
theorem runSortedCount_zero_zero : runSortedCount 0 0 = 1 := by
  rw [runSortedCount_def, Fintype.card_eq_one_iff]
  exact ⟨⟨1, isRunSorted_iff.2 fun i => i.elim0, by
    rw [runCount_def, card_eq_zero]; exact eq_empty_of_isEmpty _⟩, fun _ => Subsingleton.elim _ _⟩
/-- Base value `r_{0,k} = 0` for `0 < k`. -/
theorem runSortedCount_zero_of_pos {k : ℕ} (hk : 0 < k) : runSortedCount 0 k = 0 := by
  rw [runSortedCount_def, Fintype.card_eq_zero_iff]; refine ⟨fun ⟨π, _, hcnt⟩ => ?_⟩
  have : runCount π = 0 := by rw [runCount_def, card_eq_zero]; exact eq_empty_of_isEmpty _
  omega
/-- For `1 ≤ n`, every permutation has at least one run, so `r_{n,0} = 0`. -/
theorem runSortedCount_eq_zero_of_runCount_zero {n : ℕ} (hn : 1 ≤ n) :
    runSortedCount n 0 = 0 := by
  rw [runSortedCount_def, Fintype.card_eq_zero_iff]; refine ⟨fun ⟨π, _, hcnt⟩ => ?_⟩
  have := card_pos.2 ⟨_, zero_mem_runStarts hn π⟩; rw [← runCount_def] at this; omega
/-- Base value `r_{1,0} = 0`. -/
theorem runSortedCount_one_zero : runSortedCount 1 0 = 0 :=
  runSortedCount_eq_zero_of_runCount_zero le_rfl
/-- Base value `r_{1,1} = 1`. -/
theorem runSortedCount_one_one : runSortedCount 1 1 = 1 := by
  rw [runSortedCount_def, Fintype.card_eq_one_iff]
  refine ⟨⟨1, isRunSorted_iff.2 fun i _ j _ h => (ne_of_lt h (Subsingleton.elim i j)).elim, by
    have hs : runStarts (1 : Equiv.Perm (Fin 1)) = {0} := by
      ext i; fin_cases i; simp [mem_runStarts_iff]
    rw [runCount_def, hs, card_singleton]⟩, fun _ => Subsingleton.elim _ _⟩
/-- In a run-sorted permutation, `s₁ < s₂` in `runStarts π` implies `s₁ + 2 ≤ s₂`. -/
theorem two_le_run_length_of_lt_next_runStart {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsRunSorted π) {s₁ s₂ : Fin n} (hs₁ : s₁ ∈ runStarts π) (hs₂ : s₂ ∈ runStarts π)
    (hlt : s₁ < s₂) : s₁.1 + 2 ≤ s₂.1 := by
  have hdrop := (mem_runStarts_iff.1 hs₂) (lt_of_le_of_lt (Nat.zero_le s₁.1) hlt)
  have hinc := (isRunSorted_iff.1 hπ) s₁ hs₁ s₂ hs₂ hlt; have hne : s₁.1 ≠ s₂.1 - 1 :=
    fun h => lt_asymm hinc ((Fin.ext h : s₁ = ⟨s₂.1 - 1, by omega⟩) ▸ hdrop)
  have : s₁.1 < s₂.1 := hlt; omega
/-- For `1 ≤ n`, a run-sorted permutation of `Fin n` has `1 ≤ runCount π ≤ (n + 1) / 2`. -/
theorem runCount_bounds_of_isRunSorted {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin n)}
    (hπ : IsRunSorted π) : 1 ≤ runCount π ∧ runCount π ≤ (n + 1) / 2 := by
  have hpos : 1 ≤ runCount π := by
    rw [runCount_def]; exact card_pos.2 ⟨_, zero_mem_runStarts hn π⟩
  refine ⟨hpos, ?_⟩; set L := (runStarts π).sort (· ≤ ·)
  have hLlen : L.length = runCount π := by rw [length_sort, runCount_def]
  have hstep : ∀ (j : ℕ) (hj : j < L.length), 2 * j ≤ L[j].1 := fun j => by
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj1; have hj : j < L.length := Nat.lt_of_succ_lt hj1
      have hgap := two_le_run_length_of_lt_next_runStart hπ ((mem_sort (· ≤ ·)).1
        (List.getElem_mem hj)) ((mem_sort (· ≤ ·)).1 (List.getElem_mem hj1))
        ((List.pairwise_iff_getElem.1 (pairwise_lt_sort_fin _)) j _ hj hj1 (Nat.lt_succ_self j))
      have := ih hj; omega
  have := hstep (runCount π - 1) (by rw [hLlen]; exact Nat.sub_lt hpos Nat.one_pos)
  have := L[runCount π - 1].2; omega
/-- For `1 ≤ n` and `(n + 1) / 2 < k`, `runSortedCount n k = 0`. -/
theorem runSortedCount_eq_zero_of_gt_half {n k : ℕ} (hn : 1 ≤ n) (hk : (n + 1) / 2 < k) :
    runSortedCount n k = 0 := by
  rw [runSortedCount_def, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨π, hπ, _⟩ => by have := (runCount_bounds_of_isRunSorted hn hπ).2; omega⟩

/-! ### Section 2: Removal of Maximum and Case Split `RSP^(1)` / `RSP^(2)` -/
private def succAboveInv {n : ℕ} (p i : Fin (n + 1)) (hn : 0 < n) : Fin n :=
  if _ : i.1 < p.1 then ⟨i.1, by omega⟩ else ⟨i.1 - 1, by have := i.2; omega⟩
/-- Remove `Fin.last n` from the one-line word of `π` to obtain a permutation of `Fin n`. -/
def eraseMaxPerm {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) where
  toFun j := (π ((π.symm (Fin.last n)).succAbove j)).castPred fun h =>
    Fin.succAbove_ne _ j (π.injective (h.trans (π.apply_symm_apply (Fin.last n)).symm))
  invFun y := succAboveInv (π.symm (Fin.last n)) (π.symm y.castSucc) y.pos
  left_inv j := by
    dsimp only; have hne : π ((π.symm (Fin.last n)).succAbove j) ≠ Fin.last n := fun h =>
      Fin.succAbove_ne _ j (π.injective (h.trans (π.apply_symm_apply (Fin.last n)).symm))
    rw [show π.symm ((π ((π.symm (Fin.last n)).succAbove j)).castPred hne).castSucc =
      (π.symm (Fin.last n)).succAbove j by rw [Fin.castSucc_castPred, π.symm_apply_apply]]
    ext; simp only [succAboveInv, val_succAbove]; split_ifs <;> first | rfl | (dsimp at *; omega)
  right_inv y := by
    dsimp only; ext; have hne : π.symm y.castSucc ≠ π.symm (Fin.last n) :=
      fun h => Fin.castSucc_ne_last y (π.symm.injective h)
    have hsa : (π.symm (Fin.last n)).succAbove (succAboveInv (π.symm (Fin.last n))
        (π.symm y.castSucc) y.pos) = π.symm y.castSucc := by
      ext; have := Fin.val_ne_of_ne hne; simp only [val_succAbove, succAboveInv]
      split_ifs <;> first | rfl | (dsimp at *; omega)
    change (π ((π.symm (Fin.last n)).succAbove (succAboveInv (π.symm (Fin.last n))
      (π.symm y.castSucc) y.pos))).1 = y.1; rw [hsa, π.apply_symm_apply]; rfl
lemma eraseMaxPerm_def {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    (eraseMaxPerm π j).castSucc = π ((π.symm (Fin.last n)).succAbove j) := Fin.ext rfl
@[simp] lemma castSucc_eraseMaxPerm_apply {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    (eraseMaxPerm π j).castSucc = π ((π.symm (Fin.last n)).succAbove j) := eraseMaxPerm_def π j
lemma eraseMaxPerm_apply_val {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    (eraseMaxPerm π j : ℕ) = (π ((π.symm (Fin.last n)).succAbove j) : ℕ) :=
  congrArg Fin.val (castSucc_eraseMaxPerm_apply π j)
lemma eraseMaxPerm_lt_iff {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) (j₁ j₂ : Fin n) :
    eraseMaxPerm π j₁ < eraseMaxPerm π j₂ ↔
      π ((π.symm (Fin.last n)).succAbove j₁) < π ((π.symm (Fin.last n)).succAbove j₂) := by
  rw [← Fin.castSucc_lt_castSucc_iff, castSucc_eraseMaxPerm_apply, castSucc_eraseMaxPerm_apply]
private lemma symm_last_pos_of_isRunSorted {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin (n + 1))}
    (hπ : IsRunSorted π) : 0 < (π.symm (Fin.last n)).1 := Nat.pos_of_ne_zero fun hp0 => by
  have h0val : π 0 = Fin.last n := by rw [← (Fin.ext hp0 : π.symm (Fin.last n) = 0)]; simp
  have h1 : (⟨1, by omega⟩ : Fin (n + 1)) ∈ runStarts π := (mem_runStarts_iff).2 fun _ => by
    have hne : π ⟨1, by omega⟩ ≠ Fin.last n := fun h => by
      have := congrArg Fin.val (π.injective (h.trans h0val.symm)); dsimp at this; omega
    exact (lt_of_le_of_ne (Fin.le_last _) hne).trans_eq h0val.symm
  have hlt := (isRunSorted_iff.1 hπ) 0 (zero_mem_runStarts (by omega) π) ⟨1, by omega⟩ h1
    (Fin.lt_def.2 (by dsimp; omega))
  rw [h0val] at hlt; exact not_lt_of_ge (Fin.le_last _) hlt
private lemma symm_last_notMem_runStarts {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin (n + 1))}
    (hπ : IsRunSorted π) : π.symm (Fin.last n) ∉ runStarts π := by
  rw [mem_runStarts_iff]; push Not
  exact ⟨symm_last_pos_of_isRunSorted hn hπ, by rw [π.apply_symm_apply]; exact Fin.le_last _⟩
private lemma succAbove_mem_runStarts_iff_of_ne {n : ℕ} (hn : 1 ≤ n)
    {π : Equiv.Perm (Fin (n + 1))} (hπ : IsRunSorted π) {j : Fin n}
    (hj : j.1 ≠ (π.symm (Fin.last n)).1) :
    j ∈ runStarts (eraseMaxPerm π) ↔ (π.symm (Fin.last n)).succAbove j ∈ runStarts π := by
  set p := π.symm (Fin.last n); have hp0 := symm_last_pos_of_isRunSorted hn hπ
  rw [mem_runStarts_iff, mem_runStarts_iff]; rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · obtain rfl : j = ⟨0, hn⟩ := Fin.ext hj0
    rw [p.succAbove_of_castSucc_lt _ (by exact hp0 : (⟨0, hn⟩ : Fin n).castSucc < p)]
    exact ⟨fun _ h => (Nat.not_lt_zero 0 h).elim, fun _ h => (Nat.not_lt_zero 0 h).elim⟩
  · have hpos_sa : 0 < (p.succAbove j).1 := by rw [val_succAbove]; split_ifs <;> omega
    have hprev : (⟨(p.succAbove j).1 - 1, by omega⟩ : Fin (n + 1)) =
        p.succAbove ⟨j.1 - 1, by omega⟩ := by ext; simp only [val_succAbove]; split_ifs <;> omega
    refine ⟨fun h _ => ?_, fun h _ => ?_⟩
    · have hlt := gt_iff_lt.1 (h hjpos); rw [eraseMaxPerm_lt_iff] at hlt; exact hprev ▸ hlt
    · have hlt := gt_iff_lt.1 (h hpos_sa); rwa [gt_iff_lt, eraseMaxPerm_lt_iff, ← hprev]
private lemma succAbove_mem_runStarts_of_eq {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} {j : Fin n}
    (hj : j.1 = (π.symm (Fin.last n)).1) : (π.symm (Fin.last n)).succAbove j ∈ runStarts π := by
  set p := π.symm (Fin.last n)
  rw [p.succAbove_of_le_castSucc j (Fin.le_def.2 (le_of_eq hj.symm)), mem_runStarts_iff]
  intro _; rw [(Fin.ext (by dsimp; omega) : (⟨j.succ.1 - 1, by omega⟩ : Fin (n + 1)) = p),
    π.apply_symm_apply]; exact lt_of_le_of_ne (Fin.le_last _) fun h => by
    have := congrArg Fin.val (π.injective (h.trans (π.apply_symm_apply (Fin.last n)).symm))
    dsimp at this; omega
private lemma j0_mem_runStarts_eraseMax_iff {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (hp0 : 0 < (π.symm (Fin.last n)).1) (hp_lt : (π.symm (Fin.last n)).1 < n) :
    (⟨(π.symm (Fin.last n)).1, hp_lt⟩ : Fin n) ∈ runStarts (eraseMaxPerm π) ↔
      π ⟨(π.symm (Fin.last n)).1 + 1, by omega⟩ <
        π ⟨(π.symm (Fin.last n)).1 - 1, by omega⟩ := by
  set p := π.symm (Fin.last n); let j₀ : Fin n := ⟨p.1, hp_lt⟩
  have ha : p.succAbove j₀ = ⟨p.1 + 1, by omega⟩ := by ext; rw [val_succAbove]; simp [j₀]
  have hb : p.succAbove ⟨j₀.1 - 1, by omega⟩ = ⟨p.1 - 1, by omega⟩ := by
    ext; rw [val_succAbove]; simp only [j₀, Nat.sub_lt hp0 Nat.one_pos, ↓reduceIte]
  rw [mem_runStarts_iff]; refine ⟨fun h => ?_, fun h _ => ?_⟩
  · have hlt := gt_iff_lt.1 (h hp0); rwa [eraseMaxPerm_lt_iff, ha, hb] at hlt
  · rw [gt_iff_lt, eraseMaxPerm_lt_iff, ha, hb]; exact h
private lemma runStarts_eraseMax_subset {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin (n + 1))}
    (hπ : IsRunSorted π) :
    (runStarts (eraseMaxPerm π)).image (π.symm (Fin.last n)).succAbove ⊆ runStarts π := by
  intro x hx; rcases mem_image.1 hx with ⟨j, hj, rfl⟩
  by_cases heq : j.1 = (π.symm (Fin.last n)).1
  · exact succAbove_mem_runStarts_of_eq heq
  · exact (succAbove_mem_runStarts_iff_of_ne hn hπ heq).1 hj
private lemma runStarts_eraseMax_image_eq {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin (n + 1))}
    (hπ : IsRunSorted π) (hcond : ∀ hlt : (π.symm (Fin.last n)).1 < n,
      (⟨(π.symm (Fin.last n)).1, hlt⟩ : Fin n) ∈ runStarts (eraseMaxPerm π)) :
    (runStarts (eraseMaxPerm π)).image (π.symm (Fin.last n)).succAbove = runStarts π := by
  set p := π.symm (Fin.last n); refine Subset.antisymm (runStarts_eraseMax_subset hn hπ) ?_
  intro x hx; have hxp : x ≠ p := fun h => symm_last_notMem_runStarts hn hπ (by subst h; exact hx)
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxp; by_cases hj : j.1 = p.1
  · have hlt : p.1 < n := by have := j.2; omega
    exact mem_image.2 ⟨⟨p.1, hlt⟩, hcond hlt, by congr 1; exact Fin.ext hj.symm⟩
  · exact mem_image.2 ⟨j, (succAbove_mem_runStarts_iff_of_ne hn hπ hj).2 hx, rfl⟩
/-- Erasing the maximum entry of a run-sorted permutation preserves run-sortedness. -/
theorem eraseMaxPerm_isRunSorted {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} (hπ : IsRunSorted π) :
    IsRunSorted (eraseMaxPerm π) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · exact isRunSorted_iff.2 fun i => i.elim0
  · rw [isRunSorted_iff]; intro i hi j hj hij; rw [eraseMaxPerm_lt_iff]
    have hm : ∀ u ∈ runStarts (eraseMaxPerm π), (π.symm (Fin.last n)).succAbove u ∈
        runStarts π := fun u hu => runStarts_eraseMax_subset hn hπ (mem_image_of_mem _ hu)
    exact (isRunSorted_iff.1 hπ) _ (hm i hi) _ (hm j hj) (strictMono_succAbove _ hij)
/-- Erasing `Fin.last n` preserves `runCount` or decreases it by `1`. -/
theorem runCount_eraseMaxPerm_cases {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (hπ : IsRunSorted π) :
    runCount (eraseMaxPerm π) = runCount π ∨ runCount π = runCount (eraseMaxPerm π) + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · right; have hs : runStarts π = {0} := by ext i; fin_cases i; simp [mem_runStarts_iff]
    rw [runCount_def, hs, card_singleton, show runCount (eraseMaxPerm π) = 0 from
      by rw [runCount_def, card_eq_zero]; exact eq_empty_of_isEmpty _]
  · set p := π.symm (Fin.last n)
    by_cases hfull : ∀ hlt : p.1 < n, (⟨p.1, hlt⟩ : Fin n) ∈ runStarts (eraseMaxPerm π)
    · left; rw [runCount_def, runCount_def, ← runStarts_eraseMax_image_eq hn hπ hfull,
        card_image_of_injective _ Fin.succAbove_right_injective]
    · right; push Not at hfull; obtain ⟨hp_lt, hj₀_not⟩ := hfull; let j₀ : Fin n := ⟨p.1, hp_lt⟩
      have himg : insert (p.succAbove j₀) ((runStarts (eraseMaxPerm π)).image p.succAbove) =
          runStarts π := by
        ext x; simp only [mem_insert, mem_image]; refine ⟨?_, fun hx => ?_⟩
        · rintro (rfl | ⟨j, hj, rfl⟩); · exact succAbove_mem_runStarts_of_eq rfl
          · exact runStarts_eraseMax_subset hn hπ (mem_image_of_mem _ hj)
        · have hxp : x ≠ p := fun h => symm_last_notMem_runStarts hn hπ (by subst h; exact hx)
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hxp; by_cases hj : j.1 = p.1
          · exact Or.inl (by congr 1; exact Fin.ext hj)
          · exact Or.inr ⟨j, (succAbove_mem_runStarts_iff_of_ne hn hπ hj).2 hx, rfl⟩
      have hnot_in : p.succAbove j₀ ∉ (runStarts (eraseMaxPerm π)).image p.succAbove := by
        rintro h; obtain ⟨j, hj, hjeq⟩ := mem_image.1 h
        rw [Fin.succAbove_right_injective hjeq] at hj; exact hj₀_not hj
      rw [runCount_def, runCount_def, ← himg, card_insert_of_notMem hnot_in,
        card_image_of_injective _ Fin.succAbove_right_injective]
/-- Subset `RSP^(1)` of run-sorted permutations preserving `runCount` on erasing the maximum. -/
def IsCaseOneRSP {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : Prop :=
  IsRunSorted π ∧ runCount (eraseMaxPerm π) = runCount π
/-- Subset `RSP^(2)` of run-sorted permutations where erasing `Fin.last n` drops `runCount`
by `1`. -/
def IsCaseTwoRSP {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : Prop :=
  IsRunSorted π ∧ runCount (eraseMaxPerm π) + 1 = runCount π
@[simp] lemma isCaseOneRSP_iff {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} :
    IsCaseOneRSP π ↔ IsRunSorted π ∧ runCount (eraseMaxPerm π) = runCount π := by rw [IsCaseOneRSP]
@[simp] lemma isCaseTwoRSP_iff {n : ℕ} {π : Equiv.Perm (Fin (n + 1))} :
    IsCaseTwoRSP π ↔ IsRunSorted π ∧ runCount (eraseMaxPerm π) + 1 = runCount π := by
  rw [IsCaseTwoRSP]
instance instDecidableIsCaseOneRSP {n : ℕ} : DecidablePred (@IsCaseOneRSP n) :=
  fun _ => decidable_of_iff' _ isCaseOneRSP_iff
instance instDecidableIsCaseTwoRSP {n : ℕ} : DecidablePred (@IsCaseTwoRSP n) :=
  fun _ => decidable_of_iff' _ isCaseTwoRSP_iff
/-- Every run-sorted permutation lies in `RSP^(1)` or `RSP^(2)`. -/
theorem isCaseOneRSP_or_isCaseTwoRSP {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (hπ : IsRunSorted π) : IsCaseOneRSP π ∨ IsCaseTwoRSP π :=
  (runCount_eraseMaxPerm_cases hπ).imp (fun h => ⟨hπ, h⟩) fun h => ⟨hπ, h.symm⟩
/-- `RSP^(1)` and `RSP^(2)` are disjoint. -/
theorem not_isCaseOneRSP_and_isCaseTwoRSP {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) :
    ¬ (IsCaseOneRSP π ∧ IsCaseTwoRSP π) := by rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩; omega
/-- For `1 ≤ n` and `IsRunSorted π`, `π ∈ RSP^(2)` iff `Fin.last n` lies at an interior
position `0 < p < n` with `π (p - 1) < π (p + 1)`. -/
theorem isCaseTwoRSP_iff_interior {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin (n + 1))}
    (hπ : IsRunSorted π) : IsCaseTwoRSP π ↔ let p := π.symm (Fin.last n)
      ∃ (hp0 : 0 < p.1) (hpn : p.1 < n), π ⟨p.1 - 1, by omega⟩ < π ⟨p.1 + 1, by omega⟩ := by
  set p := π.symm (Fin.last n); have hp0 := symm_last_pos_of_isRunSorted hn hπ
  rw [isCaseTwoRSP_iff]; constructor
  · rintro ⟨_, hcnt⟩; by_contra hnot
    have hfull : ∀ hlt : p.1 < n, (⟨p.1, hlt⟩ : Fin n) ∈ runStarts (eraseMaxPerm π) :=
      fun hlt => by
        rw [j0_mem_runStarts_eraseMax_iff hp0 hlt]
        refine lt_of_le_of_ne (not_lt.1 fun h => hnot ⟨hp0, hlt, h⟩) fun h => by
          have := congrArg Fin.val (π.injective h.symm); dsimp at this; omega
    have : runCount (eraseMaxPerm π) = runCount π := by
      rw [runCount_def, runCount_def, ← runStarts_eraseMax_image_eq hn hπ hfull,
        card_image_of_injective _ Fin.succAbove_right_injective]
    omega
  · rintro ⟨_, hp_lt, hinc⟩; refine ⟨hπ, ?_⟩
    have hj₀_not : (⟨p.1, hp_lt⟩ : Fin n) ∉ runStarts (eraseMaxPerm π) := by
      rw [j0_mem_runStarts_eraseMax_iff hp0 hp_lt]; exact lt_asymm hinc
    rcases runCount_eraseMaxPerm_cases hπ with h1 | h2
    · exfalso; have himg : (runStarts (eraseMaxPerm π)).image p.succAbove = runStarts π :=
        eq_of_subset_of_card_le (runStarts_eraseMax_subset hn hπ) (by
          rw [card_image_of_injective _ Fin.succAbove_right_injective,
            ← runCount_def, ← runCount_def, h1])
      obtain ⟨j, hj, hjeq⟩ := mem_image.1 (himg ▸ (succAbove_mem_runStarts_of_eq rfl :
        p.succAbove ⟨p.1, hp_lt⟩ ∈ runStarts π))
      rw [Fin.succAbove_right_injective hjeq] at hj; exact hj₀_not hj
    · exact h2.symm
/-- The run-sorted permutation `12435` of `Fin 5` (`[0, 1, 3, 2, 4]`). -/
def examplePerm12435 : Equiv.Perm (Fin 5) :=
  ⟨fun i => ([0, 1, 3, 2, 4] : List (Fin 5))[i.1]'(by simp [i.2]),
   fun i => ([0, 1, 3, 2, 4] : List (Fin 5))[i.1]'(by simp [i.2]), by decide, by decide⟩
/-- `examplePerm12435` lies in `RSP^(1)(5, 2)`. -/
theorem examplePerm12435_isCaseOneRSP :
    IsCaseOneRSP examplePerm12435 ∧ runCount examplePerm12435 = 2 := by
  have h1 : ∀ i : Fin 5,
      examplePerm12435 i = ([0, 1, 3, 2, 4] : List (Fin 5))[i.1]'(by simp [i.2]) := fun _ => rfl
  have h3 : ∀ j : Fin 4, (eraseMaxPerm examplePerm12435 j).1 =
      ([0, 1, 3, 2] : List ℕ)[j.1]'(by simp [j.2]) := fun j => by
    rw [eraseMaxPerm_apply_val, show examplePerm12435.symm (Fin.last 4) = 4 from rfl]
    fin_cases j <;> decide
  have h4 : runStarts (eraseMaxPerm examplePerm12435) = {0, 3} := by
    ext j; rw [mem_runStarts_iff]; fin_cases j <;> simp [Fin.lt_def, h3]
  simp only [isCaseOneRSP_iff, isRunSorted_iff, runCount_def, h4, runStarts_def, h1]; decide
/-- The run-sorted permutation `15234` of `Fin 5` (`[0, 4, 1, 2, 3]`). -/
def examplePerm15234 : Equiv.Perm (Fin 5) :=
  ⟨fun i => ([0, 4, 1, 2, 3] : List (Fin 5))[i.1]'(by simp [i.2]),
   fun i => ([0, 2, 3, 4, 1] : List (Fin 5))[i.1]'(by simp [i.2]), by decide, by decide⟩
/-- `examplePerm15234` lies in `RSP^(2)(5, 2)`. -/
theorem examplePerm15234_isCaseTwoRSP :
    IsCaseTwoRSP examplePerm15234 ∧ runCount examplePerm15234 = 2 := by
  have h1 : ∀ i : Fin 5,
      examplePerm15234 i = ([0, 4, 1, 2, 3] : List (Fin 5))[i.1]'(by simp [i.2]) := fun _ => rfl
  have h3 : ∀ j : Fin 4, (eraseMaxPerm examplePerm15234 j).1 =
      ([0, 1, 2, 3] : List ℕ)[j.1]'(by simp [j.2]) := fun j => by
    rw [eraseMaxPerm_apply_val, show examplePerm15234.symm (Fin.last 4) = 1 from rfl]
    fin_cases j <;> decide
  have h4 : runStarts (eraseMaxPerm examplePerm15234) = {0} := by
    ext j; rw [mem_runStarts_iff]; fin_cases j <;> simp [Fin.lt_def, h3]
  simp only [isCaseTwoRSP_iff, isRunSorted_iff, runCount_def, h4, runStarts_def, h1]; decide

/-! ### Section 3: Bijection `φ` between `[k] × RSP(n - 1, k)` and `RSP^(1)(n, k)` -/
/-- Insert `Fin.last n` at position `p : Fin (n + 1)` into `σ : Equiv.Perm (Fin n)`. -/
def insertMaxAtPos {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) where
  toFun := p.insertNth (Fin.last n) fun j => (σ j).castSucc
  invFun y := if hy : y = Fin.last n then p else p.succAbove (σ.symm (y.castPred hy))
  left_inv x := by rcases Fin.eq_self_or_eq_succAbove p x with rfl | ⟨j, rfl⟩ <;>
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.castSucc_ne_last]
  right_inv y := by by_cases hy : y = Fin.last n <;>
    simp [hy, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
lemma insertMaxAtPos_def {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    (insertMaxAtPos p σ : Fin (n + 1) → Fin (n + 1)) =
      p.insertNth (Fin.last n) fun j => (σ j).castSucc := by rw [insertMaxAtPos]; rfl
@[simp] lemma insertMaxAtPos_apply_same {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    insertMaxAtPos p σ p = Fin.last n := by rw [insertMaxAtPos_def, Fin.insertNth_apply_same]
@[simp] lemma insertMaxAtPos_apply_succAbove {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n))
    (j : Fin n) : insertMaxAtPos p σ (p.succAbove j) = (σ j).castSucc := by
  rw [insertMaxAtPos_def, Fin.insertNth_apply_succAbove]
@[simp] lemma insertMaxAtPos_symm_last {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    (insertMaxAtPos p σ).symm (Fin.last n) = p := by
  rw [Equiv.symm_apply_eq, insertMaxAtPos_apply_same]
@[simp] lemma eraseMaxPerm_insertMaxAtPos {n : ℕ} (p : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) :
    eraseMaxPerm (insertMaxAtPos p σ) = σ := Equiv.ext fun j => Fin.castSucc_injective _ <| by
  rw [castSucc_eraseMaxPerm_apply, insertMaxAtPos_symm_last, insertMaxAtPos_apply_succAbove]
@[simp] lemma insertMaxAtPos_eraseMaxPerm {n : ℕ} (σ' : Equiv.Perm (Fin (n + 1))) :
    insertMaxAtPos (σ'.symm (Fin.last n)) (eraseMaxPerm σ') = σ' := by
  ext x; rcases Fin.eq_self_or_eq_succAbove (σ'.symm (Fin.last n)) x with rfl | ⟨j, rfl⟩ <;>
    simp [insertMaxAtPos_apply_same, Equiv.apply_symm_apply, insertMaxAtPos_apply_succAbove]
/-- Insertion index placing `Fin.last (m + 1)` at the end of the `i`-th run of `σ`. -/
def phiPos {m k : ℕ} (i : Fin k)
    (σ : {σ : Equiv.Perm (Fin (m + 1)) // IsRunSorted σ ∧ runCount σ = k}) : Fin (m + 2) :=
  if h : i.1 + 1 < k then ((runStarts σ.1).sort (· ≤ ·))[i.1 + 1]'(by
    rw [length_sort, ← runCount_def, σ.2.2]; exact h) |>.castSucc else Fin.last (m + 1)
lemma phiPos_def {m k : ℕ} (i : Fin k)
    (σ : {σ : Equiv.Perm (Fin (m + 1)) // IsRunSorted σ ∧ runCount σ = k}) :
    phiPos i σ = if h : i.1 + 1 < k then ((runStarts σ.1).sort (· ≤ ·))[i.1 + 1]'(by
      rw [length_sort, ← runCount_def, σ.2.2]; exact h) |>.castSucc else Fin.last (m + 1) := by
  rw [phiPos]
/-- `Fin.last (m + 1)` is placed at `Fin.last (m + 1)` iff `i.1 + 1 = k`. -/
theorem phiPos_eq_last_iff {m k : ℕ} (i : Fin k)
    (σ : {σ : Equiv.Perm (Fin (m + 1)) // IsRunSorted σ ∧ runCount σ = k}) :
    phiPos i σ = Fin.last (m + 1) ↔ i.1 + 1 = k := by
  rw [phiPos_def]; split_ifs with h <;> [exact ⟨fun hne => (Fin.castSucc_ne_last _ hne).elim,
    fun _ => by omega⟩; exact ⟨fun _ => by omega, fun _ => rfl⟩]
/-- Map `φ(i, σ)` inserting `Fin.last (m + 1)` at the end of the `i`-th run of `σ`. -/
def phiMap {m k : ℕ} (i : Fin k)
    (σ : {σ : Equiv.Perm (Fin (m + 1)) // IsRunSorted σ ∧ runCount σ = k}) :
    Equiv.Perm (Fin (m + 2)) := insertMaxAtPos (phiPos i σ) σ.1
lemma phiMap_def {m k : ℕ} (i : Fin k)
    (σ : {σ : Equiv.Perm (Fin (m + 1)) // IsRunSorted σ ∧ runCount σ = k}) :
    phiMap i σ = insertMaxAtPos (phiPos i σ) σ.1 := by rw [phiMap]
@[simp] lemma phiMap_symm_last {m k : ℕ} (i : Fin k)
    (σ : {σ : Equiv.Perm (Fin (m + 1)) // IsRunSorted σ ∧ runCount σ = k}) :
    (phiMap i σ).symm (Fin.last (m + 1)) = phiPos i σ := by
  rw [phiMap_def, insertMaxAtPos_symm_last]
/-- `(phiMap i σ).symm (Fin.last (m + 1)) = Fin.last (m + 1)` if and only if `i.1 + 1 = k`. -/
theorem phiMap_symm_last_eq_last_iff {m k : ℕ} (i : Fin k)
    (σ : {σ : Equiv.Perm (Fin (m + 1)) // IsRunSorted σ ∧ runCount σ = k}) :
    (phiMap i σ).symm (Fin.last (m + 1)) = Fin.last (m + 1) ↔ i.1 + 1 = k := by
  rw [phiMap_symm_last, phiPos_eq_last_iff]
/-- `Fin.last (m + 1)` appears at the last position of `phiMap i σ` iff `i.1 + 1 = k`. -/
theorem phiMap_last_eq_last_iff {m k : ℕ} (i : Fin k)
    (σ : {σ : Equiv.Perm (Fin (m + 1)) // IsRunSorted σ ∧ runCount σ = k}) :
    phiMap i σ (Fin.last (m + 1)) = Fin.last (m + 1) ↔ i.1 + 1 = k := by
  rw [← Equiv.eq_symm_apply, eq_comm, phiMap_symm_last_eq_last_iff]
@[simp] lemma eraseMaxPerm_phiMap {m k : ℕ} (i : Fin k)
    (σ : {σ : Equiv.Perm (Fin (m + 1)) // IsRunSorted σ ∧ runCount σ = k}) :
    eraseMaxPerm (phiMap i σ) = σ.1 := by rw [phiMap_def, eraseMaxPerm_insertMaxAtPos]
/-- `phiMap i σ` belongs to `RSP^(1)(m + 2, k)`. -/
theorem phiMap_isCaseOneRSP {m k : ℕ} (i : Fin k)
    (σ : {σ : Equiv.Perm (Fin (m + 1)) // IsRunSorted σ ∧ runCount σ = k}) :
    IsCaseOneRSP (phiMap i σ) ∧ runCount (phiMap i σ) = k := by
  set p := phiPos i σ
  have hp : p = Fin.last (m + 1) ∨ ∃ s ∈ runStarts σ.1, 0 < s.1 ∧ p = s.castSucc := by
    dsimp only [p]; rw [phiPos_def]; split_ifs with h
    · right; set L := (runStarts σ.1).sort (· ≤ ·)
      have hlen : i.1 + 1 < L.length := by rw [length_sort, ← runCount_def, σ.2.2]; exact h
      have h0lt := (List.pairwise_iff_getElem.1 (pairwise_lt_sort_fin (runStarts σ.1)))
        0 (i.1 + 1) (Nat.zero_lt_of_lt hlen) hlen (Nat.succ_pos i.1)
      rw [sort_zero_runStarts (Nat.succ_pos m) σ.1] at h0lt
      exact ⟨L[i.1 + 1], (mem_sort (· ≤ ·)).1 (List.getElem_mem hlen), h0lt, rfl⟩
    · exact Or.inl rfl
  have hp_pos : 0 < p.1 := by rcases hp with h | ⟨_, _, h, heq⟩; exacts [h ▸ m.succ_pos, heq ▸ h]
  have hprev_sa : ∀ j : Fin (m + 1), 0 < j.1 → j.castSucc ≠ p → (⟨(p.succAbove j).1 - 1,
      by omega⟩ : Fin (m + 2)) = p.succAbove ⟨j.1 - 1, by omega⟩ := fun j _ hne => by
    ext; have := Fin.val_ne_of_ne hne; have := j.2; have := p.2
    simp only [val_succAbove, Fin.val_castSucc] at *; split_ifs <;> omega
  have hprev_p : ∀ j : Fin (m + 1), j.castSucc = p →
      (⟨(p.succAbove j).1 - 1, by omega⟩ : Fin (m + 2)) = p := fun j hj => by
    ext; have := congrArg Fin.val hj; have := j.2
    simp only [val_succAbove, Fin.val_castSucc] at *; split_ifs <;> omega
  have hrs : ∀ x, x ∈ runStarts (insertMaxAtPos p σ.1) ↔
      ∃ j ∈ runStarts σ.1, x = p.succAbove j := fun x => by
    rcases Fin.eq_self_or_eq_succAbove p x with rfl | ⟨j, rfl⟩
    · refine ⟨fun hx => ?_, fun ⟨j, _, hj⟩ => (Fin.succAbove_ne p j hj.symm).elim⟩
      have hlt := gt_iff_lt.1 ((mem_runStarts_iff.1 hx) hp_pos)
      rw [insertMaxAtPos_apply_same] at hlt; exact (not_lt_of_ge (Fin.le_last _) hlt).elim
    · rw [mem_runStarts_iff]; refine ⟨fun hx => ⟨j, ?_, rfl⟩, fun ⟨j', hj', heq⟩ hpx => ?_⟩
      · by_cases hjeq : j.castSucc = p
        · rcases hp with hl | ⟨s, hs, _, hs_eq⟩
          · exact (Fin.castSucc_ne_last j (hjeq.trans hl)).elim
          · exact (Fin.castSucc_injective _ (hjeq.trans hs_eq)) ▸ hs
        · rw [mem_runStarts_iff]; intro hj0
          have hd := gt_iff_lt.1 (hx (by rw [val_succAbove]; split_ifs <;> omega))
          rwa [insertMaxAtPos_apply_succAbove, hprev_sa j hj0 hjeq,
            insertMaxAtPos_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at hd
      · obtain rfl := Fin.succAbove_right_injective heq
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
        · obtain rfl : j = 0 := Fin.ext hj0
          rw [p.succAbove_of_castSucc_lt 0 (Fin.lt_def.2 hp_pos)] at hpx
          exact (Nat.not_lt_zero 0 hpx).elim
        · rw [gt_iff_lt, insertMaxAtPos_apply_succAbove]; by_cases hjeq : j.castSucc = p
          · rw [hprev_p j hjeq, insertMaxAtPos_apply_same]; exact Fin.castSucc_lt_last _
          · rw [hprev_sa j hjpos hjeq, insertMaxAtPos_apply_succAbove,
              Fin.castSucc_lt_castSucc_iff]; exact gt_iff_lt.1 ((mem_runStarts_iff.1 hj') hjpos)
  have himg : runStarts (insertMaxAtPos p σ.1) = (runStarts σ.1).image p.succAbove := by
    ext x; simp only [mem_image, hrs]; tauto
  have hcnt : runCount (insertMaxAtPos p σ.1) = k := by
    rw [runCount_def, himg, card_image_of_injective _ Fin.succAbove_right_injective,
      ← runCount_def, σ.2.2]
  rw [phiMap_def]; refine ⟨⟨(isRunSorted_iff).2 fun a ha b hb hab => ?_,
    by rw [eraseMaxPerm_insertMaxAtPos, hcnt, σ.2.2]⟩, hcnt⟩
  obtain ⟨j₁, hj₁, rfl⟩ := (hrs a).1 ha; obtain ⟨j₂, hj₂, rfl⟩ := (hrs b).1 hb
  have hj12 := not_le.1 fun hge => not_lt_of_ge ((strictMono_succAbove p).monotone hge) hab
  rw [insertMaxAtPos_apply_succAbove, insertMaxAtPos_apply_succAbove,
    Fin.castSucc_lt_castSucc_iff]; exact (isRunSorted_iff.1 σ.2.1) j₁ hj₁ j₂ hj₂ hj12
private def phiInvIndexAux {m k : ℕ} (hk : 1 ≤ k)
    (σ' : {σ' : Equiv.Perm (Fin (m + 2)) // IsCaseOneRSP σ' ∧ runCount σ' = k})
    (hp : σ'.1.symm (Fin.last (m + 1)) ≠ Fin.last (m + 1)) :
    {idx : Fin k // 0 < idx.1 ∧ ((runStarts (eraseMaxPerm σ'.1)).sort (· ≤ ·))[idx.1]'(by
      rw [length_sort, ← runCount_def, σ'.2.1.2, σ'.2.2]; exact idx.2) =
      (σ'.1.symm (Fin.last (m + 1))).castPred hp} :=
  let σ := eraseMaxPerm σ'.1; let p := σ'.1.symm (Fin.last (m + 1))
  have hLlen : ((runStarts σ).sort (· ≤ ·)).length = k := by
    rw [length_sort, ← runCount_def, σ'.2.1.2, σ'.2.2]
  let P : Fin k → Prop := fun r =>
    ((runStarts σ).sort (· ≤ ·))[r.1]'(by rw [hLlen]; exact r.2) = p.castPred hp
  have hmem : p.castPred hp ∈ runStarts σ := by
    have hp0 := symm_last_pos_of_isRunSorted (Nat.succ_pos m) σ'.2.1.1
    have hp_lt : p.1 < m + 1 := lt_of_le_of_ne (Fin.le_last p) (Fin.val_ne_of_ne hp)
    have hnot2 := (isCaseTwoRSP_iff_interior (Nat.succ_pos m) σ'.2.1.1).not.1 fun h2 =>
      not_isCaseOneRSP_and_isCaseTwoRSP σ'.1 ⟨σ'.2.1, h2⟩
    have hle := not_lt.1 fun hlt => hnot2 ⟨hp0, hp_lt, hlt⟩
    have hne : (⟨p.1 - 1, by omega⟩ : Fin (m + 2)) ≠ ⟨p.1 + 1, by omega⟩ := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [(Fin.ext rfl : p.castPred hp = ⟨p.1, hp_lt⟩)]
    exact (j0_mem_runStarts_eraseMax_iff hp0 hp_lt).2
      (lt_of_le_of_ne hle fun h => hne (σ'.1.injective h.symm))
  have hex : ∃ r : Fin k, P r :=
    let ⟨q, hq, hqe⟩ := List.mem_iff_getElem.1 ((mem_sort (· ≤ ·)).2 hmem)
    ⟨⟨q, hLlen ▸ hq⟩, hqe⟩
  let idx := Fin.find P hex; have hspec : P idx := Fin.find_spec hex
  have hidx_pos : 0 < idx.1 := Nat.pos_of_ne_zero fun h0 => by
    have heq0 : P ⟨0, hk⟩ := (Fin.ext h0 : idx = ⟨0, hk⟩) ▸ hspec
    dsimp only [P] at heq0; rw [sort_zero_runStarts (Nat.succ_pos m) σ] at heq0
    have hp0 := symm_last_pos_of_isRunSorted (n := m + 1) (Nat.succ_pos m) σ'.2.1.1
    have hv : 0 = p.1 := congrArg Fin.val heq0; rw [← hv] at hp0; exact Nat.not_lt_zero _ hp0
  ⟨idx, hidx_pos, hspec⟩
private def phiInvIndex {m k : ℕ} (hk : 1 ≤ k)
    (σ' : {σ' : Equiv.Perm (Fin (m + 2)) // IsCaseOneRSP σ' ∧ runCount σ' = k}) : Fin k :=
  if hp : σ'.1.symm (Fin.last (m + 1)) = Fin.last (m + 1) then
    ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  else let res := phiInvIndexAux hk σ' hp; ⟨res.1.1 - 1, by have := res.1.2; omega⟩
private lemma phiPos_phiInvIndex {m k : ℕ} (hk : 1 ≤ k)
    (σ' : {σ' : Equiv.Perm (Fin (m + 2)) // IsCaseOneRSP σ' ∧ runCount σ' = k}) :
    phiPos (phiInvIndex hk σ')
      ⟨eraseMaxPerm σ'.1, eraseMaxPerm_isRunSorted σ'.2.1.1, σ'.2.1.2.trans σ'.2.2⟩ =
      σ'.1.symm (Fin.last (m + 1)) := by
  dsimp only [phiInvIndex]; split_ifs with hp
  · rw [hp, phiPos_eq_last_iff]; exact Nat.sub_add_cancel hk
  · set res := phiInvIndexAux hk σ' hp; have hpos := res.2.1
    have hlt_k : res.1.1 - 1 + 1 < k := by have := res.1.2; omega
    rw [phiPos_def, dite_eq_left hlt_k]
    have hlen_eq : ((runStarts (eraseMaxPerm σ'.1)).sort (· ≤ ·)).length = k := by
      rw [length_sort, ← runCount_def, σ'.2.1.2, σ'.2.2]
    have hL : res.1.1 < ((runStarts (eraseMaxPerm σ'.1)).sort (· ≤ ·)).length :=
      Nat.lt_of_lt_of_eq res.1.2 hlen_eq.symm
    have hget : ∀ (L : List (Fin (m + 1))) {a b : ℕ} (ha : a < L.length) (hb : b < L.length),
        a = b → L[a]'ha = L[b]'hb := by rintro L a b ha hb rfl; rfl
    rw [hget _ _ hL (by omega : res.1.1 - 1 + 1 = res.1.1), res.2.2, Fin.castSucc_castPred]
/-- Explicit bijection `φ : Fin k × RSP(m + 1, k) ≃ RSP^(1)(m + 2, k)` with inverse given by
erasing `Fin.last (m + 1)` and recovering the run index `i`. -/
def phiEquiv (m k : ℕ) (hk : 1 ≤ k) :
    Fin k × {σ : Equiv.Perm (Fin (m + 1)) // IsRunSorted σ ∧ runCount σ = k} ≃
      {σ' : Equiv.Perm (Fin (m + 2)) // IsCaseOneRSP σ' ∧ runCount σ' = k} where
  toFun x := ⟨phiMap x.1 x.2, phiMap_isCaseOneRSP x.1 x.2⟩
  invFun σ' := (phiInvIndex hk σ',
    ⟨eraseMaxPerm σ'.1, eraseMaxPerm_isRunSorted σ'.2.1.1, σ'.2.1.2.trans σ'.2.2⟩)
  left_inv := fun ⟨i, σ⟩ => by
    dsimp only; ext
    · set σ' : {σ' : Equiv.Perm (Fin (m + 2)) // IsCaseOneRSP σ' ∧ runCount σ' = k} :=
        ⟨phiMap i σ, phiMap_isCaseOneRSP i σ⟩
      have h1 := phiPos_phiInvIndex hk σ'; have h2 := phiMap_symm_last i σ
      have hσ_eq := eraseMaxPerm_phiMap i σ; set i' := phiInvIndex hk σ'
      by_cases hi_last : i.1 + 1 = k
      · have := (phiPos_eq_last_iff i' _).1
          (h1.trans (h2.trans ((phiPos_eq_last_iff i σ).2 hi_last)))
        change i'.1 = i.1; omega
      · have hi_lt : i.1 + 1 < k := by have := i.2; omega
        have hi'_lt : i'.1 + 1 < k := not_le.1 fun _ =>
          have heq : i'.1 + 1 = k := by have := i'.2; omega
          hi_last ((phiPos_eq_last_iff i σ).1
            (h2.symm.trans (h1.symm.trans ((phiPos_eq_last_iff i' _).2 heq))))
        have hpos_eq : phiPos i' ⟨eraseMaxPerm σ'.1, eraseMaxPerm_isRunSorted σ'.2.1.1,
            σ'.2.1.2.trans σ'.2.2⟩ = phiPos i σ := h1.trans h2
        rw [phiPos_def, phiPos_def, dite_eq_left hi'_lt, dite_eq_left hi_lt] at hpos_eq
        have hcs := Fin.castSucc_injective _ hpos_eq
        have hl : ∀ {m'}, m' < k → m' < ((runStarts σ.1).sort (· ≤ ·)).length := fun hm => by
          rw [length_sort, ← runCount_def, σ.2.2]; exact hm
        have hcs' : ((runStarts σ.1).sort (· ≤ ·))[i'.1 + 1]'(hl hi'_lt) =
            ((runStarts σ.1).sort (· ≤ ·))[i.1 + 1]'(hl hi_lt) := by
          have : (⟨eraseMaxPerm σ'.1, eraseMaxPerm_isRunSorted σ'.2.1.1,
              σ'.2.1.2.trans σ'.2.2⟩ :
              {σ : Equiv.Perm (Fin (m + 1)) // IsRunSorted σ ∧ runCount σ = k}).1 = σ.1 := hσ_eq
          convert hcs using 2; rw [this]
        exact Nat.succ_inj.1 (congrArg Fin.val ((List.nodup_iff_injective_getElem.1
          ((runStarts σ.1).sort_nodup (· ≤ ·))) (a₁ := ⟨i'.1 + 1, hl hi'_lt⟩)
          (a₂ := ⟨i.1 + 1, hl hi_lt⟩) hcs'))
    · simp [eraseMaxPerm_phiMap]
  right_inv := fun σ' => Subtype.ext (by
    dsimp only; rw [phiMap_def, phiPos_phiInvIndex hk σ', insertMaxAtPos_eraseMaxPerm])
@[simp] lemma phiEquiv_apply_coe {m k : ℕ} (hk : 1 ≤ k)
    (x : Fin k × {σ : Equiv.Perm (Fin (m + 1)) // IsRunSorted σ ∧ runCount σ = k}) :
    (phiEquiv m k hk x).1 = phiMap x.1 x.2 := by rw [phiEquiv]; rfl
@[simp] lemma phiEquiv_symm_apply_snd_coe {m k : ℕ} (hk : 1 ≤ k)
    (σ' : {σ' : Equiv.Perm (Fin (m + 2)) // IsCaseOneRSP σ' ∧ runCount σ' = k}) :
    ((phiEquiv m k hk).symm σ').2.1 = eraseMaxPerm σ'.1 := by rw [phiEquiv]; rfl
/-- Under `(phiEquiv m k hk).symm`, the run index is `k - 1` iff `Fin.last (m + 1)` is last. -/
theorem phiEquiv_symm_apply_fst_eq_last_iff {m k : ℕ} (hk : 1 ≤ k)
    (σ' : {σ' : Equiv.Perm (Fin (m + 2)) // IsCaseOneRSP σ' ∧ runCount σ' = k}) :
    ((phiEquiv m k hk).symm σ').1.1 + 1 = k ↔ σ'.1 (Fin.last (m + 1)) = Fin.last (m + 1) := by
  have h := phiMap_last_eq_last_iff ((phiEquiv m k hk).symm σ').1 ((phiEquiv m k hk).symm σ').2
  rw [← phiEquiv_apply_coe hk ((phiEquiv m k hk).symm σ'),
    (phiEquiv m k hk).apply_symm_apply] at h; exact h.symm

/-! ### Section 4: Bijection `ψ` and the Recurrence for `runSortedCount` -/
/-- Rightmost index `r : Fin m` in `π` with `π r ≤ i`. -/
def psiPos {m : ℕ} (i : Fin m) (π : Equiv.Perm (Fin m)) : Fin m :=
  (univ.filter fun j : Fin m => π j ≤ i).max'
    ⟨π.symm ⟨0, i.pos⟩, mem_filter.2 ⟨mem_univ _, by simp [Fin.le_def]⟩⟩
lemma psiPos_def {m : ℕ} (i : Fin m) (π : Equiv.Perm (Fin m)) :
    psiPos i π = (univ.filter fun j : Fin m => π j ≤ i).max'
      ⟨π.symm ⟨0, i.pos⟩, mem_filter.2 ⟨mem_univ _, by simp [Fin.le_def]⟩⟩ := by rw [psiPos]
lemma apply_psiPos_le {m : ℕ} (i : Fin m) (π : Equiv.Perm (Fin m)) : π (psiPos i π) ≤ i := by
  rw [psiPos_def]; exact (mem_filter.1 (max'_mem (univ.filter fun j : Fin m => π j ≤ i) _)).2
lemma lt_apply_of_psiPos_lt {m : ℕ} {i : Fin m} {π : Equiv.Perm (Fin m)} {j : Fin m}
    (hj : psiPos i π < j) : i < π j := not_le.1 fun hle =>
  not_lt_of_ge (by rw [psiPos_def]; exact le_max' _ j (mem_filter.2 ⟨mem_univ j, hle⟩)) hj
lemma le_psiPos_of_apply_le {m : ℕ} {i : Fin m} {π : Equiv.Perm (Fin m)} {j : Fin m}
    (hj : π j ≤ i) : j ≤ psiPos i π := by
  rw [psiPos_def]; exact le_max' _ j (mem_filter.2 ⟨mem_univ j, hj⟩)
/-- Order-preserving index embedding `Fin m → Fin (m + 2)` skipping `r + 1` and `r + 2`. -/
def psiIndexEmb {m : ℕ} (r j : Fin m) : Fin (m + 2) :=
  if j ≤ r then j.castSucc.castSucc else j.succ.succ
lemma psiIndexEmb_def {m : ℕ} (r j : Fin m) :
    psiIndexEmb r j = if j ≤ r then j.castSucc.castSucc else j.succ.succ := by rw [psiIndexEmb]
lemma psiIndexEmb_strictMono {m : ℕ} (r : Fin m) : StrictMono (psiIndexEmb r) := fun a b h => by
  simp only [psiIndexEmb_def, Fin.lt_def]
  have := a.2; have := b.2; have := r.2; have : a.1 < b.1 := h; split_ifs <;> simp <;> omega
lemma psiIndexEmb_le {m : ℕ} {r j : Fin m} (hj : j ≤ r) :
    psiIndexEmb r j = j.castSucc.castSucc := by rw [psiIndexEmb_def]; simp [hj]
lemma psiIndexEmb_gt {m : ℕ} {r j : Fin m} (hj : r < j) :
    psiIndexEmb r j = j.succ.succ := by rw [psiIndexEmb_def]; simp [not_le_of_gt hj]
lemma psiIndexEmb_ne_insertMax {m : ℕ} (r j : Fin m) :
    psiIndexEmb r j ≠ r.succ.castSucc := by
  rw [psiIndexEmb_def]
  split_ifs <;> intro h <;> have := congrArg Fin.val h <;> simp at * <;> omega
@[simp] lemma psiIndexEmb_ne_insertSucc {m : ℕ} (r j : Fin m) :
    psiIndexEmb r j ≠ r.succ.succ := by
  rw [psiIndexEmb_def]
  split_ifs <;> intro h <;> have := congrArg Fin.val h <;> simp at * <;> omega
private lemma exists_psiIndexEmb_of_ne {m : ℕ} (r : Fin m) {x : Fin (m + 2)}
    (hx1 : x ≠ r.succ.castSucc) (hx2 : x ≠ r.succ.succ) : ∃ j : Fin m, psiIndexEmb r j = x := by
  by_cases hle : x.1 ≤ r.1
  · exact ⟨⟨x.1, by omega⟩, by rw [psiIndexEmb_le (Fin.le_def.2 hle)]; ext; rfl⟩
  · have h1 : x.1 ≠ r.1 + 1 := fun h => hx1 (Fin.ext (by dsimp; omega))
    have h2 : x.1 ≠ r.1 + 2 := fun h => hx2 (Fin.ext (by dsimp; omega))
    exact ⟨⟨x.1 - 2, by have := x.2; omega⟩,
      by rw [psiIndexEmb_gt (Fin.lt_def.2 (by dsimp; omega))]; ext; dsimp; omega⟩
/-- Order-preserving value embedding `Fin m → Fin (m + 2)` increasing entries `> i` by `1`. -/
def psiValEmb {m : ℕ} (i x : Fin m) : Fin (m + 2) := (i.succ.succAbove x).castSucc
lemma psiValEmb_def {m : ℕ} (i x : Fin m) :
    psiValEmb i x = (i.succ.succAbove x).castSucc := by rw [psiValEmb]
lemma psiValEmb_strictMono {m : ℕ} (i : Fin m) : StrictMono (psiValEmb i) :=
  fun _ _ h => Fin.castSucc_lt_castSucc_iff.2 (strictMono_succAbove i.succ h)
lemma psiValEmb_le {m : ℕ} {i x : Fin m} (hx : x ≤ i) :
    psiValEmb i x = x.castSucc.castSucc := by
  rw [psiValEmb_def, i.succ.succAbove_of_castSucc_lt x (Fin.castSucc_lt_succ_iff.2 hx)]
lemma psiValEmb_gt {m : ℕ} {i x : Fin m} (hx : i < x) : psiValEmb i x = x.succ.castSucc := by
  rw [psiValEmb_def, i.succ.succAbove_of_le_castSucc x (Fin.succ_le_castSucc_iff.2 hx)]
@[simp] lemma psiValEmb_ne_last {m : ℕ} (i x : Fin m) : psiValEmb i x ≠ Fin.last (m + 1) := by
  rw [psiValEmb_def]; exact Fin.castSucc_ne_last _
lemma psiValEmb_ne_succ {m : ℕ} (i x : Fin m) : psiValEmb i x ≠ i.succ.castSucc := by
  rw [psiValEmb_def]; exact fun h => Fin.succAbove_ne i.succ x (Fin.castSucc_injective _ h)
private noncomputable def embPairEquiv {m : ℕ} (f : Fin m → Fin (m + 2))
    (hf : Function.Injective f) (a b : Fin (m + 2)) (ha : ∀ j, f j ≠ a) (hb : ∀ j, f j ≠ b)
    (hab : a ≠ b) : Fin m ⊕ Fin 2 ≃ Fin (m + 2) :=
  Equiv.ofBijective (Sum.elim f fun c => if c.1 = 0 then a else b)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
      rintro (x | c) (y | d) h; · exact congrArg Sum.inl (hf h)
      · fin_cases d <;> [exact (ha x h).elim; exact (hb x h).elim]
      · fin_cases c <;> [exact (ha y h.symm).elim; exact (hb y h.symm).elim]
      · fin_cases c <;> fin_cases d <;>
          first | rfl | exact (hab h).elim | exact (hab h.symm).elim, by simp⟩)
private noncomputable def psiIndexEquiv {m : ℕ} (r : Fin m) : Fin m ⊕ Fin 2 ≃ Fin (m + 2) :=
  embPairEquiv (psiIndexEmb r) (psiIndexEmb_strictMono r).injective r.succ.castSucc r.succ.succ
    (psiIndexEmb_ne_insertMax r) (psiIndexEmb_ne_insertSucc r)
    fun h => by have := congrArg Fin.val h; simp at this
private noncomputable def psiValEquiv {m : ℕ} (i : Fin m) : Fin m ⊕ Fin 2 ≃ Fin (m + 2) :=
  embPairEquiv (psiValEmb i) (psiValEmb_strictMono i).injective (Fin.last (m + 1))
    i.succ.castSucc (psiValEmb_ne_last i) (psiValEmb_ne_succ i) (Fin.castSucc_ne_last _).symm
private def restrictSumPerm {α β : Type*} (e : α ⊕ β ≃ α ⊕ β)
    (hfix : ∀ b, e (Sum.inr b) = Sum.inr b) : Equiv.Perm α where
  toFun a := match e (Sum.inl a) with | Sum.inl a' => a' | Sum.inr _ => a
  invFun a := match e.symm (Sum.inl a) with | Sum.inl a' => a' | Sum.inr _ => a
  left_inv a := by
    dsimp only; cases h : e (Sum.inl a) with
    | inr b => exact absurd (e.injective (h.trans (hfix b).symm)) (by simp)
    | inl a' => simp [e.symm_apply_eq.2 h.symm]
  right_inv a := by
    dsimp only; cases h : e.symm (Sum.inl a) with
    | inr b =>
      exact absurd (e.symm.injective (h.trans (e.symm_apply_eq.2 (hfix b).symm).symm)) (by simp)
    | inl a' => simp [(e.symm_apply_eq.1 h).symm]
/-- Map `ψ(i, π)` shifting values `> i` by `1` and inserting `Fin.last (m + 1)` and
`i.succ.castSucc` immediately after the rightmost occurrence of `{0, ..., i}` in `π`. -/
noncomputable def psiMap {m : ℕ} (i : Fin m) (π : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 2)) := (psiIndexEquiv (psiPos i π)).symm.trans
  ((Equiv.sumCongr π (Equiv.refl (Fin 2))).trans (psiValEquiv i))
lemma psiMap_apply_insertMax {m : ℕ} (i : Fin m) (π : Equiv.Perm (Fin m)) :
    psiMap i π (psiPos i π).succ.castSucc = Fin.last (m + 1) := by
  rw [psiMap]; change psiValEquiv i (Equiv.sumCongr π (Equiv.refl (Fin 2))
    ((psiIndexEquiv (psiPos i π)).symm (psiIndexEquiv (psiPos i π) (Sum.inr 0)))) = _
  rw [Equiv.symm_apply_apply]; rfl
@[simp] lemma psiMap_apply_insertSucc {m : ℕ} (i : Fin m) (π : Equiv.Perm (Fin m)) :
    psiMap i π (psiPos i π).succ.succ = i.succ.castSucc := by
  rw [psiMap]; change psiValEquiv i (Equiv.sumCongr π (Equiv.refl (Fin 2))
    ((psiIndexEquiv (psiPos i π)).symm (psiIndexEquiv (psiPos i π) (Sum.inr 1)))) = _
  rw [Equiv.symm_apply_apply]; rfl
@[simp] lemma psiMap_apply_psiIndexEmb {m : ℕ} (i : Fin m) (π : Equiv.Perm (Fin m))
    (j : Fin m) : psiMap i π (psiIndexEmb (psiPos i π) j) = psiValEmb i (π j) := by
  rw [psiMap]; change psiValEquiv i (Equiv.sumCongr π (Equiv.refl (Fin 2))
    ((psiIndexEquiv (psiPos i π)).symm (psiIndexEquiv (psiPos i π) (Sum.inl j)))) = _
  rw [Equiv.symm_apply_apply]; rfl
lemma psiMap_def {m : ℕ} (i : Fin m) (π : Equiv.Perm (Fin m)) (k : Fin (m + 2)) :
    let r := psiPos i π; psiMap i π k =
      if _ : k.1 ≤ r.1 then psiValEmb i (π ⟨k.1, by omega⟩)
      else if _ : k.1 = r.1 + 1 then Fin.last (m + 1)
      else if _ : k.1 = r.1 + 2 then i.succ.castSucc
      else psiValEmb i (π ⟨k.1 - 2, by have := k.2; omega⟩) := by
  intro r; split_ifs with hk1 hk2 hk3
  · have h : k = psiIndexEmb r ⟨k.1, by omega⟩ :=
      Fin.ext (by rw [psiIndexEmb_le (Fin.le_def.2 hk1)]; rfl)
    calc psiMap i π k = psiMap i π (psiIndexEmb r ⟨k.1, by omega⟩) := congrArg _ h
      _ = psiValEmb i (π ⟨k.1, by omega⟩) := psiMap_apply_psiIndexEmb i π _
  · exact (Fin.ext hk2 : k = r.succ.castSucc) ▸ psiMap_apply_insertMax i π
  · exact (Fin.ext hk3 : k = r.succ.succ) ▸ psiMap_apply_insertSucc i π
  · have h : k = psiIndexEmb r ⟨k.1 - 2, by have := k.2; omega⟩ :=
      Fin.ext (by rw [psiIndexEmb_gt (Fin.lt_def.2 (by dsimp; omega))]; dsimp; omega)
    calc psiMap i π k = psiMap i π (psiIndexEmb r ⟨k.1 - 2, by have := k.2; omega⟩) :=
          congrArg _ h
      _ = psiValEmb i (π ⟨k.1 - 2, by have := k.2; omega⟩) := psiMap_apply_psiIndexEmb i π _
@[simp] lemma psiMap_symm_last {m : ℕ} (i : Fin m) (π : Equiv.Perm (Fin m)) :
    (psiMap i π).symm (Fin.last (m + 1)) = (psiPos i π).succ.castSucc := by
  rw [Equiv.symm_apply_eq, psiMap_apply_insertMax]
lemma psiMap_symm_succ {m : ℕ} (i : Fin m) (π : Equiv.Perm (Fin m)) :
    (psiMap i π).symm i.succ.castSucc = (psiPos i π).succ.succ := by
  rw [Equiv.symm_apply_eq, psiMap_apply_insertSucc]
@[simp] lemma psiMap_symm_psiValEmb {m : ℕ} (i : Fin m) (π : Equiv.Perm (Fin m)) (x : Fin m) :
    (psiMap i π).symm (psiValEmb i x) = psiIndexEmb (psiPos i π) (π.symm x) := by
  rw [Equiv.symm_apply_eq, psiMap_apply_psiIndexEmb, Equiv.apply_symm_apply]
/-- The permutation `13524` of `Fin 5` (`[0, 2, 4, 1, 3]`). -/
def examplePerm13524 : Equiv.Perm (Fin 5) :=
  ⟨fun i => ([0, 2, 4, 1, 3] : List (Fin 5))[i.1]'(by simp [i.2]),
   fun i => ([0, 3, 1, 4, 2] : List (Fin 5))[i.1]'(by simp [i.2]), by decide, by decide⟩
/-- The permutation `1362745` of `Fin 7` (`[0, 2, 5, 1, 6, 3, 4]`). -/
def examplePerm1362745 : Equiv.Perm (Fin 7) :=
  ⟨fun i => ([0, 2, 5, 1, 6, 3, 4] : List (Fin 7))[i.1]'(by simp [i.2]),
   fun i => ([0, 3, 1, 5, 6, 2, 4] : List (Fin 7))[i.1]'(by simp [i.2]), by decide, by decide⟩
/-- Verification of `psiMap` on `i = 2` (1-indexed `3`) and `π = 13524`. -/
theorem psiMap_example : psiMap (2 : Fin 5) examplePerm13524 = examplePerm1362745 ∧
    IsCaseTwoRSP examplePerm1362745 ∧ runCount examplePerm1362745 = 3 := by
  have h1 : ∀ i : Fin 5,
      examplePerm13524 i = ([0, 2, 4, 1, 3] : List (Fin 5))[i.1]'(by simp [i.2]) := fun _ => rfl
  have h3 : ∀ i : Fin 7, examplePerm1362745 i =
      ([0, 2, 5, 1, 6, 3, 4] : List (Fin 7))[i.1]'(by simp [i.2]) := fun _ => rfl
  have hr : psiPos (2 : Fin 5) examplePerm13524 = 3 := by
    refine le_antisymm (not_lt.1 fun hlt => ?_) (le_psiPos_of_apply_le (by simp [h1]))
    have h4' : psiPos (2 : Fin 5) examplePerm13524 = 4 := Fin.ext (by
      have := (psiPos (2 : Fin 5) examplePerm13524).2; have : (3 : Fin 5).1 < _ := hlt; omega)
    have hle := apply_psiPos_le (2 : Fin 5) examplePerm13524; rw [h4'] at hle; simp [h1] at hle
  refine ⟨Equiv.ext fun k => ?_, ?_⟩
  · simp only [psiMap_def, hr, psiValEmb_def]
    dsimp [examplePerm13524, examplePerm1362745]; fin_cases k <;> rfl
  · have he : ∀ j : Fin 6, (eraseMaxPerm examplePerm1362745 j).1 =
        ([0, 2, 5, 1, 3, 4] : List ℕ)[j.1]'(by simp [j.2]) := fun j => by
      rw [eraseMaxPerm_apply_val, show examplePerm1362745.symm (Fin.last 6) = 4 from rfl]
      fin_cases j <;> decide
    have hs : runStarts (eraseMaxPerm examplePerm1362745) = {0, 3} := by
      ext j; rw [mem_runStarts_iff]; fin_cases j <;> simp [Fin.lt_def, he]
    simp only [isCaseTwoRSP_iff, isRunSorted_iff, runCount_def, hs, runStarts_def, h3]; decide
private lemma psiMap_runStarts {m : ℕ} (i : Fin m) {π : Equiv.Perm (Fin m)} :
    runStarts (psiMap i π) =
      insert (psiPos i π).succ.succ ((runStarts π).image (psiIndexEmb (psiPos i π))) := by
  set r := psiPos i π; ext x; simp only [mem_insert, mem_image]
  rcases eq_or_ne x r.succ.castSucc with rfl | hx1
  · refine ⟨fun h => ?_, ?_⟩
    · have hlt := gt_iff_lt.1 ((mem_runStarts_iff.1 h) (Nat.succ_pos r.1))
      rw [(Fin.ext (by rw [psiIndexEmb_le le_rfl]; simp) :
        (⟨(r.succ.castSucc).1 - 1, by omega⟩ : Fin (m + 2)) = psiIndexEmb r r),
        psiMap_apply_psiIndexEmb, psiMap_apply_insertMax] at hlt
      exact (not_lt_of_ge (Fin.le_last _) hlt).elim
    · rintro (h | ⟨j, _, hj⟩)
      · exact absurd (congrArg Fin.val h) (by simp)
      · exact (psiIndexEmb_ne_insertMax r j hj).elim
  · rcases eq_or_ne x r.succ.succ with rfl | hx2
    · refine ⟨fun _ => Or.inl rfl, fun _ => (mem_runStarts_iff).2 fun _ => ?_⟩
      rw [gt_iff_lt, (Fin.ext (by simp) : (⟨(r.succ.succ).1 - 1, by omega⟩ : Fin (m + 2)) =
        r.succ.castSucc), psiMap_apply_insertMax, psiMap_apply_insertSucc]
      exact Fin.castSucc_lt_last _
    · rcases exists_psiIndexEmb_of_ne r hx1 hx2 with ⟨j, rfl⟩
      simp only [psiIndexEmb_ne_insertSucc, false_or,
        (psiIndexEmb_strictMono r).injective.eq_iff, exists_eq_right, mem_runStarts_iff]
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · obtain rfl : j = ⟨0, i.pos⟩ := Fin.ext hj0; rw [psiIndexEmb_le (Nat.zero_le r)]
        exact ⟨fun _ h => (Nat.not_lt_zero 0 h).elim, fun _ h => (Nat.not_lt_zero 0 h).elim⟩
      · by_cases hjeq : j.1 = r.1 + 1
        · have hjr : r < j := Fin.lt_def.2 (by omega)
          have hpos_emb : 0 < (psiIndexEmb r j).1 := by rw [psiIndexEmb_gt hjr]; simp
          have hprev : (⟨(psiIndexEmb r j).1 - 1, by omega⟩ : Fin (m + 2)) = r.succ.succ := by
            ext; have := congrArg Fin.val (psiIndexEmb_gt hjr); dsimp at *; omega
          refine ⟨fun h => ?_, fun h => ?_⟩
          · have hlt := gt_iff_lt.1 (h hpos_emb)
            rw [hprev, psiMap_apply_insertSucc, psiMap_apply_psiIndexEmb, psiValEmb_gt
              (lt_apply_of_psiPos_lt hjr), Fin.castSucc_lt_castSucc_iff, Fin.succ_lt_succ_iff]
              at hlt; exact (lt_asymm (lt_apply_of_psiPos_lt hjr) hlt).elim
          · have hlt := gt_iff_lt.1 (h hjpos)
            rw [(Fin.ext (by dsimp; omega) : (⟨j.1 - 1, by omega⟩ : Fin m) = r)] at hlt
            exact (lt_asymm (lt_of_le_of_lt (apply_psiPos_le i π)
              (lt_apply_of_psiPos_lt hjr)) hlt).elim
        · have hpos_emb : 0 < (psiIndexEmb r j).1 := by
            rw [psiIndexEmb_def]; split_ifs <;> simp [hjpos]
          have hprev : (⟨(psiIndexEmb r j).1 - 1, by omega⟩ : Fin (m + 2)) =
              psiIndexEmb r ⟨j.1 - 1, by omega⟩ := by
            ext; simp only [psiIndexEmb_def]
            split_ifs <;> dsimp at * <;> simp only [Fin.le_def] at * <;> omega
          refine ⟨fun h _ => ?_, fun h _ => ?_⟩
          · have hlt := gt_iff_lt.1 (h hpos_emb)
            rwa [hprev, psiMap_apply_psiIndexEmb, psiMap_apply_psiIndexEmb,
              (psiValEmb_strictMono i).lt_iff_lt] at hlt
          · rw [gt_iff_lt, hprev, psiMap_apply_psiIndexEmb, psiMap_apply_psiIndexEmb,
              (psiValEmb_strictMono i).lt_iff_lt]; exact gt_iff_lt.1 (h hjpos)
/-- `psiMap i π` belongs to `RSP^(2)(m + 2, k)` when `π ∈ RSP(m, k - 1)` (`1 ≤ k`). -/
theorem psiMap_isCaseTwoRSP {m k : ℕ} (hk : 1 ≤ k) (i : Fin m) {π : Equiv.Perm (Fin m)}
    (hπ : IsRunSorted π) (hcnt : runCount π = k - 1) :
    IsCaseTwoRSP (psiMap i π) ∧ runCount (psiMap i π) = k := by
  set r := psiPos i π; set π' := psiMap i π
  have hcnt_pos : 1 ≤ runCount π := by
    rw [runCount_def]; exact card_pos.2 ⟨⟨0, i.pos⟩, zero_mem_runStarts i.pos π⟩
  have hcnt_succ : runCount π' = k := by
    rw [runCount_def, psiMap_runStarts i, card_insert_of_notMem (by simp),
      card_image_of_injective _ (psiIndexEmb_strictMono r).injective, ← runCount_def, hcnt]
    omega
  have hrs : IsRunSorted π' := by
    rw [isRunSorted_iff]; intro a ha b hb hab
    rw [psiMap_runStarts i, mem_insert, mem_image] at ha hb; rcases ha with rfl | ⟨j₁, hj₁, rfl⟩
    · rcases hb with h | ⟨j₂, _, rfl⟩; · exact (lt_irrefl _ (h ▸ hab)).elim
      · have hj₂_gt : r < j₂ := not_le.1 fun hle => lt_asymm hab
          (by rw [psiIndexEmb_le hle]; exact Fin.lt_def.2 (by dsimp; omega))
        rw [psiMap_apply_insertSucc, psiMap_apply_psiIndexEmb, psiValEmb_gt
          (lt_apply_of_psiPos_lt hj₂_gt), Fin.castSucc_lt_castSucc_iff, Fin.succ_lt_succ_iff]
        exact lt_apply_of_psiPos_lt hj₂_gt
    · rcases hb with rfl | ⟨j₂, hj₂, rfl⟩
      · have hj₁_le : j₁ ≤ r := not_lt.1 fun hgt => lt_asymm hab (by
          rw [psiIndexEmb_gt hgt]; exact Fin.succ_lt_succ_iff.2 (Fin.succ_lt_succ_iff.2 hgt))
        have hle_i := le_trans (apply_le_of_runStart_le hπ hj₁ hj₁_le) (apply_psiPos_le i π)
        rw [psiMap_apply_psiIndexEmb, psiMap_apply_insertSucc, psiValEmb_le hle_i,
          Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_succ_iff]; exact hle_i
      · have hj12 := not_le.1 fun hge =>
          not_lt_of_ge ((psiIndexEmb_strictMono r).monotone hge) hab
        rw [psiMap_apply_psiIndexEmb, psiMap_apply_psiIndexEmb,
          (psiValEmb_strictMono i).lt_iff_lt]; exact (isRunSorted_iff.1 hπ) j₁ hj₁ j₂ hj₂ hj12
  refine ⟨(isCaseTwoRSP_iff_interior (Nat.succ_pos m) hrs).2 ?_, hcnt_succ⟩
  have hsymm : π'.symm (Fin.last (m + 1)) = r.succ.castSucc := psiMap_symm_last i π
  have hsymm_val : (π'.symm (Fin.last (m + 1))).1 = r.1 + 1 := by rw [hsymm]; rfl
  have hprev : (⟨(π'.symm (Fin.last (m + 1))).1 - 1, by omega⟩ : Fin (m + 2)) =
      psiIndexEmb r r := Fin.ext (by dsimp; rw [hsymm_val, psiIndexEmb_le le_rfl]; simp)
  have hnext : (⟨(π'.symm (Fin.last (m + 1))).1 + 1, by have := r.2; rw [hsymm_val]; omega⟩ :
      Fin (m + 2)) = r.succ.succ := Fin.ext (by dsimp; rw [hsymm_val])
  refine ⟨by rw [hsymm]; exact Nat.succ_pos r.1, by rw [hsymm]; exact Nat.succ_lt_succ r.2, ?_⟩
  rw [hprev, hnext, psiMap_apply_psiIndexEmb, psiMap_apply_insertSucc, psiValEmb_le
    (apply_psiPos_le i π), Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_succ_iff]
  exact apply_psiPos_le i π
private noncomputable def psiInvData {m : ℕ} (π' : Equiv.Perm (Fin (m + 2)))
    (h2 : IsCaseTwoRSP π') : {d : Fin m × Fin m × Equiv.Perm (Fin m) //
      d.2.1.succ.castSucc = π'.symm (Fin.last (m + 1)) ∧
      d.1.succ.castSucc = π' d.2.1.succ.succ ∧
      ∀ u : Fin m, π' (psiIndexEmb d.2.1 u) = psiValEmb d.1 (d.2.2 u)} :=
  let p := π'.symm (Fin.last (m + 1))
  have hp_int := (isCaseTwoRSP_iff_interior (Nat.succ_pos m) h2.1).1 h2
  have hp0 : 0 < p.1 := hp_int.1; have hpn : p.1 < m + 1 := hp_int.2.1
  let r : Fin m := ⟨p.1 - 1, by omega⟩; let j : Fin (m + 2) := π' ⟨p.1 + 1, by omega⟩
  have hj_ne : j ≠ Fin.last (m + 1) := fun h => by
    have := congrArg Fin.val
      (π'.injective (h.trans (π'.apply_symm_apply (Fin.last (m + 1))).symm))
    dsimp [p] at this; omega
  have hj_pos : 0 < j.1 := lt_of_le_of_lt (Nat.zero_le _) hp_int.2.2
  let i : Fin m := ⟨j.1 - 1, by
    have := j.2; have hne := Fin.val_ne_of_ne hj_ne; rw [Fin.val_last] at hne; omega⟩
  have hi_eq : i.succ.castSucc = j := Fin.ext (by dsimp [i]; omega)
  have hr_cast : r.succ.castSucc = p := Fin.ext (by dsimp [r]; omega)
  have hr_succ : r.succ.succ = ⟨p.1 + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
  let e := (psiIndexEquiv r).trans (π'.trans (psiValEquiv i).symm)
  have hfix : ∀ b : Fin 2, e (Sum.inr b) = Sum.inr b := fun b => by
    fin_cases b
    · change (psiValEquiv i).symm (π' r.succ.castSucc) = Sum.inr 0
      rw [hr_cast, π'.apply_symm_apply]; exact (psiValEquiv i).symm_apply_apply (Sum.inr 0)
    · change (psiValEquiv i).symm (π' r.succ.succ) = Sum.inr 1
      rw [hr_succ]; change (psiValEquiv i).symm j = Sum.inr 1
      rw [← hi_eq]; exact (psiValEquiv i).symm_apply_apply (Sum.inr 1)
  let π := restrictSumPerm e hfix
  ⟨(i, r, π), hr_cast, by rw [hi_eq, hr_succ], fun u => by
    have hval : Sum.inl (π u) = e (Sum.inl u) := by
      dsimp [π, restrictSumPerm]; cases h : e (Sum.inl u) with
      | inl _ => rfl | inr b => exact absurd (e.injective (h.trans (hfix b).symm)) (by simp)
    have hv := congrArg (psiValEquiv i) hval
    change psiValEquiv i (Sum.inl (π u)) =
      psiValEquiv i ((psiValEquiv i).symm (π' (psiIndexEquiv r (Sum.inl u)))) at hv
    rw [(psiValEquiv i).apply_symm_apply] at hv; exact hv.symm⟩
private lemma psiInvData_props {m k : ℕ} (π' : Equiv.Perm (Fin (m + 2))) (h2 : IsCaseTwoRSP π')
    (hcnt : runCount π' = k) : let d := (psiInvData π' h2).1
    IsRunSorted d.2.2 ∧ runCount d.2.2 = k - 1 ∧ psiMap d.1 d.2.2 = π' := by
  set res := psiInvData π' h2; set i := res.1.1; set r := res.1.2.1; set π := res.1.2.2
  obtain ⟨hr_cast, hi_eq, hπ_emb⟩ := res.2
  have hp_int := (isCaseTwoRSP_iff_interior (Nat.succ_pos m) h2.1).1 h2
  have hv : r.1 + 1 = (π'.symm (Fin.last (m + 1))).1 := congrArg Fin.val hr_cast
  have hprev : (⟨(π'.symm (Fin.last (m + 1))).1 - 1, by
      have := (π'.symm (Fin.last (m + 1))).2; omega⟩ : Fin (m + 2)) = psiIndexEmb r r :=
    Fin.ext (by rw [psiIndexEmb_le le_rfl]; dsimp; omega)
  have hnext : (⟨(π'.symm (Fin.last (m + 1))).1 + 1, by have := hp_int.2.1; omega⟩ :
      Fin (m + 2)) = r.succ.succ := Fin.ext (by dsimp; omega)
  have hs_mem : r.succ.succ ∈ runStarts π' := (mem_runStarts_iff).2 fun _ => by
    have h1 : (⟨(r.succ.succ).1 - 1, by omega⟩ : Fin (m + 2)) = π'.symm (Fin.last (m + 1)) :=
      Fin.ext (by dsimp; omega)
    rw [gt_iff_lt, h1, π'.apply_symm_apply, ← hi_eq]; exact Fin.castSucc_lt_last _
  have hgt_r : ∀ u : Fin m, r < u → i < π u := fun u hu => by
    have hlt_pos : r.succ.succ < psiIndexEmb r u := by
      rw [psiIndexEmb_gt hu]; exact Fin.succ_lt_succ_iff.2 (Fin.succ_lt_succ_iff.2 hu)
    have hlt_val : π' r.succ.succ < π' (psiIndexEmb r u) := lt_of_le_of_ne
      (apply_le_of_runStart_le h2.1 hs_mem (le_of_lt hlt_pos))
      fun h => (psiIndexEmb_ne_insertSucc r u) (π'.injective h.symm)
    rw [← hi_eq, hπ_emb u, psiValEmb_def, Fin.castSucc_lt_castSucc_iff] at hlt_val
    by_contra hle; push Not at hle
    rw [i.succ.succAbove_of_castSucc_lt (π u) (Fin.castSucc_lt_succ_iff.2 hle)] at hlt_val
    have := Fin.lt_def.1 hlt_val; have : (π u).1 ≤ i.1 := hle; dsimp at *; omega
  have hr_le : π r ≤ i := by
    have hvr := hp_int.2.2
    rw [hprev, hnext, hπ_emb r, ← hi_eq, psiValEmb_def, Fin.castSucc_lt_castSucc_iff] at hvr
    by_contra hlt; push Not at hlt
    rw [i.succ.succAbove_of_le_castSucc (π r) (Fin.succ_le_castSucc_iff.2 hlt)] at hvr
    have := Fin.lt_def.1 hvr; have : i.1 < (π r).1 := hlt; dsimp at *; omega
  have hpsiPos : psiPos i π = r := le_antisymm
    (by by_contra h; exact not_lt_of_ge (apply_psiPos_le i π) (hgt_r _ (lt_of_not_ge h)))
    (le_psiPos_of_apply_le hr_le)
  have hpi_eq : psiMap i π = π' := by
    ext k; rcases eq_or_ne k r.succ.castSucc with rfl | hk1
    · have h1 := psiMap_apply_insertMax i π; rw [hpsiPos] at h1
      rw [h1, hr_cast, π'.apply_symm_apply]
    · rcases eq_or_ne k r.succ.succ with rfl | hk2
      · have h1 := psiMap_apply_insertSucc i π; rw [hpsiPos] at h1; rw [h1, hi_eq]
      · rcases exists_psiIndexEmb_of_ne r hk1 hk2 with ⟨u, rfl⟩
        have h1 := psiMap_apply_psiIndexEmb i π u; rw [hpsiPos] at h1; rw [h1, hπ_emb]
  have hrun : runStarts π' = insert r.succ.succ ((runStarts π).image (psiIndexEmb r)) := by
    rw [← hpi_eq, psiMap_runStarts i, hpsiPos]
  have hcnt_pi : runCount π = k - 1 := by
    have h2' := congrArg Finset.card hrun
    rw [card_insert_of_notMem (by simp), card_image_of_injective _
      (psiIndexEmb_strictMono r).injective, ← runCount_def, ← runCount_def, hcnt] at h2'; omega
  refine ⟨(isRunSorted_iff).2 fun u₁ hu₁ u₂ hu₂ hu12 => ?_, hcnt_pi, hpi_eq⟩
  have hlt := (isRunSorted_iff.1 h2.1) _ (hrun ▸ mem_insert_of_mem (mem_image_of_mem _ hu₁)) _
    (hrun ▸ mem_insert_of_mem (mem_image_of_mem _ hu₂)) (psiIndexEmb_strictMono r hu12)
  rwa [hπ_emb u₁, hπ_emb u₂, (psiValEmb_strictMono i).lt_iff_lt] at hlt
/-- Explicit bijection `ψ : Fin m × RSP(m, k - 1) ≃ RSP^(2)(m + 2, k)`. -/
noncomputable def psiEquiv (m k : ℕ) (hk : 1 ≤ k) :
    Fin m × {π : Equiv.Perm (Fin m) // IsRunSorted π ∧ runCount π = k - 1} ≃
      {π' : Equiv.Perm (Fin (m + 2)) // IsCaseTwoRSP π' ∧ runCount π' = k} where
  toFun x := ⟨psiMap x.1 x.2.1, psiMap_isCaseTwoRSP hk x.1 x.2.2.1 x.2.2.2⟩
  invFun π' := let res := psiInvData π'.1 π'.2.1; have hp := psiInvData_props π'.1 π'.2.1 π'.2.2
    (res.1.1, ⟨res.1.2.2, hp.1, hp.2.1⟩)
  left_inv := fun ⟨i, π⟩ => by
    dsimp only; let res := psiInvData (psiMap i π.1) (psiMap_isCaseTwoRSP hk i π.2.1 π.2.2).1
    have hr_eq : res.1.2.1 = psiPos i π.1 :=
      Fin.succ_injective _ (Fin.castSucc_injective _ (res.2.1.trans (psiMap_symm_last i π.1)))
    have hi_eq : res.1.1 = i := Fin.succ_injective _ (Fin.castSucc_injective _ (by
      have h := res.2.2.1; rw [hr_eq, psiMap_apply_insertSucc] at h; exact h))
    refine Prod.ext hi_eq (Subtype.ext (Equiv.ext fun u => ?_))
    have hperm := res.2.2.2 u; rw [hr_eq, hi_eq, psiMap_apply_psiIndexEmb] at hperm
    exact ((psiValEmb_strictMono i).injective hperm).symm
  right_inv := fun π' => Subtype.ext (psiInvData_props π'.1 π'.2.1 π'.2.2).2.2
@[simp] lemma psiEquiv_apply_coe {m k : ℕ} (hk : 1 ≤ k)
    (x : Fin m × {π : Equiv.Perm (Fin m) // IsRunSorted π ∧ runCount π = k - 1}) :
    (psiEquiv m k hk x).1 = psiMap x.1 x.2.1 := by rw [psiEquiv]; rfl
/-- Recurrence for run-sorted permutations: for `2 ≤ n` and `1 ≤ k`,
`runSortedCount n k = k * runSortedCount (n - 1) k + (n - 2) * runSortedCount (n - 2) (k - 1)`.
-/
theorem runSortedCount_recurrence {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) : runSortedCount n k =
    k * runSortedCount (n - 1) k + (n - 2) * runSortedCount (n - 2) (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h1 := Fintype.card_congr (α := {π : Equiv.Perm (Fin (m + 2)) //
    IsRunSorted π ∧ runCount π = k}) (β := {σ' : Equiv.Perm (Fin (m + 2)) //
      IsCaseOneRSP σ' ∧ runCount σ' = k} ⊕ {π' : Equiv.Perm (Fin (m + 2)) //
      IsCaseTwoRSP π' ∧ runCount π' = k})
    { toFun := fun ⟨π, hπ, hcnt⟩ => if h1 : IsCaseOneRSP π then Sum.inl ⟨π, h1, hcnt⟩
        else Sum.inr ⟨π, (isCaseOneRSP_or_isCaseTwoRSP hπ).resolve_left h1, hcnt⟩
      invFun := Sum.elim (fun x => ⟨x.1, x.2.1.1, x.2.2⟩) (fun x => ⟨x.1, x.2.1.1, x.2.2⟩)
      left_inv := fun ⟨_, _, _⟩ => by dsimp only; split_ifs <;> rfl
      right_inv := by rintro (x | x) <;> dsimp only <;> split_ifs with h <;>
        first | rfl | exact absurd x.2.1 h |
          exact absurd h fun h1 => not_isCaseOneRSP_and_isCaseTwoRSP x.1 ⟨h1, x.2.1⟩ }
  rw [Fintype.card_sum, ← Fintype.card_congr (phiEquiv m k hk),
    ← Fintype.card_congr (psiEquiv m k hk), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at h1
  simpa [runSortedCount_def, Nat.add_sub_cancel] using h1
/-- Verification of `runSortedCount 5 k` for `1 ≤ k ≤ 4`: `[1, 11, 3, 0]`. -/
theorem runSortedCount_five_table :
    [runSortedCount 5 1, runSortedCount 5 2, runSortedCount 5 3, runSortedCount 5 4] =
      [1, 11, 3, 0] := by
  have hr := @runSortedCount_recurrence
  have zh (n k : ℕ) (hn : 1 ≤ n) (hk : (n + 1) / 2 < k) :=
    runSortedCount_eq_zero_of_gt_half hn hk
  have z0 (n : ℕ) (hn : 1 ≤ n) := runSortedCount_eq_zero_of_runCount_zero hn
  have h21 : runSortedCount 2 1 = 1 := by
    rw [hr (by omega) (by omega)]; simp [runSortedCount_one_one, runSortedCount_zero_zero]
  have h31 : runSortedCount 3 1 = 1 := by
    rw [hr (by omega) (by omega)]; simp [h21, runSortedCount_one_zero]
  have h32 : runSortedCount 3 2 = 1 := by
    rw [hr (by omega) (by omega)]; simp [zh 2 2 (by omega) (by omega), runSortedCount_one_one]
  have h41 : runSortedCount 4 1 = 1 := by
    rw [hr (by omega) (by omega)]; simp [h31, z0 2 (by omega)]
  have h42 : runSortedCount 4 2 = 4 := by rw [hr (by omega) (by omega)]; simp [h32, h21]
  have h51 : runSortedCount 5 1 = 1 := by
    rw [hr (by omega) (by omega)]; simp [h41, z0 3 (by omega)]
  have h52 : runSortedCount 5 2 = 11 := by rw [hr (by omega) (by omega)]; simp [h42, h31]
  have h53 : runSortedCount 5 3 = 3 := by
    rw [hr (by omega) (by omega)]; simp [zh 4 3 (by omega) (by omega), h32]
  simp [h51, h52, h53, zh 5 4 (by omega) (by omega)]


end

end Papers.arxiv_2101_07081
