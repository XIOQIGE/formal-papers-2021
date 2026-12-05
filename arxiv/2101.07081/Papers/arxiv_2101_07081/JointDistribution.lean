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
public import Papers.arxiv_2101_07081.RightToLeftMinima
public import Papers.arxiv_2101_07081.RunDistribution
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-!
# Joint Distribution of Runs and Right-to-Left Minima

Formalizes the combinatorial joint distribution `a_{n,k,r}` of run-sorted permutations of `Fin n`
with `k` runs and `r` right-to-left minima (`jointRunRlMinCount`), boundary vanishing, marginal
sums, and the three-term bijective recurrence (`jointRunRlMinCount_recurrence`) via `φ` and `ψ`.

## Main declarations

* `Papers.arxiv_2101_07081.runCount_le_rlMinCount_of_isRunSorted` and
  `Papers.arxiv_2101_07081.rlMinCount_le_sub_runCount_add_one`: sharp inequalities relating
  runs and right-to-left minima.
* `Papers.arxiv_2101_07081.jointRunRlMinCount`, boundary vanishing, and marginal sum identities
  `sum_jointRunRlMinCount_rlMin` and `sum_jointRunRlMinCount_runCount`.
* `Papers.arxiv_2101_07081.jointRunRlMinCount_recurrence`: 3-term recurrence via `φ` and `ψ`.

## Source correspondence

* Section 4.2 (`MFPRSP.tex`, lines 350–367, `arXiv:2101.07081v2`): inequalities and boundary
  vanishing, and Theorem 32 (``). (Proposition 31 is in
  `Papers/arxiv_2101_07081/JointFirstRun.lean`.)

## Formalization notes

None.
-/


namespace Papers.arxiv_2101_07081

open Finset

public section

/-! ### Private Helpers -/

private lemma zero_mem_runStarts {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    (⟨0, hn⟩ : Fin n) ∈ runStarts π := (mem_runStarts_iff).2 fun h => (Nat.not_lt_zero 0 h).elim

private lemma pred_lt_of_notMem_runStarts {n : ℕ} (π : Equiv.Perm (Fin n)) {j : Fin n}
    (hj : j ∉ runStarts π) : ∃ _ : 0 < j.1, π ⟨j.1 - 1, by omega⟩ < π j := by
  rw [mem_runStarts_iff] at hj; push Not at hj; rcases hj with ⟨hpos, hle⟩
  exact ⟨hpos, lt_of_le_of_ne hle fun h => by
    have := congrArg Fin.val (π.injective h); dsimp at this; omega⟩

private lemma apply_lt_of_no_runStart {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hno : ∀ k : Fin n, i < k → k ≤ j → k ∉ runStarts π) : π i < π j := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.1 = i.1 + d + 1 :=
    ⟨j.1 - i.1 - 1, by have : i.1 < j.1 := hij; omega⟩
  induction d generalizing j with
  | zero => exact (Fin.ext (by dsimp; omega) : i = ⟨j.1 - 1, by omega⟩) ▸
      (pred_lt_of_notMem_runStarts π (hno j hij le_rfl)).2
  | succ d ih =>
    let j' : Fin n := ⟨i.1 + d + 1, by omega⟩
    have hj'j : j' < j := by change i.1 + d + 1 < j.1; omega
    exact lt_trans (ih (by change i.1 < i.1 + d + 1; omega)
        (fun k hik hk => hno k hik (le_trans hk (le_of_lt hj'j))) rfl)
      ((Fin.ext (by dsimp [j']; omega) : j' = ⟨j.1 - 1, by omega⟩) ▸
        (pred_lt_of_notMem_runStarts π (hno j hij le_rfl)).2)

private lemma apply_lt_of_mem_runStarts_lt {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π)
    {s j : Fin n} (hs : s ∈ runStarts π) (hsj : s < j) : π s < π j := by
  set S := {t ∈ runStarts π | t ≤ j}
  have hSne : S.Nonempty := ⟨s, mem_filter.2 ⟨hs, le_of_lt hsj⟩⟩
  set t₀ := S.max' hSne; have ht₀ := max'_mem S hSne
  have ht₀_le : π t₀ ≤ π j := (eq_or_lt_of_le (mem_filter.1 ht₀).2).elim
    (fun h => le_of_eq (congrArg π h)) fun hlt => le_of_lt (apply_lt_of_no_runStart π hlt
      fun k htk hkj hk => not_lt_of_ge (le_max' S k (mem_filter.2 ⟨hk, hkj⟩)) htk)
  rcases eq_or_lt_of_le (le_max' S s (mem_filter.2 ⟨hs, le_of_lt hsj⟩)) with hst₀ | hslt
  · exact apply_lt_of_no_runStart π hsj fun k hsk hkj hk =>
      not_lt_of_ge (hst₀ ▸ le_max' S k (mem_filter.2 ⟨hk, hkj⟩)) hsk
  · exact lt_of_lt_of_le (isRunSorted_iff.1 hπ s hs t₀ (mem_filter.1 ht₀).1 hslt) ht₀_le

private lemma apply_mem_rlMin_of_mem_runStarts {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsRunSorted π) {s : Fin n} (hs : s ∈ runStarts π) : π s ∈ rlMin π := by
  rw [mem_rlMin_iff, π.symm_apply_apply]; exact fun _ => apply_lt_of_mem_runStarts_lt hπ hs

private lemma apply_zero_of_isRunSorted {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π)
    (hn : 0 < n) : π ⟨0, hn⟩ = ⟨0, hn⟩ := by
  have h0 := apply_mem_rlMin_of_mem_runStarts hπ (zero_mem_runStarts hn π)
  rw [mem_rlMin_iff, π.symm_apply_apply] at h0; refine le_antisymm ?_ (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos (π.symm ⟨0, hn⟩).1 with heq | hlt
  · exact le_of_eq ((congrArg π (Fin.ext heq)).symm.trans (π.apply_symm_apply _))
  · exact le_of_lt (by simpa using h0 (π.symm ⟨0, hn⟩) hlt)

private lemma val_succAbove {n : ℕ} (p : Fin (n + 1)) (j : Fin n) :
    (p.succAbove j).1 = if j.1 < p.1 then j.1 else j.1 + 1 := by
  by_cases hj : j.castSucc < p
  · rw [p.succAbove_of_castSucc_lt j hj]; simp [show j.1 < p.1 from hj]
  · rw [p.succAbove_of_le_castSucc j (le_of_not_gt hj), Fin.val_succ, eq_comm, ite_eq_right_iff]
    exact fun h => absurd (Fin.lt_def.2 h) hj

private lemma strictMono_succAbove {n : ℕ} (p : Fin (n + 1)) : StrictMono p.succAbove :=
  fun _ _ h => by
    rw [Fin.lt_def, val_succAbove, val_succAbove]; have : _ < _ := h; split_ifs <;> omega

private lemma exists_psiIndexEmb_of_ne {m : ℕ} (r : Fin m) {x : Fin (m + 2)}
    (hx1 : x ≠ r.succ.castSucc) (hx2 : x ≠ r.succ.succ) : ∃ j : Fin m, psiIndexEmb r j = x := by
  by_cases hle : x.1 ≤ r.1
  · exact ⟨⟨x.1, by omega⟩, by rw [psiIndexEmb_le (Fin.le_def.2 hle)]; ext; rfl⟩
  · have h1 : x.1 ≠ r.1 + 1 := fun h => hx1 (Fin.ext (by dsimp; omega))
    have h2 : x.1 ≠ r.1 + 2 := fun h => hx2 (Fin.ext (by dsimp; omega))
    exact ⟨⟨x.1 - 2, by have := x.2; omega⟩,
      by rw [psiIndexEmb_gt (Fin.lt_def.2 (by dsimp; omega))]; ext; dsimp; omega⟩

/-! ### Part 1: Joint Statistics `a_{n,k,r}`, Inequalities, and Boundary Vanishing -/

/-- Every run-sorted permutation has at least as many right-to-left minima as runs. -/
theorem runCount_le_rlMinCount_of_isRunSorted {n : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : IsRunSorted π) : runCount π ≤ rlMinCount π := by
  rw [runCount_def, rlMinCount_def, ← card_image_of_injective (runStarts π) π.injective]
  exact card_le_card fun y hy => by
    rcases mem_image.1 hy with ⟨s, hs, rfl⟩; exact apply_mem_rlMin_of_mem_runStarts hπ hs

/-- Upper bound `rlMinCount π ≤ n - runCount π + 1` for nonempty run-sorted permutations. -/
theorem rlMinCount_le_sub_runCount_add_one {n : ℕ} (hn : 1 ≤ n) {π : Equiv.Perm (Fin n)}
    (hπ : IsRunSorted π) : rlMinCount π ≤ n - runCount π + 1 := by
  have hrc := (runCount_bounds_of_isRunSorted hn hπ).1
  let S := (runStarts π).erase ⟨0, hn⟩
  let f : Fin n → Fin n := fun s => π ⟨s.1 - 1, by omega⟩
  have hinj : Set.InjOn f S := fun a ha b hb hab => by
    rw [mem_coe, mem_erase] at ha hb
    have h1 := congrArg Fin.val (π.injective hab); dsimp [f] at h1
    have ha0 : 0 < a.1 := Nat.pos_of_ne_zero fun h => ha.1 (Fin.ext h)
    have hb0 : 0 < b.1 := Nat.pos_of_ne_zero fun h => hb.1 (Fin.ext h)
    exact Fin.ext (by omega)
  have hdisj : Disjoint (rlMin π) (S.image f) := by
    rw [disjoint_left]; intro y hy1 hy2; rcases mem_image.1 hy2 with ⟨s, hs, rfl⟩
    have hs_val : 0 < s.1 := Nat.pos_of_ne_zero fun h => (mem_erase.1 hs).1 (Fin.ext h)
    have hdrop := (mem_runStarts_iff.1 (mem_erase.1 hs).2) hs_val
    have hlt : (⟨s.1 - 1, by omega⟩ : Fin n) < s := Fin.lt_def.2 (by dsimp; omega)
    have hgt := (mem_rlMin_iff.1 hy1) s (by rw [π.symm_apply_apply]; exact hlt)
    exact lt_asymm hgt hdrop
  have hsum := card_union_of_disjoint hdisj ▸ card_le_univ (rlMin π ∪ S.image f)
  rw [card_image_of_injOn hinj, card_erase_of_mem (zero_mem_runStarts hn π),
    Fintype.card_fin, ← rlMinCount_def, ← runCount_def] at hsum
  omega

/-- Finite type instance for `{π : Equiv.Perm (Fin n) // IsRunSorted π ∧ runCount π = k ∧
rlMinCount π = r}`. -/
instance instFintypeJointRunRlMin (n k r : ℕ) :
    Fintype {π : Equiv.Perm (Fin n) // IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r} :=
  Fintype.ofEquiv
    {π : {π : Equiv.Perm (Fin n) // IsRunSorted π ∧ runCount π = k} // rlMinCount π.1 = r}
    { toFun := fun π => ⟨π.1.1, π.1.2.1, π.1.2.2, π.2⟩
      invFun := fun π => ⟨⟨π.1, π.2.1, π.2.2.1⟩, π.2.2.2⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }

/-- Joint count `a_{n,k,r}` of run-sorted permutations of `Fin n` with `k` runs and `r`
right-to-left minima. -/
def jointRunRlMinCount (n k r : ℕ) : ℕ :=
  Fintype.card {π : Equiv.Perm (Fin n) // IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r}

lemma jointRunRlMinCount_def (n k r : ℕ) : jointRunRlMinCount n k r =
    Fintype.card {π : Equiv.Perm (Fin n) //
      IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r} := by
  rw [jointRunRlMinCount]

/-- Base value `a_{0,0,0} = 1`. -/
theorem jointRunRlMinCount_zero_zero_zero : jointRunRlMinCount 0 0 0 = 1 := by
  rw [jointRunRlMinCount_def, Fintype.card_eq_one_iff]
  refine ⟨⟨1, isRunSorted_iff.2 fun i => i.elim0,
    by rw [runCount_def, runStarts_def, card_eq_zero]; exact eq_empty_of_isEmpty _,
    by rw [rlMinCount_def, rlMin_def, card_eq_zero]; exact eq_empty_of_isEmpty _⟩,
    fun _ => Subsingleton.elim _ _⟩

/-- For `n = 0`, `a_{0,k,r} = 0` unless `k = 0 ∧ r = 0`. -/
theorem jointRunRlMinCount_zero_eq_zero {k r : ℕ} (h : k ≠ 0 ∨ r ≠ 0) :
    jointRunRlMinCount 0 k r = 0 := by
  rw [jointRunRlMinCount_def, Fintype.card_eq_zero_iff]; refine ⟨fun ⟨π, _, hk, hr⟩ => ?_⟩
  have hrc : runCount π = 0 := by
    rw [runCount_def, runStarts_def, card_eq_zero]; exact eq_empty_of_isEmpty _
  have hrl : rlMinCount π = 0 := by
    rw [rlMinCount_def, rlMin_def, card_eq_zero]; exact eq_empty_of_isEmpty _
  rcases h with hne | hne <;> [exact hne (hk ▸ hrc); exact hne (hr ▸ hrl)]

/-- Base value `a_{1,1,1} = 1`. -/
theorem jointRunRlMinCount_one_one_one : jointRunRlMinCount 1 1 1 = 1 := by
  rw [jointRunRlMinCount_def, Fintype.card_eq_one_iff]
  refine ⟨⟨1, isRunSorted_iff.2 fun i _ j _ h => (ne_of_lt h (Subsingleton.elim i j)).elim,
    by have hs : runStarts (1 : Equiv.Perm (Fin 1)) = {0} := by
         ext i; fin_cases i; simp [mem_runStarts_iff]
       rw [runCount_def, hs, card_singleton],
    by have hr : rlMin (1 : Equiv.Perm (Fin 1)) = {0} := by
         ext x; fin_cases x; simp [mem_rlMin_iff]
       rw [rlMinCount_def, hr, card_singleton]⟩, fun _ => Subsingleton.elim _ _⟩

/-- Boundary vanishing for `jointRunRlMinCount n k r` when `n ≥ 1`. -/
theorem jointRunRlMinCount_eq_zero_of_out_of_bounds {n k r : ℕ} (hn : 1 ≤ n)
    (h : (n + 1) / 2 < k ∨ n < r ∨ r < k ∨ k = 0 ∨ r = 0 ∨ n - k + 1 < r) :
    jointRunRlMinCount n k r = 0 := by
  rw [jointRunRlMinCount_def, Fintype.card_eq_zero_iff]; refine ⟨fun ⟨π, hπ, hk, hr⟩ => ?_⟩
  have hkb := runCount_bounds_of_isRunSorted hn hπ
  have hle_rl := runCount_le_rlMinCount_of_isRunSorted hπ
  have hrl_ub : rlMinCount π ≤ n := by
    rw [rlMinCount_def]; exact (card_le_univ _).trans_eq (Fintype.card_fin n)
  have hrl_sub := rlMinCount_le_sub_runCount_add_one hn hπ
  rcases h with h1 | h2 | h3 | h4 | h5 | h6 <;> omega

/-- Marginal sum over `r` gives `runSortedCount n k`. -/
theorem sum_jointRunRlMinCount_rlMin (n k : ℕ) :
    ∑ r ∈ range (n + 1), jointRunRlMinCount n k r = runSortedCount n k := by
  simp only [jointRunRlMinCount_def, runSortedCount_def]
  let f : {π : Equiv.Perm (Fin n) // IsRunSorted π ∧ runCount π = k} → Fin (n + 1) :=
    fun π => ⟨rlMinCount π.1, Nat.lt_succ_of_le (by
      rw [rlMinCount_def]; exact (card_le_univ _).trans_eq (Fintype.card_fin n))⟩
  have hfiber : ∀ r : Fin (n + 1),
      Fintype.card {π : Equiv.Perm (Fin n) //
          IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r.1} =
        Fintype.card {π : {π : Equiv.Perm (Fin n) // IsRunSorted π ∧ runCount π = k} //
          f π = r} := fun r => Fintype.card_congr
    { toFun := fun ⟨π, h1, h2, h3⟩ => ⟨⟨π, h1, h2⟩, Fin.ext h3⟩
      invFun := fun ⟨⟨π, h1, h2⟩, h3⟩ => ⟨π, h1, h2, congrArg Fin.val h3⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fin.sum_univ_eq_sum_range (fun r => Fintype.card {π : Equiv.Perm (Fin n) //
      IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r})]
  simp_rw [hfiber, ← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv f)

/-- Marginal sum over `k` gives `rlMinDistCount n r`. -/
theorem sum_jointRunRlMinCount_runCount (n r : ℕ) :
    ∑ k ∈ range (n + 1), jointRunRlMinCount n k r = rlMinDistCount n r := by
  simp only [jointRunRlMinCount_def, rlMinDistCount_def]
  let f : {π : Equiv.Perm (Fin n) // IsRunSorted π ∧ rlMinCount π = r} → Fin (n + 1) :=
    fun π => ⟨runCount π.1, Nat.lt_succ_of_le (by
      rw [runCount_def]; exact (card_le_univ _).trans_eq (Fintype.card_fin n))⟩
  have hfiber : ∀ k : Fin (n + 1),
      Fintype.card {π : Equiv.Perm (Fin n) //
          IsRunSorted π ∧ runCount π = k.1 ∧ rlMinCount π = r} =
        Fintype.card {π : {π : Equiv.Perm (Fin n) // IsRunSorted π ∧ rlMinCount π = r} //
          f π = k} := fun k => Fintype.card_congr
    { toFun := fun ⟨π, h1, h2, h3⟩ => ⟨⟨π, h1, h3⟩, Fin.ext h2⟩
      invFun := fun ⟨⟨π, h1, h3⟩, h2⟩ => ⟨π, h1, congrArg Fin.val h2, h3⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fin.sum_univ_eq_sum_range (fun k => Fintype.card {π : Equiv.Perm (Fin n) //
      IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r})]
  simp_rw [hfiber, ← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv f)

/-! ### Part 2: Three-Term Recurrence via `φ` and `ψ` -/

private lemma rlMin_insertMaxAtPos {m : ℕ} (p : Fin (m + 2)) (σ : Equiv.Perm (Fin (m + 1))) :
    rlMin (insertMaxAtPos p σ) =
      if p = Fin.last (m + 1) then insert (Fin.last (m + 1)) ((rlMin σ).image Fin.castSucc)
      else (rlMin σ).image Fin.castSucc := by
  have hsymm_cast : ∀ y : Fin (m + 1),
      (insertMaxAtPos p σ).symm y.castSucc = p.succAbove (σ.symm y) := fun y => by
    rw [Equiv.symm_apply_eq, insertMaxAtPos_apply_succAbove, Equiv.apply_symm_apply]
  have hcast : ∀ y : Fin (m + 1), y.castSucc ∈ rlMin (insertMaxAtPos p σ) ↔ y ∈ rlMin σ :=
    fun y => by
      rw [mem_rlMin_iff, mem_rlMin_iff, hsymm_cast]
      refine ⟨fun h j hj => ?_, fun h q hq => ?_⟩
      · have h1 := h (p.succAbove j) (strictMono_succAbove p hj)
        rw [insertMaxAtPos_apply_succAbove, Fin.castSucc_lt_castSucc_iff] at h1; exact h1
      · rcases Fin.eq_self_or_eq_succAbove p q with rfl | ⟨j, rfl⟩
        · rw [insertMaxAtPos_apply_same]; exact Fin.castSucc_lt_last y
        · rw [insertMaxAtPos_apply_succAbove, Fin.castSucc_lt_castSucc_iff]
          exact h j ((strictMono_succAbove p).lt_iff_lt.1 hq)
  have hlast : Fin.last (m + 1) ∈ rlMin (insertMaxAtPos p σ) ↔ p = Fin.last (m + 1) := by
    rw [mem_rlMin_iff, insertMaxAtPos_symm_last]; refine ⟨fun h => ?_, fun hp j hj => ?_⟩
    · by_contra hne
      have hlt : p < Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last p) hne
      rcases Fin.eq_self_or_eq_succAbove p (Fin.last (m + 1)) with heq | ⟨j, hj⟩
      · exact hne heq.symm
      · have h1 := h (p.succAbove j) (hj ▸ hlt)
        rw [insertMaxAtPos_apply_succAbove] at h1
        exact not_lt_of_ge (Fin.le_last _) h1
    · subst hp; exact absurd hj (not_lt_of_ge (Fin.le_last j))
  ext x; split_ifs with hp
  · cases x using Fin.lastCases with
    | last => simp only [mem_insert, true_or, iff_true]; exact hlast.2 hp
    | cast y => simp [Fin.castSucc_ne_last, hcast]
  · cases x using Fin.lastCases with
    | last =>
      simp only [mem_image, Fin.castSucc_ne_last, and_false, exists_false, iff_false]
      exact fun h => hp (hlast.1 h)
    | cast y => simp [hcast]

private lemma rlMin_psiMap {m : ℕ} (i : Fin m) (π : Equiv.Perm (Fin m)) :
    rlMin (psiMap i π) = insert i.succ.castSucc ((rlMin π).image (psiValEmb i)) := by
  set r := psiPos i π
  have hnot_last : Fin.last (m + 1) ∉ rlMin (psiMap i π) := by
    rw [mem_rlMin_iff, psiMap_symm_last]; intro h
    have h1 := h r.succ.succ (Fin.lt_def.2 (by dsimp [r]; omega))
    rw [psiMap_apply_insertSucc] at h1; exact not_lt_of_ge (Fin.le_last _) h1
  have hsucc_in : i.succ.castSucc ∈ rlMin (psiMap i π) := by
    rw [mem_rlMin_iff, psiMap_symm_succ]; intro k hk
    have hne1 : k ≠ r.succ.castSucc := fun h => by
      have := Fin.lt_def.1 (h ▸ hk); dsimp [r] at this; omega
    have hne2 : k ≠ r.succ.succ := Fin.ne_of_gt hk
    rcases exists_psiIndexEmb_of_ne r hne1 hne2 with ⟨j, rfl⟩
    have hjr : r < j := not_le.1 fun hle => by
      rw [psiIndexEmb_le hle] at hk; have := Fin.lt_def.1 hk; dsimp at this
      have : j.1 ≤ r.1 := hle; omega
    rw [psiMap_apply_psiIndexEmb, psiValEmb_gt (lt_apply_of_psiPos_lt hjr),
      Fin.castSucc_lt_castSucc_iff, Fin.succ_lt_succ_iff]
    exact lt_apply_of_psiPos_lt hjr
  have hval : ∀ y : Fin m, psiValEmb i y ∈ rlMin (psiMap i π) ↔ y ∈ rlMin π := fun y => by
    rw [mem_rlMin_iff, mem_rlMin_iff, psiMap_symm_psiValEmb]
    refine ⟨fun h j hj => ?_, fun h k hk => ?_⟩
    · have h1 := h (psiIndexEmb r j) (psiIndexEmb_strictMono r hj)
      rw [psiMap_apply_psiIndexEmb] at h1; exact (psiValEmb_strictMono i).lt_iff_lt.1 h1
    · rcases eq_or_ne k r.succ.castSucc with rfl | hk1
      · rw [psiMap_apply_insertMax]; exact psiValEmb_ne_last i y |>.lt_of_le (Fin.le_last _)
      · rcases eq_or_ne k r.succ.succ with rfl | hk2
        · rw [psiMap_apply_insertSucc]
          have hle_r : π.symm y ≤ r := not_lt.1 fun hr_lt => by
            rw [psiIndexEmb_gt hr_lt] at hk
            have hk' : (π.symm y).1 + 2 < r.1 + 2 := Fin.lt_def.1 hk
            have hr' : r.1 < (π.symm y).1 := Fin.lt_def.1 hr_lt
            omega
          by_cases hyi : y ≤ i
          · rw [psiValEmb_le hyi, Fin.castSucc_lt_castSucc_iff]
            exact Fin.castSucc_lt_succ_iff.2 hyi
          · have hlt_i : i < y := not_le.1 hyi
            rcases eq_or_lt_of_le hle_r with heq | hlt_r
            · have hle_pi : π r ≤ i := apply_psiPos_le i π
              rw [← heq, π.apply_symm_apply] at hle_pi
              exact absurd hlt_i (not_lt_of_ge hle_pi)
            · have := h r hlt_r; have := lt_of_lt_of_le this (apply_psiPos_le i π)
              exact absurd hlt_i (not_lt_of_ge (le_of_lt this))
        · rcases exists_psiIndexEmb_of_ne r hk1 hk2 with ⟨j, rfl⟩
          rw [psiMap_apply_psiIndexEmb]; exact (psiValEmb_strictMono i)
            (h j ((psiIndexEmb_strictMono r).lt_iff_lt.1 hk))
  ext x; rcases eq_or_ne x (Fin.last (m + 1)) with rfl | hx_last
  · simp only [mem_insert, mem_image, (Fin.castSucc_ne_last i.succ).symm, psiValEmb_ne_last,
      and_false, exists_false, or_self, iff_false]
    exact hnot_last
  · rcases eq_or_ne x i.succ.castSucc with rfl | hx_succ
    · simp only [mem_insert, true_or, iff_true]; exact hsucc_in
    · obtain ⟨x', rfl⟩ := Fin.eq_castSucc_of_ne_last hx_last
      obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq fun h => hx_succ (congrArg Fin.castSucc h)
      have hy' : psiValEmb i y = x'.castSucc := by rw [psiValEmb_def, hy]
      rw [← hy']
      simp only [mem_insert, mem_image, psiValEmb_ne_succ, false_or,
        (psiValEmb_strictMono i).injective.eq_iff, exists_eq_right, hval]

private lemma rlMinCount_phiMap {m k : ℕ} (i : Fin k)
    (σ : {σ : Equiv.Perm (Fin (m + 1)) // IsRunSorted σ ∧ runCount σ = k}) :
    rlMinCount (phiMap i σ) =
      if i.1 + 1 = k then rlMinCount σ.1 + 1 else rlMinCount σ.1 := by
  rw [rlMinCount_def, phiMap_def, rlMin_insertMaxAtPos]
  by_cases hi : i.1 + 1 = k
  · have hp : phiPos i σ = Fin.last (m + 1) := (phiPos_eq_last_iff i σ).2 hi
    simp only [hp, ↓reduceIte, hi]
    rw [card_insert_of_notMem (by simp),
      card_image_of_injective _ (Fin.castSucc_injective _), ← rlMinCount_def]
  · have hp : phiPos i σ ≠ Fin.last (m + 1) := mt (phiPos_eq_last_iff i σ).1 hi
    simp only [hp, ↓reduceIte, hi]
    rw [card_image_of_injective _ (Fin.castSucc_injective _), ← rlMinCount_def]

private lemma rlMinCount_psiMap {m : ℕ} (i : Fin m) (π : Equiv.Perm (Fin m)) :
    rlMinCount (psiMap i π) = rlMinCount π + 1 := by
  rw [rlMinCount_def, rlMin_psiMap, card_insert_of_notMem (by
    rintro h; rcases mem_image.1 h with ⟨y, _, hy⟩; exact psiValEmb_ne_succ i y hy),
    card_image_of_injective _ (psiValEmb_strictMono i).injective, ← rlMinCount_def]

private noncomputable def jointCase1Fwd (m k r : ℕ) (hk : 1 ≤ k)
    (σ' : {π : Equiv.Perm (Fin (m + 2)) //
      IsCaseOneRSP π ∧ runCount π = k ∧ rlMinCount π = r}) :
    {σ : Equiv.Perm (Fin (m + 1)) //
        IsRunSorted σ ∧ runCount σ = k ∧ rlMinCount σ = r - 1} ⊕
      (Fin (k - 1) × {σ : Equiv.Perm (Fin (m + 1)) //
        IsRunSorted σ ∧ runCount σ = k ∧ rlMinCount σ = r}) :=
  let res := (phiEquiv m k hk).symm ⟨σ'.1, σ'.2.1, σ'.2.2.1⟩
  let i := res.1
  let σ := res.2
  have hphi : phiMap i σ = σ'.1 := by
    have h := congrArg Subtype.val
      ((phiEquiv m k hk).apply_symm_apply ⟨σ'.1, σ'.2.1, σ'.2.2.1⟩)
    rw [phiEquiv_apply_coe] at h; exact h
  have hrl_eq : (if i.1 + 1 = k then rlMinCount σ.1 + 1 else rlMinCount σ.1) = r := by
    rw [← rlMinCount_phiMap i σ, hphi, σ'.2.2.2]
  if hi : i.1 + 1 = k then
    Sum.inl ⟨σ.1, σ.2.1, σ.2.2, by simp only [hi, ↓reduceIte] at hrl_eq; omega⟩
  else
    Sum.inr (⟨i.1, by have := i.2; omega⟩,
      ⟨σ.1, σ.2.1, σ.2.2, by simp only [hi, ↓reduceIte] at hrl_eq; exact hrl_eq⟩)

private noncomputable def jointCase1Bwd (m k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    {σ : Equiv.Perm (Fin (m + 1)) //
        IsRunSorted σ ∧ runCount σ = k ∧ rlMinCount σ = r - 1} ⊕
      (Fin (k - 1) × {σ : Equiv.Perm (Fin (m + 1)) //
        IsRunSorted σ ∧ runCount σ = k ∧ rlMinCount σ = r}) →
    {π : Equiv.Perm (Fin (m + 2)) //
      IsCaseOneRSP π ∧ runCount π = k ∧ rlMinCount π = r}
  | Sum.inl σ =>
    let i : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    let x := phiEquiv m k hk (i, ⟨σ.1, σ.2.1, σ.2.2.1⟩)
    ⟨x.1, x.2.1, x.2.2, by
      dsimp only [x]; rw [phiEquiv_apply_coe, rlMinCount_phiMap]; dsimp only; split_ifs with h'
      · have h1 := σ.2.2.2; omega
      · exact absurd (Nat.sub_add_cancel hk) h'⟩
  | Sum.inr (j, σ) =>
    let i : Fin k := ⟨j.1, by have := j.2; omega⟩
    let x := phiEquiv m k hk (i, ⟨σ.1, σ.2.1, σ.2.2.1⟩)
    ⟨x.1, x.2.1, x.2.2, by
      dsimp only [x]; rw [phiEquiv_apply_coe, rlMinCount_phiMap]; dsimp only; split_ifs with h'
      · dsimp [i] at h'; have := j.2; omega
      · exact σ.2.2.2⟩

private noncomputable def jointCase1Equiv (m k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    {π : Equiv.Perm (Fin (m + 2)) //
        IsCaseOneRSP π ∧ runCount π = k ∧ rlMinCount π = r} ≃
      {σ : Equiv.Perm (Fin (m + 1)) //
          IsRunSorted σ ∧ runCount σ = k ∧ rlMinCount σ = r - 1} ⊕
        (Fin (k - 1) × {σ : Equiv.Perm (Fin (m + 1)) //
          IsRunSorted σ ∧ runCount σ = k ∧ rlMinCount σ = r}) where
  toFun := jointCase1Fwd m k r hk
  invFun := jointCase1Bwd m k r hk hr
  left_inv σ' := Subtype.ext <| by
    dsimp only [jointCase1Fwd]
    split_ifs with hi <;> dsimp only [jointCase1Bwd]
    · let res := (phiEquiv m k hk).symm ⟨σ'.1, σ'.2.1, σ'.2.2.1⟩
      have hieq : (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin k) = res.1 :=
        Fin.ext (by dsimp only [res]; have hhi : res.1.1 + 1 = k := hi; omega)
      change (phiEquiv m k hk (⟨k - 1, _⟩, res.2)).1 = σ'.1
      rw [hieq]; exact congrArg Subtype.val ((phiEquiv m k hk).apply_symm_apply _)
    · let res := (phiEquiv m k hk).symm ⟨σ'.1, σ'.2.1, σ'.2.2.1⟩
      have hieq : (⟨res.1.1, by have := res.1.2; omega⟩ : Fin k) = res.1 := Fin.ext rfl
      change (phiEquiv m k hk (⟨res.1.1, _⟩, res.2)).1 = σ'.1
      rw [hieq]; exact congrArg Subtype.val ((phiEquiv m k hk).apply_symm_apply _)
  right_inv := by
    rintro (⟨σ, h1, h2, h3⟩ | ⟨⟨j, hj⟩, ⟨σ, h1, h2, h3⟩⟩) <;>
      dsimp only [jointCase1Fwd, jointCase1Bwd] <;> split_ifs with h
    · have hinv : (phiEquiv m k hk).symm
          ⟨(phiEquiv m k hk (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, ⟨σ, h1, h2⟩)).1,
            (phiEquiv m k hk (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, ⟨σ, h1, h2⟩)).2.1,
            (phiEquiv m k hk (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, ⟨σ, h1, h2⟩)).2.2⟩ =
          (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, ⟨σ, h1, h2⟩) :=
        (phiEquiv m k hk).symm_apply_apply _
      exact congrArg Sum.inl (Subtype.ext (congrArg (fun p => p.2.1) hinv))
    · have hinv : (phiEquiv m k hk).symm
          ⟨(phiEquiv m k hk (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, ⟨σ, h1, h2⟩)).1,
            (phiEquiv m k hk (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, ⟨σ, h1, h2⟩)).2.1,
            (phiEquiv m k hk (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, ⟨σ, h1, h2⟩)).2.2⟩ =
          (⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, ⟨σ, h1, h2⟩) :=
        (phiEquiv m k hk).symm_apply_apply _
      exfalso; apply h; rw [congrArg (fun p => p.1.1) hinv]; dsimp only; omega
    · have hinv : (phiEquiv m k hk).symm
          ⟨(phiEquiv m k hk (⟨j, by omega⟩, ⟨σ, h1, h2⟩)).1,
            (phiEquiv m k hk (⟨j, by omega⟩, ⟨σ, h1, h2⟩)).2.1,
            (phiEquiv m k hk (⟨j, by omega⟩, ⟨σ, h1, h2⟩)).2.2⟩ =
          (⟨j, by omega⟩, ⟨σ, h1, h2⟩) :=
        (phiEquiv m k hk).symm_apply_apply _
      exfalso; rw [congrArg (fun p => p.1.1) hinv] at h; dsimp only at h; omega
    · have hinv : (phiEquiv m k hk).symm
          ⟨(phiEquiv m k hk (⟨j, by omega⟩, ⟨σ, h1, h2⟩)).1,
            (phiEquiv m k hk (⟨j, by omega⟩, ⟨σ, h1, h2⟩)).2.1,
            (phiEquiv m k hk (⟨j, by omega⟩, ⟨σ, h1, h2⟩)).2.2⟩ =
          (⟨j, by omega⟩, ⟨σ, h1, h2⟩) :=
        (phiEquiv m k hk).symm_apply_apply _
      refine congrArg Sum.inr (Prod.ext (Fin.ext ?_) (Subtype.ext ?_))
      · exact congrArg (fun p => p.1.1) hinv
      · exact congrArg (fun p => p.2.1) hinv

private noncomputable def jointCase2Equiv (m k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    {π : Equiv.Perm (Fin (m + 2)) //
        IsCaseTwoRSP π ∧ runCount π = k ∧ rlMinCount π = r} ≃
      Fin m × {π : Equiv.Perm (Fin m) //
        IsRunSorted π ∧ runCount π = k - 1 ∧ rlMinCount π = r - 1} where
  toFun π' :=
    let res := (psiEquiv m k hk).symm ⟨π'.1, π'.2.1, π'.2.2.1⟩
    have hpsi : psiMap res.1 res.2.1 = π'.1 := by
      have h := congrArg Subtype.val
        ((psiEquiv m k hk).apply_symm_apply ⟨π'.1, π'.2.1, π'.2.2.1⟩)
      rw [psiEquiv_apply_coe] at h; exact h
    have hrl_eq := rlMinCount_psiMap res.1 res.2.1
    (res.1, ⟨res.2.1, res.2.2.1, res.2.2.2, by rw [hpsi, π'.2.2.2] at hrl_eq; omega⟩)
  invFun x :=
    let res := psiEquiv m k hk (x.1, ⟨x.2.1, x.2.2.1, x.2.2.2.1⟩)
    ⟨res.1, res.2.1, res.2.2, by
      dsimp only [res]; rw [psiEquiv_apply_coe, rlMinCount_psiMap, x.2.2.2.2]; omega⟩
  left_inv π' := Subtype.ext <| by
    dsimp only
    let res := (psiEquiv m k hk).symm ⟨π'.1, π'.2.1, π'.2.2.1⟩
    change (psiEquiv m k hk (res.1, res.2)).1 = π'.1
    exact congrArg Subtype.val ((psiEquiv m k hk).apply_symm_apply _)
  right_inv := fun ⟨i, π⟩ => by
    dsimp only
    have hinv : (psiEquiv m k hk).symm
        ⟨(psiEquiv m k hk (i, ⟨π.1, π.2.1, π.2.2.1⟩)).1,
          (psiEquiv m k hk (i, ⟨π.1, π.2.1, π.2.2.1⟩)).2.1,
          (psiEquiv m k hk (i, ⟨π.1, π.2.1, π.2.2.1⟩)).2.2⟩ =
        (i, ⟨π.1, π.2.1, π.2.2.1⟩) :=
      (psiEquiv m k hk).symm_apply_apply _
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change ((psiEquiv m k hk).symm _).1 = i
      exact congrArg Prod.fst hinv
    · change ((psiEquiv m k hk).symm _).2.1 = π.1
      exact congrArg (fun p => p.2.1) hinv

/-- Recurrence for `a_{n,k,r}` (`2 ≤ n`, `1 ≤ k`, `1 ≤ r`). -/
theorem jointRunRlMinCount_recurrence {n k r : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    jointRunRlMinCount n k r =
      jointRunRlMinCount (n - 1) k (r - 1) + (k - 1) * jointRunRlMinCount (n - 1) k r +
        (n - 2) * jointRunRlMinCount (n - 2) (k - 1) (r - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [jointRunRlMinCount_def]
  have hc12 : Fintype.card {π : Equiv.Perm (Fin (m + 2)) //
      IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r} =
      Fintype.card
        ({π : Equiv.Perm (Fin (m + 2)) // IsCaseOneRSP π ∧ runCount π = k ∧ rlMinCount π = r} ⊕
          {π : Equiv.Perm (Fin (m + 2)) //
            IsCaseTwoRSP π ∧ runCount π = k ∧ rlMinCount π = r}) :=
    Fintype.card_congr
      { toFun := fun ⟨π, hπ, hcnt, hrl⟩ =>
          if h1 : IsCaseOneRSP π then Sum.inl ⟨π, h1, hcnt, hrl⟩
          else Sum.inr ⟨π, (isCaseOneRSP_or_isCaseTwoRSP hπ).resolve_left h1, hcnt, hrl⟩
        invFun
          | Sum.inl x => ⟨x.1, (isCaseOneRSP_iff.1 x.2.1).1, x.2.2⟩
          | Sum.inr x => ⟨x.1, (isCaseTwoRSP_iff.1 x.2.1).1, x.2.2⟩
        left_inv := fun ⟨_, _, _, _⟩ => by dsimp only; split_ifs <;> rfl
        right_inv := by
          rintro (x | x) <;> dsimp only <;> split_ifs with h <;>
            first | rfl | exact absurd x.2.1 h |
              exact absurd h fun h1 => not_isCaseOneRSP_and_isCaseTwoRSP x.1 ⟨h1, x.2.1⟩ }
  have hcard := hc12.trans (Fintype.card_congr
    (Equiv.sumCongr (jointCase1Equiv m k r hk hr) (jointCase2Equiv m k r hk hr)))
  rw [hcard, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 from rfl, jointRunRlMinCount_def]


end

end Papers.arxiv_2101_07081
