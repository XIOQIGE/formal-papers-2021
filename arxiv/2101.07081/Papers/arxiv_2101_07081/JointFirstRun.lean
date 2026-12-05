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
public import Papers.arxiv_2101_07081.JointDistribution
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-!
# First-Run Block Decomposition for Joint Run and Right-to-Left Minima Counts

Formalizes Proposition 31 of Section 4.2: the first-run block decomposition identity
`a_{n+2,k,r} = a_{n+1,k,r-1} + ∑_{i=1}^n C(n, i) a_{n+1-i, k-1, r-1}` obtained by splitting
run-sorted permutations of `Fin (n + 2)` according to whether `0` and `1` lie in the same
initial run or `1` begins the second run at position `i + 1`.

## Main declarations

* `Papers.arxiv_2101_07081.jointRunRlMinCount_succ_succ_eq_sum`: first-run block decomposition
  identity.

## Source correspondence

* Section 4.2 (`MFPRSP.tex`, lines 353–361, `arXiv:2101.07081v2`): Proposition 31.

## Formalization notes

None.
-/

namespace Papers.arxiv_2101_07081

open Finset

public section

/-! ### Private Structural Helpers -/

private lemma zero_mem_runStarts' {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    (⟨0, hn⟩ : Fin n) ∈ runStarts π :=
  (mem_runStarts_iff).2 fun h => (Nat.not_lt_zero 0 h).elim

private lemma pred_lt_of_notMem_runStarts' {n : ℕ} (π : Equiv.Perm (Fin n)) {j : Fin n}
    (hj : j ∉ runStarts π) : ∃ _ : 0 < j.1, π ⟨j.1 - 1, by omega⟩ < π j := by
  rw [mem_runStarts_iff] at hj; push Not at hj; rcases hj with ⟨hpos, hle⟩
  exact ⟨hpos, lt_of_le_of_ne hle fun h => by
    have := congrArg Fin.val (π.injective h); dsimp at this; omega⟩

private lemma apply_lt_of_no_runStart' {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hno : ∀ k : Fin n, i < k → k ≤ j → k ∉ runStarts π) : π i < π j := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j.1 = i.1 + d + 1 :=
    ⟨j.1 - i.1 - 1, by have : i.1 < j.1 := hij; omega⟩
  induction d generalizing j with
  | zero => exact (Fin.ext (by dsimp; omega) : i = ⟨j.1 - 1, by omega⟩) ▸
      (pred_lt_of_notMem_runStarts' π (hno j hij le_rfl)).2
  | succ d ih =>
    let j' : Fin n := ⟨i.1 + d + 1, by omega⟩
    have hj'j : j' < j := by change i.1 + d + 1 < j.1; omega
    exact lt_trans (ih (by change i.1 < i.1 + d + 1; omega)
        (fun k hik hk => hno k hik (le_trans hk (le_of_lt hj'j))) rfl)
      ((Fin.ext (by dsimp [j']; omega) : j' = ⟨j.1 - 1, by omega⟩) ▸
        (pred_lt_of_notMem_runStarts' π (hno j hij le_rfl)).2)

private lemma apply_lt_of_mem_runStarts_lt' {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π)
    {s j : Fin n} (hs : s ∈ runStarts π) (hsj : s < j) : π s < π j := by
  set S := {t ∈ runStarts π | t ≤ j}
  have hSne : S.Nonempty := ⟨s, mem_filter.2 ⟨hs, le_of_lt hsj⟩⟩
  set t₀ := S.max' hSne; have ht₀ := max'_mem S hSne
  have ht₀_le : π t₀ ≤ π j := (eq_or_lt_of_le (mem_filter.1 ht₀).2).elim
    (fun h => le_of_eq (congrArg π h)) fun hlt => le_of_lt (apply_lt_of_no_runStart' π hlt
      fun k htk hkj hk => not_lt_of_ge (le_max' S k (mem_filter.2 ⟨hk, hkj⟩)) htk)
  rcases eq_or_lt_of_le (le_max' S s (mem_filter.2 ⟨hs, le_of_lt hsj⟩)) with hst₀ | hslt
  · exact apply_lt_of_no_runStart' π hsj fun k hsk hkj hk =>
      not_lt_of_ge (hst₀ ▸ le_max' S k (mem_filter.2 ⟨hk, hkj⟩)) hsk
  · exact lt_of_lt_of_le (isRunSorted_iff.1 hπ s hs t₀ (mem_filter.1 ht₀).1 hslt) ht₀_le

private lemma apply_zero_of_isRunSorted' {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsRunSorted π)
    (hn : 0 < n) : π ⟨0, hn⟩ = ⟨0, hn⟩ := by
  have h0 : π ⟨0, hn⟩ ∈ rlMin π := by
    rw [mem_rlMin_iff, π.symm_apply_apply]
    exact fun _ => apply_lt_of_mem_runStarts_lt' hπ (zero_mem_runStarts' hn π)
  rw [mem_rlMin_iff, π.symm_apply_apply] at h0; refine le_antisymm ?_ (Nat.zero_le _)
  rcases Nat.eq_zero_or_pos (π.symm ⟨0, hn⟩).1 with heq | hlt
  · exact le_of_eq ((congrArg π (Fin.ext heq)).symm.trans (π.apply_symm_apply _))
  · exact le_of_lt (by simpa using h0 (π.symm ⟨0, hn⟩) hlt)

/-! ### Case 1: `0` and `1` in the Same First Run -/

private noncomputable def sameFirstRunInv {n : ℕ} (π : Equiv.Perm (Fin (n + 2)))
    (hπ0 : π 0 = 0) : Equiv.Perm (Fin (n + 1)) where
  toFun j := (π j.succ).pred fun h => Fin.succ_ne_zero j (π.injective (h.trans hπ0.symm))
  invFun y := (π.symm y.succ).pred fun h => Fin.succ_ne_zero y
    (π.symm.injective (h.trans ((Equiv.symm_apply_eq π).2 hπ0.symm).symm))
  left_inv j := Fin.succ_injective _ <| by
    dsimp only; rw [Fin.succ_pred, Fin.succ_pred, π.symm_apply_apply]
  right_inv y := Fin.succ_injective _ <| by
    dsimp only; rw [Fin.succ_pred, Fin.succ_pred, π.apply_symm_apply]

private def sameFirstRunLift {n : ℕ} (π' : Equiv.Perm (Fin (n + 1))) :
    Equiv.Perm (Fin (n + 2)) where
  toFun := Fin.cases 0 fun j => (π' j).succ
  invFun := Fin.cases 0 fun y => (π'.symm y).succ
  left_inv := Fin.cases rfl fun j => by simp
  right_inv := Fin.cases rfl fun y => by simp

private lemma sameFirstRun_one_notMem_runStarts {n : ℕ} {π : Equiv.Perm (Fin (n + 2))}
    (h0 : π 0 = 0) (h1 : π 1 = 1) : (1 : Fin (n + 2)) ∉ runStarts π := fun hrs => by
  have hpos : 0 < (1 : Fin (n + 2)).1 := by change 0 < 1 % (n + 2); simp [Nat.mod_eq_of_lt]
  have hlt := gt_iff_lt.1 ((mem_runStarts_iff.1 hrs) hpos)
  have hprev : (⟨(1 : Fin (n + 2)).1 - 1, by omega⟩ : Fin (n + 2)) = 0 := Fin.ext (by simp)
  rw [hprev, h0, h1] at hlt
  exact lt_asymm (Fin.lt_def.2 (by change 0 < 1 % (n + 2); simp [Nat.mod_eq_of_lt])) hlt

private lemma sameFirstRun_stats {n : ℕ} {π : Equiv.Perm (Fin (n + 2))}
    {π' : Equiv.Perm (Fin (n + 1))} (h0 : π 0 = 0) (h1 : π 1 = 1)
    (h_apply : ∀ j : Fin (n + 1), (π' j).succ = π j.succ) :
    (IsRunSorted π ↔ IsRunSorted π') ∧
      runCount π = runCount π' ∧ rlMinCount π = rlMinCount π' + 1 := by
  have hsucc0 : ((0 : Fin (n + 1)).succ : Fin (n + 2)) = 1 := Fin.ext (by simp)
  have hπ'_0 : π' 0 = 0 := Fin.succ_injective _ (by rw [h_apply, hsucc0, h1])
  have hrs_iff : ∀ j : Fin (n + 1), 0 < j.1 → (j ∈ runStarts π' ↔ j.succ ∈ runStarts π) :=
    fun j hj => by
      rw [mem_runStarts_iff, mem_runStarts_iff]
      have hprev : (⟨j.succ.1 - 1, by omega⟩ : Fin (n + 2)) =
          (⟨j.1 - 1, by omega⟩ : Fin (n + 1)).succ := Fin.ext (by simp; omega)
      refine ⟨fun h _ => ?_, fun h _ => ?_⟩
      · rw [gt_iff_lt, hprev, ← h_apply, ← h_apply, Fin.succ_lt_succ_iff]
        exact gt_iff_lt.1 (h hj)
      · rw [gt_iff_lt, ← Fin.succ_lt_succ_iff, h_apply, h_apply, ← hprev]
        exact gt_iff_lt.1 (h (Nat.succ_pos j.1))
  have hrs_eq : runStarts π = insert 0 (((runStarts π').erase 0).image Fin.succ) := by
    ext x; cases x using Fin.cases with
    | zero => exact ⟨fun _ => mem_insert_self _ _, fun _ => zero_mem_runStarts' (Nat.succ_pos _) _⟩
    | succ j =>
      simp only [mem_insert, Fin.succ_ne_zero, mem_image, mem_erase, false_or, Fin.succ_inj,
        exists_eq_right]
      by_cases hj0 : j = 0
      · subst hj0; simp [hsucc0, sameFirstRun_one_notMem_runStarts h0 h1]
      · simp [hj0, hrs_iff j (Fin.pos_of_ne_zero hj0)]
  have hrl_eq : rlMin π = insert 0 ((rlMin π').image Fin.succ) := by
    ext x; cases x using Fin.cases with
    | zero =>
      simp only [mem_insert, mem_image, Fin.succ_ne_zero, and_false, exists_false, or_false,
        iff_true, mem_rlMin_iff, (Equiv.symm_apply_eq π).2 h0.symm]
      intro j hj; exact Fin.pos_of_ne_zero fun h =>
        (Fin.ne_of_gt hj) (π.injective (h.trans h0.symm))
    | succ y =>
      simp only [mem_insert, Fin.succ_ne_zero, mem_image, Fin.succ_inj, exists_eq_right,
        false_or, mem_rlMin_iff]
      have hsymm : π.symm y.succ = (π'.symm y).succ :=
        π.injective (by rw [π.apply_symm_apply, ← h_apply, π'.apply_symm_apply])
      rw [hsymm]; refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
      · rw [← Fin.succ_lt_succ_iff, h_apply]; exact h j.succ (Fin.succ_lt_succ_iff.2 hj)
      · rcases Fin.eq_succ_of_ne_zero (Fin.ne_of_gt (lt_trans (Fin.succ_pos _) hj)) with ⟨j', rfl⟩
        rw [← h_apply, Fin.succ_lt_succ_iff]; exact h j' (Fin.succ_lt_succ_iff.1 hj)
  have hrc : runCount π = runCount π' := by
    have h0mem : (0 : Fin (n + 1)) ∈ runStarts π' := zero_mem_runStarts' (Nat.succ_pos _) _
    have h := congrArg Finset.card hrs_eq
    rw [← runCount_def, card_insert_of_notMem (by simp),
      card_image_of_injective _ (Fin.succ_injective _), card_erase_of_mem h0mem,
      ← runCount_def] at h
    have hpos : 1 ≤ runCount π' := by rw [runCount_def]; exact card_pos.2 ⟨_, h0mem⟩
    omega
  have hrl : rlMinCount π = rlMinCount π' + 1 := by
    have h := congrArg Finset.card hrl_eq
    rw [← rlMinCount_def, card_insert_of_notMem (by simp),
      card_image_of_injective _ (Fin.succ_injective _), ← rlMinCount_def] at h
    exact h
  have hrs_iff_rs : IsRunSorted π ↔ IsRunSorted π' := by
    constructor
    · intro hπ; refine isRunSorted_iff.2 fun a ha b hb hab => ?_
      rcases eq_or_ne a 0 with rfl | ha0
      · rw [hπ'_0]; exact Fin.pos_of_ne_zero fun h =>
          (Fin.ne_of_gt hab) (π'.injective (h.trans hπ'_0.symm))
      · have has : a.succ ∈ runStarts π := (hrs_iff a (Fin.pos_of_ne_zero ha0)).1 ha
        have hbs : b.succ ∈ runStarts π :=
          (hrs_iff b (Nat.lt_trans (Fin.pos_of_ne_zero ha0) hab)).1 hb
        rw [← Fin.succ_lt_succ_iff, h_apply, h_apply]
        exact (isRunSorted_iff.1 hπ) _ has _ hbs (Fin.succ_lt_succ_iff.2 hab)
    · intro hπ'; refine isRunSorted_iff.2 fun a ha b hb hab => ?_
      rcases eq_or_ne a 0 with rfl | ha0
      · rw [h0]; exact Fin.pos_of_ne_zero fun h =>
          (Fin.ne_of_gt hab) (π.injective (h.trans h0.symm))
      · have hb0 : b ≠ 0 := Fin.ne_of_gt (lt_trans (Fin.pos_of_ne_zero ha0) hab)
        obtain ⟨a', rfl⟩ := Fin.eq_succ_of_ne_zero ha0
        obtain ⟨b', rfl⟩ := Fin.eq_succ_of_ne_zero hb0
        have ha1 : a' ≠ 0 := fun h => by
          subst h; exact sameFirstRun_one_notMem_runStarts h0 h1 (hsucc0 ▸ ha)
        have hb1 : b' ≠ 0 := fun h => by
          subst h; exact sameFirstRun_one_notMem_runStarts h0 h1 (hsucc0 ▸ hb)
        rw [← h_apply, ← h_apply, Fin.succ_lt_succ_iff]
        exact (isRunSorted_iff.1 hπ') a' ((hrs_iff a' (Fin.pos_of_ne_zero ha1)).2 ha) b'
          ((hrs_iff b' (Fin.pos_of_ne_zero hb1)).2 hb) (Fin.succ_lt_succ_iff.1 hab)
  exact ⟨hrs_iff_rs, hrc, hrl⟩

private lemma sameFirstRunInv_succ {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) (hπ0 : π 0 = 0)
    (j : Fin (n + 1)) : (sameFirstRunInv π hπ0 j).succ = π j.succ := by
  dsimp only [sameFirstRunInv, Equiv.coe_fn_mk]
  rw [Fin.succ_pred]

private lemma sameFirstRunLift_inv {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) (hπ0 : π 0 = 0) :
    sameFirstRunLift (sameFirstRunInv π hπ0) = π := by
  apply Equiv.ext; intro x
  cases x using Fin.cases with
  | zero => exact hπ0.symm
  | succ j => exact sameFirstRunInv_succ π hπ0 j

private lemma sameFirstRunLift_zero {n : ℕ} (π' : Equiv.Perm (Fin (n + 1))) :
    sameFirstRunLift π' 0 = 0 := by
  simp [sameFirstRunLift]

private lemma sameFirstRunInv_lift {n : ℕ} (π' : Equiv.Perm (Fin (n + 1))) :
    sameFirstRunInv (sameFirstRunLift π') (sameFirstRunLift_zero π') = π' := by
  apply Equiv.ext; intro j
  apply Fin.succ_injective
  rw [sameFirstRunInv_succ]
  simp [sameFirstRunLift]

private noncomputable def sameFirstRunEquiv (n k r : ℕ) (hr : r ≠ 0) :
    {π : Equiv.Perm (Fin (n + 2)) //
        IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r ∧ π 1 = 1} ≃
      {π' : Equiv.Perm (Fin (n + 1)) //
        IsRunSorted π' ∧ runCount π' = k ∧ rlMinCount π' = r - 1} where
  toFun := fun ⟨π, hπ, hcnt, hrl, hπ1⟩ =>
    have h0 := apply_zero_of_isRunSorted' hπ (Nat.succ_pos _)
    let π' := sameFirstRunInv π h0
    have hst := sameFirstRun_stats h0 hπ1 (sameFirstRunInv_succ π h0)
    have hrl_eq : rlMinCount π = rlMinCount π' + 1 := hst.2.2
    ⟨π', hst.1.1 hπ, hcnt ▸ hst.2.1.symm, by rw [hrl] at hrl_eq; omega⟩
  invFun := fun ⟨π', hπ', hcnt', hrl'⟩ =>
    have hπ'_0 : π' 0 = 0 := apply_zero_of_isRunSorted' hπ' (Nat.succ_pos _)
    let π := sameFirstRunLift π'
    have h0 : π 0 = 0 := sameFirstRunLift_zero π'
    have hsucc0 : ((0 : Fin (n + 1)).succ : Fin (n + 2)) = 1 := Fin.ext (by simp)
    have h1 : π 1 = 1 := by
      rw [← hsucc0]
      change Fin.cases (0 : Fin (n + 2)) (fun j => (π' j).succ) (Fin.succ 0) = Fin.succ 0
      rw [Fin.cases_succ, hπ'_0]
    have hst := sameFirstRun_stats h0 h1 (fun _ => rfl)
    have hrl_eq : rlMinCount π = rlMinCount π' + 1 := hst.2.2
    ⟨π, hst.1.2 hπ', hst.2.1.trans hcnt', by have := hr; rw [hrl_eq, hrl']; omega, h1⟩
  left_inv := fun ⟨π, hπ, _, _, _⟩ =>
    Subtype.ext (sameFirstRunLift_inv π (apply_zero_of_isRunSorted' hπ (Nat.succ_pos _)))
  right_inv := fun ⟨π', _, _, _⟩ => Subtype.ext (sameFirstRunInv_lift π')

private lemma sameFirstRun_card {n k r : ℕ} :
    Fintype.card {π : Equiv.Perm (Fin (n + 2)) //
        IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r ∧ π 1 = 1} =
      jointRunRlMinCount (n + 1) k (r - 1) := by
  by_cases hr : r = 0
  · subst hr
    rw [jointRunRlMinCount_eq_zero_of_out_of_bounds (Nat.succ_pos n)
      (Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl rfl)]
    rw [Fintype.card_eq_zero_iff]; refine ⟨fun ⟨π, hπ, _, hrl, _⟩ => ?_⟩
    have := (runCount_bounds_of_isRunSorted (by omega) hπ).1
    have := runCount_le_rlMinCount_of_isRunSorted hπ; omega
  rw [jointRunRlMinCount_def]
  exact Fintype.card_congr (sameFirstRunEquiv n k r hr)

/-! ### Case 2: `0` and `1` in Different Runs -/

private lemma eq_orderIsoOfFin_of_strictMono {α : Type*} [LinearOrder α] {i : ℕ}
    {S : Finset α} (hS : #S = i) (f : Fin i → α) (hf_mono : StrictMono f)
    (hf_mem : ∀ t, f t ∈ S) (t : Fin i) : f t = (S.orderIsoOfFin hS t).1 := by
  have himg : univ.image f = S := eq_of_subset_of_card_le
    (fun y hy => by rcases mem_image.1 hy with ⟨a, _, rfl⟩; exact hf_mem a)
    (by rw [card_image_of_injective _ hf_mono.injective, card_univ, Fintype.card_fin, hS])
  let g : Fin i → α := fun a => (S.orderIsoOfFin hS a).1
  have hg_mono : StrictMono g := fun _ _ h => (S.orderIsoOfFin hS).lt_iff_lt.2 h
  have hg_img : univ.image g = S := eq_of_subset_of_card_le
    (fun y hy => by rcases mem_image.1 hy with ⟨a, _, rfl⟩; exact (S.orderIsoOfFin hS a).2)
    (by rw [card_image_of_injective _ hg_mono.injective, card_univ, Fintype.card_fin, hS])
  obtain ⟨u, _, hu⟩ := mem_image.1 (hg_img.symm ▸ (hf_mem t))
  have hcard : ∀ (h : Fin i → α), StrictMono h → univ.image h = S →
      ∀ a : Fin i, #(S.filter (· < h a)) = a.1 := fun h hm hi a => by
    have heq : S.filter (· < h a) = (univ.filter (· < a)).image h := by
      ext y; simp only [mem_filter, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨hyS, hy⟩
        rcases mem_image.1 (hi.symm ▸ hyS) with ⟨b, _, rfl⟩
        exact ⟨b, hm.lt_iff_lt.1 hy, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨hi ▸ mem_image_of_mem h (mem_univ b), hm hb⟩
    rw [heq, card_image_of_injective _ hm.injective]
    have hc : (univ.filter (· < a)) = Finset.Iio a := by ext; simp
    rw [hc, Fin.card_Iio]
  have htu : t.1 = u.1 := by rw [← hcard f hf_mono himg t, ← hu, hcard g hg_mono hg_img u]
  exact hu.symm.trans (congrArg g (Fin.ext htu.symm))

private def complShiftFinset {n : ℕ} (S : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  insert 0 (Sᶜ.image Fin.succ)

private lemma card_complShiftFinset {n i : ℕ} {S : Finset (Fin n)} (hi : i ≤ n) (hS : #S = i) :
    #(complShiftFinset S) = n + 1 - i := by
  rw [complShiftFinset, card_insert_of_notMem (by simp),
    card_image_of_injective _ (Fin.succ_injective _), card_compl, Fintype.card_fin, hS]
  omega

private lemma orderIso_complShiftFinset_zero {n i : ℕ} {S : Finset (Fin n)} (hi : i ≤ n)
    (hS : #S = i) :
    ((complShiftFinset S).orderIsoOfFin (card_complShiftFinset hi hS) ⟨0, by omega⟩).1 = 0 := by
  let iso := (complShiftFinset S).orderIsoOfFin (card_complShiftFinset hi hS)
  have h0T : (0 : Fin (n + 1)) ∈ complShiftFinset S := mem_insert_self _ _
  refine le_antisymm ?_ (Nat.zero_le _)
  obtain ⟨q, hq⟩ := iso.surjective ⟨0, h0T⟩
  have hle := iso.monotone (Fin.le_def.2 (Nat.zero_le q.1) : (⟨0, by omega⟩ : Fin (n + 1 - i)) ≤ q)
  rw [hq] at hle; exact hle

private lemma prefix_notMem_runStarts {n i : ℕ} (hi : i ≤ n) {π : Equiv.Perm (Fin (n + 2))}
    (hπ : IsRunSorted π) (hp : π.symm 1 = ⟨i + 1, by omega⟩)
    (j : Fin (n + 2)) (hj0 : 0 < j.1) (hji : j.1 ≤ i) : j ∉ runStarts π := fun hrs => by
  have h0 : π 0 = 0 := apply_zero_of_isRunSorted' hπ (Nat.succ_pos _)
  have hp1 : π ⟨i + 1, by omega⟩ = 1 := by rw [← hp, π.apply_symm_apply]
  have hp_rs : (⟨i + 1, by omega⟩ : Fin (n + 2)) ∈ runStarts π :=
    (mem_runStarts_iff).2 fun _ => by
      rw [gt_iff_lt, hp1]
      have hprev_eq : (⟨(⟨i + 1, by omega⟩ : Fin (n + 2)).1 - 1, by omega⟩ : Fin (n + 2)) =
          ⟨i, by omega⟩ := Fin.ext (by simp)
      rw [hprev_eq]
      have hprev0 : (⟨i, by omega⟩ : Fin (n + 2)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hprev1 : (⟨i, by omega⟩ : Fin (n + 2)) ≠ ⟨i + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne0 : π ⟨i, by omega⟩ ≠ 0 := fun h => hprev0 (π.injective (h.trans h0.symm))
      have hne1 : π ⟨i, by omega⟩ ≠ 1 := fun h => hprev1 (π.injective (h.trans hp1.symm))
      have h0v : (π ⟨i, by omega⟩).1 ≠ 0 := fun h => hne0 (Fin.ext h)
      have h1v : (π ⟨i, by omega⟩).1 ≠ 1 := fun h =>
        hne1 (Fin.ext (by simp [h, Nat.mod_eq_of_lt (by omega : 1 < n + 2)]))
      have h1_val : (1 : Fin (n + 2)).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
      rw [Fin.lt_def, h1_val]; omega
  have hlt := (isRunSorted_iff.1 hπ) j hrs ⟨i + 1, by omega⟩ hp_rs
    (Fin.lt_def.2 (by dsimp; omega))
  rw [hp1] at hlt
  have h1_val : (1 : Fin (n + 2)).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
  have hj_lt : (π j).1 < 1 := h1_val ▸ (Fin.lt_def.1 hlt)
  exact Fin.ne_of_gt hj0 (π.injective ((Fin.ext (by dsimp; omega) : π j = 0).trans h0.symm))

private lemma prefix_strictMono_of_runSorted {n i : ℕ} (hi : i ≤ n)
    {π : Equiv.Perm (Fin (n + 2))} (hπ : IsRunSorted π) (hp : π.symm 1 = ⟨i + 1, by omega⟩)
    {a b : Fin (n + 2)} (hab : a < b) (hbi : b.1 ≤ i) : π a < π b :=
  apply_lt_of_no_runStart' _ hab fun z haz hzb =>
    prefix_notMem_runStarts hi hπ hp z (lt_of_le_of_lt (Nat.zero_le a.1) haz) (le_trans hzb hbi)

private noncomputable def diffFirstRunFwd {n i : ℕ} (hi : i ∈ Icc 1 n) (S : Finset (Fin n))
    (hS : #S = i) (π : Equiv.Perm (Fin (n + 2))) (h0 : π 0 = 0)
    (hp : π.symm 1 = ⟨i + 1, by have := (mem_Icc.1 hi).2; omega⟩)
    (hSf : univ.filter (fun x : Fin n => (π.symm x.succ.succ).1 ≤ i) = S) :
    Equiv.Perm (Fin (n + 1 - i)) :=
  have hi_b := mem_Icc.1 hi
  let T := complShiftFinset S
  let iso := T.orderIsoOfFin (card_complShiftFinset hi_b.2 hS)
  have hp1 : π ⟨i + 1, by omega⟩ = 1 := by rw [← hp, π.apply_symm_apply]
  have hsucc0 : ((0 : Fin (n + 1)).succ : Fin (n + 2)) = 1 := Fin.ext (by simp)
  have hmemT : ∀ q : Fin (n + 1 - i), ∃ hne : π ⟨i + 1 + q.1, by omega⟩ ≠ 0,
      (π ⟨i + 1 + q.1, by omega⟩).pred hne ∈ T := fun q => by
    have hne : π ⟨i + 1 + q.1, by omega⟩ ≠ 0 := fun h => by
      have := congrArg Fin.val (π.injective (h.trans h0.symm)); dsimp at this; omega
    refine ⟨hne, ?_⟩; rcases eq_or_ne q.1 0 with hq0 | hq0
    · have h1 : (π ⟨i + 1 + q.1, by omega⟩).pred hne = 0 := Fin.succ_injective _ (by
        rw [Fin.succ_pred, (Fin.ext (by dsimp; omega) :
          (⟨i + 1 + q.1, by omega⟩ : Fin (n + 2)) = ⟨i + 1, by omega⟩), hp1, hsucc0])
      rw [h1]; exact mem_insert_self _ _
    · have hne1 : (π ⟨i + 1 + q.1, by omega⟩).pred hne ≠ 0 := fun h => by
        have h1 : π ⟨i + 1 + q.1, by omega⟩ = 1 := by rw [← Fin.succ_pred _ hne, h, hsucc0]
        have := congrArg Fin.val (π.injective (h1.trans hp1.symm)); dsimp at this; omega
      obtain ⟨x, hx⟩ := Fin.eq_succ_of_ne_zero hne1
      rw [hx]; apply mem_insert_of_mem; apply mem_image_of_mem; rw [mem_compl, ← hSf]
      simp only [mem_filter, mem_univ, true_and, not_le]
      have hxs : x.succ.succ = π ⟨i + 1 + q.1, by omega⟩ := by rw [← hx, Fin.succ_pred]
      rw [hxs, π.symm_apply_apply]; dsimp; omega
  have hsymm_ge : ∀ z : Fin (n + 1 - i), i + 1 ≤ (π.symm (iso z).1.succ).1 := fun z => by
    rcases mem_insert.1 (iso z).2 with hz0 | hzS
    · have h1 : (iso z).1.succ = 1 := by rw [hz0, hsucc0]
      rw [h1, hp]
    · rcases mem_image.1 hzS with ⟨x, hx, hxz⟩
      rw [mem_compl, ← hSf] at hx; simp only [mem_filter, mem_univ, true_and, not_le] at hx
      have h2 : (iso z).1.succ = x.succ.succ := congrArg Fin.succ hxz.symm
      rw [h2]; exact hx
  { toFun := fun q => iso.symm ⟨(π ⟨i + 1 + q.1, by omega⟩).pred (hmemT q).1, (hmemT q).2⟩
    invFun := fun z => ⟨(π.symm (iso z).1.succ).1 - (i + 1), by omega⟩
    left_inv := fun q => by
      apply Fin.ext; dsimp only
      rw [congrArg Subtype.val (iso.apply_symm_apply _), Fin.succ_pred, π.symm_apply_apply]
      dsimp; omega
    right_inv := fun z => by
      have hz := hsymm_ge z
      have heq : (⟨i + 1 + ((π.symm (iso z).1.succ).1 - (i + 1)), by omega⟩ : Fin (n + 2)) =
          π.symm (iso z).1.succ := Fin.ext (by dsimp; omega)
      apply iso.injective
      dsimp only
      rw [iso.apply_symm_apply]
      apply Subtype.ext; apply Fin.succ_injective; dsimp only
      rw [Fin.succ_pred, heq, π.apply_symm_apply] }

private lemma diffFirstRunFwd_apply {n i : ℕ} (hi : i ∈ Icc 1 n) (S : Finset (Fin n))
    (hS : #S = i) (π : Equiv.Perm (Fin (n + 2))) (h0 : π 0 = 0)
    (hp : π.symm 1 = ⟨i + 1, by have := (mem_Icc.1 hi).2; omega⟩)
    (hSf : univ.filter (fun x : Fin n => (π.symm x.succ.succ).1 ≤ i) = S)
    (q : Fin (n + 1 - i)) :
    let hi_b := mem_Icc.1 hi
    let iso := (complShiftFinset S).orderIsoOfFin (card_complShiftFinset hi_b.2 hS)
    (iso (diffFirstRunFwd hi S hS π h0 hp hSf q)).1.succ =
      π ⟨i + 1 + q.1, by have := hi_b.2; omega⟩ := by
  dsimp only [diffFirstRunFwd]
  rw [Equiv.coe_fn_mk, OrderIso.apply_symm_apply, Fin.succ_pred]

private noncomputable def diffFirstRunBwdFun {n i : ℕ} (hi : i ∈ Icc 1 n) (S : Finset (Fin n))
    (hS : #S = i) (π' : Equiv.Perm (Fin (n + 1 - i))) (x : Fin (n + 2)) : Fin (n + 2) :=
  have hi_b := mem_Icc.1 hi
  let T := complShiftFinset S
  let iso := T.orderIsoOfFin (card_complShiftFinset hi_b.2 hS)
  let sIso := S.orderIsoOfFin hS
  if _ : x.1 = 0 then 0
  else if _ : x.1 ≤ i then (sIso ⟨x.1 - 1, by omega⟩).1.succ.succ
  else (iso (π' ⟨x.1 - (i + 1), by omega⟩)).1.succ

private noncomputable def diffFirstRunBwd {n i : ℕ} (hi : i ∈ Icc 1 n) (S : Finset (Fin n))
    (hS : #S = i) (π' : Equiv.Perm (Fin (n + 1 - i))) : Equiv.Perm (Fin (n + 2)) :=
  have hi_b := mem_Icc.1 hi
  let T := complShiftFinset S
  let iso := T.orderIsoOfFin (card_complShiftFinset hi_b.2 hS)
  let sIso := S.orderIsoOfFin hS
  have hf_inj : Function.Injective (diffFirstRunBwdFun hi S hS π') := fun a b hab => by
    dsimp only [diffFirstRunBwdFun] at hab
    split_ifs at hab with ha0 hai hb0 hbi hb0 hbi hb0 hbi
    · exact Fin.ext (by omega)
    · exact absurd hab (Fin.succ_ne_zero _).symm
    · exact absurd hab (Fin.succ_ne_zero _).symm
    · exact absurd hab (Fin.succ_ne_zero _)
    · have h1 := sIso.injective (Subtype.ext (Fin.succ_injective _ (Fin.succ_injective _ hab)))
      have h2 := congrArg Fin.val h1; dsimp at h2; exact Fin.ext (by omega)
    · have hx := (sIso ⟨a.1 - 1, by omega⟩).2
      have hy := (iso (π' ⟨b.1 - (i + 1), by omega⟩)).2
      rcases mem_insert.1 hy with hy0 | hyc
      · have h1 := Fin.succ_injective _ hab
        rw [hy0] at h1; exact absurd h1 (Fin.succ_ne_zero _)
      · rcases mem_image.1 hyc with ⟨y, hyc', hy_eq⟩
        have hy_mem : y ∈ Sᶜ := hyc'
        have heq := Fin.succ_injective _
          (Fin.succ_injective _ (hab.trans (congrArg Fin.succ hy_eq.symm)))
        exact absurd (heq ▸ hx) (mem_compl.1 hy_mem)
    · exact absurd hab (Fin.succ_ne_zero _)
    · have hx := (sIso ⟨b.1 - 1, by omega⟩).2
      have hy := (iso (π' ⟨a.1 - (i + 1), by omega⟩)).2
      rcases mem_insert.1 hy with hy0 | hyc
      · have h1 := Fin.succ_injective _ hab
        rw [hy0] at h1; exact absurd h1 (Fin.succ_ne_zero _).symm
      · rcases mem_image.1 hyc with ⟨y, hyc', hy_eq⟩
        have hy_mem : y ∈ Sᶜ := hyc'
        have heq := Fin.succ_injective _
          (Fin.succ_injective _ (hab.symm.trans (congrArg Fin.succ hy_eq.symm)))
        exact absurd (heq ▸ hx) (mem_compl.1 hy_mem)
    · have h1 := π'.injective (iso.injective (Subtype.ext (Fin.succ_injective _ hab)))
      have h2 := congrArg Fin.val h1; dsimp at h2; exact Fin.ext (by omega)
  Equiv.ofBijective (diffFirstRunBwdFun hi S hS π')
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hf_inj, rfl⟩)

private lemma diffFirstRunBwd_zero {n i : ℕ} (hi : i ∈ Icc 1 n) (S : Finset (Fin n))
    (hS : #S = i) (π' : Equiv.Perm (Fin (n + 1 - i))) :
    diffFirstRunBwd hi S hS π' 0 = 0 := by
  rw [diffFirstRunBwd, Equiv.ofBijective_apply]; rfl

private lemma diffFirstRunBwd_lt {n i : ℕ} (hi : i ∈ Icc 1 n) (S : Finset (Fin n))
    (hS : #S = i) (π' : Equiv.Perm (Fin (n + 1 - i))) (t : Fin i) :
    diffFirstRunBwd hi S hS π' ⟨t.1 + 1, by have := (mem_Icc.1 hi).2; omega⟩ =
      (S.orderIsoOfFin hS t).1.succ.succ := by
  rw [diffFirstRunBwd, Equiv.ofBijective_apply]; dsimp only [diffFirstRunBwdFun]
  rw [dite_eq_right (by omega), dite_eq_left (by have := t.2; omega)]
  exact congrArg (fun a : Fin i => (S.orderIsoOfFin hS a).1.succ.succ)
    (Fin.ext (Nat.add_sub_cancel t.1 1))

private lemma diffFirstRunBwd_ge {n i : ℕ} (hi : i ∈ Icc 1 n) (S : Finset (Fin n))
    (hS : #S = i) (π' : Equiv.Perm (Fin (n + 1 - i))) (q : Fin (n + 1 - i)) :
    let hi_b := mem_Icc.1 hi
    let iso := (complShiftFinset S).orderIsoOfFin (card_complShiftFinset hi_b.2 hS)
    diffFirstRunBwd hi S hS π' ⟨i + 1 + q.1, by have := hi_b.2; omega⟩ =
      (iso (π' q)).1.succ := by
  dsimp only [diffFirstRunBwd]
  rw [Equiv.ofBijective_apply]; dsimp only [diffFirstRunBwdFun]
  rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  exact congrArg (fun a : Fin (n + 1 - i) =>
    ((complShiftFinset S).orderIsoOfFin (card_complShiftFinset (mem_Icc.1 hi).2 hS)
      (π' a)).1.succ) (Fin.ext (by dsimp; omega))

private lemma diffFirstRun_tail_stats {n i : ℕ} (hi : i ∈ Icc 1 n) (S : Finset (Fin n))
    (hS : #S = i) {π : Equiv.Perm (Fin (n + 2))} {π' : Equiv.Perm (Fin (n + 1 - i))}
    (h0 : π 0 = 0) (hp : π.symm 1 = ⟨i + 1, by have := (mem_Icc.1 hi).2; omega⟩)
    (hpref_not : ∀ j : Fin (n + 2), 0 < j.1 → j.1 ≤ i → j ∉ runStarts π)
    (h_ge : ∀ q : Fin (n + 1 - i),
      ((complShiftFinset S).orderIsoOfFin (card_complShiftFinset (mem_Icc.1 hi).2 hS)
        (π' q)).1.succ = π ⟨i + 1 + q.1, by have := (mem_Icc.1 hi).2; omega⟩)
    (hπ'_0 : π' ⟨0, by have := (mem_Icc.1 hi).2; omega⟩ =
      ⟨0, by have := (mem_Icc.1 hi).2; omega⟩) :
    (IsRunSorted π ↔ IsRunSorted π') ∧
      runCount π = runCount π' + 1 ∧ rlMinCount π = rlMinCount π' + 1 := by
  have hi_b := mem_Icc.1 hi
  let T := complShiftFinset S
  let iso := T.orderIsoOfFin (card_complShiftFinset hi_b.2 hS)
  have hiso0 := orderIso_complShiftFinset_zero hi_b.2 hS
  have hp1 : π ⟨i + 1, by omega⟩ = 1 := by rw [← hp, π.apply_symm_apply]
  have hp_rs : (⟨i + 1, by omega⟩ : Fin (n + 2)) ∈ runStarts π :=
    (mem_runStarts_iff).2 fun _ => by
      rw [gt_iff_lt, hp1]
      have hprev_eq : (⟨(⟨i + 1, by omega⟩ : Fin (n + 2)).1 - 1, by omega⟩ : Fin (n + 2)) =
          ⟨i, by omega⟩ := Fin.ext (by simp)
      rw [hprev_eq]
      have hprev0 : (⟨i, by omega⟩ : Fin (n + 2)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hprev1 : (⟨i, by omega⟩ : Fin (n + 2)) ≠ ⟨i + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne0 : π ⟨i, by omega⟩ ≠ 0 := fun h => hprev0 (π.injective (h.trans h0.symm))
      have hne1 : π ⟨i, by omega⟩ ≠ 1 := fun h => hprev1 (π.injective (h.trans hp1.symm))
      have h0v : (π ⟨i, by omega⟩).1 ≠ 0 := fun h => hne0 (Fin.ext h)
      have h1v : (π ⟨i, by omega⟩).1 ≠ 1 := fun h =>
        hne1 (Fin.ext (by simp [h, Nat.mod_eq_of_lt (by omega : 1 < n + 2)]))
      have h1_val : (1 : Fin (n + 2)).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
      rw [Fin.lt_def, h1_val]; omega
  have hsymm_ge : ∀ z : Fin (n + 1 - i), i + 1 ≤ (π.symm (iso z).1.succ).1 := fun z => by
    have h := h_ge (π'.symm z)
    rw [π'.apply_symm_apply] at h
    rw [(Equiv.symm_apply_eq π).2 h]; dsimp; omega
  have hrs_iff : ∀ q : Fin (n + 1 - i), 0 < q.1 →
      (q ∈ runStarts π' ↔ (⟨i + 1 + q.1, by omega⟩ : Fin (n + 2)) ∈ runStarts π) :=
    fun q hq => by
      rw [mem_runStarts_iff, mem_runStarts_iff]
      have hprev : (⟨(i + 1 + q.1) - 1, by omega⟩ : Fin (n + 2)) =
          ⟨i + 1 + (q.1 - 1), by omega⟩ := Fin.ext (by dsimp; omega)
      refine ⟨fun h _ => ?_, fun h _ => ?_⟩
      · rw [gt_iff_lt, hprev, ← h_ge ⟨q.1 - 1, by omega⟩, ← h_ge q, Fin.succ_lt_succ_iff,
          Subtype.coe_lt_coe, iso.lt_iff_lt]
        exact gt_iff_lt.1 (h hq)
      · rw [gt_iff_lt, ← iso.lt_iff_lt, ← Subtype.coe_lt_coe, ← Fin.succ_lt_succ_iff,
          h_ge ⟨q.1 - 1, by omega⟩, h_ge q, ← hprev]
        exact gt_iff_lt.1 (h (by dsimp; omega))
  let emb : Fin (n + 1 - i) → Fin (n + 2) := fun q => ⟨i + 1 + q.1, by omega⟩
  have hemb_inj : Function.Injective emb := fun a b h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)
  have hrs_eq : runStarts π = insert 0 ((runStarts π').image emb) := by
    ext x; simp only [mem_insert, mem_image]
    by_cases hx0 : x = 0
    · subst hx0
      exact ⟨fun _ => Or.inl rfl, fun _ => zero_mem_runStarts' (Nat.succ_pos _) _⟩
    · have hx_pos : 0 < x.1 := Fin.pos_of_ne_zero hx0
      by_cases hxi : x.1 ≤ i
      · refine ⟨fun h => (hpref_not x hx_pos hxi h).elim, ?_⟩
        rintro (h | ⟨q, _, hq⟩)
        · exact (hx0 h).elim
        · have := congrArg Fin.val hq; dsimp [emb] at this; omega
      · let q : Fin (n + 1 - i) := ⟨x.1 - (i + 1), by omega⟩
        have hqx : emb q = x := Fin.ext (by dsimp [emb, q]; omega)
        rw [← hqx]
        refine ⟨fun h => Or.inr ⟨q, ?_, rfl⟩, ?_⟩
        · rcases eq_or_ne q.1 0 with hq0 | hq0
          · have hq_eq : q = ⟨0, by omega⟩ := Fin.ext hq0
            rw [hq_eq]; exact zero_mem_runStarts' (by omega) π'
          · exact (hrs_iff q (Nat.pos_of_ne_zero hq0)).2 h
        · rintro (h | ⟨q', hq', hqq'⟩)
          · exact (hx0 (hqx.symm.trans h)).elim
          · obtain rfl := hemb_inj hqq'
            rcases eq_or_ne q.1 0 with hq0 | hq0
            · have hemb_eq : emb q = ⟨i + 1, by omega⟩ := Fin.ext (by dsimp [emb]; omega)
              rw [hemb_eq]; exact hp_rs
            · exact (hrs_iff q (Nat.pos_of_ne_zero hq0)).1 hq'
  have hrc : runCount π = runCount π' + 1 := by
    have h0mem : (0 : Fin (n + 2)) ∉ (runStarts π').image emb := by
      intro hmem; rcases mem_image.1 hmem with ⟨q, _, hq⟩
      have := congrArg Fin.val hq; dsimp [emb] at this; omega
    have h := congrArg Finset.card hrs_eq
    rw [← runCount_def, card_insert_of_notMem h0mem, card_image_of_injective _ hemb_inj,
      ← runCount_def] at h
    exact h
  have hrl_eq : rlMin π = insert 0 ((rlMin π').image fun y => (iso y).1.succ) := by
    ext x; simp only [mem_insert, mem_image]
    by_cases hx0 : x = 0
    · subst hx0; refine ⟨fun _ => Or.inl rfl, fun _ => ?_⟩
      rw [mem_rlMin_iff, (Equiv.symm_apply_eq π).2 h0.symm]; intro j hj
      exact Fin.pos_of_ne_zero fun h => (Fin.ne_of_gt hj) (π.injective (h.trans h0.symm))
    · by_cases hxi : (π.symm x).1 ≤ i
      · refine ⟨fun hx_rl => ?_, ?_⟩
        · have hlt_idx : π.symm x < ⟨i + 1, by omega⟩ := Fin.lt_def.2 (by dsimp; omega)
          have hlt_val := (mem_rlMin_iff.1 hx_rl) ⟨i + 1, by omega⟩ hlt_idx
          rw [hp1] at hlt_val
          have h1v : (1 : Fin (n + 2)).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
          have hx_lt : x.1 < 1 := h1v ▸ (Fin.lt_def.1 hlt_val)
          exact (hx0 (Fin.ext (by dsimp; omega))).elim
        · rintro (rfl | ⟨y, _, hyx⟩)
          · exact (hx0 rfl).elim
          · have := hsymm_ge y; rw [hyx] at this; omega
      · let q : Fin (n + 1 - i) := ⟨(π.symm x).1 - (i + 1), by omega⟩
        have hqx : (⟨i + 1 + q.1, by omega⟩ : Fin (n + 2)) = π.symm x :=
          Fin.ext (by dsimp [q]; omega)
        have hx_eq : x = (iso (π' q)).1.succ := by rw [h_ge q, hqx, π.apply_symm_apply]
        have hpx : π.symm (iso (π' q)).1.succ = ⟨i + 1 + q.1, by omega⟩ := by
          rw [← hx_eq, ← hqx]
        rw [hx_eq]
        refine ⟨fun h => Or.inr ⟨π' q, ?_, rfl⟩, ?_⟩
        · rw [mem_rlMin_iff, π'.symm_apply_apply]; intro j hj
          rw [← iso.lt_iff_lt, ← Subtype.coe_lt_coe, ← Fin.succ_lt_succ_iff, h_ge q, h_ge j]
          rw [mem_rlMin_iff, hpx] at h; rw [← h_ge q]
          exact h ⟨i + 1 + j.1, by omega⟩
            (Fin.lt_def.2 (by dsimp; have : q.1 < j.1 := hj; omega))
        · rintro (h | ⟨y, hy, hy_eq⟩)
          · exact (Fin.succ_ne_zero _ h).elim
          · have hyq : y = π' q := iso.injective (Subtype.ext (Fin.succ_injective _ hy_eq))
            rw [hyq] at hy; rw [mem_rlMin_iff, π'.symm_apply_apply] at hy
            rw [mem_rlMin_iff, hpx]; intro j hj
            have hj_ge : i + 1 + q.1 < j.1 := by have := Fin.lt_def.1 hj; dsimp at this; omega
            let j' : Fin (n + 1 - i) := ⟨j.1 - (i + 1), by have := j.2; omega⟩
            have hj'_eq : (⟨i + 1 + j'.1, by omega⟩ : Fin (n + 2)) = j :=
              Fin.ext (by dsimp [j']; omega)
            rw [← hj'_eq, ← h_ge j']
            exact Fin.succ_lt_succ_iff.2
              (iso.lt_iff_lt.2 (hy j' (Fin.lt_def.2 (by dsimp [j']; omega))))
  have hrl : rlMinCount π = rlMinCount π' + 1 := by
    have h0mem : (0 : Fin (n + 2)) ∉ (rlMin π').image fun y => (iso y).1.succ := by
      intro hmem; rcases mem_image.1 hmem with ⟨y, _, hy⟩; exact Fin.succ_ne_zero _ hy
    have h := congrArg Finset.card hrl_eq
    rw [← rlMinCount_def, card_insert_of_notMem h0mem,
      card_image_of_injective _ (fun a b hab =>
        iso.injective (Subtype.ext (Fin.succ_injective _ hab))), ← rlMinCount_def] at h
    exact h
  have hrs_iff_rs : IsRunSorted π ↔ IsRunSorted π' := by
    constructor
    · intro hπ; refine isRunSorted_iff.2 fun a ha b hb hab => ?_
      rw [← iso.lt_iff_lt, ← Subtype.coe_lt_coe, ← Fin.succ_lt_succ_iff, h_ge a, h_ge b]
      have ha_rs : emb a ∈ runStarts π := hrs_eq ▸ mem_insert_of_mem (mem_image_of_mem _ ha)
      have hb_rs : emb b ∈ runStarts π := hrs_eq ▸ mem_insert_of_mem (mem_image_of_mem _ hb)
      exact (isRunSorted_iff.1 hπ) _ ha_rs _ hb_rs
        (Fin.lt_def.2 (by dsimp [emb]; have : a.1 < b.1 := hab; omega))
    · intro hπ'; refine isRunSorted_iff.2 fun a ha b hb hab => ?_
      rw [hrs_eq] at ha hb
      rcases mem_insert.1 ha with rfl | hma
      · rcases mem_insert.1 hb with rfl | hmb
        · exact (lt_irrefl _ hab).elim
        · rcases mem_image.1 hmb with ⟨qb, _, rfl⟩
          rw [h0, ← h_ge qb]; exact Fin.succ_pos _
      · rcases mem_image.1 hma with ⟨qa, hqa, rfl⟩
        rcases mem_insert.1 hb with rfl | hmb
        · exact absurd hab (not_lt_of_ge (Nat.zero_le _))
        · rcases mem_image.1 hmb with ⟨qb, hqb, rfl⟩
          rw [← h_ge qa, ← h_ge qb, Fin.succ_lt_succ_iff, Subtype.coe_lt_coe, iso.lt_iff_lt]
          exact (isRunSorted_iff.1 hπ') qa hqa qb hqb
            (Fin.lt_def.2 (by have := Fin.lt_def.1 hab; dsimp [emb] at this; omega))
  exact ⟨hrs_iff_rs, hrc, hrl⟩

private lemma diffFirstRunBwd_props {n k r i : ℕ} (hi : i ∈ Icc 1 n) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (S : Finset (Fin n)) (hS : #S = i) {π' : Equiv.Perm (Fin (n + 1 - i))}
    (hπ' : IsRunSorted π') (hcnt' : runCount π' = k - 1) (hrl' : rlMinCount π' = r - 1) :
    let π := diffFirstRunBwd hi S hS π'
    IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r ∧
      π.symm 1 = ⟨i + 1, by have := (mem_Icc.1 hi).2; omega⟩ ∧
      univ.filter (fun x : Fin n => (π.symm x.succ.succ).1 ≤ i) = S := by
  have hi_b := mem_Icc.1 hi
  let sIso := S.orderIsoOfFin hS
  let π := diffFirstRunBwd hi S hS π'
  have hπ0 : π 0 = 0 := diffFirstRunBwd_zero hi S hS π'
  have hπ'_0 : π' ⟨0, by omega⟩ = ⟨0, by omega⟩ := apply_zero_of_isRunSorted' hπ' (by omega)
  have hiso0 := orderIso_complShiftFinset_zero hi_b.2 hS
  have hp1 : π ⟨i + 1, by omega⟩ = 1 := by
    have h := diffFirstRunBwd_ge hi S hS π' ⟨0, by omega⟩
    dsimp only at h
    have hidx : (⟨i + 1 + (⟨0, by omega⟩ : Fin (n + 1 - i)).1, by omega⟩ : Fin (n + 2)) =
        ⟨i + 1, by omega⟩ := Fin.ext (by simp)
    rw [hidx, hπ'_0] at h
    exact h.trans (Fin.ext (by simp [hiso0, Nat.mod_eq_of_lt (by omega : 1 < n + 2)]))
  have hp : π.symm 1 = ⟨i + 1, by omega⟩ := (Equiv.symm_apply_eq π).2 hp1.symm
  have hSf : univ.filter (fun x : Fin n => (π.symm x.succ.succ).1 ≤ i) = S := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h => ?_, fun hx => ?_⟩
    · by_cases hx0 : (π.symm x.succ.succ).1 = 0
      · have : x.succ.succ = π 0 := by
          rw [← (Fin.ext hx0 : π.symm x.succ.succ = 0), π.apply_symm_apply]
        rw [hπ0] at this; exact absurd this (Fin.succ_ne_zero _)
      · have ht : (π.symm x.succ.succ).1 - 1 < i := by omega
        have hval := diffFirstRunBwd_lt hi S hS π' ⟨(π.symm x.succ.succ).1 - 1, ht⟩
        have hidx : (⟨(π.symm x.succ.succ).1 - 1 + 1, by omega⟩ : Fin (n + 2)) =
            π.symm x.succ.succ := Fin.ext (by dsimp; omega)
        change π ⟨(π.symm x.succ.succ).1 - 1 + 1, _⟩ = _ at hval
        rw [hidx, π.apply_symm_apply] at hval
        have heq := Fin.succ_injective _ (Fin.succ_injective _ hval)
        rw [heq]; exact ((S.orderIsoOfFin hS) _).2
    · obtain ⟨t, ht⟩ := sIso.surjective ⟨x, hx⟩
      have h1 := diffFirstRunBwd_lt hi S hS π' t; rw [ht] at h1
      change π ⟨t.1 + 1, _⟩ = x.succ.succ at h1
      have h2 : π.symm x.succ.succ = ⟨t.1 + 1, by omega⟩ := (Equiv.symm_apply_eq π).2 h1.symm
      rw [h2]; dsimp; omega
  have hpref_not : ∀ j : Fin (n + 2), 0 < j.1 → j.1 ≤ i → j ∉ runStarts π :=
    fun j hj0 hji hrs => by
      have hlt := gt_iff_lt.1 ((mem_runStarts_iff.1 hrs) hj0)
      rcases eq_or_ne j.1 1 with hj1 | hj1
      · have hj_eq : j = 1 := Fin.ext hj1
        have hprev_eq : (⟨j.1 - 1, by omega⟩ : Fin (n + 2)) = 0 := Fin.ext (by dsimp; omega)
        rw [hprev_eq, hπ0] at hlt
        exact absurd hlt (not_lt_of_ge (Nat.zero_le _))
      · have ht1 : j.1 - 1 < i := by omega
        have ht0 : j.1 - 2 < i := by omega
        have hj_eq : j = ⟨(j.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hprev_eq : (⟨j.1 - 1, by omega⟩ : Fin (n + 2)) = ⟨(j.1 - 2) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hv1 : π j = (sIso ⟨j.1 - 1, ht1⟩).1.succ.succ := by
          conv_lhs => rw [hj_eq]
          exact diffFirstRunBwd_lt hi S hS π' ⟨j.1 - 1, ht1⟩
        have hv0 : π ⟨j.1 - 1, by omega⟩ = (sIso ⟨j.1 - 2, ht0⟩).1.succ.succ := by
          conv_lhs => rw [hprev_eq]
          exact diffFirstRunBwd_lt hi S hS π' ⟨j.1 - 2, ht0⟩
        rw [hv1, hv0] at hlt
        have hmono := sIso.lt_iff_lt.2 (Fin.lt_def.2 (by dsimp; omega) :
          (⟨j.1 - 2, ht0⟩ : Fin i) < ⟨j.1 - 1, ht1⟩)
        exact lt_asymm hlt (Fin.succ_lt_succ_iff.2 (Fin.succ_lt_succ_iff.2 hmono))
  have hst := diffFirstRun_tail_stats hi S hS hπ0 hp hpref_not
    (fun q => (diffFirstRunBwd_ge hi S hS π' q).symm) hπ'_0
  exact ⟨hst.1.2 hπ', by rw [hst.2.1, hcnt']; omega, by rw [hst.2.2, hrl']; omega, hp, hSf⟩

private noncomputable def diffFirstRunToFun {n k r i : ℕ} (hi : i ∈ Icc 1 n)
    (S : Finset (Fin n)) (hS : #S = i)
    (x : {π : Equiv.Perm (Fin (n + 2)) //
        IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r ∧
          π.symm 1 = ⟨i + 1, by have := (mem_Icc.1 hi).2; omega⟩ ∧
          univ.filter (fun x : Fin n => (π.symm x.succ.succ).1 ≤ i) = S}) :
    {π' : Equiv.Perm (Fin (n + 1 - i)) //
      IsRunSorted π' ∧ runCount π' = k - 1 ∧ rlMinCount π' = r - 1} :=
  let ⟨π, hπ, hcnt, hrl, hp, hSf⟩ := x
  have ⟨_, hin⟩ := mem_Icc.1 hi
  let iso := (complShiftFinset S).orderIsoOfFin (card_complShiftFinset hin hS)
  have hiso0 := orderIso_complShiftFinset_zero hin hS
  have h0 := apply_zero_of_isRunSorted' hπ (Nat.succ_pos _)
  have hp1 : π ⟨i + 1, by omega⟩ = 1 := by rw [← hp, π.apply_symm_apply]
  let π' := diffFirstRunFwd hi S hS π h0 hp hSf
  have hπ'_0 : π' ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
    apply iso.injective; apply Subtype.ext; apply Fin.ext; rw [hiso0]
    apply Nat.succ_injective
    have h1 := congrArg Fin.val (diffFirstRunFwd_apply hi S hS π h0 hp hSf ⟨0, by omega⟩)
    have hidx : (⟨i + 1 + (⟨0, by omega⟩ : Fin (n + 1 - i)).1, by dsimp; omega⟩ : Fin (n + 2)) =
        ⟨i + 1, by omega⟩ := Fin.ext (by simp)
    rw [hidx, hp1] at h1
    have h1v : (1 : Fin (n + 2)).1 = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
    exact h1.trans h1v
  have hst := diffFirstRun_tail_stats hi S hS h0 hp (prefix_notMem_runStarts hin hπ hp)
    (diffFirstRunFwd_apply hi S hS π h0 hp hSf) hπ'_0
  ⟨π', hst.1.1 hπ, Nat.eq_sub_of_add_eq (hst.2.1.symm.trans hcnt),
    Nat.eq_sub_of_add_eq (hst.2.2.symm.trans hrl)⟩

private lemma diffFirstRun_left_inv {n i : ℕ} (hi : i ∈ Icc 1 n)
    (S : Finset (Fin n)) (hS : #S = i)
    (π : Equiv.Perm (Fin (n + 2))) (hπ : IsRunSorted π)
    (hp : π.symm 1 = ⟨i + 1, by have := (mem_Icc.1 hi).2; omega⟩)
    (hSf : univ.filter (fun x : Fin n => (π.symm x.succ.succ).1 ≤ i) = S) :
    let h0 : π 0 = 0 := apply_zero_of_isRunSorted' hπ (Nat.succ_pos _)
    diffFirstRunBwd hi S hS (diffFirstRunFwd hi S hS π h0 hp hSf) = π := by
  have hi_b := mem_Icc.1 hi
  have h0 : π 0 = 0 := apply_zero_of_isRunSorted' hπ (Nat.succ_pos _)
  have hp1 : π ⟨i + 1, by omega⟩ = 1 := by rw [← hp, π.apply_symm_apply]
  apply Equiv.ext; intro x
  by_cases hx0 : x.1 = 0
  · have hx_eq : x = 0 := Fin.ext hx0
    rw [hx_eq, h0]; exact diffFirstRunBwd_zero hi S hS _
  · by_cases hxi : x.1 ≤ i
    · let f₁ : Fin i → Fin n := fun t =>
        ((π ⟨t.1 + 1, by omega⟩).pred fun h => by
          have := congrArg Fin.val (π.injective (h.trans h0.symm)); dsimp at this; omega).pred
          fun h => by
            have h1 : π ⟨t.1 + 1, by omega⟩ = 1 := by
              have := congrArg Fin.succ h; rw [Fin.succ_pred] at this
              exact this.trans (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 2)]))
            have := congrArg Fin.val (π.injective (h1.trans hp1.symm)); dsimp at this; omega
      have hf₁_mono : StrictMono f₁ := fun a b hab => by
        rw [← Fin.succ_lt_succ_iff, ← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred,
          Fin.succ_pred, Fin.succ_pred]
        exact prefix_strictMono_of_runSorted hi_b.2 hπ hp
          (Fin.lt_def.2 (by have : a.1 < b.1 := hab; dsimp; omega)) (by dsimp; omega)
      have hf₁_mem : ∀ t : Fin i, f₁ t ∈ S := fun t => by
        rw [← hSf, mem_filter]; refine ⟨mem_univ _, ?_⟩
        have hval : (f₁ t).succ.succ = π ⟨t.1 + 1, by omega⟩ := by
          dsimp [f₁]; rw [Fin.succ_pred, Fin.succ_pred]
        rw [hval, π.symm_apply_apply]; dsimp; omega
      have heq := eq_orderIsoOfFin_of_strictMono hS f₁ hf₁_mono hf₁_mem ⟨x.1 - 1, by omega⟩
      have hval := congrArg (fun a : Fin n => a.succ.succ) heq
      dsimp [f₁] at hval; rw [Fin.succ_pred, Fin.succ_pred] at hval
      have hx_eq : (⟨(x.1 - 1) + 1, by omega⟩ : Fin (n + 2)) = x := Fin.ext (by dsimp; omega)
      rw [hx_eq] at hval
      have hbwd := diffFirstRunBwd_lt hi S hS
        (diffFirstRunFwd hi S hS π h0 hp hSf) ⟨x.1 - 1, by omega⟩
      rw [hx_eq] at hbwd
      exact hbwd.trans hval.symm
    · let q : Fin (n + 1 - i) := ⟨x.1 - (i + 1), by omega⟩
      have hqx : (⟨i + 1 + q.1, by omega⟩ : Fin (n + 2)) = x :=
        Fin.ext (by dsimp [q]; omega)
      have hbwd :=
        diffFirstRunBwd_ge hi S hS (diffFirstRunFwd hi S hS π h0 hp hSf) q
      have hfwd := diffFirstRunFwd_apply hi S hS π h0 hp hSf q
      dsimp only at hbwd hfwd
      rw [hqx] at hbwd hfwd
      exact hbwd.trans hfwd

private noncomputable def diffFirstRunInvFun {n k r i : ℕ} (hi : i ∈ Icc 1 n) (hk : 1 ≤ k)
    (hr : 1 ≤ r) (S : Finset (Fin n)) (hS : #S = i) :
    {π' : Equiv.Perm (Fin (n + 1 - i)) //
        IsRunSorted π' ∧ runCount π' = k - 1 ∧ rlMinCount π' = r - 1} →
      {π : Equiv.Perm (Fin (n + 2)) //
        IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r ∧
          π.symm 1 = ⟨i + 1, by have := (mem_Icc.1 hi).2; omega⟩ ∧
          univ.filter (fun x : Fin n => (π.symm x.succ.succ).1 ≤ i) = S} :=
  fun ⟨π', hπ', hcnt', hrl'⟩ =>
    have hprops := diffFirstRunBwd_props hi hk hr S hS hπ' hcnt' hrl'
    ⟨diffFirstRunBwd hi S hS π', hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1,
      hprops.2.2.2.2⟩

private lemma diffFirstRun_right_inv {n k r i : ℕ} (hi : i ∈ Icc 1 n) (hk : 1 ≤ k)
    (hr : 1 ≤ r) (S : Finset (Fin n)) (hS : #S = i)
    (π' : Equiv.Perm (Fin (n + 1 - i))) (hπ' : IsRunSorted π')
    (hcnt' : runCount π' = k - 1) (hrl' : rlMinCount π' = r - 1) :
    (diffFirstRunToFun hi S hS
      (diffFirstRunInvFun hi hk hr S hS ⟨π', hπ', hcnt', hrl'⟩)).1 = π' := by
  have hi_b := mem_Icc.1 hi
  let iso := (complShiftFinset S).orderIsoOfFin (card_complShiftFinset hi_b.2 hS)
  have hprops := diffFirstRunBwd_props hi hk hr S hS hπ' hcnt' hrl'
  apply Equiv.ext; intro q
  apply iso.injective; apply Subtype.ext; apply Fin.succ_injective
  have hfwd := diffFirstRunFwd_apply hi S hS (diffFirstRunBwd hi S hS π')
    (diffFirstRunBwd_zero hi S hS π') hprops.2.2.2.1 hprops.2.2.2.2 q
  exact hfwd.trans (diffFirstRunBwd_ge hi S hS π' q)

private noncomputable def diffFirstRunEquiv {n k r i : ℕ} (hi : i ∈ Icc 1 n) (hk : 1 ≤ k)
    (hr : 1 ≤ r) (S : Finset (Fin n)) (hS : #S = i) :
    {π : Equiv.Perm (Fin (n + 2)) //
        IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r ∧
          π.symm 1 = ⟨i + 1, by have := (mem_Icc.1 hi).2; omega⟩ ∧
          univ.filter (fun x : Fin n => (π.symm x.succ.succ).1 ≤ i) = S} ≃
      {π' : Equiv.Perm (Fin (n + 1 - i)) //
        IsRunSorted π' ∧ runCount π' = k - 1 ∧ rlMinCount π' = r - 1} where
  toFun := diffFirstRunToFun hi S hS
  invFun := diffFirstRunInvFun hi hk hr S hS
  left_inv := fun ⟨π, hπ, _, _, hp, hSf⟩ =>
    Subtype.ext (diffFirstRun_left_inv hi S hS π hπ hp hSf)
  right_inv := fun ⟨π', hπ', hcnt', hrl'⟩ =>
    Subtype.ext (diffFirstRun_right_inv hi hk hr S hS π' hπ' hcnt' hrl')

private lemma diffFirstRun_card {n k r i : ℕ} (hi : i ∈ Icc 1 n) (hk : 1 ≤ k) (hr : 1 ≤ r)
    (S : Finset (Fin n)) (hS : #S = i) :
    Fintype.card {π : Equiv.Perm (Fin (n + 2)) //
        IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r ∧
          π.symm 1 = ⟨i + 1, by have := (mem_Icc.1 hi).2; omega⟩ ∧
          univ.filter (fun x : Fin n => (π.symm x.succ.succ).1 ≤ i) = S} =
      jointRunRlMinCount (n + 1 - i) (k - 1) (r - 1) := by
  rw [jointRunRlMinCount_def]
  exact Fintype.card_congr (diffFirstRunEquiv hi hk hr S hS)

private def firstRunPos {n : ℕ} (π : Equiv.Perm (Fin (n + 2))) : ℕ :=
  (π.symm 1).1 - 1

private def firstRunPrefixSet (n : ℕ) (π : Equiv.Perm (Fin (n + 2))) : Finset (Fin n) :=
  univ.filter fun x : Fin n => (π.symm x.succ.succ).1 ≤ firstRunPos π

private lemma firstRunPos_mem_Icc {n : ℕ} {π : Equiv.Perm (Fin (n + 2))} (hπ : IsRunSorted π)
    (hπ1 : π 1 ≠ 1) : firstRunPos π ∈ Icc 1 n := by
  have h0 : π 0 = 0 := apply_zero_of_isRunSorted' hπ (Nat.succ_pos _)
  have hp_ne0 : (π.symm 1).1 ≠ 0 := fun h => by
    have := congrArg π (Fin.ext h : π.symm 1 = 0)
    rw [π.apply_symm_apply, h0] at this; exact Fin.zero_ne_one this.symm
  have hp_ne1 : (π.symm 1).1 ≠ 1 := fun h => by
    have h1v : (1 : Fin (n + 2)).1 = 1 := by simp
    have hsymm : π.symm 1 = 1 := Fin.ext (h.trans h1v.symm)
    have hp1 := congrArg π hsymm
    rw [π.apply_symm_apply] at hp1
    exact hπ1 hp1.symm
  have hp_lt := (π.symm 1).2
  rw [mem_Icc, firstRunPos]; omega

private lemma symm_one_eq_succ_firstRunPos {n : ℕ} {π : Equiv.Perm (Fin (n + 2))}
    (hi : firstRunPos π ∈ Icc 1 n) (hπ : IsRunSorted π) :
    π.symm 1 = ⟨firstRunPos π + 1, by have := (mem_Icc.1 hi).2; omega⟩ := by
  have h0 : π 0 = 0 := apply_zero_of_isRunSorted' hπ (Nat.succ_pos _)
  have hp_ne0 : (π.symm 1).1 ≠ 0 := fun h => by
    have := congrArg π (Fin.ext h : π.symm 1 = 0)
    rw [π.apply_symm_apply, h0] at this; exact Fin.zero_ne_one this.symm
  exact Fin.ext (by dsimp [firstRunPos]; omega)

private lemma card_firstRunPrefixSet {n : ℕ} {π : Equiv.Perm (Fin (n + 2))} (hπ : IsRunSorted π)
    (hπ1 : π 1 ≠ 1) : #(firstRunPrefixSet n π) = firstRunPos π := by
  have h0 : π 0 = 0 := apply_zero_of_isRunSorted' hπ (Nat.succ_pos _)
  have hi := firstRunPos_mem_Icc hπ hπ1
  have hp_eq := symm_one_eq_succ_firstRunPos hi hπ
  let i := firstRunPos π
  let f : Fin i → Fin n := fun t =>
    ((π ⟨t.1 + 1, by have := (mem_Icc.1 hi).2; omega⟩).pred fun h => by
      have := congrArg Fin.val (π.injective (h.trans h0.symm)); dsimp at this; omega).pred
      fun h => by
        have h1 : π ⟨t.1 + 1, by have := (mem_Icc.1 hi).2; omega⟩ = 1 := by
          have := congrArg Fin.succ h; rw [Fin.succ_pred] at this
          exact this.trans (Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < n + 2)]))
        have h2 : (1 : Fin (n + 2)) = π ⟨i + 1, by have := (mem_Icc.1 hi).2; omega⟩ := by
          rw [← hp_eq, π.apply_symm_apply]
        have := congrArg Fin.val (π.injective (h1.trans h2)); dsimp at this; omega
  have hf_inj : Function.Injective f := fun a b hab => by
    have h1 := congrArg (fun x : Fin n => x.succ.succ) hab
    dsimp [f] at h1; rw [Fin.succ_pred, Fin.succ_pred, Fin.succ_pred, Fin.succ_pred] at h1
    have h2 := congrArg Fin.val (π.injective h1); dsimp at h2; exact Fin.ext (by omega)
  have himg : univ.image f = firstRunPrefixSet n π := by
    ext x; simp only [firstRunPrefixSet, mem_image, mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨t, ht⟩ => ?_, fun hx => ?_⟩
    · have hval : (f t).succ.succ = π ⟨t.1 + 1, by have := (mem_Icc.1 hi).2; omega⟩ := by
        dsimp [f]; rw [Fin.succ_pred, Fin.succ_pred]
      rw [← ht, hval, π.symm_apply_apply]; dsimp; omega
    · have hne0 : (π.symm x.succ.succ).1 ≠ 0 := fun h => by
        have := congrArg π (Fin.ext h : π.symm x.succ.succ = 0)
        rw [π.apply_symm_apply, h0] at this; exact Fin.succ_ne_zero _ this
      refine ⟨⟨(π.symm x.succ.succ).1 - 1, by omega⟩, ?_⟩
      apply Fin.succ_injective; apply Fin.succ_injective
      dsimp [f]; rw [Fin.succ_pred, Fin.succ_pred]
      have heq : (⟨(π.symm x.succ.succ).1 - 1 + 1, by omega⟩ : Fin (n + 2)) =
          π.symm x.succ.succ := Fin.ext (by dsimp; omega)
      rw [heq, π.apply_symm_apply]
  rw [← himg, card_image_of_injective _ hf_inj, card_univ, Fintype.card_fin]

private lemma splitP1_ext {n k r : ℕ}
    {i₁ i₂ : {i : ℕ // i ∈ Icc 1 n}} (hi : i₁.1 = i₂.1)
    {S₁ : {S : Finset (Fin n) // #S = i₁.1}} {S₂ : {S : Finset (Fin n) // #S = i₂.1}}
    (hS : S₁.1 = S₂.1)
    {π₁ π₂ : Equiv.Perm (Fin (n + 2))} (hπ : π₁ = π₂)
    {p₁ : IsRunSorted π₁ ∧ runCount π₁ = k ∧ rlMinCount π₁ = r ∧
      π₁.symm 1 = ⟨i₁.1 + 1, by have := (mem_Icc.1 i₁.2).2; omega⟩ ∧
      univ.filter (fun x : Fin n => (π₁.symm x.succ.succ).1 ≤ i₁.1) = S₁.1}
    {p₂ : IsRunSorted π₂ ∧ runCount π₂ = k ∧ rlMinCount π₂ = r ∧
      π₂.symm 1 = ⟨i₂.1 + 1, by have := (mem_Icc.1 i₂.2).2; omega⟩ ∧
      univ.filter (fun x : Fin n => (π₂.symm x.succ.succ).1 ≤ i₂.1) = S₂.1} :
    (⟨i₁, S₁, π₁, p₁⟩ :
      Σ (i : {i : ℕ // i ∈ Icc 1 n}) (S : {S : Finset (Fin n) // #S = i.1}),
        {π : Equiv.Perm (Fin (n + 2)) // IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r ∧
          π.symm 1 = ⟨i.1 + 1, by have := (mem_Icc.1 i.2).2; omega⟩ ∧
          univ.filter (fun x : Fin n => (π.symm x.succ.succ).1 ≤ i.1) = S.1}) =
      ⟨i₂, S₂, π₂, p₂⟩ := by
  rcases i₁ with ⟨i₁, hi₁⟩; rcases i₂ with ⟨i₂, hi₂⟩; dsimp at hi; subst hi
  rcases S₁ with ⟨S₁, hS₁⟩; rcases S₂ with ⟨S₂, hS₂⟩; dsimp at hS; subst hS
  subst hπ; rfl

private noncomputable def splitFirstRunToFun (n k r : ℕ) :
    {π : Equiv.Perm (Fin (n + 2)) // IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r} →
      ({π : Equiv.Perm (Fin (n + 2)) //
          IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r ∧ π 1 = 1} ⊕
        Σ (i : {i : ℕ // i ∈ Icc 1 n}) (S : {S : Finset (Fin n) // #S = i.1}),
          {π : Equiv.Perm (Fin (n + 2)) // IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r ∧
            π.symm 1 = ⟨i.1 + 1, by have := (mem_Icc.1 i.2).2; omega⟩ ∧
            univ.filter (fun x : Fin n => (π.symm x.succ.succ).1 ≤ i.1) = S.1})
  | ⟨π, hπ, hcnt, hrl⟩ =>
    if hπ1 : π 1 = 1 then Sum.inl ⟨π, hπ, hcnt, hrl, hπ1⟩
    else
      have hi := firstRunPos_mem_Icc hπ hπ1
      Sum.inr ⟨⟨firstRunPos π, hi⟩,
        ⟨firstRunPrefixSet n π, card_firstRunPrefixSet hπ hπ1⟩,
        π, hπ, hcnt, hrl, symm_one_eq_succ_firstRunPos hi hπ, rfl⟩

private def splitFirstRunInvFun (n k r : ℕ) :
    ({π : Equiv.Perm (Fin (n + 2)) //
        IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r ∧ π 1 = 1} ⊕
      Σ (i : {i : ℕ // i ∈ Icc 1 n}) (S : {S : Finset (Fin n) // #S = i.1}),
        {π : Equiv.Perm (Fin (n + 2)) // IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r ∧
          π.symm 1 = ⟨i.1 + 1, by have := (mem_Icc.1 i.2).2; omega⟩ ∧
          univ.filter (fun x : Fin n => (π.symm x.succ.succ).1 ≤ i.1) = S.1}) →
      {π : Equiv.Perm (Fin (n + 2)) // IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r}
  | Sum.inl x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩
  | Sum.inr x => ⟨x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1⟩

private lemma splitFirstRun_left_inv (n k r : ℕ)
    (x : {π : Equiv.Perm (Fin (n + 2)) // IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r}) :
    splitFirstRunInvFun n k r (splitFirstRunToFun n k r x) = x := by
  rcases x with ⟨π, hπ, hcnt, hrl⟩
  dsimp only [splitFirstRunToFun]
  by_cases h : π 1 = 1
  · rw [dite_eq_left h]; rfl
  · rw [dite_eq_right h]; rfl

private lemma splitFirstRun_right_inv (n k r : ℕ)
    (y : {π : Equiv.Perm (Fin (n + 2)) //
        IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r ∧ π 1 = 1} ⊕
      Σ (i : {i : ℕ // i ∈ Icc 1 n}) (S : {S : Finset (Fin n) // #S = i.1}),
        {π : Equiv.Perm (Fin (n + 2)) // IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r ∧
          π.symm 1 = ⟨i.1 + 1, by have := (mem_Icc.1 i.2).2; omega⟩ ∧
          univ.filter (fun x : Fin n => (π.symm x.succ.succ).1 ≤ i.1) = S.1}) :
    splitFirstRunToFun n k r (splitFirstRunInvFun n k r y) = y := by
  rcases y with x | ⟨⟨i, hi⟩, ⟨S, hS⟩, π, hπ, hcnt, hrl, hp, hSf⟩
  · dsimp only [splitFirstRunInvFun, splitFirstRunToFun]
    rw [dite_eq_left x.2.2.2.2]
  · dsimp only [splitFirstRunInvFun, splitFirstRunToFun]
    have hπ1 : π 1 ≠ 1 := fun h => by
      have hsym := (Equiv.symm_apply_eq π).2 h.symm
      have hval := congrArg Fin.val (hsym.symm.trans hp)
      dsimp at hval
      have h1m : 1 % (n + 2) ≤ 1 := Nat.mod_le _ _
      have := (mem_Icc.1 hi).1; omega
    rw [dite_eq_right hπ1]
    refine congrArg Sum.inr (splitP1_ext ?_ ?_ rfl)
    · dsimp [firstRunPos]; rw [hp]; rfl
    · simp only [firstRunPrefixSet, firstRunPos, hp]; exact hSf

private noncomputable def splitFirstRunEquiv (n k r : ℕ) :
    {π : Equiv.Perm (Fin (n + 2)) // IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r} ≃
      ({π : Equiv.Perm (Fin (n + 2)) //
          IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r ∧ π 1 = 1} ⊕
        Σ (i : {i : ℕ // i ∈ Icc 1 n}) (S : {S : Finset (Fin n) // #S = i.1}),
          {π : Equiv.Perm (Fin (n + 2)) // IsRunSorted π ∧ runCount π = k ∧ rlMinCount π = r ∧
            π.symm 1 = ⟨i.1 + 1, by have := (mem_Icc.1 i.2).2; omega⟩ ∧
            univ.filter (fun x : Fin n => (π.symm x.succ.succ).1 ≤ i.1) = S.1}) where
  toFun := splitFirstRunToFun n k r
  invFun := splitFirstRunInvFun n k r
  left_inv := splitFirstRun_left_inv n k r
  right_inv := splitFirstRun_right_inv n k r

/-- First-run decomposition identity for `a_{n+2,k,r}` (`1 ≤ k`, `1 ≤ r`). -/
theorem jointRunRlMinCount_succ_succ_eq_sum (n k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    jointRunRlMinCount (n + 2) k r =
      jointRunRlMinCount (n + 1) k (r - 1) +
        ∑ i ∈ Icc 1 n, n.choose i * jointRunRlMinCount (n + 1 - i) (k - 1) (r - 1) := by
  rw [jointRunRlMinCount_def]
  have hsum := Fintype.card_congr (splitFirstRunEquiv n k r)
  rw [hsum, Fintype.card_sum, sameFirstRun_card]; congr 1
  rw [Fintype.card_sigma]
  trans ∑ i : ↑(Icc 1 n), n.choose i.1 * jointRunRlMinCount (n + 1 - i.1) (k - 1) (r - 1)
  · refine sum_congr rfl fun i _ => ?_
    rw [Fintype.card_sigma]
    have hconst : ∀ S : {S : Finset (Fin n) // #S = i.1},
        Fintype.card {π : Equiv.Perm (Fin (n + 2)) // IsRunSorted π ∧ runCount π = k ∧
          rlMinCount π = r ∧ π.symm 1 = ⟨i.1 + 1, by have := (mem_Icc.1 i.2).2; omega⟩ ∧
          univ.filter (fun x : Fin n => (π.symm x.succ.succ).1 ≤ i.1) = S.1} =
        jointRunRlMinCount (n + 1 - i.1) (k - 1) (r - 1) :=
      fun S => diffFirstRun_card i.2 hk hr S.1 S.2
    simp_rw [hconst, sum_const, card_univ, smul_eq_mul]
    congr 1
    have hc : Fintype.card {S : Finset (Fin n) // #S = i.1} =
        #((univ : Finset (Fin n)).powersetCard i.1) := by
      rw [← Fintype.card_coe]; refine Fintype.card_congr
        { toFun := fun S => ⟨S.1, mem_powersetCard.2 ⟨subset_univ _, S.2⟩⟩
          invFun := fun S => ⟨S.1, (mem_powersetCard.1 S.2).2⟩
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [hc, card_powersetCard, card_univ, Fintype.card_fin]
  · exact Finset.sum_coe_sort (Icc 1 n)
      (fun x => n.choose x * jointRunRlMinCount (n + 1 - x) (k - 1) (r - 1))

end

end Papers.arxiv_2101_07081
