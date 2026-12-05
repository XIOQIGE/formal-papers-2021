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

/-!
# Separated Partitions and the Forward Map `θ`

This module formalizes separated set partitions (partitions in which no block contains two
consecutive elements), the iterative forward bijection `θ` from separated partitions of `Fin n` to
run-sorted permutations of `Fin n`, Example 37, and preservation of run-sortedness and
right-to-left minima (`rlMin_thetaMap`, `rlMinCount_thetaMap`), from Fufa Beyene and Roberto
Mantaci, *Merging-Free Partitions and Run-Sorted Permutations* (`arXiv:2101.07081v2`). The inverse
map `θ⁻¹`, bijectivity, and Munagi's shifted Stirling enumeration are in
`Papers.arxiv_2101_07081.SeparatedPartitionsInv`.

## Main declarations

* `Papers.arxiv_2101_07081.IsSeparatedPartition`: separated set partitions of `Fin n`.
* `Papers.arxiv_2101_07081.thetaMoveSet`, `Papers.arxiv_2101_07081.thetaLoop`,
  `Papers.arxiv_2101_07081.thetaBlocks`, `Papers.arxiv_2101_07081.thetaWord`, and
  `Papers.arxiv_2101_07081.thetaMap`: the forward bijection `θ`.
* `Papers.arxiv_2101_07081.exampleSeparated1358`: verified Example 37 (`1358/26/47 → 13568274`).
* `Papers.arxiv_2101_07081.thetaMap_isRunSorted`, `Papers.arxiv_2101_07081.rlMin_thetaMap`,
  and `Papers.arxiv_2101_07081.rlMinCount_thetaMap`: run-sortedness and preservation of
  right-to-left minima statistics under `θ`.

## Source correspondence

* Section 4.3 (`MFPRSP.tex`, lines 440–488, `arXiv:2101.07081v2`): separated partitions,
  Example 37, and forward map `θ` of Theorem 38.

## Formalization notes

None.
-/

namespace Papers.arxiv_2101_07081

open Finset

public section

/-! ### Separated Partitions and Block-List Helpers -/

/-- A set partition `P` of `Fin n` is separated if no two consecutive elements belong to the
same block. -/
def IsSeparatedPartition {n : ℕ} (P : SetPartition n) : Prop :=
  ∀ (x : Fin n) (hx : x.1 + 1 < n), ⟨x.1 + 1, hx⟩ ∉ P.part x

@[simp] lemma isSeparatedPartition_iff {n : ℕ} {P : SetPartition n} :
    IsSeparatedPartition P ↔ ∀ (x : Fin n) (hx : x.1 + 1 < n), ⟨x.1 + 1, hx⟩ ∉ P.part x :=
  Iff.rfl

/-- Decidability of `IsSeparatedPartition`. -/
instance instDecidableIsSeparatedPartition {n : ℕ} : DecidablePred (@IsSeparatedPartition n) :=
  fun _ => decidable_of_iff' _ isSeparatedPartition_iff

/-- A set partition `P` is separated if and only if no block `B ∈ P.parts` contains both `x` and
`x + 1`. -/
theorem isSeparatedPartition_iff_forall_parts {n : ℕ} {P : SetPartition n} :
    IsSeparatedPartition P ↔ ∀ B ∈ P.parts, ∀ x ∈ B, ∀ y ∈ B, y.1 ≠ x.1 + 1 := by
  rw [isSeparatedPartition_iff]; refine ⟨fun h B hB x hx y hy hxy => ?_, fun h x hx hm => ?_⟩
  · have hlt : x.1 + 1 < n := hxy ▸ y.2
    exact h x hlt ((P.part_eq_of_mem hB hx).symm ▸ (Fin.ext hxy : y = ⟨x.1 + 1, hlt⟩) ▸ hy)
  · exact h _ (P.part_mem.2 (mem_univ x)) x (P.mem_part_self.2 (mem_univ x)) ⟨x.1 + 1, hx⟩ hm rfl

private def predFin {n : ℕ} (b : Fin n) : Fin n := ⟨b.1 - 1, by omega⟩

lemma getElem_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by subst h; rfl

lemma getElem_idx {α : Type*} {L : List α} {i j : ℕ} (h : i = j)
    (hi : i < L.length) (hj : j < L.length) : L[i]'hi = L[j]'hj := by subst h; rfl

lemma min'_eq {α : Type*} [LinearOrder α] {S T : Finset α} (h : S = T)
    (hS : S.Nonempty) (hT : T.Nonempty) : S.min' hS = T.min' hT := by subst h; rfl

lemma min'_eq_of_mem_le {n : ℕ} {S : Finset (Fin n)} {m : Fin n} (hm : m ∈ S)
    (h : ∀ y ∈ S, m ≤ y) : S.min' ⟨m, hm⟩ = m := le_antisymm (min'_le _ _ hm) (le_min' _ _ _ h)

lemma pw_lt_sort {n : ℕ} (S : Finset (Fin n)) : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.2 fun i j hi hj hij => lt_of_le_of_ne
    ((List.pairwise_iff_getElem.1 (S.pairwise_sort (· ≤ ·))) i j hi hj hij) fun h =>
      Nat.ne_of_lt hij <| congrArg Fin.val <| (List.nodup_iff_injective_getElem.1
        (S.sort_nodup (· ≤ ·))) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h

lemma eq_of_pw_lt_iff {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h₁ : l₁.Pairwise (· < ·)) (h₂ : l₂.Pairwise (· < ·)) (hm : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ :=
  ((List.perm_ext_iff_of_nodup (h₁.imp ne_of_lt) (h₂.imp ne_of_lt)).2 hm).eq_of_pairwise
    (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim) h₁ h₂

lemma sort_eq_of_pairwise_lt {n : ℕ} (S : Finset (Fin n)) (L : List (Fin n))
    (hL : L.Pairwise (· < ·)) (hmem : ∀ x, x ∈ S ↔ x ∈ L) : S.sort (· ≤ ·) = L :=
  eq_of_pw_lt_iff (pw_lt_sort S) hL fun x => (mem_sort (· ≤ ·)).trans (hmem x)

private lemma getElem_zero_sort_eq_min' {n : ℕ} (S : Finset (Fin n)) (hS : S.Nonempty) :
    (S.sort (· ≤ ·))[0]'(by rw [length_sort]; exact hS.card_pos) = S.min' hS := by
  have hl : 0 < (S.sort (· ≤ ·)).length := by rw [length_sort]; exact hS.card_pos
  refine le_antisymm (le_min' S _ _ fun y hy => ?_)
    (min'_le S _ ((mem_sort (· ≤ ·)).1 (List.getElem_mem hl)))
  rcases List.mem_iff_getElem.1 ((mem_sort (· ≤ ·)).2 hy) with ⟨q, hq, rfl⟩
  exact q.eq_zero_or_pos.elim (fun e => by subst e; rfl) fun hq0 =>
    le_of_lt ((List.pairwise_iff_getElem.1 (pw_lt_sort S)) 0 q hl hq hq0)

lemma foldl_union_cons {n : ℕ} (B₀ : Finset (Fin n)) (l : List (Finset (Fin n))) :
    (B₀ :: l).foldl (· ∪ ·) ∅ = B₀ ∪ l.foldl (· ∪ ·) ∅ := by
  simp only [List.foldl_cons, empty_union]; induction l generalizing B₀ with
  | nil => simp
  | cons c cs ih => simp only [List.foldl_cons, empty_union]; rw [ih, ih c, union_assoc]

lemma mem_take_union {n : ℕ} (L : List (Finset (Fin n))) (i : ℕ) (x : Fin n) :
    x ∈ (L.take i).foldl (· ∪ ·) ∅ ↔ ∃ j < i, ∃ hj : j < L.length, x ∈ L[j]'hj := by
  have hfu (l : List (Finset (Fin n))) : x ∈ l.foldl (· ∪ ·) ∅ ↔ ∃ B ∈ l, x ∈ B := by
    induction l with | nil => simp | cons a as ih => rw [foldl_union_cons, mem_union, ih]; simp
  rw [hfu]; exact ⟨fun ⟨B, hB, hx⟩ => let ⟨j, hj, he⟩ := List.mem_take_iff_getElem.1 hB
    ⟨j, (Nat.lt_min.1 hj).1, (Nat.lt_min.1 hj).2, he ▸ hx⟩, fun ⟨j, hji, hjL, hx⟩ =>
    ⟨L[j], List.mem_take_iff_getElem.2 ⟨j, Nat.lt_min.2 ⟨hji, hjL⟩, rfl⟩, hx⟩⟩

lemma disj_symm {α : Type*} {L : List (Finset α)} (h : L.Pairwise Disjoint)
    {a b : ℕ} (ha : a < L.length) (hb : b < L.length) (hab : a ≠ b) : Disjoint L[a] L[b] :=
  (lt_or_gt_of_ne hab).elim ((List.pairwise_iff_getElem.1 h) a b ha hb)
    fun hgt => ((List.pairwise_iff_getElem.1 h) b a hb ha hgt).symm

lemma min'_lt_pw {n : ℕ} {L : List (Finset (Fin n))}
    (hinc : L.Pairwise (fun A B => ∃ hA hB, A.min' hA < B.min' hB)) {i j : ℕ} (hi : i < L.length)
    (hj : j < L.length) (hij : i < j) (hi_ne : L[i].Nonempty) (hj_ne : L[j].Nonempty) :
    L[i].min' hi_ne < L[j].min' hj_ne := ((List.pairwise_iff_getElem.1 hinc) i j hi hj hij).2.2

private def bStart {α : Type*} (L : List (List α)) (r : ℕ) : ℕ := (L.take r).flatten.length

private lemma bStart_succ {α : Type*} (L : List (List α)) {r : ℕ} (hr : r < L.length) :
    bStart L (r + 1) = bStart L r + L[r].length := by
  simp only [bStart, List.take_add_one, List.getElem?_eq_getElem hr, Option.toList_some,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append]

private lemma bStart_mono {α : Type*} (L : List (List α)) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    bStart L r₁ ≤ bStart L r₂ := by
  induction h with | refl => exact le_rfl | @step m _ ih =>
    if hm : m < L.length then rw [bStart_succ L hm]; omega
    else simpa [bStart, List.take_of_length_le (by omega : L.length ≤ m + 1),
      List.take_of_length_le (by omega : L.length ≤ m)] using ih

private lemma bStart_lt {α : Type*} (L : List (List α)) {r q : ℕ} (hr : r < L.length)
    (hq : q < L[r].length) : bStart L r + q < L.flatten.length := by
  have h1 := (by simp [bStart] : bStart L L.length = L.flatten.length) ▸
    bStart_mono L (Nat.succ_le_of_lt hr)
  rw [bStart_succ L hr] at h1; omega

private lemma getElem_bStart {α : Type*} (L : List (List α)) {r q : ℕ} (hr : r < L.length)
    (hq : q < L[r].length) : (L.flatten)[bStart L r + q]'(bStart_lt L hr hq) = L[r][q] := by
  have hf : L.flatten = (L.take r).flatten ++ (L[r] ++ (L.drop (r + 1)).flatten) := by
    conv_lhs => rw [← List.take_append_drop r L, List.drop_eq_getElem_cons hr]
    rw [List.flatten_append, List.flatten_cons]
  have hm : ((L.take r).flatten ++ (L[r] ++ (L.drop (r + 1)).flatten))[
      (L.take r).flatten.length + q]'(by simp; omega) = L[r][q] := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp [List.getElem_append_left hq]
  simpa [hf, bStart] using hm

private lemma exists_bStart {α : Type*} (L : List (List α)) {i : ℕ} (hi : i < L.flatten.length) :
    ∃ r : ℕ, ∃ _ : r < L.length, ∃ q : ℕ, q < L[r].length ∧ i = bStart L r + q := by
  cases L with
  | nil => simp at hi
  | cons l ls =>
    by_cases hil : i < l.length
    · exact ⟨0, Nat.zero_lt_succ _, i, hil, by simp [bStart]⟩
    · rw [List.flatten_cons, List.length_append] at hi
      rcases exists_bStart ls (by omega : i - l.length < ls.flatten.length) with
        ⟨r', hr', q, hq, e⟩
      exact ⟨r' + 1, Nat.succ_lt_succ hr', q, hq, by simp [bStart] at e ⊢; omega⟩

private def wBlocks {n} (L : List (Finset (Fin n))) := L.map (·.sort (· ≤ ·))
private def fBlocks {n} (L : List (Finset (Fin n))) := (wBlocks L).flatten

private lemma nodup_fBlocks {n : ℕ} {L : List (Finset (Fin n))}
    (hdisj : L.Pairwise Disjoint) : (fBlocks L).Nodup := by
  rw [fBlocks, wBlocks, List.nodup_flatten]
  refine ⟨fun l hl => by rcases List.mem_map.1 hl with ⟨B, _, rfl⟩; exact sort_nodup B (· ≤ ·),
    List.pairwise_map.2 <| hdisj.imp fun h => List.disjoint_iff_ne.2 fun x hx y hy hxy => ?_⟩
  simp only [mem_sort] at hx hy; exact disjoint_left.1 h hx (hxy ▸ hy)

private lemma length_fBlocks {n : ℕ} {L : List (Finset (Fin n))}
    (hdisj : L.Pairwise Disjoint) (hcov : ∀ x : Fin n, ∃ B ∈ L, x ∈ B) :
    (fBlocks L).length = n := by
  have hset : (fBlocks L).toFinset = univ := ext fun x => by
    simp only [List.mem_toFinset, mem_univ, iff_true, fBlocks, wBlocks, List.mem_flatten,
      List.mem_map]; rcases hcov x with ⟨B, hB, hxB⟩
    exact ⟨B.sort (· ≤ ·), ⟨B, hB, rfl⟩, (mem_sort (· ≤ ·)).2 hxB⟩
  rw [← List.toFinset_card_of_nodup (nodup_fBlocks hdisj), hset]; simp

private lemma perm_bStart {n : ℕ} {L : List (Finset (Fin n))} (hdisj : L.Pairwise Disjoint)
    (hcov : ∀ x : Fin n, ∃ B ∈ L, x ∈ B) (π : Equiv.Perm (Fin n)) (hπ : List.ofFn π = fBlocks L)
    {r q : ℕ} (hr : r < L.length) (hq : q < (L[r].sort (· ≤ ·)).length) {idx : Fin n}
    (hidx : idx.1 = bStart (wBlocks L) r + q) : π idx = (L[r].sort (· ≤ ·))[q]'hq := by
  have hrW : r < (wBlocks L).length := by simpa [wBlocks] using hr
  have hqW : q < (wBlocks L)[r].length := by simpa [wBlocks] using hq
  have hlen : (wBlocks L).flatten.length = n := length_fBlocks hdisj hcov
  have hof := getElem_eq (show List.ofFn π = (wBlocks L).flatten from hπ) (i := idx.1)
    (by simp) (by omega)
  rw [List.getElem_ofFn] at hof; simpa [wBlocks] using hof.trans <|
    (getElem_idx hidx (by omega) (bStart_lt _ hrW hqW)).trans (getElem_bStart _ hrW hqW)

private lemma symm_lt_flatten {n : ℕ} {L : List (Finset (Fin n))} (hdisj : L.Pairwise Disjoint)
    (hcov : ∀ x : Fin n, ∃ B ∈ L, x ∈ B) (π : Equiv.Perm (Fin n)) (hπ : List.ofFn π = fBlocks L)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < L.length) (hr₂ : r₂ < L.length) {x₁ x₂ : Fin n}
    (hx₁ : x₁ ∈ L[r₁]) (hx₂ : x₂ ∈ L[r₂]) :
    π.symm x₁ < π.symm x₂ ↔ r₁ < r₂ ∨ (r₁ = r₂ ∧ x₁ < x₂) := by
  have hpos {r} (hr : r < L.length) {x} (hx : x ∈ L[r]) :
      ∃ q : ℕ, ∃ hq : q < (L[r].sort (· ≤ ·)).length,
        (L[r].sort (· ≤ ·))[q]'hq = x ∧ (π.symm x).1 = bStart (wBlocks L) r + q := by
    rcases List.mem_iff_getElem.1 ((mem_sort (· ≤ ·)).2 hx) with ⟨q, hq, hqx⟩
    have hbd : bStart (wBlocks L) r + q < n := lt_of_lt_of_eq (bStart_lt (wBlocks L)
      (by simpa [wBlocks] using hr) (by simpa [wBlocks] using hq)) (length_fBlocks hdisj hcov)
    exact ⟨q, hq, hqx, congrArg Fin.val (π.symm_apply_eq.2
      ((perm_bStart hdisj hcov π hπ hr hq (idx := ⟨_, hbd⟩) rfl).trans hqx).symm)⟩
  rcases hpos hr₁ hx₁ with ⟨q₁, hq₁, hqx₁, hp₁⟩; rcases hpos hr₂ hx₂ with ⟨q₂, hq₂, hqx₂, hp₂⟩
  have hblk {a b q} (ha : a < L.length) (hab : a < b) (hq : q < (L[a].sort (· ≤ ·)).length) :
      bStart (wBlocks L) a + q < bStart (wBlocks L) b := by
    have haW : a < (wBlocks L).length := by simpa [wBlocks] using ha
    have hle := bStart_mono (wBlocks L) (Nat.succ_le_of_lt hab); rw [bStart_succ _ haW] at hle
    have : (wBlocks L)[a].length = (L[a].sort (· ≤ ·)).length := by simp [wBlocks]
    omega
  rw [Fin.lt_def, hp₁, hp₂]; rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact ⟨fun _ => Or.inl hlt, fun _ => lt_of_lt_of_le (hblk hr₁ hlt hq₁) (Nat.le_add_right _ _)⟩
  · simp only [lt_self_iff_false, true_and, false_or, Nat.add_lt_add_iff_left]
    have hp := List.pairwise_iff_getElem.1 (pw_lt_sort L[r₁]); rw [← hqx₁, ← hqx₂]
    exact ⟨fun h => hp q₁ q₂ hq₁ hq₂ h, fun h => Nat.lt_of_not_ge fun hge => hge.eq_or_lt.elim
      (fun e => lt_irrefl _ (getElem_idx e hq₂ hq₁ ▸ h))
      fun hgt => lt_asymm h (hp _ _ hq₂ hq₁ hgt)⟩
  · exact ⟨fun hlt => absurd (lt_of_lt_of_le (hblk hr₂ hgt hq₂) (Nat.le_add_right _ _))
      (not_lt_of_gt hlt), fun h => by rcases h with hlt | ⟨rfl, _⟩ <;> omega⟩

private lemma isRunSorted_of_fBlocks {n : ℕ} {L : List (Finset (Fin n))}
    (hne : ∀ B ∈ L, B.Nonempty) (hdisj : L.Pairwise Disjoint)
    (hinc : L.Pairwise (fun A B => ∃ hA hB, A.min' hA < B.min' hB))
    (hcov : ∀ x : Fin n, ∃ B ∈ L, x ∈ B) (π : Equiv.Perm (Fin n)) (hπ : List.ofFn π = fBlocks L) :
    IsRunSorted π := by
  have hrun : ∀ i ∈ runStarts π, ∃ r, ∃ hr : r < L.length, i.1 = bStart (wBlocks L) r ∧
      π i = L[r].min' (hne _ (List.getElem_mem hr)) := fun i hi => by
    rcases exists_bStart (wBlocks L) (Nat.lt_of_lt_of_eq i.2 (length_fBlocks hdisj hcov).symm)
      with ⟨r, hrW, q, hqW, hiq⟩
    have hr : r < L.length := by simpa [wBlocks] using hrW
    have hq : q < (L[r].sort (· ≤ ·)).length := by simpa [wBlocks] using hqW
    rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · exact ⟨r, hr, by simpa using hiq, (perm_bStart hdisj hcov π hπ hr hq hiq).trans
        (getElem_zero_sort_eq_min' L[r] (hne _ (List.getElem_mem hr)))⟩
    · have hgt := (mem_runStarts_iff.1 hi) (by omega)
      have hq1 : q - 1 < (L[r].sort (· ≤ ·)).length := by omega
      rw [perm_bStart hdisj hcov π hπ hr hq1 (by dsimp; omega),
        perm_bStart hdisj hcov π hπ hr hq hiq] at hgt
      exact (lt_asymm ((List.pairwise_iff_getElem.1 (pw_lt_sort L[r])) _ q hq1 hq (by omega))
        hgt).elim
  rw [isRunSorted_iff]; intro i hi j hj hij
  rcases hrun i hi with ⟨r₁, hr₁, _, hpi⟩; rcases hrun j hj with ⟨r₂, hr₂, _, hpj⟩
  rw [hpi, hpj]; exact min'_lt_pw hinc hr₁ hr₂ (Nat.lt_of_not_ge fun hge => by
    have := bStart_mono (wBlocks L) hge; have : i.1 < j.1 := hij; omega) _ _

lemma sortedBlocks_spec {n : ℕ} (P : SetPartition n) :
    (∀ B ∈ sortedBlocks P, B.Nonempty) ∧ (sortedBlocks P).Pairwise Disjoint ∧
    (sortedBlocks P).Pairwise (fun A B => ∃ hA hB, A.min' hA < B.min' hB) ∧
    (∀ x : Fin n, ∃ B ∈ sortedBlocks P, x ∈ B) ∧ ∀ r (hr : r < (sortedBlocks P).length),
      ∃ hne : (sortedBlocks P)[r].Nonempty, (sortedBlocks P)[r].min' hne =
        ((blockMins P).sort (· ≤ ·))[r]'(by simpa [sortedBlocks_def] using hr) := by
  let M := (blockMins P).sort (· ≤ ·); have hM := pw_lt_sort (blockMins P)
  have hmem {m} := P.part_mem.2 (mem_univ m); have hne {m} := P.part_nonempty.2 (mem_univ m)
  have hpm {m} (hm : m ∈ M) : (P.part m).min' hne = m := min'_eq_of_mem_le
    (P.mem_part_self.2 (mem_univ m)) (mem_blockMins_iff.1 ((mem_sort (· ≤ ·)).1 hm))
  refine ⟨fun _ hB => P.nonempty_of_mem_parts (mem_sortedBlocks_iff.1 hB),
    sortedBlocks_def P ▸ List.pairwise_map.2 (hM.imp_of_mem fun hm₁ hm₂ hlt => P.disjoint hmem
      hmem fun e => ne_of_lt hlt <| (hpm hm₁).symm.trans ((min'_eq e hne hne).trans (hpm hm₂))),
    sortedBlocks_def P ▸ List.pairwise_map.2 (hM.imp_of_mem fun hm₁ hm₂ _ =>
      ⟨hne, hne, by rwa [hpm hm₁, hpm hm₂]⟩),
    fun x => ⟨P.part x, mem_sortedBlocks_iff.2 hmem, P.mem_part_self.2 (mem_univ x)⟩,
    fun r hr => ⟨P.nonempty_of_mem_parts (mem_sortedBlocks_iff.1 (List.getElem_mem hr)), by
      have hrM : r < M.length := by simpa [sortedBlocks_def, M] using hr
      simpa [sortedBlocks_def, M] using hpm (List.getElem_mem hrM)⟩⟩

lemma sortedBlocks_eq_of_list {n : ℕ} (P : SetPartition n) {L : List (Finset (Fin n))}
    (hne : ∀ B ∈ L, B.Nonempty) (hinc : L.Pairwise (fun A B => ∃ hA hB, A.min' hA < B.min' hB))
    (hparts : ∀ B, B ∈ L ↔ B ∈ P.parts) : sortedBlocks P = L := by
  let M : List (Fin n) := L.attach.map fun B => B.1.min' (hne B.1 B.2)
  have hM_lt : M.Pairwise (· < ·) := List.pairwise_iff_getElem.2 fun i j hi hj hij => by
    simp only [M, List.getElem_map, List.getElem_attach]
    exact min'_lt_pw hinc (by simpa [M] using hi) (by simpa [M] using hj) hij _ _
  have hM_mem : ∀ m, m ∈ blockMins P ↔ m ∈ M := fun m => by
    rw [mem_blockMins_iff]; simp only [M, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    refine ⟨fun hm => ⟨P.part m, (hparts _).2 (P.part_mem.2 (mem_univ m)),
      min'_eq_of_mem_le (P.mem_part_self.2 (mem_univ m)) hm⟩, fun ⟨B, hBL, hm⟩ y hy => ?_⟩
    rw [← hm, P.part_eq_of_mem ((hparts _).1 hBL) (hm ▸ min'_mem B (hne B hBL))] at hy
    exact hm ▸ min'_le B y hy
  rw [sortedBlocks_def, sort_eq_of_pairwise_lt (blockMins P) M hM_lt hM_mem]
  exact List.ext_getElem (by simp [M]) fun i _ hi2 => by
    simpa [M] using P.part_eq_of_mem ((hparts _).1 (List.getElem_mem (by simpa [M] using hi2)))
      (min'_mem _ _)

/-! ### Forward Map `θ` (`thetaBlocks`, `thetaWord`, `thetaMap`) -/

/-- Elements of block `B` other than `min(B)` whose immediate predecessor `b - 1` lies in
`prev`. -/
def thetaMoveSet {n : ℕ} (prev B : Finset (Fin n)) : Finset (Fin n) :=
  B.filter fun b => (∃ h : B.Nonempty, b ≠ B.min' h) ∧ 0 < b.1 ∧ predFin b ∈ prev

lemma thetaMoveSet_def {n : ℕ} (prev B : Finset (Fin n)) :
    thetaMoveSet prev B = B.filter fun b => (∃ h : B.Nonempty, b ≠ B.min' h) ∧ 0 < b.1 ∧
      (⟨b.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) b.2⟩ : Fin n) ∈ prev := by
  ext b; simp [thetaMoveSet, predFin]

lemma mem_thetaMoveSet_iff {n : ℕ} {prev B : Finset (Fin n)} {b : Fin n} :
    b ∈ thetaMoveSet prev B ↔ b ∈ B ∧ (∃ h : B.Nonempty, b ≠ B.min' h) ∧ 0 < b.1 ∧
      (⟨b.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ 1) b.2⟩ : Fin n) ∈ prev := by
  simp [thetaMoveSet, predFin]

private lemma mem_thetaMoveSet_pred {n : ℕ} {prev B : Finset (Fin n)} {b : Fin n} :
    b ∈ thetaMoveSet prev B ↔ b ∈ B ∧ (∃ h : B.Nonempty, b ≠ B.min' h) ∧ 0 < b.1 ∧
      predFin b ∈ prev := mem_thetaMoveSet_iff

/-- Iterative left-shifting pass over the remaining blocks of a partition, maintaining `prev` as
the union of all blocks before `B`, moving elements from `B` to `curr`. -/
def thetaLoop {n : ℕ} (prev curr : Finset (Fin n)) :
    List (Finset (Fin n)) → List (Finset (Fin n))
  | [] => [curr]
  | B :: rest => let M := thetaMoveSet prev B; (curr ∪ M) :: thetaLoop (prev ∪ B) (B \ M) rest

lemma thetaLoop_nil {n : ℕ} (prev curr : Finset (Fin n)) :
    thetaLoop prev curr [] = [curr] := by rw [thetaLoop]

lemma thetaLoop_cons {n : ℕ} (prev curr B : Finset (Fin n)) (rest : List (Finset (Fin n))) :
    thetaLoop prev curr (B :: rest) = (curr ∪ thetaMoveSet prev B) ::
      thetaLoop (prev ∪ B) (B \ thetaMoveSet prev B) rest := by rw [thetaLoop]

/-- The list of blocks obtained after applying the forward shift procedure of `θ` to
`sortedBlocks P`. -/
def thetaBlocks {n : ℕ} (P : SetPartition n) : List (Finset (Fin n)) :=
  (sortedBlocks P).casesOn [] fun B₀ rest => thetaLoop B₀ B₀ rest

lemma thetaBlocks_def {n : ℕ} (P : SetPartition n) :
    thetaBlocks P = (sortedBlocks P).casesOn [] fun B₀ rest => thetaLoop B₀ B₀ rest := by
  rw [thetaBlocks]

lemma thetaBlocks_nil {n : ℕ} {P : SetPartition n} (h : sortedBlocks P = []) :
    thetaBlocks P = [] := by rw [thetaBlocks_def, h]

lemma thetaBlocks_cons {n : ℕ} {P : SetPartition n} {B₀ : Finset (Fin n)}
    {rest : List (Finset (Fin n))} (h : sortedBlocks P = B₀ :: rest) :
    thetaBlocks P = thetaLoop B₀ B₀ rest := by rw [thetaBlocks_def, h]

private lemma length_thetaLoop {n : ℕ} (p curr : Finset (Fin n)) (rest : List (Finset (Fin n))) :
    (thetaLoop p curr rest).length = rest.length + 1 := by
  induction rest generalizing p curr <;> simp [thetaLoop_nil, thetaLoop_cons, *]

lemma length_thetaBlocks {n : ℕ} (P : SetPartition n) :
    (thetaBlocks P).length = #P.parts := by
  rw [← length_sortedBlocks P]
  cases h : sortedBlocks P <;> simp [thetaBlocks_def, h, length_thetaLoop]

/-- Elements moved out of block `i` of `L` during the forward shift procedure `θ`. -/
def tMoved {n : ℕ} (L : List (Finset (Fin n))) (i : ℕ) : Finset (Fin n) :=
  if _ : 0 < i ∧ i < L.length then thetaMoveSet ((L.take i).foldl (· ∪ ·) ∅) L[i] else ∅

lemma tMoved_def {n : ℕ} (L : List (Finset (Fin n))) (i : ℕ) :
    tMoved L i =
      if _ : 0 < i ∧ i < L.length then thetaMoveSet ((L.take i).foldl (· ∪ ·) ∅) L[i]
      else ∅ := by
  rw [tMoved]

lemma tMoved_zero {n : ℕ} (L : List (Finset (Fin n))) : tMoved L 0 = ∅ := by
  simp [tMoved]

lemma tMoved_pos {n : ℕ} {L : List (Finset (Fin n))} {i : ℕ} (hi0 : 0 < i)
    (hi : i < L.length) :
    tMoved L i = thetaMoveSet ((L.take i).foldl (· ∪ ·) ∅) L[i] := by
  simp [tMoved, hi0, hi]

lemma tMoved_le {n : ℕ} (L : List (Finset (Fin n))) {i : ℕ} (hi : L.length ≤ i) :
    tMoved L i = ∅ := by simp [tMoved, not_lt_of_ge hi]

lemma tMoved_sub {n : ℕ} (L : List (Finset (Fin n))) {i : ℕ} (hi : i < L.length) :
    tMoved L i ⊆ L[i] := by
  rcases i.eq_zero_or_pos with rfl | hi0; { simp [tMoved] }
  simp only [tMoved, hi0, hi, and_self, ↓reduceDIte]
  exact fun _ h => (mem_thetaMoveSet_pred.1 h).1

private lemma getElem_thetaLoop_zero {n : ℕ} (p curr : Finset (Fin n))
    (rest : List (Finset (Fin n))) (h0 : 0 < (thetaLoop p curr rest).length) :
    (thetaLoop p curr rest)[0]'h0 =
      curr ∪ if _ : 0 < rest.length then thetaMoveSet p rest[0] else ∅ := by
  cases rest <;> simp [thetaLoop_nil, thetaLoop_cons]

private lemma getElem_thetaLoop_succ {n : ℕ} (p curr : Finset (Fin n))
    (rest : List (Finset (Fin n))) {r : ℕ} (hr : r < rest.length)
    (hr1 : r + 1 < (thetaLoop p curr rest).length) : (thetaLoop p curr rest)[r + 1]'hr1 =
      (rest[r] \ thetaMoveSet (p ∪ (rest.take r).foldl (· ∪ ·) ∅) rest[r]) ∪
        if _ : r + 1 < rest.length then
          thetaMoveSet (p ∪ (rest.take (r + 1)).foldl (· ∪ ·) ∅) rest[r + 1] else ∅ := by
  cases rest with
  | nil => simp at hr
  | cons B bs =>
    cases r with
    | zero =>
      simp only [thetaLoop_cons, List.getElem_cons_succ, getElem_thetaLoop_zero]
      by_cases h0 : 0 < bs.length <;> simp [h0, List.take_succ_cons, List.foldl_cons]
    | succ r' =>
      simpa only [thetaLoop_cons, List.getElem_cons_succ, List.length_cons,
        Nat.add_lt_add_iff_right, List.take_succ_cons, foldl_union_cons, union_assoc] using
        getElem_thetaLoop_succ (p ∪ B) (B \ thetaMoveSet p B) bs (Nat.lt_of_succ_lt_succ hr)
          (by rw [length_thetaLoop]; simp at hr ⊢; omega)

lemma getElem_thetaBlocks {n : ℕ} (P : SetPartition n) {i : ℕ}
    (hi : i < (sortedBlocks P).length) (hiT : i < (thetaBlocks P).length) :
    (thetaBlocks P)[i]'hiT = ((sortedBlocks P)[i]'hi \ tMoved (sortedBlocks P) i) ∪
      tMoved (sortedBlocks P) (i + 1) := by
  obtain ⟨B₀, rest, hsb⟩ := List.exists_cons_of_ne_nil
    (List.ne_nil_iff_length_pos.2 (Nat.zero_lt_of_lt hi))
  have hT := thetaBlocks_cons hsb; refine (getElem_eq hT hiT (hT ▸ hiT)).trans ?_
  cases i with
  | zero =>
    rw [getElem_thetaLoop_zero]; simp only [hsb, List.getElem_cons_zero, tMoved,
      lt_self_iff_false, false_and, ↓reduceDIte, sdiff_empty, Nat.zero_lt_succ, List.length_cons,
      Nat.add_lt_add_iff_right, true_and]; by_cases h0 : 0 < rest.length <;> simp [h0]
  | succ r =>
    have hr : r < rest.length := by rw [hsb] at hi; simp at hi; omega
    rw [getElem_thetaLoop_succ _ _ _ hr]; simp only [hsb, List.getElem_cons_succ, tMoved,
      Nat.zero_lt_succ, true_and, List.length_cons, Nat.add_lt_add_iff_right, hr, ↓reduceDIte,
      List.take_succ_cons, foldl_union_cons]

lemma thetaBlocks_spec {n : ℕ} (P : SetPartition n) :
    (∀ B ∈ thetaBlocks P, B.Nonempty) ∧ (thetaBlocks P).Pairwise Disjoint ∧
    (thetaBlocks P).Pairwise (fun A B => ∃ hA hB, A.min' hA < B.min' hB) ∧
    (∀ x : Fin n, ∃ B ∈ thetaBlocks P, x ∈ B) ∧
    ∀ (r : ℕ) (hr : r < (sortedBlocks P).length) (hrT : r < (thetaBlocks P).length),
      ∃ hne : ((thetaBlocks P)[r]'hrT).Nonempty, ((thetaBlocks P)[r]'hrT).min' hne =
        (sortedBlocks P)[r].min' ((sortedBlocks_spec P).1 _ (List.getElem_mem hr)) := by
  rcases sortedBlocks_spec P with ⟨hs_ne, hs_disj, hs_inc, hs_cov, _⟩
  let L := sortedBlocks P; let T := thetaBlocks P
  have hlen : T.length = L.length := (length_thetaBlocks P).trans (length_sortedBlocks P).symm
  have hmin (r : ℕ) (hr : r < L.length) (hrT : r < T.length) : ∃ hne : (T[r]'hrT).Nonempty,
      (T[r]'hrT).min' hne = L[r].min' (hs_ne _ (List.getElem_mem hr)) := by
    rw [getElem_thetaBlocks P hr hrT]; set m := L[r].min' (hs_ne _ (List.getElem_mem hr))
    have hm_not : m ∉ tMoved L r := fun hm => by
      simp only [tMoved] at hm; split_ifs at hm <;>
        [exact (mem_thetaMoveSet_pred.1 hm).2.1.2 rfl; exact notMem_empty _ hm]
    have hm_in := mem_union_left (tMoved L (r + 1)) (mem_sdiff.2 ⟨min'_mem _ _, hm_not⟩)
    refine ⟨⟨m, hm_in⟩, min'_eq_of_mem_le hm_in fun y hy => (mem_union.1 hy).elim
      (fun h => min'_le _ _ (mem_sdiff.1 h).1) fun h => if hr1 : r + 1 < L.length then le_of_lt
        (lt_of_lt_of_le (min'_lt_pw hs_inc hr hr1 (Nat.lt_succ_self r) _ _)
          (min'_le _ _ (tMoved_sub L hr1 h)))
      else absurd h (by rw [tMoved_le L (Nat.le_of_not_lt hr1)]; simp)⟩
  have hmd {a b : ℕ} (hab : a ≠ b) (ha : a < L.length) : Disjoint (L[a]'ha) (tMoved L b) :=
    if hb : b < L.length then Disjoint.mono_right (tMoved_sub L hb) (disj_symm hs_disj ha hb hab)
    else by rw [tMoved_le L (by omega)]; simp
  refine ⟨fun _ hB => let ⟨r, hrT, e⟩ := List.mem_iff_getElem.1 hB
      e ▸ (hmin r (hlen ▸ hrT) hrT).1,
    List.pairwise_iff_getElem.2 fun i j hiT hjT hij => by
      have hi : i < L.length := hlen ▸ hiT; have hj : j < L.length := hlen ▸ hjT
      have hi1 : i + 1 < L.length := by omega
      rw [getElem_thetaBlocks P hi hiT, getElem_thetaBlocks P hj hjT, disjoint_union_left,
        disjoint_union_right, disjoint_union_right]
      exact ⟨⟨Disjoint.mono sdiff_subset sdiff_subset (disj_symm hs_disj hi hj (by omega)),
        Disjoint.mono_left sdiff_subset (hmd (by omega) hi)⟩,
        ⟨(Nat.succ_le_of_lt hij).eq_or_lt.elim (fun e => congrArg (tMoved L) e ▸
          disjoint_sdiff_self_right) fun _ => Disjoint.mono (tMoved_sub L hi1) sdiff_subset
          (disj_symm hs_disj hi1 hj (by omega)),
        Disjoint.mono_left (tMoved_sub L hi1) (hmd (by omega) hi1)⟩⟩,
    List.pairwise_iff_getElem.2 fun i j hiT hjT hij => ⟨(hmin i (hlen ▸ hiT) hiT).1,
      (hmin j (hlen ▸ hjT) hjT).1, (hmin i (hlen ▸ hiT) hiT).2.symm ▸
        (hmin j (hlen ▸ hjT) hjT).2.symm ▸ min'_lt_pw hs_inc (hlen ▸ hiT) (hlen ▸ hjT) hij _ _⟩,
    fun x => by
      rcases hs_cov x with ⟨B, hB, hxB⟩; rcases List.mem_iff_getElem.1 hB with ⟨r, hr, rfl⟩
      if hxm : x ∈ tMoved L r then
        have hr0 : 0 < r := r.eq_zero_or_pos.elim (fun h => by simp [h, tMoved] at hxm) id
        have hr1 : r - 1 < L.length := Nat.lt_trans (Nat.sub_lt hr0 Nat.one_pos) hr
        exact ⟨T[r - 1]'(hlen ▸ hr1), List.getElem_mem _, (getElem_thetaBlocks P hr1
          (hlen ▸ hr1)).symm ▸ by rw [Nat.sub_add_cancel hr0]; exact mem_union_right _ hxm⟩
      else exact ⟨T[r]'(hlen ▸ hr), List.getElem_mem _, (getElem_thetaBlocks P hr
        (hlen ▸ hr)).symm ▸ mem_union_left _ (mem_sdiff.2 ⟨hxB, hxm⟩)⟩, hmin⟩

/-- Word obtained by sorting each block of `thetaBlocks P` increasingly and flattening. -/
def thetaWord {n : ℕ} (P : SetPartition n) : List (Fin n) :=
  ((thetaBlocks P).map fun B => B.sort (· ≤ ·)).flatten

lemma thetaWord_def {n : ℕ} (P : SetPartition n) :
    thetaWord P = ((thetaBlocks P).map fun B => B.sort (· ≤ ·)).flatten := by rw [thetaWord]

lemma length_thetaWord {n : ℕ} (P : SetPartition n) : (thetaWord P).length = n :=
  length_fBlocks (thetaBlocks_spec P).2.1 (thetaBlocks_spec P).2.2.2.1

lemma nodup_thetaWord {n : ℕ} (P : SetPartition n) : (thetaWord P).Nodup :=
  nodup_fBlocks (thetaBlocks_spec P).2.1

/-- The forward bijection `θ : P_n → RSP(n)` sending a separated partition to the permutation
obtained by `thetaWord P`. -/
noncomputable def thetaMap {n : ℕ} (P : SetPartition n) : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i : Fin n => (thetaWord P)[i.1]'(by rw [length_thetaWord]; exact i.2))
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j h => Fin.ext (Fin.mk.inj <|
      (List.nodup_iff_injective_getElem.1 (nodup_thetaWord P))
        (a₁ := ⟨i.1, by rw [length_thetaWord]; exact i.2⟩)
        (a₂ := ⟨j.1, by rw [length_thetaWord]; exact j.2⟩) h), rfl⟩)

@[simp] lemma thetaMap_apply {n : ℕ} (P : SetPartition n) (i : Fin n) :
    thetaMap P i = (thetaWord P)[i.1]'(by rw [length_thetaWord]; exact i.2) := by simp [thetaMap]

private lemma ofFn_thetaMap {n : ℕ} (P : SetPartition n) : List.ofFn (thetaMap P) = thetaWord P :=
  List.ext_getElem (by simp [length_thetaWord]) fun _ _ _ => by
    rw [List.getElem_ofFn, thetaMap_apply]

/-! ### Verified Forward Example (`1358/26/47 → 13568274`) -/

/-- The separated set partition `1358/26/47` of `Fin 8` (0-indexed
`{0, 2, 4, 7} / {1, 5} / {3, 6}`). -/
def exampleSeparated1358 : SetPartition 8 where
  parts := {{0, 2, 4, 7}, {1, 5}, {3, 6}}
  supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun _ hx _ hy h => by
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (h rfl).elim | decide
  sup_parts := by decide
  bot_notMem := by decide

private lemma exampleSeparated1358_part (i : Fin 8) :
    exampleSeparated1358.part i = if i ∈ ({0, 2, 4, 7} : Finset (Fin 8)) then {0, 2, 4, 7}
      else if i ∈ ({1, 5} : Finset (Fin 8)) then {1, 5} else {3, 6} := by
  fin_cases i <;> apply exampleSeparated1358.part_eq_of_mem <;> decide

/-- Verification that `exampleSeparated1358` is a separated partition. -/
theorem exampleSeparated1358_isSeparated : IsSeparatedPartition exampleSeparated1358 := by
  rw [isSeparatedPartition_iff]; intro x hx; revert hx; fin_cases x <;>
    rw [exampleSeparated1358_part] <;> decide

private lemma sortedBlocks_exampleSeparated1358 :
    sortedBlocks exampleSeparated1358 = [{0, 2, 4, 7}, {1, 5}, {3, 6}] := by
  have hbm : blockMins exampleSeparated1358 = {0, 1, 3} := by
    ext m; rw [mem_blockMins_iff, exampleSeparated1358_part]; revert m; decide
  rw [sortedBlocks_def, hbm, sort_eq_of_pairwise_lt _ [0, 1, 3] (by decide) (by decide)]
  simp only [List.map_cons, List.map_nil, exampleSeparated1358_part]; decide

/-- Intermediate block list `13568/27/4` produced by `thetaBlocks` on `1358/26/47`. -/
theorem thetaBlocks_exampleSeparated1358 :
    thetaBlocks exampleSeparated1358 = [{0, 2, 4, 5, 7}, {1, 6}, {3}] := by
  have hmv (prev B : Finset (Fin 8)) (m : Fin 8) (hm : m ∈ B) (hle : ∀ y ∈ B, m ≤ y) :
      thetaMoveSet prev B = B.filter fun b => b ≠ m ∧ 0 < b.1 ∧ predFin b ∈ prev := by
    ext b; simp [thetaMoveSet, min'_eq_of_mem_le hm hle, show B.Nonempty from ⟨m, hm⟩]
  rw [thetaBlocks_cons sortedBlocks_exampleSeparated1358, thetaLoop_cons, thetaLoop_cons,
    thetaLoop_nil, hmv _ _ 1 (by decide) (by decide), hmv _ _ 3 (by decide) (by decide)]; decide

/-- Forward image of `1358/26/47` under `thetaMap` is `[0, 2, 4, 5, 7, 1, 6, 3]` (`13568274`). -/
theorem thetaMap_exampleSeparated1358 :
    List.ofFn (thetaMap exampleSeparated1358) = [0, 2, 4, 5, 7, 1, 6, 3] := by
  have hs S (L : List (Fin 8)) h1 h2 := sort_eq_of_pairwise_lt S L h1 h2
  rw [ofFn_thetaMap, thetaWord_def, thetaBlocks_exampleSeparated1358]
  simp [hs {0, 2, 4, 5, 7} [0, 2, 4, 5, 7] (by decide) (by decide),
    hs {1, 6} [1, 6] (by decide) (by decide), hs {3} [3] (by decide) (by decide)]

/-! ### Run-Sortedness and Right-to-Left Minima of `thetaMap P` -/

lemma symm_lt_thetaMap {n : ℕ} (P : SetPartition n) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < (thetaBlocks P).length) (hr₂ : r₂ < (thetaBlocks P).length) {x₁ x₂ : Fin n}
    (hx₁ : x₁ ∈ (thetaBlocks P)[r₁]) (hx₂ : x₂ ∈ (thetaBlocks P)[r₂]) :
    (thetaMap P).symm x₁ < (thetaMap P).symm x₂ ↔ r₁ < r₂ ∨ (r₁ = r₂ ∧ x₁ < x₂) :=
  symm_lt_flatten (thetaBlocks_spec P).2.1 (thetaBlocks_spec P).2.2.2.1 (thetaMap P)
    (ofFn_thetaMap P) hr₁ hr₂ hx₁ hx₂

/-- The forward map `θ` maps every set partition (and in particular every separated partition) to a
run-sorted permutation. -/
theorem thetaMap_isRunSorted {n : ℕ} (P : SetPartition n) :
    IsRunSorted (thetaMap P) := by
  rcases thetaBlocks_spec P with ⟨hne, hdisj, hinc, hcov, _⟩
  exact isRunSorted_of_fBlocks hne hdisj hinc hcov (thetaMap P) (ofFn_thetaMap P)

/-- The right-to-left minima of `thetaMap P` coincide with the block minima of `P` when `P` is
separated. -/
theorem rlMin_thetaMap {n : ℕ} {P : SetPartition n} (hP : IsSeparatedPartition P) :
    rlMin (thetaMap P) = blockMins P := by
  let L := sortedBlocks P; let T := thetaBlocks P; let π := thetaMap P
  rcases sortedBlocks_spec P with ⟨hs_ne, _, _, hs_cov, hs_min⟩
  rcases thetaBlocks_spec P with ⟨ht_ne, _, ht_inc, ht_cov, ht_min⟩
  have hlen : T.length = L.length := (length_thetaBlocks P).trans (length_sortedBlocks P).symm
  ext x; rw [mem_rlMin_iff]; refine ⟨fun hx => ?_, fun hx j hj => ?_⟩
  · rcases ht_cov x with ⟨B, hBT, hxB⟩; rcases List.mem_iff_getElem.1 hBT with ⟨r, hrT, rfl⟩
    have hr : r < L.length := hlen ▸ hrT; rcases ht_min r hr hrT with ⟨hne_r, hmin_r⟩
    by_cases hxmin : x = T[r].min' hne_r
    · rw [hxmin, hmin_r, (hs_min r hr).2]
      exact (mem_sort (· ≤ ·)).1 (List.getElem_mem (by simpa [L, sortedBlocks_def] using hr))
    · have hfail s (hsT : s < T.length) (hrs : r < s)
          (hlt : T[s].min' (ht_ne _ (List.getElem_mem hsT)) < x) : False := lt_asymm hlt <| by
        have hxy := hx (π.symm (T[s].min' (ht_ne _ (List.getElem_mem hsT))))
          ((symm_lt_thetaMap P hrT hsT hxB (min'_mem _ _)).2 (Or.inl hrs))
        rwa [π.apply_symm_apply] at hxy
      have hxB' : x ∈ (L[r] \ tMoved L r) ∪ tMoved L (r + 1) := by
        rwa [← getElem_thetaBlocks P hr hrT]
      rcases mem_union.1 hxB' with hx_stay | hx_mov
      · have hxLr := (mem_sdiff.1 hx_stay).1
        have hxpos : 0 < x.1 := Nat.pos_of_ne_zero fun h => hxmin
          ((le_antisymm (Fin.le_def.2 (h ▸ Nat.zero_le _)) (min'_le _ _ hxLr)).trans hmin_r.symm)
        rcases hs_cov (predFin x) with ⟨Bs, hBs, hx1_Bs⟩
        rcases List.mem_iff_getElem.1 hBs with ⟨s, hs, rfl⟩
        have hrs : r < s := Nat.lt_of_not_ge fun hle => hle.eq_or_lt.elim
          (fun e => (isSeparatedPartition_iff_forall_parts.1 hP) _ (mem_sortedBlocks_iff.1
            (List.getElem_mem hr)) (predFin x) (e ▸ hx1_Bs) x hxLr (by dsimp [predFin]; omega))
          fun hlt => (mem_sdiff.1 hx_stay).2 <| by
            simp only [tMoved, show 0 < r by omega, hr, and_self, ↓reduceDIte]
            exact mem_thetaMoveSet_pred.2 ⟨hxLr, ⟨hs_ne _ (List.getElem_mem hr),
              fun h => hxmin (h.trans hmin_r.symm)⟩, hxpos, (mem_take_union _ _ _).2
                ⟨s, hlt, hs, hx1_Bs⟩⟩
        exact (hfail s (hlen ▸ hs) hrs ((ht_min s hs (hlen ▸ hs)).2 ▸
          lt_of_le_of_lt (min'_le _ _ hx1_Bs) (by change x.1 - 1 < x.1; omega))).elim
      · have hr1 : r + 1 < L.length := lt_of_not_ge fun hge =>
          notMem_empty x ((tMoved_le L hge) ▸ hx_mov)
        simp only [tMoved, Nat.zero_lt_succ, hr1, and_self, ↓reduceDIte,
          mem_thetaMoveSet_pred] at hx_mov
        exact (hfail (r + 1) (hlen ▸ hr1) (Nat.lt_succ_self r) ((ht_min (r + 1) hr1 _).2 ▸
          lt_of_le_of_ne (min'_le _ _ hx_mov.1) hx_mov.2.1.2.symm)).elim
  · rcases List.mem_iff_getElem.1 ((mem_sort (· ≤ ·)).2 hx) with ⟨r, hrM, rfl⟩
    have hr : r < L.length := by simpa [L, sortedBlocks_def] using hrM
    have hrT : r < T.length := hlen ▸ hr
    have hx_min : ((blockMins P).sort (· ≤ ·))[r]'hrM = T[r].min' (ht_ne _ (List.getElem_mem
        hrT)) := (hs_min r hr).2.symm.trans (ht_min r hr hrT).2.symm
    rcases ht_cov (π j) with ⟨B, hBT, hyB⟩; rcases List.mem_iff_getElem.1 hBT with ⟨s, hsT, rfl⟩
    rw [show j = π.symm (π j) from (π.symm_apply_apply j).symm,
      symm_lt_thetaMap P hrT hsT (hx_min ▸ min'_mem _ _) hyB] at hj
    exact hj.elim (fun hrs => hx_min ▸ lt_of_lt_of_le (min'_lt_pw ht_inc hrT hsT hrs _ _)
      (min'_le _ _ hyB)) fun ⟨_, hxy⟩ => hxy

/-- For a separated partition `P`, the number of right-to-left minima of `thetaMap P` equals the
number of blocks `#P.parts`. -/
theorem rlMinCount_thetaMap {n : ℕ} {P : SetPartition n} (hP : IsSeparatedPartition P) :
    rlMinCount (thetaMap P) = #P.parts := by
  rw [rlMinCount_def, rlMin_thetaMap hP, card_blockMins]

end

end Papers.arxiv_2101_07081
