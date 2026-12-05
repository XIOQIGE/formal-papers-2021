module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Majid Farhadi, Alejandro Toriello, Prasad
   Tetali, "The Traveling Firefighter Problem", arXiv:2107.10454,
   https://arxiv.org/abs/2107.10454. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10454.EuclideanSubdiv

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertical Atomic-Walk Patching & Portal Snapping Primitives (`main.tex:507-510`)

This module implements the three vertical atomic-walk operations underlying Arora's 4-phase
structure theorem:

1. `vertBridge`: exact-length vertical bridge along `x = u - 1/2` staying inside a single column
   `cx ∈ {u - 1, u}`, creating zero vertical crossings and only horizontal crossings at
   `x = u - 1/2` strictly between the endpoint rows.
2. `patchVertPred`: splits a `ValidAtomicWalk` at any selected subset of vertical crossings of
   line `u` inside `[lo, hi]` and applies `arora_segment_patch`, preserving all unselected
   crossings 1-to-1 in multiset (including every other vertical line `u' ≠ u`), replacing the `c`
   selected crossings with `2` copies of `min y` (even `c`) or `1` copy of `max y` (odd `c`),
   preserving all visited leaf centers, and adding length at most `6 * (hi - lo)`.
3. `snapVertLine`: snaps every strict-interior vertical crossing of line `u` within each
   level-`lineLevel D u` interval to its nearest level-`lineLevel D u` portal at added length
   at most `2^(D - lineLevel D u) / m` per crossing, creating only corner horizontal crossings.
-/

public section

namespace Papers.arxiv_2107_10454

open scoped BigOperators

/-! ### List Splitting & Multiset Helpers -/

section ListSplitting

/-- Appending two nonempty lists splits `consecutivePairs` cleanly at the join transition. -/
theorem consecutivePairs_append {α : Type*} (A B : List α) (hA : A ≠ []) (hB : B ≠ []) :
    (A ++ B).consecutivePairs =
      A.consecutivePairs ++ (A.getLast hA, B.head hB) :: B.consecutivePairs := by
  induction A with
  | nil => exact absurd rfl hA
  | cons a tl ih =>
    cases tl with
    | nil =>
      cases B with
      | nil => exact absurd rfl hB
      | cons b btl => simp [List.consecutivePairs]
    | cons a₂ tl' =>
      have hne : a₂ :: tl' ≠ [] := List.cons_ne_nil _ _
      simp only [List.cons_append, List.consecutivePairs_cons_cons, List.getLast_cons hne]
      rw [← List.cons_append, ih hne]

private theorem two_le_filter_of_distinct_indices {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (x : α) {i j : ℕ} (_ : i < j) (hj : j < l.length),
      l[i]'(by omega) = x → l[j]'hj = x → 2 ≤ (l.filter fun y ↦ decide (y = x)).length
  | [], _, _, _, _, hj, _, _ => by simp at hj
  | a :: tl, x, 0, j + 1, _, hj, hi_eq, hj_eq => by
    simp only [List.getElem_cons_zero] at hi_eq
    subst hi_eq
    rw [List.filter_cons, decide_eq_true rfl, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      List.length_cons]
    have hmem : a ∈ tl.filter (fun y ↦ decide (y = a)) :=
      List.mem_filter.mpr ⟨hj_eq ▸ List.getElem_mem (by simpa using hj), decide_eq_true rfl⟩
    have hpos : 0 < (tl.filter fun y ↦ decide (y = a)).length := List.length_pos_of_mem hmem
    omega
  | a :: tl, x, i + 1, j + 1, hij, hj, hi_eq, hj_eq => by
    have hrec := two_le_filter_of_distinct_indices tl x (i := i) (j := j) (by omega)
      (by simpa using hj) (by simpa using hi_eq) (by simpa using hj_eq)
    rw [List.filter_cons]
    split_ifs <;> simp <;> omega

private theorem list_perm_filter_append_filter_not {α : Type*} (p : α → Bool) :
    ∀ L : List α, L.Perm (L.filter p ++ L.filter fun x ↦ !p x)
  | [] => by simp
  | a :: tl => by
    have ih := list_perm_filter_append_filter_not p tl
    rw [List.filter_cons, List.filter_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (List.Perm.cons a ih).trans List.perm_middle.symm
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact List.Perm.cons a ih

private theorem getElem_pair_mem_consecutivePairs {α : Type*} :
    ∀ (l : List α) (i : ℕ) (hi : i + 1 < l.length),
      (l[i]'(by omega), l[i + 1]'hi) ∈ l.consecutivePairs
  | [], _, hi => by simp at hi
  | [_], _, hi => by simp at hi
  | a :: b :: tl, 0, _ => by rw [List.consecutivePairs_cons_cons]; exact List.mem_cons_self
  | _ :: b :: tl, i + 1, hi => by
    rw [List.consecutivePairs_cons_cons]
    exact List.mem_cons_of_mem _ (getElem_pair_mem_consecutivePairs (b :: tl) i (by simpa using hi))

private theorem inLeafCell_mkPt {D : ℕ} {cx cy : Fin (2 ^ D)} {x y : ℝ}
    (hx : (cx.val : ℝ) - 1 / 2 ≤ x ∧ x ≤ (cx.val : ℝ) + 1 / 2)
    (hy : (cy.val : ℝ) - 1 / 2 ≤ y ∧ y ≤ (cy.val : ℝ) + 1 / 2) :
    inLeafCell D cx cy (mkPt x y) := by
  rw [inLeafCell_iff, ptX_mkPt, ptY_mkPt]
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

private theorem head_getElem_zero_of_flatten {α : Type*} {L : List (List α)} {W : List α}
    (hL_pos : 0 < L.length) (h0_ne : (L[0]'hL_pos) ≠ []) (hW_ne : W ≠ []) (hfl : L.flatten = W) :
    (L[0]'hL_pos).head h0_ne = W.head hW_ne := by
  cases L with
  | nil => simp at hL_pos
  | cons p ps =>
    rw [List.flatten_cons] at hfl
    subst hfl
    exact (List.head_append_of_ne_nil h0_ne).symm

private theorem perm_flatMap_append {α β : Type*} (f g h : α → List β) :
    ∀ l : List α, (∀ a ∈ l, (f a).Perm (g a ++ h a)) →
      (l.flatMap f).Perm (l.flatMap g ++ l.flatMap h)
  | [], _ => by simp
  | a :: tl, hall => by
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons]
    have h1 := hall a List.mem_cons_self
    have h2 := perm_flatMap_append f g h tl fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
    refine (h1.append h2).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

private theorem getLast_getElem_last_of_flatten {α : Type*} {L : List (List α)} {W : List α}
    {c : ℕ} (hL_len : L.length = c + 1) (hc_ne : (L[c]'(by omega)) ≠ [])
    (hW_ne : W ≠ []) (hfl : L.flatten = W) :
    (L[c]'(by omega)).getLast hc_ne = W.getLast hW_ne := by
  have hne : L ≠ [] := by intro h; rw [h] at hL_len; simp at hL_len
  have hgl : L.getLast hne = L[c]'(by omega) := by
    rw [List.getLast_eq_getElem]; congr 1; omega
  have hsp : L = L.dropLast ++ [L[c]'(by omega)] := by
    have := (List.dropLast_append_getLast hne).symm; rwa [hgl] at this
  rw [hsp, List.flatten_append, List.flatten_singleton] at hfl
  subst hfl
  rw [List.getLast_append_of_ne_nil _ hc_ne]

private theorem adjSteps_of_mem_consecutivePairs {D : ℕ} :
    ∀ (l : List (AtomicStep D)),
      (∀ (k : ℕ) (hk : k + 1 < l.length), AdjSteps (l[k]'(by omega)) (l[k + 1]'hk)) →
      ∀ e ∈ l.consecutivePairs, AdjSteps e.1 e.2
  | [], _, _, h => by simp [List.consecutivePairs] at h
  | [_], _, _, h => by simp [List.consecutivePairs] at h
  | a :: b :: tl, hadj, e, he => by
    rw [List.consecutivePairs_cons_cons] at he
    rcases List.mem_cons.mp he with rfl | htl
    · exact hadj 0 (by simp)
    · exact adjSteps_of_mem_consecutivePairs (b :: tl)
        (fun k hk ↦ hadj (k + 1) (by simpa using hk)) e htl

private theorem head_head_of_flatten_cons {α : Type*} {L : List (List α)} {b : α} {tl : List α}
    (hne : L ≠ []) (hall : ∀ p ∈ L, p ≠ []) (hfl : L.flatten = b :: tl) :
    (L.head hne).head (hall _ (List.head_mem hne)) = b := by
  cases L with
  | nil => exact absurd rfl hne
  | cons p ps =>
    cases p with
    | nil => exact absurd rfl (hall [] List.mem_cons_self)
    | cons x xs =>
      simp only [List.flatten_cons, List.cons_append] at hfl
      simpa using congrArg List.head? hfl

/-- Split a nonempty list `W` at every consecutive transition where `P a b = true`. -/
def splitAtPred {α : Type*} (P : α → α → Bool) : List α → List (List α)
  | [] => []
  | [a] => [[a]]
  | a :: b :: tl =>
    if P a b then
      [a] :: splitAtPred P (b :: tl)
    else
      match splitAtPred P (b :: tl) with
      | [] => [[a]]
      | p :: ps => (a :: p) :: ps

theorem splitAtPred_flatten {α : Type*} (P : α → α → Bool) :
    ∀ l : List α, (splitAtPred P l).flatten = l
  | [] => rfl
  | [_] => rfl
  | a :: b :: tl => by
    unfold splitAtPred
    split_ifs with h
    · simp [splitAtPred_flatten P (b :: tl)]
    · have ih := splitAtPred_flatten P (b :: tl)
      cases hsp : splitAtPred P (b :: tl) with
      | nil => rw [hsp] at ih; simp at ih
      | cons p ps => rw [hsp] at ih; simpa using congrArg (a :: ·) ih

theorem splitAtPred_ne_nil_of_mem {α : Type*} (P : α → α → Bool) :
    ∀ (l : List α), ∀ p ∈ splitAtPred P l, p ≠ []
  | [], _, h => by simp [splitAtPred] at h
  | [a], p, h => by simp only [splitAtPred, List.mem_singleton] at h; subst h; simp
  | a :: b :: tl, p, h => by
    unfold splitAtPred at h
    split_ifs at h with hp
    · rcases List.mem_cons.mp h with rfl | htl
      · simp
      · exact splitAtPred_ne_nil_of_mem P (b :: tl) p htl
    · cases hsp : splitAtPred P (b :: tl) with
      | nil => rw [hsp] at h; simp only [List.mem_singleton] at h; subst h; simp
      | cons q qs =>
        rw [hsp] at h
        rcases List.mem_cons.mp h with rfl | htl
        · simp
        · exact splitAtPred_ne_nil_of_mem P (b :: tl) p (hsp ▸ List.mem_cons_of_mem _ htl)

theorem splitAtPred_length {α : Type*} (P : α → α → Bool) :
    ∀ (l : List α), l ≠ [] →
      (splitAtPred P l).length = (l.consecutivePairs.filter fun e ↦ P e.1 e.2).length + 1
  | [], h => absurd rfl h
  | [_], _ => by simp [splitAtPred, List.consecutivePairs]
  | a :: b :: tl, _ => by
    have ih := splitAtPred_length P (b :: tl) (List.cons_ne_nil _ _)
    unfold splitAtPred
    rw [List.consecutivePairs_cons_cons, List.filter_cons]
    split_ifs with hp
    · simp only [List.length_cons, ih]
    · cases hsp : splitAtPred P (b :: tl) with
      | nil => rw [hsp] at ih; simp at ih
      | cons q qs => rw [hsp] at ih; simpa using ih

/-- Transitions inside pieces plus cut transitions partition `l.consecutivePairs`. -/
theorem splitAtPred_consecutivePairs {α : Type*} (P : α → α → Bool) :
    ∀ (l : List α) (hne : l ≠ []),
      let pieces := splitAtPred P l
      (∀ p ∈ pieces, ∀ e ∈ p.consecutivePairs, P e.1 e.2 = false) ∧
      (∀ (i : ℕ) (hi : i + 1 < pieces.length),
        let p₁ := pieces[i]'(by omega)
        let p₂ := pieces[i + 1]'hi
        have h1 : p₁ ≠ [] := splitAtPred_ne_nil_of_mem P l p₁ (List.getElem_mem _)
        have h2 : p₂ ≠ [] := splitAtPred_ne_nil_of_mem P l p₂ (List.getElem_mem _)
        P (p₁.getLast h1) (p₂.head h2) = true) ∧
      (pieces.flatMap List.consecutivePairs).Perm
        (l.consecutivePairs.filter fun e ↦ !P e.1 e.2) ∧
      ((List.finRange (pieces.length - 1)).map fun i ↦
        let p₁ := pieces[i.val]'(by omega)
        let p₂ := pieces[i.val + 1]'(by omega)
        have h1 : p₁ ≠ [] := splitAtPred_ne_nil_of_mem P l p₁ (List.getElem_mem _)
        have h2 : p₂ ≠ [] := splitAtPred_ne_nil_of_mem P l p₂ (List.getElem_mem _)
        (p₁.getLast h1, p₂.head h2)) =
        l.consecutivePairs.filter fun e ↦ P e.1 e.2 := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons a tl ih =>
    intro _
    cases tl with
    | nil =>
      refine ⟨fun p hp e he ↦ by
          simp only [splitAtPred, List.mem_singleton] at hp; subst hp
          simp [List.consecutivePairs] at he,
        fun i hi ↦ by simp [splitAtPred] at hi,
        by simp [splitAtPred, List.consecutivePairs],
        by simp [splitAtPred, List.consecutivePairs]⟩
    | cons b tl' =>
      obtain ⟨hno, hcut, hperm, hcuts⟩ := ih (List.cons_ne_nil _ _)
      have hne_sp : splitAtPred P (b :: tl') ≠ [] := by
        have := splitAtPred_length P (b :: tl') (List.cons_ne_nil _ _)
        intro h; rw [h] at this; simp at this
      have hhd_b : ((splitAtPred P (b :: tl')).head hne_sp).head
          (splitAtPred_ne_nil_of_mem P _ _ (List.head_mem hne_sp)) = b :=
        head_head_of_flatten_cons hne_sp (splitAtPred_ne_nil_of_mem P _)
          (splitAtPred_flatten P (b :: tl'))
      by_cases hab : P a b = true
      · have hsp_eq : splitAtPred P (a :: b :: tl') = [a] :: splitAtPred P (b :: tl') := by
          rw [splitAtPred, ite_eq_left_iff.mpr fun h ↦ absurd hab h]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro p hp e he
          rw [hsp_eq] at hp
          rcases List.mem_cons.mp hp with rfl | htl
          · simp [List.consecutivePairs] at he
          · exact hno p htl e he
        · intro i hi
          have hi' : i + 1 < ([a] :: splitAtPred P (b :: tl')).length := by rwa [← hsp_eq]
          simp only [hsp_eq]
          cases i with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.getLast_singleton]
            have h0 : (splitAtPred P (b :: tl'))[0]'(by simpa using hi') =
                (splitAtPred P (b :: tl')).head hne_sp := (List.head_eq_getElem hne_sp).symm
            simp only [h0, hhd_b]; exact hab
          | succ i' => exact hcut i' (by simpa using hi')
        · rw [hsp_eq, List.flatMap_cons, List.consecutivePairs_cons_cons, List.filter_cons]
          simpa [hab, List.consecutivePairs] using hperm
        · rw [List.consecutivePairs_cons_cons, List.filter_cons,
            ite_eq_left_iff.mpr fun h ↦ absurd hab h]
          have hlen_sp : (splitAtPred P (b :: tl')).length =
              ((b :: tl').consecutivePairs.filter fun e ↦ P e.1 e.2).length + 1 :=
            splitAtPred_length P (b :: tl') (List.cons_ne_nil _ _)
          refine List.ext_getElem (by simp [hsp_eq, hlen_sp]) fun i hi _ ↦ ?_
          simp only [List.getElem_map]
          cases i with
          | zero =>
            simp only [hsp_eq, List.getElem_finRange, Fin.val_cast, List.getElem_cons_zero,
              List.getElem_cons_succ, List.getLast_singleton]
            have h0 : (splitAtPred P (b :: tl'))[0]'(by omega) =
                (splitAtPred P (b :: tl')).head hne_sp := (List.head_eq_getElem hne_sp).symm
            simp only [h0, hhd_b]
          | succ k =>
            have hk_lt : k < ((b :: tl').consecutivePairs.filter fun e ↦ P e.1 e.2).length := by
              simp only [List.length_map, List.length_finRange, hsp_eq, List.length_cons] at hi
              omega
            have hget := congrArg (fun L ↦ L[k]?) hcuts
            rw [List.getElem?_eq_getElem (by simp [hlen_sp]; omega),
              List.getElem?_eq_getElem hk_lt] at hget
            have hval := Option.some.inj hget
            simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast] at hval
            simpa only [hsp_eq, List.getElem_finRange, Fin.val_cast,
              List.getElem_cons_succ] using hval
      · have hhab : P a b = false := by cases h : P a b <;> simp_all
        cases hsp : splitAtPred P (b :: tl') with
        | nil => exact absurd hsp hne_sp
        | cons p ps =>
          have hsp_eq : splitAtPred P (a :: b :: tl') = (a :: p) :: ps := by
            rw [splitAtPred, ite_eq_right_iff.mpr (by simp [hhab]), hsp]
          have hp_ne : p ≠ [] := splitAtPred_ne_nil_of_mem P _ p (hsp ▸ List.mem_cons_self)
          have hp_hd : p.head hp_ne = b := by simpa [hsp] using hhd_b
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro q hq e he
            rw [hsp_eq] at hq
            rcases List.mem_cons.mp hq with rfl | htl
            · cases hp_eq : p with
              | nil => exact absurd hp_eq hp_ne
              | cons x xs =>
                have hxb : x = b := by simpa [hp_eq] using hp_hd
                subst hxb
                rw [hp_eq, List.consecutivePairs_cons_cons] at he
                rcases List.mem_cons.mp he with rfl | he'
                · exact hhab
                · exact hno p (hsp ▸ List.mem_cons_self) e (hp_eq ▸ he')
            · exact hno q (hsp ▸ List.mem_cons_of_mem _ htl) e he
          · intro i hi
            have hi' : i + 1 < ((a :: p) :: ps).length := by rwa [← hsp_eq]
            simp only [hsp_eq]
            cases i with
            | zero =>
              have h0 := hcut 0 (by simpa [hsp] using hi')
              simp only [hsp, List.getElem_cons_zero, List.getElem_cons_succ] at h0 ⊢
              rwa [List.getLast_cons hp_ne]
            | succ i' =>
              have hi'' := hcut (i' + 1) (by simpa [hsp] using hi')
              simpa [hsp] using hi''
          · rw [hsp_eq, List.flatMap_cons, List.consecutivePairs_cons_cons, List.filter_cons, hhab]
            have hcp_ap : (a :: p).consecutivePairs = (a, b) :: p.consecutivePairs := by
              cases hp_eq : p with
              | nil => exact absurd hp_eq hp_ne
              | cons x xs =>
                have hxb : x = b := by simpa [hp_eq] using hp_hd
                subst hxb; simp [List.consecutivePairs_cons_cons]
            rw [hcp_ap, List.cons_append]
            simp only [Bool.not_false, ↓reduceIte]
            rw [hsp, List.flatMap_cons] at hperm
            exact List.Perm.cons (a, b) hperm
          · rw [List.consecutivePairs_cons_cons, List.filter_cons, hhab]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hlen_sp : (p :: ps).length =
                ((b :: tl').consecutivePairs.filter fun e ↦ P e.1 e.2).length + 1 := by
              rw [← hsp]; exact splitAtPred_length P (b :: tl') (List.cons_ne_nil _ _)
            refine List.ext_getElem (by simp [hsp_eq]; simp at hlen_sp; omega) fun i hi _ ↦ ?_
            have hi_lt : i < ((b :: tl').consecutivePairs.filter fun e ↦ P e.1 e.2).length := by
              simp only [List.length_map, List.length_finRange, hsp_eq, List.length_cons] at hi
              simp only [List.length_cons] at hlen_sp; omega
            have hget := congrArg (fun L ↦ L[i]?) hcuts
            rw [List.getElem?_eq_getElem (by simp [hsp]; simp at hlen_sp; omega),
              List.getElem?_eq_getElem hi_lt] at hget
            have hval := Option.some.inj hget
            simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast] at hval ⊢
            cases i with
            | zero =>
              simp only [hsp, List.getElem_cons_zero, List.getElem_cons_succ] at hval
              simpa only [hsp_eq, List.getElem_cons_zero, List.getElem_cons_succ,
                List.getLast_cons hp_ne] using hval
            | succ k =>
              simp only [hsp, List.getElem_cons_succ] at hval
              simpa only [hsp_eq, List.getElem_cons_succ] using hval

end ListSplitting

/-! ### Exact Vertical Bridges Along `x = u - 1/2` -/

section VertBridges

/-- Upward vertical bridge along `x = u - 1/2` in fixed column `cx` from `(cy₁, y₁)` to
`(cy₂, y₂)` when `cy₁ ≤ cy₂`. -/
private noncomputable def vertBridgeUp {D : ℕ} (u : ℕ) (cx : Fin (2 ^ D))
    (hx : (cx.val : ℝ) - 1 / 2 ≤ (u : ℝ) - 1 / 2 ∧ (u : ℝ) - 1 / 2 ≤ (cx.val : ℝ) + 1 / 2) :
    ∀ (d : ℕ) (cy₁ cy₂ : Fin (2 ^ D)), cy₂.val - cy₁.val = d → cy₁.val ≤ cy₂.val →
      ∀ (y₁ y₂ : ℝ),
        ((cy₁.val : ℝ) - 1 / 2 ≤ y₁ ∧ y₁ ≤ (cy₁.val : ℝ) + 1 / 2) →
        ((cy₂.val : ℝ) - 1 / 2 ≤ y₂ ∧ y₂ ≤ (cy₂.val : ℝ) + 1 / 2) →
        List (AtomicStep D)
  | 0, cy₁, cy₂, hd, hle, y₁, y₂, hy₁, hy₂ =>
    have heq : cy₁ = cy₂ := Fin.ext (by omega)
    [⟨cx, cy₁, mkPt ((u : ℝ) - 1 / 2) y₁, mkPt ((u : ℝ) - 1 / 2) y₂,
      inLeafCell_mkPt hx hy₁, inLeafCell_mkPt hx ⟨heq ▸ hy₂.1, heq ▸ hy₂.2⟩⟩]
  | d + 1, cy₁, cy₂, hd, hle, y₁, y₂, hy₁, hy₂ =>
    let ymid : ℝ := (cy₁.val : ℝ) + 1 / 2
    let cy' : Fin (2 ^ D) := ⟨cy₁.val + 1, by omega⟩
    have hmid₁ : (cy₁.val : ℝ) - 1 / 2 ≤ ymid ∧ ymid ≤ (cy₁.val : ℝ) + 1 / 2 :=
      ⟨by dsimp only [ymid]; linarith, le_rfl⟩
    have hmid₂ : (cy'.val : ℝ) - 1 / 2 ≤ ymid ∧ ymid ≤ (cy'.val : ℝ) + 1 / 2 := by
      dsimp only [cy', ymid]; push_cast; constructor <;> linarith
    ⟨cx, cy₁, mkPt ((u : ℝ) - 1 / 2) y₁, mkPt ((u : ℝ) - 1 / 2) ymid,
      inLeafCell_mkPt hx hy₁, inLeafCell_mkPt hx hmid₁⟩ ::
    vertBridgeUp u cx hx d cy' cy₂ (by dsimp [cy']; omega) (by dsimp [cy']; omega) ymid y₂ hmid₂ hy₂

private theorem vertBridgeUp_spec {D : ℕ} (u : ℕ) (cx : Fin (2 ^ D))
    (hx : (cx.val : ℝ) - 1 / 2 ≤ (u : ℝ) - 1 / 2 ∧ (u : ℝ) - 1 / 2 ≤ (cx.val : ℝ) + 1 / 2) :
    ∀ (d : ℕ) (cy₁ cy₂ : Fin (2 ^ D)) (hd : cy₂.val - cy₁.val = d) (hle : cy₁.val ≤ cy₂.val)
      (y₁ y₂ : ℝ)
      (hy₁ : (cy₁.val : ℝ) - 1 / 2 ≤ y₁ ∧ y₁ ≤ (cy₁.val : ℝ) + 1 / 2)
      (hy₂ : (cy₂.val : ℝ) - 1 / 2 ≤ y₂ ∧ y₂ ≤ (cy₂.val : ℝ) + 1 / 2),
      let W := vertBridgeUp u cx hx d cy₁ cy₂ hd hle y₁ y₂ hy₁ hy₂
      ValidAtomicWalk W ∧
      (∀ hne : W ≠ [], (W.head hne).cx = cx ∧ (W.head hne).cy = cy₁ ∧
        (W.head hne).p = mkPt ((u : ℝ) - 1 / 2) y₁) ∧
      (∀ hne : W ≠ [], (W.getLast hne).cx = cx ∧ (W.getLast hne).cy = cy₂ ∧
        (W.getLast hne).q = mkPt ((u : ℝ) - 1 / 2) y₂) ∧
      walkAtomicLen W = |y₁ - y₂| ∧
      (∀ s ∈ W, s.cx = cx) ∧
      vertCrossList W = [] ∧
      (∀ e ∈ horizCrossList W,
        e.2 = (u : ℝ) - 1 / 2 ∧ cy₁.val < e.1 ∧ e.1 ≤ cy₂.val) := by
  intro d
  induction d with
  | zero =>
    intro cy₁ cy₂ hd hle y₁ y₂ hy₁ hy₂
    have heq : cy₁ = cy₂ := Fin.ext (by omega)
    refine ⟨⟨List.cons_ne_nil _ _, fun i hi ↦ by simp [vertBridgeUp] at hi⟩,
      fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ ↦ ⟨rfl, heq, rfl⟩, ?_,
      fun s hs ↦ by simp only [vertBridgeUp, List.mem_singleton] at hs; subst hs; rfl,
      by simp [vertBridgeUp, vertCrossList_singleton],
      fun e he ↦ by simp [vertBridgeUp, horizCrossList_singleton] at he⟩
    simp only [vertBridgeUp, walkAtomicLen_cons, walkAtomicLen_nil, add_zero, AtomicStep.len_eq,
      dist_mkPt_vertical]
  | succ d ih =>
    intro cy₁ cy₂ hd hle y₁ y₂ hy₁ hy₂
    let ymid : ℝ := (cy₁.val : ℝ) + 1 / 2
    let cy' : Fin (2 ^ D) := ⟨cy₁.val + 1, by omega⟩
    have hmid₁ : (cy₁.val : ℝ) - 1 / 2 ≤ ymid ∧ ymid ≤ (cy₁.val : ℝ) + 1 / 2 :=
      ⟨by dsimp only [ymid]; linarith, le_rfl⟩
    have hmid₂ : (cy'.val : ℝ) - 1 / 2 ≤ ymid ∧ ymid ≤ (cy'.val : ℝ) + 1 / 2 := by
      dsimp only [cy', ymid]; push_cast; constructor <;> linarith
    have hrec := ih cy' cy₂ (by dsimp [cy']; omega) (by dsimp [cy']; omega) ymid y₂ hmid₂ hy₂
    obtain ⟨hval, hhd, hgl, hlen, hcx_all, hvc, hhc⟩ := hrec
    set tail := vertBridgeUp u cx hx d cy' cy₂ (by dsimp [cy']; omega)
      (by dsimp [cy']; omega) ymid y₂ hmid₂ hy₂
    set s0 : AtomicStep D :=
      ⟨cx, cy₁, mkPt ((u : ℝ) - 1 / 2) y₁, mkPt ((u : ℝ) - 1 / 2) ymid,
        inLeafCell_mkPt hx hy₁, inLeafCell_mkPt hx hmid₁⟩
    obtain ⟨hhd_x, hhd_y, hhd_p⟩ := hhd hval.1
    have hadj0 : AdjSteps s0 (tail.head hval.1) :=
      ⟨hhd_p.symm, Or.inr (Or.inr ⟨hhd_x.symm, Or.inl (by rw [hhd_y])⟩)⟩
    have hval_all : ValidAtomicWalk (s0 :: tail) :=
      ValidAtomicWalk.append (W₁ := [s0])
        ⟨List.cons_ne_nil _ _, fun _ hi ↦ by simp at hi⟩ hval hadj0
    have hW_eq : vertBridgeUp u cx hx (d + 1) cy₁ cy₂ hd hle y₁ y₂ hy₁ hy₂ = s0 :: tail := rfl
    dsimp only; rw [hW_eq]
    refine ⟨hval_all, fun _ ↦ ⟨rfl, rfl, rfl⟩,
      fun _ ↦ by simpa only [List.getLast_cons hval.1] using hgl hval.1, ?_, ?_, ?_, ?_⟩
    · rw [walkAtomicLen_cons, hlen]
      have hs0_len : s0.len = ymid - y₁ := by
        simp only [AtomicStep.len_eq, s0, dist_mkPt_vertical]
        rw [abs_sub_comm, abs_of_nonneg (by dsimp only [ymid]; linarith [hy₁.2])]
      have hcy1_lt : (cy₁.val : ℝ) + 1 ≤ (cy₂.val : ℝ) := by
        exact_mod_cast (show cy₁.val + 1 ≤ cy₂.val by omega)
      have hy_le : ymid ≤ y₂ := by dsimp only [ymid]; linarith [hy₂.1]
      have h1_le : y₁ ≤ y₂ := by dsimp only [ymid] at hy_le; linarith [hy₁.2]
      rw [hs0_len, abs_sub_comm ymid y₂, abs_of_nonneg (by linarith),
        abs_sub_comm y₁ y₂, abs_of_nonneg (by linarith)]
      ring
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hm
      · rfl
      · exact hcx_all s hm
    · cases htail : tail with
      | nil => exact absurd htail hval.1
      | cons s1 tl =>
        simp only [htail, List.head_cons] at hhd_x
        rw [vertCrossList_eq_filterMap]
        rw [List.consecutivePairs_cons_cons, List.filterMap_cons]
        have h1 : ¬ (s0.cy = s1.cy ∧ s0.cx.val + 1 = s1.cx.val) := fun h ↦ by
          have := congrArg Fin.val hhd_x; dsimp [s0] at h; omega
        have h2 : ¬ (s0.cy = s1.cy ∧ s1.cx.val + 1 = s0.cx.val) := fun h ↦ by
          have := congrArg Fin.val hhd_x; dsimp [s0] at h; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        simpa [vertCrossList_eq_filterMap, htail] using hvc
    · intro e he
      cases htail : tail with
      | nil => exact absurd htail hval.1
      | cons s1 tl =>
        simp only [htail, List.head_cons] at hhd_x hhd_y
        rw [horizCrossList_eq_filterMap] at he
        rw [htail, List.consecutivePairs_cons_cons, List.filterMap_cons] at he
        have hstep : s0.cx = s1.cx ∧ s0.cy.val + 1 = s1.cy.val :=
          ⟨hhd_x.symm, by rw [hhd_y]⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hstep h] at he
        rcases List.mem_cons.mp he with rfl | htl
        · refine ⟨by simp [s0], by rw [hhd_y]; dsimp [cy']; omega,
            by rw [hhd_y]; dsimp [cy']; omega⟩
        · obtain ⟨hx_e, hlo_e, hhi_e⟩ :=
            hhc e (by simpa [horizCrossList_eq_filterMap, htail] using htl)
          exact ⟨hx_e, by dsimp [cy'] at hlo_e; omega, hhi_e⟩

/-- Bidirectional exact vertical bridge along `x = u - 1/2` in fixed column `cx` from
`(cy₁, y₁)` to `(cy₂, y₂)`. -/
noncomputable def vertBridge {D : ℕ} (u : ℕ) (cx : Fin (2 ^ D))
    (hx : (cx.val : ℝ) - 1 / 2 ≤ (u : ℝ) - 1 / 2 ∧ (u : ℝ) - 1 / 2 ≤ (cx.val : ℝ) + 1 / 2)
    (cy₁ cy₂ : Fin (2 ^ D)) (y₁ y₂ : ℝ)
    (hy₁ : (cy₁.val : ℝ) - 1 / 2 ≤ y₁ ∧ y₁ ≤ (cy₁.val : ℝ) + 1 / 2)
    (hy₂ : (cy₂.val : ℝ) - 1 / 2 ≤ y₂ ∧ y₂ ≤ (cy₂.val : ℝ) + 1 / 2) :
    List (AtomicStep D) :=
  if hle : cy₁.val ≤ cy₂.val then
    vertBridgeUp u cx hx (cy₂.val - cy₁.val) cy₁ cy₂ rfl hle y₁ y₂ hy₁ hy₂
  else
    revAtomicWalk (vertBridgeUp u cx hx (cy₁.val - cy₂.val) cy₂ cy₁ rfl (by omega) y₂ y₁ hy₂ hy₁)

theorem vertCrossRowList_revAtomicWalk {D : ℕ} (W : List (AtomicStep D))
    (hch : ∀ (i : ℕ) (hi : i + 1 < W.length), (W[i]'(by omega)).q = (W[i + 1]'hi).p) :
    vertCrossRowList (revAtomicWalk W) = (vertCrossRowList W).reverse := by
  induction W with
  | nil => simp [revAtomicWalk_nil, vertCrossRowList_nil]
  | cons a tl ih =>
    cases tl with
    | nil => simp [revAtomicWalk_singleton, vertCrossRowList_singleton]
    | cons b tl' =>
      have hab : a.q = b.p := hch 0 (by simp)
      have hch' : ∀ (i : ℕ) (hi : i + 1 < (b :: tl').length),
          ((b :: tl')[i]'(by omega)).q = ((b :: tl')[i + 1]'hi).p :=
        fun i hi ↦ hch (i + 1) (by simpa using hi)
      have hih := ih hch'
      have hrev_eq : revAtomicWalk (a :: b :: tl') =
          revAtomicWalk (b :: tl') ++ [a.rev] :=
        revAtomicWalk_cons a (b :: tl')
      have hcp_app : (revAtomicWalk (b :: tl') ++ [a.rev]).consecutivePairs =
          (revAtomicWalk (b :: tl')).consecutivePairs ++ [(b.rev, a.rev)] := by
        have hne : revAtomicWalk (b :: tl') ≠ [] := revAtomicWalk_ne_nil (List.cons_ne_nil _ _)
        have hgl : (revAtomicWalk (b :: tl')).getLast hne = b.rev :=
          revAtomicWalk_getLast (List.cons_ne_nil _ _)
        rw [consecutivePairs_append _ _ hne (List.cons_ne_nil _ _), hgl]
        simp [List.consecutivePairs]
      let f : AtomicStep D × AtomicStep D → Option (ℕ × ℕ × ℝ) := fun e ↦
        if e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val then
          some (e.2.cx.val, e.1.cy.val, ptY e.1.q)
        else if e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val then
          some (e.1.cx.val, e.1.cy.val, ptY e.1.q)
        else none
      have hlast : f (b.rev, a.rev) = f (a, b) := by
        dsimp only [f]
        rw [AtomicStep.rev_cx, AtomicStep.rev_cy, AtomicStep.rev_cx, AtomicStep.rev_cy,
          AtomicStep.rev_q]
        have hpy : ptY b.p = ptY a.q := congrArg ptY hab.symm
        rw [hpy]
        by_cases h1 : a.cy = b.cy ∧ a.cx.val + 1 = b.cx.val
        · have h1r : ¬ (b.cy = a.cy ∧ b.cx.val + 1 = a.cx.val) := fun h ↦ by omega
          have h2r : b.cy = a.cy ∧ a.cx.val + 1 = b.cx.val := ⟨h1.1.symm, h1.2⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
            ite_eq_right_iff.mpr fun h ↦ absurd h h1r,
            ite_eq_left_iff.mpr fun h ↦ absurd h2r h, h1.1]
        · by_cases h2 : a.cy = b.cy ∧ b.cx.val + 1 = a.cx.val
          · have h1r : b.cy = a.cy ∧ b.cx.val + 1 = a.cx.val := ⟨h2.1.symm, h2.2⟩
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
              ite_eq_left_iff.mpr fun h ↦ absurd h1r h, h2.1]
          · have h1r : ¬ (b.cy = a.cy ∧ b.cx.val + 1 = a.cx.val) :=
              fun h ↦ h2 ⟨h.1.symm, h.2⟩
            have h2r : ¬ (b.cy = a.cy ∧ a.cx.val + 1 = b.cx.val) :=
              fun h ↦ h1 ⟨h.1.symm, h.2⟩
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_right_iff.mpr fun h ↦ absurd h h2,
              ite_eq_right_iff.mpr fun h ↦ absurd h h1r,
              ite_eq_right_iff.mpr fun h ↦ absurd h h2r]
      rw [hrev_eq]
      change (revAtomicWalk (b :: tl') ++ [a.rev]).consecutivePairs.filterMap f =
        ((a :: b :: tl').consecutivePairs.filterMap f).reverse
      rw [hcp_app, List.filterMap_append, List.consecutivePairs_cons_cons, List.filterMap_cons,
        List.filterMap_cons, List.filterMap_nil, hlast]
      have hih' : (revAtomicWalk (b :: tl')).consecutivePairs.filterMap f =
          ((b :: tl').consecutivePairs.filterMap f).reverse := hih
      rw [hih']
      cases f (a, b) <;> simp

theorem vertCrossList_revAtomicWalk {D : ℕ} (W : List (AtomicStep D))
    (hch : ∀ (i : ℕ) (hi : i + 1 < W.length), (W[i]'(by omega)).q = (W[i + 1]'hi).p) :
    vertCrossList (revAtomicWalk W) = (vertCrossList W).reverse := by
  rw [vertCrossList_eq_map_rowList, vertCrossList_eq_map_rowList,
    vertCrossRowList_revAtomicWalk W hch, List.map_reverse]

theorem horizCrossColList_revAtomicWalk {D : ℕ} (W : List (AtomicStep D))
    (hch : ∀ (i : ℕ) (hi : i + 1 < W.length), (W[i]'(by omega)).q = (W[i + 1]'hi).p) :
    horizCrossColList (revAtomicWalk W) = (horizCrossColList W).reverse := by
  have hswap_rev : (revAtomicWalk W).map AtomicStep.swapXY =
      revAtomicWalk (W.map AtomicStep.swapXY) := by
    rw [revAtomicWalk_eq, revAtomicWalk_eq, List.map_reverse, List.map_map, List.map_map]
    congr 1
  rw [← vertCrossRowList_swapXY, hswap_rev, vertCrossRowList_revAtomicWalk, vertCrossRowList_swapXY]
  intro i hi
  simp only [List.getElem_map, AtomicStep.swapXY_p, AtomicStep.swapXY_q]
  exact congrArg swapPt (hch i (by simpa using hi))

theorem horizCrossList_revAtomicWalk {D : ℕ} (W : List (AtomicStep D))
    (hch : ∀ (i : ℕ) (hi : i + 1 < W.length), (W[i]'(by omega)).q = (W[i + 1]'hi).p) :
    horizCrossList (revAtomicWalk W) = (horizCrossList W).reverse := by
  rw [horizCrossList_eq_map_colList, horizCrossList_eq_map_colList,
    horizCrossColList_revAtomicWalk W hch, List.map_reverse]

theorem vertBridge_spec {D : ℕ} (u : ℕ) (cx : Fin (2 ^ D))
    (hx : (cx.val : ℝ) - 1 / 2 ≤ (u : ℝ) - 1 / 2 ∧ (u : ℝ) - 1 / 2 ≤ (cx.val : ℝ) + 1 / 2)
    (cy₁ cy₂ : Fin (2 ^ D)) (y₁ y₂ : ℝ)
    (hy₁ : (cy₁.val : ℝ) - 1 / 2 ≤ y₁ ∧ y₁ ≤ (cy₁.val : ℝ) + 1 / 2)
    (hy₂ : (cy₂.val : ℝ) - 1 / 2 ≤ y₂ ∧ y₂ ≤ (cy₂.val : ℝ) + 1 / 2) :
    let W := vertBridge u cx hx cy₁ cy₂ y₁ y₂ hy₁ hy₂
    ValidAtomicWalk W ∧
    (∀ hne : W ≠ [], (W.head hne).cx = cx ∧ (W.head hne).cy = cy₁ ∧
      (W.head hne).p = mkPt ((u : ℝ) - 1 / 2) y₁) ∧
    (∀ hne : W ≠ [], (W.getLast hne).cx = cx ∧ (W.getLast hne).cy = cy₂ ∧
      (W.getLast hne).q = mkPt ((u : ℝ) - 1 / 2) y₂) ∧
    walkAtomicLen W = |y₁ - y₂| ∧
    (∀ s ∈ W, s.cx = cx) ∧
    vertCrossList W = [] ∧
    (∀ e ∈ horizCrossList W,
      e.2 = (u : ℝ) - 1 / 2 ∧ min cy₁.val cy₂.val < e.1 ∧ e.1 ≤ max cy₁.val cy₂.val) := by
  dsimp only [vertBridge]
  split_ifs with hle
  · obtain ⟨hval, hhd, hgl, hlen, hcx, hvc, hhc⟩ :=
      vertBridgeUp_spec u cx hx (cy₂.val - cy₁.val) cy₁ cy₂ rfl hle y₁ y₂ hy₁ hy₂
    refine ⟨hval, hhd, hgl, hlen, hcx, hvc, fun e he ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hhc e he
    exact ⟨h1, by omega, by omega⟩
  · obtain ⟨hval, hhd, hgl, hlen, hcx, hvc, hhc⟩ :=
      vertBridgeUp_spec u cx hx (cy₁.val - cy₂.val) cy₂ cy₁ rfl (by omega) y₂ y₁ hy₂ hy₁
    set U := vertBridgeUp u cx hx (cy₁.val - cy₂.val) cy₂ cy₁ rfl (by omega) y₂ y₁ hy₂ hy₁
    have hch : ∀ (i : ℕ) (hi : i + 1 < U.length), (U[i]'(by omega)).q = (U[i + 1]'hi).p :=
      fun i hi ↦ (hval.2 i hi).1
    refine ⟨hval.rev, fun hne ↦ ?_, fun hne ↦ ?_, ?_, fun s hs ↦ ?_, ?_, fun e he ↦ ?_⟩
    · rw [revAtomicWalk_head hval.1]; exact hgl hval.1
    · rw [revAtomicWalk_getLast hval.1]; exact hhd hval.1
    · rw [walkAtomicLen_revAtomicWalk, hlen, abs_sub_comm]
    · rw [mem_revAtomicWalk] at hs
      obtain ⟨s', hs', rfl⟩ := hs; exact hcx s' hs'
    · rw [vertCrossList_revAtomicWalk U hch, hvc]; rfl
    · rw [horizCrossList_revAtomicWalk U hch, List.mem_reverse] at he
      obtain ⟨h1, h2, h3⟩ := hhc e he
      exact ⟨h1, by omega, by omega⟩

end VertBridges

/-! ### Applying `arora_segment_patch` to Any Selected Subset of Vertical Crossings -/

section VertPatchApply

/-- Concatenation helper for chaining nonempty atomic walks (`flatMap` spec). -/
private theorem joinValidAtomicWalks {D : ℕ} :
    ∀ (parts : List (List (AtomicStep D))) (hne : parts ≠ [])
      (hall : ∀ p ∈ parts, ValidAtomicWalk p),
      (∀ (i : ℕ) (hi : i + 1 < parts.length),
        let p₁ := parts[i]'(by omega)
        let p₂ := parts[i + 1]'hi
        AdjSteps (p₁.getLast (hall p₁ (List.getElem_mem _)).1)
          (p₂.head (hall p₂ (List.getElem_mem _)).1)) →
      let W := parts.flatten
      ValidAtomicWalk W ∧
      (∀ hW : W ≠ [], W.head hW = (parts.head hne).head (hall _ (List.head_mem hne)).1) ∧
      (∀ hW : W ≠ [],
        W.getLast hW = (parts.getLast hne).getLast (hall _ (List.getLast_mem hne)).1) ∧
      walkAtomicLen W = (parts.map walkAtomicLen).sum ∧
      (W.consecutivePairs).Perm
        (parts.flatMap List.consecutivePairs ++
          (List.finRange (parts.length - 1)).map fun i ↦
            let p₁ := parts[i.val]'(by omega)
            let p₂ := parts[i.val + 1]'(by omega)
            (p₁.getLast (hall p₁ (List.getElem_mem _)).1,
             p₂.head (hall p₂ (List.getElem_mem _)).1)) := by
  intro parts
  induction parts with
  | nil => intro hne; exact absurd rfl hne
  | cons p tl ih =>
    intro _ hall hjoin
    have hp_val : ValidAtomicWalk p := hall p List.mem_cons_self
    cases tl with
    | nil =>
      refine ⟨by simpa using hp_val, fun _ ↦ by simp, fun _ ↦ by simp, by simp, by simp⟩
    | cons q tl' =>
      have hall' : ∀ r ∈ q :: tl', ValidAtomicWalk r :=
        fun r hr ↦ hall r (List.mem_cons_of_mem _ hr)
      have hjoin' : ∀ (i : ℕ) (hi : i + 1 < (q :: tl').length),
          AdjSteps (((q :: tl')[i]'(by omega)).getLast (hall' _ (List.getElem_mem _)).1)
            (((q :: tl')[i + 1]'hi).head (hall' _ (List.getElem_mem _)).1) :=
        fun i hi ↦ hjoin (i + 1) (by simpa using hi)
      obtain ⟨ht_val, ht_hd, ht_gl, ht_len, ht_cp⟩ := ih (List.cons_ne_nil _ _) hall' hjoin'
      have hj0 : AdjSteps (p.getLast hp_val.1) (((q :: tl').flatten).head ht_val.1) := by
        rw [ht_hd ht_val.1]; exact hjoin 0 (by simp)
      have hval_all : ValidAtomicWalk (p ++ (q :: tl').flatten) :=
        ValidAtomicWalk.append hp_val ht_val hj0
      have hcp_app : (p ++ (q :: tl').flatten).consecutivePairs =
          p.consecutivePairs ++ (p.getLast hp_val.1, ((q :: tl').flatten).head ht_val.1) ::
            (q :: tl').flatten.consecutivePairs :=
        consecutivePairs_append p (q :: tl').flatten hp_val.1 ht_val.1
      refine ⟨hval_all, fun _ ↦ by simp [List.head_append_of_ne_nil hp_val.1],
        fun hW ↦ by
          have h1 : (p ++ (q :: tl').flatten).getLast hval_all.1 =
              (q :: tl').flatten.getLast ht_val.1 :=
            List.getLast_append_of_ne_nil hval_all.1 ht_val.1
          rw [ht_gl ht_val.1] at h1
          exact h1.trans (by simp),
        by rw [List.flatten_cons, walkAtomicLen_append, ht_len]; simp, ?_⟩
      rw [List.flatten_cons, hcp_app, List.flatMap_cons]
      have hfin_split :
          ((List.finRange ((p :: q :: tl').length - 1)).map fun i ↦
            (((p :: q :: tl')[i.val]'(by omega)).getLast (hall _ (List.getElem_mem _)).1,
              ((p :: q :: tl')[i.val + 1]'(by omega)).head (hall _ (List.getElem_mem _)).1)) =
          (p.getLast hp_val.1, q.head (hall' q List.mem_cons_self).1) ::
          ((List.finRange ((q :: tl').length - 1)).map fun i ↦
            (((q :: tl')[i.val]'(by omega)).getLast (hall' _ (List.getElem_mem _)).1,
              ((q :: tl')[i.val + 1]'(by omega)).head (hall' _ (List.getElem_mem _)).1)) := by
        refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
        cases i with
        | zero => simp [List.getElem_finRange]
        | succ k => simp [List.getElem_finRange]
      rw [hfin_split, ht_hd ht_val.1]
      have h1 : (p.consecutivePairs ++
            (p.getLast hp_val.1, q.head (hall' q List.mem_cons_self).1) ::
              (q :: tl').flatten.consecutivePairs).Perm
          (p.consecutivePairs ++
            ((p.getLast hp_val.1, q.head (hall' q List.mem_cons_self).1) ::
              ((q :: tl').flatMap List.consecutivePairs ++
                ((List.finRange ((q :: tl').length - 1)).map fun i ↦
                  (((q :: tl')[i.val]'(by omega)).getLast (hall' _ (List.getElem_mem _)).1,
                    ((q :: tl')[i.val + 1]'(by omega)).head
                      (hall' _ (List.getElem_mem _)).1))))) :=
        List.Perm.append_left _ (List.Perm.cons _ ht_cp)
      refine h1.trans ?_
      rw [List.append_assoc]
      exact List.Perm.append_left _ List.perm_middle.symm

/-- Apply 1D Arora segment patching to all transitions of `W` matching predicate `P` on vertical
line `u` inside `[lo, hi]` with rows inside `[v₀, v₁)`. -/
theorem patchVertPred {D : ℕ} (W : List (AtomicStep D)) (hW : ValidAtomicWalk W)
    (u v₀ v₁ : ℕ) (hu1 : 1 ≤ u) (huD : u < 2 ^ D) (lo hi : ℝ) (hle_lh : lo ≤ hi)
    (P : AtomicStep D → AtomicStep D → Bool)
    (hP_spec : ∀ s₁ s₂, P s₁ s₂ = true →
      isVertCross u s₁ s₂ ∧ lo ≤ ptY s₁.q ∧ ptY s₁.q ≤ hi ∧ v₀ ≤ s₁.cy.val ∧ s₁.cy.val < v₁) :
    let sel := W.consecutivePairs.filter fun e ↦ P e.1 e.2
    let c := sel.length
    ∃ W' : List (AtomicStep D),
      ValidAtomicWalk W' ∧
      (∀ hW' : W' ≠ [], (W'.head hW').cx = (W.head hW.1).cx ∧
        (W'.head hW').cy = (W.head hW.1).cy ∧ (W'.head hW').p = (W.head hW.1).p) ∧
      (∀ hW' : W' ≠ [], (W'.getLast hW').cx = (W.getLast hW.1).cx ∧
        (W'.getLast hW').cy = (W.getLast hW.1).cy ∧ (W'.getLast hW').q = (W.getLast hW.1).q) ∧
      (∀ cx cy, atomicWalkVisits W cx cy → atomicWalkVisits W' cx cy) ∧
      walkAtomicLen W' ≤ walkAtomicLen W + 6 * (hi - lo) ∧
      (∀ hc : 0 < c,
        let y : Fin c → ℝ := fun i ↦ ptY (sel[i.val]'i.isLt).1.q
        let idxStar : Fin c :=
          if c % 2 = 0 then Tuple.sort y ⟨0, hc⟩ else Tuple.sort y ⟨c - 1, by omega⟩
        let yStar : ℝ := y idxStar
        let cyStar : ℕ := (sel[idxStar.val]'idxStar.isLt).1.cy.val
        (vertCrossRowList W').Perm
          (((W.consecutivePairs.filter fun e ↦ !P e.1 e.2).filterMap fun e ↦
            if e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val then
              some (e.2.cx.val, e.1.cy.val, ptY e.1.q)
            else if e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val then
              some (e.1.cx.val, e.1.cy.val, ptY e.1.q)
            else none) ++
           List.replicate (if c % 2 = 0 then 2 else 1) (u, cyStar, yStar)) ∧
        (vertCrossList W').Perm
          (((W.consecutivePairs.filter fun e ↦ !P e.1 e.2).filterMap fun e ↦
            if e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val then some (e.2.cx.val, ptY e.1.q)
            else if e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val then some (e.1.cx.val, ptY e.1.q)
            else none) ++
           List.replicate (if c % 2 = 0 then 2 else 1) (u, yStar))) ∧
      (c = 0 → W' = W) ∧
      (∃ extraH : List (ℕ × ℝ),
        (horizCrossList W').Perm (horizCrossList W ++ extraH) ∧
        (∀ e ∈ extraH, e.2 = (u : ℝ) - 1 / 2 ∧ v₀ < e.1 ∧ e.1 < v₁) ∧
        (v₀ + 1 = v₁ → extraH = []) ∧
        (v₀ + 1 = v₁ → (horizCrossColList W').Perm (horizCrossColList W))) := by
  classical
  set sel := W.consecutivePairs.filter fun e ↦ P e.1 e.2
  set c := sel.length
  by_cases hc0 : c = 0
  · refine ⟨W, hW, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ h ↦ h,
      by linarith, fun hc ↦ absurd hc (by change ¬ 0 < c; omega), fun _ ↦ rfl,
      ⟨[], by simp, (fun _ h ↦ nomatch h), fun _ ↦ rfl, fun _ ↦ List.Perm.refl _⟩⟩
  · have hc : 0 < c := by omega
    set pieces := splitAtPred P W
    have hpieces_len : pieces.length = c + 1 := splitAtPred_length P W hW.1
    obtain ⟨hno, hcut, hperm_in, hcuts_eq⟩ := splitAtPred_consecutivePairs P W hW.1
    have hpiece_ne : ∀ j : Fin (c + 1), pieces[j.val]'(by omega) ≠ [] := fun j ↦
      splitAtPred_ne_nil_of_mem P W _ (List.getElem_mem _)
    have hpiece_val : ∀ j : Fin (c + 1), ValidAtomicWalk (pieces[j.val]'(by omega)) := by
      intro j
      refine ⟨hpiece_ne j, fun i hi ↦ ?_⟩
      have hmem_in : ((pieces[j.val]'(by omega))[i]'(by omega),
          (pieces[j.val]'(by omega))[i + 1]'hi) ∈ pieces.flatMap List.consecutivePairs :=
        List.mem_flatMap.mpr ⟨pieces[j.val]'(by omega), List.getElem_mem _,
          getElem_pair_mem_consecutivePairs _ i hi⟩
      have hmem_W : ((pieces[j.val]'(by omega))[i]'(by omega),
          (pieces[j.val]'(by omega))[i + 1]'hi) ∈ W.consecutivePairs :=
        (List.mem_filter.mp (hperm_in.mem_iff.mp hmem_in)).1
      exact adjSteps_of_mem_consecutivePairs W hW.2 _ hmem_W
    have hsel_eq : ∀ i : Fin c,
        sel[i.val]'i.isLt =
          ((pieces[i.val]'(by omega)).getLast (hpiece_ne ⟨i.val, by omega⟩),
            (pieces[i.val + 1]'(by omega)).head (hpiece_ne ⟨i.val + 1, by omega⟩)) := by
      intro i
      have h1 := congrArg (fun L ↦ L[i.val]?) hcuts_eq.symm
      rw [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem (by
          simp only [List.length_map, List.length_finRange]; rw [hpieces_len]; omega)] at h1
      simpa [List.getElem_map, List.getElem_finRange] using Option.some.inj h1
    have hsel_adj : ∀ i : Fin c, AdjSteps (sel[i.val]'i.isLt).1 (sel[i.val]'i.isLt).2 := fun i ↦
      adjSteps_of_mem_consecutivePairs W hW.2 _ (List.mem_filter.mp (List.getElem_mem i.isLt)).1
    have hsel_P : ∀ i : Fin c, P (sel[i.val]'i.isLt).1 (sel[i.val]'i.isLt).2 = true :=
      fun i ↦ (List.mem_filter.mp (List.getElem_mem i.isLt)).2
    have hsel_vc : ∀ i : Fin c, isVertCross u (sel[i.val]'i.isLt).1 (sel[i.val]'i.isLt).2 ∧
        lo ≤ ptY (sel[i.val]'i.isLt).1.q ∧ ptY (sel[i.val]'i.isLt).1.q ≤ hi ∧
        v₀ ≤ (sel[i.val]'i.isLt).1.cy.val ∧ (sel[i.val]'i.isLt).1.cy.val < v₁ :=
      fun i ↦ hP_spec _ _ (hsel_P i)
    let y : Fin c → ℝ := fun i ↦ ptY (sel[i.val]'i.isLt).1.q
    let sideIn : Fin c → Bool := fun i ↦ decide ((sel[i.val]'i.isLt).1.cx.val = u)
    let cyOf : Fin c → Fin (2 ^ D) := fun i ↦ (sel[i.val]'i.isLt).1.cy
    let cxSide (b : Bool) : Fin (2 ^ D) := if b then ⟨u, huD⟩ else ⟨u - 1, by omega⟩
    have hcxSide_hx : ∀ b : Bool,
        ((cxSide b).val : ℝ) - 1 / 2 ≤ (u : ℝ) - 1 / 2 ∧
        (u : ℝ) - 1 / 2 ≤ ((cxSide b).val : ℝ) + 1 / 2 := by
      intro b; cases b <;> dsimp [cxSide]
      · have h1 : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (R := ℝ) hu1
        rw [h1]; constructor <;> linarith
      · constructor <;> linarith
    have hyOf_in : ∀ i : Fin c,
        ((cyOf i).val : ℝ) - 1 / 2 ≤ y i ∧ y i ≤ ((cyOf i).val : ℝ) + 1 / 2 := fun i ↦ by
      have h := (inLeafCell_iff D _ _ _).mp (sel[i.val]'i.isLt).1.hq
      exact ⟨h.2.2.1, h.2.2.2⟩
    have hsel_pt : ∀ i : Fin c, (sel[i.val]'i.isLt).1.q = mkPt ((u : ℝ) - 1 / 2) (y i) := fun i ↦ by
      have hx := isVertCross_ptX (hsel_adj i).1 (hsel_vc i).1
      rw [← mkPt_eta (sel[i.val]'i.isLt).1.q, hx]
    have hsel_cx1 : ∀ i : Fin c, (sel[i.val]'i.isLt).1.cx = cxSide (sideIn i) := fun i ↦ by
      rcases (hsel_vc i).1.2 with ⟨hl, _⟩ | ⟨hl, _⟩
      · have hne : (sel[i.val]'i.isLt).1.cx.val ≠ u := by omega
        ext; simp [sideIn, cxSide, hne]; omega
      · ext; simp [sideIn, cxSide, hl]
    have hsel_cx2 : ∀ i : Fin c, (sel[i.val]'i.isLt).2.cx = cxSide (!sideIn i) := fun i ↦ by
      rcases (hsel_vc i).1.2 with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · have hne : (sel[i.val]'i.isLt).1.cx.val ≠ u := by omega
        ext; simp [sideIn, cxSide, hne, hr]
      · ext; simp [sideIn, cxSide, hl]; omega
    have hsel_cy2 : ∀ i : Fin c, (sel[i.val]'i.isLt).2.cy = cyOf i := fun i ↦
      (hsel_vc i).1.1.symm
    obtain ⟨steps, hsteps_ne, hsteps_hd, hsteps_gl, hsteps_ch, hsteps_piece_raw, hsteps_cr_len,
      hsteps_cr_idx, hsteps_br_sum_raw⟩ :=
      arora_segment_patch hc (fun i ↦ ⟨(hsel_vc i).2.1, (hsel_vc i).2.2.1⟩) sideIn
    have hsteps_piece : ∀ j : Fin (c + 1),
        (steps.filter fun st ↦ match st with
          | .piece j' _ => decide (j' = j) | _ => false).length = 1 :=
      fun j ↦ by
        convert hsteps_piece_raw j using 2
        refine List.filter_congr fun st _ ↦ ?_
        cases st <;> simp
    have hsteps_br_sum : (steps.map fun st ↦ match st with
        | .sameSide _ i₁ i₂ => |y i₁ - y i₂| | _ => 0).sum ≤ 6 * (hi - lo) :=
      hsteps_br_sum_raw
    let realize : PatchStep c → List (AtomicStep D)
      | .piece j false => pieces[j.val]'(by omega)
      | .piece j true => revAtomicWalk (pieces[j.val]'(by omega))
      | .sameSide b i₁ i₂ =>
        vertBridge u (cxSide b) (hcxSide_hx b) (cyOf i₁) (cyOf i₂) (y i₁) (y i₂)
          (hyOf_in i₁) (hyOf_in i₂)
      | .cross i b =>
        let pt := mkPt ((u : ℝ) - 1 / 2) (y i)
        [⟨cxSide b, cyOf i, pt, pt, inLeafCell_mkPt (hcxSide_hx b) (hyOf_in i),
          inLeafCell_mkPt (hcxSide_hx b) (hyOf_in i)⟩,
         ⟨cxSide (!b), cyOf i, pt, pt, inLeafCell_mkPt (hcxSide_hx (!b)) (hyOf_in i),
          inLeafCell_mkPt (hcxSide_hx (!b)) (hyOf_in i)⟩]
    have hreal_val : ∀ st : PatchStep c, ValidAtomicWalk (realize st) := by
      intro st; cases st with
      | piece j rev =>
        cases rev
        · exact hpiece_val j
        · exact (hpiece_val j).rev
      | sameSide b i₁ i₂ => exact (vertBridge_spec u _ _ _ _ _ _ _ _).1
      | cross i b =>
        refine ⟨List.cons_ne_nil _ _, fun k hk ↦ ?_⟩
        cases k with
        | zero =>
          refine ⟨rfl, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
          dsimp only [realize, List.getElem_cons_zero, List.getElem_cons_succ]
          cases b <;> dsimp only [cxSide, Bool.not_false, Bool.not_true] <;> simp <;> omega
        | succ k' => simp [realize] at hk
    have hreal_end : ∀ st : PatchStep c,
        (∀ b i, st.src sideIn = PatchV.side b i →
          ((realize st).head (hreal_val st).1).cx = cxSide b ∧
          ((realize st).head (hreal_val st).1).cy = cyOf i ∧
          ((realize st).head (hreal_val st).1).p = mkPt ((u : ℝ) - 1 / 2) (y i)) ∧
        (∀ b i, st.dst sideIn = PatchV.side b i →
          ((realize st).getLast (hreal_val st).1).cx = cxSide b ∧
          ((realize st).getLast (hreal_val st).1).cy = cyOf i ∧
          ((realize st).getLast (hreal_val st).1).q = mkPt ((u : ℝ) - 1 / 2) (y i)) := by
      intro st; cases st with
      | piece j rev =>
        cases rev
        · constructor
          · intro b i hsrc
            rw [PatchStep.src_piece_false] at hsrc; split_ifs at hsrc with hj0
            injection hsrc with hb hi; rw [hi] at hb
            have hj_eq : j = ⟨i.val + 1, by have := i.isLt; omega⟩ :=
              Fin.ext (by have := congrArg Fin.val hi; dsimp only at this ⊢; omega)
            have h2 : (realize (.piece j false)).head (hreal_val (.piece j false)).1 =
                (sel[i.val]'i.isLt).2 := by
              have h2' : (pieces[i.val + 1]'(by omega)).head (hpiece_ne ⟨i.val + 1, by omega⟩) =
                  (sel[i.val]'i.isLt).2 := (congrArg Prod.snd (hsel_eq i)).symm
              rw [← h2']; congr 1; exact congrArg (fun k ↦ realize (.piece k false)) hj_eq
            rw [h2, ← hb]
            exact ⟨hsel_cx2 i, hsel_cy2 i, (hsel_adj i).1.symm.trans (hsel_pt i)⟩
          · intro b i hdst
            rw [PatchStep.dst_piece_false] at hdst; split_ifs at hdst with hjc
            injection hdst with hb hi; rw [hi] at hb
            have hj_eq : j = ⟨i.val, by have := i.isLt; omega⟩ :=
              Fin.ext (by have := congrArg Fin.val hi; dsimp only at this ⊢; omega)
            have h1 : (realize (.piece j false)).getLast (hreal_val (.piece j false)).1 =
                (sel[i.val]'i.isLt).1 := by
              have h1' : (pieces[i.val]'(by omega)).getLast (hpiece_ne ⟨i.val, by omega⟩) =
                  (sel[i.val]'i.isLt).1 := (congrArg Prod.fst (hsel_eq i)).symm
              rw [← h1']; congr 1; exact congrArg (fun k ↦ realize (.piece k false)) hj_eq
            rw [h1, ← hb]
            exact ⟨hsel_cx1 i, rfl, hsel_pt i⟩
        · constructor
          · intro b i hsrc
            rw [PatchStep.src_piece_true] at hsrc; split_ifs at hsrc with hjc
            injection hsrc with hb hi; rw [hi] at hb
            have hj_eq : j = ⟨i.val, by have := i.isLt; omega⟩ :=
              Fin.ext (by have := congrArg Fin.val hi; dsimp only at this ⊢; omega)
            have h1 : (realize (.piece j true)).head (hreal_val (.piece j true)).1 =
                ((sel[i.val]'i.isLt).1).rev := by
              have h1' : (revAtomicWalk (pieces[i.val]'(by omega))).head
                  (hpiece_val ⟨i.val, by omega⟩).rev.1 = ((sel[i.val]'i.isLt).1).rev := by
                rw [revAtomicWalk_head (hpiece_ne ⟨i.val, by omega⟩)]
                exact congrArg AtomicStep.rev (congrArg Prod.fst (hsel_eq i)).symm
              rw [← h1']; congr 1; exact congrArg (fun k ↦ realize (.piece k true)) hj_eq
            rw [h1, ← hb]
            exact ⟨hsel_cx1 i, rfl, hsel_pt i⟩
          · intro b i hdst
            rw [PatchStep.dst_piece_true] at hdst; split_ifs at hdst with hj0
            injection hdst with hb hi; rw [hi] at hb
            have hj_eq : j = ⟨i.val + 1, by have := i.isLt; omega⟩ :=
              Fin.ext (by have := congrArg Fin.val hi; dsimp only at this ⊢; omega)
            have h2 : (realize (.piece j true)).getLast (hreal_val (.piece j true)).1 =
                ((sel[i.val]'i.isLt).2).rev := by
              have h2' : (revAtomicWalk (pieces[i.val + 1]'(by omega))).getLast
                  (hpiece_val ⟨i.val + 1, by omega⟩).rev.1 = ((sel[i.val]'i.isLt).2).rev := by
                rw [revAtomicWalk_getLast (hpiece_ne ⟨i.val + 1, by omega⟩)]
                exact congrArg AtomicStep.rev (congrArg Prod.snd (hsel_eq i)).symm
              rw [← h2']; congr 1; exact congrArg (fun k ↦ realize (.piece k true)) hj_eq
            rw [h2, ← hb]
            exact ⟨hsel_cx2 i, hsel_cy2 i, (hsel_adj i).1.symm.trans (hsel_pt i)⟩
      | sameSide b₀ i₁ i₂ =>
        constructor
        · intro b i hsrc; rw [PatchStep.src_sameSide] at hsrc; injection hsrc with hb hi
          subst hb; subst hi
          exact (vertBridge_spec u (cxSide b₀) (hcxSide_hx b₀) (cyOf i₁) (cyOf i₂)
            (y i₁) (y i₂) (hyOf_in i₁) (hyOf_in i₂)).2.1 _
        · intro b i hdst; rw [PatchStep.dst_sameSide] at hdst; injection hdst with hb hi
          subst hb; subst hi
          exact (vertBridge_spec u (cxSide b₀) (hcxSide_hx b₀) (cyOf i₁) (cyOf i₂)
            (y i₁) (y i₂) (hyOf_in i₁) (hyOf_in i₂)).2.2.1 _
      | cross i₀ b₀ =>
        constructor
        · intro b i hsrc; rw [PatchStep.src_cross] at hsrc; injection hsrc with hb hi
          subst hb; subst hi; exact ⟨rfl, rfl, rfl⟩
        · intro b i hdst; rw [PatchStep.dst_cross] at hdst; injection hdst with hb hi
          subst hb; subst hi; exact ⟨rfl, rfl, rfl⟩
    let parts : List (List (AtomicStep D)) := steps.map realize
    have hparts_ne : parts ≠ [] := by simp [parts, hsteps_ne]
    have hparts_val : ∀ p ∈ parts, ValidAtomicWalk p := by
      intro p hp; obtain ⟨st, _, rfl⟩ := List.mem_map.mp hp; exact hreal_val st
    have hparts_same : ∀ (i : ℕ) (hi : i + 1 < parts.length),
        let p₁ := parts[i]'(by omega)
        let p₂ := parts[i + 1]'hi
        let s₁ := p₁.getLast (hparts_val p₁ (List.getElem_mem _)).1
        let s₂ := p₂.head (hparts_val p₂ (List.getElem_mem _)).1
        s₁.cx = s₂.cx ∧ s₁.cy = s₂.cy ∧ s₁.q = s₂.p := by
      intro i hi
      have his : i + 1 < steps.length := by simpa [parts] using hi
      have hch := hsteps_ch i his
      set st₁ := steps[i]'(by omega)
      set st₂ := steps[i + 1]'his
      have hnot_out : st₁.dst sideIn ≠ PatchV.out := by
        intro hout
        cases hst1 : st₁ with
        | sameSide _ _ _ => rw [hst1] at hout; cases hout
        | cross _ _ => rw [hst1] at hout; cases hout
        | piece j rev =>
          rw [hst1] at hout
          have hmem_head : steps[0]'(by omega) = .piece ⟨0, Nat.succ_pos c⟩ false := by
            rw [← List.head_eq_getElem hsteps_ne]; exact hsteps_hd hsteps_ne
          have hmem_last : steps[steps.length - 1]'(by omega) =
            .piece ⟨c, Nat.lt_succ_self c⟩ false := by
            rw [← List.getLast_eq_getElem hsteps_ne]; exact hsteps_gl hsteps_ne
          have hlen_f : ∀ j₀ : Fin (c + 1),
              ((steps.map fun st ↦
                  match st with | .piece j' _ => decide (j' = j₀) | _ => false).filter
                fun x ↦ decide (x = true)).length =
              (steps.filter fun st ↦
                match st with | .piece j' _ => decide (j' = j₀) | _ => false).length := by
            intro j₀
            have hgen : ∀ l : List (PatchStep c),
                ((l.map fun st ↦
                    match st with | .piece j' _ => decide (j' = j₀) | _ => false).filter
                  fun x ↦ decide (x = true)).length =
                (l.filter fun st ↦
                  match st with | .piece j' _ => decide (j' = j₀) | _ => false).length := by
              intro l; induction l with
              | nil => simp
              | cons a tl ih =>
                rw [List.map_cons, List.filter_cons, List.filter_cons]
                cases (match a with | .piece j' _ => decide (j' = j₀) | _ => false) with
                | false =>
                  simp only [Bool.false_eq_true, decide_false, ↓reduceIte]; exact ih
                | true =>
                  simp only [decide_true, ↓reduceIte, List.length_cons]; rw [ih]
            exact hgen steps
          cases rev with
          | false =>
            have hjc : j.val = c := by
              rw [PatchStep.dst_piece_false] at hout; split_ifs at hout; assumption
            have hj_eq : j = ⟨c, Nat.lt_succ_self c⟩ := Fin.ext hjc
            subst hj_eq
            have hcnt := hsteps_piece ⟨c, Nat.lt_succ_self c⟩
            have h2 := two_le_filter_of_distinct_indices (steps.map fun st ↦
                match st with | .piece j' _ => decide (j' = ⟨c, Nat.lt_succ_self c⟩) | _ => false)
              true (i := i) (j := steps.length - 1) (by omega) (by simp; omega)
              (by simp [st₁, hst1]) (by simp [hmem_last])
            have := hlen_f ⟨c, Nat.lt_succ_self c⟩; omega
          | true =>
            have hj0 : j.val = 0 := by
              rw [PatchStep.dst_piece_true] at hout; split_ifs at hout; assumption
            have hj_eq : j = ⟨0, Nat.succ_pos c⟩ := Fin.ext hj0
            subst hj_eq
            have hi_ne0 : i ≠ 0 := by
              intro h0; subst h0; have : st₁ = steps[0]'(by omega) := rfl
              rw [hmem_head] at this; rw [hst1] at this; cases this
            have hcnt := hsteps_piece ⟨0, Nat.succ_pos c⟩
            have h2 := two_le_filter_of_distinct_indices (steps.map fun st ↦
                match st with | .piece j' _ => decide (j' = ⟨0, Nat.succ_pos c⟩) | _ => false)
              true (i := 0) (j := i) (by omega) (by simp; omega)
              (by simp [hmem_head]) (by simp [st₁, hst1])
            have := hlen_f ⟨0, Nat.succ_pos c⟩; omega
      have hnot_mid : ∀ j, st₁.dst sideIn ≠ PatchV.mid j := by
        intro j
        cases st₁ with
        | piece j' rev =>
          cases rev with
          | false => rw [PatchStep.dst_piece_false]; split_ifs <;> simp
          | true => rw [PatchStep.dst_piece_true]; split_ifs <;> simp
        | sameSide _ _ _ => simp [PatchStep.dst_sameSide]
        | cross _ _ => simp [PatchStep.dst_cross]
      cases hdst : st₁.dst sideIn with
      | out => exact absurd hdst hnot_out
      | mid j => exact absurd hdst (hnot_mid j)
      | side b idx =>
        have hsrc : st₂.src sideIn = PatchV.side b idx := hch.symm.trans hdst
        obtain ⟨hx1, hy1, hq1⟩ := (hreal_end st₁).2 b idx hdst
        obtain ⟨hx2, hy2, hp2⟩ := (hreal_end st₂).1 b idx hsrc
        simp only [parts, List.getElem_map]
        exact ⟨hx1.trans hx2.symm, hy1.trans hy2.symm, hq1.trans hp2.symm⟩
    have hparts_join : ∀ (i : ℕ) (hi : i + 1 < parts.length),
        AdjSteps ((parts[i]'(by omega)).getLast (hparts_val _ (List.getElem_mem _)).1)
          ((parts[i + 1]'hi).head (hparts_val _ (List.getElem_mem _)).1) := fun i hi ↦ by
      obtain ⟨hx, hy, hpq⟩ := hparts_same i hi
      exact ⟨hpq, Or.inl ⟨hx, hy⟩⟩
    obtain ⟨hW'_val, hW'_hd, hW'_gl, hW'_len, hW'_cp⟩ :=
      joinValidAtomicWalks parts hparts_ne hparts_val hparts_join
    let W' := parts.flatten
    have hW_fl : pieces.flatten = W := splitAtPred_flatten P W
    have hpiece0_hd : (pieces[0]'(by omega)).head (hpiece_ne ⟨0, Nat.succ_pos c⟩) =
        W.head hW.1 :=
      head_getElem_zero_of_flatten (by omega) (hpiece_ne ⟨0, Nat.succ_pos c⟩) hW.1 hW_fl
    have hpiecec_gl : (pieces[c]'(by omega)).getLast (hpiece_ne ⟨c, Nat.lt_succ_self c⟩) =
        W.getLast hW.1 :=
      getLast_getElem_last_of_flatten hpieces_len (hpiece_ne ⟨c, Nat.lt_succ_self c⟩) hW.1 hW_fl
    have hpiece_len_sum : (pieces.map walkAtomicLen).sum = walkAtomicLen W := by
      have hgen : ∀ ps : List (List (AtomicStep D)),
          (ps.map walkAtomicLen).sum = walkAtomicLen ps.flatten := by
        intro ps; induction ps with
        | nil => simp
        | cons p tl ih => simp [ih]
      rw [hgen, hW_fl]
    have hsteps_piece_sum :
        (steps.map fun st ↦ match st with
          | .piece j _ => walkAtomicLen (pieces[j.val]'(by omega))
          | _ => 0).sum = walkAtomicLen W := by
      rw [← hpiece_len_sum]
      have hsum_fin : (pieces.map walkAtomicLen).sum =
          ∑ j : Fin (c + 1), walkAtomicLen (pieces[j.val]'(by omega)) := by
        rw [← List.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp [hpieces_len]) fun k hk _ ↦ ?_
        rw [List.getElem_map, List.getElem_ofFn]
      rw [hsum_fin]
      have hgen : ∀ l : List (PatchStep c),
          (l.map fun st ↦ match st with
            | .piece j _ => walkAtomicLen (pieces[j.val]'(by omega))
            | _ => 0).sum =
          ∑ j : Fin (c + 1),
            ((l.filter fun st ↦ match st with
              | .piece j' _ => decide (j' = j) | _ => false).length : ℝ) *
              walkAtomicLen (pieces[j.val]'(by omega)) := by
        intro l; induction l with
        | nil => simp
        | cons st tl ih =>
          rw [List.map_cons, List.sum_cons, ih]
          cases st with
          | sameSide _ _ _ => simp
          | cross _ _ => simp
          | piece j₀ rev =>
            simp only [List.filter_cons]
            have hsplit : ∀ j : Fin (c + 1),
                (((if decide (j₀ = j) = true then
                    .piece j₀ rev :: tl.filter (fun st ↦ match st with
                      | .piece j' _ => decide (j' = j) | _ => false)
                  else tl.filter (fun st ↦ match st with
                    | .piece j' _ => decide (j' = j) | _ => false)).length : ℝ) *
                  walkAtomicLen (pieces[j.val]'(by omega))) =
                (if j = j₀ then walkAtomicLen (pieces[j.val]'(by omega)) else 0) +
                ((tl.filter fun st ↦ match st with
                  | .piece j' _ => decide (j' = j) | _ => false).length : ℝ) *
                  walkAtomicLen (pieces[j.val]'(by omega)) := fun j ↦ by
              by_cases hjj : j = j₀
              · subst hjj; simp; ring
              · have hne : j₀ ≠ j := fun h ↦ hjj h.symm
                simp [hjj, hne]
            simp_rw [hsplit, Finset.sum_add_distrib]
            simp
      rw [hgen steps]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hsteps_piece j]; simp
    let pieceJs : List (Fin (c + 1)) :=
      steps.filterMap fun st ↦ match st with | .piece j _ => some j | _ => none
    have hjs_perm : pieceJs.Perm (List.finRange (c + 1)) := by
      refine List.perm_iff_count.mpr fun j ↦ ?_
      rw [List.count_eq_one_of_mem (List.nodup_finRange _) (List.mem_finRange j)]
      have hc_js : pieceJs.count j =
          (steps.filter fun st ↦ match st with
            | .piece j' _ => decide (j' = j) | _ => false).length := by
        have hgen : ∀ l : List (PatchStep c),
            (l.filterMap fun st ↦ match st with | .piece j' _ => some j' | _ => none).count j =
            (l.filter fun st ↦ match st with
              | .piece j' _ => decide (j' = j) | _ => false).length := by
          intro l; induction l with
          | nil => simp
          | cons st tl ih =>
            cases st with
            | sameSide _ _ _ => simp [ih]
            | cross _ _ => simp [ih]
            | piece j' rev =>
              simp only [List.filterMap_cons, List.count_cons, List.filter_cons, beq_iff_eq]
              by_cases hjj : j' = j
              · subst hjj; simp [ih]
              · simp [hjj, ih]
        exact hgen steps
      rw [hc_js, hsteps_piece j]
    have hpieces_fin_eq : pieces = (List.finRange (c + 1)).map fun j ↦ pieces[j.val]'(by omega) :=
      List.ext_getElem (by simp [hpieces_len]) fun k hk _ ↦ by simp [List.getElem_finRange]
    refine ⟨W', hW'_val, ?_, ?_, ?_, ?_, ?_, fun h0 ↦ absurd h0 hc0, ?_⟩
    · intro hne
      rw [hW'_hd hne]
      have hhd_eq : parts.head hparts_ne = pieces[0]'(by omega) := by
        rw [List.head_map, hsteps_hd hsteps_ne]
      have hhd_s : (parts.head hparts_ne).head (hparts_val _ (List.head_mem hparts_ne)).1 =
          W.head hW.1 := by rw [← hpiece0_hd]; congr 1
      rw [hhd_s]; exact ⟨rfl, rfl, rfl⟩
    · intro hne
      rw [hW'_gl hne]
      have hgl_eq : parts.getLast hparts_ne = pieces[c]'(by omega) := by
        rw [List.getLast_map, hsteps_gl hsteps_ne]
      have hgl_s : (parts.getLast hparts_ne).getLast (hparts_val _ (List.getLast_mem hparts_ne)).1 =
          W.getLast hW.1 := by rw [← hpiecec_gl]; congr 1
      rw [hgl_s]; exact ⟨rfl, rfl, rfl⟩
    · intro cx cy hvis
      obtain ⟨s, hs, hcx, hcy, hpq⟩ := hvis
      rw [← hW_fl, List.mem_flatten] at hs
      obtain ⟨p, hp_mem, hs_p⟩ := hs
      obtain ⟨j_idx, hj_lt, rfl⟩ := List.getElem_of_mem hp_mem
      let j : Fin (c + 1) := ⟨j_idx, by omega⟩
      have hcnt1 := hsteps_piece j
      have hne_f : (steps.filter fun st ↦ match st with
          | .piece j' _ => decide (j' = j) | _ => false) ≠ [] := by
        intro h; rw [h] at hcnt1; simp at hcnt1
      obtain ⟨st, hst_mem⟩ := List.exists_mem_of_ne_nil _ hne_f
      rw [List.mem_filter] at hst_mem
      cases hst_eq : st with
      | sameSide _ _ _ => rw [hst_eq] at hst_mem; simp at hst_mem
      | cross _ _ => rw [hst_eq] at hst_mem; simp at hst_mem
      | piece j' rev =>
        rw [hst_eq] at hst_mem
        have hjeq : j' = j := of_decide_eq_true hst_mem.2
        subst hjeq
        have hp_in_parts : realize (.piece j rev) ∈ parts :=
          List.mem_map.mpr ⟨.piece j rev, hst_eq ▸ hst_mem.1, rfl⟩
        have hvis_part : atomicWalkVisits (realize (.piece j rev)) cx cy := by
          cases rev
          · exact ⟨s, hs_p, hcx, hcy, hpq⟩
          · exact atomicWalkVisits_rev.mpr ⟨s, hs_p, hcx, hcy, hpq⟩
        obtain ⟨s', hs', hcx', hcy', hpq'⟩ := hvis_part
        exact ⟨s', List.mem_flatten.mpr ⟨realize (.piece j rev), hp_in_parts, hs'⟩,
          hcx', hcy', hpq'⟩
    · rw [hW'_len]
      have hreal_len : ∀ st : PatchStep c,
          walkAtomicLen (realize st) =
            (match st with | .piece j _ => walkAtomicLen (pieces[j.val]'(by omega)) | _ => 0) +
            (match st with | .sameSide _ i₁ i₂ => |y i₁ - y i₂| | _ => 0) := by
        intro st; cases st with
        | piece j rev =>
          cases rev
          · simp [realize]
          · simp [realize, walkAtomicLen_revAtomicWalk]
        | sameSide b i₁ i₂ =>
          simpa [realize] using (vertBridge_spec u (cxSide b) (hcxSide_hx b) (cyOf i₁) (cyOf i₂)
            (y i₁) (y i₂) (hyOf_in i₁) (hyOf_in i₂)).2.2.2.1
        | cross i b => simp [realize, AtomicStep.len_eq]
      have hmap_sum : (parts.map walkAtomicLen).sum =
          (steps.map fun st ↦ match st with
            | .piece j _ => walkAtomicLen (pieces[j.val]'(by omega)) | _ => 0).sum +
          (steps.map fun st ↦ match st with
            | .sameSide _ i₁ i₂ => |y i₁ - y i₂| | _ => 0).sum := by
        dsimp only [parts]
        rw [List.map_map]
        have hgen : ∀ (l : List (PatchStep c)) (f g : PatchStep c → ℝ),
            (l.map fun x ↦ f x + g x).sum = (l.map f).sum + (l.map g).sum := by
          intro l f g; induction l with
          | nil => simp
          | cons a tl ih => simp [ih]; ring
        rw [← hgen]
        congr 1; exact List.map_congr_left fun st _ ↦ hreal_len st
      rw [hmap_sum, hsteps_piece_sum]
      linarith
    · intro _
      -- Vertical crossings `(line, cy, y)` of `W'`, and `(line, y)` by projection.
      let vcrFn : AtomicStep D × AtomicStep D → Option (ℕ × ℕ × ℝ) := fun e ↦
        if e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val then
          some (e.2.cx.val, e.1.cy.val, ptY e.1.q)
        else if e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val then
          some (e.1.cx.val, e.1.cy.val, ptY e.1.q)
        else none
      have hvcr_join_nil : (((List.finRange (parts.length - 1)).map fun i ↦
            ((parts[i.val]'(by omega)).getLast (hparts_val _ (List.getElem_mem _)).1,
             (parts[i.val + 1]'(by omega)).head (hparts_val _ (List.getElem_mem _)).1)).filterMap
            vcrFn) = [] := by
        refine List.filterMap_eq_nil_iff.mpr fun e he ↦ ?_
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
        have hplen := List.length_pos_of_ne_nil hparts_ne
        obtain ⟨hx, _, _⟩ := hparts_same i.val (by have := i.isLt; omega)
        simp [vcrFn, hx]
      have hvcr_perm1 : (vertCrossRowList W').Perm
          (steps.flatMap fun st ↦ vertCrossRowList (realize st)) := by
        have hp := hW'_cp.filterMap vcrFn
        rw [List.filterMap_append, hvcr_join_nil, List.append_nil] at hp
        rw [List.flatMap_map, List.filterMap_flatMap] at hp
        exact hp
      let idxStar : Fin c :=
        if c % 2 = 0 then Tuple.sort y ⟨0, hc⟩ else Tuple.sort y ⟨c - 1, by omega⟩
      let yStar : ℝ := y idxStar
      let cyStar : ℕ := (cyOf idxStar).val
      have hvcr_step : ∀ st ∈ steps,
          (vertCrossRowList (realize st)).Perm
            ((match st with
                | .piece j _ => vertCrossRowList (pieces[j.val]'(by omega)) | _ => []) ++
             (match st with | .cross _ _ => [(u, cyStar, yStar)] | _ => [])) := by
        intro st hst
        cases st with
        | piece j rev =>
          cases rev
          · simp [realize]
          · simp only [realize, List.append_nil]
            rw [vertCrossRowList_revAtomicWalk _ (fun i hi ↦ ((hpiece_val j).2 i hi).1)]
            exact List.reverse_perm _
        | sameSide b i₁ i₂ =>
          have hvc0 := (vertBridge_spec u (cxSide b) (hcxSide_hx b) (cyOf i₁) (cyOf i₂)
            (y i₁) (y i₂) (hyOf_in i₁) (hyOf_in i₂)).2.2.2.2.2.1
          rw [vertCrossList_eq_map_rowList, List.map_eq_nil_iff] at hvc0
          simp [realize, hvc0]
        | cross i b =>
          have hi_eq : i = idxStar := hsteps_cr_idx i b hst
          have hyi : y i = yStar := congrArg y hi_eq
          have hcyi : (cyOf i).val = cyStar := congrArg (fun k ↦ (cyOf k).val) hi_eq
          simp only [realize, vertCrossRowList_eq_filterMap, List.consecutivePairs, List.nil_append]
          cases b <;> dsimp only [cxSide, Bool.not_false, Bool.not_true]
          · simp [ptY_mkPt, hyi, hcyi, show u - 1 + 1 = u by omega]
          · have hne : ¬ (u + 1 = u - 1) := by omega
            simp [ptY_mkPt, hyi, hcyi, hne, show u - 1 + 1 = u by omega]
      have hperm_flat : (steps.flatMap fun st ↦ vertCrossRowList (realize st)).Perm
          ((steps.flatMap fun st ↦ match st with
              | .piece j _ => vertCrossRowList (pieces[j.val]'(by omega)) | _ => []) ++
           (steps.flatMap fun st ↦ match st with
              | .cross _ _ => [(u, cyStar, yStar)] | _ => [])) :=
        perm_flatMap_append _ _ _ steps hvcr_step
      have hpieces_perm :
          (steps.flatMap fun st ↦ match st with
              | .piece j _ => vertCrossRowList (pieces[j.val]'(by omega)) | _ => []).Perm
            ((W.consecutivePairs.filter fun e ↦ !P e.1 e.2).filterMap vcrFn) := by
        have hfm_eq : (steps.flatMap fun st ↦ match st with
              | .piece j _ => vertCrossRowList (pieces[j.val]'(by omega)) | _ => []) =
            pieceJs.flatMap fun j ↦ vertCrossRowList (pieces[j.val]'(by omega)) := by
          have hgen : ∀ l : List (PatchStep c),
              (l.flatMap fun st ↦ match st with
                | .piece j _ => vertCrossRowList (pieces[j.val]'(by omega)) | _ => []) =
              (l.filterMap fun st ↦ match st with | .piece j _ => some j | _ => none).flatMap
                fun j ↦ vertCrossRowList (pieces[j.val]'(by omega)) := by
            intro l; induction l with
            | nil => simp
            | cons st tl ih => cases st <;> simp [ih]
          exact hgen steps
        have hfin_eq : (List.finRange (c + 1)).flatMap
              (fun j ↦ vertCrossRowList (pieces[j.val]'(by omega))) =
            (pieces.flatMap List.consecutivePairs).filterMap vcrFn := by
          rw [List.filterMap_flatMap]
          conv_rhs => rw [hpieces_fin_eq, List.flatMap_map]
          rfl
        rw [hfm_eq]
        exact (List.Perm.flatMap_right _ hjs_perm).trans (hfin_eq ▸ hperm_in.filterMap vcrFn)
      have hcr_eq : (steps.flatMap fun st ↦ match st with
            | .cross _ _ => [(u, cyStar, yStar)] | _ => []) =
          List.replicate (if c % 2 = 0 then 2 else 1) (u, cyStar, yStar) := by
        rw [← hsteps_cr_len]
        have hgen : ∀ l : List (PatchStep c),
            (l.flatMap fun st ↦ match st with
              | .cross _ _ => [(u, cyStar, yStar)] | _ => []) =
            List.replicate (l.filter fun st ↦ match st with
              | .cross _ _ => true | _ => false).length (u, cyStar, yStar) := by
          intro l; induction l with
          | nil => simp
          | cons st tl ih => cases st <;> simp [ih, List.replicate_succ]
        exact hgen steps
      have hvcr_final : (vertCrossRowList W').Perm
          (((W.consecutivePairs.filter fun e ↦ !P e.1 e.2).filterMap vcrFn) ++
           List.replicate (if c % 2 = 0 then 2 else 1) (u, cyStar, yStar)) :=
        hvcr_perm1.trans (hperm_flat.trans (hpieces_perm.append (hcr_eq ▸ List.Perm.refl _)))
      refine ⟨hvcr_final, ?_⟩
      have hmap := hvcr_final.map (fun t : ℕ × ℕ × ℝ ↦ (t.1, t.2.2))
      rw [← vertCrossList_eq_map_rowList, List.map_append, List.map_replicate,
        List.map_filterMap] at hmap
      refine hmap.trans (List.Perm.append_right _ ?_)
      have hfm_c : List.filterMap (fun x ↦ Option.map (fun t : ℕ × ℕ × ℝ ↦ (t.1, t.2.2)) (vcrFn x))
            (W.consecutivePairs.filter fun e ↦ !P e.1 e.2) =
          (W.consecutivePairs.filter fun e ↦ !P e.1 e.2).filterMap fun e ↦
            if e.1.cy = e.2.cy ∧ e.1.cx.val + 1 = e.2.cx.val then some (e.2.cx.val, ptY e.1.q)
            else if e.1.cy = e.2.cy ∧ e.2.cx.val + 1 = e.1.cx.val then some (e.1.cx.val, ptY e.1.q)
            else none := by
        refine List.filterMap_congr fun e _ ↦ ?_
        dsimp only [vcrFn]
        split_ifs <;> rfl
      rw [hfm_c]
    · -- Horizontal crossings `(line, cx, x)` of `W'`, and `(line, x)` by mapping.
      let hccFn : AtomicStep D × AtomicStep D → Option (ℕ × ℕ × ℝ) := fun e ↦
        if e.1.cx = e.2.cx ∧ e.1.cy.val + 1 = e.2.cy.val then
          some (e.2.cy.val, e.1.cx.val, ptX e.1.q)
        else if e.1.cx = e.2.cx ∧ e.2.cy.val + 1 = e.1.cy.val then
          some (e.1.cy.val, e.1.cx.val, ptX e.1.q)
        else none
      have hhcc_join_nil : (((List.finRange (parts.length - 1)).map fun i ↦
            ((parts[i.val]'(by omega)).getLast (hparts_val _ (List.getElem_mem _)).1,
             (parts[i.val + 1]'(by omega)).head (hparts_val _ (List.getElem_mem _)).1)).filterMap
            hccFn) = [] := by
        refine List.filterMap_eq_nil_iff.mpr fun e he ↦ ?_
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
        have hplen := List.length_pos_of_ne_nil hparts_ne
        obtain ⟨_, hy, _⟩ := hparts_same i.val (by have := i.isLt; omega)
        simp [hccFn, hy]
      have hhcc_perm1 : (horizCrossColList W').Perm
          (steps.flatMap fun st ↦ horizCrossColList (realize st)) := by
        have hp := hW'_cp.filterMap hccFn
        rw [List.filterMap_append, hhcc_join_nil, List.append_nil] at hp
        rw [List.flatMap_map, List.filterMap_flatMap] at hp
        exact hp
      let extraHC : List (ℕ × ℕ × ℝ) := steps.flatMap fun st ↦ match st with
        | .sameSide b i₁ i₂ => horizCrossColList (realize (.sameSide b i₁ i₂))
        | _ => []
      have hhcc_step : ∀ st : PatchStep c,
          (horizCrossColList (realize st)).Perm
            ((match st with
                | .piece j _ => horizCrossColList (pieces[j.val]'(by omega)) | _ => []) ++
             (match st with
                | .sameSide b i₁ i₂ => horizCrossColList (realize (.sameSide b i₁ i₂))
                | _ => [])) := by
        intro st; cases st with
        | piece j rev =>
          cases rev
          · simp [realize]
          · simp only [realize, List.append_nil]
            rw [horizCrossColList_revAtomicWalk _ (fun i hi ↦ ((hpiece_val j).2 i hi).1)]
            exact List.reverse_perm _
        | sameSide b i₁ i₂ => simp
        | cross i b =>
          have hne : cxSide b ≠ cxSide (!b) := by cases b <;> simp [cxSide, Fin.ext_iff] <;> omega
          simp [realize, horizCrossColList_eq_filterMap, List.consecutivePairs, hne]
      have hperm_flat : (steps.flatMap fun st ↦ horizCrossColList (realize st)).Perm
          ((steps.flatMap fun st ↦ match st with
              | .piece j _ => horizCrossColList (pieces[j.val]'(by omega)) | _ => []) ++
            extraHC) :=
        perm_flatMap_append _ _ _ steps fun st _ ↦ hhcc_step st
      have hhcc_sel_nil : (sel.filterMap hccFn) = [] := by
        refine List.filterMap_eq_nil_iff.mpr fun e he ↦ ?_
        have hP := (List.mem_filter.mp he).2
        have hvc := (hP_spec e.1 e.2 hP).1
        dsimp only [hccFn]
        have h1 : ¬ (e.1.cx = e.2.cx ∧ e.1.cy.val + 1 = e.2.cy.val) := fun h ↦ by
          have := congrArg Fin.val hvc.1; omega
        have h2 : ¬ (e.1.cx = e.2.cx ∧ e.2.cy.val + 1 = e.1.cy.val) := fun h ↦ by
          have := congrArg Fin.val hvc.1; omega
        simp [h1, h2]
      have hhcc_W_perm : (horizCrossColList W).Perm
          ((W.consecutivePairs.filter fun e ↦ !P e.1 e.2).filterMap hccFn) := by
        have hpart : W.consecutivePairs.Perm
            ((W.consecutivePairs.filter fun e ↦ P e.1 e.2) ++
              (W.consecutivePairs.filter fun e ↦ !P e.1 e.2)) :=
          list_perm_filter_append_filter_not (fun e ↦ P e.1 e.2) W.consecutivePairs
        have hp := hpart.filterMap hccFn
        rw [List.filterMap_append, hhcc_sel_nil, List.nil_append] at hp
        exact hp
      have hhcc_pieces :
          (steps.flatMap fun st ↦ match st with
              | .piece j _ => horizCrossColList (pieces[j.val]'(by omega)) | _ => []).Perm
            (horizCrossColList W) := by
        have hfm_eq : (steps.flatMap fun st ↦ match st with
              | .piece j _ => horizCrossColList (pieces[j.val]'(by omega)) | _ => []) =
            pieceJs.flatMap fun j ↦ horizCrossColList (pieces[j.val]'(by omega)) := by
          have hgen : ∀ l : List (PatchStep c),
              (l.flatMap fun st ↦ match st with
                | .piece j _ => horizCrossColList (pieces[j.val]'(by omega)) | _ => []) =
              (l.filterMap fun st ↦ match st with | .piece j _ => some j | _ => none).flatMap
                fun j ↦ horizCrossColList (pieces[j.val]'(by omega)) := by
            intro l; induction l with
            | nil => simp
            | cons st tl ih => cases st <;> simp [ih]
          exact hgen steps
        have hfin_eq : (List.finRange (c + 1)).flatMap
              (fun j ↦ horizCrossColList (pieces[j.val]'(by omega))) =
            (pieces.flatMap List.consecutivePairs).filterMap hccFn := by
          rw [List.filterMap_flatMap]
          conv_rhs => rw [hpieces_fin_eq, List.flatMap_map]
          rfl
        rw [hfm_eq]
        exact (List.Perm.flatMap_right _ hjs_perm).trans
          ((hfin_eq ▸ hperm_in.filterMap hccFn).trans hhcc_W_perm.symm)
      have hhcc_final : (horizCrossColList W').Perm (horizCrossColList W ++ extraHC) :=
        hhcc_perm1.trans (hperm_flat.trans (hhcc_pieces.append (List.Perm.refl _)))
      have hextraHC_spec : ∀ t ∈ extraHC, t.2.2 = (u : ℝ) - 1 / 2 ∧ v₀ < t.1 ∧ t.1 < v₁ := by
        intro t ht
        obtain ⟨st, _, hmem_t⟩ := List.mem_flatMap.mp ht
        cases st with
        | piece _ _ => simp at hmem_t
        | cross _ _ => simp at hmem_t
        | sameSide b i₁ i₂ =>
          have hmem_e : (t.1, t.2.2) ∈ horizCrossList (realize (.sameSide b i₁ i₂)) := by
            rw [horizCrossList_eq_map_colList]; exact List.mem_map_of_mem hmem_t
          obtain ⟨hx_e, hlo_e, hhi_e⟩ := (vertBridge_spec u (cxSide b) (hcxSide_hx b)
            (cyOf i₁) (cyOf i₂) (y i₁) (y i₂) (hyOf_in i₁) (hyOf_in i₂)).2.2.2.2.2.2 _ hmem_e
          have h1 := (hsel_vc i₁).2.2.2
          have h2 := (hsel_vc i₂).2.2.2
          exact ⟨hx_e, by dsimp [cyOf] at hlo_e; omega, by dsimp [cyOf] at hhi_e; omega⟩
      have hextraHC_nil : v₀ + 1 = v₁ → extraHC = [] := fun hunit ↦ by
        cases heq : extraHC with
        | nil => rfl
        | cons t _ => have := hextraHC_spec t (heq ▸ List.mem_cons_self); omega
      let extraH : List (ℕ × ℝ) := extraHC.map fun t ↦ (t.1, t.2.2)
      refine ⟨extraH, ?_, ?_, fun hunit ↦ by simp [extraH, hextraHC_nil hunit], fun hunit ↦ ?_⟩
      · have hmap := hhcc_final.map (fun t : ℕ × ℕ × ℝ ↦ (t.1, t.2.2))
        rw [← horizCrossList_eq_map_colList, List.map_append, ← horizCrossList_eq_map_colList]
          at hmap
        exact hmap
      · intro e he
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
        exact hextraHC_spec t ht
      · simpa [hextraHC_nil hunit] using hhcc_final

end VertPatchApply

end Papers.arxiv_2107_10454

end
