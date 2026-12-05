module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Amram, Amir Rubin, Gera Weiss, "A Cycle
   Joining Construction of the Prefer-Max De Bruijn Sequence", arXiv:2104.02999 (v1),
   https://arxiv.org/abs/2104.02999. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_02999.NestingStructure

/-!
# Shift Rule for the Cycle-Joining Construction

This module formalizes Section 4.2 (``, ``,
and the infinite shift rule theorem) of Amram, Rubin, and Weiss (`arXiv:2104.02999v1`) directly
for `cycleJoiningSeq` and `infCycleJoining`.

## Main declarations

- `Papers.arxiv_2104_02999.trailingZeros`, `Papers.arxiv_2104_02999.IsLastOfCycle`:
  trailing-zero count and `last(u)` predicate characterizing words equal to `last(C)` for a
  cycle `C`, proved equivalent to `u = lastOfKey (keyOfVertex _ u)` over `Fin k` and invariant
  under `liftVertex` and `castSuccVertex`.
- `Papers.arxiv_2104_02999.cycleJoiningSucc`,
  `Papers.arxiv_2104_02999.listSucc_cycleJoiningSeq_cycleJoiningSucc`:
  computable shift-rule successor on `[k]^n \ {(k - 1) 0^{n - 1}}` for `cycleJoiningSeq`.
- `Papers.arxiv_2104_02999.infCycleJoiningSucc`,
  `Papers.arxiv_2104_02999.infCycleJoiningSucc_liftVertex`,
  `Papers.arxiv_2104_02999.infCycleJoining_succ`:
  infinite shift-rule successor on `ℕ^n`, compatibility with `liftVertex`, and correctness for
  `infCycleJoining n hn`.

## Source correspondence

Corresponds to Section 4.2 (`` and the infinite shift rule theorem) of
`Cycle-joining.tex` (`arXiv:2104.02999v1`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_02999

/-! ### Trailing Zeros and the `last(u)` Predicate -/

section LastOfCycle

/-- Number of trailing zeros of `u : DeBruijnVertex α n`. -/
def trailingZeros {α : Type*} [Zero α] [DecidableEq α] {n : ℕ} (u : DeBruijnVertex α n) : ℕ :=
  (u.val.reverse.takeWhile (fun a : α ↦ decide (a = 0))).length

lemma trailingZeros_def {α : Type*} [Zero α] [DecidableEq α] {n : ℕ}
    (u : DeBruijnVertex α n) :
    trailingZeros u = (u.val.reverse.takeWhile (fun a : α ↦ decide (a = 0))).length :=
  rfl

private lemma takeWhile_zero_spec {α : Type*} [Zero α] [DecidableEq α] :
    ∀ xs : List α,
      let l := (xs.takeWhile (fun a : α ↦ decide (a = 0))).length
      xs = List.replicate l 0 ++ xs.drop l ∧
        (xs.drop l = [] ∨ ∃ h : xs.drop l ≠ [], (xs.drop l).head h ≠ 0)
  | [] => by simp
  | a :: t => by
    by_cases ha : a = 0
    · subst ha; simpa [List.takeWhile_cons, List.replicate_succ] using takeWhile_zero_spec t
    · simp [ha]

private lemma takeWhile_zero_replicate_append {α : Type*} [Zero α] [DecidableEq α] :
    ∀ (l : ℕ) {rest : List α}, (rest = [] ∨ ∃ h : rest ≠ [], rest.head h ≠ 0) →
      ((List.replicate l (0 : α) ++ rest).takeWhile (fun a : α ↦ decide (a = 0))).length = l
  | 0, [], _ => by simp
  | 0, a :: _, h => by
    rcases h with h0 | ⟨_, hh⟩ <;> [simp at h0; simp [show a ≠ 0 by simpa using hh]]
  | l + 1, _, h => by simpa [List.replicate_succ] using takeWhile_zero_replicate_append l h

private lemma lex_finVal_iff {k : ℕ} :
    ∀ {l₁ l₂ : List (Fin k)},
      List.Lex (· < ·) (l₁.map Fin.val) (l₂.map Fin.val) ↔ List.Lex (· < ·) l₁ l₂
  | [], [] | [], _ :: _ | _ :: _, [] => by simp
  | a :: s, b :: t => by
    simp only [List.map_cons]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · generalize hx : a.1 = x, hy : b.1 = y at h
      cases h with
      | rel hab => subst hx hy; exact List.Lex.rel hab
      | cons hs => have hab : a = b := Fin.ext (hx.trans hy.symm); subst hab
                   exact List.Lex.cons (lex_finVal_iff.mp hs)
    · cases h with
      | rel hab => exact List.Lex.rel hab
      | cons hs => exact List.Lex.cons (lex_finVal_iff.mpr hs)

private lemma rotateVertex_liftVertex {k n : ℕ} (u : DeBruijnVertex (Fin k) n) (r : ℕ) :
    rotateVertex (liftVertex u) r = liftVertex (rotateVertex u r) := by
  ext1; simp [List.map_rotate]

private lemma isKeyWord_liftVertex_iff {k n : ℕ} {u : DeBruijnVertex (Fin k) n} :
    IsKeyWord (liftVertex u) ↔ IsKeyWord u := by
  have hlt : ∀ x y : DeBruijnVertex (Fin k) n,
      vertexColexLT (liftVertex x) (liftVertex y) ↔ vertexColexLT x y := fun x y ↦ by
    rw [vertexColexLT_iff, colexLT_iff, vertexColexLT_iff, colexLT_iff, val_liftVertex,
      val_liftVertex, ← List.map_reverse, ← List.map_reverse]
    exact lex_finVal_iff
  have hle : ∀ x y : DeBruijnVertex (Fin k) n,
      vertexColexLE (liftVertex x) (liftVertex y) ↔ vertexColexLE x y := fun x y ↦ by
    simp only [vertexColexLE_iff, colexLE_iff, ← vertexColexLT_iff, hlt x y,
      ← DeBruijnVertex.ext_iff, liftVertex_inj]
  simp only [isKeyWord_iff, rotateVertex_liftVertex, hle]

/-- Predicate `last(u)` characterizing words equal to `last(C)` for some cyclic equivalence
class `C`: either `u = 0^n`, or `u` begins with a nonzero symbol and moving its trailing block of
zeros to the front produces a co-lexicographic key-word. -/
def IsLastOfCycle {α : Type*} [LinearOrder α] [Zero α] {n : ℕ} (u : DeBruijnVertex α n) :
    Prop :=
  u = allZeroVertex α n ∨
    (u.val ≠ [] ∧ u.val.head? ≠ some 0 ∧ IsKeyWord (rotateVertex u (n - trailingZeros u)))

lemma isLastOfCycle_def {α : Type*} [LinearOrder α] [Zero α] {n : ℕ} (u : DeBruijnVertex α n) :
    IsLastOfCycle u =
      (u = allZeroVertex α n ∨
        (u.val ≠ [] ∧ u.val.head? ≠ some 0 ∧ IsKeyWord (rotateVertex u (n - trailingZeros u)))) :=
  rfl

lemma isLastOfCycle_iff {α : Type*} [LinearOrder α] [Zero α] {n : ℕ}
    {u : DeBruijnVertex α n} :
    IsLastOfCycle u ↔
      u = allZeroVertex α n ∨
        (u.val ≠ [] ∧ u.val.head? ≠ some 0 ∧ IsKeyWord (rotateVertex u (n - trailingZeros u))) :=
  Iff.rfl

/-- Decidability of the cycle-end predicate `IsLastOfCycle`. -/
instance instDecidablePredIsLastOfCycle {α : Type*} [LinearOrder α] [Zero α] {n : ℕ} :
    DecidablePred (IsLastOfCycle (α := α) (n := n)) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

@[simp]
lemma isLastOfCycle_allZeroVertex (α : Type*) [LinearOrder α] [Zero α] (n : ℕ) :
    IsLastOfCycle (allZeroVertex α n) :=
  isLastOfCycle_iff.mpr (Or.inl rfl)

private lemma exists_split_of_isLastOfCycle {α : Type*} [LinearOrder α] [Zero α] {n : ℕ}
    {u : DeBruijnVertex α n} (h : IsLastOfCycle u) (hne0 : u ≠ allZeroVertex α n) :
    ∃ (a : α) (w : List α) (l : ℕ), a ≠ 0 ∧ u.val = a :: w ++ List.replicate l 0 ∧
      (w = [] ∨ ∃ h : w ≠ [], w.getLast h ≠ 0) ∧
      ∀ hlen : (List.replicate l 0 ++ a :: w).length = n,
        IsKeyWord (DeBruijnVertex.mk (List.replicate l 0 ++ a :: w) hlen) := by
  obtain ⟨hne, hhead, hkey⟩ := (isLastOfCycle_iff.mp h).resolve_left hne0
  set l := trailingZeros u
  obtain ⟨hsplit, hdrop_nz⟩ := takeWhile_zero_spec u.val.reverse
  change u.val.reverse = List.replicate l 0 ++ u.val.reverse.drop l at hsplit
  set rest := u.val.reverse.drop l
  have hrev : u.val = rest.reverse ++ List.replicate l 0 := by
    simpa using congrArg List.reverse hsplit
  have hrest_ne : rest ≠ [] := fun h0 ↦ by
    rw [h0, List.reverse_nil, List.nil_append] at hrev
    have hl_pos : 0 < l := Nat.pos_of_ne_zero (fun hl0 ↦ hne (by simp [hrev, hl0]))
    obtain ⟨l', hl'⟩ := Nat.exists_eq_succ_of_ne_zero hl_pos.ne'
    exact hhead (by simp [hrev, hl', List.replicate_succ])
  have hfront_ne : rest.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hrest_ne
  rcases hfront : rest.reverse with _ | ⟨a, w⟩
  · exact absurd hfront hfront_ne
  · have hu_eq : u.val = a :: w ++ List.replicate l 0 := by simpa [hfront] using hrev
    have ha0 : a ≠ 0 := by simpa [hu_eq] using hhead
    have hrest' : rest = w.reverse ++ [a] := by simpa using congrArg List.reverse hfront
    have hw_nz : w = [] ∨ ∃ h : w ≠ [], w.getLast h ≠ 0 := by
      by_cases hw : w = []; · exact Or.inl hw
      refine Or.inr ⟨hw, ?_⟩
      have hgl : rest.head hrest_ne = w.getLast hw := by
        simp [hrest', List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hw),
          List.head_reverse]
      exact hgl ▸ (hdrop_nz.resolve_left hrest_ne).2
    refine ⟨a, w, l, ha0, hu_eq, hw_nz, fun hlen ↦ ?_⟩
    have hlen_aw : (a :: w).length + l = n := by
      have h1 := congrArg List.length hu_eq
      simp only [u.length_val, List.length_append, List.length_cons, List.length_replicate] at h1
      simp only [List.length_cons]; omega
    have hrot : rotateVertex u (n - l) = DeBruijnVertex.mk (List.replicate l 0 ++ a :: w) hlen := by
      ext1; rw [val_rotateVertex, hu_eq, show n - l = (a :: w).length by omega]
      exact List.rotate_append_length_eq _ _
    exact hrot ▸ hkey

/-- Over `Fin k` (`k ≥ 1`), `IsLastOfCycle u` holds iff `u = last(C)` for its cycle `C`. -/
theorem isLastOfCycle_iff_eq_lastOfKey {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) :
    IsLastOfCycle u ↔ u = lastOfKey (keyOfVertex NeZero.one_le u) := by
  constructor
  · intro h
    by_cases h0 : u = allZeroVertex (Fin k) n
    · rw [h0, keyOfVertex_eq_of_isKeyWord_of_isRotation NeZero.one_le
        (isKeyWord_allZeroVertex k n) (isRotation_refl _), lastOfKey_allZeroVertex]
    · obtain ⟨a, w, l, ha0, hu_eq, _, hkey⟩ := exists_split_of_isLastOfCycle h h0
      have hlen_aw : w.length + 1 + l = n := by
        have h1 := congrArg List.length hu_eq
        simp only [u.length_val, List.length_append, List.length_cons, List.length_replicate] at h1
        omega
      have hlen : (List.replicate l 0 ++ a :: w).length = n := by simp; omega
      let key : DeBruijnVertex (Fin k) n := DeBruijnVertex.mk (List.replicate l 0 ++ a :: w) hlen
      have hkey_eq := keyOfVertex_eq_of_isKeyWord_of_isRotation NeZero.one_le (hkey hlen)
        (isRotation_iff_exists_append.mpr ⟨a :: w, List.replicate l 0, hu_eq, rfl⟩)
      have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero (fun h ↦ ha0 (Fin.ext h))
      let σ : Fin k := ⟨a.1 - 1, by have := a.2; omega⟩
      have hσ : σ.1 + 1 < k := by change a.1 - 1 + 1 < k; have := a.2; omega
      have ha_eq : (⟨σ.1 + 1, hσ⟩ : Fin k) = a := Fin.ext (by change a.1 - 1 + 1 = a.1; omega)
      have hkey_val : key.val = List.replicate l 0 ++ ⟨σ.1 + 1, hσ⟩ :: w := by simp [key, ha_eq]
      rw [hkey_eq]; ext1; rw [lastOfKey_eq_of_eq_replicate_zero_cons hkey_val, ha_eq, hu_eq]
  · intro heq; set key := keyOfVertex NeZero.one_le u
    by_cases h0 : key = allZeroVertex (Fin k) n
    · rw [h0, lastOfKey_allZeroVertex] at heq; rw [heq]; exact isLastOfCycle_allZeroVertex _ _
    · obtain ⟨σ, hσ, w, _, hkey_eq⟩ := exists_eq_replicate_zero_cons_of_ne_allZero h0
      set l := leadingZeros key; let a : Fin k := ⟨σ.1 + 1, hσ⟩
      have ha0 : a ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [a] at this
      have hu_eq : u.val = a :: w ++ List.replicate l 0 :=
        heq ▸ lastOfKey_eq_of_eq_replicate_zero_cons hkey_eq
      have hkne : key.val ≠ [] := fun h0' ↦ by simp [h0'] at hkey_eq
      have hrest : w.reverse ++ [a] = [] ∨
          ∃ h : w.reverse ++ [a] ≠ [], (w.reverse ++ [a]).head h ≠ 0 := by
        refine Or.inr ⟨by simp, ?_⟩
        by_cases hw : w = []
        · subst hw; simpa using ha0
        · rw [List.head_append_of_ne_nil (List.reverse_ne_nil_iff.mpr hw), List.head_reverse]
          have hnz := getLast_ne_zero_of_isKeyWord (keyOfVertex_isKeyWord NeZero.one_le u) h0 hkne
          have hassoc : key.val = (List.replicate l 0 ++ [a]) ++ w := by
            rw [hkey_eq, List.append_assoc, List.singleton_append]
          have hgl : key.val.getLast hkne = w.getLast hw := by
            simp_rw [hassoc]; exact List.getLast_append_of_ne_nil _ hw
          rwa [← hgl]
      have hl : trailingZeros u = l := by
        rw [trailingZeros_def, show u.val.reverse = List.replicate l 0 ++ (w.reverse ++ [a]) by
          simp [hu_eq, List.append_assoc]]
        exact takeWhile_zero_replicate_append l hrest
      have hlen_aw : (a :: w).length + l = n := by
        have h1 := congrArg List.length hu_eq
        simp only [u.length_val, List.length_append, List.length_cons, List.length_replicate] at h1
        simp only [List.length_cons]; omega
      have hrot : rotateVertex u (n - trailingZeros u) = key := by
        ext1; rw [val_rotateVertex, hl, hu_eq, hkey_eq, show n - l = (a :: w).length by omega]
        exact List.rotate_append_length_eq _ _
      exact isLastOfCycle_iff.mpr (Or.inr ⟨by simp [hu_eq], by simp [hu_eq, ha0],
        hrot ▸ keyOfVertex_isKeyWord NeZero.one_le u⟩)

/-- Over `Fin k` (`k ≥ 1`), `IsLastOfCycle u` holds iff `u = last(C_m)` for some `m < c(n, k)`. -/
lemma isLastOfCycle_iff_exists_cycleAt {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) :
    IsLastOfCycle u ↔ ∃ (m : ℕ) (hm : m < keyWordCount n k), u = lastOfKey (keyAt n k m hm) := by
  rw [isLastOfCycle_iff_eq_lastOfKey]; constructor
  · intro heq
    obtain ⟨m, hm, hm_eq⟩ := List.getElem_of_mem
      (mem_keyWordList_iff.mpr (keyOfVertex_isKeyWord NeZero.one_le u))
    exact ⟨m, hm, by rw [show keyAt n k m hm = keyOfVertex NeZero.one_le u from hm_eq, ← heq]⟩
  · rintro ⟨m, hm, hm_eq⟩
    rw [hm_eq, keyOfVertex_eq_of_isKeyWord_of_isRotation NeZero.one_le (isKeyWord_keyAt n k m hm)
      (isRotation_symm (isRotation_lastOfKey _))]

/-- For `1 ≤ n` and `k ≥ 1`, `IsLastOfCycle u` holds iff `u` is the final element of some
cycle `C_m`. -/
lemma isLastOfCycle_iff_getLast_cycleAt {k n : ℕ} [NeZero k] (hn : 1 ≤ n)
    (u : DeBruijnVertex (Fin k) n) :
    IsLastOfCycle u ↔
      ∃ (m : ℕ) (hm : m < keyWordCount n k) (hne : cycleAt n k m hm ≠ []),
        u = (cycleAt n k m hm).getLast hne := by
  rw [isLastOfCycle_iff_exists_cycleAt]; constructor
  · rintro ⟨m, hm, heq⟩
    have hne : cycleAt n k m hm ≠ [] := by rw [cycleAt_def]; exact cycleOfKey_ne_nil hn _
    have hne' : cycleOfKey (keyAt n k m hm) ≠ [] := by rw [← cycleAt_def]; exact hne
    have hlast : (cycleAt n k m hm).getLast hne = u := by
      simpa only [cycleAt_def, heq] using getLast_cycleOfKey (keyAt n k m hm) hne'
    exact ⟨m, hm, hne, hlast.symm⟩
  · rintro ⟨m, hm, hne, heq⟩
    have hne' : cycleOfKey (keyAt n k m hm) ≠ [] := by rw [← cycleAt_def]; exact hne
    have hlast : (cycleAt n k m hm).getLast hne = lastOfKey (keyAt n k m hm) := by
      simpa only [cycleAt_def] using getLast_cycleOfKey (keyAt n k m hm) hne'
    exact ⟨m, hm, heq.trans hlast⟩

private lemma trailingZeros_liftVertex {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) :
    trailingZeros (liftVertex u) = trailingZeros u := by
  rw [trailingZeros_def, trailingZeros_def, val_liftVertex, ← List.map_reverse]
  induction u.val.reverse with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : a = 0
    · subst ha; simp [ih]
    · have ha' : a.1 ≠ 0 := fun h ↦ ha (Fin.ext h)
      simp [ha, ha']

@[simp]
lemma isLastOfCycle_liftVertex_iff {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) :
    IsLastOfCycle (liftVertex u) ↔ IsLastOfCycle u := by
  rw [isLastOfCycle_iff, isLastOfCycle_iff, ← liftVertex_allZeroVertex k n, liftVertex_inj,
    trailingZeros_liftVertex, rotateVertex_liftVertex, isKeyWord_liftVertex_iff]
  have hhead : (liftVertex u).val.head? ≠ some 0 ↔ u.val.head? ≠ some 0 := by
    rcases hu : u.val with _ | ⟨a, _⟩
    · simp [val_liftVertex, hu]
    · simp only [val_liftVertex, hu, List.map_cons, List.head?_cons, ne_eq, Option.some.injEq,
        Fin.ext_iff, Fin.val_zero]
  rw [hhead]; simp [val_liftVertex]

@[simp]
lemma isLastOfCycle_castSuccVertex_iff {k n : ℕ} [NeZero k] (u : DeBruijnVertex (Fin k) n) :
    IsLastOfCycle (castSuccVertex u) ↔ IsLastOfCycle u := by
  rw [← isLastOfCycle_liftVertex_iff, liftVertex_castSuccVertex, isLastOfCycle_liftVertex_iff]

end LastOfCycle

/-! ### Finite Shift Rule for `cycleJoiningSeq` -/

section FiniteShiftRule

/-- Successor function on `[k]^n \ {(k - 1) 0^{n - 1}}` implementing the shift rule for
`D(n, k)`. -/
def cycleJoiningSucc {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n) : DeBruijnVertex (Fin k) n :=
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  let σ : Fin k := u.val[0]'(by rw [u.length_val]; exact hn)
  if hσ : σ.1 + 1 < k then
    let u' : DeBruijnVertex (Fin k) n :=
      DeBruijnVertex.mk (⟨σ.1 + 1, hσ⟩ :: u.val.drop 1)
        (by simp only [List.length_cons, List.length_drop, u.length_val]; omega)
    if IsLastOfCycle u' then snocDropVertex hn u ⟨σ.1 + 1, hσ⟩
    else if IsLastOfCycle u then snocDropVertex hn u 0
    else snocDropVertex hn u σ
  else if IsLastOfCycle u then snocDropVertex hn u 0 else snocDropVertex hn u σ

lemma cycleJoiningSucc_def {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n) :
    cycleJoiningSucc hn hk u =
      have : NeZero k := ⟨Nat.ne_of_gt hk⟩
      let σ : Fin k := u.val[0]'(by rw [u.length_val]; exact hn)
      if hσ : σ.1 + 1 < k then
        let u' : DeBruijnVertex (Fin k) n :=
          DeBruijnVertex.mk (⟨σ.1 + 1, hσ⟩ :: u.val.drop 1)
            (by simp only [List.length_cons, List.length_drop, u.length_val]; omega)
        if IsLastOfCycle u' then snocDropVertex hn u ⟨σ.1 + 1, hσ⟩
        else if IsLastOfCycle u then snocDropVertex hn u 0
        else snocDropVertex hn u σ
      else if IsLastOfCycle u then snocDropVertex hn u 0 else snocDropVertex hn u σ :=
  rfl

lemma deBruijnAdj_cycleJoiningSucc {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n) :
    DeBruijnAdj u (cycleJoiningSucc hn hk u) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  rw [cycleJoiningSucc_def]; dsimp only
  split_ifs <;> exact deBruijnAdj_snocDropVertex hn u _

private lemma list_eq_head_cons_drop {α : Type*} :
    ∀ (xs : List α) (h : 0 < xs.length), xs = xs[0]'h :: xs.drop 1
  | _ :: _, _ => rfl

private lemma list_rotate_one_eq_snoc {α : Type*} :
    ∀ (xs : List α) (h : 0 < xs.length), xs.rotate 1 = xs.drop 1 ++ [xs[0]'h]
  | _ :: _, _ => by simp

private lemma listSucc_exists_of_ne_getLast {α : Type*} {L : List α} (hne : L ≠ [])
    {u : α} (hu : u ∈ L) (hlast : u ≠ L.getLast hne) : ∃ v : α, listSucc L u v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  have hi_ne : i ≠ L.length - 1 := fun heq ↦ hlast (by rw [List.getLast_eq_getElem]; congr 1)
  exact ⟨L[i + 1]'(by omega), i, by omega, rfl, rfl⟩

private lemma listSucc_insertAfter_mid {α : Type*} [DecidableEq α] {L C : List α} {x u v : α}
    (hnd : L.Nodup) (hx : x ∈ L) (huv : listSucc C u v) :
    listSucc (insertAfter L x C) u v := by
  obtain ⟨p, s, rfl⟩ := List.append_of_mem hx
  rw [insertAfter_eq_of_eq_append hnd rfl]
  rcases huv with ⟨i, hi, rfl, rfl⟩
  refine ⟨p.length + 1 + i, by simp; omega, ?_, ?_⟩
  · rw [List.getElem_append_right (by omega)]
    simp only [show p.length + 1 + i - p.length = i + 1 by omega, List.getElem_cons_succ]
    exact List.getElem_append_left (by omega)
  · rw [List.getElem_append_right (by omega)]
    simp only [show p.length + 1 + i + 1 - p.length = (i + 1) + 1 by omega, List.getElem_cons_succ]
    exact List.getElem_append_left hi

private lemma isLastOfCycle_cons_replicate_zero {n k : ℕ} [NeZero k] (hn : 1 ≤ n)
    {a : Fin k} (ha0 : a ≠ 0) (hlen : (a :: List.replicate (n - 1) 0).length = n) :
    IsLastOfCycle (DeBruijnVertex.mk (a :: List.replicate (n - 1) 0) hlen) := by
  let u : DeBruijnVertex (Fin k) n := DeBruijnVertex.mk (a :: List.replicate (n - 1) 0) hlen
  have htz : trailingZeros u = n - 1 := by
    rw [trailingZeros_def, show u.val.reverse = List.replicate (n - 1) 0 ++ [a] by simp [u]]
    exact takeWhile_zero_replicate_append (n - 1) (Or.inr ⟨by simp, by simpa using ha0⟩)
  have hlen' : (List.replicate (n - 1) (0 : Fin k) ++ [a]).length = n := by simp; omega
  let z : DeBruijnVertex (Fin k) n := DeBruijnVertex.mk (List.replicate (n - 1) 0 ++ [a]) hlen'
  have hrot_u : rotateVertex u (n - trailingZeros u) = z := by
    ext1; rw [val_rotateVertex, htz, show n - (n - 1) = ([a] : List (Fin k)).length by simp; omega]
    exact List.rotate_append_length_eq [a] (List.replicate (n - 1) 0)
  have hz_key : IsKeyWord z := by
    have ha_pos : 0 < a.1 := Nat.pos_of_ne_zero (fun h ↦ ha0 (Fin.ext h))
    intro r; rw [← rotateVertex_mod z r]
    rcases Nat.eq_zero_or_pos (r % n) with hmod0 | hmod_pos
    · rw [hmod0, rotateVertex_zero]; exact vertexColexLE_refl z
    · set r' := r % n
      have hr'_le : r' ≤ n - 1 := by have := Nat.mod_lt r hn; omega
      have hsplit : List.replicate (n - 1) (0 : Fin k) =
          List.replicate r' 0 ++ List.replicate (n - 1 - r') 0 := by
        rw [← List.replicate_add, Nat.add_sub_cancel' hr'_le]
      have hrot_val : (rotateVertex z r').val =
          (List.replicate (n - 1 - r') 0 ++ [a]) ++ List.replicate r' 0 := by
        simp only [val_rotateVertex, z, DeBruijnVertex.val_mk, hsplit, List.append_assoc]
        have hrot := List.rotate_append_length_eq (List.replicate r' (0 : Fin k))
          (List.replicate (n - 1 - r') 0 ++ [a])
        simp only [List.length_replicate] at hrot; rw [hrot, List.append_assoc]
      obtain ⟨r'', hr''⟩ := Nat.exists_eq_succ_of_ne_zero hmod_pos.ne'
      have hrev_rot : (rotateVertex z r').val.reverse =
          0 :: (List.replicate r'' 0 ++ a :: List.replicate (n - 1 - r') 0) := by
        rw [hrot_val, hr'']; simp [List.replicate_succ']
      have hrev_z : z.val.reverse = a :: List.replicate (n - 1) 0 := by simp [z]
      exact Or.inl (colexLT_iff.mpr (by
        rw [hrev_rot, hrev_z]; exact List.Lex.rel (Fin.lt_def.mpr ha_pos)))
  exact isLastOfCycle_iff.mpr (Or.inr ⟨by simp, by simp [ha0], hrot_u ▸ hz_key⟩)

private lemma eq_replicate_zero_append_not_head_zero' {k : ℕ} [NeZero k] :
    ∀ xs : List (Fin k), ∃ (j : ℕ) (w : List (Fin k)),
      xs = List.replicate j 0 ++ w ∧ (w = [] ∨ ∃ h : w ≠ [], w.head h ≠ 0)
  | [] => ⟨0, [], rfl, Or.inl rfl⟩
  | a :: t => by
    by_cases ha : a = 0
    · subst ha; obtain ⟨j, w, ht, hw⟩ := eq_replicate_zero_append_not_head_zero' t
      exact ⟨j + 1, w, by rw [ht, List.replicate_succ, List.cons_append], hw⟩
    · exact ⟨0, a :: t, rfl, Or.inr ⟨List.cons_ne_nil a t, by simp [ha]⟩⟩

private lemma eq_predOfKey_iff_headSucc_eq_lastOfKey {n k : ℕ} [NeZero k] (hn : 1 ≤ n)
    {r : ℕ} (hr : r < keyWordCount n k) (hrne : keyAt n k r hr ≠ allZeroVertex (Fin k) n)
    (u : DeBruijnVertex (Fin k) n) :
    u = predOfKey (keyAt n k r hr) ↔
      ∃ hσ : (u.val[0]'(by rw [u.length_val]; exact hn)).1 + 1 < k,
        (DeBruijnVertex.mk (⟨(u.val[0]'(by rw [u.length_val]; exact hn)).1 + 1, hσ⟩ ::
          u.val.drop 1) (by simp only [List.length_cons, List.length_drop, u.length_val]; omega) :
          DeBruijnVertex (Fin k) n) = lastOfKey (keyAt n k r hr) := by
  obtain ⟨τ, hτ, y, _, hkr_eq⟩ := exists_eq_replicate_zero_cons_of_ne_allZero hrne
  have hu_cons := list_eq_head_cons_drop u.val (by rw [u.length_val]; exact hn)
  constructor
  · intro hu; have hval := congrArg DeBruijnVertex.val hu
    rw [predOfKey_eq_of_eq_replicate_zero_cons hkr_eq, hu_cons, List.cons_append,
      List.cons.injEq] at hval
    have hhead : (u.val[0]'(by rw [u.length_val]; exact hn)).1 = τ.1 := congrArg Fin.val hval.1
    refine ⟨by omega, ?_⟩; ext1
    rw [DeBruijnVertex.val_mk, lastOfKey_eq_of_eq_replicate_zero_cons hkr_eq, hval.2,
      List.cons_append, List.cons.injEq]
    exact ⟨Fin.ext (by simp [hhead]), rfl⟩
  · rintro ⟨hσ, hlast⟩; have hval := congrArg DeBruijnVertex.val hlast
    rw [DeBruijnVertex.val_mk, lastOfKey_eq_of_eq_replicate_zero_cons hkr_eq, List.cons_append,
      List.cons.injEq] at hval
    ext1; rw [predOfKey_eq_of_eq_replicate_zero_cons hkr_eq, hu_cons, hval.2,
      List.cons_append, List.cons.injEq]
    exact ⟨Fin.ext (by have := congrArg Fin.val hval.1; simp only at this; omega), rfl⟩

private lemma cycleJoiningSeq_case2 {n k : ℕ} [NeZero k] (hn : 1 ≤ n) (hk : 1 ≤ k)
    {u : DeBruijnVertex (Fin k) n}
    (hu : u ≠ DeBruijnVertex.mk (⟨k - 1, by omega⟩ :: List.replicate (n - 1) 0) (by simp; omega))
    (hnot_succ : ∀ hσ : (u.val[0]'(by rw [u.length_val]; exact hn)).1 + 1 < k,
      ¬ IsLastOfCycle (DeBruijnVertex.mk
        (⟨(u.val[0]'(by rw [u.length_val]; exact hn)).1 + 1, hσ⟩ :: u.val.drop 1)
        (by simp only [List.length_cons, List.length_drop, u.length_val]; omega) :
        DeBruijnVertex (Fin k) n))
    (hlast_u : IsLastOfCycle u) {τ : Fin k}
    (hsucc_uv : listSucc (cycleJoiningSeq n k hn hk) u (snocDropVertex hn u τ)) : τ = 0 := by
  have hnd := (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
  have hu_cons := list_eq_head_cons_drop u.val (by rw [u.length_val]; exact hn)
  have hdrop_ne_rep : u.val.drop 1 ≠ List.replicate (n - 1) 0 := by
    intro hdrop
    have hlt : (u.val[0]'(by rw [u.length_val]; exact hn)).1 + 1 < k := by
      have h2 := (u.val[0]'(by rw [u.length_val]; exact hn)).2
      by_contra hge; apply hu; ext1; rw [hu_cons, hdrop]
      exact congrArg (· :: List.replicate (n - 1) 0) (Fin.ext (by change _ = k - 1; omega))
    exact hnot_succ hlt (by
      simpa [hdrop] using isLastOfCycle_cons_replicate_zero hn
        (a := ⟨(u.val[0]'(by rw [u.length_val]; exact hn)).1 + 1, hlt⟩)
        (fun h ↦ by have := congrArg Fin.val h; simp at this) (by simp; omega))
  have hu_ne0 : u ≠ allZeroVertex (Fin k) n := fun h0 ↦
    hdrop_ne_rep (by simpa [val_allZeroVertex, List.drop_replicate] using
      (congrArg (fun x : DeBruijnVertex (Fin k) n ↦ x.val.drop 1) h0))
  obtain ⟨m, hm, hu_last⟩ := (isLastOfCycle_iff_exists_cycleAt u).mp hlast_u
  have hm_pos : 0 < m := by
    by_contra hm0; obtain rfl : m = 0 := by omega
    rw [keyAt_zero_allZeroVertex, lastOfKey_allZeroVertex] at hu_last; exact hu_ne0 hu_last
  have hkm_ne : keyAt n k m hm ≠ allZeroVertex (Fin k) n := fun h0 ↦ by
    have := (keyAt_eq_iff hm (keyWordCount_pos n k hk)).mp
      (h0.trans (keyAt_zero_allZeroVertex n k).symm); omega
  obtain ⟨σ', hσ', tail, _, hkm_eq⟩ := exists_eq_replicate_zero_cons_of_ne_allZero hkm_ne
  obtain ⟨j, w', htail, hw'⟩ := eq_replicate_zero_append_not_head_zero' tail
  set i := leadingZeros (keyAt n k m hm)
  have hkm' : (keyAt n k m hm).val =
      List.replicate i 0 ++ ⟨σ'.1 + 1, hσ'⟩ :: (List.replicate j 0 ++ w') := by
    rwa [htail] at hkm_eq
  obtain ⟨p, ⟨hp, hv_mem⟩, _⟩ := existsUnique_cycleAt_mem hn (snocDropVertex hn u τ)
  have hv_ne_first : snocDropVertex hn u τ ≠ firstOfKey (keyAt n k p hp) := by
    intro hv_first
    have hp_pos : 0 < p := by
      by_contra hp0; obtain rfl : p = 0 := by omega
      rw [keyAt_zero_allZeroVertex, firstOfKey_allZeroVertex] at hv_first
      have h1 := congrArg (List.take (n - 1)) (congrArg DeBruijnVertex.val hv_first)
      rw [val_snocDropVertex, List.take_left' (by simp [u.length_val]), val_allZeroVertex,
        List.take_replicate, Nat.min_eq_left (Nat.sub_le n 1)] at h1
      exact hdrop_ne_rep h1
    have hsucc_pred := listSucc_cycleJoiningSeq_predOfKey_firstOfKey n k hn hp_pos hp
    have hu_pred : u = predOfKey (keyAt n k p hp) :=
      listSucc.unique_left hnd hsucc_uv (hv_first ▸ hsucc_pred)
    have hkp_ne : keyAt n k p hp ≠ allZeroVertex (Fin k) n := fun h0 ↦ by
      have := (keyAt_eq_iff hp (keyWordCount_pos n k hk)).mp
        (h0.trans (keyAt_zero_allZeroVertex n k).symm); omega
    obtain ⟨hσ, hu'_last⟩ := (eq_predOfKey_iff_headSucc_eq_lastOfKey hn hp hkp_ne u).mp hu_pred
    exact hnot_succ hσ ((isLastOfCycle_iff_exists_cycleAt _).mpr ⟨p, hp, hu'_last⟩)
  have hsucc_last : listSucc (cycleJoiningSeq n k hn hk)
      (lastOfKey (keyAt n k m hm)) (snocDropVertex hn u τ) := hu_last ▸ hsucc_uv
  have himm := isImmediatelyEmbedded_of_listSucc_last n k hn hm hp hsucc_last hv_mem hv_ne_first
  obtain ⟨_, hsuff⟩ := keyAt_and_suffix_of_immediatelyEmbedded n k hn himm hkm' hw'
  obtain ⟨j₁, j₂, _, hv_val⟩ := hsuff (snocDropVertex hn u τ) hv_mem hsucc_last.listLt
  rw [val_snocDropVertex] at hv_val
  have hrep_eq : List.replicate (i + 1 + j₁) (0 : Fin k) = List.replicate (i + j₁) 0 ++ [0] := by
    rw [show i + 1 + j₁ = (i + j₁) + 1 by omega, List.replicate_succ']
  have hlast_eq : (u.val.drop 1 ++ [τ]).getLast (List.append_ne_nil_of_right_ne_nil _ (by simp)) =
      (List.replicate j₂ 0 ++ w' ++ (List.replicate (i + j₁) 0 ++ [0])).getLast
        (List.append_ne_nil_of_right_ne_nil _ (by simp)) := by
    simp_rw [← hrep_eq, hv_val]
  simpa only [← List.append_assoc, List.getLast_append_singleton] using hlast_eq

private lemma cycleJoiningSeq_case3 {n k : ℕ} [NeZero k] (hn : 1 ≤ n) (hk : 1 ≤ k)
    {u : DeBruijnVertex (Fin k) n}
    (hnot_succ : ∀ hσ : (u.val[0]'(by rw [u.length_val]; exact hn)).1 + 1 < k,
      ¬ IsLastOfCycle (DeBruijnVertex.mk
        (⟨(u.val[0]'(by rw [u.length_val]; exact hn)).1 + 1, hσ⟩ :: u.val.drop 1)
        (by simp only [List.length_cons, List.length_drop, u.length_val]; omega) :
        DeBruijnVertex (Fin k) n))
    (hnot_u : ¬ IsLastOfCycle u) :
    listSucc (cycleJoiningSeq n k hn hk) u
      (snocDropVertex hn u (u.val[0]'(by rw [u.length_val]; exact hn))) := by
  obtain ⟨m, ⟨hm, hu_mem⟩, _⟩ := existsUnique_cycleAt_mem hn u
  have hm_pos : 0 < m := by
    by_contra hm0; obtain rfl : m = 0 := by omega
    rw [cycleAt_def, keyAt_zero_allZeroVertex, cycleOfKey_allZeroVertex k n hn,
      List.mem_singleton] at hu_mem
    exact hnot_u (hu_mem ▸ isLastOfCycle_allZeroVertex (Fin k) n)
  obtain ⟨m', hm_eq⟩ := Nat.exists_eq_add_one_of_ne_zero hm_pos.ne'; subst hm_eq
  have hcyc_ne : cycleAt n k (m' + 1) hm ≠ [] := by rw [cycleAt_def]; exact cycleOfKey_ne_nil hn _
  obtain ⟨idx, hidx, hget_u⟩ := List.getElem_of_mem hu_mem
  have hidx_ne : idx ≠ (cycleAt n k (m' + 1) hm).length - 1 := fun heq ↦ hnot_u
    ((isLastOfCycle_iff_exists_cycleAt u).mpr ⟨m' + 1, hm, by
      rw [← hget_u, show (cycleAt n k (m' + 1) hm)[idx]'hidx =
        (cycleAt n k (m' + 1) hm).getLast hcyc_ne from by rw [List.getLast_eq_getElem]; congr 1]
      have hne' : cycleOfKey (keyAt n k (m' + 1) hm) ≠ [] := by rw [← cycleAt_def]; exact hcyc_ne
      simpa only [cycleAt_def] using getLast_cycleOfKey (keyAt n k (m' + 1) hm) hne'⟩)
  have hidx1 : idx + 1 < (cycleAt n k (m' + 1) hm).length := by omega
  have hget_succ : (cycleAt n k (m' + 1) hm)[idx + 1]'hidx1 =
      snocDropVertex hn u (u.val[0]'(by rw [u.length_val]; exact hn)) := by
    have hrot_u : rotateVertex (firstOfKey (keyAt n k (m' + 1) hm)) idx = u := by
      simpa only [cycleAt_def, cycleOfKey_def, List.getElem_map, List.getElem_range] using hget_u
    have hrot1 : (cycleAt n k (m' + 1) hm)[idx + 1]'hidx1 = rotateVertex u 1 := by
      simp only [cycleAt_def, cycleOfKey_def, List.getElem_map, List.getElem_range]
      rw [← hrot_u, rotateVertex_add]
    rw [hrot1]; ext1; rw [val_rotateVertex, val_snocDropVertex]
    exact list_rotate_one_eq_snoc u.val (by rw [u.length_val]; exact hn)
  have hstage_base : listSucc (cycleJoiningAux n k (m' + 1)) u
      (snocDropVertex hn u (u.val[0]'(by rw [u.length_val]; exact hn))) := by
    rw [cycleJoiningAux_succ_of_lt hm]
    have hnd_m' := cycleJoiningStage_nodup n k hn hk m' (Nat.lt_of_succ_lt hm)
    have hpred_mem := predOfKey_mem_cycleJoiningStage n k hn m' hm
    rw [cycleJoiningStage_def] at hnd_m' hpred_mem
    exact listSucc_insertAfter_mid hnd_m' hpred_mem ⟨idx, hidx1, hget_u, hget_succ⟩
  have hstage_all : ∀ s (hs : s < keyWordCount n k), m' + 1 ≤ s →
      listSucc (cycleJoiningAux n k s) u
        (snocDropVertex hn u (u.val[0]'(by rw [u.length_val]; exact hn))) := by
    intro s hs hms
    induction s with
    | zero => omega
    | succ s ih =>
      rcases eq_or_lt_of_le hms with heq | hlt
      · have hs_eq : s = m' := by omega
        subst hs_eq; exact hstage_base
      · have hs_lt : s < keyWordCount n k := Nat.lt_of_succ_lt hs
        have hnd_s := cycleJoiningStage_nodup n k hn hk s hs_lt
        rw [cycleJoiningStage_def] at hnd_s; rw [cycleJoiningAux_succ_of_lt hs]
        refine listSucc_insertAfter_of_ne hnd_s (ih hs_lt (Nat.lt_succ_iff.mp hlt))
          (fun hu_pred ↦ ?_)
        have hs1_ne : keyAt n k (s + 1) hs ≠ allZeroVertex (Fin k) n := fun h0 ↦ by
          have := (keyAt_eq_iff hs (keyWordCount_pos n k hk)).mp
            (h0.trans (keyAt_zero_allZeroVertex n k).symm); omega
        obtain ⟨hσ, hu'_last⟩ := (eq_predOfKey_iff_headSucc_eq_lastOfKey hn hs hs1_ne u).mp hu_pred
        exact hnot_succ hσ ((isLastOfCycle_iff_exists_cycleAt _).mpr ⟨s + 1, hs, hu'_last⟩)
  rw [cycleJoiningSeq_def, cycleJoiningStage_def]
  exact hstage_all (keyWordCount n k - 1)
    (Nat.sub_lt (keyWordCount_pos n k hk) Nat.one_pos) (Nat.le_sub_one_of_lt hm)

/-- For every `1 ≤ n`, `1 ≤ k`, and `u ≠ (k - 1) 0^{n - 1}`, `cycleJoiningSucc hn hk u` is the
immediate successor of `u` in `cycleJoiningSeq n k hn hk`. -/
theorem listSucc_cycleJoiningSeq_cycleJoiningSucc (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n)
    (hu : u ≠ DeBruijnVertex.mk (⟨k - 1, by omega⟩ :: List.replicate (n - 1) ⟨0, hk⟩)
      (by simp; omega)) :
    listSucc (cycleJoiningSeq n k hn hk) u (cycleJoiningSucc hn hk u) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  have hDB := cycleJoiningSeq_isDeBruijnSeq n k hn hk
  have hne_seq : cycleJoiningSeq n k hn hk ≠ [] := fun h0 ↦ by
    have hlen := hDB.length_eq; rw [h0, List.length_nil] at hlen
    exact Nat.ne_of_gt (Nat.pow_pos hk) hlen.symm
  have hu_ne_last : u ≠ (cycleJoiningSeq n k hn hk).getLast hne_seq := by
    rw [cycleJoiningSeq_getLast n k hn hk hne_seq]; exact hu
  obtain ⟨v, hsucc_uv⟩ := listSucc_exists_of_ne_getLast hne_seq (hDB.2.1 u) hu_ne_last
  obtain ⟨τ, rfl⟩ := exists_snocDropVertex_of_deBruijnAdj hn (hsucc_uv.deBruijnAdj hDB.2.2.1)
  rw [cycleJoiningSucc_def]; dsimp only
  split_ifs with hσ hlast_u' hlast_u hlast_u
  · obtain ⟨r, hr, hu'_last⟩ := (isLastOfCycle_iff_exists_cycleAt _).mp hlast_u'
    have hr0 : 0 < r := by
      by_contra hr_0; obtain rfl : r = 0 := by omega
      rw [keyAt_zero_allZeroVertex, lastOfKey_allZeroVertex] at hu'_last
      have h1 := congrArg (fun x ↦ x.val[0]?) hu'_last
      have hlt0 : 0 < n := hn
      simp only [DeBruijnVertex.val_mk, val_allZeroVertex, List.getElem?_cons_zero,
        List.getElem?_replicate, hlt0, ↓reduceIte, Option.some.injEq] at h1
      have h2 := congrArg Fin.val h1; simp at h2
    have hkr_ne : keyAt n k r hr ≠ allZeroVertex (Fin k) n := fun h0 ↦ by
      have := (keyAt_eq_iff hr (keyWordCount_pos n k hk)).mp
        (h0.trans (keyAt_zero_allZeroVertex n k).symm); omega
    obtain ⟨τ', hτ', y, _, hkr_eq⟩ := exists_eq_replicate_zero_cons_of_ne_allZero hkr_ne
    have hpred_eq := (eq_predOfKey_iff_headSucc_eq_lastOfKey hn hr hkr_ne u).mpr ⟨hσ, hu'_last⟩
    have hval := congrArg DeBruijnVertex.val hu'_last
    rw [DeBruijnVertex.val_mk, lastOfKey_eq_of_eq_replicate_zero_cons hkr_eq, List.cons_append,
      List.cons.injEq] at hval
    have hfirst_eq : firstOfKey (keyAt n k r hr) =
        snocDropVertex hn u ⟨(u.val[0]'(by rw [u.length_val]; exact hn)).1 + 1, hσ⟩ := by
      ext1; rw [firstOfKey_eq_of_eq_replicate_zero_cons hkr_eq, val_snocDropVertex, ← hval.2,
        ← hval.1]
    have hsucc := listSucc_cycleJoiningSeq_predOfKey_firstOfKey n k hn hr0 hr
    rwa [← hpred_eq, hfirst_eq] at hsucc
  · rw [← cycleJoiningSeq_case2 hn hk hu (fun _ ↦ hlast_u') hlast_u hsucc_uv]; exact hsucc_uv
  · exact cycleJoiningSeq_case3 hn hk (fun _ ↦ hlast_u') hlast_u
  · rw [← cycleJoiningSeq_case2 hn hk hu (fun hσ' ↦ absurd hσ' hσ) hlast_u hsucc_uv]
    exact hsucc_uv
  · exact cycleJoiningSeq_case3 hn hk (fun hσ' ↦ absurd hσ' hσ) hlast_u

/-- Characterization of the immediate successor of `u ≠ (k - 1) 0^{n - 1}` in `D(n, k)`. -/
lemma listSucc_cycleJoiningSeq_iff_cycleJoiningSucc (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    {u v : DeBruijnVertex (Fin k) n}
    (hu : u ≠ DeBruijnVertex.mk (⟨k - 1, by omega⟩ :: List.replicate (n - 1) ⟨0, hk⟩)
      (by simp; omega)) :
    listSucc (cycleJoiningSeq n k hn hk) u v ↔ v = cycleJoiningSucc hn hk u := by
  have hnd := (cycleJoiningSeq_isDeBruijnSeq n k hn hk).1
  have hsucc := listSucc_cycleJoiningSeq_cycleJoiningSucc n k hn hk u hu
  exact ⟨fun h ↦ listSucc.unique_right hnd h hsucc, fun hv ↦ hv ▸ hsucc⟩

end FiniteShiftRule

/-! ### Infinite Shift Rule for `infCycleJoining` -/

section InfiniteShiftRule

/-- Successor function on `ℕ^n` implementing the shift rule for the infinite sequence `D(n)`. -/
def infCycleJoiningSucc {n : ℕ} (hn : 1 ≤ n) (u : DeBruijnVertex ℕ n) : DeBruijnVertex ℕ n :=
  let σ : ℕ := u.val[0]'(by rw [u.length_val]; exact hn)
  let u' : DeBruijnVertex ℕ n :=
    DeBruijnVertex.mk ((σ + 1) :: u.val.drop 1)
      (by simp only [List.length_cons, List.length_drop, u.length_val]; omega)
  if IsLastOfCycle u' then snocDropVertex hn u (σ + 1)
  else if IsLastOfCycle u then snocDropVertex hn u 0
  else snocDropVertex hn u σ

lemma infCycleJoiningSucc_def {n : ℕ} (hn : 1 ≤ n) (u : DeBruijnVertex ℕ n) :
    infCycleJoiningSucc hn u =
      let σ : ℕ := u.val[0]'(by rw [u.length_val]; exact hn)
      let u' : DeBruijnVertex ℕ n :=
        DeBruijnVertex.mk ((σ + 1) :: u.val.drop 1)
          (by simp only [List.length_cons, List.length_drop, u.length_val]; omega)
      if IsLastOfCycle u' then snocDropVertex hn u (σ + 1)
      else if IsLastOfCycle u then snocDropVertex hn u 0
      else snocDropVertex hn u σ :=
  rfl

lemma deBruijnAdj_infCycleJoiningSucc {n : ℕ} (hn : 1 ≤ n) (u : DeBruijnVertex ℕ n) :
    DeBruijnAdj u (infCycleJoiningSucc hn u) := by
  rw [infCycleJoiningSucc_def]; dsimp only
  split_ifs <;> exact deBruijnAdj_snocDropVertex hn u _

private lemma not_isLastOfCycle_max_succ_of_ne {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n)
    (hhead : (u.val[0]'(by rw [u.length_val]; exact hn)).1 + 1 = k)
    (hu : u ≠ DeBruijnVertex.mk (⟨k - 1, by omega⟩ :: List.replicate (n - 1) ⟨0, hk⟩)
      (by simp; omega)) :
    ¬ IsLastOfCycle (DeBruijnVertex.mk (k :: (liftVertex u).val.drop 1)
      (by simp only [List.length_cons, List.length_drop, (liftVertex u).length_val]; omega) :
      DeBruijnVertex ℕ n) := by
  intro hlast
  have hne0 : (DeBruijnVertex.mk (k :: (liftVertex u).val.drop 1)
      (by simp only [List.length_cons, List.length_drop, (liftVertex u).length_val]; omega) :
      DeBruijnVertex ℕ n) ≠ allZeroVertex ℕ n := fun h0 ↦ by
    have h1 := congrArg (fun x ↦ x.val[0]?) h0
    have hlt0 : 0 < n := hn
    simp only [DeBruijnVertex.val_mk, val_allZeroVertex, List.getElem?_cons_zero,
      List.getElem?_replicate, hlt0, ↓reduceIte, Option.some.injEq] at h1
    omega
  obtain ⟨a, rest, l, _, hu'_eq, _, hkey⟩ := exists_split_of_isLastOfCycle hlast hne0
  have ha_eq : a = k := by
    have h1 := congrArg List.head? hu'_eq
    simp only [DeBruijnVertex.val_mk, List.cons_append, List.head?_cons,
      Option.some.injEq] at h1
    exact h1.symm
  have hdrop_eq : (liftVertex u).val.drop 1 = rest ++ List.replicate l 0 := by
    simpa using congrArg List.tail hu'_eq
  have hrest_ne : rest ≠ [] := by
    rintro rfl; rw [List.nil_append] at hdrop_eq
    have hl : l = n - 1 := by
      simpa [u.length_val] using (congrArg List.length hdrop_eq).symm
    apply hu; ext1
    rcases hu_eq : u.val with _ | ⟨σ, w⟩
    · have hlen := u.length_val; rw [hu_eq, List.length_nil] at hlen; omega
    · have hσ_eq : σ = ⟨k - 1, by omega⟩ := Fin.ext (by
        have h1 : (u.val[0]'(by rw [u.length_val]; exact hn)).1 = σ.1 := by simp [hu_eq]
        change σ.1 = k - 1; omega)
      have hw_eq : w = List.replicate (n - 1) ⟨0, hk⟩ :=
        List.map_injective_iff.mpr Fin.val_injective (by
          simpa [Function.comp_def, hu_eq, hl] using hdrop_eq)
      rw [hσ_eq, hw_eq]; rfl
  have hrest_last_lt : rest.getLast hrest_ne < k := by
    have hmem := List.mem_of_mem_drop
      (hdrop_eq ▸ List.mem_append_left _ (List.getLast_mem hrest_ne))
    rw [val_liftVertex, List.mem_map] at hmem; obtain ⟨b, _, hb⟩ := hmem; exact hb ▸ b.2
  have hlen_key : (List.replicate l 0 ++ a :: rest).length = n := by
    have h1 := congrArg List.length hu'_eq
    simp only [DeBruijnVertex.val_mk, List.length_cons, List.length_append, List.length_drop,
      val_liftVertex, List.length_map, u.length_val, List.length_replicate] at h1
    simp only [List.length_append, List.length_replicate, List.length_cons]; omega
  let key : DeBruijnVertex ℕ n := DeBruijnVertex.mk (List.replicate l 0 ++ a :: rest) hlen_key
  have hrot_val : (rotateVertex key (l + 1)).val = rest ++ List.replicate l 0 ++ [a] := by
    simp only [val_rotateVertex, key, DeBruijnVertex.val_mk]
    have hassoc : List.replicate l 0 ++ a :: rest = (List.replicate l 0 ++ [a]) ++ rest := by
      simp [List.append_assoc]
    have hrot := List.rotate_append_length_eq (List.replicate l 0 ++ [a]) rest
    have hlen_pref : (List.replicate l (0 : ℕ) ++ [a]).length = l + 1 := by simp
    rw [hlen_pref] at hrot; rw [hassoc, hrot, List.append_assoc]
  have hrev_key : key.val.reverse =
      rest.getLast hrest_ne :: (rest.dropLast.reverse ++ a :: List.replicate l 0) := by
    simp only [key, DeBruijnVertex.val_mk]
    conv_lhs => rw [← List.dropLast_append_getLast hrest_ne]
    simp [List.append_assoc]
  have hrev_rot : (rotateVertex key (l + 1)).val.reverse =
      a :: (List.replicate l 0 ++ rest.reverse) := by
    simp [hrot_val, List.append_assoc]
  have hlt : vertexColexLT key (rotateVertex key (l + 1)) := by
    rw [vertexColexLT_iff, colexLT_iff, hrev_key, hrev_rot]
    exact List.Lex.rel (ha_eq ▸ hrest_last_lt)
  exact (not_vertexColexLT_iff_le.mpr (hkey hlen_key (l + 1))) hlt

/-- Compatibility of the finite and infinite shift rules on `[k]^n \ {(k - 1) 0^{n - 1}}`. -/
theorem infCycleJoiningSucc_liftVertex {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n)
    (hu : u ≠ DeBruijnVertex.mk (⟨k - 1, by omega⟩ :: List.replicate (n - 1) ⟨0, hk⟩)
      (by simp; omega)) :
    infCycleJoiningSucc hn (liftVertex u) = liftVertex (cycleJoiningSucc hn hk u) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩
  rw [infCycleJoiningSucc_def, cycleJoiningSucc_def]; dsimp only
  have h0_eq : (liftVertex u).val[0]'(by rw [(liftVertex u).length_val]; exact hn) =
      (u.val[0]'(by rw [u.length_val]; exact hn)).1 := by simp [val_liftVertex]
  have hsnoc : ∀ a : Fin k,
      snocDropVertex hn (liftVertex u) a.1 = liftVertex (snocDropVertex hn u a) := fun a ↦ by
    ext1; simp
  by_cases hσ : (u.val[0]'(by rw [u.length_val]; exact hn)).1 + 1 < k
  · rw [dite_eq_left_of_eq_true (eq_true hσ)]
    let u' : DeBruijnVertex (Fin k) n :=
      DeBruijnVertex.mk (⟨(u.val[0]'(by rw [u.length_val]; exact hn)).1 + 1, hσ⟩ ::
        u.val.drop 1) (by simp only [List.length_cons, List.length_drop, u.length_val]; omega)
    have hu'_lift : (DeBruijnVertex.mk
        (((liftVertex u).val[0]'(by rw [(liftVertex u).length_val]; exact hn) + 1) ::
          (liftVertex u).val.drop 1)
        (by simp only [List.length_cons, List.length_drop, (liftVertex u).length_val]; omega) :
        DeBruijnVertex ℕ n) = liftVertex u' := by
      ext1; simp [u']
    simp only [hu'_lift, isLastOfCycle_liftVertex_iff]
    split_ifs
    · ext1; simp
    · exact hsnoc 0
    · exact h0_eq ▸ hsnoc _
  · rw [dite_eq_right_of_eq_false (eq_false hσ)]
    have hhead_eq : (u.val[0]'(by rw [u.length_val]; exact hn)).1 + 1 = k := by
      have hlt := (u.val[0]'(by rw [u.length_val]; exact hn)).2; omega
    have hnot : ¬ IsLastOfCycle (DeBruijnVertex.mk
        (((liftVertex u).val[0]'(by rw [(liftVertex u).length_val]; exact hn) + 1) ::
          (liftVertex u).val.drop 1) (by
          simp only [List.length_cons, List.length_drop, (liftVertex u).length_val]; omega) :
        DeBruijnVertex ℕ n) := by
      have heq_mk : (DeBruijnVertex.mk
          (((liftVertex u).val[0]'(by rw [(liftVertex u).length_val]; exact hn) + 1) ::
            (liftVertex u).val.drop 1) (by
            simp only [List.length_cons, List.length_drop, (liftVertex u).length_val]; omega) :
          DeBruijnVertex ℕ n) =
          DeBruijnVertex.mk (k :: (liftVertex u).val.drop 1) (by
            simp only [List.length_cons, List.length_drop, (liftVertex u).length_val]; omega) := by
        ext1; simp [hhead_eq]
      rw [heq_mk]; exact not_isLastOfCycle_max_succ_of_ne hn hk u hhead_eq hu
    simp only [ite_eq_right (fun h ↦ absurd h hnot), isLastOfCycle_liftVertex_iff]
    split_ifs <;> [exact hsnoc 0; exact (h0_eq ▸ hsnoc _)]

/-- `infCycleJoiningSucc` computes the immediate successor at every index of
`infCycleJoining n hn`. -/
theorem infCycleJoining_succ (n : ℕ) (hn : 1 ≤ n) (i : ℕ) :
    infCycleJoining n hn (i + 1) = infCycleJoiningSucc hn (infCycleJoining n hn i) := by
  set k := i + 2; have hk : 1 ≤ k := by omega
  set seq := cycleJoiningSeq n k hn hk
  have hDB := cycleJoiningSeq_isDeBruijnSeq n k hn hk
  have hi1_lt : i + 1 < seq.length := by
    rw [hDB.length_eq]; have hpow : k ≤ k ^ n := Nat.le_self_pow (by omega) k; omega
  have hi_lt : i < seq.length := Nat.lt_of_succ_lt hi1_lt
  have hne_seq : seq ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hu_ne_last : seq[i]'hi_lt ≠ seq.getLast hne_seq := fun heq ↦ by
    rw [List.getLast_eq_getElem] at heq
    have := (List.Nodup.getElem_inj_iff hDB.1).mp heq; omega
  have hu_ne : seq[i]'hi_lt ≠
      DeBruijnVertex.mk (⟨k - 1, by omega⟩ :: List.replicate (n - 1) ⟨0, hk⟩) (by simp; omega) := by
    rwa [← cycleJoiningSeq_getLast n k hn hk hne_seq]
  have heq_succ : seq[i + 1]'hi1_lt = cycleJoiningSucc hn hk (seq[i]'hi_lt) :=
    (listSucc_cycleJoiningSeq_iff_cycleJoiningSucc n k hn hk hu_ne).mp ⟨i, hi1_lt, rfl, rfl⟩
  rw [infCycleJoining_eq_liftVertex n k (i + 1) hn hk hi1_lt,
    infCycleJoining_eq_liftVertex n k i hn hk hi_lt, heq_succ,
    infCycleJoiningSucc_liftVertex hn hk _ hu_ne]

end InfiniteShiftRule

end Papers.arxiv_2104_02999
