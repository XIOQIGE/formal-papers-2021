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

public import Papers.arxiv_2104_02999.OnionAndShiftRule
public import Papers.arxiv_2104_02999.FKMWordCombinatorics

/-!
# The FKM Theorem and Shift Rules for Prefer-Min De Bruijn Sequences

This module formalizes Section 4.3 (``) of Amram, Rubin, and Weiss
(`arXiv:2104.02999v1`): the shift rules `revPrefMinNext` (`next` for `rev_Pmin(n, k)`) and
`prefMinNextInv` (`next⁻¹` for `Pmin(n, k)`), the Lyndon-root characterization of `IsLastOfCycle`
under reversal and complementation, and `prefMin_eq_fkmCycleVertices` (``).

## Main declarations

- `Papers.arxiv_2104_02999.revPrefMinNext`, `Papers.arxiv_2104_02999.revPrefMinNext_shift_rule`
- `Papers.arxiv_2104_02999.prefMinNextInv`, `Papers.arxiv_2104_02999.prefMinNextInv_shift_rule`,
  `Papers.arxiv_2104_02999.revPrefMinNext_revVertex_prefMinNextInv`
- `Papers.arxiv_2104_02999.leadingMax`,
  `Papers.arxiv_2104_02999.isKeyWord_compl_rev_iff_exists_lyndon`,
  `Papers.arxiv_2104_02999.isLastOfCycle_compl_rev_iff_exists_lyndon`
- `Papers.arxiv_2104_02999.prefMin_eq_fkmCycleVertices`,
  `Papers.arxiv_2104_02999.map_getLast_prefMin_eq_fkmWord`,
  `Papers.arxiv_2104_02999.prefMin_deBruijnVerticesToWord_eq_fkmWord`

## Source correspondence and errata

Corresponds to Section 4.3 (``) of `Cycle-joining.tex`
(`arXiv:2104.02999v1`). Line 1107 writes `[k]^n \ {0(k - 1)^n}` instead of
`[k]^n \ {0(k - 1)^{n-1}}` (see `erratum_fkm_next_domain`); `revPrefMinNext_shift_rule` states the
sharp domain.
-/

@[expose] public section

namespace Papers.arxiv_2104_02999

/-! ### Section 4.3: Shift Rules `next` and `next⁻¹` -/

private lemma vertex_val_ne_nil {α : Type*} {n : ℕ} (hn : 1 ≤ n) (v : DeBruijnVertex α n) :
    v.val ≠ [] := fun h0 ↦ by
  have := congrArg List.length h0; rw [DeBruijnVertex.length_val, List.length_nil] at this; omega

private lemma div_lyndon_pos {α : Type*} [LT α] {n : ℕ} (hn : 1 ≤ n) {L : List α}
    (hL : List.IsLyndon L) (hdvd : L.length ∣ n) : 0 < n / L.length :=
  Nat.div_pos (Nat.le_of_dvd hn hdvd) (List.length_pos_of_ne_nil hL.ne_nil)

private lemma length_repeatList_div {α : Type*} {n : ℕ} {L : List α} (hdvd : L.length ∣ n) :
    (repeatList L (n / L.length)).length = n := by rw [length_repeatList, Nat.div_mul_cancel hdvd]

private lemma listSucc_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {L : List α} {u v : α} : listSucc (L.map f) (f u) (f v) ↔ listSucc L u v := by
  refine ⟨?_, fun ⟨i, hi, hu, hv⟩ ↦ ⟨i, by simpa using hi, by simp [hu], by simp [hv]⟩⟩
  rintro ⟨i, hi, hu, hv⟩; rw [List.length_map] at hi; rw [List.getElem_map] at hu hv
  exact ⟨i, hi, hf hu, hf hv⟩

private lemma listSucc_reverse_iff {α : Type*} {L : List α} {u v : α} :
    listSucc L.reverse v u ↔ listSucc L u v := by
  refine ⟨fun ⟨i, hi, hv, hu⟩ ↦ ?_, fun ⟨j, hj, hu, hv⟩ ↦ ?_⟩
  · rw [List.length_reverse] at hi; rw [List.getElem_reverse] at hv hu
    exact ⟨L.length - 1 - (i + 1), by omega, hu, by
      simpa only [show L.length - 1 - (i + 1) + 1 = L.length - 1 - i by omega] using hv⟩
  · refine ⟨L.length - 1 - (j + 1), by rw [List.length_reverse]; omega, ?_, ?_⟩ <;>
      (rw [List.getElem_reverse]; first | (convert hv using 2; omega) | (convert hu using 2; omega))

private lemma complVertex_cons_replicate_zero_max {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    complVertex (DeBruijnVertex.mk ((⟨0, hk⟩ : Fin k) :: List.replicate (n - 1) ⟨k - 1, by omega⟩)
      (by rw [List.length_cons, List.length_replicate, Nat.sub_add_cancel hn])) =
      DeBruijnVertex.mk (⟨k - 1, by omega⟩ :: List.replicate (n - 1) (⟨0, hk⟩ : Fin k))
        (by rw [List.length_cons, List.length_replicate, Nat.sub_add_cancel hn]) := by
  ext1; simp only [val_complVertex, DeBruijnVertex.val_mk, List.map_cons, List.map_replicate,
    List.cons.injEq, List.replicate_inj]
  exact ⟨Fin.ext (by simp [val_complFin]), ⟨trivial, Or.inr (Fin.ext (by simp [val_complFin]))⟩⟩

/-- The shift-rule successor operator `next` on `[k]^n \ {0 (k - 1)^{n - 1}}` for
`rev_Pmin(n, k)`. -/
def revPrefMinNext {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (u : DeBruijnVertex (Fin k) n) :
    DeBruijnVertex (Fin k) n := complVertex (revPrefMaxSucc hn hk (complVertex u))

lemma revPrefMinNext_def {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (u : DeBruijnVertex (Fin k) n) :
    revPrefMinNext hn hk u = complVertex (revPrefMaxSucc hn hk (complVertex u)) := rfl

/-- De Bruijn adjacency is preserved by `revPrefMinNext`. -/
lemma deBruijnAdj_revPrefMinNext {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n) : DeBruijnAdj u (revPrefMinNext hn hk u) := by
  rw [revPrefMinNext_def, ← deBruijnAdj_complVertex_iff, complVertex_complVertex]
  exact deBruijnAdj_revPrefMaxSucc hn hk (complVertex u)

/-- Shift-rule theorem for `rev_Pmin(n, k)`: for every `u ≠ 0 (k - 1)^{n - 1}`,
`revPrefMinNext hn hk u` is the immediate successor of `u` in `revPrefMin n k hn hk`. -/
theorem revPrefMinNext_shift_rule (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) {u : DeBruijnVertex (Fin k) n}
    (hu : u ≠ DeBruijnVertex.mk (⟨0, hk⟩ :: List.replicate (n - 1) ⟨k - 1, by omega⟩)
      (by simp; omega)) : listSucc (revPrefMin n k hn hk) u (revPrefMinNext hn hk u) := by
  have hcomp_ne : complVertex u ≠ DeBruijnVertex.mk (⟨k - 1, by omega⟩ ::
      List.replicate (n - 1) ⟨0, hk⟩)
      (by rw [List.length_cons, List.length_replicate, Nat.sub_add_cancel hn]) := fun heq ↦ hu (by
    have h1 := congrArg complVertex heq
    rwa [complVertex_complVertex, ← complVertex_cons_replicate_zero_max hn hk,
      complVertex_complVertex] at h1)
  rw [revPrefMin_eq_compl_revPrefMax, revPrefMinNext_def, ← complVertex_complVertex u,
    listSucc_map_iff complVertex_injective, complVertex_complVertex]
  exact revPrefMax_shift_rule n k hn hk hcomp_ne

/-- The inverse shift rule `next⁻¹` on `[k]^n \ {(k - 1)^n}` for `Pmin(n, k)`. -/
def prefMinNextInv {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (u : DeBruijnVertex (Fin k) n) :
    DeBruijnVertex (Fin k) n :=
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩; let a : Fin k := u.val[0]'(by rw [u.length_val]; exact hn)
  if ha : a.1 + 1 < k then
    if IsLastOfCycle (complVertex (revVertex (snocDropVertex hn u a))) then
      snocDropVertex hn u ⟨a.1 + 1, ha⟩ else snocDropVertex hn u a
  else if a.1 = k - 1 then
    match (List.finRange k).find?
      (fun b ↦ decide (IsLastOfCycle (complVertex (revVertex (snocDropVertex hn u b))))) with
    | some b => snocDropVertex hn u b | none => snocDropVertex hn u a
  else snocDropVertex hn u a

lemma prefMinNextInv_def {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (u : DeBruijnVertex (Fin k) n) :
    prefMinNextInv hn hk u = (have : NeZero k := ⟨Nat.ne_of_gt hk⟩
      let a : Fin k := u.val[0]'(by rw [u.length_val]; exact hn); if ha : a.1 + 1 < k then
        if IsLastOfCycle (complVertex (revVertex (snocDropVertex hn u a))) then
          snocDropVertex hn u ⟨a.1 + 1, ha⟩ else snocDropVertex hn u a
      else if a.1 = k - 1 then
        match (List.finRange k).find?
          (fun b ↦ decide (IsLastOfCycle (complVertex (revVertex (snocDropVertex hn u b))))) with
        | some b => snocDropVertex hn u b | none => snocDropVertex hn u a
      else snocDropVertex hn u a) := rfl

/-- De Bruijn adjacency is preserved by `prefMinNextInv`. -/
lemma deBruijnAdj_prefMinNextInv {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n) : DeBruijnAdj u (prefMinNextInv hn hk u) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩; rw [prefMinNextInv_def]; dsimp only
  split_ifs <;> try exact deBruijnAdj_snocDropVertex hn u _
  cases (List.finRange k).find? _ <;> exact deBruijnAdj_snocDropVertex hn u _

/-! ### Lyndon-Root Characterization of Cycle-Terminal Words -/

/-- Number of leading maximal symbols `k - 1` in `w : List (Fin k)`. -/
def leadingMax {k : ℕ} (hk : 1 ≤ k) (w : List (Fin k)) : ℕ :=
  (w.takeWhile (fun a : Fin k ↦ decide (a = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩))).length

lemma leadingMax_def {k : ℕ} (hk : 1 ≤ k) (w : List (Fin k)) : leadingMax hk w =
    (w.takeWhile (fun a : Fin k ↦ decide (a = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩))).length := rfl

private lemma fin_le_max {k : ℕ} (hk : 1 ≤ k) (a : Fin k) :
    a ≤ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := Fin.le_def.mpr (Nat.le_sub_one_of_lt a.isLt)

private lemma take_takeWhile_eq_replicate {α : Type*} (a : α) [DecidableEq α] (w : List α) :
    w.take (w.takeWhile (fun x ↦ decide (x = a))).length =
      List.replicate (w.takeWhile (fun x ↦ decide (x = a))).length a := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.takeWhile_cons]; split_ifs with hx <;> [skip; rfl]
    simp only [List.length_cons, List.take_succ_cons, List.replicate_succ, of_decide_eq_true hx,
      List.cons.injEq, true_and]; exact ih

private lemma list_lt_of_getElem_lt {α : Type*} [LinearOrder α] {A B : List α} (i : ℕ)
    (hiA : i < A.length) (hiB : i < B.length)
    (heq : ∀ (j : ℕ) (hj : j < i), A[j]'(Nat.lt_trans hj hiA) = B[j]'(Nat.lt_trans hj hiB))
    (hlt : A[i] < B[i]) : A < B := by
  have htake : A.take i = B.take i := List.ext_getElem
    (by rw [List.length_take_of_le hiA.le, List.length_take_of_le hiB.le]) fun j hj₁ _ ↦ by
      rw [List.length_take_of_le hiA.le] at hj₁; simp only [List.getElem_take]; exact heq j hj₁
  rw [← List.take_append_drop i A, List.drop_eq_getElem_cons hiA,
    ← List.take_append_drop i B, List.drop_eq_getElem_cons hiB, htake]
  exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (List.Lex.rel hlt) _)

private lemma exists_lt_getElem_of_lt_len {α : Type*} [LinearOrder α] {A B : List α}
    (hlen : A.length = B.length) (h : A < B) : ∃ i : ℕ, ∃ hi : i < A.length,
      (∀ (j : ℕ) (hj : j < i), A[j]'(Nat.lt_trans hj hi) = B[j]'(hlen ▸ Nat.lt_trans hj hi)) ∧
        A[i] < B[i]'(hlen ▸ hi) := by
  induction A generalizing B with
  | nil => obtain rfl : B = [] := List.length_eq_zero_iff.mp hlen.symm; exact absurd h (lt_irrefl _)
  | cons a as ih =>
    rcases B with _ | ⟨b, bs⟩; · simp at hlen
    cases (List.lt_iff_lex_lt (a :: as) (b :: bs)).mp h with
    | rel hab => exact ⟨0, by simp, fun _ hj ↦ by omega, hab⟩
    | cons has =>
      obtain ⟨i, hi, heq, hlt⟩ := ih (by simpa using hlen) ((List.lt_iff_lex_lt as bs).mpr has)
      exact ⟨i + 1, by simpa using hi, fun j hj ↦ by
        rcases j with _ | j' <;> [rfl; exact heq j' (by omega)], hlt⟩

private lemma take_mono_of_le_len {α : Type*} [LinearOrder α] {A B : List α}
    (hlen : A.length = B.length) (h : A ≤ B) (m : ℕ) : A.take m ≤ B.take m := by
  rcases eq_or_lt_of_le h with rfl | hlt; · exact le_rfl
  obtain ⟨j, hj, heq, hlt_j⟩ := exists_lt_getElem_of_lt_len hlen hlt; by_cases hjm : j < m
  · exact le_of_lt (list_lt_of_getElem_lt j (by simp; omega) (by simp; omega)
      (fun i hi ↦ by simp only [List.getElem_take]; exact heq i hi)
      (by simp only [List.getElem_take]; exact hlt_j))
  · exact le_of_eq (List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by
      simp only [List.length_take] at hi; simp only [List.getElem_take]; exact heq i (by omega))

private lemma getElem_eq_of_take_eq {α : Type*} {A B : List α} {m j : ℕ}
    (htake : A.take m = B.take m) (hjm : j < m) (hjA : j < A.length) (hjB : j < B.length) :
    A[j] = B[j] := by
  have h1 := congrArg (fun l : List α ↦ l[j]?) htake
  rwa [List.getElem?_take_of_lt hjm, List.getElem?_take_of_lt hjm,
    List.getElem?_eq_getElem hjA, List.getElem?_eq_getElem hjB, Option.some.injEq] at h1

private lemma map_complFin_lt_iff {k : ℕ} {A B : List (Fin k)} (hlen : A.length = B.length) :
    A.map complFin < B.map complFin ↔ B < A := ⟨fun h ↦ by
  obtain ⟨i, hi, heq, hlt⟩ := exists_lt_getElem_of_lt_len (by simp [hlen]) h
  simp only [List.length_map] at hi; exact list_lt_of_getElem_lt i (hlen ▸ hi) hi
    (fun j hj ↦ (complFin_injective (by simpa only [List.getElem_map] using heq j hj)).symm)
    (complFin_lt_iff.mp (by simpa only [List.getElem_map] using hlt)), fun h ↦ by
  obtain ⟨i, hi, heq, hlt⟩ := exists_lt_getElem_of_lt_len hlen.symm h
  exact list_lt_of_getElem_lt i (by simp; omega) (by simp; omega)
    (fun j hj ↦ by simp only [List.getElem_map]; exact congrArg complFin (heq j hj).symm)
    (by simp only [List.getElem_map]; exact complFin_lt_iff.mpr hlt)⟩

private lemma vertexColexLE_compl_rev_iff {k n : ℕ} (x y : DeBruijnVertex (Fin k) n) :
    vertexColexLE (complVertex (revVertex x)) (complVertex (revVertex y)) ↔ y.val ≤ x.val := by
  rw [vertexColexLE_iff, colexLE_iff_le_reverse, val_complVertex, val_revVertex,
    val_complVertex, val_revVertex, ← List.map_reverse, List.reverse_reverse,
    ← List.map_reverse, List.reverse_reverse, le_iff_lt_or_eq, le_iff_lt_or_eq,
    map_complFin_lt_iff (x.length_val.trans y.length_val.symm),
    (List.map_injective_iff.mpr complFin_injective).eq_iff, eq_comm]

private lemma rotateVertex_compl_rev {k n : ℕ} (w : DeBruijnVertex (Fin k) n) {s : ℕ} (hs : s ≤ n) :
    rotateVertex (complVertex (revVertex w)) (n - s) =
      complVertex (revVertex (rotateVertex w s)) := by
  ext1; rw [val_rotateVertex, val_complVertex, val_revVertex, val_complVertex, val_revVertex,
    val_rotateVertex, ← List.map_rotate,
    List.rotate_eq_drop_append_take (by simp [w.length_val] : n - s ≤ w.val.reverse.length),
    List.rotate_eq_drop_append_take (w.length_val.symm ▸ hs), List.reverse_append,
    List.reverse_take, List.reverse_drop, w.length_val]

private lemma list_rotate_mod_len {α : Type*} (w : List α) (r : ℕ) :
    w.rotate (r % w.length) = w.rotate r := by
  have hmul : ∀ m, w.rotate (w.length * m) = w := fun m ↦ by
    induction m with | zero => simp | succ m ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih,
      List.rotate_length]
  conv_rhs => rw [← Nat.div_add_mod r w.length, ← List.rotate_rotate, hmul]

private lemma le_rotate_repeatList_lyndon {α : Type*} [LinearOrder α] {L : List α}
    (hL : List.IsLyndon L) {q : ℕ} (hq : 1 ≤ q) (r : ℕ) :
    repeatList L q ≤ (repeatList L q).rotate r := by
  have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hL.ne_nil
  rw [rotate_repeatList, ← list_rotate_mod_len L r]; set s := r % L.length
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos; · simp [hs0]
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0); simp only [repeatList_succ]
  obtain ⟨i, hi, heq, hlt_i⟩ :=
    exists_lt_getElem_of_lt_len (by simp) (hL.lt_rotate hs_pos (Nat.mod_lt r hL_pos))
  exact le_of_lt (list_lt_of_getElem_lt i (by simp; omega) (by simp; omega)
    (fun j hj ↦ by
      rw [List.getElem_append_left (Nat.lt_trans hj hi), List.getElem_append_left
        (by simp only [List.length_rotate]; exact Nat.lt_trans hj hi)]; exact heq j hj)
    (by
      rw [List.getElem_append_left hi, List.getElem_append_left
        (by simp only [List.length_rotate]; exact hi)]; exact hlt_i))

/-- `complVertex (revVertex v)` is a co-lexicographic key-word if and only if `v` is a periodic
repetition of a Lyndon word whose length divides `n`. -/
theorem isKeyWord_compl_rev_iff_exists_lyndon {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (v : DeBruijnVertex (Fin k) n) : IsKeyWord (complVertex (revVertex v)) ↔
      ∃ L ∈ lyndonDividingList n k, v.val = repeatList L (n / L.length) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩; rw [isKeyWord_iff]; refine ⟨fun hkey ↦ ?_, ?_⟩
  · obtain ⟨⟨⟨L, hL_lyn, hL_dvd⟩, r⟩, ⟨hr_lt, hv_eq⟩, _⟩ :=
      existsUnique_lyndon_rotate_repeatList (vertex_val_ne_nil hn v)
    have hL_dvd' : L.length ∣ n := v.length_val ▸ hL_dvd
    have hv_eq' : v.val = repeatList (L.rotate r) (n / L.length) := by
      simpa only [v.length_val] using hv_eq
    refine ⟨L, (mem_lyndonDividingList_iff hn).mpr ⟨hL_lyn, hL_dvd'⟩, le_antisymm ?_ ?_⟩
    · set s := L.length - r
      have hs_le : s ≤ n := le_trans (Nat.sub_le _ _) (Nat.le_of_dvd hn hL_dvd')
      have hrot_back : (rotateVertex v s).val = repeatList L (n / L.length) := by
        rw [val_rotateVertex, hv_eq', rotate_repeatList, List.rotate_rotate,
          Nat.add_sub_cancel' (le_of_lt hr_lt), List.rotate_length]
      rw [← hrot_back, ← vertexColexLE_compl_rev_iff, ← rotateVertex_compl_rev v hs_le]
      exact hkey (n - s)
    · rw [hv_eq', ← rotate_repeatList]
      exact le_rotate_repeatList_lyndon hL_lyn (div_lyndon_pos hn hL_lyn hL_dvd') r
  · rintro ⟨L, hL_mem, hv_eq⟩ r
    obtain ⟨hL_lyn, hL_dvd⟩ := (mem_lyndonDividingList_iff hn).mp hL_mem
    have hr_lt : r % n < n := Nat.mod_lt r hn
    rw [← rotateVertex_mod _ r, show r % n = n - (n - r % n) by omega,
      rotateVertex_compl_rev v (Nat.sub_le n (r % n)), vertexColexLE_compl_rev_iff,
      val_rotateVertex, hv_eq]
    exact le_rotate_repeatList_lyndon hL_lyn (div_lyndon_pos hn hL_lyn hL_dvd) (n - r % n)

/-- `complVertex (revVertex w)` is the final vertex of its cycle if and only if `w = (k - 1)^n`
or `w` does not end with `k - 1` and rotating its leading run of `k - 1` symbols to the back yields
a periodic repetition of a Lyndon word whose length divides `n`. -/
theorem isLastOfCycle_compl_rev_iff_exists_lyndon {n k : ℕ} [NeZero k] (hn : 1 ≤ n)
    (w : DeBruijnVertex (Fin k) n) : IsLastOfCycle (complVertex (revVertex w)) ↔
      w.val = List.replicate n ⟨k - 1, Nat.sub_lt NeZero.one_le Nat.one_pos⟩ ∨
        (w.val.getLast? ≠ some ⟨k - 1, Nat.sub_lt NeZero.one_le Nat.one_pos⟩ ∧
          ∃ L ∈ lyndonDividingList n k,
            w.val.rotate (leadingMax NeZero.one_le w.val) = repeatList L (n / L.length)) := by
  have hk : 1 ≤ k := NeZero.one_le
  set z : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  have h0_eq : (complVertex (revVertex w) = allZeroVertex (Fin k) n) ↔
      w.val = List.replicate n z := by
    rw [DeBruijnVertex.ext_iff, val_complVertex, val_revVertex, val_allZeroVertex]; constructor
    · intro h; have h1 := congrArg (fun l : List (Fin k) ↦ (l.map complFin).reverse) h
      simp only [List.map_map, Function.comp_def, complFin_complFin, List.map_id',
        List.reverse_reverse, List.reverse_replicate, List.map_replicate] at h1
      rwa [show complFin (0 : Fin k) = z by ext; simp [val_complFin, z]] at h1
    · intro h; rw [h, List.reverse_replicate, List.map_replicate]
      congr 1; ext; simp [val_complFin, z]
  have hhead_iff : (complVertex (revVertex w)).val.head? ≠ some 0 ↔ w.val.getLast? ≠ some z := by
    rw [val_complVertex, val_revVertex, List.head?_map, List.head?_reverse]
    rcases w.val.getLast? with _ | c <;> [simp; (simp only [Option.map_some, ne_eq,
      Option.some.injEq, Fin.ext_iff, val_complFin, Fin.val_zero, z]; have := c.isLt; omega)]
  have htz_eq : trailingZeros (complVertex (revVertex w)) = leadingMax hk w.val := by
    rw [trailingZeros_def, leadingMax_def, val_complVertex, val_revVertex, ← List.map_reverse,
      List.reverse_reverse]
    have hmap_tw : (w.val.map complFin).takeWhile (fun x ↦ decide (x = 0)) =
        (w.val.takeWhile (fun a ↦ decide (a = z))).map complFin := by
      induction w.val with
      | nil => rfl
      | cons a t ih =>
        have hpred : (decide (complFin a = 0)) = (decide (a = z)) := by
          rw [decide_eq_decide]; simp only [Fin.ext_iff, val_complFin, Fin.val_zero, z]
          have := a.isLt; omega
        simp only [List.map_cons, List.takeWhile_cons, hpred]
        by_cases haz : decide (a = z) = true <;> simp [haz, ih]
    rw [hmap_tw, List.length_map]
  have htz_le : trailingZeros (complVertex (revVertex w)) ≤ n := by
    rw [trailingZeros_def]; exact le_trans (List.takeWhile_prefix _).length_le (by simp)
  rw [isLastOfCycle_iff, h0_eq, htz_eq]; refine or_congr Iff.rfl ?_
  rw [and_iff_right (vertex_val_ne_nil hn _), hhead_iff,
    rotateVertex_compl_rev w (htz_eq ▸ htz_le), isKeyWord_compl_rev_iff_exists_lyndon hn hk]
  simp only [val_rotateVertex]

/-! ### Lyndon Increment, Reversal Duality, and Shift Rule for `prefMinNextInv` -/

private lemma isLyndon_cons_replicate_gt {α : Type*} [LinearOrder α] {a b : α}
    (hab : a < b) (m : ℕ) : List.IsLyndon (a :: List.replicate m b) := by
  refine List.isLyndon_iff_lt_rotate.mpr ⟨List.cons_ne_nil a _, fun j hj0 hj ↦ ?_⟩
  simp only [List.length_cons, List.length_replicate] at hj
  refine list_lt_of_getElem_lt 0 (by simp) (by simp) (fun _ ht ↦ by omega) ?_
  simp only [List.getElem_cons_zero, List.getElem_rotate, Nat.zero_add,
    List.length_cons, List.length_replicate, Nat.mod_eq_of_lt hj]
  rcases j with _ | j' <;> [omega; simp [hab]]

private lemma head_lt_max_of_repeatList_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {L W_pre : List (Fin k)} (hL_lyn : List.IsLyndon L) (hL_dvd : L.length ∣ n)
    {c : Fin k} {l : ℕ} (hc : c < ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
    (hW_eq : repeatList L (n / L.length) =
      W_pre ++ [c] ++ List.replicate l ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
    (hpre : W_pre ≠ []) : W_pre.head hpre < ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
  have hq_pos := div_lyndon_pos hn hL_lyn hL_dvd; have hW_len := length_repeatList_div hL_dvd
  have hW_ne : repeatList L (n / L.length) ≠ [] := fun h0 ↦ by
    rw [h0, List.length_nil] at hW_len; omega
  have h1 : (repeatList L (n / L.length)).head hW_ne = W_pre.head hpre := by
    simp_rw [hW_eq, List.append_assoc]; exact List.head_append_of_ne_nil hpre
  have h2 : (repeatList L (n / L.length)).head hW_ne = L.head hL_lyn.ne_nil := by
    obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero hq_pos.ne'
    simp only [hq', repeatList_succ]; exact List.head_append_of_ne_nil hL_lyn.ne_nil
  have hc_mem : c ∈ L := by
    obtain ⟨idx, _, hidx_eq⟩ := List.getElem_of_mem (by rw [hW_eq]; simp : c ∈ repeatList L _)
    rw [← hidx_eq, getElem_repeatList]; exact List.getElem_mem _
  have hle_c : L.head hL_lyn.ne_nil ≤ c := by
    rcases List.exists_cons_of_ne_nil hL_lyn.ne_nil with ⟨l₀, ls, hl⟩
    rw [show L.head hL_lyn.ne_nil = l₀ by simp [hl]]
    rcases List.mem_cons.mp (hl ▸ hc_mem) with rfl | h <;> [exact le_rfl;
      exact (hl ▸ hL_lyn).head_le_of_mem h]
  exact lt_of_le_of_lt (h1.symm.trans_le (h2.trans_le hle_c)) hc

private lemma isLyndon_increment_last_nonmax {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {L : List (Fin k)} (hL_lyn : List.IsLyndon L) (hL_dvd : L.length ∣ n)
    {W_pre : List (Fin k)} {c : Fin k} {l : ℕ} (hc : c < ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
    (hW_eq : repeatList L (n / L.length) =
      W_pre ++ [c] ++ List.replicate l ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
    (hc'_lt : W_pre = [] → (⟨c.1 + 1, by have : c.1 < k - 1 := hc; omega⟩ : Fin k) <
      ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) :
    List.IsLyndon (W_pre ++ [⟨c.1 + 1, by have : c.1 < k - 1 := hc; omega⟩] ++
      List.replicate l ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) := by
  set z : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  set c' : Fin k := ⟨c.1 + 1, by have : c.1 < k - 1 := hc; omega⟩
  set W := repeatList L (n / L.length); set W_cand := W_pre ++ [c'] ++ List.replicate l z
  have hq_pos := div_lyndon_pos hn hL_lyn hL_dvd; have hW_len := length_repeatList_div hL_dvd
  by_cases hpre : W_pre = []
  · have hl_eq : l = n - 1 := by
      have h1 := congrArg List.length hW_eq; simp [W, hW_len, hpre] at h1; omega
    rw [show W_cand = c' :: List.replicate (n - 1) z by simp [W_cand, hpre, hl_eq]]
    exact isLyndon_cons_replicate_gt (hc'_lt hpre) (n - 1)
  · have hW_head_lt := head_lt_max_of_repeatList_eq hn hk hL_lyn hL_dvd hc hW_eq hpre
    refine List.isLyndon_iff_lt_suffix_append.mpr ⟨fun h0 ↦ by
      have := congrArg List.length h0; simp [W_cand] at this, fun A B hA hB hAB ↦ ?_⟩
    by_cases hA_le : A.length ≤ W_pre.length
    · have hA_eq : A = W_pre.take A.length := by
        have h1 := congrArg (List.take A.length) hAB
        rw [List.take_left, show W_cand = W_pre ++ ([c'] ++ List.replicate l z) by
          simp only [W_cand, List.append_assoc], List.take_append_of_le_length hA_le] at h1
        exact h1.symm
      set D := W_pre.drop A.length
      have hAD : A ++ D = W_pre := by rw [hA_eq, List.take_append_drop]
      have hB_eq : B = D ++ [c'] ++ List.replicate l z := List.append_cancel_left (by
        rw [← hAB]; simp only [W_cand, ← hAD, List.append_assoc])
      set R := (D ++ [c] ++ List.replicate l z) ++ A; have hR_len : R.length = n := by
        have h1 := congrArg List.length hW_eq; have h2 := congrArg List.length hAD
        simp only [W, hW_len, R, List.length_append, List.length_singleton,
          List.length_replicate] at h1 h2 ⊢; omega
      have hR_eq : R = W.rotate A.length := by
        have hW_split' : W = A ++ (D ++ [c] ++ List.replicate l z) := by
          rw [hW_eq, ← hAD]; simp only [List.append_assoc]
        conv_rhs => rw [hW_split', List.rotate_append_length_eq]
      set p := D.length; have hpm : p + 1 ≤ W_pre.length := by
        have h1 := congrArg List.length hAD; have := List.length_pos_of_ne_nil hA
        rw [List.length_append] at h1; omega
      have htake_eq : W_cand.take (p + 1) = W.take (p + 1) := by
        simp only [W_cand, hW_eq, List.append_assoc]
        rw [List.take_append_of_le_length hpm, List.take_append_of_le_length hpm]
      have htake_le : W.take (p + 1) ≤ R.take (p + 1) := take_mono_of_le_len
        (hW_len.trans hR_len.symm)
        (hR_eq.symm ▸ le_rotate_repeatList_lyndon hL_lyn hq_pos A.length) (p + 1)
      have hR_take : R.take (p + 1) = D ++ [c] := by
        rw [show R = (D ++ [c]) ++ (List.replicate l z ++ A) by simp only [R, List.append_assoc]]
        exact List.take_left' (by simp [p])
      have hBA_take : (B ++ A).take (p + 1) = D ++ [c'] := by
        rw [show B ++ A = (D ++ [c']) ++ (List.replicate l z ++ A) by
          simp only [hB_eq, List.append_assoc]]; exact List.take_left' (by simp [p])
      have hlt_take : W_cand.take (p + 1) < (B ++ A).take (p + 1) := by
        rw [htake_eq, hBA_take]; exact lt_of_le_of_lt (hR_take ▸ htake_le)
          ((List.lt_iff_lex_lt _ _).mpr
            (List.Lex.append_left _ (List.Lex.rel (Fin.lt_def.mpr (by simp [c']))) _))
      obtain ⟨j, hj, heq_j, hlt_j⟩ :=
        exists_lt_getElem_of_lt_len (by simp [W_cand, hB_eq, p]; omega) hlt_take
      simp only [List.length_take] at hj; simp only [List.getElem_take] at heq_j hlt_j
      have hWc_len : W_cand.length = n := by
        have h1 := congrArg List.length hW_eq; simpa [W_cand, W, hW_len] using h1.symm
      have hBA_len : (B ++ A).length = n := by
        rw [List.length_append, Nat.add_comm, ← List.length_append, ← hAB, hWc_len]
      exact list_lt_of_getElem_lt j (by omega) (by omega) heq_j hlt_j
    · have hB_head : B[0]'(List.length_pos_of_ne_nil hB) = z := by
        have h1 : (A ++ B)[A.length]'(by simp [List.length_pos_of_ne_nil hB]) =
            W_cand[A.length]'(by rw [hAB]; simp [List.length_pos_of_ne_nil hB]) := by
          simp_rw [← hAB]
        rw [List.getElem_append_right le_rfl] at h1; simp only [Nat.sub_self] at h1
        rw [h1]; dsimp only [W_cand]
        rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      refine list_lt_of_getElem_lt 0 (by simp [W_cand]) (by simp [List.length_pos_of_ne_nil hB])
        (fun _ ht ↦ by omega) ?_
      rw [show W_cand[0]'(by simp [W_cand]) = W_pre.head hpre by
        simp only [W_cand, List.append_assoc,
          List.getElem_append_left (List.length_pos_of_ne_nil hpre), List.head_eq_getElem],
        List.getElem_append_left (List.length_pos_of_ne_nil hB), hB_head]; exact hW_head_lt

private lemma leadingMax_replicate_append {k : ℕ} (hk : 1 ≤ k) {W_pre : List (Fin k)}
    {c : Fin k} (hc_ne : c ≠ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) (l : ℕ)
    (hhead : ∀ hne : W_pre ≠ [], W_pre.head hne ≠ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) :
    leadingMax hk (List.replicate l ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ ++ W_pre ++ [c]) = l := by
  set z : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  rw [leadingMax_def, List.append_assoc, List.takeWhile_append_of_pos (fun a ha ↦ by
    simp only [List.mem_replicate] at ha; simp [ha.2, z])]
  simp only [List.length_append, List.length_replicate]
  have h0 : ((W_pre ++ [c]).takeWhile (fun a : Fin k ↦ decide (a = z))).length = 0 := by
    rcases hpre : W_pre with _ | ⟨w₀, ws⟩; · simp [hc_ne]
    simp [show w₀ ≠ z by simpa [hpre] using hhead (by simp [hpre])]
  rw [h0]; omega

private lemma rotate_leadingMax_eq_repeatList_decomp {n k : ℕ} [NeZero k] (hn : 1 ≤ n) (hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n) (b : Fin k) (hb : b.1 + 1 < k)
    (hlast : IsLastOfCycle (complVertex (revVertex (snocDropVertex hn u b)))) :
    ∃ (L W_pre : List (Fin k)) (l : ℕ), L ∈ lyndonDividingList n k ∧
      l = leadingMax hk (snocDropVertex hn u b).val ∧ l < n ∧
      u.val.drop 1 = List.replicate l ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ ++ W_pre ∧
      repeatList L (n / L.length) =
        W_pre ++ [b] ++ List.replicate l ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
  set z : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩; set x := u.val.drop 1
  have hb_ne_z : b ≠ z := Fin.ne_of_val_ne (by dsimp [z]; omega)
  have hlen_sd : (snocDropVertex hn u b).val.length = n := (snocDropVertex hn u b).length_val
  have hwb_ne_rep : (snocDropVertex hn u b).val ≠ List.replicate n z := fun h0 ↦ hb_ne_z (by
    have h1 := congrArg List.getLast? h0
    rwa [val_snocDropVertex, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
      List.getLast?_replicate, ite_eq_right (fun hn0 ↦ by omega), Option.some.injEq] at h1)
  obtain ⟨_, L, hL_mem, hrot_L⟩ := ((isLastOfCycle_compl_rev_iff_exists_lyndon hn
    (snocDropVertex hn u b)).mp hlast).resolve_left hwb_ne_rep
  obtain ⟨hL_lyn, hL_dvd⟩ := (mem_lyndonDividingList_iff hn).mp hL_mem
  set l := leadingMax hk (snocDropVertex hn u b).val; have hl_lt_n : l < n := by
    by_contra hge; have hl_le : l ≤ n :=
      hlen_sd ▸ (List.takeWhile_prefix (fun a : Fin k ↦ decide (a = z))).length_le
    have h1 := take_takeWhile_eq_replicate z (snocDropVertex hn u b).val
    rw [show ((snocDropVertex hn u b).val.takeWhile (fun a ↦ decide (a = z))).length = n by
      change l = n; omega, List.take_of_length_le hlen_sd.le] at h1; exact hwb_ne_rep h1
  have hxb_eq_rot : x ++ [b] = (repeatList L (n / L.length)).rotate (n - l) := by
    have h1 := congrArg (fun w : List (Fin k) ↦ w.rotate (n - l)) hrot_L
    rwa [List.rotate_rotate, Nat.add_sub_cancel' hl_lt_n.le,
      show (snocDropVertex hn u b).val.rotate n = (snocDropVertex hn u b).val by
        simpa only [hlen_sd] using List.rotate_length (l := (snocDropVertex hn u b).val),
      val_snocDropVertex] at h1
  have hW_len := length_repeatList_div hL_dvd
  have hW_rot_l : (repeatList L (n / L.length)).rotate (n - l) =
      (repeatList L (n / L.length)).drop (n - l) ++
        (repeatList L (n / L.length)).take (n - l) := List.rotate_eq_drop_append_take (by omega)
  have hdrop_rep : (repeatList L (n / L.length)).drop (n - l) = List.replicate l z := by
    have h1 := congrArg (List.take l) (hxb_eq_rot.trans hW_rot_l)
    have hlen_drop : (List.drop (n - l) (repeatList L (n / L.length))).length = l := by
      rw [List.length_drop, hW_len]; omega
    rw [List.take_append_of_le_length hlen_drop.ge, List.take_of_length_le hlen_drop.le] at h1
    exact h1.symm.trans (by rw [← val_snocDropVertex]; exact take_takeWhile_eq_replicate z _)
  have htake_ne : (repeatList L (n / L.length)).take (n - l) ≠ [] := fun h0 ↦ by
    have hlen := congrArg List.length h0
    rw [List.length_take_of_le (by omega), List.length_nil] at hlen; omega
  have htake_last : ((repeatList L (n / L.length)).take (n - l)).getLast htake_ne = b := by
    have hgl := congrArg List.getLast? (by rw [hxb_eq_rot, hW_rot_l, hdrop_rep] :
      x ++ [b] = List.replicate l z ++ (repeatList L (n / L.length)).take (n - l))
    rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
      List.getLast?_append_of_ne_nil _ htake_ne, List.getLast?_eq_some_getLast htake_ne,
      Option.some.injEq] at hgl; exact hgl.symm
  set W_pre := ((repeatList L (n / L.length)).take (n - l)).dropLast
  refine ⟨L, W_pre, l, hL_mem, rfl, hl_lt_n, List.append_cancel_right (by
    rw [hxb_eq_rot, hW_rot_l, hdrop_rep, ← List.dropLast_append_getLast htake_ne, htake_last,
      List.append_assoc]), ?_⟩
  have hdl := List.dropLast_append_getLast htake_ne; rw [htake_last] at hdl
  conv_lhs => rw [← List.take_append_drop (n - l) (repeatList L (n / L.length)), hdrop_rep]
  rw [← hdl]

/-! ### Reversal Duality and Shift Rule for `prefMinNextInv` -/

private lemma isLastOfCycle_compl_rev_snocDrop_succ {n k : ℕ} [NeZero k] (hn : 1 ≤ n) (hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n) (b : Fin k) (hb : b.1 + 2 < k)
    (hlast : IsLastOfCycle (complVertex (revVertex (snocDropVertex hn u b)))) :
    IsLastOfCycle (complVertex (revVertex (snocDropVertex hn u ⟨b.1 + 1, by omega⟩))) := by
  set z : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩; set b' : Fin k := ⟨b.1 + 1, by omega⟩
  have hb_lt_z : b < z := Fin.lt_def.mpr (by change b.1 < k - 1; omega)
  have hb'_lt_z : b' < z := Fin.lt_def.mpr (by change b.1 + 1 < k - 1; omega)
  obtain ⟨L, W_pre, l, hL_mem, _, _, hx_eq, hW_eq⟩ :=
    rotate_leadingMax_eq_repeatList_decomp hn hk u b (by omega) hlast
  obtain ⟨hL_lyn, hL_dvd⟩ := (mem_lyndonDividingList_iff hn).mp hL_mem
  set W_cand := W_pre ++ [b'] ++ List.replicate l z; have hW_len := length_repeatList_div hL_dvd
  have hWcand_len : W_cand.length = n := by
    have h1 := congrArg List.length hW_eq; simpa [W_cand, hW_len] using h1.symm
  have hWcand_mem : W_cand ∈ lyndonDividingList n k := (mem_lyndonDividingList_iff hn).mpr
    ⟨isLyndon_increment_last_nonmax hn hk hL_lyn hL_dvd hb_lt_z hW_eq (fun _ ↦ hb'_lt_z),
      hWcand_len ▸ dvd_refl n⟩
  have hwb'_val : (snocDropVertex hn u b').val = List.replicate l z ++ W_pre ++ [b'] := by
    rw [val_snocDropVertex, hx_eq]
  have hl_max' : leadingMax hk (snocDropVertex hn u b').val = l := by
    rw [hwb'_val]; exact leadingMax_replicate_append hk hb'_lt_z.ne l
      (fun hne ↦ (head_lt_max_of_repeatList_eq hn hk hL_lyn hL_dvd hb_lt_z hW_eq hne).ne)
  refine (isLastOfCycle_compl_rev_iff_exists_lyndon hn (snocDropVertex hn u b')).mpr
    (Or.inr ⟨?_, W_cand, hWcand_mem, ?_⟩)
  · rw [val_snocDropVertex, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
      ne_eq, Option.some.injEq]; exact hb'_lt_z.ne
  · rw [hl_max', hwb'_val]
    have hrot := List.rotate_append_length_eq (List.replicate l z) (W_pre ++ [b'])
    simp only [List.length_replicate, ← List.append_assoc] at hrot
    rw [hrot]; change W_cand = repeatList W_cand (n / W_cand.length)
    simp [hWcand_len, Nat.div_self hn, repeatList_succ, repeatList_zero]

private lemma revPrefMinNext_compl_rev_snocDrop {n k : ℕ} [NeZero k] (hn : 1 ≤ n) (hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n) (b : Fin k) :
    let z_b : DeBruijnVertex (Fin k) n := complVertex (revVertex (snocDropVertex hn u b))
    revPrefMinNext hn hk (revVertex (snocDropVertex hn u b)) =
      if hb : 0 < b.1 then
        let z_prev := complVertex (revVertex (snocDropVertex hn u ⟨b.1 - 1, by omega⟩))
        if IsLastOfCycle z_prev then revVertex (DeBruijnVertex.mk
          (⟨b.1 - 1, by omega⟩ :: u.val.drop 1) (by simp [u.length_val]; omega))
        else if IsLastOfCycle z_b then revVertex (DeBruijnVertex.mk
          (⟨k - 1, by omega⟩ :: u.val.drop 1) (by simp [u.length_val]; omega))
        else revVertex (DeBruijnVertex.mk (b :: u.val.drop 1) (by simp [u.length_val]; omega))
      else if IsLastOfCycle z_b then revVertex (DeBruijnVertex.mk
          (⟨k - 1, by omega⟩ :: u.val.drop 1) (by simp [u.length_val]; omega))
      else revVertex (DeBruijnVertex.mk (b :: u.val.drop 1) (by simp [u.length_val]; omega)) := by
  intro z_b; rw [revPrefMinNext_def, revPrefMaxSucc_eq_cases]; dsimp only
  have hσ_eq : z_b.val[0]'(by rw [z_b.length_val]; exact hn) = complFin b := by simp [z_b]
  have hdrop_eq : z_b.val.drop 1 = (u.val.drop 1).reverse.map complFin := by simp [z_b]
  have hcond : ((z_b.val[0]'(by rw [z_b.length_val]; exact hn)).1 + 1 < k) ↔ 0 < b.1 := by
    rw [hσ_eq, val_complFin]; have hb := b.isLt; omega
  have hmk_compl : ∀ c : Fin k, complVertex (snocDropVertex hn z_b (complFin c)) =
      revVertex (DeBruijnVertex.mk (c :: u.val.drop 1) (by simp [u.length_val]; omega)) := by
    intro c; ext1; simp [z_b, List.map_map, Function.comp_def, complFin_complFin]
  have h0_compl : (⟨0, hk⟩ : Fin k) = complFin ⟨k - 1, by omega⟩ := by ext; simp [val_complFin]
  by_cases hb : 0 < b.1
  · have hσ_lt : (z_b.val[0]'(by rw [z_b.length_val]; exact hn)).1 + 1 < k := hcond.mpr hb
    rw [dite_eq_left_of_eq_true (eq_true hσ_lt), dite_eq_left_of_eq_true (eq_true hb)]
    have hz'_eq : (DeBruijnVertex.mk
        (⟨(z_b.val[0]'(by rw [z_b.length_val]; exact hn)).1 + 1, hσ_lt⟩ :: z_b.val.drop 1)
        (by simp only [List.length_cons, List.length_drop, z_b.length_val]; omega) :
        DeBruijnVertex (Fin k) n) =
        complVertex (revVertex (snocDropVertex hn u ⟨b.1 - 1, by omega⟩)) := by
      ext1; simp only [DeBruijnVertex.val_mk, hdrop_eq, val_complVertex, val_revVertex,
        val_snocDropVertex, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.cons.injEq, and_true]
      ext; simp only [hσ_eq, val_complFin]; have hb_lt := b.isLt; omega
    rw [hz'_eq]
    have hsucc_compl : (⟨(z_b.val[0]'(by rw [z_b.length_val]; exact hn)).1 + 1, hσ_lt⟩ : Fin k) =
        complFin ⟨b.1 - 1, by omega⟩ := by
      ext; simp [hσ_eq, val_complFin]; have := b.isLt; omega
    split_ifs <;> [rw [hsucc_compl]; rw [h0_compl]; rw [hσ_eq]] <;> exact hmk_compl _
  · have hσ_nlt : ¬ ((z_b.val[0]'(by rw [z_b.length_val]; exact hn)).1 + 1 < k) :=
      fun h ↦ hb (hcond.mp h)
    rw [dite_eq_right_of_eq_false (eq_false hσ_nlt), dite_eq_right_of_eq_false (eq_false hb)]
    split_ifs <;> [rw [h0_compl]; rw [hσ_eq]] <;> exact hmk_compl _

private lemma u_eq_cons_drop {n k : ℕ} (hn : 1 ≤ n) (u : DeBruijnVertex (Fin k) n) :
    DeBruijnVertex.mk ((u.val[0]'(by rw [u.length_val]; exact hn)) :: u.val.drop 1)
      (by simp [u.length_val]; omega) = u := by
  ext1; refine List.ext_getElem (by simp [u.length_val]; omega) fun i hi _ ↦ ?_
  rcases i with _ | i' <;> simp

/-- Reversal duality between `revPrefMinNext` and `prefMinNextInv`: applying `revPrefMinNext` to
`revVertex (prefMinNextInv hn hk u)` recovers `revVertex u`. -/
theorem revPrefMinNext_revVertex_prefMinNextInv {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (u : DeBruijnVertex (Fin k) n) :
    revPrefMinNext hn hk (revVertex (prefMinNextInv hn hk u)) = revVertex u := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩; rw [prefMinNextInv_def]; dsimp only
  set a : Fin k := u.val[0]'(by rw [u.length_val]; exact hn)
  have hcons_u : DeBruijnVertex.mk (a :: u.val.drop 1) (by simp [u.length_val]; omega) = u :=
    u_eq_cons_drop hn u
  by_cases ha : a.1 + 1 < k
  · rw [dite_eq_left_of_eq_true (eq_true ha)]
    by_cases hlast_a : IsLastOfCycle (complVertex (revVertex (snocDropVertex hn u a)))
    · set b : Fin k := ⟨a.1 + 1, ha⟩; have hb_pos : 0 < b.1 := by simp [b]
      have hb_sub : (⟨b.1 - 1, by omega⟩ : Fin k) = a := Fin.ext (by simp [b])
      simp only [hlast_a, ↓reduceIte, revPrefMinNext_compl_rev_snocDrop hn hk u b,
        dite_eq_left_of_eq_true (eq_true hb_pos), hb_sub, hcons_u]
    · simp only [hlast_a, ↓reduceIte, revPrefMinNext_compl_rev_snocDrop hn hk u a]
      by_cases ha_pos : 0 < a.1
      · have hnot_prev : ¬ IsLastOfCycle
            (complVertex (revVertex (snocDropVertex hn u ⟨a.1 - 1, by omega⟩))) := fun hprev ↦ by
          have hsucc := isLastOfCycle_compl_rev_snocDrop_succ hn hk u ⟨a.1 - 1, by omega⟩
            (by dsimp only; omega) hprev
          rw [show (⟨(⟨a.1 - 1, by omega⟩ : Fin k).1 + 1, by dsimp only; omega⟩ : Fin k) = a from
            Fin.ext (by dsimp only; omega)] at hsucc; exact hlast_a hsucc
        simp only [dite_eq_left_of_eq_true (eq_true ha_pos), hnot_prev, ↓reduceIte, hcons_u]
      · simp only [dite_eq_right_of_eq_false (eq_false ha_pos), hcons_u]
  · rw [dite_eq_right_of_eq_false (eq_false ha)]
    have ha_max : a.1 = k - 1 := by have := a.isLt; omega
    have ha_eq_z : a = ⟨k - 1, by omega⟩ := Fin.ext ha_max; simp only [ha_max, ↓reduceIte]
    cases hfind : (List.finRange k).find?
        (fun b ↦ decide (IsLastOfCycle (complVertex (revVertex (snocDropVertex hn u b))))) with
    | some b =>
      have hlast_b := of_decide_eq_true (List.find?_some (p := fun b ↦
        decide (IsLastOfCycle (complVertex (revVertex (snocDropVertex hn u b))))) hfind)
      rw [revPrefMinNext_compl_rev_snocDrop hn hk u b]; by_cases hb_pos : 0 < b.1
      · have hnot_prev : ¬ IsLastOfCycle
            (complVertex (revVertex (snocDropVertex hn u ⟨b.1 - 1, by omega⟩))) := fun hprev ↦ by
          rcases List.find?_eq_some_iff_getElem.mp hfind with ⟨_, i, hi, hi_eq, hbefore⟩
          have hi_b : i = b.1 := by
            have h1 := ((List.nodup_finRange k).idxOf_getElem i hi).symm
            rw [hi_eq, List.idxOf_finRange] at h1; exact h1
          have hj_lt : (List.finRange k).idxOf ⟨b.1 - 1, by omega⟩ < i := by
            rw [List.idxOf_finRange]; dsimp only; omega
          have hb_false := hbefore ((List.finRange k).idxOf ⟨b.1 - 1, by omega⟩) hj_lt
          rw [List.getElem_idxOf (lt_trans hj_lt hi), decide_eq_true hprev] at hb_false
          simp at hb_false
        simp only [dite_eq_left_of_eq_true (eq_true hb_pos), hnot_prev, hlast_b, ↓reduceIte,
          ← ha_eq_z, hcons_u]
      · simp only [dite_eq_right_of_eq_false (eq_false hb_pos), hlast_b, ↓reduceIte,
          ← ha_eq_z, hcons_u]
    | none =>
      have hnone : ∀ b : Fin k,
          ¬ IsLastOfCycle (complVertex (revVertex (snocDropVertex hn u b))) := fun b hb ↦ by
        have hfalse := List.find?_eq_none.mp hfind b (List.mem_finRange b)
        simp only [decide_eq_true_eq] at hfalse; exact hfalse hb
      rw [revPrefMinNext_compl_rev_snocDrop hn hk u a]; by_cases ha_pos : 0 < a.1
      · simp only [dite_eq_left_of_eq_true (eq_true ha_pos), hnone ⟨a.1 - 1, by omega⟩,
          hnone a, ↓reduceIte, hcons_u]
      · simp only [dite_eq_right_of_eq_false (eq_false ha_pos), hnone a, ↓reduceIte, hcons_u]

private lemma isLastOfCycle_max_zeros {n k : ℕ} [NeZero k] (hn : 1 ≤ n) (hk : 1 ≤ k) :
    IsLastOfCycle (DeBruijnVertex.mk (⟨k - 1, by omega⟩ :: List.replicate (n - 1) (0 : Fin k))
      (by rw [List.length_cons, List.length_replicate, Nat.sub_add_cancel hn])) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [show DeBruijnVertex.mk (⟨1 - 1, by omega⟩ :: List.replicate (n - 1) (0 : Fin 1))
        (by rw [List.length_cons, List.length_replicate, Nat.sub_add_cancel hn]) =
        allZeroVertex (Fin 1) n by
      ext1; rw [DeBruijnVertex.val_mk, val_allZeroVertex]
      conv_rhs => rw [show n = (n - 1) + 1 by omega, List.replicate_succ]
      rfl]
    exact isLastOfCycle_allZeroVertex _ _
  · let u0 : DeBruijnVertex (Fin k) n := DeBruijnVertex.mk
      (List.replicate (n - 1) ⟨k - 1, by omega⟩ ++ [⟨0, hk⟩]) (by simp; omega)
    have hcr : complVertex (revVertex u0) = DeBruijnVertex.mk
        (⟨k - 1, by omega⟩ :: List.replicate (n - 1) (0 : Fin k))
        (by rw [List.length_cons, List.length_replicate, Nat.sub_add_cancel hn]) := by
      ext1; simp only [u0, val_complVertex, val_revVertex, DeBruijnVertex.val_mk,
        List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.reverse_replicate, List.map_cons, List.map_replicate, List.cons.injEq]
      exact ⟨Fin.ext (by simp [val_complFin]), congrArg _ (Fin.ext (by simp [val_complFin]))⟩
    rw [← hcr, isLastOfCycle_compl_rev_iff_exists_lyndon hn]
    refine Or.inr ⟨by simp [u0]; omega, (0 : Fin k) :: List.replicate (n - 1) ⟨k - 1, by omega⟩,
      (mem_lyndonDividingList_iff hn).mpr ⟨isLyndon_cons_replicate_gt
        (Fin.lt_def.mpr (by rw [Fin.val_zero]; dsimp only; omega)) (n - 1),
        by rw [List.length_cons, List.length_replicate, Nat.sub_add_cancel hn]⟩, ?_⟩
    have hlm : leadingMax hk u0.val = n - 1 := by
      simpa [u0] using leadingMax_replicate_append hk (W_pre := [])
        (Fin.ne_of_val_ne (by rw [Fin.val_zero]; omega : (0 : Fin k).1 ≠ k - 1)) (n - 1) (by simp)
    have hrot := List.rotate_append_length_eq
      (List.replicate (n - 1) (⟨k - 1, by omega⟩ : Fin k)) [(0 : Fin k)]
    simp only [List.length_replicate] at hrot
    rw [hlm, show u0.val = List.replicate (n - 1) ⟨k - 1, by omega⟩ ++ [(0 : Fin k)] from rfl,
      hrot, show ((0 : Fin k) :: List.replicate (n - 1) ⟨k - 1, by omega⟩).length = n by
        rw [List.length_cons, List.length_replicate]; omega]
    simp [Nat.div_self hn, repeatList_succ, repeatList_zero]

/-- Shift-rule theorem for `Pmin(n, k)`: for every `u ≠ (k - 1)^n`, `prefMinNextInv hn hk u` is
the immediate successor of `u` in `prefMin n k hn hk`. -/
theorem prefMinNextInv_shift_rule (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) {u : DeBruijnVertex (Fin k) n}
    (hu : u ≠ DeBruijnVertex.mk (List.replicate n ⟨k - 1, by omega⟩) List.length_replicate) :
    listSucc (prefMin n k hn hk) u (prefMinNextInv hn hk u) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩; have hdu := revPrefMinNext_revVertex_prefMinNextInv hn hk u
  have hrev_eq : revPrefMin n k hn hk = (prefMin n k hn hk).reverse.map revVertex := rfl
  let v0 : DeBruijnVertex (Fin k) n := DeBruijnVertex.mk
    ((⟨0, hk⟩ : Fin k) :: List.replicate (n - 1) ⟨k - 1, by omega⟩)
    (by rw [List.length_cons, List.length_replicate, Nat.sub_add_cancel hn])
  let w0 : DeBruijnVertex (Fin k) n := DeBruijnVertex.mk
    (⟨k - 1, by omega⟩ :: List.replicate (n - 1) (0 : Fin k))
    (by rw [List.length_cons, List.length_replicate, Nat.sub_add_cancel hn])
  have hv_ne : revVertex (prefMinNextInv hn hk u) ≠ v0 := fun heq ↦ hu (by
    rw [heq] at hdu
    have hsucc0 : revPrefMaxSucc hn hk (complVertex v0) = allZeroVertex (Fin k) n := by
      have hcv : complVertex v0 = w0 := by
        dsimp only [v0]; rw [complVertex_cons_replicate_zero_max hn hk]; rfl
      rw [hcv, revPrefMaxSucc_eq_cases]; dsimp only
      rw [dite_eq_right_of_eq_false (eq_false (by
        simp only [w0, DeBruijnVertex.val_mk, List.getElem_cons_zero]; omega)),
        ite_eq_left (isLastOfCycle_max_zeros hn hk)]
      ext1; simp only [w0, val_snocDropVertex, DeBruijnVertex.val_mk, List.drop_succ_cons,
        List.drop_zero, val_allZeroVertex]
      conv_rhs => rw [show n = (n - 1) + 1 by omega, List.replicate_succ']
      simp
    have hcomp_all0 : complVertex (allZeroVertex (Fin k) n) =
        DeBruijnVertex.mk (List.replicate n ⟨k - 1, by omega⟩) List.length_replicate := by
      ext1; simp only [val_complVertex, val_allZeroVertex, DeBruijnVertex.val_mk,
        List.map_replicate, List.replicate_inj]
      exact ⟨trivial, Or.inr (Fin.ext (by simp [val_complFin]))⟩
    rw [revPrefMinNext_def, hsucc0, hcomp_all0] at hdu
    have hrev_u := congrArg revVertex hdu; rw [revVertex_revVertex] at hrev_u
    refine hrev_u.symm.trans ?_; ext1; simp)
  have hshift := revPrefMinNext_shift_rule n k hn hk hv_ne
  rwa [hdu, hrev_eq, listSucc_map_iff revVertex_injective, listSucc_reverse_iff] at hshift

/-! ### Theorem ``: `Pmin(n, k)` Equals the FKM Lyndon Concatenation -/

private lemma not_isLyndon_take_repeatList_gt {α : Type*} [LinearOrder α] {L : List α}
    (hL : List.IsLyndon L) {e q : ℕ} (hle_lt : L.length < e) (hq : e ≤ q * L.length) :
    ¬ List.IsLyndon ((repeatList L q).take e) := by
  intro hP_lyn; set P := (repeatList L q).take e
  have hP_len : P.length = e := List.length_take_of_le ((length_repeatList L q).symm ▸ hq)
  have hL_pos : 0 < L.length := List.length_pos_of_ne_nil hL.ne_nil
  have hP_get : ∀ (j : ℕ) (hj : j < e),
      P[j]'(hP_len ▸ hj) = L[j % L.length]'(Nat.mod_lt j hL_pos) := fun _ _ ↦ by
    rw [List.getElem_take, getElem_repeatList]
  have hlt_rot : P < P.rotate L.length := hP_lyn.lt_rotate hL_pos (hP_len ▸ hle_lt)
  have hrot_left : ∀ (j : ℕ) (hj : j < e - L.length),
      (P.rotate L.length)[j]'(by simp [hP_len]; omega) = P[j]'(hP_len ▸ by omega) := fun j hj ↦ by
    have hmod : (j + L.length) % P.length = j + L.length := hP_len ▸ Nat.mod_eq_of_lt (by omega)
    simp only [List.getElem_rotate, hmod, hP_get (j + L.length) (by omega), hP_get j (by omega),
      Nat.add_mod_right]
  set r₀ := (e - L.length) % L.length; rcases Nat.eq_zero_or_pos r₀ with hr0 | hr0_pos
  · exact hlt_rot.ne' (List.ext_getElem (by simp [hP_len]) fun j hj₁ hj₂ ↦ by
      rw [hP_len] at hj₂; by_cases hj : j < e - L.length; · exact hrot_left j hj
      have hmod : (j + L.length) % P.length = j - (e - L.length) := by
        rw [hP_len, show j + L.length = (j - (e - L.length)) + e by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [List.getElem_rotate, hmod, hP_get (j - (e - L.length)) (by omega), hP_get j hj₂]
      congr 1; conv_rhs => rw [show j = (e - L.length) + (j - (e - L.length)) by omega, Nat.add_mod]
      dsimp only [r₀] at hr0; rw [hr0, Nat.zero_add, Nat.mod_mod])
  · obtain ⟨s₀, hs₀, heq_s, hlt_s⟩ :=
      exists_lt_getElem_of_lt_len (by simp) (hL.lt_rotate hr0_pos (Nat.mod_lt _ hL_pos))
    have hrot_right : ∀ (s : ℕ) (hs : s < L.length),
        (P.rotate L.length)[(e - L.length) + s]'(by simp [hP_len]; omega) = L[s]'hs ∧
        P[(e - L.length) + s]'(hP_len ▸ by omega) =
          (L.rotate r₀)[s]'(by simpa only [List.length_rotate] using hs) := fun s hs ↦ ⟨by
      have hmod : ((e - L.length) + s + L.length) % P.length = s := by
        rw [hP_len, show (e - L.length) + s + L.length = s + e by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (lt_trans hs hle_lt)]
      simp only [List.getElem_rotate, hmod, hP_get s (lt_trans hs hle_lt), Nat.mod_eq_of_lt hs], by
      simp only [hP_get ((e - L.length) + s) (by omega), List.getElem_rotate]
      congr 1; rw [Nat.add_mod, Nat.mod_eq_of_lt hs, Nat.add_comm]⟩
    refine lt_asymm hlt_rot (list_lt_of_getElem_lt ((e - L.length) + s₀) (by simp [hP_len]; omega)
      (by rw [hP_len]; omega) (fun j hj ↦ ?_)
      ((hrot_right s₀ hs₀).1.trans_lt (hlt_s.trans_eq (hrot_right s₀ hs₀).2.symm)))
    by_cases hj_left : j < e - L.length; · exact hrot_left j hj_left
    have hs : j - (e - L.length) < s₀ := by omega
    have hpair := hrot_right (j - (e - L.length)) (lt_trans hs hs₀)
    exact (by congr 1; omega : (P.rotate L.length)[j]'(by simp [hP_len]; omega) =
        (P.rotate L.length)[(e - L.length) + (j - (e - L.length))]'(by simp [hP_len]; omega)).trans
      (hpair.1.trans ((heq_s _ hs).trans (hpair.2.symm.trans (by congr 1; omega))))

private lemma split_last_lt_of_isLyndon_ne_singleton_max {k : ℕ} (hk : 1 ≤ k) {L : List (Fin k)}
    (hL_lyn : List.IsLyndon L) (hL_ne_z : L ≠ [⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩]) :
    ∃ (L_pre : List (Fin k)) (c : Fin k) (s : ℕ), c < ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ ∧
      L = L_pre ++ [c] ++ List.replicate s ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := by
  set z : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩; have hex_lt : ∃ d ∈ L, d < z := by
    by_contra hno; push Not at hno
    have hrep : L = List.replicate L.length z := List.ext_getElem (by simp) fun m hm _ ↦ by
      rw [List.getElem_replicate]; exact le_antisymm (fin_le_max hk _) (hno _ (List.getElem_mem hm))
    have hlen1 : L.length = 1 := by
      by_contra hne1; exact hL_lyn.isPrimitive.2 1 Nat.one_pos
        (by have := List.length_pos_of_ne_nil hL_lyn.ne_nil; omega)
        (by rw [hrep, List.rotate_replicate])
    exact hL_ne_z (by rw [hrep, hlen1, List.replicate_one])
  suffices ∀ (M : List (Fin k)), (∃ d ∈ M, d < z) →
      ∃ (L_pre : List (Fin k)) (c : Fin k) (s : ℕ),
        c < z ∧ M = L_pre ++ [c] ++ List.replicate s z from this L hex_lt
  intro M; induction M using List.reverseRecOn with
  | nil => rintro ⟨_, h0, _⟩; simp at h0
  | append_singleton M' d ih =>
    intro hmem; rcases eq_or_lt_of_le (fin_le_max hk d) with rfl | hlt
    · obtain ⟨L_pre, c, s, hcz, rfl⟩ := ih (by
        rcases hmem with ⟨y, hy, hyz⟩; rcases List.mem_append.mp hy with hyM | hy1
        · exact ⟨y, hyM, hyz⟩
        · simp only [List.mem_singleton] at hy1; subst hy1; exact absurd rfl hyz.ne)
      exact ⟨L_pre, c, s + 1, hcz, by simp only [List.append_assoc, List.replicate_succ']; rfl⟩
    · exact ⟨M', d, 0, hlt, by simp⟩

private lemma lyndonDividingList_getLast_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (lyndonDividingList n k).getLast (lyndonDividingList_ne_nil hn hk) =
      [⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩] := by
  have h := getLast?_lyndonDividingList hn hk
  rwa [List.getLast?_eq_some_getLast (lyndonDividingList_ne_nil hn hk), Option.some.injEq] at h

private lemma lt_of_strict_prefix {α : Type*} [LinearOrder α] {A B : List α}
    (hpref : A <+: B) (hne : A ≠ B) : A < B := by
  obtain ⟨t, rfl⟩ := hpref; rcases t with _ | ⟨x, xs⟩; · exact absurd (List.append_nil A).symm hne
  refine (List.lt_iff_lex_lt _ _).mpr ?_; conv_lhs => rw [← List.append_nil A]
  exact List.Lex.append_left _ List.Lex.nil _

private lemma self_prefix_repeatList_div {α : Type*} [LT α] {n : ℕ} (hn : 1 ≤ n) {M : List α}
    (hM_lyn : List.IsLyndon M) (hdvd : M.length ∣ n) : M <+: repeatList M (n / M.length) := by
  obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (div_lyndon_pos hn hM_lyn hdvd).ne'
  exact ⟨repeatList M q', by rw [hq', repeatList_succ]⟩

private lemma getElem_le_of_lt_eq_take {α : Type*} [LinearOrder α] {A B : List α} {p : ℕ}
    (hlen : A.length = B.length) (hle : A ≤ B) (htake : A.take p = B.take p)
    (hpA : p < A.length) : A[p]'hpA ≤ B[p]'(hlen ▸ hpA) := by
  rcases eq_or_lt_of_le hle with rfl | hlt; · exact le_rfl
  obtain ⟨j, hj, heq_j, hlt_j⟩ := exists_lt_getElem_of_lt_len hlen hlt
  have hge : p ≤ j := by
    by_contra hlt_p; exact hlt_j.ne (getElem_eq_of_take_eq htake (by omega) hj (hlen ▸ hj))
  rcases eq_or_lt_of_le hge with rfl | hgt; · exact le_of_lt hlt_j
  exact le_of_eq (heq_j p hgt)

private lemma lyndon_succ_next_symbol {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) {i : ℕ}
    (hi1 : i + 1 < (lyndonDividingList n k).length) {M_pre : List (Fin k)} {c : Fin k} {s : ℕ}
    (hc : c < ⟨k - 1, by omega⟩) (hM_eq : (lyndonDividingList n k)[i]'(by omega) =
      M_pre ++ [c] ++ List.replicate s ⟨k - 1, by omega⟩) :
    let M := (lyndonDividingList n k)[i]'(by omega)
    let M_next := (lyndonDividingList n k)[i + 1]'hi1
    let W_pre := repeatList M (n / M.length - 1) ++ M_pre
    ∃ rest : List (Fin k), M_next = W_pre ++ ⟨c.1 + 1, by
      have : c.1 < k - 1 := hc; omega⟩ :: rest := by
  intro M M_next W_pre; set z : Fin k := ⟨k - 1, by omega⟩
  set c' : Fin k := ⟨c.1 + 1, by have : c.1 < k - 1 := hc; omega⟩
  have hi : i < (lyndonDividingList n k).length := by omega
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hM_lyn, hM_dvd⟩ : List.IsLyndon M ∧ M.length ∣ n :=
    (mem_lyndonDividingList_iff hn).mp (List.getElem_mem hi)
  obtain ⟨hMn_lyn, hMn_dvd⟩ : List.IsLyndon M_next ∧ M_next.length ∣ n :=
    (mem_lyndonDividingList_iff hn).mp (List.getElem_mem hi1)
  have hq_pos : 0 < n / M.length := div_lyndon_pos hn hM_lyn hM_dvd
  have hne_l := lyndonDividingList_ne_nil hn hk1; have hgl := lyndonDividingList_getLast_eq hn hk1
  have hpw := List.pairwise_iff_getElem.mp (lyndonDividingList_pairwise_lt n k)
  have hM_lt_z : M < [z] := by
    have hlt := hpw i ((lyndonDividingList n k).length - 1) hi (by omega) (by omega)
    rwa [← List.getLast_eq_getElem hne_l, hgl] at hlt
  have hM_lt_Mn : M < M_next := hpw i (i + 1) hi hi1 (Nat.lt_succ_self i)
  set pen : List (Fin k) := ⟨k - 2, by omega⟩ :: List.replicate (n - 1) z
  have hno_between : ∀ M' ∈ lyndonDividingList n k, ¬ (pen < M' ∧ M' < [z]) := by
    rintro M' hM' ⟨hlt1, hlt2⟩; obtain ⟨hM'_lyn, hM'_dvd⟩ := (mem_lyndonDividingList_iff hn).mp hM'
    rcases hM'_eq : M' with _ | ⟨a, t⟩; · exact hM'_lyn.ne_nil hM'_eq
    have hM'_lyn' : List.IsLyndon (a :: t) := hM'_eq ▸ hM'_lyn
    have ha_lt_z : a < z := (eq_or_lt_of_le (fin_le_max hk1 a)).resolve_left fun haz ↦ by
      obtain ⟨_, d, _, hdz, hshape⟩ :=
        split_last_lt_of_isLyndon_ne_singleton_max hk1 hM'_lyn' (hM'_eq ▸ hlt2.ne)
      rcases List.mem_cons.mp (by rw [hshape]; simp : d ∈ a :: t) with rfl | hmem_t
      · exact hdz.ne haz
      · exact not_lt_of_ge (haz ▸ hM'_lyn'.head_le_of_mem hmem_t) hdz
    have ha_eq : a = ⟨k - 2, by omega⟩ := le_antisymm
      (Fin.le_def.mpr (by have : a.1 < z.1 := ha_lt_z; dsimp [z] at *; omega))
      (not_lt.mp fun hlt ↦ lt_asymm (hM'_eq ▸ hlt1)
        ((List.lt_iff_lex_lt _ _).mpr (List.Lex.rel hlt)))
    have ht_len : t.length ≤ n - 1 := by
      have := Nat.le_of_dvd hn hM'_dvd; rw [hM'_eq, List.length_cons] at this; omega
    have hpref_or : ∀ (m : ℕ) (ys : List (Fin k)), ys.length ≤ m →
        ys <+: List.replicate m z ∨ ys < List.replicate m z := fun m ys hlen ↦ by
      induction ys generalizing m with
      | nil => exact Or.inl List.nil_prefix
      | cons b bs ih =>
        rcases m with _ | m'; · simp at hlen
        rcases eq_or_lt_of_le (fin_le_max hk1 b) with rfl | hlt
        · rcases ih m' (by simp at hlen; omega) with hpref | hlt_bs
          · exact Or.inl ((List.cons_prefix_cons (a := z) (b := z)).mpr ⟨rfl, hpref⟩)
          · exact Or.inr ((List.lt_iff_lex_lt _ _).mpr
              (List.Lex.cons ((List.lt_iff_lex_lt _ _).mp hlt_bs)))
        · exact Or.inr ((List.lt_iff_lex_lt _ _).mpr (List.Lex.rel hlt))
    rcases hpref_or (n - 1) t ht_len with hpref | hlt_t
    · exact lt_asymm (hM'_eq ▸ hlt1)
        (lt_of_strict_prefix (List.cons_prefix_cons.mpr ⟨ha_eq, hpref⟩) (hM'_eq ▸ hlt1).ne')
    · exact lt_asymm (hM'_eq ▸ hlt1) (by
        dsimp only [pen]; rw [ha_eq]
        exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.cons ((List.lt_iff_lex_lt _ _).mp hlt_t)))
  by_cases hpen : M = pen
  · have hM_len : M.length = n := by
      rw [hpen, List.length_cons, List.length_replicate, Nat.sub_add_cancel hn]
    have hMpre0 : M_pre = [] := by
      by_contra hne_p
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_of_ne_nil hne_p).ne'
      have hlen_lt : M_pre.length < M.length := by
        have h1 := congrArg List.length hM_eq; change M.length = _ at h1; simp at h1; omega
      have hcz := (show M[M_pre.length]? = some c by
        dsimp only [M]; rw [hM_eq, List.append_assoc, List.getElem?_append_right le_rfl,
          Nat.sub_self, List.cons_append, List.getElem?_cons_zero]).symm.trans
        (show M[M_pre.length]? = some z by
          rw [hpen]; dsimp only [pen]; rw [hm, List.getElem?_cons_succ, List.getElem?_replicate]
          simp [show m < n - 1 by omega])
      exact hc.ne (Option.some.inj hcz)
    have hc_eq : c = ⟨k - 2, by omega⟩ := Option.some.inj
      ((by simp [M, hM_eq, hMpre0] : M[0]? = some c).symm.trans (by simp [hpen, pen]))
    have hMn_eq_z : M_next = [z] := by
      have hMn_le : M_next ≤ [z] := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi1) with heq | hlt
        · exact le_of_eq ((by rw [List.getLast_eq_getElem]; dsimp only [M_next]; congr 1; omega :
            M_next = (lyndonDividingList n k).getLast hne_l).trans hgl)
        · exact le_of_lt (by
            rw [← hgl, List.getLast_eq_getElem]; exact hpw (i + 1) _ hi1 (by omega) (by omega))
      rcases lt_trichotomy M_next [z] with hlt | heq | hgt
      · exact absurd ⟨hpen ▸ hM_lt_Mn, hlt⟩ (hno_between M_next (List.getElem_mem hi1))
      · exact heq
      · exact absurd hgt (not_lt_of_ge hMn_le)
    exact ⟨[], by simp [W_pre, hM_len, Nat.div_self hn, hMpre0,
      show c' = z from Fin.ext (by simp [c', hc_eq, z]; omega), hMn_eq_z]⟩
  · have hM_lt : M < pen := (lt_trichotomy M pen).resolve_right (not_or.mpr ⟨hpen, fun h ↦
      hno_between M (List.getElem_mem hi) ⟨h, hM_lt_z⟩⟩)
    set W := repeatList M (n / M.length); set W_cand := W_pre ++ [c'] ++ List.replicate s z
    have hW_eq : W = W_pre ++ [c] ++ List.replicate s z := by
      conv_lhs =>
        dsimp only [W]; rw [show n / M.length = (n / M.length - 1) + 1 by omega, repeatList_succ']
        rhs; change (lyndonDividingList n k)[i]'hi; rw [hM_eq]
      simp only [W_pre, List.append_assoc]
    have hW_len : W.length = n := length_repeatList_div hM_dvd
    have hWcand_len : W_cand.length = n := by
      have h1 := congrArg List.length hW_eq; simpa [W_cand, hW_len] using h1.symm
    have hWcand_lyn : List.IsLyndon W_cand := by
      refine isLyndon_increment_last_nonmax hn hk1 hM_lyn hM_dvd hc hW_eq fun hpre ↦ ?_
      have hq1 : n / M.length = 1 := by
        by_contra hne1; have := List.length_pos_of_ne_nil hM_lyn.ne_nil
        have h1 : (repeatList M (n / M.length - 1)).length ≤ W_pre.length := by simp [W_pre]
        rw [hpre, List.length_nil, Nat.le_zero, length_repeatList] at h1
        rcases Nat.mul_eq_zero.mp h1 with h | h <;> omega
      have hs_eq : s = n - 1 := by
        have hlen := congrArg List.length hW_eq; simp [hW_len, hpre] at hlen; omega
      have hM_shape : M = c :: List.replicate (n - 1) z := by
        simpa [show M_pre = [] by simpa [W_pre, hq1] using hpre, hs_eq] using hM_eq
      have hc_lt : c < ⟨k - 2, by omega⟩ := by
        rw [hM_shape] at hM_lt; dsimp only [pen] at hM_lt
        have hlex := (List.lt_iff_lex_lt _ _).mp hM_lt
        generalize hb : (⟨k - 2, by omega⟩ : Fin k) = b at hlex; cases hlex with
        | rel hab => exact hab
        | cons htail =>
          exact absurd ((List.lt_iff_lex_lt _ _).mpr htail) (lt_irrefl (List.replicate (n - 1) z))
      exact Fin.lt_def.mpr (by change c.1 + 1 < k - 1; have : c.1 < k - 2 := hc_lt; omega)
    have hWcand_mem : W_cand ∈ lyndonDividingList n k :=
      (mem_lyndonDividingList_iff hn).mpr ⟨hWcand_lyn, hWcand_len ▸ dvd_refl n⟩
    have hM_lt_cand : M < W_cand := by
      rw [repeatList_lt_repeatList_of_isLyndon hn hM_lyn hWcand_lyn hM_dvd
        (hWcand_len ▸ dvd_refl n), show n / W_cand.length = 1 by rw [hWcand_len, Nat.div_self hn],
        repeatList_succ, repeatList_zero, List.append_nil]
      change W < W_cand; rw [hW_eq]; simp only [W_cand, List.append_assoc]
      exact (List.lt_iff_lex_lt _ _).mpr
        (List.Lex.append_left _ (List.Lex.rel (Fin.lt_def.mpr (by simp [c']))) _)
    have hMn_le_cand : M_next ≤ W_cand := by
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hWcand_mem; have hij : i < j := by
        by_contra hle; rcases eq_or_lt_of_le (Nat.le_of_not_lt hle) with rfl | hji
        · exact hM_lt_cand.ne hj_eq
        · exact lt_asymm hM_lt_cand (hj_eq ▸ hpw j i hj hi hji)
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij) with rfl | hjgt; · exact le_of_eq hj_eq
      exact le_of_lt (hj_eq ▸ hpw (i + 1) j hi1 hj hjgt)
    set W_next := repeatList M_next (n / M_next.length)
    have hWnext_len : W_next.length = n := length_repeatList_div hMn_dvd
    have hW_lt_next : W < W_next :=
      (repeatList_lt_repeatList_of_isLyndon hn hM_lyn hMn_lyn hM_dvd hMn_dvd).mp hM_lt_Mn
    have hWnext_le_cand : W_next ≤ W_cand := by
      rcases eq_or_lt_of_le hMn_le_cand with heq | hlt
      · exact le_of_eq (by simp [W_next, heq, hWcand_len, Nat.div_self hn, repeatList_succ,
          repeatList_zero])
      · have h := (repeatList_lt_repeatList_of_isLyndon hn hMn_lyn hWcand_lyn hMn_dvd
          (hWcand_len ▸ dvd_refl n)).mp hlt
        rw [show n / W_cand.length = 1 by rw [hWcand_len, Nat.div_self hn]] at h
        exact le_of_lt (by simpa [W_next, repeatList_succ, repeatList_zero] using h)
    have hW_take_pre : W.take W_pre.length = W_pre := by
      rw [hW_eq, List.append_assoc, List.take_left]
    have hWcand_take_pre : W_cand.take W_pre.length = W_pre := by
      simp only [W_cand, List.append_assoc, List.take_left]
    have hWnext_take_pre : W_next.take W_pre.length = W_pre := le_antisymm
      ((take_mono_of_le_len (hWnext_len.trans hWcand_len.symm)
        hWnext_le_cand W_pre.length).trans_eq hWcand_take_pre)
      (hW_take_pre.symm.trans_le (take_mono_of_le_len (hW_len.trans hWnext_len.symm)
        (le_of_lt hW_lt_next) W_pre.length))
    have hWpre_lt_n : W_pre.length < n := by
      have h1 := congrArg List.length hW_eq; simp [hW_len] at h1; omega
    have hWnext_at : W_next[W_pre.length]'(hWnext_len ▸ hWpre_lt_n) = c' := by
      have hle_c' : W_next[W_pre.length]'(hWnext_len ▸ hWpre_lt_n) ≤ c' :=
        (getElem_le_of_lt_eq_take (hWnext_len.trans hWcand_len.symm) hWnext_le_cand
          (hWnext_take_pre.trans hWcand_take_pre.symm) (hWnext_len ▸ hWpre_lt_n)).trans_eq
          (by simp [W_cand, List.append_assoc])
      have hW_p : W[W_pre.length]'(hW_len ▸ hWpre_lt_n) = c := by
        simp only [hW_eq, List.append_assoc, List.getElem_append_right le_rfl,
          Nat.sub_self, List.cons_append, List.getElem_cons_zero]
      have hge_c : c ≤ W_next[W_pre.length]'(hWnext_len ▸ hWpre_lt_n) := hW_p ▸
        getElem_le_of_lt_eq_take (hW_len.trans hWnext_len.symm) hW_lt_next.le
          (hW_take_pre.trans hWnext_take_pre.symm) (hW_len ▸ hWpre_lt_n)
      have hne_c : W_next[W_pre.length]'(hWnext_len ▸ hWpre_lt_n) ≠ c := fun heq_c ↦ by
        obtain ⟨j, hj, _, hlt_j⟩ := exists_lt_getElem_of_lt_len (hW_len.trans hWnext_len.symm)
          hW_lt_next
        have hge_j : W_pre.length ≤ j := by
          by_contra hlt_pre; exact hlt_j.ne (getElem_eq_of_take_eq
            (hW_take_pre.trans hWnext_take_pre.symm) (by omega) hj (hWnext_len ▸ hW_len ▸ hj))
        rcases eq_or_lt_of_le hge_j with rfl | hgt_j; · exact (hW_p ▸ hlt_j).ne' heq_c
        exact not_lt_of_ge (fin_le_max hk1 _) ((by
          simp only [hW_eq, List.getElem_append_right (by simp; omega : (W_pre ++ [c]).length ≤ j),
            List.getElem_replicate] : W[j]'hj = z) ▸ hlt_j)
      exact Fin.ext (Nat.le_antisymm (Fin.le_def.mp hle_c')
        (Fin.lt_def.mp (lt_of_le_of_ne hge_c hne_c.symm)))
    have hMn_pref_Wnext : M_next <+: W_next := self_prefix_repeatList_div hn hMn_lyn hMn_dvd
    have hlen_le : W_pre.length < M_next.length := by
      by_contra hle_len; have hMn_le_pre := Nat.le_of_not_gt hle_len
      have hMn_eq_W : M_next = W.take M_next.length := by
        obtain ⟨t, ht⟩ := hMn_pref_Wnext
        have h2 : W.take M_next.length = W_next.take M_next.length := by
          conv_lhs => rw [show M_next.length = min M_next.length W_pre.length by omega,
            ← List.take_take, hW_take_pre]
          conv_rhs => rw [show M_next.length = min M_next.length W_pre.length by omega,
            ← List.take_take, hWnext_take_pre]
        exact (by rw [← ht, List.take_left] : W_next.take M_next.length = M_next).symm.trans h2.symm
      have hM_lt_len : M.length < M_next.length := by
        by_contra hle_M; obtain ⟨t', ht'⟩ : M <+: W := self_prefix_repeatList_div hn hM_lyn hM_dvd
        exact lt_asymm hM_lt_Mn (lt_of_strict_prefix (by
          rw [hMn_eq_W, ← ht', List.take_append_of_le_length (Nat.le_of_not_gt hle_M)]
          exact List.take_prefix _ _) hM_lt_Mn.ne')
      exact not_isLyndon_take_repeatList_gt hM_lyn hM_lt_len
        (le_trans hMn_le_pre (by rw [Nat.div_mul_cancel hM_dvd]; omega)) (hMn_eq_W ▸ hMn_lyn)
    obtain ⟨t2, ht2⟩ := hMn_pref_Wnext
    obtain ⟨rest, hrest⟩ : W_pre ++ [c'] <+: M_next := by
      rw [← (by rw [List.take_add_one, List.getElem?_eq_getElem (hWnext_len ▸ hWpre_lt_n),
          Option.toList_some, hWnext_take_pre, hWnext_at] :
          W_next.take (W_pre.length + 1) = W_pre ++ [c']),
        ← ht2, List.take_append_of_le_length (by omega)]; exact List.take_prefix _ _
    exact ⟨rest, by simpa [List.append_assoc] using hrest.symm⟩

private lemma fkmCycleVertices_eq_of_infix_window {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {i : ℕ} (hi1 : i + 1 < (fkmCycleVertices n k hn hk).length) {a b : Fin k} {x : List (Fin k)}
    (hu : ((fkmCycleVertices n k hn hk)[i]'(by omega)).val = a :: x)
    (hinf : a :: x ++ [b] <:+: fkmCycleWord n k hn hk) :
    (fkmCycleVertices n k hn hk)[i + 1]'hi1 =
      snocDropVertex hn ((fkmCycleVertices n k hn hk)[i]'(by omega)) b := by
  obtain ⟨P, S, hPS⟩ := hinf; have hlen_w := length_fkmCycleWord n k hn hk
  have hx_len : x.length = n - 1 := by
    have h1 := congrArg List.length hu; simp at h1; omega
  have hp_lt : P.length + 1 < (fkmCycleVertices n k hn hk).length := by
    have h1 := congrArg List.length hPS; simp only [hlen_w, List.length_append, List.length_cons,
      hx_len] at h1; rw [length_fkmCycleVertices]; omega
  have hfp_val : ((fkmCycleVertices n k hn hk)[P.length]'(by omega)).val = a :: x := by
    rw [getElem_fkmCycleVertices, ← hPS, List.append_assoc, List.drop_left,
      show (a :: x ++ [b]) ++ S = (a :: x) ++ (b :: S) by simp [List.append_assoc],
      List.take_left' (by simp [hx_len]; omega)]
  have hpi : P.length = i := ((fkmCycleVertices_isDeBruijnSeq n k hn hk).1.getElem_inj_iff).mp
    (Subtype.ext (hfp_val.trans hu.symm))
  ext1; rw [getElem_fkmCycleVertices, val_snocDropVertex, hu, List.drop_succ_cons, List.drop_zero,
    ← hpi, ← hPS, show P.length + 1 = (P ++ [a]).length by simp,
    show P ++ (a :: x ++ [b]) ++ S = (P ++ [a]) ++ (x ++ [b] ++ S) by simp [List.append_assoc],
    List.drop_left, List.take_left' (by simp [hx_len]; omega)]

private lemma infix_flatten_two_words {α : Type*} {L : List (List α)} {j : ℕ}
    (hj1 : j + 1 < L.length) : L[j] ++ L[j + 1] <:+: L.flatten := by
  have h1 := List.drop_eq_getElem_cons (by omega : j < L.length)
  rw [List.drop_eq_getElem_cons hj1] at h1
  refine ⟨(L.take j).flatten, (L.drop (j + 2)).flatten, ?_⟩
  conv_rhs => rw [← List.take_append_drop j L, h1, List.flatten_append, List.flatten_cons,
    List.flatten_cons]
  simp only [List.append_assoc]

private lemma isLastOfCycle_compl_rev_snocDrop_of_eq_repeatList {n k : ℕ} [NeZero k]
    (hn : 1 ≤ n) (hk : 1 ≤ k) (u : DeBruijnVertex (Fin k) n)
    {L L_pre : List (Fin k)} (hL_mem : L ∈ lyndonDividingList n k)
    {a : Fin k} {s : ℕ} (ha_ne_z : a ≠ ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
    (hL_eq : L = L_pre ++ [a] ++ List.replicate s ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
    (hx_shape : u.val.drop 1 = List.replicate s ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ ++
      (repeatList L (n / L.length - 1) ++ L_pre)) :
    IsLastOfCycle (complVertex (revVertex (snocDropVertex hn u a))) := by
  set z : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  obtain ⟨hL_lyn, hL_dvd⟩ := (mem_lyndonDividingList_iff hn).mp hL_mem
  have hq_pos := div_lyndon_pos hn hL_lyn hL_dvd
  set W_pre := repeatList L (n / L.length - 1) ++ L_pre
  have hW_eq : repeatList L (n / L.length) = W_pre ++ [a] ++ List.replicate s z := by
    conv_lhs =>
      rw [show n / L.length = (n / L.length - 1) + 1 by omega, repeatList_succ']; arg 2; rw [hL_eq]
    simp [W_pre, List.append_assoc]
  have ha_lt_z : a < z := lt_of_le_of_ne (fin_le_max hk a) ha_ne_z
  have hl_s : leadingMax hk (snocDropVertex hn u a).val = s := by
    rw [val_snocDropVertex, hx_shape]; exact leadingMax_replicate_append hk ha_ne_z s
      (fun hne ↦ (head_lt_max_of_repeatList_eq hn hk hL_lyn hL_dvd ha_lt_z hW_eq hne).ne)
  have hxa_rot : ((u.val.drop 1) ++ [a]).rotate s = repeatList L (n / L.length) := by
    rw [hx_shape]; have hrot := List.rotate_append_length_eq (List.replicate s z) (W_pre ++ [a])
    simp only [List.length_replicate, ← List.append_assoc] at hrot; rw [hrot, hW_eq]
  refine (isLastOfCycle_compl_rev_iff_exists_lyndon hn (snocDropVertex hn u a)).mpr
    (Or.inr ⟨by rw [val_snocDropVertex, List.getLast?_append_of_ne_nil _ (by simp),
      List.getLast?_singleton, ne_eq, Option.some.injEq]; exact ha_ne_z,
      L, hL_mem, by rw [hl_s, val_snocDropVertex, hxa_rot]⟩)

private lemma exists_flatten_pos {α : Type*} (Ls : List (List α)) (p : ℕ)
    (hp : p < Ls.flatten.length) : ∃ (j : ℕ) (hj : j < Ls.length) (r : ℕ) (_ : r < Ls[j].length),
      p = (Ls.take j).flatten.length + r := by
  induction Ls generalizing p with
  | nil => simp at hp
  | cons L0 Lrest ih =>
    simp only [List.flatten_cons, List.length_append] at hp; by_cases hp0 : p < L0.length
    · exact ⟨0, by simp, p, hp0, by simp⟩
    · obtain ⟨j', hj', r, hr, hpos⟩ := ih (p - L0.length) (by omega)
      exact ⟨j' + 1, by simp; omega, r, hr, by
        simp only [List.take_succ_cons, List.flatten_cons, List.length_append]; omega⟩

private lemma fkmCycleVertices_step_of_lt_max {n k : ℕ} [NeZero k] (hn : 1 ≤ n) (hk : 1 ≤ k)
    {i : ℕ} (hi1 : i + 1 < (fkmCycleVertices n k hn hk).length)
    (ha : (((fkmCycleVertices n k hn hk)[i]'(by omega)).val[0]'(by
      rw [DeBruijnVertex.length_val]; exact hn)).1 + 1 < k) :
    let u := (fkmCycleVertices n k hn hk)[i]'(by omega)
    let a : Fin k := u.val[0]'(by rw [u.length_val]; exact hn)
    (fkmCycleVertices n k hn hk)[i + 1]'hi1 =
      if IsLastOfCycle (complVertex (revVertex (snocDropVertex hn u a))) then
        snocDropVertex hn u ⟨a.1 + 1, ha⟩ else snocDropVertex hn u a := by
  intro u a; let z : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩; have ha' : a.1 + 1 < k := ha
  have ha_lt_z : a < z := Fin.lt_def.mpr (by dsimp [z]; omega); have ha_ne_z : a ≠ z := ha_lt_z.ne
  have hk2 : 2 ≤ k := by omega
  set x := u.val.drop 1
  have hx_len : x.length = n - 1 := by simp [x, u.length_val]
  have hu_cons : u.val = a :: x := (congrArg Subtype.val (u_eq_cons_drop hn u)).symm
  have hne_l := lyndonDividingList_ne_nil hn hk; have hgl := lyndonDividingList_getLast_eq hn hk
  by_cases hlast_a : IsLastOfCycle (complVertex (revVertex (snocDropVertex hn u a)))
  · simp only [hlast_a, ↓reduceIte]
    obtain ⟨L, W_pre, l, hL_mem, _, _, hx_eq, hW_eq⟩ :=
      rotate_leadingMax_eq_repeatList_decomp hn hk u a ha hlast_a
    change x = List.replicate l z ++ W_pre at hx_eq
    obtain ⟨hL_lyn, hL_dvd⟩ := (mem_lyndonDividingList_iff hn).mp hL_mem
    have hW_len := length_repeatList_div hL_dvd; have hq_pos := div_lyndon_pos hn hL_lyn hL_dvd
    have hW_split : repeatList L (n / L.length) = repeatList L (n / L.length - 1) ++ L := by
      conv_lhs => rw [show n / L.length = (n / L.length - 1) + 1 by omega, repeatList_succ']
    have hWpre_len : W_pre.length = n - 1 - l := by
      have hlen := congrArg List.length hW_eq; simp [hW_len] at hlen; omega
    obtain ⟨L_pre, hL_eq⟩ : ∃ L_pre : List (Fin k), L = L_pre ++ [a] ++ List.replicate l z := by
      have hl_lt_L : l + 1 ≤ L.length := by
        by_contra hgt_L; have h1 := congrArg (fun w : List (Fin k) ↦ w.reverse.take L.length)
          (hW_split.symm.trans hW_eq)
        simp only [List.reverse_append, List.reverse_replicate, List.reverse_singleton,
          List.singleton_append] at h1
        rw [List.take_left' (by simp), List.take_append_of_le_length (by simp; omega)] at h1
        obtain ⟨t, ht⟩ : L.reverse <+: List.replicate l z := h1 ▸ List.take_prefix _ _
        have h2 := congrArg List.reverse ht
        simp only [List.reverse_append, List.reverse_reverse, List.reverse_replicate] at h2
        have hL_rep : L = List.replicate L.length z := List.eq_replicate_iff.mpr ⟨rfl,
          fun y hy ↦ (List.mem_replicate.mp (h2 ▸ List.mem_append_right _ hy)).2⟩
        have ha_mem_L : a ∈ L := by
          obtain ⟨idx, _, hidx_eq⟩ := List.getElem_of_mem (by rw [hW_eq]; simp : a ∈ repeatList L _)
          rw [← hidx_eq, getElem_repeatList]; exact List.getElem_mem _
        exact ha_ne_z (List.mem_replicate.mp (hL_rep ▸ ha_mem_L)).2
      have h1 := congrArg (fun w : List (Fin k) ↦ w.drop (n - L.length)) (hW_split.symm.trans hW_eq)
      rw [List.drop_left' (by rw [length_repeatList, Nat.mul_sub_right_distrib, Nat.one_mul,
          Nat.div_mul_cancel hL_dvd]), List.append_assoc,
        List.drop_append_of_le_length (by omega)] at h1
      exact ⟨W_pre.drop (n - L.length), by simpa only [List.append_assoc] using h1⟩
    have hWpre_eq : W_pre = repeatList L (n / L.length - 1) ++ L_pre :=
      List.append_cancel_right (List.append_cancel_right (by
        rw [← hW_eq, hW_split, hL_eq]; simp [List.append_assoc] :
        (W_pre ++ [a]) ++ List.replicate l z =
          ((repeatList L (n / L.length - 1) ++ L_pre) ++ [a]) ++ List.replicate l z))
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hL_mem
    have hj1 : j + 1 < (lyndonDividingList n k).length := by
      rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hj) with h | h; · omega
      exfalso; apply ha_ne_z
      have h1 : (lyndonDividingList n k)[j] = [z] := by rw [← hgl, List.getLast_eq_getElem]; congr 1
      rw [hj_eq, hL_eq] at h1; exact List.mem_singleton.mp (h1 ▸ (by simp))
    obtain ⟨rest, hMn_eq⟩ := lyndon_succ_next_symbol hn hk2 hj1 ha_lt_z (hj_eq.trans hL_eq)
    rw [hj_eq] at hMn_eq; refine fkmCycleVertices_eq_of_infix_window hn hk hi1 hu_cons ?_
    rw [fkmCycleWord_eq_replicate_append, fkmWord_def]; have h2 := infix_flatten_two_words hj1
    rw [hj_eq, hL_eq, hMn_eq] at h2; obtain ⟨P₀, S₀, hPS₀⟩ := h2
    refine ⟨List.replicate (n - 1) z ++ P₀ ++ L_pre, rest ++ S₀, ?_⟩
    rw [← hPS₀, hx_eq, hWpre_eq]
    simp only [z, List.append_assoc, List.cons_append, List.nil_append]
  · simp only [hlast_a, ↓reduceIte]; have hF_len := length_fkmCycleVertices n k hn hk
    obtain ⟨y, _, b₀, hu_y, hv_y⟩ :=
      (List.isChain_iff_getElem.mp (fkmCycleVertices_isDeBruijnSeq n k hn hk).2.2.1) i hi1
    have hv_eq : ((fkmCycleVertices n k hn hk)[i + 1]'hi1).val = x ++ [b₀] := by
      rw [hv_y, show y = x by simpa using (congrArg List.tail (hu_cons.symm.trans hu_y)).symm]
    have hwin_eq : ((fkmCycleWord n k hn hk).drop i).take (n + 1) = a :: x ++ [b₀] := by
      have hi_w : i < (fkmCycleWord n k hn hk).length := by rw [length_fkmCycleWord]; omega
      have hget : (fkmCycleWord n k hn hk)[i]'hi_w = a := by
        have h1 := congrArg List.head? (getElem_fkmCycleVertices n k hn hk i (by omega))
        rw [hu_cons, List.head?_cons, List.head?_take, ite_eq_right (fun hn0 ↦ by omega),
          List.head?_drop, List.getElem?_eq_getElem hi_w] at h1; exact Option.some.inj h1.symm
      rw [List.drop_eq_getElem_cons hi_w, hget, List.take_succ_cons,
        ← getElem_fkmCycleVertices n k hn hk (i + 1) hi1, hv_eq]; rfl
    have hi_ge : n - 1 ≤ i := by
      by_contra hlt_i; apply ha_ne_z
      have hget := congrArg List.head? (getElem_fkmCycleVertices n k hn hk i (by omega))
      rw [hu_cons, fkmCycleWord_eq_replicate_append, List.head?_cons, List.head?_take,
        ite_eq_right (fun hn0 ↦ by omega), List.head?_drop,
        List.getElem?_append_left (by simp; omega), List.getElem?_replicate,
        ite_eq_left (by omega : i < n - 1), Option.some.injEq] at hget; exact hget
    obtain ⟨P_fkm, S_fkm, hPS_fkm⟩ : a :: x ++ [b₀] <:+: fkmWord n k := by
      rw [← hwin_eq, show (fkmCycleWord n k hn hk).drop i = (fkmWord n k).drop (i - (n - 1)) by
        rw [fkmCycleWord_eq_replicate_append,
          show i = (List.replicate (n - 1) z).length + (i - (n - 1)) by simp; omega,
          ← List.drop_drop, List.drop_left]
        simp only [List.length_replicate, Nat.add_sub_cancel_left]]
      exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix
    have hp_lt_fkm : P_fkm.length < (lyndonDividingList n k).flatten.length := by
      have h1 := congrArg List.length hPS_fkm; rw [fkmWord_def] at h1
      simp only [List.length_append, List.length_cons] at h1; omega
    obtain ⟨j, hj, r, hr, hp_eq⟩ :=
      exists_flatten_pos (lyndonDividingList n k) P_fkm.length hp_lt_fkm
    let L := (lyndonDividingList n k)[j]'hj
    have hj_eq : (lyndonDividingList n k)[j]'hj = L := rfl; change r < L.length at hr
    obtain ⟨hL_lyn, hL_dvd⟩ : List.IsLyndon L ∧ L.length ∣ n :=
      (mem_lyndonDividingList_iff hn).mp (hj_eq ▸ List.getElem_mem hj)
    have hL_le_n : L.length ≤ n := Nat.le_of_dvd hn hL_dvd; have ha_eq_Lr : a = L[r]'hr := by
      have h1 := congrArg (fun w : List (Fin k) ↦ w[P_fkm.length]?) hPS_fkm
      simp only [fkmWord_def, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self,
        List.cons_append, List.getElem?_cons_zero] at h1
      rw [show (lyndonDividingList n k).flatten = ((lyndonDividingList n k).take j).flatten ++
          (L ++ ((lyndonDividingList n k).drop (j + 1)).flatten) by
          conv_lhs => rw [← List.take_append_drop j (lyndonDividingList n k),
            List.drop_eq_getElem_cons hj, List.flatten_append, List.flatten_cons],
        hp_eq, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
        List.getElem?_append_left hr, List.getElem?_eq_getElem hr] at h1; exact Option.some.inj h1
    have hL_ne_z : L ≠ [z] := fun hLz ↦
      ha_ne_z (List.mem_singleton.mp (hLz ▸ ha_eq_Lr ▸ List.getElem_mem hr))
    have hj1 : j + 1 < (lyndonDividingList n k).length := by
      rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hj) with h | h; · omega
      exfalso; apply hL_ne_z; dsimp only [L]; rw [← hgl, List.getLast_eq_getElem]; congr 1
    obtain ⟨L_pre, c, s, hc, hL_eq⟩ := split_last_lt_of_isLyndon_ne_singleton_max hk hL_lyn hL_ne_z
    have hL_len_eq : L.length = L_pre.length + 1 + s := by
      have h1 := congrArg List.length hL_eq; simp at h1; omega
    have hr_le_pre : r ≤ L_pre.length := by
      by_contra hgt_r; exact ha_ne_z (ha_eq_Lr.trans (by
        simp only [hL_eq, List.getElem_append_right (by simp; omega : (L_pre ++ [c]).length ≤ r),
          List.getElem_replicate, z]))
    obtain ⟨rest, hMn_eq⟩ := lyndon_succ_next_symbol hn hk2 hj1 hc (hj_eq.trans hL_eq)
    set W_pre := repeatList L (n / L.length - 1) ++ L_pre
    have hq_pos := div_lyndon_pos hn hL_lyn hL_dvd; have hW_len := length_repeatList_div hL_dvd
    have hWpre_len : W_pre.length = n - 1 - s := by
      rw [List.length_append, length_repeatList, Nat.mul_sub_right_distrib, Nat.one_mul,
        Nat.div_mul_cancel hL_dvd]; omega
    have hflat_drop : ((lyndonDividingList n k).flatten).drop P_fkm.length =
        L.drop r ++ ((lyndonDividingList n k)[j + 1]'hj1 ++
          ((lyndonDividingList n k).drop (j + 2)).flatten) := by
      rw [show (lyndonDividingList n k).flatten = ((lyndonDividingList n k).take j).flatten ++
          (L ++ ((lyndonDividingList n k)[j + 1]'hj1 ++
            ((lyndonDividingList n k).drop (j + 2)).flatten)) by
          conv_lhs => rw [← List.take_append_drop j (lyndonDividingList n k),
            List.drop_eq_getElem_cons hj, List.drop_eq_getElem_cons hj1,
            List.flatten_append, List.flatten_cons, List.flatten_cons],
        hp_eq, ← List.drop_drop, List.drop_left, List.drop_append_of_le_length hr.le]
    have hdrop_fkm : ((lyndonDividingList n k).flatten).drop P_fkm.length =
        (a :: x ++ [b₀]) ++ S_fkm := by
      rw [← fkmWord_def, ← hPS_fkm, List.append_assoc, List.drop_left]
    rcases eq_or_lt_of_le hr_le_pre with rfl | hr_lt_pre
    · exfalso; have ha_eq_c : a = c := by rw [ha_eq_Lr]; simp [hL_eq, List.append_assoc]
      have htake_n : (((lyndonDividingList n k).flatten).drop P_fkm.length).take n = a :: x := by
        rw [hdrop_fkm, List.append_assoc (a :: x), List.singleton_append,
          List.take_left' (by simp [hx_len]; omega)]
      rw [hflat_drop, show L.drop L_pre.length = a :: List.replicate s z by
        rw [ha_eq_c, hL_eq, List.append_assoc, List.drop_left]; rfl, hMn_eq,
        List.cons_append] at htake_n
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      conv_lhs at htake_n => rw [hm, List.take_succ_cons]
      have hx_shape : x = List.replicate s z ++ W_pre := by
        have h1 := (List.cons.injEq .. ▸ htake_n).2; simp only [List.append_assoc] at h1
        rw [← List.append_assoc (List.replicate s z) W_pre,
          List.take_left' (by simp [hWpre_len]; omega)] at h1; exact h1.symm
      exact hlast_a (isLastOfCycle_compl_rev_snocDrop_of_eq_repeatList hn hk u
        (hj_eq ▸ List.getElem_mem hj) ha_ne_z (ha_eq_c ▸ hL_eq) hx_shape)
    · have hpref_W : L.drop r ++ W_pre <+: L.drop r ++ ((lyndonDividingList n k)[j + 1]'hj1 ++
          ((lyndonDividingList n k).drop (j + 2)).flatten) := by
        rw [hMn_eq]; refine (List.prefix_append_right_inj _).mpr ?_
        simp only [List.append_assoc]; exact List.prefix_append _ _
      have hLW_eq : L.drop r ++ W_pre = (repeatList L (n / L.length) ++ L_pre).drop r := by
        rw [show repeatList L (n / L.length) ++ L_pre = L ++ W_pre by
          conv_lhs => rw [show n / L.length = (n / L.length - 1) + 1 by omega, repeatList_succ]
          simp [W_pre, List.append_assoc], List.drop_append_of_le_length hr.le]
      have htake_p1 := congrArg (List.take (n + 1)) (hdrop_fkm.symm.trans hflat_drop)
      rw [List.take_left' (by simp [hx_len]; omega)] at htake_p1; obtain ⟨_, ht_suf⟩ := hpref_W
      rw [← ht_suf, List.take_append_of_le_length (by
        simp only [List.length_append, List.length_drop, hWpre_len, hL_len_eq]; omega),
        hLW_eq] at htake_p1
      have hb₀_eq_a : b₀ = a := by
        have h1 := congrArg (fun w : List (Fin k) ↦ w[n]?) htake_p1
        rw [List.getElem?_append_right (by simp [hx_len]; omega),
          show n - (a :: x).length = 0 by simp [hx_len]; omega, List.getElem?_singleton,
          List.getElem?_take_of_lt (Nat.lt_succ_self n), List.getElem?_drop,
          List.getElem?_append_right (by rw [hW_len]; omega),
          show r + n - (repeatList L (n / L.length)).length = r by rw [hW_len]; omega,
          List.getElem?_eq_getElem hr_lt_pre,
          show L_pre[r]'hr_lt_pre = L[r]'hr by
            simp [hL_eq, List.append_assoc, List.getElem_append_left hr_lt_pre],
          ← ha_eq_Lr] at h1; exact Option.some.inj h1
      ext1; rw [hv_eq, hb₀_eq_a, val_snocDropVertex]

private lemma fkmCycleVertices_last (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (fkmCycleVertices n k hn hk)[k ^ n - 1]'(by
      rw [length_fkmCycleVertices]; exact Nat.sub_lt (pow_pos hk n) Nat.one_pos) =
      DeBruijnVertex.mk (List.replicate n ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
        List.length_replicate := by
  have hkn_pos : 0 < k ^ n := pow_pos hk n; have hF_len := length_fkmCycleVertices n k hn hk
  have hne : fkmCycleVertices n k hn hk ≠ [] := fun h0 ↦ by
    rw [h0, List.length_nil] at hF_len; omega
  have hgl := getLast?_fkmCycleVertices n k hn hk
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at hgl
  convert hgl using 2; omega

private lemma fkmCycleVertices_step_eq_prefMinNextInv {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    {i : ℕ} (hi1 : i + 1 < (fkmCycleVertices n k hn hk).length) :
    (fkmCycleVertices n k hn hk)[i + 1]'hi1 =
      prefMinNextInv hn hk ((fkmCycleVertices n k hn hk)[i]'(by omega)) := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩; have hF_len := length_fkmCycleVertices n k hn hk
  set F := fkmCycleVertices n k hn hk; set u := F[i]'(by omega)
  set a : Fin k := u.val[0]'(by rw [u.length_val]; exact hn); by_cases ha : a.1 + 1 < k
  · rw [prefMinNextInv_def]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true ha)]
    exact fkmCycleVertices_step_of_lt_max hn hk hi1 ha
  · set z : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    have ha_eq_z : a = z := Fin.ext (by have := a.isLt; simp [z]; omega); set x := u.val.drop 1
    have hx_len : x.length = n - 1 := by simp [x, u.length_val]
    have hDB := fkmCycleVertices_isDeBruijnSeq n k hn hk
    have hF_last := fkmCycleVertices_last n k hn hk
    have hx_ne_rep : x ≠ List.replicate (n - 1) z := fun hx_rep ↦ by
      have hu_eq_zn : u = DeBruijnVertex.mk (List.replicate n z) List.length_replicate := by
        ext1; have h2 : u.val = a :: x := congrArg Subtype.val (u_eq_cons_drop hn u).symm
        rw [h2, ha_eq_z, hx_rep, DeBruijnVertex.val_mk]
        conv_rhs => rw [show n = (n - 1) + 1 by omega, List.replicate_succ]
      have := (hDB.1.getElem_inj_iff).mp (hu_eq_zn.trans hF_last.symm); rw [hF_len] at hi1; omega
    let mkV : Fin k → DeBruijnVertex (Fin k) n :=
      fun c ↦ DeBruijnVertex.mk (c :: x) (by simp [hx_len]; omega)
    have hmkV_u : mkV z = u := Subtype.ext (by
      simp only [mkV, ← ha_eq_z]; exact congrArg Subtype.val (u_eq_cons_drop hn u))
    have hex_idx : ∀ c : Fin k, ∃ j : ℕ, ∃ hj1 : j + 1 < F.length, F[j]'(by omega) = mkV c := by
      intro c; obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (hDB.2.1 (mkV c))
      have hj_ne_last : j ≠ k ^ n - 1 := fun heq_last ↦ by
        subst heq_last; exact hx_ne_rep (by
          simpa [mkV, List.drop_replicate] using congrArg
            (fun w : DeBruijnVertex (Fin k) n ↦ w.val.drop 1) (hj_eq.symm.trans hF_last))
      exact ⟨j, by rw [hF_len] at hj ⊢; omega, hj_eq⟩
    choose idx hidx1 hidx_eq using hex_idx; have hadj_idx : ∀ c : Fin k,
        ∃ b : Fin k, F[idx c + 1]'(hidx1 c) = snocDropVertex hn (mkV c) b := fun c ↦
      exists_snocDropVertex_of_deBruijnAdj hn
        (hidx_eq c ▸ (List.isChain_iff_getElem.mp hDB.2.2.1) (idx c) (hidx1 c))
    choose φ hφ using hadj_idx; have hφ_inj : Function.Injective φ := fun c₁ c₂ hφ_eq ↦ by
      have hsnoc_eq : snocDropVertex hn (mkV c₁) (φ c₁) = snocDropVertex hn (mkV c₂) (φ c₂) := by
        ext1; simp [mkV, hφ_eq]
      have hidx_same : idx c₁ = idx c₂ := by
        have := (hDB.1.getElem_inj_iff).mp ((hφ c₁).trans (hsnoc_eq.trans (hφ c₂).symm)); omega
      simpa [mkV] using congrArg (fun w : DeBruijnVertex (Fin k) n ↦ w.val.head?)
        (by rw [← hidx_eq c₁, ← hidx_eq c₂]; congr 1 : mkV c₁ = mkV c₂)
    obtain ⟨b₀, hb₀⟩ :=
      exists_snocDropVertex_of_deBruijnAdj hn (deBruijnAdj_prefMinNextInv hn hk u)
    obtain ⟨c, hc⟩ := (Finite.injective_iff_surjective.mp hφ_inj) b₀
    have hFc_eq : F[idx c + 1]'(hidx1 c) = prefMinNextInv hn hk u := by
      rw [hφ c, hc, hb₀]; ext1; simp [mkV, x]
    by_cases hcz : c = z
    · subst hcz; have hidx_z : idx z = i := (hDB.1.getElem_inj_iff).mp ((hidx_eq z).trans hmkV_u)
      exact (by congr 1; exact congrArg (· + 1) hidx_z.symm : F[i + 1]'hi1 = F[idx z + 1]'(hidx1 z)
        ).trans hFc_eq
    · exfalso; have hidx_c_lt : idx c < k ^ n := by have := hidx1 c; rw [hF_len] at this; omega
      have hc_lt : ((F[idx c]'(by omega)).val[0]'(by
          rw [DeBruijnVertex.length_val]; exact hn)).1 + 1 < k := by
        rw [show (F[idx c]'(by omega)).val[0]'(by rw [DeBruijnVertex.length_val]; exact hn) = c by
          simp [hidx_eq c, mkV]]
        have hlt := c.isLt; have hne : c.1 ≠ k - 1 := fun h ↦ hcz (Fin.ext h); omega
      have hinv_c : F[idx c + 1]'(hidx1 c) = prefMinNextInv hn hk (mkV c) := by
        rw [prefMinNextInv_def]; dsimp only
        rw [← hidx_eq c, dite_eq_left_of_eq_true (eq_true hc_lt)]
        exact fkmCycleVertices_step_of_lt_max hn hk (hidx1 c) hc_lt
      have hdu1 := revPrefMinNext_revVertex_prefMinNextInv hn hk (mkV c)
      rw [hinv_c.symm.trans hFc_eq, revPrefMinNext_revVertex_prefMinNextInv hn hk u,
        revVertex_inj] at hdu1
      have h1 := congrArg (fun w : DeBruijnVertex (Fin k) n ↦ w.val.head?)
        (hdu1.symm.trans hmkV_u.symm)
      simp only [mkV, DeBruijnVertex.val_mk, List.head?_cons, Option.some.injEq] at h1; exact hcz h1

/-- For all `1 ≤ n` and `1 ≤ k`, the greedy prefer-min De Bruijn sequence `prefMin n k hn hk`
equals the FKM Lyndon-word concatenation vertex sequence `fkmCycleVertices n k hn hk`. -/
theorem prefMin_eq_fkmCycleVertices (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    prefMin n k hn hk = fkmCycleVertices n k hn hk := by
  have : NeZero k := ⟨Nat.ne_of_gt hk⟩; have hkn_pos : 0 < k ^ n := pow_pos hk n
  have hF_len := length_fkmCycleVertices n k hn hk
  set P := prefMin n k hn hk; set F := fkmCycleVertices n k hn hk
  have hrev_eq : revPrefMin n k hn hk = P.reverse.map revVertex := rfl
  have hP_len : P.length = k ^ n := by
    have h1 := congrArg List.length (revPrefMin_eq_compl_revPrefMax n k hn hk)
    rwa [hrev_eq, List.length_map, List.length_reverse, List.length_map,
      length_revPrefMax n k hn hk] at h1
  have hP_nodup : P.Nodup := by
    have h1 := ((revPrefMax_isDeBruijnSeq n k hn hk).map_complVertex).rev_map_revVertex.1
    rw [← revPrefMin_eq_compl_revPrefMax, hrev_eq, List.map_reverse, List.map_reverse,
      List.reverse_reverse, List.map_map, Function.comp_def] at h1
    rwa [show (fun u : DeBruijnVertex (Fin k) n ↦ revVertex (revVertex u)) = id from
      funext revVertex_revVertex, List.map_id] at h1
  have hP_head : P.head? = some (prefMinStart n k hn hk) := by
    have hrev_max_DB := revPrefMax_isDeBruijnSeq n k hn hk
    have hne_rm : revPrefMax n k hn hk ≠ [] := fun h0 ↦ by
      have := hrev_max_DB.length_eq; rw [h0, List.length_nil] at this; omega
    have hne_P : P ≠ [] := fun h0 ↦ by rw [h0, List.length_nil] at hP_len; omega
    have hrm_last : (revPrefMax n k hn hk).getLast hne_rm =
        DeBruijnVertex.mk (⟨k - 1, by omega⟩ :: List.replicate (n - 1) (⟨0, hk⟩ : Fin k))
          (by rw [List.length_cons, List.length_replicate, Nat.sub_add_cancel hn]) := by
      have hne_cj : cycleJoiningSeq n k hn hk ≠ [] := by
        rwa [cycleJoiningSeq_eq_revPrefMax n k hn hk]
      simpa [cycleJoiningSeq_eq_revPrefMax n k hn hk] using
        cycleJoiningSeq_getLast n k hn hk hne_cj
    have hrev_last : (revPrefMin n k hn hk).getLast? =
        some (DeBruijnVertex.mk ((⟨0, hk⟩ : Fin k) :: List.replicate (n - 1) ⟨k - 1, by omega⟩)
          (by rw [List.length_cons, List.length_replicate, Nat.sub_add_cancel hn])) := by
      rw [revPrefMin_eq_compl_revPrefMax, List.getLast?_map, List.getLast?_eq_some_getLast hne_rm,
        Option.map_some, hrm_last, ← complVertex_cons_replicate_zero_max hn hk,
        complVertex_complVertex]
    rw [hrev_eq, List.getLast?_map, List.getLast?_reverse, List.head?_eq_some_head hne_P,
      Option.map_some, Option.some.injEq] at hrev_last
    rw [List.head?_eq_some_head hne_P, Option.some.injEq]
    have h2 := congrArg revVertex hrev_last; rw [revVertex_revVertex] at h2
    refine h2.trans ?_; ext1
    change List.reverse ((⟨0, hk⟩ : Fin k) :: List.replicate (n - 1) (⟨k - 1, by omega⟩ : Fin k)) =
      List.replicate (n - 1) (⟨k - 1, by omega⟩ : Fin k) ++ [(⟨0, hk⟩ : Fin k)]; simp
  have hget : ∀ (m : ℕ) (hm : m < k ^ n), P[m]'(by omega) = F[m]'(by omega) := by
    intro m; induction m with
    | zero =>
      intro hm; have hne_P : P ≠ [] := fun h0 ↦ by rw [h0, List.length_nil] at hP_len; omega
      have hne_F : F ≠ [] := fun h0 ↦ by rw [h0, List.length_nil] at hF_len; omega
      have hp0 : P[0]'(by omega) = prefMinStart n k hn hk := by
        rw [← List.head_eq_getElem hne_P]
        rwa [List.head?_eq_some_head hne_P, Option.some.injEq] at hP_head
      have hf0 : F[0]'(by omega) = prefMinStart n k hn hk := by
        rw [← List.head_eq_getElem hne_F]; have h := head?_fkmCycleVertices n k hn hk
        rwa [List.head?_eq_some_head hne_F, Option.some.injEq] at h
      exact hp0.trans hf0.symm
    | succ m ih =>
      intro hm1; have hih := ih (by omega : m < k ^ n)
      have hFm_ne : F[m]'(by omega) ≠
          DeBruijnVertex.mk (List.replicate n ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩)
            List.length_replicate := fun heq ↦ by
        have := ((fkmCycleVertices_isDeBruijnSeq n k hn hk).1.getElem_inj_iff).mp
          (heq.trans (fkmCycleVertices_last n k hn hk).symm); omega
      rw [listSucc.unique_right hP_nodup ⟨m, by omega, rfl, rfl⟩
          (prefMinNextInv_shift_rule n k hn hk (hih ▸ hFm_ne)),
        hih, ← fkmCycleVertices_step_eq_prefMinNextInv hn hk (by change m + 1 < F.length; omega)]
  exact List.ext_getElem (hP_len.trans hF_len.symm) fun m hm1 hm2 ↦ hget m (by omega)

/-- Mapping each vertex of `prefMin n k hn hk` to its final symbol yields `fkmWord n k`. -/
theorem map_getLast_prefMin_eq_fkmWord (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (prefMin n k hn hk).map (fun v ↦ v.val.getLast (fun h0 ↦ by
      have := congrArg List.length h0; rw [v.length_val, List.length_nil] at this; omega)) =
      fkmWord n k := by
  rw [prefMin_eq_fkmCycleVertices n k hn hk]; exact map_getLast_fkmCycleVertices n k hn hk

/-- Dropping the `n - 1` cyclic prefix symbols from the reconstructed word of `prefMin n k hn hk`
yields `fkmWord n k`. -/
theorem prefMin_deBruijnVerticesToWord_eq_fkmWord (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (List.deBruijnVerticesToWord (prefMin n k hn hk)).drop (n - 1) = fkmWord n k := by
  rw [prefMin_eq_fkmCycleVertices n k hn hk, fkmCycleVertices_def]
  have hinv := congrArg Subtype.val ((List.deBruijnWalkEquiv (Fin k) hn (k ^ n - 1)
    ).symm_apply_apply ⟨fkmCycleWord n k hn hk, length_fkmCycleWord n k hn hk⟩)
  rw [List.deBruijnWalkEquiv_symm_apply_val, List.deBruijnWalkEquiv_apply_val] at hinv
  dsimp only at hinv
  rw [hinv, fkmCycleWord_eq_replicate_append,
    List.drop_left' (l₂ := fkmWord n k) List.length_replicate]

end Papers.arxiv_2104_02999
