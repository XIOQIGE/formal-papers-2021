module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aya Bernstine, Yehonatan Mizrahi,
   "Efficiently Enumerating Scaled Copies of Point Set Patterns", arXiv:2112.14980v1,
   https://arxiv.org/abs/2112.14980. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14980.WordRAM.SquaresProg
public import Papers.arxiv_2112_14980.WordRAM.SquaresGeom
public import Papers.arxiv_2112_14980.WordRAM.Streaming

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stage 1 Batch Execution and Stage 0 → Stage 1 Transition for Square Enumeration

This module establishes the shared label/short-column invariants, batch-output decoding lemmas,
the Stage 0 → Stage 1 transition certificate (`squaresTransition_spec`), and the full Stage 1
streaming batch induction (`stage1_run_batches`) used by `Squares.lean`.

## Main definitions

* `SqLabelsInv`: persistent compressed-label and short-column flag invariant across both stages.
* `Stage1StateInv`: Stage 1 memory invariant for horizontal long-column pair streaming.

## Main results

* `clientState_bind_alloc`, `clientResult_bind_alloc`: `Memory.alloc` bind evaluation helpers.
* `run_interval_iff_keyEq`, `run_len_eq_filter_card`: run-length to `Finset.card` bridge.
* `decode_stage0BatchOut`, `decode_stage1BatchOut`: exact 4-word chunk decoding to
  `stage0DecodedPair` / `stage1DecodedPair`.
* `stage1_run_batches`: complete Stage 1 `MemoryBatchRun` induction in `O(n √n)` operations.
* `squaresTransition_spec`: certifies `squaresTransitionProg` sets up Stage 1 with `Nodup`,
  exact pair membership, and `≤ n √n` total pairs.
-/

public section

namespace Papers.arxiv_2112_14980

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### `Memory.alloc` Helpers and Run-Length Cardinality Bridge -/

theorem validHistory_alloc_bind {w : ℕ} {α : Type} {s : Memory.State} {k : ℕ}
    {cont : ℕ → Memory.Prog α} (hfit : Fits w (s.frontier + k))
    (hk : (Memory.spec w).ValidHistory ⟨clear s.mem s.frontier k, s.frontier + k⟩
      ((Memory.spec w).clientHistory ⟨clear s.mem s.frontier k, s.frontier + k⟩
        (cont s.frontier))) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s ((Memory.alloc k).bind cont)) := by
  rw [validHistory_bind]
  refine ⟨?_, hk⟩
  change (Memory.spec w).ValidHistory s [.alloc k]
  exact ⟨hfit, trivial⟩

theorem clientState_bind_alloc {α : Type} (s : Memory.State) (k : ℕ)
    (cont : ℕ → Memory.Prog α) :
    (Memory.spec 0).clientState s ((Memory.alloc k).bind cont) =
      (Memory.spec 0).clientState ⟨clear s.mem s.frontier k, s.frontier + k⟩
        (cont s.frontier) :=
  StateTransitionSpec.clientState_bind (D := Memory.spec 0) (Memory.alloc k) cont s

theorem clientResult_bind_alloc {α : Type} (s : Memory.State) (k : ℕ)
    (cont : ℕ → Memory.Prog α) :
    (Memory.spec 0).clientResult s ((Memory.alloc k).bind cont) =
      (Memory.spec 0).clientResult ⟨clear s.mem s.frontier k, s.frontier + k⟩
        (cont s.frontier) :=
  StateTransitionSpec.clientResult_bind (D := Memory.spec 0) (Memory.alloc k) cont s

theorem memoryCost_alloc (k : ℕ) (s : Memory.State) :
    memoryCost (Memory.alloc k) s = k + 1 := by
  change Memory.charge s (.alloc k) + 0 = k + 1
  simp

theorem run_interval_iff_keyEq {keyAt : ℕ → ℕ} {m i : ℕ} (hi : i < m)
    (hmono : ∀ a < m, ∀ b < m, a < b → keyAt a ≤ keyAt b) :
    let rs := runStartFn keyAt i
    let re := runEndFn keyAt m (m - i) i
    ∀ j < m, (rs ≤ j ∧ j < re) ↔ keyAt j = keyAt i := by
  intro rs re j hj
  obtain ⟨hrs_le, hrs_eq, hrs_prev⟩ := runStartFn_spec keyAt i
  obtain ⟨hre_gt, hre_le, hre_eq, hre_next, _⟩ := runEndFn_spec keyAt m (m - i) i hi (by omega)
  constructor
  · rintro ⟨hj1, hj2⟩
    by_cases hji : j ≤ i
    · exact hrs_eq j hj1 hji
    · exact hre_eq j (by omega) hj2
  · intro heq
    constructor
    · by_contra hlt
      have hpos : 0 < rs := by omega
      have hne : keyAt (rs - 1) ≠ keyAt i := hrs_prev hpos
      have hle1 : keyAt (rs - 1) ≤ keyAt i := hmono (rs - 1) (by omega) i hi (by omega)
      have hle2 : keyAt j ≤ keyAt (rs - 1) := by
        rcases eq_or_lt_of_le (show j ≤ rs - 1 by omega) with h | h
        · rw [h]
        · exact hmono j hj (rs - 1) (by omega) h
      omega
    · by_contra hge
      have hlt_m : re < m := by omega
      have hne : keyAt re ≠ keyAt i := hre_next hlt_m
      have hle1 : keyAt i ≤ keyAt re := hmono i hi re hlt_m (by omega)
      have hle2 : keyAt re ≤ keyAt j := by
        rcases eq_or_lt_of_le (show re ≤ j by omega) with rfl | h
        · exact le_rfl
        · exact hmono re hlt_m j hj h
      omega

theorem run_len_eq_filter_card {keyAt : ℕ → ℕ} {m i : ℕ} (hi : i < m)
    (hmono : ∀ a < m, ∀ b < m, a < b → keyAt a ≤ keyAt b) :
    runEndFn keyAt m (m - i) i - runStartFn keyAt i =
      (Finset.univ.filter (fun j : Fin m ↦ keyAt j.1 = keyAt i)).card := by
  let rs := runStartFn keyAt i
  let re := runEndFn keyAt m (m - i) i
  obtain ⟨hrs_le, _, _⟩ := runStartFn_spec keyAt i
  obtain ⟨hre_gt, hre_le, _, _, _⟩ := runEndFn_spec keyAt m (m - i) i hi (by omega)
  have hiff := run_interval_iff_keyEq hi hmono
  have hcard : (Finset.Ico rs re).card =
      (Finset.univ.filter (fun j : Fin m ↦ keyAt j.1 = keyAt i)).card := by
    apply Finset.card_bij (fun x hx ↦ ⟨x, by rw [Finset.mem_Ico] at hx; omega⟩)
    · intro x hx
      rw [Finset.mem_Ico] at hx
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (hiff x (by omega)).mp hx⟩
    · intro x₁ _ x₂ _ h
      exact congrArg Fin.val h
    · intro j hj
      rw [Finset.mem_filter] at hj
      exact ⟨j.1, Finset.mem_Ico.mpr ((hiff j.1 j.2).mpr hj.2), Fin.ext rfl⟩
  rw [← hcard, Nat.card_Ico]

/-! ### Persistent Label & Short-Column Invariant -/

/-- Persistent workspace invariant on compressed labels `sqLblX..sqLblD` and `sqIsShort`. -/
structure SqLabelsInv (P : List (Fin 2 → ℤ)) (b : ℕ) (s : Memory.State) : Prop where
  fr : s.frontier = b + sqAllocSz P.length
  lbl_lt : ∀ p < P.length,
    s.mem (sqLblX b P.length + p) < P.length ∧
    s.mem (sqLblY b P.length + p) < P.length ∧
    s.mem (sqLblS b P.length + p) < P.length ∧
    s.mem (sqLblD b P.length + p) < P.length
  lbl_rel : ∀ (i : ℕ) (hi : i < P.length) (j : ℕ) (hj : j < P.length),
    (s.mem (sqLblX b P.length + i) = s.mem (sqLblX b P.length + j) ↔ P[i] 0 = P[j] 0) ∧
    (s.mem (sqLblX b P.length + i) < s.mem (sqLblX b P.length + j) ↔ P[i] 0 < P[j] 0) ∧
    (s.mem (sqLblY b P.length + i) = s.mem (sqLblY b P.length + j) ↔ P[i] 1 = P[j] 1) ∧
    (s.mem (sqLblY b P.length + i) < s.mem (sqLblY b P.length + j) ↔ P[i] 1 < P[j] 1) ∧
    (s.mem (sqLblS b P.length + i) = s.mem (sqLblS b P.length + j) ↔
      P[i] 0 + P[i] 1 = P[j] 0 + P[j] 1) ∧
    (s.mem (sqLblD b P.length + i) = s.mem (sqLblD b P.length + j) ↔
      P[i] 1 - P[i] 0 = P[j] 1 - P[j] 0)
  isShort_eq : ∀ (p : ℕ) (hp : p < P.length),
    s.mem (sqIsShort b P.length + p) = if sqIsShortCol P (P[p] 0) then 1 else 0

theorem SqLabelsInv.preserve {P : List (Fin 2 → ℤ)} {b : ℕ} {s s' : Memory.State}
    (h : SqLabelsInv P b s) (hfr : s'.frontier = s.frontier)
    (hmem : ∀ a, a < sqRunEnd b P.length → s'.mem a = s.mem a) :
    SqLabelsInv P b s' := by
  have hX : ∀ p < P.length, s'.mem (sqLblX b P.length + p) = s.mem (sqLblX b P.length + p) :=
    fun p hp ↦ hmem _ (by simp only [sqLblX_addr, sqRunEnd_addr]; omega)
  have hY : ∀ p < P.length, s'.mem (sqLblY b P.length + p) = s.mem (sqLblY b P.length + p) :=
    fun p hp ↦ hmem _ (by simp only [sqLblY_addr, sqRunEnd_addr]; omega)
  have hS : ∀ p < P.length, s'.mem (sqLblS b P.length + p) = s.mem (sqLblS b P.length + p) :=
    fun p hp ↦ hmem _ (by simp only [sqLblS_addr, sqRunEnd_addr]; omega)
  have hD : ∀ p < P.length, s'.mem (sqLblD b P.length + p) = s.mem (sqLblD b P.length + p) :=
    fun p hp ↦ hmem _ (by simp only [sqLblD_addr, sqRunEnd_addr]; omega)
  have hI : ∀ p < P.length,
      s'.mem (sqIsShort b P.length + p) = s.mem (sqIsShort b P.length + p) :=
    fun p hp ↦ hmem _ (by simp only [sqIsShort_addr, sqRunEnd_addr]; omega)
  refine ⟨hfr.trans h.fr, fun p hp ↦ ?_, fun i hi j hj ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hX p hp, hY p hp, hS p hp, hD p hp]; exact h.lbl_lt p hp
  · rw [hX i hi, hX j hj, hY i hi, hY j hj, hS i hi, hS j hj, hD i hi, hD j hj]
    exact h.lbl_rel i hi j hj
  · rw [hI p hp]; exact h.isShort_eq p hp

theorem SqLabelsInv.preserve_except_ord {P : List (Fin 2 → ℤ)} {b : ℕ}
    {s s' : Memory.State} (h : SqLabelsInv P b s) (hfr : s'.frontier = s.frontier)
    (hmem_lbl : ∀ a, a < sqOrd b P.length → s'.mem a = s.mem a)
    (hmem_is : ∀ p < P.length,
      s'.mem (sqIsShort b P.length + p) = s.mem (sqIsShort b P.length + p)) :
    SqLabelsInv P b s' := by
  have hX : ∀ p < P.length, s'.mem (sqLblX b P.length + p) = s.mem (sqLblX b P.length + p) :=
    fun p hp ↦ hmem_lbl _ (by simp only [sqLblX_addr, sqOrd_addr]; omega)
  have hY : ∀ p < P.length, s'.mem (sqLblY b P.length + p) = s.mem (sqLblY b P.length + p) :=
    fun p hp ↦ hmem_lbl _ (by simp only [sqLblY_addr, sqOrd_addr]; omega)
  have hS : ∀ p < P.length, s'.mem (sqLblS b P.length + p) = s.mem (sqLblS b P.length + p) :=
    fun p hp ↦ hmem_lbl _ (by simp only [sqLblS_addr, sqOrd_addr]; omega)
  have hD : ∀ p < P.length, s'.mem (sqLblD b P.length + p) = s.mem (sqLblD b P.length + p) :=
    fun p hp ↦ hmem_lbl _ (by simp only [sqLblD_addr, sqOrd_addr]; omega)
  refine ⟨hfr.trans h.fr, fun p hp ↦ ?_, fun i hi j hj ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hX p hp, hY p hp, hS p hp, hD p hp]; exact h.lbl_lt p hp
  · rw [hX i hi, hX j hj, hY i hi, hY j hj, hS i hi, hS j hj, hD i hi, hD j hj]
    exact h.lbl_rel i hi j hj
  · rw [hmem_is p hp]; exact h.isShort_eq p hp

/-! ### Batch Output Chunking, Decoding, and `allPairsFrom` Helpers -/

private theorem chunkList_four_flatMap {α : Type*} (l : List α) (f : α → List ℕ)
    (hdvd : ∀ x ∈ l, 4 ∣ (f x).length) :
    chunkList 4 (l.flatMap f) = l.flatMap (fun x ↦ chunkList 4 (f x)) := by
  induction l with
  | nil => simp [chunkList_nil]
  | cons a t ih =>
    rw [List.flatMap_cons, List.flatMap_cons,
      chunkList_append_of_dvd (by omega) (hdvd a (by simp)),
      ih (fun x hx ↦ hdvd x (by simp [hx]))]

private theorem chunkList_four_quad (a b c e : ℕ) :
    chunkList 4 [a, b, c, e] = [[a, b, c, e]] := by
  rw [chunkList_take_drop (by omega) (List.cons_ne_nil _ _)]
  simp [chunkList_nil]

private theorem decodePointTuple_square {P : List (Fin 2 → ℤ)}
    {a b c e : ℕ} {x y δ : ℤ}
    (ha : a < P.length) (hb : b < P.length) (hc : c < P.length) (he : e < P.length)
    (ha0 : P[a] 0 = x) (ha1 : P[a] 1 = y)
    (hb0 : P[b] 0 = x) (hb1 : P[b] 1 = y + δ)
    (hc0 : P[c] 0 = x + δ) (hc1 : P[c] 1 = y)
    (he0 : P[e] 0 = x + δ) (he1 : P[e] 1 = y + δ) :
    decodePointTuple P [a, b, c, e] = squareOfVerts x y δ := by
  rw [decodePointTuple_four P ha hb hc he, embedInt_eq_pt2, embedInt_eq_pt2, embedInt_eq_pt2,
    embedInt_eq_pt2, ha0, ha1, hb0, hb1, hc0, hc1, he0, he1]
  rfl

private theorem decodePointTuple_square_perm {P : List (Fin 2 → ℤ)}
    {a b c e : ℕ} {x y δ : ℤ}
    (ha : a < P.length) (hb : b < P.length) (hc : c < P.length) (he : e < P.length)
    (ha0 : P[a] 0 = x) (ha1 : P[a] 1 = y)
    (hb0 : P[b] 0 = x + δ) (hb1 : P[b] 1 = y)
    (hc0 : P[c] 0 = x) (hc1 : P[c] 1 = y + δ)
    (he0 : P[e] 0 = x + δ) (he1 : P[e] 1 = y + δ) :
    decodePointTuple P [a, b, c, e] = squareOfVerts x y δ := by
  rw [decodePointTuple_four P ha hb hc he, embedInt_eq_pt2, embedInt_eq_pt2, embedInt_eq_pt2,
    embedInt_eq_pt2, ha0, ha1, hb0, hb1, hc0, hc1, he0, he1]
  ext v
  simp only [squareOfVerts_eq, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem stage0BatchOut_dvd (qA qB ms md isS : ℕ → ℕ) (q : ℕ) :
    4 ∣ (stage0BatchOut qA qB ms md isS q).length := by
  rw [stage0BatchOut_eq_flatMap]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    apply Nat.dvd_add ih
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, stage0PairOut_eq,
      List.length_append]
    apply Nat.dvd_add <;> (split_ifs <;> simp)

theorem stage1BatchOut_dvd (qA qB ms md : ℕ → ℕ) (q : ℕ) :
    4 ∣ (stage1BatchOut qA qB ms md q).length := by
  rw [stage1BatchOut_eq_flatMap]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append]
    apply Nat.dvd_add ih
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, stage1PairOut_eq]
    split_ifs <;> simp

private theorem ofFn_flatMap_eq_range_flatMap {α β : Type*} {q : ℕ}
    (f : ℕ → α) (g : α → List β) :
    (List.ofFn (fun t : Fin q ↦ f t.1)).flatMap g =
      (List.range q).flatMap (fun t ↦ g (f t)) := by
  have h : List.ofFn (fun t : Fin q ↦ f t.1) = (List.range q).map f := by
    apply List.ext_getElem (by simp)
    intro i hi1 _
    simp
  rw [h, List.flatMap_map]

theorem decode_stage0BatchOut {P : List (Fin 2 → ℤ)}
    {qA qB ms md isS : ℕ → ℕ} {q : ℕ}
    (his : ∀ p (hp : p < P.length), isS p = if sqIsShortCol P (P[p] 0) then 1 else 0)
    (hpairs : ∀ t < q, ∃ (ha : qA t < P.length) (hb : qB t < P.length),
      P[qA t] 0 = P[qB t] 0 ∧ P[qA t] 1 < P[qB t] 1)
    (hrightS : ∀ t (ht : t < q),
      (ms (2 * t) = 0 → ∀ p (hp : p < P.length),
        ¬ (P[p] 1 = (P[qA t]'((hpairs t ht).1)) 1 ∧
           P[p] 0 + P[p] 1 =
             (P[qB t]'((hpairs t ht).2.1)) 0 + (P[qB t]'((hpairs t ht).2.1)) 1)) ∧
      (∀ p, ms (2 * t) = p + 1 → ∃ hp : p < P.length,
        P[p] 1 = (P[qA t]'((hpairs t ht).1)) 1 ∧
        P[p] 0 + P[p] 1 =
          (P[qB t]'((hpairs t ht).2.1)) 0 + (P[qB t]'((hpairs t ht).2.1)) 1))
    (hrightD : ∀ t (ht : t < q),
      (md (2 * t) = 0 → ∀ p (hp : p < P.length),
        ¬ (P[p] 1 = (P[qB t]'((hpairs t ht).2.1)) 1 ∧
           P[p] 1 - P[p] 0 =
             (P[qA t]'((hpairs t ht).1)) 1 - (P[qA t]'((hpairs t ht).1)) 0)) ∧
      (∀ p, md (2 * t) = p + 1 → ∃ hp : p < P.length,
        P[p] 1 = (P[qB t]'((hpairs t ht).2.1)) 1 ∧
        P[p] 1 - P[p] 0 =
          (P[qA t]'((hpairs t ht).1)) 1 - (P[qA t]'((hpairs t ht).1)) 0))
    (hleftS : ∀ t (ht : t < q),
      (ms (2 * t + 1) = 0 → ∀ p (hp : p < P.length),
        ¬ (P[p] 1 = (P[qB t]'((hpairs t ht).2.1)) 1 ∧
           P[p] 0 + P[p] 1 =
             (P[qA t]'((hpairs t ht).1)) 0 + (P[qA t]'((hpairs t ht).1)) 1)) ∧
      (∀ p, ms (2 * t + 1) = p + 1 → ∃ hp : p < P.length,
        P[p] 1 = (P[qB t]'((hpairs t ht).2.1)) 1 ∧
        P[p] 0 + P[p] 1 =
          (P[qA t]'((hpairs t ht).1)) 0 + (P[qA t]'((hpairs t ht).1)) 1))
    (hleftD : ∀ t (ht : t < q),
      (md (2 * t + 1) = 0 → ∀ p (hp : p < P.length),
        ¬ (P[p] 1 = (P[qA t]'((hpairs t ht).1)) 1 ∧
           P[p] 1 - P[p] 0 =
             (P[qB t]'((hpairs t ht).2.1)) 1 - (P[qB t]'((hpairs t ht).2.1)) 0)) ∧
      (∀ p, md (2 * t + 1) = p + 1 → ∃ hp : p < P.length,
        P[p] 1 = (P[qA t]'((hpairs t ht).1)) 1 ∧
        P[p] 1 - P[p] 0 =
          (P[qB t]'((hpairs t ht).2.1)) 1 - (P[qB t]'((hpairs t ht).2.1)) 0)) :
    (chunkList 4 (stage0BatchOut qA qB ms md isS q)).map (decodePointTuple P) =
      (List.ofFn (fun t : Fin q ↦ (qA t.1, qB t.1))).flatMap (stage0DecodedPair P) := by
  rw [stage0BatchOut_eq_flatMap,
    chunkList_four_flatMap _ _ (fun t _ ↦ by
      simp only [stage0PairOut_eq, List.length_append]
      apply Nat.dvd_add <;> (split_ifs <;> simp)),
    List.map_flatMap, ofFn_flatMap_eq_range_flatMap (f := fun t ↦ (qA t, qB t))]
  apply List.flatMap_congr
  intro t ht
  rw [List.mem_range] at ht
  obtain ⟨ha, hb, hxab, hyab⟩ := hpairs t ht
  rw [stage0PairOut_eq, stage0DecodedPair_eq_of_lt P ha hb]
  rw [chunkList_append_of_dvd (by omega) (by split_ifs <;> simp), List.map_append]
  congr 1
  · by_cases hcond : 0 < ms (2 * t) ∧ 0 < md (2 * t)
    · obtain ⟨r1, hr1_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ms (2 * t) ≠ 0)
      obtain ⟨r2, hr2_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : md (2 * t) ≠ 0)
      obtain ⟨hr1_lt, hr1_y, hr1_s⟩ := (hrightS t ht).2 r1 hr1_eq
      obtain ⟨hr2_lt, hr2_y, hr2_d⟩ := (hrightD t ht).2 r2 hr2_eq
      have hr_ex : (∃ r : Fin P.length, P[r.1] 0 = P[qA t] 0 + (P[qB t] 1 - P[qA t] 1) ∧
            P[r.1] 1 = P[qA t] 1) ∧
          (∃ r : Fin P.length, P[r.1] 0 = P[qA t] 0 + (P[qB t] 1 - P[qA t] 1) ∧
            P[r.1] 1 = P[qB t] 1) :=
        ⟨⟨⟨r1, hr1_lt⟩, by dsimp only; linarith, hr1_y⟩,
          ⟨⟨r2, hr2_lt⟩, by dsimp only; linarith, hr2_y⟩⟩
      simp only [hcond, hr_ex, and_self, ↓reduceIte]
      rw [hr1_eq, hr2_eq, Nat.succ_sub_one, Nat.succ_sub_one, chunkList_four_quad]
      simp only [List.map_cons, List.map_nil]
      congr 1
      exact decodePointTuple_square ha hb hr1_lt hr2_lt rfl rfl hxab.symm (by linarith)
        (by linarith) hr1_y (by linarith) (by linarith)
    · have hnot : ¬ ((∃ r : Fin P.length, P[r.1] 0 = P[qA t] 0 + (P[qB t] 1 - P[qA t] 1) ∧
            P[r.1] 1 = P[qA t] 1) ∧
          (∃ r : Fin P.length, P[r.1] 0 = P[qA t] 0 + (P[qB t] 1 - P[qA t] 1) ∧
            P[r.1] 1 = P[qB t] 1)) := by
        rintro ⟨⟨r1, hr1x, hr1y⟩, ⟨r2, hr2x, hr2y⟩⟩
        by_cases hms0 : ms (2 * t) = 0
        · exact (hrightS t ht).1 hms0 r1.1 r1.2 ⟨hr1y, by omega⟩
        · exact (hrightD t ht).1 (by omega) r2.1 r2.2 ⟨hr2y, by omega⟩
      simp [hcond, hnot, chunkList_nil]
  · by_cases hcond : 0 < md (2 * t + 1) ∧ 0 < ms (2 * t + 1) ∧ isS (md (2 * t + 1) - 1) = 0
    · obtain ⟨l1, hl1_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : md (2 * t + 1) ≠ 0)
      obtain ⟨l2, hl2_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ms (2 * t + 1) ≠ 0)
      obtain ⟨hl1_lt, hl1_y, hl1_d⟩ := (hleftD t ht).2 l1 hl1_eq
      obtain ⟨hl2_lt, hl2_y, hl2_s⟩ := (hleftS t ht).2 l2 hl2_eq
      have hl1_ns : ¬ sqIsShortCol P (P[l1] 0) := by
        have his1 := his l1 hl1_lt
        have h0 : isS l1 = 0 := by simpa [hl1_eq] using hcond.2.2
        rw [h0] at his1
        intro hsh; simp [hsh] at his1
      have hl_ex : (∃ l : Fin P.length, P[l.1] 0 = P[qA t] 0 - (P[qB t] 1 - P[qA t] 1) ∧
            P[l.1] 1 = P[qA t] 1 ∧ ¬ sqIsShortCol P (P[l.1] 0)) ∧
          (∃ l : Fin P.length, P[l.1] 0 = P[qA t] 0 - (P[qB t] 1 - P[qA t] 1) ∧
            P[l.1] 1 = P[qB t] 1) :=
        ⟨⟨⟨l1, hl1_lt⟩, by dsimp only; linarith, hl1_y, hl1_ns⟩,
          ⟨⟨l2, hl2_lt⟩, by dsimp only; linarith, hl2_y⟩⟩
      simp only [hcond, hl_ex, and_self, ↓reduceIte]
      rw [hl1_eq, hl2_eq, Nat.succ_sub_one, Nat.succ_sub_one, chunkList_four_quad]
      simp only [List.map_cons, List.map_nil]
      congr 1
      exact decodePointTuple_square hl1_lt hl2_lt ha hb (by linarith) hl1_y (by linarith)
        (by linarith) (by linarith) rfl (by linarith) (by linarith)
    · have hnot : ¬ ((∃ l : Fin P.length, P[l.1] 0 = P[qA t] 0 - (P[qB t] 1 - P[qA t] 1) ∧
            P[l.1] 1 = P[qA t] 1 ∧ ¬ sqIsShortCol P (P[l.1] 0)) ∧
          (∃ l : Fin P.length, P[l.1] 0 = P[qA t] 0 - (P[qB t] 1 - P[qA t] 1) ∧
            P[l.1] 1 = P[qB t] 1)) := by
        rintro ⟨⟨l1, hl1x, hl1y, hl1ns⟩, ⟨l2, hl2x, hl2y⟩⟩
        by_cases hmd0 : md (2 * t + 1) = 0
        · exact (hleftD t ht).1 hmd0 l1.1 l1.2 ⟨hl1y, by omega⟩
        · by_cases hms0 : ms (2 * t + 1) = 0
          · exact (hleftS t ht).1 hms0 l2.1 l2.2 ⟨hl2y, by omega⟩
          · obtain ⟨l1', hl1'_eq⟩ := Nat.exists_eq_succ_of_ne_zero hmd0
            obtain ⟨hl1'_lt, hl1'_y, hl1'_d⟩ := (hleftD t ht).2 l1' hl1'_eq
            have hxe : P[l1'] 0 = P[l1.1] 0 := by omega
            have hns' : ¬ sqIsShortCol P (P[l1'] 0) := hxe.symm ▸ hl1ns
            have his' : isS (md (2 * t + 1) - 1) = 0 := by
              rw [hl1'_eq, Nat.succ_sub_one, his l1' hl1'_lt]; simp [hns']
            exact hcond ⟨by omega, by omega, his'⟩
      simp [hcond, hnot, chunkList_nil]

theorem decode_stage1BatchOut {P : List (Fin 2 → ℤ)}
    {qA qB ms md : ℕ → ℕ} {q : ℕ}
    (hpairs : ∀ t < q, ∃ (ha : qA t < P.length) (hb : qB t < P.length),
      P[qA t] 1 = P[qB t] 1 ∧ P[qA t] 0 < P[qB t] 0)
    (hupS : ∀ t (ht : t < q),
      (ms (2 * t) = 0 → ∀ p (hp : p < P.length),
        ¬ (P[p] 0 = (P[qA t]'((hpairs t ht).1)) 0 ∧
           P[p] 0 + P[p] 1 =
             (P[qB t]'((hpairs t ht).2.1)) 0 + (P[qB t]'((hpairs t ht).2.1)) 1)) ∧
      (∀ p, ms (2 * t) = p + 1 → ∃ hp : p < P.length,
        P[p] 0 = (P[qA t]'((hpairs t ht).1)) 0 ∧
        P[p] 0 + P[p] 1 =
          (P[qB t]'((hpairs t ht).2.1)) 0 + (P[qB t]'((hpairs t ht).2.1)) 1))
    (hupD : ∀ t (ht : t < q),
      (md (2 * t) = 0 → ∀ p (hp : p < P.length),
        ¬ (P[p] 0 = (P[qB t]'((hpairs t ht).2.1)) 0 ∧
           P[p] 1 - P[p] 0 =
             (P[qA t]'((hpairs t ht).1)) 1 - (P[qA t]'((hpairs t ht).1)) 0)) ∧
      (∀ p, md (2 * t) = p + 1 → ∃ hp : p < P.length,
        P[p] 0 = (P[qB t]'((hpairs t ht).2.1)) 0 ∧
        P[p] 1 - P[p] 0 =
          (P[qA t]'((hpairs t ht).1)) 1 - (P[qA t]'((hpairs t ht).1)) 0)) :
    (chunkList 4 (stage1BatchOut qA qB ms md q)).map (decodePointTuple P) =
      (List.ofFn (fun t : Fin q ↦ (qA t.1, qB t.1))).flatMap (stage1DecodedPair P) := by
  rw [stage1BatchOut_eq_flatMap,
    chunkList_four_flatMap _ _ (fun t _ ↦ by simp only [stage1PairOut_eq]; split_ifs <;> simp),
    List.map_flatMap, ofFn_flatMap_eq_range_flatMap (f := fun t ↦ (qA t, qB t))]
  apply List.flatMap_congr
  intro t ht
  rw [List.mem_range] at ht
  obtain ⟨ha, hb, hyab, hxab⟩ := hpairs t ht
  rw [stage1PairOut_eq, stage1DecodedPair_eq_of_lt P ha hb]
  by_cases hcond : 0 < ms (2 * t) ∧ 0 < md (2 * t)
  · obtain ⟨tl, htl_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ms (2 * t) ≠ 0)
    obtain ⟨tr, htr_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : md (2 * t) ≠ 0)
    obtain ⟨htl_lt, htl_x, htl_s⟩ := (hupS t ht).2 tl htl_eq
    obtain ⟨htr_lt, htr_x, htr_d⟩ := (hupD t ht).2 tr htr_eq
    have hup_ex : (∃ u : Fin P.length, P[u.1] 0 = P[qA t] 0 ∧
          P[u.1] 1 = P[qA t] 1 + (P[qB t] 0 - P[qA t] 0)) ∧
        (∃ u : Fin P.length, P[u.1] 0 = P[qB t] 0 ∧
          P[u.1] 1 = P[qA t] 1 + (P[qB t] 0 - P[qA t] 0)) :=
      ⟨⟨⟨tl, htl_lt⟩, htl_x, by dsimp only; linarith⟩,
        ⟨⟨tr, htr_lt⟩, htr_x, by dsimp only; linarith⟩⟩
    simp only [hcond, hup_ex, and_self, ↓reduceIte]
    rw [htl_eq, htr_eq, Nat.succ_sub_one, Nat.succ_sub_one, chunkList_four_quad]
    simp only [List.map_cons, List.map_nil]
    congr 1
    exact decodePointTuple_square_perm ha hb htl_lt htr_lt rfl rfl (by linarith) hyab.symm
      htl_x (by linarith) (by linarith) (by linarith)
  · have hnot : ¬ ((∃ u : Fin P.length, P[u.1] 0 = P[qA t] 0 ∧
          P[u.1] 1 = P[qA t] 1 + (P[qB t] 0 - P[qA t] 0)) ∧
        (∃ u : Fin P.length, P[u.1] 0 = P[qB t] 0 ∧
          P[u.1] 1 = P[qA t] 1 + (P[qB t] 0 - P[qA t] 0))) := by
      rintro ⟨⟨tl, htlx, htly⟩, ⟨tr, htrx, htry⟩⟩
      by_cases hms0 : ms (2 * t) = 0
      · exact (hupS t ht).1 hms0 tl.1 tl.2 ⟨htlx, by omega⟩
      · exact (hupD t ht).1 (by omega) tr.1 tr.2 ⟨htrx, by omega⟩
    simp [hcond, hnot, chunkList_nil]

private theorem pairsFromRow_congr {ord₁ ord₂ re₁ re₂ : ℕ → ℕ} {m i j : ℕ}
    (hi : i < m) (hre : re₁ i ≤ m)
    (hord : ∀ t < m, ord₁ t = ord₂ t) (hre_eq : ∀ t < m, re₁ t = re₂ t) :
    pairsFromRow ord₁ re₁ i j = pairsFromRow ord₂ re₂ i j := by
  rw [pairsFromRow_eq_map, pairsFromRow_eq_map, hre_eq i hi]
  apply List.map_congr_left
  intro t ht
  rw [List.mem_range] at ht
  have h1 : re₁ i = re₂ i := hre_eq i hi
  exact Prod.ext (hord i hi) (hord (j + t) (by omega))

theorem allPairsFrom_congr {ord₁ ord₂ re₁ re₂ : ℕ → ℕ} {m idxI idxJ : ℕ}
    (hre : ∀ t < m, re₁ t ≤ m)
    (hord : ∀ t < m, ord₁ t = ord₂ t) (hre_eq : ∀ t < m, re₁ t = re₂ t) :
    allPairsFrom ord₁ re₁ m idxI idxJ = allPairsFrom ord₂ re₂ m idxI idxJ := by
  rw [allPairsFrom_eq_ite, allPairsFrom_eq_ite]
  split_ifs with hi
  · congr 1
    · exact pairsFromRow_congr hi (hre idxI hi) hord hre_eq
    · apply List.flatMap_congr
      intro d hd
      rw [List.mem_range] at hd
      exact pairsFromRow_congr (by omega) (hre (idxI + 1 + d) (by omega)) hord hre_eq
  · rfl

theorem allPairsFrom_mem_of_tail {ord re : ℕ → ℕ} {m idxI idxJ : ℕ}
    (hij : idxI + 1 ≤ idxJ) {ab : ℕ × ℕ}
    (h : ab ∈ allPairsFrom ord re m idxI idxJ) :
    ab ∈ allPairsFrom ord re m 0 1 := by
  rw [allPairsFrom_eq_ite] at h
  split_ifs at h with hlt_m
  · have h0m : 0 < m := by omega
    rw [allPairsFrom_eq_ite]; simp only [h0m, ↓reduceIte, List.mem_append]
    rcases List.mem_append.mp h with hrow | htail
    · simp only [pairsFromRow_eq_map, List.mem_map, List.mem_range] at hrow
      rcases hrow with ⟨d, hd, heq⟩
      by_cases hi0 : idxI = 0
      · left; subst hi0
        simp only [pairsFromRow_eq_map, List.mem_map, List.mem_range]
        exact ⟨idxJ + d - 1, by omega, by
          have : 1 + (idxJ + d - 1) = idxJ + d := by omega
          rw [this]; exact heq⟩
      · right; simp only [List.mem_flatMap, List.mem_range]
        refine ⟨idxI - 1, by omega, ?_⟩
        simp only [pairsFromRow_eq_map, List.mem_map, List.mem_range]
        have h1 : 0 + 1 + (idxI - 1) = idxI := by omega
        have h2 : 0 + 2 + (idxI - 1) = idxI + 1 := by omega
        rw [h1, h2]
        exact ⟨idxJ + d - (idxI + 1), by omega, by
          have : idxI + 1 + (idxJ + d - (idxI + 1)) = idxJ + d := by omega
          rw [this]; exact heq⟩
    · simp only [List.mem_flatMap, List.mem_range] at htail
      rcases htail with ⟨d, hd, hrow⟩
      right; simp only [List.mem_flatMap, List.mem_range]
      refine ⟨idxI + d, by omega, ?_⟩
      have h1 : 0 + 1 + (idxI + d) = idxI + 1 + d := by omega
      have h2 : 0 + 2 + (idxI + d) = idxI + 2 + d := by omega
      rw [h1, h2]; exact hrow
  · simp at h

/-! ### Stage 1 Step Certificate and Batch-Loop Induction -/

/-- Stage 1 memory invariant for horizontal pairs of long-column points. -/
structure Stage1StateInv (P : List (Fin 2 → ℤ)) (b m : ℕ) (s : Memory.State) : Prop where
  lbl : SqLabelsInv P b s
  m_le : m ≤ P.length
  metaM : s.mem (sqMetaM b P.length) = m
  ord_lt : ∀ i < m, s.mem (sqOrd b P.length + i) < P.length
  re_b : ∀ i < m, i + 1 ≤ s.mem (sqRunEnd b P.length + i) ∧ s.mem (sqRunEnd b P.length + i) ≤ m
  pair_ok : ∀ ab ∈ allPairsFrom (fun i ↦ s.mem (sqOrd b P.length + i))
      (fun i ↦ s.mem (sqRunEnd b P.length + i)) m 0 1,
    ∃ (ha : ab.1 < P.length) (hb : ab.2 < P.length),
      P[ab.1] 1 = P[ab.2] 1 ∧ P[ab.1] 0 < P[ab.2] 0

private theorem stage1_step_spec {w : ℕ} {P : List (Fin 2 → ℤ)} {b m idxI idxJ : ℕ}
    {s : Memory.State} (hn : 0 < P.length) (hfit : Fits w (b + sqAllocSz P.length + 40))
    (hi : idxI ≤ m) (hij : idxI + 1 ≤ idxJ) (hwf : Memory.WellFormed w s)
    (hinv : Stage1StateInv P b m s) :
    let n := P.length
    let c : SquaresCursor := ⟨0, sqOutBuf b n, b, n, 1, idxI, idxJ⟩
    let c' := (Memory.spec 0).clientResult s (squaresStepProg c)
    let s' := (Memory.spec 0).clientState s (squaresStepProg c)
    let gpArgs : GenPairsArgs := ⟨sqOrd b n, sqRunEnd b n, sqQA b n, sqQB b n, m, n, idxI, idxJ⟩
    let gen := (Memory.spec 0).clientResult s (genPairsProg gpArgs)
    let nextI := gen.1
    let nextJ := gen.2.1
    let q := gen.2.2
    SquaresStepSafe w c s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (squaresStepProg c)) ∧
    c' = (if nextI < m then ⟨0, sqOutBuf b n, b, n, 1, nextI, nextJ⟩
          else ⟨1, sqOutBuf b n, b, n, 1, nextI, nextJ⟩) ∧
    s'.frontier = b + sqAllocSz n ∧
    Memory.WellFormed w s' ∧
    Stage1StateInv P b m s' ∧
    (∀ i < m, s'.mem (sqOrd b n + i) = s.mem (sqOrd b n + i) ∧
      s'.mem (sqRunEnd b n + i) = s.mem (sqRunEnd b n + i)) ∧
    nextI ≤ m ∧ nextI + 1 ≤ nextJ ∧ (nextI = m ∨ q = n) ∧
    (∃ head : List (ℕ × ℕ), head.length = q ∧
      allPairsFrom (fun i ↦ s.mem (sqOrd b n + i)) (fun i ↦ s.mem (sqRunEnd b n + i))
        m idxI idxJ =
      head ++ allPairsFrom (fun i ↦ s.mem (sqOrd b n + i)) (fun i ↦ s.mem (sqRunEnd b n + i))
        m nextI nextJ ∧
      4 ∣ (outputList s'.mem (sqOutBuf b n)).length ∧
      (chunkList 4 (outputList s'.mem (sqOutBuf b n))).map (decodePointTuple P) =
        head.flatMap (stage1DecodedPair P)) ∧
    memoryCost (squaresStepProg c) s ≤ 255 * n + 15 := by
  dsimp only
  set n := P.length
  have hch := sqStep_lookup_phases b n m idxI idxJ
    (sqLblX b n) (sqLblS b n) (sqLblX b n) (sqLblD b n)
    hn hinv.m_le hi hij (by rw [hinv.lbl.fr]) (hfit.of_le (by simp only [sqAllocSz_size]; omega))
    ⟨by simp only [sqLblX_addr, sqOrd_addr]; omega, by simp only [sqLblX_addr]; omega,
     by simp only [sqLblS_addr, sqOrd_addr]; omega, by simp only [sqLblS_addr]; omega,
     by simp only [sqLblX_addr, sqOrd_addr]; omega, by simp only [sqLblX_addr]; omega,
     by simp only [sqLblD_addr, sqOrd_addr]; omega, by simp only [sqLblD_addr]; omega⟩
    (fun p hp ↦ ⟨(hinv.lbl.lbl_lt p hp).1, (hinv.lbl.lbl_lt p hp).2.2.1,
      (hinv.lbl.lbl_lt p hp).1, (hinv.lbl.lbl_lt p hp).2.2.2⟩)
    hinv.ord_lt hinv.re_b hwf
  let gpArgs : GenPairsArgs := ⟨sqOrd b n, sqRunEnd b n, sqQA b n, sqQB b n, m, n, idxI, idxJ⟩
  obtain ⟨hv_gp, hm_gp, hni_le, hnj_ge, hq_le, hdone_or, hpairs_eq, _⟩ :=
    genPairsProg_spec (w := w) gpArgs hch.1 hwf
  dsimp only [gpArgs] at hm_gp hni_le hnj_ge hq_le hdone_or hpairs_eq
  let gen := (Memory.spec 0).clientResult s (genPairsProg gpArgs)
  let nextI := gen.1
  let nextJ := gen.2.1
  let q := gen.2.2
  have hq_le' : q ≤ n := hq_le
  let s1 := (Memory.spec 0).clientState s (genPairsProg gpArgs)
  let bd1Args : BuildDualArgs :=
    ⟨sqLblX b n, sqLblS b n, sqQA b n, sqQB b n, sqKey0 b n, sqKey1 b n, n, q⟩
  obtain ⟨hv_bd1, hm_bd1, hbd1_base, hbd1_q, _⟩ :=
    buildDualQueriesProg_spec (w := w) bd1Args hch.2.1 (wellFormed_clientState _ hwf hv_gp)
  dsimp only [bd1Args] at hm_bd1 hbd1_base hbd1_q
  let s2 := (Memory.spec 0).clientState s1 (buildDualQueriesProg bd1Args)
  let lu1Args : Lookup2Args :=
    ⟨sqKey0 b n, sqKey1 b n, sqArr b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n,
     sqMatchS b n, n, 2 * q⟩
  obtain ⟨hv_lu1, _, hs3_frame, hlu1_res, _⟩ := lookup2Prog_spec (w := w) lu1Args hch.2.2.1
    (wellFormed_clientState _ (wellFormed_clientState _ hwf hv_gp) hv_bd1)
    (hfit.of_le (by simp only [lu1Args, sqAllocSz_size]; omega))
    (hfit.of_le (by simp only [lu1Args, sqKey0_addr, sqAllocSz_size]; omega))
    (hfit.of_le (by simp only [lu1Args, sqKey1_addr, sqAllocSz_size]; omega))
  dsimp only [lu1Args] at hs3_frame hlu1_res
  let s3 := (Memory.spec 0).clientState s2 (lookup2Prog lu1Args)
  let bd2Args : BuildDualArgs :=
    ⟨sqLblX b n, sqLblD b n, sqQB b n, sqQA b n, sqKey0 b n, sqKey1 b n, n, q⟩
  obtain ⟨hv_bd2, hm_bd2, hbd2_base, hbd2_q, _⟩ :=
    buildDualQueriesProg_spec (w := w) bd2Args hch.2.2.2.1
      (wellFormed_clientState _
        (wellFormed_clientState _ (wellFormed_clientState _ hwf hv_gp) hv_bd1) hv_lu1)
  dsimp only [bd2Args] at hm_bd2 hbd2_base hbd2_q
  let s4 := (Memory.spec 0).clientState s3 (buildDualQueriesProg bd2Args)
  let lu2Args : Lookup2Args :=
    ⟨sqKey0 b n, sqKey1 b n, sqArr b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n,
     sqMatchD b n, n, 2 * q⟩
  obtain ⟨hv_lu2, _, _, hlu2_res, _⟩ := lookup2Prog_spec (w := w) lu2Args hch.2.2.2.2.1
    (wellFormed_clientState _
      (wellFormed_clientState _
        (wellFormed_clientState _ (wellFormed_clientState _ hwf hv_gp) hv_bd1) hv_lu1) hv_bd2)
    (hfit.of_le (by simp only [lu2Args, sqAllocSz_size]; omega))
    (hfit.of_le (by simp only [lu2Args, sqKey0_addr, sqAllocSz_size]; omega))
    (hfit.of_le (by simp only [lu2Args, sqKey1_addr, sqAllocSz_size]; omega))
  dsimp only [lu2Args] at hlu2_res
  let s5 := (Memory.spec 0).clientState s4 (lookup2Prog lu2Args)
  let e1Args : EmitStage1Args :=
    ⟨sqQA b n, sqQB b n, sqMatchS b n, sqMatchD b n, sqOutBuf b n, q⟩
  obtain ⟨hv_e1, hm_e1, hout_e1, hc_e1⟩ := emitStage1Prog_spec (w := w) e1Args
    hch.2.2.2.2.2.2.1 hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (hfit.of_le (by simp only [e1Args, sqAllocSz_size]; omega))
  dsimp only [e1Args] at hm_e1 hout_e1 hc_e1
  let s6 := (Memory.spec 0).clientState s5 (emitStage1Prog e1Args)
  have hs5_pre := hch.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs5_qab := hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs5_ms := hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hs3_pre : ∀ a, a < sqKey0 b n → s3.mem a = s1.mem a := fun a ha' ↦ by
    rw [hs3_frame a (by simp only [sqKey0_addr, sqArr_addr] at ha' ⊢; omega)
      (by simp only [sqKey0_addr, sqTmp_addr] at ha' ⊢; omega)
      (by simp only [sqKey0_addr, sqCnt_addr] at ha' ⊢; omega)
      (by simp only [sqKey0_addr, sqKeyPtrs_addr] at ha' ⊢; omega)
      (by simp only [sqKey0_addr, sqMatchS_addr] at ha' ⊢; omega),
      hm_bd1.2 a (by simp only [sqKey0_addr] at ha' ⊢; omega)
        (by simp only [sqKey0_addr, sqKey1_addr] at ha' ⊢; omega)]
  have hpairs_ok : ∀ t < q, ∃ (ha : s5.mem (sqQA b n + t) < n) (hb : s5.mem (sqQB b n + t) < n),
      P[s5.mem (sqQA b n + t)] 1 = P[s5.mem (sqQB b n + t)] 1 ∧
      P[s5.mem (sqQA b n + t)] 0 < P[s5.mem (sqQB b n + t)] 0 := by
    intro t ht
    rw [(hs5_qab t ht).1, (hs5_qab t ht).2]
    have hmem_rem : (s1.mem (sqQA b n + t), s1.mem (sqQB b n + t)) ∈
        allPairsFrom (fun i ↦ s.mem (sqOrd b n + i)) (fun i ↦ s.mem (sqRunEnd b n + i))
          m idxI idxJ := by
      rw [hpairs_eq, List.mem_append]; left
      rw [List.mem_ofFn]; exact ⟨⟨t, ht⟩, rfl⟩
    exact hinv.pair_ok _ (allPairsFrom_mem_of_tail hij hmem_rem)
  have hbatch_dec : (chunkList 4 (outputList s6.mem (sqOutBuf b n))).map (decodePointTuple P) =
      (List.ofFn (fun t : Fin q ↦ (s1.mem (sqQA b n + t.1), s1.mem (sqQB b n + t.1)))).flatMap
        (stage1DecodedPair P) := by
    rw [hout_e1]
    have hfn_eq : List.ofFn (fun t : Fin q ↦ (s5.mem (sqQA b n + t.1), s5.mem (sqQB b n + t.1))) =
        List.ofFn (fun t : Fin q ↦ (s1.mem (sqQA b n + t.1), s1.mem (sqQB b n + t.1))) := by
      apply List.ext_getElem (by simp) (fun i hi1 _ ↦ ?_)
      simp only [List.getElem_ofFn]
      have hiq : i < q := by simpa using hi1
      exact Prod.ext (hs5_qab i hiq).1 (hs5_qab i hiq).2
    rw [← hfn_eq]
    apply decode_stage1BatchOut hpairs_ok
    · intro t ht
      have htn : t < n := by omega
      have hqa_eq : s5.mem (sqQA b n + t) = s1.mem (sqQA b n + t) := (hs5_qab t ht).1
      have hqb_eq : s5.mem (sqQB b n + t) = s1.mem (sqQB b n + t) := (hs5_qab t ht).2
      have ha : s5.mem (sqQA b n + t) < n := (hpairs_ok t ht).1
      have hb : s5.mem (sqQB b n + t) < n := (hpairs_ok t ht).2.1
      have hq0 : s2.mem (sqKey0 b n + (n + 2 * t)) = s1.mem (sqLblX b n + s1.mem (sqQA b n + t)) :=
        (hbd1_q t ht).1
      have hq1 : s2.mem (sqKey1 b n + (n + 2 * t)) = s1.mem (sqLblS b n + s1.mem (sqQB b n + t)) :=
        (hbd1_q t ht).2.1
      rw [← hqa_eq] at hq0
      rw [← hqb_eq] at hq1
      have hs1X : ∀ u < n, s1.mem (sqLblX b n + u) = s.mem (sqLblX b n + u) := fun u hu ↦
        hm_gp.2 _ (by simp only [sqLblX_addr, sqQA_addr]; omega)
          (by simp only [sqLblX_addr, sqQB_addr]; omega)
      have hs1S : ∀ u < n, s1.mem (sqLblS b n + u) = s.mem (sqLblS b n + u) := fun u hu ↦
        hm_gp.2 _ (by simp only [sqLblS_addr, sqQA_addr]; omega)
          (by simp only [sqLblS_addr, sqQB_addr]; omega)
      have h2t : 2 * t < 2 * q := by omega
      have hlu := hlu1_res (2 * t) h2t
      have hms_eq : s5.mem (sqMatchS b n + 2 * t) = s3.mem (sqMatchS b n + 2 * t) :=
        hs5_ms (2 * t) h2t
      rw [← hms_eq] at hlu
      refine ⟨fun h0 p hp ↦ ?_, fun p hp1 ↦ ?_⟩
      · intro ⟨hx, hs⟩
        apply hlu.1 h0 p hp
        have hb0 : s2.mem (sqKey0 b n + p) = s1.mem (sqLblX b n + p) := (hbd1_base p hp).1
        have hb1 : s2.mem (sqKey1 b n + p) = s1.mem (sqLblS b n + p) := (hbd1_base p hp).2
        change s2.mem (sqKey0 b n + (n + 2 * t)) = s2.mem (sqKey0 b n + p) ∧
          s2.mem (sqKey1 b n + (n + 2 * t)) = s2.mem (sqKey1 b n + p)
        rw [hq0, hq1, hb0, hb1, hs1X _ ha, hs1X _ hp, hs1S _ hb, hs1S _ hp]
        exact ⟨(hinv.lbl.lbl_rel _ ha p hp).1.mpr hx.symm,
          (hinv.lbl.lbl_rel _ hb p hp).2.2.2.2.1.mpr hs.symm⟩
      · obtain ⟨hp, h0, h1⟩ := hlu.2 p hp1
        have hb0 : s2.mem (sqKey0 b n + p) = s1.mem (sqLblX b n + p) := (hbd1_base p hp).1
        have hb1 : s2.mem (sqKey1 b n + p) = s1.mem (sqLblS b n + p) := (hbd1_base p hp).2
        change s2.mem (sqKey0 b n + (n + 2 * t)) = s2.mem (sqKey0 b n + p) at h0
        change s2.mem (sqKey1 b n + (n + 2 * t)) = s2.mem (sqKey1 b n + p) at h1
        rw [hq0, hb0, hs1X _ ha, hs1X _ hp] at h0
        rw [hq1, hb1, hs1S _ hb, hs1S _ hp] at h1
        exact ⟨hp, ((hinv.lbl.lbl_rel _ ha p hp).1.mp h0).symm,
          ((hinv.lbl.lbl_rel _ hb p hp).2.2.2.2.1.mp h1).symm⟩
    · intro t ht
      have htn : t < n := by omega
      have hqa_eq : s5.mem (sqQA b n + t) = s1.mem (sqQA b n + t) := (hs5_qab t ht).1
      have hqb_eq : s5.mem (sqQB b n + t) = s1.mem (sqQB b n + t) := (hs5_qab t ht).2
      have h3qb : s3.mem (sqQB b n + t) = s1.mem (sqQB b n + t) :=
        hs3_pre _ (by simp only [sqQB_addr, sqKey0_addr]; omega)
      have h3qa : s3.mem (sqQA b n + t) = s1.mem (sqQA b n + t) :=
        hs3_pre _ (by simp only [sqQA_addr, sqKey0_addr]; omega)
      have ha : s5.mem (sqQA b n + t) < n := (hpairs_ok t ht).1
      have hb : s5.mem (sqQB b n + t) < n := (hpairs_ok t ht).2.1
      have hq0 : s4.mem (sqKey0 b n + (n + 2 * t)) = s3.mem (sqLblX b n + s3.mem (sqQB b n + t)) :=
        (hbd2_q t ht).1
      have hq1 : s4.mem (sqKey1 b n + (n + 2 * t)) = s3.mem (sqLblD b n + s3.mem (sqQA b n + t)) :=
        (hbd2_q t ht).2.1
      rw [h3qb, ← hqb_eq] at hq0
      rw [h3qa, ← hqa_eq] at hq1
      have hs3X : ∀ u < n, s3.mem (sqLblX b n + u) = s.mem (sqLblX b n + u) := fun u hu ↦ by
        rw [hs3_pre _ (by simp only [sqLblX_addr, sqKey0_addr]; omega)]
        exact hm_gp.2 _ (by simp only [sqLblX_addr, sqQA_addr]; omega)
          (by simp only [sqLblX_addr, sqQB_addr]; omega)
      have hs3D : ∀ u < n, s3.mem (sqLblD b n + u) = s.mem (sqLblD b n + u) := fun u hu ↦ by
        rw [hs3_pre _ (by simp only [sqLblD_addr, sqKey0_addr]; omega)]
        exact hm_gp.2 _ (by simp only [sqLblD_addr, sqQA_addr]; omega)
          (by simp only [sqLblD_addr, sqQB_addr]; omega)
      have hlu := hlu2_res (2 * t) (by omega)
      refine ⟨fun h0 p hp ↦ ?_, fun p hp1 ↦ ?_⟩
      · intro ⟨hx, hd⟩
        apply hlu.1 h0 p hp
        have hb0 : s4.mem (sqKey0 b n + p) = s3.mem (sqLblX b n + p) := (hbd2_base p hp).1
        have hb1 : s4.mem (sqKey1 b n + p) = s3.mem (sqLblD b n + p) := (hbd2_base p hp).2
        change s4.mem (sqKey0 b n + (n + 2 * t)) = s4.mem (sqKey0 b n + p) ∧
          s4.mem (sqKey1 b n + (n + 2 * t)) = s4.mem (sqKey1 b n + p)
        rw [hq0, hq1, hb0, hb1, hs3X _ hb, hs3X _ hp, hs3D _ ha, hs3D _ hp]
        exact ⟨(hinv.lbl.lbl_rel _ hb p hp).1.mpr hx.symm,
          (hinv.lbl.lbl_rel _ ha p hp).2.2.2.2.2.mpr hd.symm⟩
      · obtain ⟨hp, h0, h1⟩ := hlu.2 p hp1
        have hb0 : s4.mem (sqKey0 b n + p) = s3.mem (sqLblX b n + p) := (hbd2_base p hp).1
        have hb1 : s4.mem (sqKey1 b n + p) = s3.mem (sqLblD b n + p) := (hbd2_base p hp).2
        change s4.mem (sqKey0 b n + (n + 2 * t)) = s4.mem (sqKey0 b n + p) at h0
        change s4.mem (sqKey1 b n + (n + 2 * t)) = s4.mem (sqKey1 b n + p) at h1
        rw [hq0, hb0, hs3X _ hb, hs3X _ hp] at h0
        rw [hq1, hb1, hs3D _ ha, hs3D _ hp] at h1
        exact ⟨hp, ((hinv.lbl.lbl_rel _ hb p hp).1.mp h0).symm,
          ((hinv.lbl.lbl_rel _ ha p hp).2.2.2.2.2.mp h1).symm⟩
  let c : SquaresCursor := ⟨0, sqOutBuf b n, b, n, 1, idxI, idxJ⟩
  have hst_c : (Memory.spec 0).clientState s (squaresStepProg c) = s6 := by
    rw [squaresStepProg_stage1 (by dsimp only [c]; exact one_ne_zero), squaresStepStage1Prog_eq]
    dsimp only [c]
    rw [clientState_bind_read, hinv.metaM, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind]
    split_ifs <;> rfl
  have hres_c : (Memory.spec 0).clientResult s (squaresStepProg c) =
      if nextI < m then ⟨0, sqOutBuf b n, b, n, 1, nextI, nextJ⟩
      else ⟨1, sqOutBuf b n, b, n, 1, nextI, nextJ⟩ := by
    rw [squaresStepProg_stage1 (by dsimp only [c]; exact one_ne_zero), squaresStepStage1Prog_eq]
    dsimp only [c]
    rw [clientResult_bind_read, hinv.metaM, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_bind]
    split_ifs <;> rfl
  have hfr_s6 : s6.frontier = b + sqAllocSz n := by
    rw [hm_e1.1, hch.2.2.2.2.2.2.2.2.2.2.2.1, hinv.lbl.fr]
  have hs6_pre : ∀ a, a < sqQA b n → s6.mem a = s.mem a := fun a ha ↦ by
    rw [hm_e1.2 a (by simp only [sqQA_addr, sqOutBuf_addr] at ha ⊢; omega), hs5_pre a ha]
  have hs6_meta : s6.mem (sqMetaM b n) = m := by
    rw [hm_e1.2 _ (by simp only [sqMetaM_addr, sqOutBuf_addr]; omega),
      hch.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (by simp only [sqMetaM_addr, sqOutBuf_addr]; omega)
        (by simp only [sqMetaM_addr, sqKeyPtrs_addr]; omega)
        (by simp only [sqMetaM_addr, sqKeyPtrs_addr]; omega), hinv.metaM]
  have hs6_ord : ∀ i < m, s6.mem (sqOrd b n + i) = s.mem (sqOrd b n + i) := fun i hi' ↦
    hs6_pre _ (by simp only [sqOrd_addr, sqQA_addr]; have := hinv.m_le; omega)
  have hs6_re : ∀ i < m, s6.mem (sqRunEnd b n + i) = s.mem (sqRunEnd b n + i) := fun i hi' ↦
    hs6_pre _ (by simp only [sqRunEnd_addr, sqQA_addr]; have := hinv.m_le; omega)
  have hs6_all0 : allPairsFrom (fun i ↦ s6.mem (sqOrd b n + i))
      (fun i ↦ s6.mem (sqRunEnd b n + i)) m 0 1 =
      allPairsFrom (fun i ↦ s.mem (sqOrd b n + i)) (fun i ↦ s.mem (sqRunEnd b n + i)) m 0 1 :=
    allPairsFrom_congr (fun t ht ↦ by rw [hs6_re t ht]; exact (hinv.re_b t ht).2) hs6_ord hs6_re
  have hinv' : Stage1StateInv P b m s6 :=
    ⟨hinv.lbl.preserve (by rw [hfr_s6, hinv.lbl.fr])
      (fun a ha ↦ hs6_pre a (by simp only [sqRunEnd_addr, sqQA_addr] at ha ⊢; omega)),
     hinv.m_le, hs6_meta,
     fun i hi' ↦ by rw [hs6_ord i hi']; exact hinv.ord_lt i hi',
     fun i hi' ↦ by rw [hs6_re i hi']; exact hinv.re_b i hi',
     fun ab hab ↦ hinv.pair_ok ab (hs6_all0 ▸ hab)⟩
  refine ⟨?_, ?_, hres_c, by rw [hst_c]; exact hfr_s6,
    by rw [hst_c]; exact wellFormed_clientState _ hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hv_e1,
    by rw [hst_c]; exact hinv',
    fun i hi' ↦ by rw [hst_c]; exact ⟨hs6_ord i hi', hs6_re i hi'⟩,
    hni_le, hnj_ge, hdone_or,
    ⟨List.ofFn (fun t : Fin q ↦ (s1.mem (sqQA b n + t.1), s1.mem (sqQB b n + t.1))),
      List.length_ofFn, by simpa only [s1] using hpairs_eq,
      by rw [hst_c, hout_e1]; exact stage1BatchOut_dvd _ _ _ _ _,
      by rw [hst_c]; exact hbatch_dec⟩, ?_⟩
  · refine ⟨hn, by rw [hinv.lbl.fr], hfit, hinv.lbl.lbl_lt, ?_⟩
    have hm_eq : s.mem (sqMetaM b n) = m := hinv.metaM
    simp only [one_ne_zero, ↓reduceIte, hm_eq]
    exact ⟨hinv.m_le, hi, hij, hinv.ord_lt, hinv.re_b⟩
  · rw [squaresStepProg_stage1 (by dsimp only [c]; exact one_ne_zero), squaresStepStage1Prog_eq]
    dsimp only [c]
    refine validHistory_read_bind
      (by rw [hinv.lbl.fr]; simp only [sqMetaM_addr, sqAllocSz_size]; omega) ?_
    rw [hinv.metaM]
    refine validHistory_bind_step hv_gp ?_
    rw [clientState_width, clientResult_width]
    refine validHistory_bind_step hv_bd1 ?_
    rw [clientState_width]
    refine validHistory_bind_step hv_lu1 ?_
    rw [clientState_width]
    refine validHistory_bind_step hv_bd2 ?_
    rw [clientState_width]
    refine validHistory_bind_step hv_lu2 ?_
    rw [clientState_width]
    refine validHistory_bind_step hv_e1 ?_
    split_ifs <;> exact validHistory_pure w _ _
  · rw [squaresStepProg_stage1 (by dsimp only [c]; exact one_ne_zero), squaresStepStage1Prog_eq]
    dsimp only [c]
    rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read, hinv.metaM,
      memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
      memoryCost_bind']
    have hif0 : memoryCost (if nextI < m
        then pure (⟨0, sqOutBuf b n, b, n, 1, nextI, nextJ⟩ : SquaresCursor)
        else pure (⟨1, sqOutBuf b n, b, n, 1, nextI, nextJ⟩ : SquaresCursor)) s6 = 0 := by
      split_ifs <;> rfl
    have hlu_c : memoryCost (genPairsProg gpArgs) s + memoryCost (buildDualQueriesProg bd1Args) s1 +
        memoryCost (lookup2Prog lu1Args) s2 + memoryCost (buildDualQueriesProg bd2Args) s3 +
        memoryCost (lookup2Prog lu2Args) s4 ≤ 240 * n + 12 :=
      hch.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hce1 : memoryCost (emitStage1Prog e1Args) s5 ≤ 8 * q + 1 := hc_e1
    change 1 + (memoryCost (genPairsProg gpArgs) s +
      (memoryCost (buildDualQueriesProg bd1Args) s1 +
       (memoryCost (lookup2Prog lu1Args) s2 +
        (memoryCost (buildDualQueriesProg bd2Args) s3 +
         (memoryCost (lookup2Prog lu2Args) s4 +
          (memoryCost (emitStage1Prog e1Args) s5 + _)))))) ≤ 255 * n + 15
    rw [hif0]
    omega

/-- Complete Stage 1 `MemoryBatchRun` induction over at most `k + 1` batches of size `≤ n`. -/
theorem stage1_run_batches {w : ℕ} {P : List (Fin 2 → ℤ)} {b m : ℕ}
    (hn : 0 < P.length) (hfit : Fits w (b + sqAllocSz P.length + 40)) :
    ∀ k idxI idxJ (s : Memory.State),
      idxI ≤ m → idxI + 1 ≤ idxJ →
      Memory.WellFormed w s →
      Stage1StateInv P b m s →
      (allPairsFrom (fun i ↦ s.mem (sqOrd b P.length + i))
        (fun i ↦ s.mem (sqRunEnd b P.length + i)) m idxI idxJ).length ≤ k * P.length →
      ∃ batches cost,
        MemoryBatchRun squaresStepProg SquaresCursor.done SquaresCursor.outBuf SquaresStepSafe
          (fun _ _ ↦ 0) w ⟨0, sqOutBuf b P.length, b, P.length, 1, idxI, idxJ⟩ s
          batches cost (b + sqAllocSz P.length) ∧
        cost ≤ (k + 1) * (255 * P.length + 20) ∧
        decodeEnumeratedSets 4 P batches =
          (allPairsFrom (fun i ↦ s.mem (sqOrd b P.length + i))
            (fun i ↦ s.mem (sqRunEnd b P.length + i)) m idxI idxJ).flatMap
              (stage1DecodedPair P) := by
  intro k
  induction k with
  | zero =>
    intro idxI idxJ s hi hij hwf hinv hlen
    set n := P.length
    let c : SquaresCursor := ⟨0, sqOutBuf b n, b, n, 1, idxI, idxJ⟩
    obtain ⟨hsafe, hval, hres_c, hfr_c, _, _, _, _, _, hdone_or,
      ⟨head, hhead_len, hpairs_eq, hdvd, hdec⟩, hcost_c⟩ :=
      stage1_step_spec hn hfit hi hij hwf hinv
    let gen := (Memory.spec 0).clientResult s
      (genPairsProg ⟨sqOrd b n, sqRunEnd b n, sqQA b n, sqQB b n, m, n, idxI, idxJ⟩)
    let nextI := gen.1
    let nextJ := gen.2.1
    change (Memory.spec 0).clientResult s (squaresStepProg c) =
      if nextI < m then ⟨0, sqOutBuf b n, b, n, 1, nextI, nextJ⟩
      else ⟨1, sqOutBuf b n, b, n, 1, nextI, nextJ⟩ at hres_c
    have hrem_nil : allPairsFrom (fun i ↦ s.mem (sqOrd b n + i))
        (fun i ↦ s.mem (sqRunEnd b n + i)) m idxI idxJ = [] :=
      List.eq_nil_of_length_eq_zero (by simpa using hlen)
    have hq0 : head.length = 0 := by
      have h := congrArg List.length hpairs_eq
      rw [hrem_nil, List.length_nil, List.length_append] at h
      omega
    have hni_m : nextI = m := by
      rcases hdone_or with h1 | h2
      · exact h1
      · change head.length = gen.2.2 at hhead_len
        have h2' : gen.2.2 = n := h2
        omega
    have hres_done : (Memory.spec 0).clientResult s (squaresStepProg c) =
        ⟨1, sqOutBuf b n, b, n, 1, nextI, nextJ⟩ := by
      rw [hres_c]; simp [hni_m]
    have hhead_nil : head = [] := List.eq_nil_of_length_eq_zero hq0
    have hrun : MemoryBatchRun squaresStepProg SquaresCursor.done SquaresCursor.outBuf
        SquaresStepSafe (fun _ _ ↦ 0) w c s
        [outputList ((Memory.spec 0).clientState s (squaresStepProg c)).mem
          ((Memory.spec 0).clientResult s (squaresStepProg c)).outBuf]
        ((memoryCost (squaresStepProg c) s + 0 + 1) + 0)
        (max ((Memory.spec 0).clientState s (squaresStepProg c)).frontier
          ((Memory.spec 0).clientState s (squaresStepProg c)).frontier) :=
      .step rfl hsafe hval (.done (by rw [hres_done]; exact Nat.one_ne_zero))
    rw [max_self, hfr_c] at hrun
    have hc_le : memoryCost (squaresStepProg c) s ≤ 255 * n + 15 := hcost_c
    refine ⟨_, _, hrun, by omega, ?_⟩
    have hdvd' : 4 ∣ (outputList ((Memory.spec 0).clientState s (squaresStepProg c)).mem
        ((Memory.spec 0).clientResult s (squaresStepProg c)).outBuf).length := by
      rw [hres_done]; exact hdvd
    rw [decodeEnumeratedSets_cons (by omega) P hdvd', decodeEnumeratedSets_nil,
      List.append_nil, hres_done]
    exact hdec.trans (by rw [hhead_nil, hrem_nil])
  | succ k ih =>
    intro idxI idxJ s hi hij hwf hinv hlen
    set n := P.length
    let c : SquaresCursor := ⟨0, sqOutBuf b n, b, n, 1, idxI, idxJ⟩
    obtain ⟨hsafe, hval, hres_c, hfr_c, hwf', hinv', hpres', hni_le, hnj_ge, hdone_or,
      ⟨head, hhead_len, hpairs_eq, hdvd, hdec⟩, hcost_c⟩ :=
      stage1_step_spec hn hfit hi hij hwf hinv
    let gen := (Memory.spec 0).clientResult s
      (genPairsProg ⟨sqOrd b n, sqRunEnd b n, sqQA b n, sqQB b n, m, n, idxI, idxJ⟩)
    let nextI := gen.1
    let nextJ := gen.2.1
    let s' := (Memory.spec 0).clientState s (squaresStepProg c)
    change (Memory.spec 0).clientResult s (squaresStepProg c) =
      if nextI < m then ⟨0, sqOutBuf b n, b, n, 1, nextI, nextJ⟩
      else ⟨1, sqOutBuf b n, b, n, 1, nextI, nextJ⟩ at hres_c
    change nextI ≤ m at hni_le
    change nextI = m ∨ gen.2.2 = n at hdone_or
    change head.length = gen.2.2 at hhead_len
    have hc_le : memoryCost (squaresStepProg c) s ≤ 255 * n + 15 := hcost_c
    by_cases hlt_m : nextI < m
    · have hq_n : head.length = n := by
        rcases hdone_or with h1 | h2
        · omega
        · omega
      have hres_cont : (Memory.spec 0).clientResult s (squaresStepProg c) =
          ⟨0, sqOutBuf b n, b, n, 1, nextI, nextJ⟩ := by
        rw [hres_c]; simp [hlt_m]
      have htail_eq : allPairsFrom (fun i ↦ s'.mem (sqOrd b n + i))
          (fun i ↦ s'.mem (sqRunEnd b n + i)) m nextI nextJ =
          allPairsFrom (fun i ↦ s.mem (sqOrd b n + i))
            (fun i ↦ s.mem (sqRunEnd b n + i)) m nextI nextJ :=
        allPairsFrom_congr (fun t ht ↦ by rw [(hpres' t ht).2]; exact (hinv.re_b t ht).2)
          (fun t ht ↦ (hpres' t ht).1) (fun t ht ↦ (hpres' t ht).2)
      have hlen_tail : (allPairsFrom (fun i ↦ s'.mem (sqOrd b n + i))
          (fun i ↦ s'.mem (sqRunEnd b n + i)) m nextI nextJ).length ≤ k * n := by
        rw [htail_eq]
        have h := congrArg List.length hpairs_eq
        rw [List.length_append, hq_n] at h
        change (allPairsFrom (fun i ↦ s.mem (sqOrd b n + i))
          (fun i ↦ s.mem (sqRunEnd b n + i)) m idxI idxJ).length =
          n + (allPairsFrom (fun i ↦ s.mem (sqOrd b n + i))
            (fun i ↦ s.mem (sqRunEnd b n + i)) m nextI nextJ).length at h
        have hlen' : (allPairsFrom (fun i ↦ s.mem (sqOrd b n + i))
            (fun i ↦ s.mem (sqRunEnd b n + i)) m idxI idxJ).length ≤ (k + 1) * n := hlen
        have hmul : (k + 1) * n = k * n + n := by ring
        omega
      obtain ⟨restB, restC, hrest_run, hrest_c, hrest_dec⟩ :=
        ih nextI nextJ s' hni_le hnj_ge hwf' hinv' hlen_tail
      have hrun : MemoryBatchRun squaresStepProg SquaresCursor.done SquaresCursor.outBuf
          SquaresStepSafe (fun _ _ ↦ 0) w c s
          (outputList s'.mem (sqOutBuf b n) :: restB)
          ((memoryCost (squaresStepProg c) s + 0 + 1) + restC)
          (max (b + sqAllocSz n) (b + sqAllocSz n)) := by
        have hstep := MemoryBatchRun.step (stepProg := squaresStepProg)
          (doneOf := SquaresCursor.done) (outBufOf := SquaresCursor.outBuf)
          (safeStep := SquaresStepSafe) (workStep := fun _ _ ↦ 0) (w := w) (c := c) (s := s)
          rfl hsafe hval (by rw [hres_cont]; exact hrest_run)
        have hfr_s' : ((Memory.spec 0).clientState s (squaresStepProg c)).frontier =
            b + sqAllocSz n := hfr_c
        rw [hres_cont, hfr_s'] at hstep
        exact hstep
      rw [max_self] at hrun
      have hrest_c' : restC ≤ (k + 1) * (255 * n + 20) := hrest_c
      refine ⟨_, _, hrun, ?_, ?_⟩
      · have hmul : (k + 1 + 1) * (255 * n + 20) = (k + 1) * (255 * n + 20) + (255 * n + 20) := by
          ring
        omega
      · rw [decodeEnumeratedSets_cons (by omega) P hdvd, hdec, hrest_dec, htail_eq,
          hpairs_eq, List.flatMap_append]
    · have hni_eq : nextI = m := by omega
      have hres_done : (Memory.spec 0).clientResult s (squaresStepProg c) =
          ⟨1, sqOutBuf b n, b, n, 1, nextI, nextJ⟩ := by
        rw [hres_c]; simp [hlt_m]
      have htail_nil : allPairsFrom (fun i ↦ s.mem (sqOrd b n + i))
          (fun i ↦ s.mem (sqRunEnd b n + i)) m nextI nextJ = [] :=
        allPairsFrom_eq_nil_of_ge hni_eq.ge
      rw [htail_nil, List.append_nil] at hpairs_eq
      have hrun : MemoryBatchRun squaresStepProg SquaresCursor.done SquaresCursor.outBuf
          SquaresStepSafe (fun _ _ ↦ 0) w c s
          [outputList s'.mem (sqOutBuf b n)]
          ((memoryCost (squaresStepProg c) s + 0 + 1) + 0)
          (max (b + sqAllocSz n) (b + sqAllocSz n)) := by
        have hstep := MemoryBatchRun.step (stepProg := squaresStepProg)
          (doneOf := SquaresCursor.done) (outBufOf := SquaresCursor.outBuf)
          (safeStep := SquaresStepSafe) (workStep := fun _ _ ↦ 0) (w := w) (c := c) (s := s)
          rfl hsafe hval (.done (by rw [hres_done]; exact Nat.one_ne_zero))
        have hfr_s' : ((Memory.spec 0).clientState s (squaresStepProg c)).frontier =
            b + sqAllocSz n := hfr_c
        rw [hres_done, hfr_s'] at hstep
        exact hstep
      rw [max_self] at hrun
      refine ⟨_, _, hrun, ?_, ?_⟩
      · have hmul : (k + 1 + 1) * (255 * n + 20) = (k + 1) * (255 * n + 20) + (255 * n + 20) := by
          ring
        omega
      · rw [decodeEnumeratedSets_cons (by omega) P hdvd, decodeEnumeratedSets_nil,
          List.append_nil, hdec, ← hpairs_eq]

/-! ### Stage 0 → Stage 1 Transition Specification -/

/-- Exact functional specification of `squaresTransitionProg`: filters long-column points,
sorts them by `(y, x)`, marks horizontal row runs, preserves `sqOutBuf`, and certifies
`Stage1StateInv`, `Nodup`, exact Stage 1 pair membership, and `≤ n * √n` total pairs. -/
theorem squaresTransition_spec {w : ℕ} {P : List (Fin 2 → ℤ)} {b : ℕ} {s : Memory.State}
    (hnd : P.Nodup) (hn : 0 < P.length) (hfit : Fits w (b + sqAllocSz P.length + 40))
    (hwf : Memory.WellFormed w s) (hlbl : SqLabelsInv P b s) :
    let n := P.length
    let c' := (Memory.spec 0).clientResult s (squaresTransitionProg (b, n))
    let s' := (Memory.spec 0).clientState s (squaresTransitionProg (b, n))
    let m := s'.mem (sqMetaM b n)
    let pairs₁ := allPairsFrom (fun i ↦ s'.mem (sqOrd b n + i))
      (fun i ↦ s'.mem (sqRunEnd b n + i)) m 0 1
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (squaresTransitionProg (b, n))) ∧
    s'.frontier = b + sqAllocSz n ∧
    Memory.WellFormed w s' ∧
    (∀ a, sqOutBuf b n ≤ a → a < sqOutBuf b n + (8 * n + 1) → s'.mem a = s.mem a) ∧
    c' = (if m = 0 then ⟨1, sqOutBuf b n, b, n, 1, 0, 1⟩ else ⟨0, sqOutBuf b n, b, n, 1, 0, 1⟩) ∧
    Stage1StateInv P b m s' ∧
    pairs₁.Nodup ∧
    pairs₁.length ≤ n * Nat.sqrt n ∧
    (∀ ab, ab ∈ pairs₁ ↔
      ∃ (ha : ab.1 < n) (hb : ab.2 < n),
        P[ab.1] 1 = P[ab.2] 1 ∧ P[ab.1] 0 < P[ab.2] 0 ∧
        ¬ sqIsShortCol P (P[ab.1] 0) ∧ ¬ sqIsShortCol P (P[ab.2] 0)) ∧
    memoryCost (squaresTransitionProg (b, n)) s ≤ 42 * n + 10 := by
  dsimp only
  set n := P.length with hn_def
  obtain ⟨hv_fz, hm_fz, hm_le, hfz_inc, hfz_mem, hfz_surj, hc_fz⟩ :=
    filterZeroProg_spec (w := w) (s := s) ⟨sqIsShort b n, sqOrd b n, n⟩
      (by rw [hlbl.fr]; simp only [sqIsShort_addr, sqAllocSz_size]; omega)
      (by rw [hlbl.fr]; simp only [sqOrd_addr, sqAllocSz_size]; omega)
      (Or.inr (by simp only [sqIsShort_addr, sqOrd_addr]; omega))
      (hfit.of_le (by simp only [sqAllocSz_size]; omega))
  dsimp only at hm_fz hm_le hfz_inc hfz_mem hfz_surj hc_fz
  let m := (Memory.spec 0).clientResult s (filterZeroProg ⟨sqIsShort b n, sqOrd b n, n⟩)
  let s1 := (Memory.spec 0).clientState s (filterZeroProg ⟨sqIsShort b n, sqOrd b n, n⟩)
  let s2 : Memory.State := ⟨Function.update s1.mem (sqMetaM b n) m, s1.frontier⟩
  have hm_le' : m ≤ n := hm_le
  have hs1_fr : s1.frontier = b + sqAllocSz n := hm_fz.1.trans hlbl.fr
  have hs1_wf : Memory.WellFormed w s1 := wellFormed_clientState _ hwf hv_fz
  have hs2_wf : Memory.WellFormed w s2 := by
    refine ⟨?_, fun a ↦ ?_⟩
    · rw [show s2.frontier = b + sqAllocSz n from hs1_fr]
      exact hfit.of_le (by simp only [n, sqAllocSz_size]; omega)
    by_cases ha : a = sqMetaM b n
    · subst ha; simpa [s2] using hfit.of_le (by simp only [sqAllocSz_size]; omega)
    · simp only [s2, Function.update_of_ne ha]; exact hs1_wf.2 a
  have hlong_iff : ∀ (p : ℕ) (hp : p < n),
      s.mem (sqIsShort b n + p) = 0 ↔ ¬ sqIsShortCol P (P[p] 0) := by
    intro p hp
    rw [hlbl.isShort_eq p hp]
    split_ifs with h <;> simp [h]
  by_cases hm0 : m = 0
  · have hst : (Memory.spec 0).clientState s (squaresTransitionProg (b, n)) = s2 := by
      rw [squaresTransitionProg_eq]; dsimp only
      rw [StateTransitionSpec.clientState_bind, clientState_bind_write]
      change (Memory.spec 0).clientState s2 (if m = 0 then _ else _) = s2
      simp only [hm0, ↓reduceIte]
      rw [StateTransitionSpec.clientState_pure]
    have hres : (Memory.spec 0).clientResult s (squaresTransitionProg (b, n)) =
        ⟨1, sqOutBuf b n, b, n, 1, 0, 1⟩ := by
      rw [squaresTransitionProg_eq]; dsimp only
      rw [StateTransitionSpec.clientResult_bind, clientResult_bind_write]
      change (Memory.spec 0).clientResult s2 (if m = 0 then _ else _) = _
      simp only [hm0, ↓reduceIte]
      rw [StateTransitionSpec.clientResult_pure]
    have hmeta : s2.mem (sqMetaM b n) = 0 := by simp [s2, hm0]
    have hno_long : ∀ (p : ℕ) (hp : p < n), sqIsShortCol P (P[p] 0) := by
      intro p hp
      by_contra hns
      obtain ⟨a, ha, _⟩ := hfz_surj p hp ((hlong_iff p hp).mpr hns)
      omega
    have hlbl2 : SqLabelsInv P b s2 :=
      hlbl.preserve_except_ord (hs1_fr.trans hlbl.fr.symm)
        (fun a ha ↦ by
          have hne : a ≠ sqMetaM b n := by simp only [sqOrd_addr, sqMetaM_addr] at ha ⊢; omega
          simp only [s2, Function.update_of_ne hne]
          exact hm_fz.2 a (by simp only [sqOrd_addr] at ha ⊢; omega))
        (fun p hp ↦ by
          rw [← hn_def] at hp ⊢
          simp only [s2, Function.update_of_ne (by simp only [sqIsShort_addr, sqMetaM_addr]; omega :
            sqIsShort b n + p ≠ sqMetaM b n)]
          exact hm_fz.2 _ (Or.inr (by simp only [sqIsShort_addr, sqOrd_addr]; omega)))
    refine ⟨?_, by rw [hst]; exact hs1_fr, by rw [hst]; exact hs2_wf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [squaresTransitionProg_eq]; dsimp only
      refine validHistory_bind_step hv_fz ?_
      rw [clientState_width, clientResult_width]
      refine validHistory_write_bind
        (by rw [hs1_fr]; simp only [sqMetaM_addr, sqAllocSz_size]; omega)
        (by change Fits w m; exact hfit.of_le (by simp only [sqAllocSz_size]; omega)) ?_
      change (Memory.spec w).ValidHistory s2
        ((Memory.spec w).clientHistory s2 (if m = 0 then _ else _))
      simp only [hm0, ↓reduceIte]; exact validHistory_pure w _ _
    · intro a ha1 ha2
      rw [hst]
      have hne : a ≠ sqMetaM b n := by simp only [sqOutBuf_addr, sqMetaM_addr] at ha1 ha2 ⊢; omega
      simp only [s2, Function.update_of_ne hne]
      exact hm_fz.2 a (by simp only [sqOrd_addr, sqOutBuf_addr] at ha1 ⊢; omega)
    · rw [hst, hmeta, hres]; simp [hn_def]
    · rw [hst, hmeta]
      exact ⟨hlbl2, Nat.zero_le _, hmeta, fun _ h ↦ by omega, fun _ h ↦ by omega,
        fun _ h ↦ by rw [allPairsFrom_eq_nil_of_ge le_rfl] at h; simp at h⟩
    · rw [hst, hmeta, allPairsFrom_eq_nil_of_ge le_rfl]; exact List.nodup_nil
    · rw [hst, hmeta, allPairsFrom_eq_nil_of_ge le_rfl]; simp
    · intro ab; rw [hst, hmeta, allPairsFrom_eq_nil_of_ge le_rfl]
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨ha, _, _, _, hns, _⟩; exact hns (hno_long ab.1 ha)
    · rw [squaresTransitionProg_eq]; dsimp only
      rw [memoryCost_bind', memoryCost_bind', memoryCost_write, clientState_write]
      have hif : memoryCost (if m = 0 then pure (⟨1, sqOutBuf b n, b, n, 1, 0, 1⟩ : SquaresCursor)
          else do
            sortBy2KeysProg ⟨sqOrd b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n,
              sqLblY b n, sqLblX b n, m, n⟩
            markRunsProg ⟨sqOrd b n, sqLblY b n, sqTmp b n, sqRunEnd b n, m, n, m⟩
            pure (⟨0, sqOutBuf b n, b, n, 1, 0, 1⟩ : SquaresCursor)) s2 = 0 := by simp [hm0]
      change memoryCost (filterZeroProg ⟨sqIsShort b n, sqOrd b n, n⟩) s + (1 + _) ≤ 42 * n + 10
      rw [hif]; omega
  · -- Non-empty Stage 1 (`m > 0`).
    have hs2_lbl : ∀ v < n, s2.mem (sqLblY b n + v) = s.mem (sqLblY b n + v) ∧
        s2.mem (sqLblX b n + v) = s.mem (sqLblX b n + v) := fun v hv ↦ by
      simp only [s2, Function.update_of_ne (by simp only [sqLblY_addr, sqMetaM_addr]; omega :
          sqLblY b n + v ≠ sqMetaM b n),
        Function.update_of_ne (by simp only [sqLblX_addr, sqMetaM_addr]; omega :
          sqLblX b n + v ≠ sqMetaM b n)]
      exact ⟨hm_fz.2 _ (by simp only [sqLblY_addr, sqOrd_addr]; omega),
        hm_fz.2 _ (by simp only [sqLblX_addr, sqOrd_addr]; omega)⟩
    have hs2_ord : ∀ i < m, s2.mem (sqOrd b n + i) = s1.mem (sqOrd b n + i) := fun i hi ↦
      Function.update_of_ne (by simp only [sqOrd_addr, sqMetaM_addr]; omega :
        sqOrd b n + i ≠ sqMetaM b n) _ _
    let sbArgs : SortBy2KeysArgs :=
      ⟨sqOrd b n, sqTmp b n, sqCnt b n, sqKeyPtrs b n, sqLblY b n, sqLblX b n, m, n⟩
    have hsbv : SortBy2KeysValid sbArgs s2 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        fun i hi ↦ ?_, fun v hv ↦ ?_⟩
      · simp only [sbArgs, s2, sqOrd_addr, sqAllocSz_size] at hs1_fr ⊢; omega
      · simp only [sbArgs, s2, sqTmp_addr, sqAllocSz_size] at hs1_fr ⊢; omega
      · simp only [sbArgs, s2, sqCnt_addr, sqAllocSz_size] at hs1_fr ⊢; omega
      · simp only [sbArgs, s2, sqKeyPtrs_addr, sqAllocSz_size] at hs1_fr ⊢; omega
      · simp only [sbArgs, s2, sqLblY_addr, sqAllocSz_size] at hs1_fr ⊢; omega
      · simp only [sbArgs, s2, sqLblX_addr, sqAllocSz_size] at hs1_fr ⊢; omega
      · exact Or.inl (by simp only [sbArgs, sqOrd_addr, sqTmp_addr]; omega)
      · exact Or.inl (by simp only [sbArgs, sqOrd_addr, sqCnt_addr]; omega)
      · exact Or.inl (by simp only [sbArgs, sqTmp_addr, sqCnt_addr]; omega)
      · exact Or.inr (by simp only [sbArgs, sqKeyPtrs_addr, sqOrd_addr]; omega)
      · exact Or.inr (by simp only [sbArgs, sqKeyPtrs_addr, sqTmp_addr]; omega)
      · exact Or.inr (by simp only [sbArgs, sqKeyPtrs_addr, sqCnt_addr]; omega)
      · exact Or.inl (by simp only [sbArgs, sqLblY_addr, sqOrd_addr]; omega)
      · exact Or.inl (by simp only [sbArgs, sqLblY_addr, sqTmp_addr]; omega)
      · exact Or.inl (by simp only [sbArgs, sqLblY_addr, sqCnt_addr]; omega)
      · exact Or.inl (by simp only [sbArgs, sqLblY_addr, sqKeyPtrs_addr]; omega)
      · exact Or.inl (by simp only [sbArgs, sqLblX_addr, sqOrd_addr]; omega)
      · exact Or.inl (by simp only [sbArgs, sqLblX_addr, sqTmp_addr]; omega)
      · exact Or.inl (by simp only [sbArgs, sqLblX_addr, sqCnt_addr]; omega)
      · exact Or.inl (by simp only [sbArgs, sqLblX_addr, sqKeyPtrs_addr]; omega)
      · dsimp only [sbArgs] at hi ⊢; rw [hs2_ord i hi]; exact (hfz_mem i hi).1
      · dsimp only [sbArgs] at hv ⊢
        rw [(hs2_lbl v hv).1, (hs2_lbl v hv).2]
        exact ⟨(hlbl.lbl_lt v hv).2.1, (hlbl.lbl_lt v hv).1⟩
    obtain ⟨hv_sb, hs3_fr_eq, hs3_frame, ⟨σ, hσ_eq, hσ_sort⟩, hc_sb⟩ :=
      sortBy2KeysProg_spec (w := w) sbArgs hsbv hs2_wf
        (hfit.of_le (by simp only [sbArgs, sqAllocSz_size]; omega))
        (hfit.of_le (by simp only [sbArgs, sqLblY_addr, sqAllocSz_size]; omega))
        (hfit.of_le (by simp only [sbArgs, sqLblX_addr, sqAllocSz_size]; omega))
    dsimp only [sbArgs] at hs3_frame hσ_eq hσ_sort hc_sb
    let s3 := (Memory.spec 0).clientState s2 (sortBy2KeysProg sbArgs)
    have hs3_fr : s3.frontier = b + sqAllocSz n := hs3_fr_eq.trans hs1_fr
    have hs3_wf : Memory.WellFormed w s3 := wellFormed_clientState _ hs2_wf hv_sb
    have hs3_ord_lt : ∀ i < m, s3.mem (sqOrd b n + i) < n := fun i hi ↦ by
      rw [hσ_eq ⟨i, hi⟩, hs2_ord _ (σ ⟨i, hi⟩).2]
      exact (hfz_mem _ (σ ⟨i, hi⟩).2).1
    have hs3_ord_inj : ∀ i < m, ∀ j < m,
        s3.mem (sqOrd b n + i) = s3.mem (sqOrd b n + j) → i = j := by
      intro i hi j hj heq
      rw [hσ_eq ⟨i, hi⟩, hσ_eq ⟨j, hj⟩, hs2_ord _ (σ ⟨i, hi⟩).2, hs2_ord _ (σ ⟨j, hj⟩).2] at heq
      have hσij : σ ⟨i, hi⟩ = σ ⟨j, hj⟩ := by
        dsimp only [s1] at heq
        rcases lt_trichotomy (σ ⟨i, hi⟩).1 (σ ⟨j, hj⟩).1 with hlt | he | hgt
        · have := hfz_inc _ (σ ⟨i, hi⟩).2 _ (σ ⟨j, hj⟩).2 hlt; omega
        · exact Fin.ext he
        · have := hfz_inc _ (σ ⟨j, hj⟩).2 _ (σ ⟨i, hi⟩).2 hgt; omega
      exact congrArg Fin.val (σ.injective hσij)
    let mrArgs : MarkRunsArgs := ⟨sqOrd b n, sqLblY b n, sqTmp b n, sqRunEnd b n, m, n, m⟩
    have hmrv : MarkRunsValid mrArgs s3 := by
      dsimp only [mrArgs]
      refine ⟨?_, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inr ?_,
        hs3_ord_lt, hs3_ord_inj⟩ <;>
        (simp only [sqOrd_addr, sqLblY_addr, sqTmp_addr, sqRunEnd_addr, sqAllocSz_size] at hs3_fr ⊢;
          omega)
    obtain ⟨hv_mr, hm_mr, hmr_res, hc_mr⟩ := markRunsProg_spec (w := w) mrArgs hmrv
      (hfit.of_le (by simp only [mrArgs, sqAllocSz_size]; omega))
      (hfit.of_le (by simp only [sqAllocSz_size]; omega))
    dsimp only [mrArgs] at hm_mr hmr_res hc_mr
    let s4 := (Memory.spec 0).clientState s3 (markRunsProg mrArgs)
    have hs4_fr : s4.frontier = b + sqAllocSz n := hm_mr.1.trans hs3_fr
    have hs4_wf : Memory.WellFormed w s4 := wellFormed_clientState _ hs3_wf hv_mr
    have hst : (Memory.spec 0).clientState s (squaresTransitionProg (b, n)) = s4 := by
      rw [squaresTransitionProg_eq]; dsimp only
      rw [StateTransitionSpec.clientState_bind, clientState_bind_write]
      change (Memory.spec 0).clientState s2 (if m = 0 then _ else _) = s4
      simp only [hm0, ↓reduceIte]
      rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
        StateTransitionSpec.clientState_pure]
    have hres : (Memory.spec 0).clientResult s (squaresTransitionProg (b, n)) =
        ⟨0, sqOutBuf b n, b, n, 1, 0, 1⟩ := by
      rw [squaresTransitionProg_eq]; dsimp only
      rw [StateTransitionSpec.clientResult_bind, clientResult_bind_write]
      change (Memory.spec 0).clientResult s2 (if m = 0 then _ else _) = _
      simp only [hm0, ↓reduceIte]
      rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
        StateTransitionSpec.clientResult_pure]
    have hs4_meta : s4.mem (sqMetaM b n) = m := by
      rw [hm_mr.2 _ (by simp only [sqTmp_addr, sqMetaM_addr]; omega)
        (by simp only [sqRunEnd_addr, sqMetaM_addr]; omega),
        hs3_frame _ (by simp only [sqOrd_addr, sqMetaM_addr]; omega)
          (by simp only [sqTmp_addr, sqMetaM_addr]; omega)
          (by simp only [sqCnt_addr, sqMetaM_addr]; omega)
          (by simp only [sqKeyPtrs_addr, sqMetaM_addr]; omega)]
      simp [s2]
    have hs4_ord : ∀ i < m, s4.mem (sqOrd b n + i) = s3.mem (sqOrd b n + i) := fun i hi ↦
      hm_mr.2 _ (by simp only [sqOrd_addr, sqTmp_addr]; omega)
        (by simp only [sqOrd_addr, sqRunEnd_addr]; omega)
    have hs3_lblY : ∀ v < n, s3.mem (sqLblY b n + v) = s.mem (sqLblY b n + v) := fun v hv ↦ by
      rw [hs3_frame _ (by simp only [sqLblY_addr, sqOrd_addr]; omega)
        (by simp only [sqLblY_addr, sqTmp_addr]; omega)
        (by simp only [sqLblY_addr, sqCnt_addr]; omega)
        (by simp only [sqLblY_addr, sqKeyPtrs_addr]; omega)]
      exact (hs2_lbl v hv).1
    -- Characterize `ord` membership and sortedness.
    have hs3_ord_long : ∀ i (hi : i < m),
        ¬ sqIsShortCol P ((P[s3.mem (sqOrd b n + i)]'(hs3_ord_lt i hi)) 0) := by
      intro i hi
      have h1 := (hfz_mem _ (σ ⟨i, hi⟩).2).2
      have heq : s3.mem (sqOrd b n + i) = s1.mem (sqOrd b n + (σ ⟨i, hi⟩).1) := by
        rw [hσ_eq ⟨i, hi⟩, hs2_ord _ (σ ⟨i, hi⟩).2]
      have h2 : s.mem (sqIsShort b n + s3.mem (sqOrd b n + i)) = 0 := by rw [heq]; exact h1
      exact (hlong_iff _ (hs3_ord_lt i hi)).mp h2
    have hs3_ord_surj : ∀ p (hp : p < n), ¬ sqIsShortCol P (P[p] 0) →
        ∃ i < m, s3.mem (sqOrd b n + i) = p := by
      intro p hp hns
      obtain ⟨a, ha, hap⟩ := hfz_surj p hp ((hlong_iff p hp).mpr hns)
      refine ⟨(σ.symm ⟨a, ha⟩).1, (σ.symm ⟨a, ha⟩).2, ?_⟩
      rw [hσ_eq (σ.symm ⟨a, ha⟩), Equiv.apply_symm_apply, hs2_ord a ha, hap]
    let keyAt : ℕ → ℕ := fun i ↦ s3.mem (sqLblY b n + s3.mem (sqOrd b n + i))
    have hkeyAt_mono : ∀ a < m, ∀ c < m, a < c → keyAt a ≤ keyAt c := by
      intro a ha c hc hac
      have hs := hσ_sort ⟨a, ha⟩ ⟨c, hc⟩ hac
      dsimp only at hs
      have hya : s2.mem (sqLblY b n + s3.mem (sqOrd b n + a)) = keyAt a := by
        dsimp only [keyAt]
        rw [hs3_lblY _ (hs3_ord_lt a ha), (hs2_lbl _ (hs3_ord_lt a ha)).1]
      have hyc : s2.mem (sqLblY b n + s3.mem (sqOrd b n + c)) = keyAt c := by
        dsimp only [keyAt]
        rw [hs3_lblY _ (hs3_ord_lt c hc), (hs2_lbl _ (hs3_ord_lt c hc)).1]
      rw [hya, hyc] at hs
      rcases hs with h1 | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    have hre4_eq : ∀ i < m, s4.mem (sqRunEnd b n + i) = runEndFn keyAt m (m - i) i := by
      intro i hi
      have hr := (hmr_res i hi).2
      have hle_m : runEndFn keyAt m (m - i) i - runStartFn keyAt i ≤ m := by
        have := (runEndFn_spec keyAt m (m - i) i hi (by omega)).2.1
        omega
      simpa [keyAt, hle_m] using hr
    have hre4_b : ∀ i < m, i + 1 ≤ s4.mem (sqRunEnd b n + i) ∧ s4.mem (sqRunEnd b n + i) ≤ m := by
      intro i hi
      rw [hre4_eq i hi]
      obtain ⟨h1, h2, _⟩ := runEndFn_spec keyAt m (m - i) i hi (by omega)
      exact ⟨by omega, h2⟩
    have hre4_diff_le : ∀ i < m, s4.mem (sqRunEnd b n + i) - (i + 1) ≤ Nat.sqrt n := by
      intro i hi
      rw [hre4_eq i hi]
      have hrs_le := (runStartFn_spec keyAt i).1
      have hcard_eq := run_len_eq_filter_card hi hkeyAt_mono
      have hle_row : (Finset.univ.filter (fun j : Fin m ↦ keyAt j.1 = keyAt i)).card ≤
          (Finset.univ.filter (fun p : Fin n ↦
            P[p.1] 1 = (P[s3.mem (sqOrd b n + i)]'(hs3_ord_lt i hi)) 1 ∧
            ¬ sqIsShortCol P (P[p.1] 0))).card := by
        apply Finset.card_le_card_of_injOn
          (fun j : Fin m ↦ ⟨s3.mem (sqOrd b n + j.1), hs3_ord_lt j.1 j.2⟩)
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have hj_eq : s.mem (sqLblY b n + s3.mem (sqOrd b n + j.1)) =
              s.mem (sqLblY b n + s3.mem (sqOrd b n + i)) := by
            simpa only [keyAt, hs3_lblY _ (hs3_ord_lt j.1 j.2),
              hs3_lblY _ (hs3_ord_lt i hi)] using hj
          exact ⟨(hlbl.lbl_rel _ (hs3_ord_lt j.1 j.2) _ (hs3_ord_lt i hi)).2.2.1.mp hj_eq,
            hs3_ord_long j.1 j.2⟩
        · intro j₁ _ j₂ _ h
          exact Fin.ext (hs3_ord_inj j₁.1 j₁.2 j₂.1 j₂.2 (congrArg Fin.val h))
      have hsqrt : (Finset.univ.filter (fun p : Fin n ↦
          P[p.1] 1 = (P[s3.mem (sqOrd b n + i)]'(hs3_ord_lt i hi)) 1 ∧
          ¬ sqIsShortCol P (P[p.1] 0))).card ≤ Nat.sqrt n := by
        simpa [hn_def] using
          stage1_row_card_le_sqrt hnd ((P[s3.mem (sqOrd b n + i)]'(hs3_ord_lt i hi)) 1)
      omega
    have hord4_inj : ∀ i < m, ∀ j < m, s4.mem (sqOrd b n + i) = s4.mem (sqOrd b n + j) → i = j :=
      fun i hi j hj h ↦ hs3_ord_inj i hi j hj (by rw [← hs4_ord i hi, ← hs4_ord j hj]; exact h)
    obtain ⟨hp1_nd, hp1_mem⟩ := allPairsFrom_nodup_and_mem hord4_inj hre4_b
    have hp1_iff : ∀ ab, ab ∈ allPairsFrom (fun i ↦ s4.mem (sqOrd b n + i))
        (fun i ↦ s4.mem (sqRunEnd b n + i)) m 0 1 ↔
        ∃ (ha : ab.1 < n) (hb : ab.2 < n),
          P[ab.1] 1 = P[ab.2] 1 ∧ P[ab.1] 0 < P[ab.2] 0 ∧
          ¬ sqIsShortCol P (P[ab.1] 0) ∧ ¬ sqIsShortCol P (P[ab.2] 0) := by
      intro ab
      rw [hp1_mem]
      constructor
      · rintro ⟨i, hi, j, hij, hj_re, rfl⟩
        have hj : j < m := lt_of_lt_of_le hj_re (hre4_b i hi).2
        rw [hs4_ord i hi, hs4_ord j hj]
        have ha : s3.mem (sqOrd b n + i) < n := hs3_ord_lt i hi
        have hb : s3.mem (sqOrd b n + j) < n := hs3_ord_lt j hj
        refine ⟨ha, hb, ?_, ?_, hs3_ord_long i hi, hs3_ord_long j hj⟩
        · have hre_j : j < runEndFn keyAt m (m - i) i := by rwa [hre4_eq i hi] at hj_re
          have hkeq : keyAt j = keyAt i :=
            (run_interval_iff_keyEq hi hkeyAt_mono j hj).mp
              ⟨(runStartFn_spec keyAt i).1.trans hij.le, hre_j⟩
          have hyeq : s.mem (sqLblY b n + s3.mem (sqOrd b n + i)) =
              s.mem (sqLblY b n + s3.mem (sqOrd b n + j)) := by
            rw [← hs3_lblY _ ha, ← hs3_lblY _ hb]; exact hkeq.symm
          exact (hlbl.lbl_rel _ ha _ hb).2.2.1.mp hyeq
        · have hs := hσ_sort ⟨i, hi⟩ ⟨j, hj⟩ hij
          dsimp only at hs
          rw [(hs2_lbl _ ha).1, (hs2_lbl _ hb).1, (hs2_lbl _ ha).2, (hs2_lbl _ hb).2] at hs
          have hre_j : j < runEndFn keyAt m (m - i) i := by rwa [hre4_eq i hi] at hj_re
          have hkeq : keyAt j = keyAt i :=
            (run_interval_iff_keyEq hi hkeyAt_mono j hj).mp
              ⟨(runStartFn_spec keyAt i).1.trans hij.le, hre_j⟩
          have hyeq : s.mem (sqLblY b n + s3.mem (sqOrd b n + i)) =
              s.mem (sqLblY b n + s3.mem (sqOrd b n + j)) := by
            rw [← hs3_lblY _ ha, ← hs3_lblY _ hb]; exact hkeq.symm
          rcases hs with hlt_y | ⟨_, hlt_x⟩ | ⟨_, heq_x, _⟩
          · omega
          · exact (hlbl.lbl_rel _ ha _ hb).2.1.mp hlt_x
          · have hxe := (hlbl.lbl_rel _ ha _ hb).1.mp heq_x
            have hye := (hlbl.lbl_rel _ ha _ hb).2.2.1.mp hyeq
            have hpt : P[s3.mem (sqOrd b n + i)] = P[s3.mem (sqOrd b n + j)] := by
              funext k; fin_cases k <;> assumption
            have hidx := (List.Nodup.getElem_inj_iff hnd).mp hpt
            have := hs3_ord_inj i hi j hj hidx
            omega
      · rintro ⟨ha, hb, hy, hx, hnsa, hnsb⟩
        obtain ⟨i, hi, hip⟩ := hs3_ord_surj ab.1 ha hnsa
        obtain ⟨j, hj, hjp⟩ := hs3_ord_surj ab.2 hb hnsb
        have hij : i < j := by
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hji
          · have hab : ab.1 = ab.2 := hip.symm.trans hjp
            have hpt : P[ab.1] 0 = P[ab.2] 0 := by
              rcases ab with ⟨a1, a2⟩; dsimp only at hab ⊢; subst hab; rfl
            omega
          · have hs := hσ_sort ⟨j, hj⟩ ⟨i, hi⟩ hji
            dsimp only at hs
            rw [(hs2_lbl _ (hs3_ord_lt j hj)).1, (hs2_lbl _ (hs3_ord_lt i hi)).1,
              (hs2_lbl _ (hs3_ord_lt j hj)).2, (hs2_lbl _ (hs3_ord_lt i hi)).2, hip, hjp] at hs
            have hyeq : s.mem (sqLblY b n + ab.2) = s.mem (sqLblY b n + ab.1) :=
              (hlbl.lbl_rel _ hb _ ha).2.2.1.mpr hy.symm
            have hxgt : s.mem (sqLblX b n + ab.1) < s.mem (sqLblX b n + ab.2) :=
              (hlbl.lbl_rel _ ha _ hb).2.1.mpr hx
            rcases hs with h1 | ⟨_, h2⟩ | ⟨_, h2, _⟩ <;> omega
        have hkeq : keyAt j = keyAt i := by
          simp only [keyAt, hs3_lblY _ (hs3_ord_lt j hj), hs3_lblY _ (hs3_ord_lt i hi), hip, hjp]
          exact (hlbl.lbl_rel _ hb _ ha).2.2.1.mpr hy.symm
        have hj_re : j < s4.mem (sqRunEnd b n + i) := by
          rw [hre4_eq i hi]
          exact ((run_interval_iff_keyEq hi hkeyAt_mono j hj).mpr hkeq).2
        exact ⟨i, hi, j, hij, hj_re, by rw [hs4_ord i hi, hs4_ord j hj, hip, hjp]⟩
    have hlbl4 : SqLabelsInv P b s4 :=
      hlbl.preserve_except_ord (hs4_fr.trans hlbl.fr.symm)
        (fun a ha ↦ by
          rw [hm_mr.2 a (by simp only [sqOrd_addr, sqTmp_addr] at ha ⊢; omega)
            (by simp only [sqOrd_addr, sqRunEnd_addr] at ha ⊢; omega),
            hs3_frame a (by simp only [sqOrd_addr] at ha ⊢; omega)
              (by simp only [sqOrd_addr, sqTmp_addr] at ha ⊢; omega)
              (by simp only [sqOrd_addr, sqCnt_addr] at ha ⊢; omega)
              (by simp only [sqOrd_addr, sqKeyPtrs_addr] at ha ⊢; omega)]
          have hne : a ≠ sqMetaM b n := by simp only [sqOrd_addr, sqMetaM_addr] at ha ⊢; omega
          simp only [s2, Function.update_of_ne hne]
          exact hm_fz.2 a (by simp only [sqOrd_addr] at ha ⊢; omega))
        (fun p hp ↦ by
          rw [← hn_def] at hp ⊢
          rw [hm_mr.2 _ (by simp only [sqIsShort_addr, sqTmp_addr]; omega)
            (by simp only [sqIsShort_addr, sqRunEnd_addr]; omega),
            hs3_frame _ (by simp only [sqIsShort_addr, sqOrd_addr]; omega)
              (by simp only [sqIsShort_addr, sqTmp_addr]; omega)
              (by simp only [sqIsShort_addr, sqCnt_addr]; omega)
              (by simp only [sqIsShort_addr, sqKeyPtrs_addr]; omega)]
          simp only [s2, Function.update_of_ne (by simp only [sqIsShort_addr, sqMetaM_addr]; omega :
            sqIsShort b n + p ≠ sqMetaM b n)]
          exact hm_fz.2 _ (Or.inr (by simp only [sqIsShort_addr, sqOrd_addr]; omega)))
    have hp1_len : (allPairsFrom (fun i ↦ s4.mem (sqOrd b n + i))
        (fun i ↦ s4.mem (sqRunEnd b n + i)) m 0 1).length ≤ n * Nat.sqrt n := by
      have h1 := allPairsFrom_length_le (ord := fun i ↦ s4.mem (sqOrd b n + i))
        (runEnd := fun i ↦ s4.mem (sqRunEnd b n + i)) (m := m) (R := Nat.sqrt n) hre4_diff_le
      exact h1.trans (Nat.mul_le_mul_right _ hm_le')
    refine ⟨?_, by rw [hst]; exact hs4_fr, by rw [hst]; exact hs4_wf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [squaresTransitionProg_eq]; dsimp only
      refine validHistory_bind_step hv_fz ?_
      rw [clientState_width, clientResult_width]
      refine validHistory_write_bind
        (by rw [hs1_fr]; simp only [sqMetaM_addr, sqAllocSz_size]; omega)
        (by change Fits w m; exact hfit.of_le (by simp only [sqAllocSz_size]; omega)) ?_
      change (Memory.spec w).ValidHistory s2
        ((Memory.spec w).clientHistory s2 (if m = 0 then _ else _))
      simp only [hm0, ↓reduceIte]
      refine validHistory_bind_step hv_sb ?_
      rw [clientState_width]
      exact validHistory_bind_step hv_mr (validHistory_pure w _ _)
    · intro a ha1 ha2
      rw [hst, hm_mr.2 a (by simp only [sqTmp_addr, sqOutBuf_addr] at ha1 ⊢; omega)
        (by simp only [sqRunEnd_addr, sqOutBuf_addr] at ha1 ⊢; omega),
        hs3_frame a (by simp only [sqOrd_addr, sqOutBuf_addr] at ha1 ⊢; omega)
          (by simp only [sqTmp_addr, sqOutBuf_addr] at ha1 ⊢; omega)
          (by simp only [sqCnt_addr, sqOutBuf_addr] at ha1 ⊢; omega)
          (by simp only [sqKeyPtrs_addr, sqOutBuf_addr] at ha1 ha2 ⊢; omega)]
      have hne : a ≠ sqMetaM b n := by simp only [sqOutBuf_addr, sqMetaM_addr] at ha1 ha2 ⊢; omega
      simp only [s2, Function.update_of_ne hne]
      exact hm_fz.2 a (by simp only [sqOrd_addr, sqOutBuf_addr] at ha1 ⊢; omega)
    · rw [hst, hs4_meta, hres]; simp [hm0, hn_def]
    · rw [hst, hs4_meta]
      exact ⟨hlbl4, hm_le', hs4_meta, fun i hi ↦ by rw [hs4_ord i hi]; exact hs3_ord_lt i hi,
        hre4_b, fun ab hab ↦ let ⟨ha, hb, hy, hx, _, _⟩ := (hp1_iff ab).mp hab; ⟨ha, hb, hy, hx⟩⟩
    · rw [hst, hs4_meta]; exact hp1_nd
    · rw [hst, hs4_meta]; exact hp1_len
    · rw [hst, hs4_meta]; exact hp1_iff
    · rw [squaresTransitionProg_eq]; dsimp only
      rw [memoryCost_bind', memoryCost_bind', memoryCost_write, clientState_write]
      have hif : memoryCost (if m = 0 then pure (⟨1, sqOutBuf b n, b, n, 1, 0, 1⟩ : SquaresCursor)
          else do
            sortBy2KeysProg sbArgs
            markRunsProg mrArgs
            pure (⟨0, sqOutBuf b n, b, n, 1, 0, 1⟩ : SquaresCursor)) s2 =
          memoryCost (sortBy2KeysProg sbArgs) s2 + memoryCost (markRunsProg mrArgs) s3 := by
        simp only [hm0, ↓reduceIte]
        rw [memoryCost_bind', memoryCost_bind', memoryCost_pure, Nat.add_zero]
      have hcsb : memoryCost (sortBy2KeysProg sbArgs) s2 ≤ 2 * (3 * n + 11 * m + 1) + 2 := hc_sb
      have hcmr : memoryCost (markRunsProg mrArgs) s3 ≤ 10 * m + 3 := hc_mr
      change memoryCost (filterZeroProg ⟨sqIsShort b n, sqOrd b n, n⟩) s + (1 + _) ≤ 42 * n + 10
      rw [hif]; omega

end Papers.arxiv_2112_14980
