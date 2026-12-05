module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Crawford, Sogol Jahanbekam,
   "3-colorability of graphs with minimum degree at least 6", arXiv:2104.06547,
   https://arxiv.org/abs/2104.06547. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06547.SolverMask
public import PaperLib.Computability.Complexity.TwoListColoring

/-!
# Bit-Level State Layout, First-Index Selection, and Frame Counters

This module defines the fixed-width `(4 * n + 6)^2` `List Bool` encoding layout of the DFS
solver state, the formula-based `firstIdx` selector, and bit-level graph/frame representations
(`AdjBitsRel`, `FrameBitsRel`, `mkFrameBits`, `frameDeg`, `frameNbrs3Count`, `frameNbrsLe2Count`)
matching `Fin n` operations on `(S, L)`.

## Main declarations

- **State layout**: `frameLen`, `stkSlots`, `adjOff`, `stkOff`, `slotOff`, `c4Off`, `c4SOff`,
  `c4LOff`, `c4X1Off`, `c4Y1Off`, `c4Y2Off`, `c4MaskOff`, `stateUsedLen`, `stateTotalLen`,
  `nOfStateBits`, `stateUsedLen_le_stateTotalLen`, `nOfStateBits_stateTotalLen`.
- **First-index selection**: `firstIdx`, `firstIdx_le`, `firstIdx_eq_find?`, `firstIdx_lt_iff`,
  `firstIdx_eq_self_iff`, `find?_finRange_eq_firstIdx`, `P_firstIdx`.
- **Bit frame representation**: `AdjBitsRel`, `SetBitsRel`, `ListBitsRel`, `FrameBitsRel`,
  `mkFrameBits`, `frameS`, `frameL`, `frameLCard`, `frameNbr`, `frameDeg`, `frameNbrs3Count`,
  `frameNbrsLe2Count`, and exact counting/membership specification lemmas.

## Source correspondence

Supports the `Turing.FinTM2` bit-array encoding of the solver in
`main.tex` (`arXiv:2104.06547v1`, Section 2, `main.tex:200--534`).
-/

public section

namespace Papers.arxiv_2104_06547

open SimpleGraph Computability
open scoped Finset

/-! ### 1. Fixed-Width `List Bool` Layout and Slice Helpers -/

section BitLayout

/-- Bit-width of a single stack slot `[active] ++ S_bits(n) ++ L_bits(3*n)`. -/
def frameLen (n : ℕ) : ℕ := 1 + 4 * n

/-- Maximum number of stack frame slots needed (`3 * n + 6`). -/
def stkSlots (n : ℕ) : ℕ := 3 * n + 6

/-- Bit offset of adjacency matrix `adjBits` inside an encoded solver state. -/
def adjOff : ℕ := 3

/-- Bit offset of the DFS frame stack inside an encoded solver state. -/
def stkOff (n : ℕ) : ℕ := 3 + n * n

/-- Bit offset of stack slot `i` inside an encoded solver state. -/
def slotOff (n i : ℕ) : ℕ := stkOff n + i * frameLen n

/-- Bit offset of Case 4 cursor fields inside an encoded solver state. -/
def c4Off (n : ℕ) : ℕ := stkOff n + stkSlots n * frameLen n

/-- Bit offset of `c4.S` inside an encoded solver state. -/
def c4SOff (n : ℕ) : ℕ := c4Off n

/-- Bit offset of `c4.L` inside an encoded solver state. -/
def c4LOff (n : ℕ) : ℕ := c4Off n + n

/-- Bit offset of `c4.X₁` inside an encoded solver state. -/
def c4X1Off (n : ℕ) : ℕ := c4Off n + 4 * n

/-- Bit offset of `c4.Y₁` inside an encoded solver state. -/
def c4Y1Off (n : ℕ) : ℕ := c4Off n + 5 * n

/-- Bit offset of `c4.Y₂` inside an encoded solver state. -/
def c4Y2Off (n : ℕ) : ℕ := c4Off n + 6 * n

/-- Bit offset of `(n + 1)`-bit Case 4 mask `c4.mask` inside an encoded solver state. -/
def c4MaskOff (n : ℕ) : ℕ := c4Off n + 7 * n

/-- Number of payload bits used before padding to `(4 * n + 6)^2`. -/
def stateUsedLen (n : ℕ) : ℕ := c4Off n + 8 * n + 1

/-- Exact padded bit-length `(4 * n + 6)^2` of an encoded solver state for `n` vertices. -/
def stateTotalLen (n : ℕ) : ℕ := (4 * n + 6) ^ 2

/-- Decodes vertex count `n` directly from `st.length = (4 * n + 6)^2`. -/
def nOfStateBits (st : List Bool) : ℕ := (Nat.sqrt st.length - 6) / 4

lemma frameLen_def (n : ℕ) : frameLen n = 1 + 4 * n := by rfl
lemma stkSlots_def (n : ℕ) : stkSlots n = 3 * n + 6 := by rfl
lemma adjOff_def : adjOff = 3 := by rfl
lemma stkOff_def (n : ℕ) : stkOff n = 3 + n * n := by rfl
lemma slotOff_def (n i : ℕ) : slotOff n i = stkOff n + i * frameLen n := by rfl
lemma c4Off_def (n : ℕ) : c4Off n = stkOff n + stkSlots n * frameLen n := by rfl
lemma c4SOff_def (n : ℕ) : c4SOff n = c4Off n := by rfl
lemma c4LOff_def (n : ℕ) : c4LOff n = c4Off n + n := by rfl
lemma c4X1Off_def (n : ℕ) : c4X1Off n = c4Off n + 4 * n := by rfl
lemma c4Y1Off_def (n : ℕ) : c4Y1Off n = c4Off n + 5 * n := by rfl
lemma c4Y2Off_def (n : ℕ) : c4Y2Off n = c4Off n + 6 * n := by rfl
lemma c4MaskOff_def (n : ℕ) : c4MaskOff n = c4Off n + 7 * n := by rfl
lemma stateUsedLen_def (n : ℕ) : stateUsedLen n = c4Off n + 8 * n + 1 := by rfl
lemma stateTotalLen_def (n : ℕ) : stateTotalLen n = (4 * n + 6) ^ 2 := by rfl
lemma nOfStateBits_def (st : List Bool) :
    nOfStateBits st = (Nat.sqrt st.length - 6) / 4 := by rfl

theorem stateUsedLen_le_stateTotalLen (n : ℕ) : stateUsedLen n ≤ stateTotalLen n := by
  dsimp only [stateUsedLen, c4Off, stkOff, stkSlots, frameLen, stateTotalLen]
  nlinarith

theorem nOfStateBits_stateTotalLen (n : ℕ) :
    nOfStateBits (List.replicate (stateTotalLen n) false) = n := by
  dsimp only [nOfStateBits, stateTotalLen]
  rw [List.length_replicate, sq, Nat.sqrt_eq]
  omega

private lemma getD_append_left {α : Type*} (xs ys : List α) (d : α) {i : ℕ}
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private lemma getD_append_right {α : Type*} (xs ys : List α) (d : α) {i : ℕ}
    (hi : xs.length ≤ i) : (xs ++ ys).getD i d = ys.getD (i - xs.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

end BitLayout

/-! ### 2. Computable First-Index Selection -/

section FirstIndex

/-- Least index `u < bound` with `P u = true`, or `bound` if `∀ u < bound, P u = false`. -/
def firstIdx (bound : ℕ) (P : ℕ → Bool) : ℕ :=
  ((List.range bound).filter fun u ↦ !((List.range (u + 1)).any fun j ↦ P j)).length

lemma firstIdx_def (bound : ℕ) (P : ℕ → Bool) :
    firstIdx bound P =
      ((List.range bound).filter fun u ↦ !((List.range (u + 1)).any fun j ↦ P j)).length := by
  rfl

theorem firstIdx_le (bound : ℕ) (P : ℕ → Bool) : firstIdx bound P ≤ bound := by
  simpa [firstIdx, List.length_range] using List.length_filter_le _ (List.range bound)

private lemma any_range_eq_false_of_forall {k : ℕ} {P : ℕ → Bool}
    (h : ∀ j < k, P j = false) : (List.range k).any P = false := by
  rw [Bool.eq_false_iff]; intro hany
  rcases List.any_eq_true.mp hany with ⟨j, hj, hPj⟩
  rw [h j (List.mem_range.mp hj)] at hPj
  cases hPj

private lemma list_find?_or_none {α : Type*} (x : Option α) (y : Option α) (hx : x.isSome = true) :
    x.or y = x := by
  cases x with
  | none => simp at hx
  | some _ => rfl

private lemma list_find?_map {α β : Type*} (f : α → β) (p : β → Bool) (xs : List α) :
    (xs.map f).find? p = (xs.find? (fun a ↦ p (f a))).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons]
    cases p (f x) <;> simp [ih]

private lemma list_filter_map {α β : Type*} (f : α → β) (p : β → Bool) (xs : List α) :
    (xs.map f).filter p = (xs.filter (fun a ↦ p (f a))).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p (f x) <;> simp [ih]

private lemma list_map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ by simp

theorem firstIdx_eq_find? (bound : ℕ) (P : ℕ → Bool) :
    (List.range bound).find? P =
      if firstIdx bound P < bound then some (firstIdx bound P) else none := by
  let q : ℕ → Bool := fun u ↦ !((List.range (u + 1)).any fun j ↦ P j)
  change (List.range bound).find? P =
    if ((List.range bound).filter q).length < bound then
      some ((List.range bound).filter q).length
    else none
  induction bound with
  | zero => simp [q]
  | succ k ih =>
    by_cases hex : ∃ j < k, P j = true
    · rcases hex with ⟨j, hjk, hPj⟩
      have hany_k : (List.range (k + 1)).any P = true :=
        List.any_eq_true.mpr ⟨j, List.mem_range.mpr (by omega), hPj⟩
      have hqk : q k = false := by simp [q, hany_k]
      have hfirst : ((List.range (k + 1)).filter q).length =
          ((List.range k).filter q).length := by
        rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
          List.filter_nil, hqk]
        simp
      have hfind_k : ((List.range k).find? P).isSome = true :=
        List.find?_isSome.mpr ⟨j, List.mem_range.mpr hjk, hPj⟩
      have hlt_k : ((List.range k).filter q).length < k := by
        by_contra hge
        simp only [hge, ↓reduceIte] at ih
        rw [ih] at hfind_k
        simp at hfind_k
      have hlt_succ : ((List.range k).filter q).length < k + 1 := by omega
      simp only [hfirst, hlt_succ, ↓reduceIte]
      simp only [hlt_k, ↓reduceIte] at ih
      rw [List.range_succ, List.find?_append, ih]
      rfl
    · push Not at hex
      have hall_k : ∀ j < k, P j = false := fun j hj ↦ Bool.eq_false_iff.mpr (hex j hj)
      have hq_all : ∀ u ∈ List.range k, q u = true := fun u hu ↦ by
        simp only [q, Bool.not_eq_true']
        refine any_range_eq_false_of_forall fun j hj ↦ ?_
        have huk : u < k := List.mem_range.mp hu
        exact hall_k j (lt_of_lt_of_le hj (Nat.succ_le_of_lt huk))
      have hk_first : ((List.range k).filter q).length = k := by
        rw [List.filter_eq_self.mpr hq_all, List.length_range]
      have hfind_none : (List.range k).find? P = none := by
        rw [List.find?_eq_none]
        intro j hj hPj
        rw [hall_k j (List.mem_range.mp hj)] at hPj
        cases hPj
      cases hPk : P k
      · have hany_k : (List.range (k + 1)).any P = false :=
          any_range_eq_false_of_forall fun j hj ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
            · exact hall_k j h
            · exact hPk
        have hqk : q k = true := by simp [q, hany_k]
        have hfirst : ((List.range (k + 1)).filter q).length = k + 1 := by
          rw [List.range_succ, List.filter_append, List.length_append, hk_first, List.filter_cons,
            List.filter_nil, hqk]
          simp
        rw [hfirst, List.range_succ, List.find?_append, hfind_none]
        simp [hPk]
      · have hany_k : (List.range (k + 1)).any P = true :=
          List.any_eq_true.mpr ⟨k, List.mem_range.mpr (Nat.lt_succ_self k), hPk⟩
        have hqk : q k = false := by simp [q, hany_k]
        have hfirst : ((List.range (k + 1)).filter q).length = k := by
          rw [List.range_succ, List.filter_append, List.length_append, hk_first, List.filter_cons,
            List.filter_nil, hqk]
          simp
        rw [hfirst, List.range_succ, List.find?_append, hfind_none]
        simp [hPk]

theorem firstIdx_lt_iff (bound : ℕ) (P : ℕ → Bool) :
    firstIdx bound P < bound ↔ ∃ u < bound, P u = true := by
  have hf := firstIdx_eq_find? bound P
  by_cases hlt : firstIdx bound P < bound
  · simp only [hlt, ↓reduceIte] at hf
    refine ⟨fun _ ↦ ⟨firstIdx bound P, ?_, ?_⟩, fun _ ↦ hlt⟩
    · exact List.mem_range.mp (List.mem_of_find?_eq_some hf)
    · exact List.find?_some hf
  · simp only [hlt, ↓reduceIte] at hf
    refine ⟨fun hc ↦ absurd hc hlt, ?_⟩
    rintro ⟨u, hu, hPu⟩
    have hnone := List.find?_eq_none.mp hf u (List.mem_range.mpr hu)
    rw [hPu] at hnone
    exact (hnone rfl).elim

theorem firstIdx_eq_self_iff (bound : ℕ) (P : ℕ → Bool) :
    firstIdx bound P = bound ↔ ∀ u < bound, P u = false := by
  have hle := firstIdx_le bound P
  constructor
  · intro heq u hu
    by_contra hne
    have hlt : firstIdx bound P < bound :=
      (firstIdx_lt_iff bound P).mpr ⟨u, hu, Bool.eq_true_of_not_eq_false hne⟩
    omega
  · intro hall
    by_contra hne
    rcases (firstIdx_lt_iff bound P).mp (by omega) with ⟨u, hu, hPu⟩
    rw [hall u hu] at hPu
    cases hPu

theorem find?_finRange_eq_firstIdx {n : ℕ} (Q : Fin n → Bool) (P : ℕ → Bool)
    (hQP : ∀ v : Fin n, Q v = P v.1) :
    (List.finRange n).find? Q =
      if h : firstIdx n P < n then some ⟨firstIdx n P, h⟩ else none := by
  have hfind : (List.range n).find? P = ((List.finRange n).find? Q).map Fin.val := by
    rw [← list_map_val_finRange n, list_find?_map Fin.val P (List.finRange n)]
    congr 1
    exact List.find?_congr fun v _ ↦ (hQP v).symm
  rw [firstIdx_eq_find?] at hfind
  cases hres : (List.finRange n).find? Q with
  | none =>
    rw [hres, Option.map_none] at hfind
    by_cases h : firstIdx n P < n
    · simp only [h, ↓reduceIte] at hfind; cases hfind
    · simp only [h, ↓reduceDIte]
  | some v =>
    rw [hres, Option.map_some] at hfind
    by_cases h : firstIdx n P < n
    · simp only [h, ↓reduceIte, ↓reduceDIte, Option.some.injEq] at hfind ⊢
      exact Fin.ext hfind.symm
    · simp only [h, ↓reduceIte] at hfind; cases hfind

theorem P_firstIdx {bound : ℕ} {P : ℕ → Bool} (h : firstIdx bound P < bound) :
    P (firstIdx bound P) = true := by
  have hf := firstIdx_eq_find? bound P
  simp only [h, ↓reduceIte] at hf
  exact List.find?_some hf

end FirstIndex

/-! ### 3. Bit Representations and Frame Counting Specifications -/

section BitFrames

/-- Bit-level adjacency specification `AdjBitsRel G adj` on `Fin n`. -/
def AdjBitsRel {n : ℕ} (G : SimpleGraph (Fin n)) (adj : List Bool) : Prop :=
  adj.length = n * n ∧ ∀ u v : Fin n, adj.getD (u.1 * n + v.1) false = decideAdj G u v

theorem AdjBitsRel.length_eq {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) : adj.length = n * n :=
  hadj.1

theorem AdjBitsRel.getD_eq {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) (u v : Fin n) :
    adj.getD (u.1 * n + v.1) false = decideAdj G u v :=
  hadj.2 u v

theorem AdjBitsRel.of_spec {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hlen : adj.length = n * n)
    (hget : ∀ u v : Fin n, adj.getD (u.1 * n + v.1) false = decideAdj G u v) :
    AdjBitsRel G adj :=
  ⟨hlen, hget⟩

theorem adjBitsRel_encodeFinGraph {n : ℕ} (G : SimpleGraph (Fin n)) :
    AdjBitsRel G (encodeFinGraph ⟨n, G⟩) := by
  refine ⟨length_encodeFinGraph ⟨n, G⟩, fun u v ↦ ?_⟩
  rw [getD_encodeFinGraph ⟨n, G⟩ u v]
  classical
  by_cases h : G.Adj u v
  · simp [decideAdj_eq_true.mpr h, h]
  · simp [Bool.eq_false_iff.mpr (fun hd ↦ h (decideAdj_eq_true.mp hd)), h]

/-- Bit-level vertex-set specification `SetBitsRel S s` on `Fin n`. -/
def SetBitsRel {n : ℕ} (S : Finset (Fin n)) (s : List Bool) : Prop :=
  s.length = n ∧ ∀ v : Fin n, s.getD v.1 false = decide (v ∈ S)

theorem SetBitsRel.length_eq {n : ℕ} {S : Finset (Fin n)} {s : List Bool}
    (hs : SetBitsRel S s) : s.length = n :=
  hs.1

theorem SetBitsRel.getD_eq {n : ℕ} {S : Finset (Fin n)} {s : List Bool}
    (hs : SetBitsRel S s) (v : Fin n) : s.getD v.1 false = decide (v ∈ S) :=
  hs.2 v

theorem SetBitsRel.of_spec {n : ℕ} {S : Finset (Fin n)} {s : List Bool}
    (hlen : s.length = n) (hget : ∀ v : Fin n, s.getD v.1 false = decide (v ∈ S)) :
    SetBitsRel S s :=
  ⟨hlen, hget⟩

/-- Bit-level `Fin 3` list-assignment specification `ListBitsRel L l` on `Fin n`. -/
def ListBitsRel {n : ℕ} (L : Fin n → Finset (Fin 3)) (l : List Bool) : Prop :=
  l.length = 3 * n ∧
    ∀ (v : Fin n) (c : Fin 3), l.getD (v.1 * 3 + c.1) false = decide (c ∈ L v)

theorem ListBitsRel.length_eq {n : ℕ} {L : Fin n → Finset (Fin 3)} {l : List Bool}
    (hl : ListBitsRel L l) : l.length = 3 * n :=
  hl.1

theorem ListBitsRel.getD_eq {n : ℕ} {L : Fin n → Finset (Fin 3)} {l : List Bool}
    (hl : ListBitsRel L l) (v : Fin n) (c : Fin 3) :
    l.getD (v.1 * 3 + c.1) false = decide (c ∈ L v) :=
  hl.2 v c

theorem ListBitsRel.of_spec {n : ℕ} {L : Fin n → Finset (Fin 3)} {l : List Bool}
    (hlen : l.length = 3 * n)
    (hget : ∀ (v : Fin n) (c : Fin 3), l.getD (v.1 * 3 + c.1) false = decide (c ∈ L v)) :
    ListBitsRel L l :=
  ⟨hlen, hget⟩

theorem listBitsRel_encodeFinListBits {n : ℕ} (L : Fin n → Finset (Fin 3)) :
    ListBitsRel L (encodeFinListBits L) :=
  ⟨by rw [length_encodeFinListBits]; ring, fun v c ↦ getD_encodeFinListBits L v c⟩

/-- Bit-level frame specification `FrameBitsRel res fr` for `Option (S, L)` of length
`1 + 4 * n`. -/
def FrameBitsRel {n : ℕ} (res : Option (Finset (Fin n) × (Fin n → Finset (Fin 3))))
    (fr : List Bool) : Prop :=
  fr.length = 1 + 4 * n ∧
    match res with
    | none => fr.getD 0 false = false
    | some (S, L) =>
      fr.getD 0 false = true ∧
        (∀ v : Fin n, fr.getD (1 + v.1) false = decide (v ∈ S)) ∧
        (∀ (v : Fin n) (c : Fin 3), fr.getD (1 + n + v.1 * 3 + c.1) false = decide (c ∈ L v))

theorem FrameBitsRel.length_eq {n : ℕ}
    {res : Option (Finset (Fin n) × (Fin n → Finset (Fin 3)))} {fr : List Bool}
    (hfr : FrameBitsRel res fr) : fr.length = 1 + 4 * n :=
  hfr.1

theorem FrameBitsRel.getD_zero_none {n : ℕ} {fr : List Bool}
    (hfr : FrameBitsRel (n := n) none fr) : fr.getD 0 false = false :=
  hfr.2

theorem FrameBitsRel.getD_zero_some {n : ℕ} {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) : fr.getD 0 false = true :=
  hfr.2.1

theorem FrameBitsRel.of_none {n : ℕ} {fr : List Bool} (hlen : fr.length = 1 + 4 * n)
    (h0 : fr.getD 0 false = false) : FrameBitsRel (n := n) none fr :=
  ⟨hlen, h0⟩

theorem FrameBitsRel.of_some {n : ℕ} {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hlen : fr.length = 1 + 4 * n) (h0 : fr.getD 0 false = true)
    (hS : ∀ v : Fin n, fr.getD (1 + v.1) false = decide (v ∈ S))
    (hL : ∀ (v : Fin n) (c : Fin 3),
      fr.getD (1 + n + v.1 * 3 + c.1) false = decide (c ∈ L v)) :
    FrameBitsRel (some (S, L)) fr :=
  ⟨hlen, h0, hS, hL⟩

/-- Constructs a normalized `(1 + 4 * n)`-bit frame from status `ok`, vertex predicate `sF`, and
color predicate `lF`. -/
def mkFrameBits (ok : Bool) (n : ℕ) (sF : ℕ → Bool) (lF : ℕ → ℕ → Bool) : List Bool :=
  ok :: ((List.range n).map sF ++ (List.range (3 * n)).map fun idx ↦ lF (idx / 3) (idx % 3))

lemma mkFrameBits_def (ok : Bool) (n : ℕ) (sF : ℕ → Bool) (lF : ℕ → ℕ → Bool) :
    mkFrameBits ok n sF lF =
      ok :: ((List.range n).map sF ++
        (List.range (3 * n)).map fun idx ↦ lF (idx / 3) (idx % 3)) := by
  rfl

theorem length_mkFrameBits (ok : Bool) (n : ℕ) (sF : ℕ → Bool) (lF : ℕ → ℕ → Bool) :
    (mkFrameBits ok n sF lF).length = 1 + 4 * n := by
  simp only [mkFrameBits, List.length_cons, List.length_append, List.length_map, List.length_range]
  omega

theorem getD_mkFrameBits_zero (ok : Bool) (n : ℕ) (sF : ℕ → Bool) (lF : ℕ → ℕ → Bool) :
    (mkFrameBits ok n sF lF).getD 0 false = ok := by
  dsimp only [mkFrameBits]; rfl

theorem getD_mkFrameBits_S (ok : Bool) (n : ℕ) (sF : ℕ → Bool) (lF : ℕ → ℕ → Bool)
    {v : ℕ} (hv : v < n) :
    (mkFrameBits ok n sF lF).getD (1 + v) false = sF v := by
  dsimp only [mkFrameBits]
  rw [show 1 + v = v + 1 by omega, List.getD_cons_succ, getD_append_left _ _ _ (by simp [hv])]
  simp [List.getD_eq_getElem?_getD, hv]

theorem getD_mkFrameBits_L (ok : Bool) (n : ℕ) (sF : ℕ → Bool) (lF : ℕ → ℕ → Bool)
    {v c : ℕ} (hv : v < n) (hc : c < 3) :
    (mkFrameBits ok n sF lF).getD (1 + n + v * 3 + c) false = lF v c := by
  dsimp only [mkFrameBits]
  rw [show 1 + n + v * 3 + c = (n + (v * 3 + c)) + 1 by omega, List.getD_cons_succ,
    getD_append_right _ _ _ (by simp)]
  have hlt : v * 3 + c < 3 * n := by omega
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt,
    Option.map_some, Option.getD_some]
  congr 1 <;> omega

/-- Bit lookup of vertex membership `v ∈ S` in a frame `fr`. -/
def frameS (fr : List Bool) (v : ℕ) : Bool := fr.getD (1 + v) false

/-- Bit lookup of color membership `c ∈ L v` in a frame `fr`. -/
def frameL (fr : List Bool) (n v c : ℕ) : Bool := fr.getD (1 + n + v * 3 + c) false

theorem FrameBitsRel.frameS_eq {n : ℕ} {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) (v : Fin n) :
    frameS fr v.1 = decide (v ∈ S) :=
  hfr.2.2.1 v

theorem FrameBitsRel.frameL_eq {n : ℕ} {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) (v : Fin n) (c : Fin 3) :
    frameL fr n v.1 c.1 = decide (c ∈ L v) :=
  hfr.2.2.2 v c

/-- Bit-level cardinality `(L v).card` in `fr`. -/
def frameLCard (fr : List Bool) (n v : ℕ) : ℕ :=
  ((List.range 3).filter fun c ↦ frameL fr n v c).length

/-- Bit-level adjacency `w ∈ S ∧ G.Adj v w` in `(adj, fr)`. -/
def frameNbr (adj : List Bool) (fr : List Bool) (n v w : ℕ) : Bool :=
  frameS fr w && adj.getD (v * n + w) false

/-- Bit-level induced degree `(subNeighbors G S v).card`. -/
def frameDeg (adj fr : List Bool) (n v : ℕ) : ℕ :=
  ((List.range n).filter fun w ↦ frameNbr adj fr n v w).length

/-- Bit-level size-`3` induced neighbor count `(subListSizeNeighbors G S L 3 v).card`. -/
def frameNbrs3Count (adj fr : List Bool) (n v : ℕ) : ℕ :=
  ((List.range n).filter fun w ↦ frameNbr adj fr n v w && decide (frameLCard fr n w = 3)).length

/-- Bit-level size-`≤ 2` induced neighbor count `(subListLeTwoNeighbors G S L v).card`. -/
def frameNbrsLe2Count (adj fr : List Bool) (n v : ℕ) : ℕ :=
  ((List.range n).filter fun w ↦ frameNbr adj fr n v w && decide (frameLCard fr n w ≤ 2)).length

lemma frameS_def (fr : List Bool) (v : ℕ) : frameS fr v = fr.getD (1 + v) false := by rfl

lemma frameL_def (fr : List Bool) (n v c : ℕ) :
    frameL fr n v c = fr.getD (1 + n + v * 3 + c) false := by rfl

lemma frameLCard_def (fr : List Bool) (n v : ℕ) :
    frameLCard fr n v = ((List.range 3).filter fun c ↦ frameL fr n v c).length := by rfl

lemma frameNbr_def (adj fr : List Bool) (n v w : ℕ) :
    frameNbr adj fr n v w = (frameS fr w && adj.getD (v * n + w) false) := by rfl

lemma frameDeg_def (adj fr : List Bool) (n v : ℕ) :
    frameDeg adj fr n v = ((List.range n).filter fun w ↦ frameNbr adj fr n v w).length := by rfl

lemma frameNbrs3Count_def (adj fr : List Bool) (n v : ℕ) :
    frameNbrs3Count adj fr n v =
      ((List.range n).filter fun w ↦
        frameNbr adj fr n v w && decide (frameLCard fr n w = 3)).length := by
  rfl

lemma frameNbrsLe2Count_def (adj fr : List Bool) (n v : ℕ) :
    frameNbrsLe2Count adj fr n v =
      ((List.range n).filter fun w ↦
        frameNbr adj fr n v w && decide (frameLCard fr n w ≤ 2)).length := by
  rfl

private lemma filter_range_length_eq_finRange {k : ℕ} (P : ℕ → Bool) (Q : Fin k → Bool)
    (hQP : ∀ v : Fin k, Q v = P v.1) :
    ((List.range k).filter P).length = ((List.finRange k).filter Q).length := by
  rw [← list_map_val_finRange k, list_filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun v _ ↦ (hQP v).symm

theorem frameLCard_eq {n : ℕ} {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) (v : Fin n) :
    frameLCard fr n v.1 = (L v).card := by
  dsimp only [frameLCard]
  rw [filter_range_length_eq_finRange _ (fun c : Fin 3 ↦ decide (c ∈ L v))
    (fun c ↦ (hfr.frameL_eq v c).symm)]
  have hnd : ((List.finRange 3).filter fun c : Fin 3 ↦ decide (c ∈ L v)).Nodup :=
    (List.nodup_finRange 3).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext c; simp

theorem frameNbr_eq {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) (v w : Fin n) :
    frameNbr adj fr n v.1 w.1 = decide (w ∈ subNeighbors G S v) := by
  dsimp only [frameNbr]
  rw [hfr.frameS_eq w, hadj.2 v w]
  classical
  simp only [mem_subNeighbors]
  by_cases h : G.Adj v w
  · simp [decideAdj_eq_true.mpr h, h]
  · simp [Bool.eq_false_iff.mpr (fun hd ↦ h (decideAdj_eq_true.mp hd)), h]

theorem frameDeg_eq {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) (v : Fin n) :
    frameDeg adj fr n v.1 = (subNeighbors G S v).card := by
  dsimp only [frameDeg]
  rw [filter_range_length_eq_finRange _ (fun w ↦ decide (w ∈ subNeighbors G S v))
    (fun w ↦ (frameNbr_eq hadj hfr v w).symm)]
  have hnd : ((List.finRange n).filter fun w ↦ decide (w ∈ subNeighbors G S v)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext w; simp

theorem frameNbrs3Count_eq {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) (v : Fin n) :
    frameNbrs3Count adj fr n v.1 = (subListSizeNeighbors G S L 3 v).card := by
  dsimp only [frameNbrs3Count]
  rw [filter_range_length_eq_finRange _
    (fun w ↦ decide (w ∈ subNeighbors G S v) && decide ((L w).card = 3))
    (fun w ↦ by rw [frameNbr_eq hadj hfr v w, frameLCard_eq hfr w])]
  have hnd : ((List.finRange n).filter fun w ↦
      decide (w ∈ subNeighbors G S v) && decide ((L w).card = 3)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext w
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, Bool.and_eq_true,
    decide_eq_true_eq, true_and, mem_subNeighbors, mem_subListSizeNeighbors]

theorem frameNbrsLe2Count_eq {n : ℕ} {G : SimpleGraph (Fin n)} {adj : List Bool}
    (hadj : AdjBitsRel G adj) {S : Finset (Fin n)} {L : Fin n → Finset (Fin 3)}
    {fr : List Bool} (hfr : FrameBitsRel (some (S, L)) fr) (v : Fin n) :
    frameNbrsLe2Count adj fr n v.1 = (subListLeTwoNeighbors G S L v).card := by
  dsimp only [frameNbrsLe2Count]
  rw [filter_range_length_eq_finRange _
    (fun w ↦ decide (w ∈ subNeighbors G S v) && decide ((L w).card ≤ 2))
    (fun w ↦ by rw [frameNbr_eq hadj hfr v w, frameLCard_eq hfr w])]
  have hnd : ((List.finRange n).filter fun w ↦
      decide (w ∈ subNeighbors G S v) && decide ((L w).card ≤ 2)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1; ext w
  simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, Bool.and_eq_true,
    decide_eq_true_eq, true_and, mem_subNeighbors, mem_subListLeTwoNeighbors]

end BitFrames

end Papers.arxiv_2104_06547
