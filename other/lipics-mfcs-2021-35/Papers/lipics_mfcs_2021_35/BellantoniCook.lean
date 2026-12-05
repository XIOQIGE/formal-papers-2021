module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugo Dal Lago, Reinhard Kahle, and Isabel
   Oitavem, "A Recursion-Theoretic Characterization of the Probabilistic Class PP",
   lipics-mfcs-2021-35, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2021.35. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2021_35.Defs
public import Papers.lipics_mfcs_2021_35.STPCombinators
public import Papers.lipics_mfcs_2021_35.STPSoundness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Option

/-!
# Bellantoni–Cook Characterization (`ST_P = FPTIME`), Remark 4, and Remark 6

This module proves the completeness direction of Bellantoni–Cook's characterization of `FPTIME`
on `Cslib`'s multi-tape Turing machines (`Turing.MultiTapeTM`), establishing:

* **Remark 4(3)** (`remark4_3`): every polynomial-time function `F : (Fin m → Word) → Word`
  admits a term `f ∈ ST_P(1; m)` and a polynomial `q_F : Polynomial ℕ` such that
  `q_F(∑ |w_i|) ≤ |y| → F(w̄) = f(y; w̄)`.
* **Remark 4(1)** (`remark4_1`): every polytime function `F` satisfies `F(x̄; ) ∈ ST_P(m; 0)`.
* **Proposition 3(1) (FPTIME part)** (`STP_eq_FPTIME`): `ST_P(m; 0)` characterizes `FPTIME`.
* `memSTP_boxplus`: `⊞ ∈ ST_P(4; 0)`.
* **Remark 6** (`STPP_subset_STFPSPACE`, `remark6`): `ST_P ⊆ ST_PP ⊆ ST_FPSPACE`, proved via
  Remark 4(2) and Remark 4(3).
-/

public section

namespace Papers.lipics_mfcs_2021_35

open Cslib Turing Turing.MultiTapeTM

/-! ### 2-Bit Cell Encoding and Tape Zippers -/

/-- Encode an optional tape symbol into 2 bits: `none ↦ 00`, `some false ↦ 10`,
`some true ↦ 11`. -/
private def cellBits : Option Bool → Word
  | none => [false, false]
  | some false => [true, false]
  | some true => [true, true]

/-- Push a 2-bit cell onto the top (right end) of a zipper word. -/
private def pushCell (sym : Option Bool) (w : Word) : Word :=
  w ++ cellBits sym

/-- Pop the top 2-bit cell from a zipper word. -/
private def popCell (w : Word) : Word := predW (predW w)

/-- Decode a 2-bit tag (`Fin 4`) to an optional symbol: `0, 1 ↦ none`, `2 ↦ some false`,
`3 ↦ some true`. -/
private def tagToCell (t : Fin 4) : Option Bool :=
  match t.val with
  | 2 => some false
  | 3 => some true
  | _ => none

/-- Read the top 2-bit cell from the right end of a zipper word (empty defaults to `none`). -/
private def readCell (w : Word) : Option Bool :=
  tagToCell (readTag 2 w)

private theorem length_pushCell (sym : Option Bool) (w : Word) :
    (pushCell sym w).length = w.length + 2 := by
  cases sym with
  | none => simp [pushCell, cellBits]
  | some b => cases b <;> simp [pushCell, cellBits]

private theorem popCell_pushCell (sym : Option Bool) (w : Word) :
    popCell (pushCell sym w) = w := by
  cases sym with
  | none => simp [popCell, pushCell, cellBits, predW_eq_dropLast]
  | some b => cases b <;> simp [popCell, pushCell, cellBits, predW_eq_dropLast]

private theorem readCell_pushCell (sym : Option Bool) (w : Word) :
    readCell (pushCell sym w) = sym := by
  have hpush : ∀ (k : Fin (2 ^ 2)), pushTag 2 k w = w ++
      [decide ((k.val / 2) % 2 = 1), decide (k.val % 2 = 1)] := fun k => by
    simp [pushTag_succ, pushTag_zero, List.append_assoc]
  cases sym with
  | none =>
    have h0 : pushCell none w = pushTag 2 ⟨0, by decide⟩ w := by
      rw [hpush]; rfl
    rw [h0, readCell, readTag_pushTag]; rfl
  | some b =>
    cases b
    · have h2 : pushCell (some false) w = pushTag 2 ⟨2, by decide⟩ w := by
        rw [hpush]; rfl
      rw [h2, readCell, readTag_pushTag]; rfl
    · have h3 : pushCell (some true) w = pushTag 2 ⟨3, by decide⟩ w := by
        rw [hpush]; rfl
      rw [h3, readCell, readTag_pushTag]; rfl

private theorem readCell_nil : readCell [] = none := by
  simp [readCell, tagToCell, readTag_nil]

private theorem popCell_nil : popCell [] = [] := rfl

private theorem MemSTP.pushCell_comp {m n : ℕ} (sym : Option Bool) {f : SortedFun m n}
    (hf : MemSTP f) : MemSTP (fun x y => pushCell sym (f x y)) := by
  cases sym with
  | none =>
    have h : (fun x y => pushCell none (f x y)) = fun x y => s0 (s0 (f x y)) := by
      funext x y; simp [pushCell, cellBits, s0_eq_append, List.append_assoc]
    rw [h]; exact s0_comp (s0_comp hf)
  | some b =>
    cases b
    · have h : (fun x y => pushCell (some false) (f x y)) = fun x y => s0 (s1 (f x y)) := by
        funext x y; simp [pushCell, cellBits, s0_eq_append, s1_eq_append, List.append_assoc]
      rw [h]; exact s0_comp (s1_comp hf)
    · have h : (fun x y => pushCell (some true) (f x y)) = fun x y => s1 (s1 (f x y)) := by
        funext x y; simp [pushCell, cellBits, s1_eq_append, List.append_assoc]
      rw [h]; exact s1_comp (s1_comp hf)

private theorem MemSTP.popCell_comp {m n : ℕ} {f : SortedFun m n} (hf : MemSTP f) :
    MemSTP (fun x y => popCell (f x y)) :=
  pred_comp (pred_comp hf)

/-- Cell `n` down from the top of a 2-bit zipper word. -/
private def getCell (w : Word) : ℕ → Option Bool
  | 0 => readCell w
  | n + 1 => getCell (popCell w) n

private theorem getCell_nil (n : ℕ) : getCell [] n = none := by
  induction n with
  | zero => exact readCell_nil
  | succ n ih => simpa [getCell, popCell_nil] using ih

private theorem getCell_pushCell_zero (sym : Option Bool) (w : Word) :
    getCell (pushCell sym w) 0 = sym :=
  readCell_pushCell sym w

private theorem getCell_pushCell_succ (sym : Option Bool) (w : Word) (n : ℕ) :
    getCell (pushCell sym w) (n + 1) = getCell w n := by
  simp [getCell, popCell_pushCell]

/-- Decode a work-tape zipper `(left, right)` at head position `pos` into a tape `ℤ → Option Bool`.
Cells at `i ≥ pos` are stored in `right` (index `i - pos`), and cells at `i < pos` in `left`
(index `pos - 1 - i`). -/
private def zipperTape (left right : Word) (pos : ℤ) (i : ℤ) : Option Bool :=
  if pos ≤ i then getCell right (i - pos).toNat else getCell left (pos - 1 - i).toNat

/-- Update a work-tape zipper `(left, right)` according to write `w` and movement `mv`. -/
private def updateWorkLeft (w : Option (Option Bool)) (mv : SignType)
    (left right : Word) : Word :=
  let top := w.getD (readCell right)
  match mv with
  | .zero => left
  | .pos => pushCell top left
  | .neg => popCell left

private def updateWorkRight (w : Option (Option Bool)) (mv : SignType)
    (left right : Word) : Word :=
  let top := w.getD (readCell right)
  let rTail := popCell right
  match mv with
  | .zero => pushCell top rTail
  | .pos => rTail
  | .neg => pushCell (readCell left) (pushCell top rTail)

private theorem length_updateWork (w : Option (Option Bool)) (mv : SignType)
    (left right : Word) :
    (updateWorkLeft w mv left right).length + (updateWorkRight w mv left right).length ≤
      left.length + right.length + 4 := by
  cases mv with
  | zero =>
    simp [updateWorkLeft, updateWorkRight, length_pushCell, popCell]
    omega
  | pos =>
    simp [updateWorkLeft, updateWorkRight, length_pushCell, popCell]
    omega
  | neg =>
    simp [updateWorkLeft, updateWorkRight, length_pushCell, popCell]
    omega

private theorem zipperTape_updateWork (w : Option (Option Bool)) (mv : SignType)
    (left right : Word) (pos : ℤ) :
    zipperTape (updateWorkLeft w mv left right) (updateWorkRight w mv left right)
      (pos + mv) =
    match w with
    | none => zipperTape left right pos
    | some s => Function.update (zipperTape left right pos) pos s := by
  funext i
  set top := w.getD (readCell right)
  have hrhs :
      (match w with
        | none => zipperTape left right pos
        | some s => Function.update (zipperTape left right pos) pos s) i =
      if i = pos then top else zipperTape left right pos i := by
    cases w with
    | none =>
      by_cases h : i = pos
      · subst h; simp [top, zipperTape, getCell]
      · simp [h]
    | some s =>
      by_cases h : i = pos
      · subst h; simp [top]
      · simp [h]
  rw [hrhs]
  cases mv with
  | zero =>
    simp only [updateWorkLeft, updateWorkRight, SignType.zero_eq_zero, SignType.coe_zero, add_zero,
      zipperTape]
    by_cases hpi : pos ≤ i
    · simp only [hpi, ↓reduceIte]
      by_cases heq : i = pos
      · rcases heq with rfl
        simp [top, getCell_pushCell_zero]
      · have hpos : (i - pos).toNat = (i - pos - 1).toNat + 1 := by omega
        simp only [heq, ↓reduceIte]
        rw [hpos, getCell_pushCell_succ]
        rfl
    · have hne : i ≠ pos := by omega
      simp [hpi, hne]
  | pos =>
    simp only [updateWorkLeft, updateWorkRight, SignType.pos_eq_one, SignType.coe_one, zipperTape]
    by_cases h1 : pos + 1 ≤ i
    · have h0 : pos ≤ i := by omega
      have hne : i ≠ pos := by omega
      have hidx : (i - pos).toNat = (i - (pos + 1)).toNat + 1 := by omega
      simp only [h1, h0, hne, ↓reduceIte]
      rw [hidx]; rfl
    · simp only [h1, ↓reduceIte]
      by_cases heq : i = pos
      · rcases heq with rfl
        have hzero : (i + 1 - 1 - i).toNat = 0 := by omega
        simp only [↓reduceIte, hzero, getCell_pushCell_zero]
        rfl
      · have hnot : ¬ pos ≤ i := by omega
        have hsucc : (pos + 1 - 1 - i).toNat = (pos - 1 - i).toNat + 1 := by omega
        simp only [heq, hnot, ↓reduceIte, hsucc, getCell_pushCell_succ]
  | neg =>
    simp only [updateWorkLeft, updateWorkRight, SignType.neg_eq_neg_one, SignType.coe_neg_one,
      zipperTape]
    by_cases h1 : pos + -1 ≤ i
    · simp only [h1, ↓reduceIte]
      by_cases heq1 : i = pos - 1
      · rcases heq1 with rfl
        have hzero : (pos - 1 - (pos + -1)).toNat = 0 := by omega
        have hnot : ¬ pos ≤ pos - 1 := by omega
        have hne : pos - 1 ≠ pos := by omega
        have hl0 : (pos - 1 - (pos - 1)).toNat = 0 := by omega
        simp only [hne, hnot, ↓reduceIte, hzero, hl0, getCell_pushCell_zero, getCell]
      · by_cases heq0 : i = pos
        · rcases heq0 with rfl
          have hone : (i - (i + -1)).toNat = 1 := by omega
          simp only [↓reduceIte, hone, getCell_pushCell_succ, getCell_pushCell_zero]
          rfl
        · have h0 : pos ≤ i := by omega
          have htwo : (i - (pos + -1)).toNat = (i - pos - 1).toNat + 2 := by omega
          have hsucc : (i - pos).toNat = (i - pos - 1).toNat + 1 := by omega
          simp only [heq0, h0, ↓reduceIte]
          rw [htwo, getCell_pushCell_succ, getCell_pushCell_succ, hsucc]
          rfl
    · have h0 : ¬ pos ≤ i := by omega
      have hne : i ≠ pos := by omega
      have hidx : (pos - 1 - i).toNat = (pos + -1 - 1 - i).toNat + 1 := by omega
      simp only [h1, hne, h0, ↓reduceIte]
      rw [hidx]; rfl

private theorem MemSTP.updateWorkLeft_comp {m n : ℕ} (w : Option (Option Bool)) (mv : SignType)
    {fl fr : SortedFun m n} (hfl : MemSTP fl) (hfr : MemSTP fr) :
    MemSTP (fun x y => updateWorkLeft w mv (fl x y) (fr x y)) := by
  cases mv with
  | zero => exact hfl
  | neg => exact MemSTP.popCell_comp hfl
  | pos =>
    cases w with
    | some sym => exact MemSTP.pushCell_comp sym hfl
    | none =>
      change MemSTP (fun x y => pushCell (tagToCell (readTag 2 (fr x y))) (fl x y))
      exact MemSTP.caseTag 2 hfr (fun t => MemSTP.pushCell_comp (tagToCell t) hfl)

private theorem MemSTP.updateWorkRight_comp {m n : ℕ} (w : Option (Option Bool)) (mv : SignType)
    {fl fr : SortedFun m n} (hfl : MemSTP fl) (hfr : MemSTP fr) :
    MemSTP (fun x y => updateWorkRight w mv (fl x y) (fr x y)) := by
  cases mv with
  | pos => exact MemSTP.popCell_comp hfr
  | zero =>
    cases w with
    | some sym => exact MemSTP.pushCell_comp sym (MemSTP.popCell_comp hfr)
    | none =>
      change MemSTP (fun x y => pushCell (tagToCell (readTag 2 (fr x y))) (popCell (fr x y)))
      exact MemSTP.caseTag 2 hfr (fun t =>
        MemSTP.pushCell_comp (tagToCell t) (MemSTP.popCell_comp hfr))
  | neg =>
    cases w with
    | some sym =>
      change MemSTP (fun x y =>
        pushCell (tagToCell (readTag 2 (fl x y))) (pushCell sym (popCell (fr x y))))
      exact MemSTP.caseTag 2 hfl (fun tl =>
        MemSTP.pushCell_comp (tagToCell tl) (MemSTP.pushCell_comp sym (MemSTP.popCell_comp hfr)))
    | none =>
      change MemSTP (fun x y =>
        pushCell (tagToCell (readTag 2 (fl x y)))
          (pushCell (tagToCell (readTag 2 (fr x y))) (popCell (fr x y))))
      exact MemSTP.caseTag 2 hfl (fun tl =>
        MemSTP.caseTag 2 hfr (fun tr =>
          MemSTP.pushCell_comp (tagToCell tl)
            (MemSTP.pushCell_comp (tagToCell tr) (MemSTP.popCell_comp hfr))))

/-! ### Input-Tape Zipper Encoding -/

/-- Padded input list `[none] ++ input.map some ++ [none]` of length `input.length + 2`. -/
private def paddedInput (input : List Bool) : List (Option Bool) :=
  [none] ++ input.map some ++ [none]

private theorem length_paddedInput (input : List Bool) :
    (paddedInput input).length = input.length + 2 := by
  simp [paddedInput]

private theorem getElem_paddedInput (input : List Bool) (pos : Fin (input.length + 2)) :
    (paddedInput input)[pos.val]'(by rw [length_paddedInput]; exact pos.isLt) =
      if h₁ : pos = 0 then none
      else if h₂ : pos = ⟨input.length + 1, by omega⟩ then none
      else some (input[pos.val - 1]'(by
        have hlt := pos.isLt
        have hn1 : pos.val ≠ 0 := fun h => h₁ (Fin.ext h)
        have hn2 : pos.val ≠ input.length + 1 := fun h => h₂ (Fin.ext h)
        omega)) := by
  by_cases h1 : pos = 0
  · subst h1; simp [paddedInput]
  · by_cases h2 : pos = ⟨input.length + 1, by omega⟩
    · subst h2
      simp only [h1, ↓reduceDIte]
      change (none :: (input.map some ++ [none]))[input.length + 1] = none
      rw [List.getElem_cons_succ, List.getElem_append_right (by simp)]
      simp
    · have hn1 : pos.val ≠ 0 := fun h => h1 (Fin.ext h)
      have hn2 : pos.val ≠ input.length + 1 := fun h => h2 (Fin.ext h)
      have hlt : pos.val - 1 < input.length := by have := pos.isLt; omega
      rcases Nat.exists_eq_succ_of_ne_zero hn1 with ⟨k, hk⟩
      have hklt : k < input.length := by omega
      simp only [h1, h2, ↓reduceDIte]
      change (none :: (input.map some ++ [none]))[pos.val] = some input[pos.val - 1]
      simp only [hk, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp [hklt]), List.getElem_map]
      rfl

/-- Left zipper word of the input tape at position `pos`. -/
private def encodeInputLeft (input : List Bool) (pos : Fin (input.length + 2)) : Word :=
  ((paddedInput input).take pos.val).flatMap cellBits

/-- Right zipper word of the input tape at position `pos` (reversed so current cell is on top). -/
private def encodeInputRight (input : List Bool) (pos : Fin (input.length + 2)) : Word :=
  ((paddedInput input).drop pos.val).reverse.flatMap cellBits

private theorem length_flatMap_cellBits (l : List (Option Bool)) :
    (l.flatMap cellBits).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    cases x with
    | none => simp [cellBits]; omega
    | some b => cases b <;> simp [cellBits] <;> omega

private theorem length_encodeInput (input : List Bool) (pos : Fin (input.length + 2)) :
    (encodeInputLeft input pos).length + (encodeInputRight input pos).length =
      2 * (input.length + 2) := by
  simp only [encodeInputLeft, encodeInputRight, length_flatMap_cellBits, List.length_reverse,
    List.length_take, List.length_drop, length_paddedInput]
  have hlt := pos.isLt
  omega

private theorem encodeInputRight_eq_push (input : List Bool) (pos : Fin (input.length + 2)) :
    encodeInputRight input pos =
      pushCell ((paddedInput input)[pos.val]'(by rw [length_paddedInput]; exact pos.isLt))
        (((paddedInput input).drop (pos.val + 1)).reverse.flatMap cellBits) := by
  have hdrop : (paddedInput input).drop pos.val =
      (paddedInput input)[pos.val]'(by rw [length_paddedInput]; exact pos.isLt) ::
        (paddedInput input).drop (pos.val + 1) :=
    List.drop_eq_getElem_cons (by rw [length_paddedInput]; exact pos.isLt)
  rw [encodeInputRight, hdrop, List.reverse_cons, List.flatMap_append]
  simp [pushCell]

private theorem readCell_encodeInputRight (input : List Bool) (pos : Fin (input.length + 2)) :
    readCell (encodeInputRight input pos) =
      (paddedInput input)[pos.val]'(by rw [length_paddedInput]; exact pos.isLt) := by
  rw [encodeInputRight_eq_push, readCell_pushCell]

private theorem readCell_encodeInputRight_eq_inputSymbol {k : ℕ} {State : Type*}
    {input : List Bool} (cfg : Cfg k Bool State input) :
    readCell (encodeInputRight input cfg.inputPos) = cfg.inputSymbol := by
  rw [readCell_encodeInputRight, getElem_paddedInput]
  by_cases h1 : cfg.inputPos = 0
  · simp only [h1, ↓reduceDIte]
    exact (inputSymbol_eq_none_of_boundary (Or.inl (by simp [h1]))).symm
  · by_cases h2 : cfg.inputPos = ⟨input.length + 1, by omega⟩
    · simp only [h2, ↓reduceDIte]
      exact (inputSymbol_eq_none_of_boundary (Or.inr (by simp [h2]))).symm
    · have hn1 : cfg.inputPos.val ≠ 0 := fun h => h1 (Fin.ext h)
      have hn2 : cfg.inputPos.val ≠ input.length + 1 := fun h => h2 (Fin.ext h)
      have hlt : cfg.inputPos.val - 1 < input.length := by have := cfg.inputPos.isLt; omega
      simp only [h1, h2, ↓reduceDIte]
      exact (inputSymbolInner (cfg.inputPos.val - 1) (by omega) hlt).symm

/-- Update the input-tape zipper `(inLeft, inRight)` on movement `mv`. -/
private def updateInputLeft (mv : SignType) (inLeft inRight : Word) : Word :=
  match mv with
  | .zero => inLeft
  | .pos => condW (popCell inRight) inLeft (pushCell (readCell inRight) inLeft)
      (pushCell (readCell inRight) inLeft)
  | .neg => condW inLeft inLeft (popCell inLeft) (popCell inLeft)

private def updateInputRight (mv : SignType) (inLeft inRight : Word) : Word :=
  match mv with
  | .zero => inRight
  | .pos => condW (popCell inRight) inRight (popCell inRight) (popCell inRight)
  | .neg => condW inLeft inRight (pushCell (readCell inLeft) inRight)
      (pushCell (readCell inLeft) inRight)

private theorem condW_same_nonempty (z a b : Word) :
    condW z a b b = if z = [] then a else b := by
  cases z using List.reverseRecOn with
  | nil => simp
  | append_singleton w' c => rw [condW_append_singleton]; cases c <;> simp

private theorem updateInput_eq (input : List Bool) (pos : Fin (input.length + 2)) (mv : SignType) :
    updateInputLeft mv (encodeInputLeft input pos) (encodeInputRight input pos) =
      encodeInputLeft input (moveInputPos pos mv) ∧
    updateInputRight mv (encodeInputLeft input pos) (encodeInputRight input pos) =
      encodeInputRight input (moveInputPos pos mv) := by
  cases mv with
  | zero => simp [updateInputLeft, updateInputRight]
  | pos =>
    simp only [updateInputLeft, updateInputRight, condW_same_nonempty]
    rw [encodeInputRight_eq_push, popCell_pushCell]
    by_cases hright : pos.val = input.length + 1
    · have hpos : pos = ⟨input.length + 1, Nat.lt_succ_self _⟩ := Fin.ext hright
      clear hright
      subst hpos
      have hdrop : (paddedInput input).drop (input.length + 1 + 1) = [] := by
        rw [List.drop_eq_nil_iff, length_paddedInput]
      simp [hdrop, encodeInputRight_eq_push]
    · have hne : ((paddedInput input).drop (pos.val + 1)).reverse.flatMap cellBits ≠ [] := by
        intro h0
        have hlen := congrArg List.length h0
        rw [length_flatMap_cellBits, List.length_reverse, List.length_drop,
          length_paddedInput, List.length_nil] at hlen
        have := pos.isLt
        omega
      simp only [hne, ↓reduceIte]
      rw [moveInputPos_pos_of_ne_right pos hright]
      constructor
      · rw [readCell_pushCell]
        simp only [encodeInputLeft, pushCell]
        rw [List.take_succ_eq_append_getElem (by rw [length_paddedInput]; exact pos.isLt),
          List.flatMap_append]
        simp
      · rfl
  | neg =>
    simp only [updateInputLeft, updateInputRight, condW_same_nonempty]
    by_cases hleft : pos = 0
    · subst hleft
      simp [encodeInputLeft]
    · have hpos : 0 < pos.val := Nat.pos_of_ne_zero fun h => hleft (Fin.ext h)
      have htake : (paddedInput input).take pos.val =
          (paddedInput input).take (pos.val - 1) ++
            [(paddedInput input)[pos.val - 1]'(by
              rw [length_paddedInput]; have := pos.isLt; omega)] := by
        conv_lhs => rw [show pos.val = (pos.val - 1) + 1 by omega]
        exact List.take_succ_eq_append_getElem (by
          rw [length_paddedInput]; have := pos.isLt; omega)
      have hlEq : encodeInputLeft input pos =
          pushCell
            ((paddedInput input)[pos.val - 1]'(by
              rw [length_paddedInput]; have := pos.isLt; omega))
            (((paddedInput input).take (pos.val - 1)).flatMap cellBits) := by
        rw [encodeInputLeft, htake, List.flatMap_append]
        simp [pushCell]
      have hne : encodeInputLeft input pos ≠ [] := by
        rw [hlEq]
        intro h0
        have := congrArg List.length h0
        rw [length_pushCell, List.length_nil] at this
        omega
      simp only [hne, ↓reduceIte]
      rw [moveInputPos_neg_of_ne_left pos hleft]
      constructor
      · rw [hlEq, popCell_pushCell]; rfl
      · rw [hlEq, readCell_pushCell]
        have hdrop : (paddedInput input).drop (pos.val - 1) =
            (paddedInput input)[pos.val - 1]'(by
              rw [length_paddedInput]; have := pos.isLt; omega) ::
              (paddedInput input).drop pos.val := by
          conv_rhs => arg 2; rw [show pos.val = (pos.val - 1) + 1 by omega]
          exact List.drop_eq_getElem_cons (by rw [length_paddedInput]; have := pos.isLt; omega)
        simp only [encodeInputRight, pushCell]
        rw [hdrop, List.reverse_cons, List.flatMap_append]
        simp

private theorem MemSTP.updateInputLeft_comp {m n : ℕ} (mv : SignType)
    {fl fr : SortedFun m n} (hfl : MemSTP fl) (hfr : MemSTP fr) :
    MemSTP (fun x y => updateInputLeft mv (fl x y) (fr x y)) := by
  cases mv with
  | zero => exact hfl
  | neg =>
    exact MemSTP.cond_comp hfl hfl (MemSTP.popCell_comp hfl) (MemSTP.popCell_comp hfl)
  | pos =>
    have hpush : MemSTP (fun x y => pushCell (readCell (fr x y)) (fl x y)) :=
      MemSTP.caseTag 2 hfr (fun t => MemSTP.pushCell_comp (tagToCell t) hfl)
    exact MemSTP.cond_comp (MemSTP.popCell_comp hfr) hfl hpush hpush

private theorem MemSTP.updateInputRight_comp {m n : ℕ} (mv : SignType)
    {fl fr : SortedFun m n} (hfl : MemSTP fl) (hfr : MemSTP fr) :
    MemSTP (fun x y => updateInputRight mv (fl x y) (fr x y)) := by
  cases mv with
  | zero => exact hfr
  | pos =>
    exact MemSTP.cond_comp (MemSTP.popCell_comp hfr) hfr
      (MemSTP.popCell_comp hfr) (MemSTP.popCell_comp hfr)
  | neg =>
    have hpush : MemSTP (fun x y => pushCell (readCell (fl x y)) (fr x y)) :=
      MemSTP.caseTag 2 hfl (fun t => MemSTP.pushCell_comp (tagToCell t) hfr)
    exact MemSTP.cond_comp hfl hfr hpush hpush

/-! ### Simulating a Multi-Tape Turing Machine in `ST_P(1; m)` (Remark 4(3)) -/

/-- Branch sequentially on the top 2-bit cells of `r` work-tape right-zipper words inside `ST_P`. -/
private theorem MemSTP.caseCells {m n : ℕ} :
    ∀ (r : ℕ) {fw : Fin r → SortedFun m n} (_ : ∀ i, MemSTP (fw i))
      {branch : (Fin r → Option Bool) → SortedFun m n}
      (_ : ∀ syms, MemSTP (branch syms)),
      MemSTP (fun x y => branch (fun i => readCell (fw i x y)) x y)
  | 0, fw, _, branch, hbr => by
    have heq : (fun x y => branch (fun i : Fin 0 => readCell (fw i x y)) x y) =
        branch Fin.elim0 := by
      funext x y; congr 1; funext i; exact i.elim0
    rw [heq]; exact hbr Fin.elim0
  | r + 1, fw, hfw, branch, hbr => by
    have hrec : ∀ t : Fin 4,
        MemSTP (fun x y =>
          branch (Fin.cons (tagToCell t) (fun i : Fin r => readCell (fw i.succ x y))) x y) :=
      fun t => MemSTP.caseCells r (fun i => hfw i.succ)
        (fun syms => hbr (Fin.cons (tagToCell t) syms))
    have htop := MemSTP.caseTag 2 (hfw 0) hrec
    have heq : (fun x y =>
        branch (Fin.cons (tagToCell (readTag 2 (fw 0 x y)))
          (fun i : Fin r => readCell (fw i.succ x y))) x y) =
        fun x y => branch (fun i : Fin (r + 1) => readCell (fw i x y)) x y := by
      funext x y; congr 1; funext i
      refine Fin.cases rfl (fun _ => rfl) i
    exact heq ▸ htop

/-- Representation of a concrete `MultiTapeTM k Bool State` state inside a `(2 * k + 4)`-tuple
of words (state tag, `inLeft`, `inRight`, `output`, and `k` pairs `(workLeft i, workRight i)`). -/
private structure SimTuple (k : ℕ) (State : Type) [Fintype State] where
  state : Option State
  inLeft : Word
  inRight : Word
  output : Word
  workLeft : Fin k → Word
  workRight : Fin k → Word

private def stateBitWidth (State : Type) [Fintype State] : ℕ :=
  Nat.log2 (Fintype.card (Option State) + 1) + 1

private theorem card_lt_two_pow_stateBitWidth (State : Type) [Fintype State] :
    Fintype.card (Option State) < 2 ^ stateBitWidth State :=
  lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.lt_log2_self.le)

private noncomputable def stateToTag {State : Type} [Fintype State] (s : Option State) :
    Fin (2 ^ stateBitWidth State) :=
  ⟨(Fintype.equivFin (Option State) s).val,
    lt_trans (Fintype.equivFin (Option State) s).isLt (card_lt_two_pow_stateBitWidth State)⟩

private noncomputable def tagToState {State : Type} [Fintype State]
    (t : Fin (2 ^ stateBitWidth State)) : Option State :=
  if h : t.val < Fintype.card (Option State) then
    (Fintype.equivFin (Option State)).symm ⟨t.val, h⟩
  else none

private theorem tagToState_stateToTag {State : Type} [Fintype State] (s : Option State) :
    tagToState (stateToTag s) = s := by
  unfold tagToState stateToTag
  simp only [Fin.isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]

private noncomputable def simTupleToVec {k : ℕ} {State : Type} [Fintype State]
    (st : SimTuple k State) : Fin (2 * k + 4) → Word := fun j =>
  if h0 : j.val = 0 then pushTag (stateBitWidth State) (stateToTag st.state) eps
  else if h1 : j.val = 1 then st.inLeft
  else if h2 : j.val = 2 then st.inRight
  else if h3 : j.val = 3 then st.output
  else if (j.val - 4) % 2 = 0 then st.workLeft ⟨(j.val - 4) / 2, by have := j.isLt; omega⟩
  else st.workRight ⟨(j.val - 4) / 2, by have := j.isLt; omega⟩

private noncomputable def encodeSimTuple {k : ℕ} {State : Type} [Fintype State]
    (st : SimTuple k State) : Word :=
  packTuple (simTupleToVec st)

/-- One concrete step on a `SimTuple` matching `tm.step`. -/
private noncomputable def stepSimTuple {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (st : SimTuple k State) : SimTuple k State :=
  match st.state with
  | none => st
  | some q =>
    let act := tm.tr q (readCell st.inRight) (fun i => readCell (st.workRight i))
    { state := act.state
      inLeft := updateInputLeft act.inputTape st.inLeft st.inRight
      inRight := updateInputRight act.inputTape st.inLeft st.inRight
      output := st.output ++ act.output.toList
      workLeft := fun i => updateWorkLeft (act.workTapes i).1 (act.workTapes i).2
        (st.workLeft i) (st.workRight i)
      workRight := fun i => updateWorkRight (act.workTapes i).1 (act.workTapes i).2
        (st.workLeft i) (st.workRight i) }

/-- Invariant relating a `SimTuple` to a `Cfg`. -/
private def SimRel {k : ℕ} {State : Type} [Fintype State] {input : List Bool}
    (st : SimTuple k State) (cfg : Cfg k Bool State input) : Prop :=
  st.state = cfg.state ∧
  st.inLeft = encodeInputLeft input cfg.inputPos ∧
  st.inRight = encodeInputRight input cfg.inputPos ∧
  st.output = cfg.output ∧
  ∀ i : Fin k, zipperTape (st.workLeft i) (st.workRight i) (cfg.workTapePos i) = cfg.workTapes i

private theorem simRel_step {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {input : List Bool}
    {st : SimTuple k State} {cfg : Cfg k Bool State input}
    (h : SimRel st cfg) : SimRel (stepSimTuple tm st) (tm.step cfg) := by
  obtain ⟨hs, hil, hir, hout, hwork⟩ := h
  cases hcs : cfg.state with
  | none =>
    rw [tm.step_of_halt hcs]
    have hst : st.state = none := hs.trans hcs
    simp only [stepSimTuple, hst]
    exact ⟨hs, hil, hir, hout, hwork⟩
  | some q =>
    rw [tm.step_of_state hcs]
    have hst : st.state = some q := hs.trans hcs
    have hinSym : readCell st.inRight = cfg.inputSymbol := by
      rw [hir]; exact readCell_encodeInputRight_eq_inputSymbol cfg
    have hworkSym : (fun i => readCell (st.workRight i)) = cfg.workTapeSymbols := by
      funext i
      have hi := congrFun (hwork i) (cfg.workTapePos i)
      simpa [zipperTape, getCell, Cfg.workTapeSymbols] using hi
    simp only [stepSimTuple, hst, hinSym, hworkSym, Action.apply]
    have hinUpd := updateInput_eq input cfg.inputPos
      (tm.tr q cfg.inputSymbol cfg.workTapeSymbols).inputTape
    refine ⟨rfl, hil ▸ hir ▸ hinUpd.1, hil ▸ hir ▸ hinUpd.2, hout ▸ rfl, fun i => ?_⟩
    dsimp only
    rw [zipperTape_updateWork, hwork i]
    cases ((tm.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes i).1 with
    | none => rfl
    | some s => funext z; simp [Function.update]

private theorem sum_simTupleToVec_length {k : ℕ} {State : Type} [Fintype State]
    (s : SimTuple k State) :
    (∑ j : Fin (2 * k + 4), (simTupleToVec s j).length) =
      stateBitWidth State + s.inLeft.length + s.inRight.length + s.output.length +
      (∑ i : Fin k, (s.workLeft i).length + ∑ i : Fin k, (s.workRight i).length) := by
  rw [Finset.sum_fin_eq_sum_range]
  have hsplit : ∀ r : ℕ, (hr : r ≤ k) →
      (∑ j ∈ Finset.range (2 * r + 4),
        if h : j < 2 * k + 4 then (simTupleToVec s ⟨j, h⟩).length else 0) =
      stateBitWidth State + s.inLeft.length + s.inRight.length + s.output.length +
      (∑ i ∈ Finset.range r, if h : i < k then (s.workLeft ⟨i, h⟩).length else 0) +
      (∑ i ∈ Finset.range r, if h : i < k then (s.workRight ⟨i, h⟩).length else 0) := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [Nat.mul_zero, zero_add, Finset.range_zero, Finset.sum_empty, add_zero]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      have h0 : 0 < 2 * k + 4 := by omega
      have h1 : 1 < 2 * k + 4 := by omega
      have h2 : 2 < 2 * k + 4 := by omega
      have h3 : 3 < 2 * k + 4 := by omega
      simp [h0, h1, h2, h3, simTupleToVec, eps_eq_nil]
    | succ r ih =>
      intro hr
      rw [show 2 * (r + 1) + 4 = (2 * r + 4) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih (by omega),
        Finset.sum_range_succ, Finset.sum_range_succ]
      have hrk : r < k := by omega
      have hLlt : 2 * r + 4 < 2 * k + 4 := by omega
      have hRlt : 2 * r + 4 + 1 < 2 * k + 4 := by omega
      have hL : simTupleToVec s ⟨2 * r + 4, hLlt⟩ = s.workLeft ⟨r, hrk⟩ := by
        simp only [simTupleToVec, show ¬ (2 * r + 4 = 0) by omega,
          show ¬ (2 * r + 4 = 1) by omega, show ¬ (2 * r + 4 = 2) by omega,
          show ¬ (2 * r + 4 = 3) by omega, ↓reduceDIte,
          show (2 * r + 4 - 4) % 2 = 0 by omega, ↓reduceIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      have hR : simTupleToVec s ⟨2 * r + 4 + 1, hRlt⟩ = s.workRight ⟨r, hrk⟩ := by
        simp only [simTupleToVec, show ¬ (2 * r + 4 + 1 = 0) by omega,
          show ¬ (2 * r + 4 + 1 = 1) by omega, show ¬ (2 * r + 4 + 1 = 2) by omega,
          show ¬ (2 * r + 4 + 1 = 3) by omega, ↓reduceDIte,
          show ¬ ((2 * r + 4 + 1 - 4) % 2 = 0) by omega, ↓reduceIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      simp only [hLlt, hRlt, hrk, ↓reduceDIte, hL, hR]
      omega
  have hmain := hsplit k le_rfl
  rw [Finset.sum_fin_eq_sum_range (c := fun i : Fin k => (s.workLeft i).length),
    Finset.sum_fin_eq_sum_range (c := fun i : Fin k => (s.workRight i).length)]
  omega

private theorem length_encodeSimTuple_step_le {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {input : List Bool}
    {st : SimTuple k State} {cfg : Cfg k Bool State input}
    (h : SimRel st cfg) :
    (encodeSimTuple (stepSimTuple tm st)).length ≤
      (encodeSimTuple st).length + 2 * (4 * k + 1) := by
  cases hs : st.state with
  | none =>
    simp [stepSimTuple, hs]
  | some q =>
    have hstep := simRel_step tm h
    have hlen_sum : ∀ s : SimTuple k State,
        (encodeSimTuple s).length =
          2 * (stateBitWidth State + s.inLeft.length + s.inRight.length + s.output.length +
            (∑ i : Fin k, (s.workLeft i).length + ∑ i : Fin k, (s.workRight i).length) +
            (2 * k + 4)) := fun s => by
      rw [encodeSimTuple, length_packTuple, sum_simTupleToVec_length]
    rw [hlen_sum (stepSimTuple tm st), hlen_sum st]
    have hin1 : st.inLeft.length + st.inRight.length = 2 * (input.length + 2) := by
      rw [h.2.1, h.2.2.1]; exact length_encodeInput input cfg.inputPos
    have hin2 : (stepSimTuple tm st).inLeft.length + (stepSimTuple tm st).inRight.length =
        2 * (input.length + 2) := by
      rw [hstep.2.1, hstep.2.2.1]; exact length_encodeInput input (tm.step cfg).inputPos
    have hout_le : (stepSimTuple tm st).output.length ≤ st.output.length + 1 := by
      simp only [stepSimTuple, hs, List.length_append]
      cases (tm.tr q (readCell st.inRight) (fun i => readCell (st.workRight i))).output <;> simp
    have hwork_le :
        (∑ i : Fin k, ((stepSimTuple tm st).workLeft i).length) +
        (∑ i : Fin k, ((stepSimTuple tm st).workRight i).length) ≤
        (∑ i : Fin k, (st.workLeft i).length) +
        (∑ i : Fin k, (st.workRight i).length) + 4 * k := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hterm : ∀ i : Fin k,
          ((stepSimTuple tm st).workLeft i).length + ((stepSimTuple tm st).workRight i).length ≤
            (st.workLeft i).length + (st.workRight i).length + 4 := fun i => by
        simp only [stepSimTuple, hs]
        exact length_updateWork _ _ (st.workLeft i) (st.workRight i)
      calc ∑ i : Fin k, (((stepSimTuple tm st).workLeft i).length +
              ((stepSimTuple tm st).workRight i).length)
          ≤ ∑ i : Fin k, ((st.workLeft i).length + (st.workRight i).length + 4) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = (∑ i : Fin k, ((st.workLeft i).length + (st.workRight i).length)) + 4 * k := by
            rw [Finset.sum_add_distrib]; simp [Nat.mul_comm]
    omega

/-- Irreducible wrapper around `packTupleClock` to prevent `whnf` from unfolding fixed-arity
`packTupleClock (2 * k + 4)` calls during higher-order unification. -/
private irreducible_def simPack (d : ℕ) (c : Word) (u : Fin d → Word) : Word :=
  packTupleClock d c u

private theorem simPack_eq {d : ℕ} {c : Word} {u : Fin d → Word}
    (h : (packTuple u).length ≤ c.length) :
    simPack d c u = packTuple u := by
  rw [simPack_def]
  exact packTupleClock_eq h

private theorem memSTP_simPack_comp {m n d : ℕ}
    {fc : SortedFun m 0} (hfc : MemSTP fc)
    {fv : Fin d → SortedFun m n} (hfv : ∀ j, MemSTP (fv j)) :
    MemSTP (fun x y => simPack d (fc x ![]) (fun j => fv j x y)) := by
  have hpack : MemSTP (m := 1) (n := d) (fun x y => simPack d (x 0) y) := by
    have heq : (fun (x : Fin 1 → Word) (y : Fin d → Word) => simPack d (x 0) y) =
        fun x y => packTupleClock d (x 0) y := by
      funext x y; exact simPack_def d (x 0) y
    rw [heq]
    exact memSTP_packTupleClock d
  exact MemSTP.comp_apply (h := fun x y => simPack d (x 0) y) hpack (fun _ => hfc) hfv

/-- Next-vector builder for a single concrete TM transition on extracted fields. -/
private noncomputable def tmNextVec {k : ℕ} {State : Type} [Fintype State]
    (act : Action k Bool State) (inL inR out : Word) (wL wR : Fin k → Word) :
    Fin (2 * k + 4) → Word := fun j =>
  if h0 : j.val = 0 then pushTag (stateBitWidth State) (stateToTag act.state) eps
  else if h1 : j.val = 1 then updateInputLeft act.inputTape inL inR
  else if h2 : j.val = 2 then updateInputRight act.inputTape inL inR
  else if h3 : j.val = 3 then
    match act.output with
    | none => out
    | some false => s0 out
    | some true => s1 out
  else if (j.val - 4) % 2 = 0 then
    let idx : Fin k := ⟨(j.val - 4) / 2, by have := j.isLt; omega⟩
    updateWorkLeft (act.workTapes idx).1 (act.workTapes idx).2 (wL idx) (wR idx)
  else
    let idx : Fin k := ⟨(j.val - 4) / 2, by have := j.isLt; omega⟩
    updateWorkRight (act.workTapes idx).1 (act.workTapes idx).2 (wL idx) (wR idx)

/-- Clocked single step of `tm` on a packed `SimTuple` inside `ST_P(1; 1)`. -/
private noncomputable def tmStepClock {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (c W : Word) : Word :=
  match tagToState
      (readTag (stateBitWidth State) (extractFieldClock (2 * k + 4) ⟨0, by omega⟩ c W)) with
  | none => W
  | some q =>
    simPack (2 * k + 4) c
      (fun j => tmNextVec
        (tm.tr q
          (tagToCell (readTag 2 (extractFieldClock (2 * k + 4) ⟨2, by omega⟩ c W)))
          (fun i => readCell (extractFieldClock (2 * k + 4) ⟨4 + 2 * i.val + 1, by omega⟩ c W)))
        (extractFieldClock (2 * k + 4) ⟨1, by omega⟩ c W)
        (extractFieldClock (2 * k + 4) ⟨2, by omega⟩ c W)
        (extractFieldClock (2 * k + 4) ⟨3, by omega⟩ c W)
        (fun i => extractFieldClock (2 * k + 4) ⟨4 + 2 * i.val, by omega⟩ c W)
        (fun i => extractFieldClock (2 * k + 4) ⟨4 + 2 * i.val + 1, by omega⟩ c W) j)

private theorem memSTP_tmStepClock {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) :
    MemSTP (m := 1) (n := 1) (fun x y => tmStepClock tm (x 0) (y 0)) := by
  let d := 2 * k + 4
  have hExt : ∀ j : Fin d, MemSTP (m := 1) (n := 1)
      (fun x y => extractFieldClock d j (x 0) (y 0)) := fun j => memSTP_extractFieldClock d j
  unfold tmStepClock
  refine MemSTP.caseTag (stateBitWidth State) (hExt ⟨0, by omega⟩) (branch := fun tSt x y =>
    match tagToState tSt with
    | none => y 0
    | some q =>
      simPack d (x 0)
        (fun j => tmNextVec
          (tm.tr q
            (tagToCell (readTag 2 (extractFieldClock d ⟨2, by omega⟩ (x 0) (y 0))))
            (fun i => readCell (extractFieldClock d ⟨4 + 2 * i.val + 1, by omega⟩ (x 0) (y 0))))
          (extractFieldClock d ⟨1, by omega⟩ (x 0) (y 0))
          (extractFieldClock d ⟨2, by omega⟩ (x 0) (y 0))
          (extractFieldClock d ⟨3, by omega⟩ (x 0) (y 0))
          (fun i => extractFieldClock d ⟨4 + 2 * i.val, by omega⟩ (x 0) (y 0))
          (fun i => extractFieldClock d ⟨4 + 2 * i.val + 1, by omega⟩ (x 0) (y 0)) j))
    (fun tSt => ?_)
  cases hq : tagToState tSt with
  | none =>
    exact MemSTP.projS 0
  | some q =>
    refine MemSTP.caseTag 2 (hExt ⟨2, by omega⟩) (branch := fun tIn x y =>
      simPack d (x 0)
        (fun j => tmNextVec
          (tm.tr q (tagToCell tIn)
            (fun i => readCell (extractFieldClock d ⟨4 + 2 * i.val + 1, by omega⟩ (x 0) (y 0))))
          (extractFieldClock d ⟨1, by omega⟩ (x 0) (y 0))
          (extractFieldClock d ⟨2, by omega⟩ (x 0) (y 0))
          (extractFieldClock d ⟨3, by omega⟩ (x 0) (y 0))
          (fun i => extractFieldClock d ⟨4 + 2 * i.val, by omega⟩ (x 0) (y 0))
          (fun i => extractFieldClock d ⟨4 + 2 * i.val + 1, by omega⟩ (x 0) (y 0)) j))
      (fun tIn => ?_)
    refine MemSTP.caseCells k (fun i => hExt ⟨4 + 2 * i.val + 1, by omega⟩)
      (branch := fun wSyms x y =>
        simPack d (x 0)
          (fun j => tmNextVec (tm.tr q (tagToCell tIn) wSyms)
            (extractFieldClock d ⟨1, by omega⟩ (x 0) (y 0))
            (extractFieldClock d ⟨2, by omega⟩ (x 0) (y 0))
            (extractFieldClock d ⟨3, by omega⟩ (x 0) (y 0))
            (fun i => extractFieldClock d ⟨4 + 2 * i.val, by omega⟩ (x 0) (y 0))
            (fun i => extractFieldClock d ⟨4 + 2 * i.val + 1, by omega⟩ (x 0) (y 0)) j))
      (fun wSyms => ?_)
    let act := tm.tr q (tagToCell tIn) wSyms
    have hVec : ∀ j : Fin d, MemSTP (m := 1) (n := 1) (fun x y =>
        tmNextVec act
          (extractFieldClock d ⟨1, by omega⟩ (x 0) (y 0))
          (extractFieldClock d ⟨2, by omega⟩ (x 0) (y 0))
          (extractFieldClock d ⟨3, by omega⟩ (x 0) (y 0))
          (fun i => extractFieldClock d ⟨4 + 2 * i.val, by omega⟩ (x 0) (y 0))
          (fun i => extractFieldClock d ⟨4 + 2 * i.val + 1, by omega⟩ (x 0) (y 0)) j) := by
      intro j
      unfold tmNextVec
      by_cases h0 : j.val = 0
      · simp only [h0, ↓reduceDIte]; exact MemSTP.const _
      · by_cases h1 : j.val = 1
        · simp only [h1, ↓reduceDIte]
          exact MemSTP.updateInputLeft_comp act.inputTape (hExt ⟨1, by omega⟩) (hExt ⟨2, by omega⟩)
        · by_cases h2 : j.val = 2
          · simp only [h2, ↓reduceDIte]
            exact MemSTP.updateInputRight_comp act.inputTape (hExt ⟨1, by omega⟩)
              (hExt ⟨2, by omega⟩)
          · by_cases h3 : j.val = 3
            · simp only [h3, ↓reduceDIte]
              cases act.output with
              | none => exact hExt ⟨3, by omega⟩
              | some b =>
                cases b
                · exact MemSTP.s0_comp (hExt ⟨3, by omega⟩)
                · exact MemSTP.s1_comp (hExt ⟨3, by omega⟩)
            · by_cases hev : (j.val - 4) % 2 = 0
              · simp only [h0, h1, h2, h3, hev, ↓reduceDIte, ↓reduceIte]
                let idx : Fin k := ⟨(j.val - 4) / 2, by have := j.isLt; omega⟩
                exact MemSTP.updateWorkLeft_comp (act.workTapes idx).1 (act.workTapes idx).2
                  (hExt ⟨4 + 2 * idx.val, by omega⟩) (hExt ⟨4 + 2 * idx.val + 1, by omega⟩)
              · simp only [h0, h1, h2, h3, hev, ↓reduceDIte, ↓reduceIte]
                let idx : Fin k := ⟨(j.val - 4) / 2, by have := j.isLt; omega⟩
                exact MemSTP.updateWorkRight_comp (act.workTapes idx).1 (act.workTapes idx).2
                  (hExt ⟨4 + 2 * idx.val, by omega⟩) (hExt ⟨4 + 2 * idx.val + 1, by omega⟩)
    exact memSTP_simPack_comp (MemSTP.projN 0) hVec

private theorem tmStepClock_encode {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {c : Word} {st : SimTuple k State}
    (h1 : (encodeSimTuple st).length ≤ c.length)
    (h2 : (encodeSimTuple (stepSimTuple tm st)).length ≤ c.length) :
    tmStepClock tm c (encodeSimTuple st) = encodeSimTuple (stepSimTuple tm st) := by
  unfold tmStepClock
  have hext : ∀ j : Fin (2 * k + 4),
      extractFieldClock (2 * k + 4) j c (encodeSimTuple st) = simTupleToVec st j := fun j =>
    extractFieldClock_packTuple j h1
  have hst0 : simTupleToVec st ⟨0, by omega⟩ =
      pushTag (stateBitWidth State) (stateToTag st.state) eps := by
    simp [simTupleToVec]
  rw [hext ⟨0, by omega⟩, hst0, readTag_pushTag, tagToState_stateToTag]
  cases hs : st.state with
  | none =>
    simp [stepSimTuple, hs]
  | some q =>
    have h1eq : simTupleToVec st ⟨1, by omega⟩ = st.inLeft := by simp [simTupleToVec]
    have h2eq : simTupleToVec st ⟨2, by omega⟩ = st.inRight := by simp [simTupleToVec]
    have h3eq : simTupleToVec st ⟨3, by omega⟩ = st.output := by simp [simTupleToVec]
    have hLeq : ∀ i : Fin k, simTupleToVec st ⟨4 + 2 * i.val, by omega⟩ = st.workLeft i :=
      fun i => by
      simp only [simTupleToVec, show ¬ (4 + 2 * i.val = 0) by omega,
        show ¬ (4 + 2 * i.val = 1) by omega, show ¬ (4 + 2 * i.val = 2) by omega,
        show ¬ (4 + 2 * i.val = 3) by omega, ↓reduceDIte,
        show (4 + 2 * i.val - 4) % 2 = 0 by omega, ↓reduceIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    have hReq : ∀ i : Fin k, simTupleToVec st ⟨4 + 2 * i.val + 1, by omega⟩ = st.workRight i :=
      fun i => by
        simp only [simTupleToVec, show ¬ (4 + 2 * i.val + 1 = 0) by omega,
          show ¬ (4 + 2 * i.val + 1 = 1) by omega, show ¬ (4 + 2 * i.val + 1 = 2) by omega,
          show ¬ (4 + 2 * i.val + 1 = 3) by omega, ↓reduceDIte,
          show ¬ ((4 + 2 * i.val + 1 - 4) % 2 = 0) by omega, ↓reduceIte]
        congr 1; exact Fin.ext (by dsimp; omega)
    simp only [hext, h1eq, h2eq, h3eq, hLeq, hReq]
    have hvec_eq :
        (fun j => tmNextVec
          (tm.tr q (tagToCell (readTag 2 st.inRight)) (fun i => readCell (st.workRight i)))
          st.inLeft st.inRight st.output st.workLeft st.workRight j) =
        simTupleToVec (stepSimTuple tm st) := by
      funext j
      simp only [tmNextVec, simTupleToVec, stepSimTuple, hs, readCell]
      split_ifs
      · rfl
      · rfl
      · rfl
      · cases (tm.tr q (tagToCell (readTag 2 st.inRight))
            (fun i => tagToCell (readTag 2 (st.workRight i)))).output with
        | none => simp
        | some b => cases b <;> rfl
      · rfl
      · rfl
    rw [hvec_eq]
    exact simPack_eq h2

/-- Initial `SimTuple` for `tm` on `input`. -/
private noncomputable def initSimTuple {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (input : List Bool) : SimTuple k State where
  state := some tm.q₀
  inLeft := [false, false]
  inRight := [false, false] ++ encodeTokenWord input.reverse
  output := []
  workLeft := fun _ => []
  workRight := fun _ => []

private theorem flatMap_cellBits_some (l : Word) :
    l.flatMap (fun b => cellBits (some b)) = encodeTokenWord l := by
  rw [encodeTokenWord_eq_flatMap]
  congr 1; funext b; cases b <;> rfl

private theorem simRel_init {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (input : List Bool) :
    SimRel (initSimTuple tm input) (tm.initCfg input) := by
  have h1pos : ((1 : Fin (input.length + 2)) : ℕ) = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < input.length + 2)]
  have hinL : encodeInputLeft input 1 = [false, false] := by
    simp [encodeInputLeft, paddedInput, cellBits]
  have hinR : encodeInputRight input 1 = [false, false] ++ encodeTokenWord input.reverse := by
    simp only [encodeInputRight, paddedInput, h1pos, List.cons_append,
      List.drop_succ_cons, List.drop_zero, List.reverse_append, List.reverse_singleton,
      List.flatMap_cons, List.nil_append, cellBits]
    congr 1
    rw [List.map_reverse.symm, List.flatMap_map]
    exact congrArg (false :: ·) (flatMap_cellBits_some input.reverse)
  refine ⟨rfl, hinL.symm, hinR.symm, rfl, fun i => ?_⟩
  funext z
  simp [initSimTuple, MultiTapeNTM.initCfg, Cfg.init, zipperTape, getCell_nil]

private theorem length_encodeSimTuple_init {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (input : List Bool) :
    (encodeSimTuple (initSimTuple tm input)).length =
      2 * (stateBitWidth State + 2 * input.length + 4 + (2 * k + 4)) := by
  rw [encodeSimTuple, length_packTuple, sum_simTupleToVec_length]
  simp [initSimTuple]
  omega

/-- Clocked builder for `encodeSimTuple (initSimTuple tm input)` inside `ST_P(1; 1)`. -/
private noncomputable def initSimClock {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (c input : Word) : Word :=
  simPack (2 * k + 4) c (fun j : Fin (2 * k + 4) =>
    if j.val = 0 then pushTag (stateBitWidth State) (stateToTag (some tm.q₀)) eps
    else if j.val = 1 then [false, false]
    else if j.val = 2 then appendClock c [false, false] (encodeTokenRevClock c input)
    else eps)

private theorem memSTP_initSimClock {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) :
    MemSTP (m := 1) (n := 1) (fun x y => initSimClock tm (x 0) (y 0)) := by
  unfold initSimClock
  refine memSTP_simPack_comp (MemSTP.projN 0) (fun j => ?_)
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceIte]; exact MemSTP.const _
  · by_cases h1 : j.val = 1
    · simp only [h1, ↓reduceIte]; exact MemSTP.const _
    · by_cases h2 : j.val = 2
      · simp only [h2, ↓reduceIte]
        exact MemSTP.comp1_2 (h := appendClock) memSTP_appendClock (MemSTP.projN 0)
          (MemSTP.const [false, false]) memSTP_encodeTokenRevClock
      · simp only [h0, h1, h2, ↓reduceIte]; exact MemSTP.const_eps

private theorem initSimClock_eq {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) {c input : Word}
    (h : (encodeSimTuple (initSimTuple tm input)).length ≤ c.length) :
    initSimClock tm c input = encodeSimTuple (initSimTuple tm input) := by
  have hlen := length_encodeSimTuple_init tm input
  have hin : input.length ≤ c.length := by omega
  have htok : (encodeTokenWord input.reverse).length ≤ c.length := by
    rw [length_encodeTokenWord, List.length_reverse]; omega
  have hrev : encodeTokenRevClock c input = encodeTokenWord input.reverse := by
    rw [encodeTokenRevClock_eq_prefix, show input.length - c.length = 0 by omega, List.drop_zero]
    rfl
  unfold initSimClock
  have hvec :
      (fun j : Fin (2 * k + 4) =>
        if j.val = 0 then pushTag (stateBitWidth State) (stateToTag (some tm.q₀)) eps
        else if j.val = 1 then [false, false]
        else if j.val = 2 then appendClock c [false, false] (encodeTokenRevClock c input)
        else eps) =
      simTupleToVec (initSimTuple tm input) := by
    funext j
    simp only [simTupleToVec, initSimTuple]
    by_cases h0 : j.val = 0
    · simp [h0]
    · by_cases h1 : j.val = 1
      · simp [h1]
      · by_cases h2 : j.val = 2
        · simp [h2, hrev, appendClock_eq htok]
        · by_cases h3 : j.val = 3
          · simp [h3, eps_eq_nil]
          · by_cases hev : (j.val - 4) % 2 = 0 <;> simp [h0, h1, h2, h3, hev, eps_eq_nil]
  rw [hvec]
  exact simPack_eq h

/-- Iterate `tmStepClock` `|t|` times using `SR` on `t` with clock `c`. -/
private noncomputable irreducible_def runTMClock {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (t c W : Word) : Word :=
  recNotation (m := 1) (n := 1) (fun _ _ ys => ys 0)
    (fun _ xs _ acc => tmStepClock tm (xs 0) acc) t ![c] ![W]

private theorem memSTP_runTMClock {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) :
    MemSTP (m := 2) (n := 1) (fun x y => runTMClock tm (x 0) (x 1) (y 0)) := by
  have heq : (fun (x : Fin 2 → Word) (y : Fin 1 → Word) => runTMClock tm (x 0) (x 1) (y 0)) =
      fun x y => recNotation (m := 1) (n := 1) (fun _ _ ys => ys 0)
        (fun _ xs _ acc => tmStepClock tm (xs 0) acc) (x 0) (fun i => x i.succ) y := by
    funext x y
    rw [runTMClock_def]
    have hxs : (fun i : Fin 1 => x i.succ) = ![x 1] := funext fun i => by fin_cases i; rfl
    have hy : y = ![y 0] := funext fun j => by fin_cases j; rfl
    rw [hxs, ← hy]
  rw [heq]
  refine MemSTP.srec_apply (MemSTP.projS 0) ?_
  have hstep := MemSTP.comp1_1 (h := tmStepClock tm) (memSTP_tmStepClock tm)
    (MemSTP.projN (m := 2) (n := 0) (0 : Fin 1).succ)
    (MemSTP.projS (m := 2) (n := 2) (Fin.last 1))
  exact hstep

private theorem runTMClock_eq_iterate {k : ℕ} {State : Type} [Fintype State]
    (tm : MultiTapeTM k Bool State) (t c : Word) (st₀ : SimTuple k State)
    (hbound : ∀ i ≤ t.length, (encodeSimTuple ((stepSimTuple tm)^[i] st₀)).length ≤ c.length) :
    runTMClock tm t c (encodeSimTuple st₀) =
      encodeSimTuple ((stepSimTuple tm)^[t.length] st₀) := by
  rw [runTMClock_def]
  induction t using List.reverseRecOn with
  | nil => simp
  | append_singleton t' b ih =>
    simp only [recNotation_append_singleton, Matrix.cons_val_zero, List.length_append,
      List.length_singleton]
    rw [ih (fun i hi => hbound i (by simp; omega))]
    rw [Function.iterate_succ_apply']
    exact tmStepClock_encode tm (hbound t'.length (by simp))
      (by simpa [Function.iterate_succ_apply'] using hbound (t'.length + 1) (by simp))

private theorem length_encPi_bits_eq {m : ℕ} (w : Fin m → Word) :
    (encPi encBits w).length = 2 * (∑ i : Fin m, (w i).length) + m := by
  rw [encPi_apply]
  have hlist : ∀ l : List Word,
      (encList encBits l).length = 2 * (l.map List.length).sum + l.length := by
    intro l
    induction l with
    | nil => simp [encList_nil]
    | cons a as ih =>
      simp only [encList_cons, encBits_apply, List.length_append, List.map_cons, List.sum_cons,
        List.length_cons, ih]
      have hf : (frame a).length = 2 * a.length + 1 := by
        induction a with
        | nil => rfl
        | cons b bs ihb => simp [frame]; omega
      omega
  rw [hlist, List.map_ofFn, List.length_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp (Fintype.equivFin (Fin m)).symm (fun i : Fin m => (w i).length),
    Fintype.card_fin]

private irreducible_def simExtract (d : ℕ) (j : Fin d) (c w : Word) : Word :=
  extractFieldClock d j c w

private theorem memSTP_simExtract (d : ℕ) (j : Fin d) :
    MemSTP (m := 1) (n := 1) (fun x y => simExtract d j (x 0) (y 0)) := by
  have heq : (fun (x : Fin 1 → Word) (y : Fin 1 → Word) => simExtract d j (x 0) (y 0)) =
      fun x y => extractFieldClock d j (x 0) (y 0) := by
    funext x y; exact simExtract_def d j (x 0) (y 0)
  rw [heq]
  exact memSTP_extractFieldClock d j

/-- **Remark 4(3)** (Bellantoni–Cook clocked simulation): for any polynomial-time function
`F : (Fin m → Word) → Word`, there exist `f ∈ ST_P(1; m)` and a polynomial `q_F : Polynomial ℕ`
such that for all `w̄` and `y`, `q_F(∑ |w_i|) ≤ |y| → F(w̄) = f(y; w̄)`. -/
theorem remark4_3 {m : ℕ} {F : (Fin m → Word) → Word}
    (hF : ComputableInPolyTime F (encPi encBits) encBits) :
    ∃ (f : SortedFun 1 m) (q : Polynomial ℕ), MemSTP f ∧
      ∀ (w : Fin m → Word) (y : Word),
        q.eval (∑ i : Fin m, (w i).length) ≤ y.length → F w = f (fun _ => y) w := by
  classical
  obtain ⟨t, s, ht, _, k, State, hfin, tm, htm⟩ := hF
  have : Fintype State := Fintype.ofFinite State
  obtain ⟨ct, dt, hct⟩ := polynomiallyBounded_iff_le.mp ht
  -- Build the `ST_P(1; m)` simulator: `y` serves as both step count and configuration clock.
  let d := 2 * k + 4
  let idx3 : Fin d := ⟨3, by omega⟩
  let sim : SortedFun 1 m := fun y w =>
    simExtract d idx3 (y 0)
      (runTMClock tm (y 0) (y 0) (initSimClock tm (y 0) (encPiClock m (y 0) w)))
  have hsim : MemSTP sim := by
    have hInit : MemSTP (m := 1) (n := m)
        (fun y w => initSimClock tm (y 0) (encPiClock m (y 0) w)) :=
      MemSTP.comp1_1 (h := initSimClock tm) (memSTP_initSimClock tm)
        (MemSTP.projN 0) (memSTP_encPiClock m)
    have hRun : MemSTP (m := 1) (n := m)
        (fun y w => runTMClock tm (y 0) (y 0) (initSimClock tm (y 0) (encPiClock m (y 0) w))) :=
      MemSTP.comp_apply (h := fun x y => runTMClock tm (x 0) (x 1) (y 0))
        (memSTP_runTMClock tm) (fun _ => MemSTP.projN 0) (fun _ => hInit)
    exact MemSTP.comp1_1 (h := simExtract d idx3)
      (memSTP_simExtract d idx3) (MemSTP.projN 0) hRun
  -- Construct polynomial `q` dominating both running time `T` and maximum encoded config length.
  let lenPoly : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C (m + 1)
  let timePoly : Polynomial ℕ := Polynomial.C ct * lenPoly ^ dt
  let q : Polynomial ℕ :=
    Polynomial.C (2 * (4 * k + 1) + 1) * timePoly +
    Polynomial.C 4 * lenPoly +
    Polynomial.C (2 * (stateBitWidth State + 4 + (2 * k + 4)))
  refine ⟨sim, q, hsim, fun w y hy => ?_⟩
  let input := encPi encBits w
  have hInLen : input.length = 2 * (∑ i : Fin m, (w i).length) + m := length_encPi_bits_eq w
  have hLenEval : lenPoly.eval (∑ i : Fin m, (w i).length) = input.length + 1 := by
    simp [lenPoly, hInLen]; omega
  have hTimeEval : timePoly.eval (∑ i : Fin m, (w i).length) = ct * (input.length + 1) ^ dt := by
    simp [timePoly, hLenEval]
  have hT_le : t input.length ≤ timePoly.eval (∑ i : Fin m, (w i).length) := by
    rw [hTimeEval]; exact hct input.length
  have hq_eval : q.eval (∑ i : Fin m, (w i).length) =
      (2 * (4 * k + 1) + 1) * timePoly.eval (∑ i : Fin m, (w i).length) +
      4 * (input.length + 1) + 2 * (stateBitWidth State + 4 + (2 * k + 4)) := by
    simp [q, hLenEval]
  have hy_ge : (2 * (4 * k + 1) + 1) * t input.length + 4 * (input.length + 1) +
      2 * (stateBitWidth State + 4 + (2 * k + 4)) ≤ y.length := by
    have hmul : (2 * (4 * k + 1) + 1) * t input.length ≤
        (2 * (4 * k + 1) + 1) * timePoly.eval (∑ i : Fin m, (w i).length) :=
      Nat.mul_le_mul_left _ hT_le
    omega
  -- `tm` halts within `T := t input.length` steps with output `F w`.
  set T := t input.length
  obtain ⟨p, hpHead, hpHalt, hpOut, hpLen, _⟩ :=
    computesInTimeAndSpace_iff_exists_runPath.mp (htm w)
  have hRunAtLen : tm.runFrom (tm.initCfg input) p.length = p.last := by
    rw [← hpHead, runPath_last_eq_runFrom]
  have hHaltT : (tm.runFrom (tm.initCfg input) T).state = none := by
    rw [tm.runFrom_eq_of_halt (tm.initCfg input) hpLen (hRunAtLen ▸ hpHalt), hRunAtLen]
    exact hpHalt
  have hOutT : (tm.runFrom (tm.initCfg input) T).output = F w := by
    rw [tm.runFrom_eq_of_halt (tm.initCfg input) hpLen (hRunAtLen ▸ hpHalt), hRunAtLen]
    simpa [encBits_apply] using hpOut
  -- Relating `stepSimTuple^[i]` to `tm.runFrom` for all `i`.
  have hSimRel : ∀ i : ℕ, SimRel ((stepSimTuple tm)^[i] (initSimTuple tm input))
      (tm.runFrom (tm.initCfg input) i) := by
    intro i
    induction i with
    | zero => exact simRel_init tm input
    | succ i ih =>
      rw [Function.iterate_succ_apply', MultiTapeTM.runFrom, Function.iterate_succ_apply']
      exact simRel_step tm ih
  -- Since `tm` is halted at `T`, `stepSimTuple^[i]` freezes for `i ≥ T`.
  have hFreeze : ∀ i : ℕ, T ≤ i →
      (stepSimTuple tm)^[i] (initSimTuple tm input) =
        (stepSimTuple tm)^[T] (initSimTuple tm input) := by
    intro i hi
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
    induction r with
    | zero => simp
    | succ r ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih (by omega)]
      have hst : ((stepSimTuple tm)^[T] (initSimTuple tm input)).state = none :=
        (hSimRel T).1.trans hHaltT
      simp [stepSimTuple, hst]
  -- Length bound for all `i ≤ T`, hence all `i`.
  have hLenStep : ∀ i ≤ T,
      (encodeSimTuple ((stepSimTuple tm)^[i] (initSimTuple tm input))).length ≤
        (encodeSimTuple (initSimTuple tm input)).length + i * (2 * (4 * k + 1)) := by
    intro i _
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have h1 := length_encodeSimTuple_step_le tm (hSimRel i)
      have h2 := ih (by omega)
      rw [Nat.add_mul, Nat.one_mul]
      omega
  have hMulSplit : (2 * (4 * k + 1)) * T + T = (2 * (4 * k + 1) + 1) * T := by
    rw [Nat.add_mul, Nat.one_mul]
  have hLenAll : ∀ i : ℕ,
      (encodeSimTuple ((stepSimTuple tm)^[i] (initSimTuple tm input))).length ≤ y.length := by
    intro i
    by_cases hi : i ≤ T
    · have h1 := hLenStep i hi
      have h0 := length_encodeSimTuple_init tm input
      have hmul : i * (2 * (4 * k + 1)) ≤ T * (2 * (4 * k + 1)) := Nat.mul_le_mul_right _ hi
      rw [Nat.mul_comm T (2 * (4 * k + 1))] at hmul
      omega
    · rw [hFreeze i (by omega)]
      have h1 := hLenStep T le_rfl
      have h0 := length_encodeSimTuple_init tm input
      rw [Nat.mul_comm T (2 * (4 * k + 1))] at h1
      omega
  -- Evaluate `sim (fun _ => y) w`.
  dsimp only [sim]
  rw [simExtract_def, encPiClock_eq (by change input.length ≤ y.length; omega),
    initSimClock_eq tm (hLenAll 0),
    runTMClock_eq_iterate tm y y (initSimTuple tm input) (fun i _ => hLenAll i),
    encodeSimTuple, extractFieldClock_packTuple idx3 (hLenAll y.length)]
  have h3 : simTupleToVec ((stepSimTuple tm)^[y.length] (initSimTuple tm input)) idx3 =
      ((stepSimTuple tm)^[y.length] (initSimTuple tm input)).output := by
    simp [simTupleToVec, idx3]
  rw [h3, hFreeze y.length (by omega), (hSimRel T).2.2.2.1, hOutT]

/-- **Remark 4(1)**: every polynomial-time function `F : (Fin m → Word) → Word` belongs to
`ST_P(m; 0)`. -/
theorem remark4_1 {m : ℕ} {F : (Fin m → Word) → Word}
    (hF : ComputableInPolyTime F (encPi encBits) encBits) :
    MemSTP (m := m) (n := 0) (fun x _ => F x) := by
  obtain ⟨f, q, hf, hfq⟩ := remark4_3 hF
  obtain ⟨t, ht, htlen⟩ := remark4_2_poly (m := m) q
  have hcomp : MemSTP (m := m) (n := 0) (fun x _ => f (fun _ => t x ![]) x) :=
    MemSTP.comp_apply hf (fun _ => ht) (fun j => MemSTP.projN j)
  have heq : (fun (x : Fin m → Word) (_ : Fin 0 → Word) => f (fun _ => t x ![]) x) =
      fun x _ => F x := by
    funext x _
    exact (hfq x (t x ![]) (htlen x).ge).symm
  exact heq ▸ hcomp

/-- **Proposition 3(1) (Bellantoni–Cook 1992)**: `ST_P` characterizes `FPTIME`. -/
theorem STP_eq_FPTIME (m : ℕ) :
    {F : (Fin m → Word) → Word | (fun x _ => F x) ∈ STP m 0} =
      {F : (Fin m → Word) → Word | ComputableInPolyTime F (encPi encBits) encBits} := by
  ext F
  exact ⟨fun h => h.computableInPolyTime_normal, fun h => remark4_1 h⟩

/-- The fixed tree-recursion step function `⊞` belongs to `ST_P(4; 0)` (Section 3.1). -/
theorem memSTP_boxplus :
    MemSTP (m := 4) (n := 0) (fun x _ => boxplus (x 0) (x 1) (x 2) (x 3)) :=
  remark4_1 computableInPolyTime_boxplus

/-! ### Remark 6: `ST_P ⊆ ST_PP ⊆ ST_FPSPACE` -/

/-- Second inclusion of **Remark 6**: `ST_PP ⊆ ST_FPSPACE`, proved using Remark 4(2) and
Remark 4(3) just as in Section 3.2. -/
theorem STPP_subset_STFPSPACE (m n : ℕ) : STPP m n ⊆ STFPSPACE m n := by
  intro f hf
  induction hf with
  | of_stp h => exact STP_subset_STFPSPACE _ _ h
  | compP _ hr hs ihh =>
    exact .comp ihh (fun i => STP_subset_STFPSPACE _ _ (hr i))
      (fun j => STP_subset_STFPSPACE _ _ (hs j))
  | @trBoxplus m g hg =>
    -- Obtain `boxHat ∈ ST_P(1; 4)` and polynomial `qBox` for `boxplus` via Remark 4(3).
    obtain ⟨boxHat, qBox, hBoxHat, hBoxSpec⟩ := remark4_3 computableInPolyTime_boxplus
    obtain ⟨pg, hpg⟩ := hg.polymax
    -- Bound the sum of lengths of `(p', z', w0, w1)` at every node in the tree of `(p, z, x̄)`.
    let rPoly : Polynomial ℕ :=
      Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * pg + Polynomial.C 8
    let clockPoly : Polynomial ℕ := qBox.comp rPoly
    obtain ⟨L, hL, hLlen⟩ := remark4_2_poly (m := m + 2) clockPoly
    -- Build `F_aux(p, z, x̄, y_clock; )` via `STR` using `boxHat(y_clock; p, z, l, r)` as step.
    let gAux : SortedFun (m + 3) 0 :=
      fun x _ => g (fun i => x i.castSucc) ![]
    have hgAux : MemSTFPSPACE gAux := by
      have heq : (fun x (y : Fin 0 → Word) => g (x ∘ Fin.castSucc) (y ∘ Fin.elim0)) = gAux := by
        funext x y
        dsimp only [gAux, Function.comp]
        congr 1
        funext i; exact i.elim0
      exact STP_subset_STFPSPACE _ _ (heq ▸ MemSTP.reindex hg Fin.castSucc Fin.elim0)
    let hAux : SortedFun (m + 3) 2 :=
      fun x y => boxHat (fun _ => x (Fin.last (m + 2))) ![x 0, x 1, y 0, y 1]
    have hhAux : MemSTFPSPACE hAux := by
      have hstp : MemSTP hAux := by
        refine MemSTP.comp_apply hBoxHat (fun _ => MemSTP.projN (Fin.last (m + 2))) (fun j => ?_)
        fin_cases j
        · exact MemSTP.projN 0
        · exact MemSTP.projN 1
        · exact MemSTP.projS 0
        · exact MemSTP.projS 1
      exact STP_subset_STFPSPACE _ _ hstp
    have hTR : MemSTFPSPACE (sortedTreeRec gAux hAux) := .treeRec hgAux hhAux
    -- Substitute `y_clock := L(p, z, x̄; )` via `SC`.
    let rSub : Fin (m + 3) → SortedFun (m + 2) 0 :=
      Fin.snoc (fun i : Fin (m + 2) => fun x _ => x i) L
    have hrSub : ∀ i, MemSTFPSPACE (rSub i) := fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · dsimp only [rSub]
        rw [Fin.snoc_last]
        exact STP_subset_STFPSPACE _ _ hL
      · dsimp only [rSub]
        rw [Fin.snoc_castSucc]
        exact MemSTFPSPACE.of_initial (.projNormal j)
    have hComp : MemSTFPSPACE (m := m + 2) (n := 0)
        (sortedComp (n := 0) (sortedTreeRec gAux hAux) rSub Fin.elim0) :=
      .comp hTR hrSub (fun j => j.elim0)
    -- Prove extensional equality with `treeRecBoxplus g`.
    have heq : sortedComp (sortedTreeRec gAux hAux) rSub Fin.elim0 = treeRecBoxplus g := by
      funext x y
      have hy : y = ![] := funext fun j => j.elim0
      subst hy
      set p0 := x 0
      set z0 := x 1
      set xs : Fin m → Word := fun i => x i.succ.succ
      set S : ℕ := ∑ i : Fin (m + 2), (x i).length
      have hS_eq : S = p0.length + z0.length + ∑ i : Fin m, (xs i).length := by
        dsimp only [S, p0, z0, xs]
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        have h1 : (Fin.succ 0 : Fin (m + 2)) = 1 := rfl
        rw [h1]
        omega
      have hClockLen : (L x ![]).length = qBox.eval (rPoly.eval S) := by
        rw [hLlen x, Polynomial.eval_comp]
      -- Length bound on every node output `treeRecBoxplus g (p', z', xs)` with `|p'| + |z'| ≤ S`.
      have hNodeLen : ∀ (p' z' : Word),
          p'.length + z'.length + ∑ i : Fin m, (xs i).length = S →
          (treeRecBoxplus g (Fin.cons p' (Fin.cons z' xs)) ![]).length ≤
            pg.eval S + z'.length + 3 := by
        intro p' z' hsum
        by_cases hz' : z' = []
        · subst hz'
          rw [treeRecBoxplus_nil]
          have h1 := hpg (Fin.cons p' (Fin.cons [] xs)) ![]
          have hsum' : (∑ i : Fin (m + 2),
              ((Fin.cons p' (Fin.cons [] xs) : Fin (m + 2) → Word) i).length) = S := by
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
            simpa [Nat.add_assoc] using hsum
          rw [hsum'] at h1
          simp only [Finset.univ_eq_empty, Finset.sup_empty, bot_eq_zero, add_zero] at h1
          omega
        · by_cases hp' : p' = []
          · subst hp'
            rw [treeRecBoxplus_nil_eq g xs hz']
            split_ifs <;> simp
          · rw [treeRecBoxplus_eq_natToWord_of_ne_nil g xs hp' hz']
            have hcnt : Cslib.Complexity.acceptCount
                (fun w : (Word × (Fin m → Word)) × Word =>
                  lastBit (g (Fin.cons (w.1.1 ++ w.2) (Fin.cons [] w.1.2)) ![]))
                (p', xs) z'.length ≤ 2 ^ z'.length := Cslib.Complexity.acceptCount_le_two_pow
            have hlt : 2 * Cslib.Complexity.acceptCount
                (fun w : (Word × (Fin m → Word)) × Word =>
                  lastBit (g (Fin.cons (w.1.1 ++ w.2) (Fin.cons [] w.1.2)) ![]))
                (p', xs) z'.length < 2 ^ (z'.length + 2) := by
              have hpos := Nat.two_pow_pos z'.length
              rw [Nat.pow_succ, Nat.pow_succ]; omega
            have hlen := length_natToWord_of_lt_two_pow (by omega : 1 ≤ z'.length + 2) hlt
            omega
      -- Induction over the recursion tree showing `sortedTreeRec gAux hAux` agrees with `TR[⊞]`.
      have hTree : ∀ (z' p' : Word),
          p'.length + z'.length + ∑ i : Fin m, (xs i).length = S →
          sortedTreeRec gAux hAux
              (Fin.cons p' (Fin.cons z' (Fin.snoc xs (L x ![])))) ![] =
            treeRecBoxplus g (Fin.cons p' (Fin.cons z' xs)) ![] := by
        intro z'
        induction z' using List.reverseRecOn with
        | nil =>
          intro p' _
          rw [sortedTreeRec_nil, treeRecBoxplus_nil]
          dsimp only [gAux]
          congr 1
          funext i
          refine Fin.cases rfl (fun j => ?_) i
          refine Fin.cases rfl (fun r => ?_) j
          simp [Fin.snoc_castSucc]
        | append_singleton z' b ih =>
          intro p' hsum
          rw [sortedTreeRec_append_singleton, treeRecBoxplus_append_singleton]
          have hsumL : (p' ++ [false]).length + z'.length + ∑ i : Fin m, (xs i).length = S := by
            simp only [List.length_append, List.length_singleton] at hsum ⊢; omega
          have hsumR : (p' ++ [true]).length + z'.length + ∑ i : Fin m, (xs i).length = S := by
            simp only [List.length_append, List.length_singleton] at hsum ⊢; omega
          rw [ih (p' ++ [false]) hsumL, ih (p' ++ [true]) hsumR]
          dsimp only [hAux]
          set wL := treeRecBoxplus g (Fin.cons (p' ++ [false]) (Fin.cons z' xs)) ![]
          set wR := treeRecBoxplus g (Fin.cons (p' ++ [true]) (Fin.cons z' xs)) ![]
          have hLast : (Fin.cons p' (Fin.cons (z' ++ [b]) (Fin.snoc xs (L x ![]))) :
              Fin (m + 3) → Word) (Fin.last (m + 2)) = L x ![] := by
            change Fin.snoc (α := fun _ => Word) xs (L x ![]) (Fin.last m) = L x ![]
            exact Fin.snoc_last _ _
          have h0eq : (Fin.cons p' (Fin.cons (z' ++ [b]) (Fin.snoc xs (L x ![]))) :
              Fin (m + 3) → Word) 0 = p' := rfl
          have h1eq : (Fin.cons p' (Fin.cons (z' ++ [b]) (Fin.snoc xs (L x ![]))) :
              Fin (m + 3) → Word) 1 = z' ++ [b] := rfl
          have hsn0 : (Fin.snoc (Fin.snoc (![] : Fin 0 → Word) wL) wR : Fin 2 → Word) 0 = wL := by
            rfl
          have hsn1 : (Fin.snoc (Fin.snoc (![] : Fin 0 → Word) wL) wR : Fin 2 → Word) 1 = wR := by
            rfl
          rw [hLast, h0eq, h1eq, hsn0, hsn1]
          have hwL_le : wL.length ≤ pg.eval S + z'.length + 3 := hNodeLen (p' ++ [false]) z' hsumL
          have hwR_le : wR.length ≤ pg.eval S + z'.length + 3 := hNodeLen (p' ++ [true]) z' hsumR
          have hArgsSum : (∑ i : Fin 4, (![p', z' ++ [b], wL, wR] i).length) ≤ rPoly.eval S := by
            simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val, rPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X]
            simp only [List.length_append, List.length_singleton] at hsum ⊢
            omega
          have hqLe : qBox.eval (∑ i : Fin 4, (![p', z' ++ [b], wL, wR] i).length) ≤
              (L x ![]).length := by
            rw [hClockLen]
            have hmono : ∀ (p : Polynomial ℕ) {a b : ℕ}, a ≤ b → p.eval a ≤ p.eval b := by
              intro p a b hab
              rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
              exact Finset.sum_le_sum fun i _ =>
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)
            exact hmono qBox hArgsSum
          exact (hBoxSpec ![p', z' ++ [b], wL, wR] (L x ![]) hqLe).symm
      have hSubEq : (fun i : Fin (m + 3) => rSub i x ![]) =
          Fin.cons p0 (Fin.cons z0 (Fin.snoc xs (L x ![]))) := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [rSub, Fin.snoc_last]
          change L x ![] = Fin.snoc (α := fun _ => Word) xs (L x ![]) (Fin.last m)
          exact (Fin.snoc_last (α := fun _ => Word) (L x ![]) xs).symm
        · simp only [rSub, Fin.snoc_castSucc]
          refine Fin.cases rfl (fun k => ?_) j
          refine Fin.cases rfl (fun r => ?_) k
          rw [Fin.castSucc_succ, Fin.cons_succ, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]
      have hxEq : x = Fin.cons p0 (Fin.cons z0 xs) := by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        refine Fin.cases rfl (fun _ => rfl) j
      change sortedTreeRec gAux hAux (fun i => rSub i x ![]) ![] = treeRecBoxplus g x ![]
      rw [hSubEq]
      conv_rhs => rw [hxEq]
      exact hTree z0 p0 hS_eq.symm
    exact heq ▸ hComp

/-- **Remark 6**: `ST_P ⊆ ST_PP ⊆ ST_FPSPACE` as classes of input-sorted functions. -/
theorem remark6 (m n : ℕ) : STP m n ⊆ STPP m n ∧ STPP m n ⊆ STFPSPACE m n :=
  ⟨STP_subset_STPP m n, STPP_subset_STFPSPACE m n⟩

end Papers.lipics_mfcs_2021_35
