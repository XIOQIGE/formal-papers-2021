module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriele Fici and Jeffrey Shallit,
"Properties of a Class of Toeplitz Words", arXiv:2112.12125 (v1),
https://arxiv.org/abs/2112.12125.
Original paper copyright (c) 2021 Gabriele Fici and Jeffrey Shallit, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.AutomaticSequence.Basic
public import PaperLib.Computability.AutomaticSequence.MorphicWord
public import Papers.arxiv_2112_12125.Defs

import Mathlib.Data.Nat.Digits.Lemmas

/-!
# The Walnut Automaton `TP.txt` and Infinite Stewart Words

This module formalizes the `Walnut` implementation of the Stewart automaton from Section 5 and the
infinite-word constructions from Section 1 of Gabriele Fici and Jeffrey Shallit, *Properties of a
Class of Toeplitz Words* (`arXiv:2112.12125v1`, `fici-arxiv.tex`):

1. **The $6$-state `Walnut` DFAO `TP.txt` (`walnutTPDFAO`, Section 5, Figure 2 `walnuttp.pdf`)**:
   equivalence between `base3Word` and canonical `TauCeti.paddedDigitsWord 3`
   (`base3Word_eq_paddedDigitsWord`), and proofs that `walnutTPDFAO` computes
   `(stewartGet t n).equivFin3` both on `base3Word`
   (`walnutTPDFAO_output_eval_eq_equivFin3_stewartGet`) and directly on
   `TauCeti.paddedDigitsWord 3 t.length n` (`walnutTPDFAO_output_eval_paddedDigitsWord`).
2. **Iterative Toeplitz limit and infinite Stewart words (Section 1, Footnote 2)**:
   finite pattern prefixes `prefixPatterns`, the iterative Toeplitz limit `infiniteToeplitzLimit`,
   uniqueness of any residual `.hole` (`infiniteToeplitzLimit_eq_hole_unique`), the characterization
   `exists_infiniteToeplitzLimit_eq_hole_iff` (a `.hole` occurs iff the tail lies in `{e, f}^ω`),
   the boolean infinite Stewart words `infiniteStewartWord fill t` and `infiniteStewartSymbolWord`,
   and Footnote 2 (`infiniteStewartWord_false_ne_true_iff`).
3. **Section 1 morphism examples (using `Computability.WordMorphism`)**:
   the Stewart choral sequence `stewartChoralWord` (`c^ω`, OEIS `A116178`) as the fixed point of
   `0 ↦ 001, 1 ↦ 011` (`stewartChoralWord_eq_fixedPoint`), and the Sierpiński gasket word
   `sierpinskiGasketWord` (`(ab)^ω`, OEIS `A156595`) as the fixed point of `0 ↦ 011, 1 ↦ 010`
   (`sierpinskiGasketWord_eq_fixedPoint`).
-/

@[expose] public section

namespace Papers.arxiv_2112_12125

open Computability (WordMorphism)

/-! ### 1. The Walnut Automaton `TP.txt` (`walnutTPDFAO`) -/

/-- Embedding of `StewartSymbol` into the three active states `{0, 1, 2}` of `TP.txt`. -/
def StewartSymbol.toWalnutActiveState (s : StewartSymbol) : Fin 6 :=
  match s with | .hole => 0 | .zero => 1 | .one => 2

/-- Definitional unfolding of `StewartSymbol.toWalnutActiveState`. -/
theorem StewartSymbol.toWalnutActiveState_def (s : StewartSymbol) :
    s.toWalnutActiveState = match s with | .hole => 0 | .zero => 1 | .one => 2 := rfl

/-- Embedding of `StewartSymbol` into the three zero-padded states `{3, 4, 5}` of `TP.txt`. -/
def StewartSymbol.toWalnutPaddedState (s : StewartSymbol) : Fin 6 :=
  match s with | .hole => 3 | .zero => 4 | .one => 5

/-- Definitional unfolding of `StewartSymbol.toWalnutPaddedState`. -/
theorem StewartSymbol.toWalnutPaddedState_def (s : StewartSymbol) :
    s.toWalnutPaddedState = match s with | .hole => 3 | .zero => 4 | .one => 5 := rfl

/-- The $6$-state `Walnut` DFAO `TP.txt` over `Fin 7 × Fin 3` with states `Fin 6` and output
alphabet `Fin 3` (`0` for `.zero`, `1` for `.one`, `2` for `.hole`). -/
def walnutTPDFAO : TauCeti.DFAO (Fin 7 × Fin 3) (Fin 6) (Fin 3) where
  start := 0
  output
    | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 0 | ⟨5, _⟩ => 1
  step q p :=
    match q, p.1, p.2 with
    | ⟨0, _⟩, ⟨0, _⟩, _ => 3
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩ => 2 | ⟨0, _⟩, ⟨1, _⟩, ⟨2, _⟩ => 0
    | ⟨0, _⟩, ⟨2, _⟩, ⟨0, _⟩ => 2 | ⟨0, _⟩, ⟨2, _⟩, ⟨1, _⟩ => 1 | ⟨0, _⟩, ⟨2, _⟩, ⟨2, _⟩ => 0
    | ⟨0, _⟩, ⟨3, _⟩, ⟨0, _⟩ => 1 | ⟨0, _⟩, ⟨3, _⟩, ⟨1, _⟩ => 0 | ⟨0, _⟩, ⟨3, _⟩, ⟨2, _⟩ => 2
    | ⟨0, _⟩, ⟨4, _⟩, ⟨0, _⟩ => 2 | ⟨0, _⟩, ⟨4, _⟩, ⟨1, _⟩ => 0 | ⟨0, _⟩, ⟨4, _⟩, ⟨2, _⟩ => 1
    | ⟨0, _⟩, ⟨5, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨5, _⟩, ⟨1, _⟩ => 1 | ⟨0, _⟩, ⟨5, _⟩, ⟨2, _⟩ => 2
    | ⟨0, _⟩, ⟨6, _⟩, ⟨0, _⟩ => 0 | ⟨0, _⟩, ⟨6, _⟩, ⟨1, _⟩ => 2 | ⟨0, _⟩, ⟨6, _⟩, ⟨2, _⟩ => 1
    | ⟨1, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 4 | ⟨1, _⟩, _, _ => 1
    | ⟨2, _⟩, ⟨0, _⟩, ⟨0, _⟩ => 5 | ⟨2, _⟩, _, _ => 2
    | ⟨3, _⟩, _, _ => 3 | ⟨4, _⟩, _, _ => 4 | ⟨5, _⟩, _, _ => 5

@[simp, grind =] theorem walnutTPDFAO_start : walnutTPDFAO.start = 0 := rfl
@[simp, grind =] theorem walnutTPDFAO_output_toWalnutActiveState (s : StewartSymbol) :
    walnutTPDFAO.output s.toWalnutActiveState = s.equivFin3 := by cases s <;> rfl
@[simp, grind =] theorem walnutTPDFAO_output_toWalnutPaddedState (s : StewartSymbol) :
    walnutTPDFAO.output s.toWalnutPaddedState = s.equivFin3 := by cases s <;> rfl
@[simp, grind =] theorem walnutTPDFAO_step_toWalnutActiveState (s : StewartSymbol)
    (g : StewartPattern) (d : Fin 3) :
    walnutTPDFAO.step s.toWalnutActiveState (g.toWalnutCode, d) =
      (stewartDFAO.step s (g, d)).toWalnutActiveState := by
  cases s <;> cases g <;> revert d <;> decide
@[simp, grind =] theorem walnutTPDFAO_step_toWalnutActiveState_zero (s : StewartSymbol) :
    walnutTPDFAO.step s.toWalnutActiveState (0, 0) = s.toWalnutPaddedState := by cases s <;> rfl
@[simp, grind =] theorem walnutTPDFAO_step_toWalnutPaddedState_zero (s : StewartSymbol) :
    walnutTPDFAO.step s.toWalnutPaddedState (0, 0) = s.toWalnutPaddedState := by cases s <;> rfl

private theorem walnutTPDFAO_evalFrom_toWalnutActiveState (s : StewartSymbol)
    (t : List StewartPattern) (ds : List (Fin 3)) :
    walnutTPDFAO.evalFrom s.toWalnutActiveState
        (List.zip (t.map StewartPattern.toWalnutCode) ds) =
      (stewartDFAO.evalFrom s (List.zip t ds)).toWalnutActiveState := by
  induction t generalizing s ds with
  | nil => simp
  | cons _ _ ih => cases ds with | nil => simp | cons _ _ => simp [ih]

private theorem walnutTPDFAO_evalFrom_replicate_zero_padded (s : StewartSymbol) (pad : ℕ) :
    walnutTPDFAO.evalFrom s.toWalnutPaddedState (List.replicate pad (0, 0)) =
      s.toWalnutPaddedState := by
  induction pad with
  | zero => simp
  | succ _ ih =>
    rw [List.replicate_succ, TauCeti.DFAO.evalFrom_cons,
      walnutTPDFAO_step_toWalnutPaddedState_zero, ih]

private theorem walnutTPDFAO_output_evalFrom_replicate_zero_active (s : StewartSymbol)
    (pad : ℕ) :
    walnutTPDFAO.output
        (walnutTPDFAO.evalFrom s.toWalnutActiveState (List.replicate pad (0, 0))) =
      s.equivFin3 := by
  cases pad with
  | zero => simp
  | succ _ =>
    rw [List.replicate_succ, TauCeti.DFAO.evalFrom_cons,
      walnutTPDFAO_step_toWalnutActiveState_zero, walnutTPDFAO_evalFrom_replicate_zero_padded,
      walnutTPDFAO_output_toWalnutPaddedState]

private theorem ofDigits_map_val_base3Word {e r : ℕ} (hr : r < 3 ^ e) :
    Nat.ofDigits 3 ((base3Word e r).map Fin.val) = r := by
  induction e generalizing r with
  | zero => simp only [pow_zero] at hr; simp [show r = 0 by omega]
  | succ e ih =>
    rw [base3Word_succ, List.map_cons, Nat.ofDigits_cons]
    have ih' := ih (r := r / 3) (by rw [pow_succ'] at hr; omega)
    rw [ih']; change r % 3 + 3 * (r / 3) = r; omega

private theorem list_fin3_eq_of_length_eq_of_ofDigits_eq {u v : List (Fin 3)}
    (hl : u.length = v.length)
    (hd : Nat.ofDigits 3 (u.map Fin.val) = Nat.ofDigits 3 (v.map Fin.val)) : u = v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons _ _ => simp at hl
  | cons a u ih =>
    cases v with
    | nil => simp at hl
    | cons b v =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.map_cons, Nat.ofDigits_cons] at hd
      have ha : (a : ℕ) < 3 := a.isLt
      have hb : (b : ℕ) < 3 := b.isLt
      have hab : a = b := Fin.ext (by omega)
      have huv : Nat.ofDigits 3 (u.map Fin.val) = Nat.ofDigits 3 (v.map Fin.val) := by omega
      rw [hab, ih hl huv]

/-- For `r < 3 ^ e`, `base3Word e r` agrees with the canonical padded base-$3$ digit word
`TauCeti.paddedDigitsWord 3 e r`. -/
theorem base3Word_eq_paddedDigitsWord {e r : ℕ} (hr : r < 3 ^ e) :
    base3Word e r = TauCeti.paddedDigitsWord 3 e r :=
  list_fin3_eq_of_length_eq_of_ofDigits_eq
    (by rw [length_base3Word, TauCeti.length_paddedDigitsWord (by decide) hr])
    (by rw [ofDigits_map_val_base3Word hr, TauCeti.ofDigits_map_val_paddedDigitsWord (by decide)])

/-- Running the `Walnut` DFAO `walnutTPDFAO` (`TP.txt`) on the coded pattern-and-digit pair word
`List.zip (t.map StewartPattern.toWalnutCode) (base3Word t.length n)` followed by `pad` trailing
`(0, 0)` padding letters outputs `(stewartGet t n).equivFin3`. -/
theorem walnutTPDFAO_output_eval_eq_equivFin3_stewartGet (t : List StewartPattern)
    (n pad : ℕ) :
    walnutTPDFAO.output
        (walnutTPDFAO.eval
          (List.zip (t.map StewartPattern.toWalnutCode) (base3Word t.length n) ++
            List.replicate pad (0, 0))) =
      (stewartGet t n).equivFin3 := by
  rw [TauCeti.DFAO.eval_append, TauCeti.DFAO.eval_eq_evalFrom]
  change walnutTPDFAO.output
      (walnutTPDFAO.evalFrom
        (walnutTPDFAO.evalFrom StewartSymbol.hole.toWalnutActiveState
          (List.zip (t.map StewartPattern.toWalnutCode) (base3Word t.length n)))
        (List.replicate pad (0, 0))) =
    (stewartGet t n).equivFin3
  rw [walnutTPDFAO_evalFrom_toWalnutActiveState,
    walnutTPDFAO_output_evalFrom_replicate_zero_active, stewartGet_def,
    TauCeti.DFAO.eval_eq_evalFrom]
  rfl

/-- Canonical `TauCeti.paddedDigitsWord` form of `walnutTPDFAO` evaluation for
`n < 3 ^ t.length`. -/
theorem walnutTPDFAO_output_eval_paddedDigitsWord (t : List StewartPattern) {n : ℕ}
    (hn : n < 3 ^ t.length) (pad : ℕ) :
    walnutTPDFAO.output
        (walnutTPDFAO.eval
          (List.zip (t.map StewartPattern.toWalnutCode) (TauCeti.paddedDigitsWord 3 t.length n) ++
            List.replicate pad (0, 0))) =
      (stewartGet t n).equivFin3 := by
  rw [← base3Word_eq_paddedDigitsWord hn]
  exact walnutTPDFAO_output_eval_eq_equivFin3_stewartGet t n pad

/-! ### 2. Infinite Stewart Words and Single-Hole Dichotomy (Section 1, Footnote 2) -/

/-- The finite prefix `[t 0, t 1, ..., t (r - 1)]` of length `r` of `t : ℕ → StewartPattern`. -/
def prefixPatterns (t : ℕ → StewartPattern) (r : ℕ) : List StewartPattern := (List.range r).map t

/-- Definitional unfolding of `prefixPatterns`. -/
theorem prefixPatterns_def (t : ℕ → StewartPattern) (r : ℕ) :
    prefixPatterns t r = (List.range r).map t := rfl

@[simp, grind =] theorem prefixPatterns_zero (t : ℕ → StewartPattern) :
    prefixPatterns t 0 = [] := rfl

/-- `prefixPatterns t (r + 1)` appends `t r` to `prefixPatterns t r`. -/
theorem prefixPatterns_succ (t : ℕ → StewartPattern) (r : ℕ) :
    prefixPatterns t (r + 1) = prefixPatterns t r ++ [t r] := by
  simp [prefixPatterns, List.range_succ]

/-- `prefixPatterns t (r + 1)` splits at the head into `t 0` and the shifted `r`-prefix. -/
theorem prefixPatterns_succ' (t : ℕ → StewartPattern) (r : ℕ) :
    prefixPatterns t (r + 1) = t 0 :: prefixPatterns (fun k ↦ t (k + 1)) r := by
  simp [prefixPatterns, List.range_succ_eq_map, List.map_map, Function.comp_def]

@[simp, grind =] theorem length_prefixPatterns (t : ℕ → StewartPattern) (r : ℕ) :
    (prefixPatterns t r).length = r := by simp [prefixPatterns]

@[simp, grind =] theorem getElem_prefixPatterns (t : ℕ → StewartPattern) (r i : ℕ)
    (hi : i < (prefixPatterns t r).length) : (prefixPatterns t r)[i] = t i := by
  simp [prefixPatterns]

/-- If `r₁ ≤ r₂`, then `prefixPatterns t r₁` is a prefix of `prefixPatterns t r₂`. -/
theorem prefixPatterns_prefix_of_le (t : ℕ → StewartPattern) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    prefixPatterns t r₁ <+: prefixPatterns t r₂ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨(List.range d).map (fun k ↦ t (r₁ + k)), ?_⟩
  simp [prefixPatterns, List.range_add, List.map_map, Function.comp_def]

/-- The iterative Toeplitz limit symbol at index `n` for `t : ℕ → StewartPattern`: if there is
a stage `k` with `(n / 3 ^ k) % 3 ≠ (t k).holePos`, it evaluates to `(t k₀).patternGet` at that
digit for the least such `k₀`; otherwise it remains `.hole`. -/
noncomputable def infiniteToeplitzLimit (t : ℕ → StewartPattern) (n : ℕ) : StewartSymbol := by
  classical
  exact if h : ∃ k : ℕ, (n / 3 ^ k) % 3 ≠ ((t k).holePos : ℕ) then
    (t (Nat.find h)).patternGet (Fin.ofNat 3 (n / 3 ^ Nat.find h))
  else .hole

/-- Definitional unfolding of `infiniteToeplitzLimit`. -/
theorem infiniteToeplitzLimit_def (t : ℕ → StewartPattern) (n : ℕ) :
    infiniteToeplitzLimit t n = by
      classical
      exact if h : ∃ k : ℕ, (n / 3 ^ k) % 3 ≠ ((t k).holePos : ℕ) then
        (t (Nat.find h)).patternGet (Fin.ofNat 3 (n / 3 ^ Nat.find h))
      else .hole := rfl

/-- `infiniteToeplitzLimit t n = .hole` if and only if for every stage `k : ℕ`,
`(n / 3 ^ k) % 3 = ((t k).holePos : ℕ)`. -/
theorem infiniteToeplitzLimit_eq_hole_iff (t : ℕ → StewartPattern) (n : ℕ) :
    infiniteToeplitzLimit t n = .hole ↔ ∀ k : ℕ, (n / 3 ^ k) % 3 = ((t k).holePos : ℕ) := by
  classical
  rw [infiniteToeplitzLimit]; split_ifs with h
  · have hk := Nat.find_spec h
    have hne : (t (Nat.find h)).patternGet (Fin.ofNat 3 (n / 3 ^ Nat.find h)) ≠ .hole := by
      rw [ne_eq, StewartPattern.patternGet_eq_hole_iff, Fin.ext_iff]; exact hk
    exact ⟨fun hEq ↦ absurd hEq hne, fun hall ↦ absurd (hall (Nat.find h)) hk⟩
  · push Not at h; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

/-- One-step base-$3$ recurrence for `infiniteToeplitzLimit`. -/
theorem infiniteToeplitzLimit_step (t : ℕ → StewartPattern) (n : ℕ) :
    infiniteToeplitzLimit t n =
      if n % 3 = ((t 0).holePos : ℕ) then infiniteToeplitzLimit (fun k ↦ t (k + 1)) (n / 3)
      else (t 0).patternGet (Fin.ofNat 3 n) := by
  classical
  split_ifs with h0
  · by_cases h' : ∃ k : ℕ, ((n / 3) / 3 ^ k) % 3 ≠ ((t (k + 1)).holePos : ℕ)
    · have h : ∃ k : ℕ, (n / 3 ^ k) % 3 ≠ ((t k).holePos : ℕ) := by
        rcases h' with ⟨k, hk⟩
        exact ⟨k + 1, by simpa [pow_succ', ← Nat.div_div_eq_div_mul] using hk⟩
      have hfind_ne_zero : Nat.find h ≠ 0 := by
        intro hz; have hspec := Nat.find_spec h
        rw [hz, pow_zero, Nat.div_one] at hspec; exact hspec h0
      have hfind_eq : Nat.find h = Nat.find h' + 1 := by
        apply le_antisymm
        · apply Nat.find_min'; simpa [pow_succ', ← Nat.div_div_eq_div_mul] using Nat.find_spec h'
        · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hfind_ne_zero
          rw [hm, Nat.add_le_add_iff_right]; apply Nat.find_min'
          have hspec := Nat.find_spec h
          rw [hm, pow_succ', ← Nat.div_div_eq_div_mul] at hspec; exact hspec
      rw [infiniteToeplitzLimit, infiniteToeplitzLimit]
      simp only [h, h', ↓reduceDIte, hfind_eq, pow_succ', ← Nat.div_div_eq_div_mul]
    · have h : ¬ ∃ k : ℕ, (n / 3 ^ k) % 3 ≠ ((t k).holePos : ℕ) := by
        rintro ⟨k, hk⟩
        cases k with
        | zero => simp only [pow_zero, Nat.div_one] at hk; exact hk h0
        | succ k => exact h' ⟨k, by simpa [pow_succ', ← Nat.div_div_eq_div_mul] using hk⟩
      rw [infiniteToeplitzLimit, infiniteToeplitzLimit]; simp only [h, h', ↓reduceDIte]
  · have h : ∃ k : ℕ, (n / 3 ^ k) % 3 ≠ ((t k).holePos : ℕ) := ⟨0, by simpa using h0⟩
    have hfind : Nat.find h = 0 := Nat.le_zero.mp (Nat.find_le (by simpa using h0))
    rw [infiniteToeplitzLimit]; simp only [h, ↓reduceDIte, hfind, pow_zero, Nat.div_one]

/-- First-step substitution recurrence for `infiniteToeplitzLimit t (3 * n + d)` (`d : Fin 3`). -/
theorem infiniteToeplitzLimit_three_mul_add (t : ℕ → StewartPattern) (n : ℕ) (d : Fin 3) :
    infiniteToeplitzLimit t (3 * n + d) =
      if d = (t 0).holePos then infiniteToeplitzLimit (fun k ↦ t (k + 1)) n
      else (t 0).patternGet d := by
  rw [infiniteToeplitzLimit_step]
  have hd : (d : ℕ) < 3 := d.isLt
  have hmod : (3 * n + (d : ℕ)) % 3 = (d : ℕ) := by omega
  have hdiv : (3 * n + (d : ℕ)) / 3 = n := by omega
  have hfin : Fin.ofNat 3 (3 * n + (d : ℕ)) = d := Fin.ext hmod
  have hiff : (d : ℕ) = ((t 0).holePos : ℕ) ↔ d = (t 0).holePos := Fin.ext_iff.symm
  rw [hmod, hdiv, hfin]
  by_cases h : d = (t 0).holePos <;> simp [h, mt hiff.mp]

/-- Decomposition of `infiniteToeplitzLimit t n` after `r` stages of Toeplitz substitution. -/
theorem infiniteToeplitzLimit_eq_if_holeIndex (t : ℕ → StewartPattern) (r n : ℕ) :
    infiniteToeplitzLimit t n =
      if n % 3 ^ r = holeIndex (prefixPatterns t r) then
        infiniteToeplitzLimit (fun k ↦ t (k + r)) (n / 3 ^ r)
      else stewartGet (prefixPatterns t r) n := by
  induction r generalizing t n with
  | zero => simp [Nat.mod_one n]
  | succ r ih =>
    rw [prefixPatterns_succ', stewartGet_cons, infiniteToeplitzLimit_step, pow_succ',
      holeIndex_cons]
    have hg : ((t 0).holePos : ℕ) < 3 := (t 0).holePos.isLt
    have hlt : holeIndex (prefixPatterns (fun k ↦ t (k + 1)) r) < 3 ^ r := by
      simpa using holeIndex_lt (prefixPatterns (fun k ↦ t (k + 1)) r)
    have hmod3 : (n % (3 * 3 ^ r)) % 3 = n % 3 := Nat.mod_mul_right_mod n 3 (3 ^ r)
    have hdiv3 : (n % (3 * 3 ^ r)) / 3 = (n / 3) % 3 ^ r :=
      Nat.mod_mul_right_div_self n 3 (3 ^ r)
    split_ifs with h h2 h2
    · rw [ih (fun k ↦ t (k + 1)) (n / 3), Nat.div_div_eq_div_mul]
      have h3 : (n / 3) % 3 ^ r = holeIndex (prefixPatterns (fun k ↦ t (k + 1)) r) := by omega
      simp only [h3, ↓reduceIte]; rfl
    · rw [ih (fun k ↦ t (k + 1)) (n / 3)]
      have h3 : (n / 3) % 3 ^ r ≠ holeIndex (prefixPatterns (fun k ↦ t (k + 1)) r) := by
        have := Nat.div_add_mod (n % (3 * 3 ^ r)) 3; omega
      simp [h3]
    · exfalso; omega
    · rfl

/-- For `n < 3 ^ r` with `n ≠ holeIndex (prefixPatterns t r)`, `infiniteToeplitzLimit t n`
agrees with `stewartGet (prefixPatterns t r) n`. -/
theorem infiniteToeplitzLimit_eq_stewartGet_of_ne_holeIndex (t : ℕ → StewartPattern)
    {r n : ℕ} (hn : n < 3 ^ r) (hne : n ≠ holeIndex (prefixPatterns t r)) :
    infiniteToeplitzLimit t n = stewartGet (prefixPatterns t r) n := by
  rw [infiniteToeplitzLimit_eq_if_holeIndex t r n, Nat.mod_eq_of_lt hn]; simp [hne]

/-- At `n = holeIndex (prefixPatterns t r)`, `infiniteToeplitzLimit t` evaluates to the value at `0`
of the shifted pattern sequence `fun k ↦ t (k + r)`. -/
theorem infiniteToeplitzLimit_holeIndex (t : ℕ → StewartPattern) (r : ℕ) :
    infiniteToeplitzLimit t (holeIndex (prefixPatterns t r)) =
      infiniteToeplitzLimit (fun k ↦ t (k + r)) 0 := by
  have hlt : holeIndex (prefixPatterns t r) < 3 ^ r := by
    simpa using holeIndex_lt (prefixPatterns t r)
  rw [infiniteToeplitzLimit_eq_if_holeIndex t r (holeIndex (prefixPatterns t r)),
    Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
  simp

private theorem mod_three_pow_eq_holeIndex_of_infiniteToeplitzLimit_eq_hole
    {t : ℕ → StewartPattern} {n : ℕ} (h : infiniteToeplitzLimit t n = .hole) (r : ℕ) :
    n % 3 ^ r = holeIndex (prefixPatterns t r) := by
  by_contra hne
  have hEq : infiniteToeplitzLimit t n = stewartGet (prefixPatterns t r) n := by
    rw [infiniteToeplitzLimit_eq_if_holeIndex t r n]; simp [hne]
  rw [h] at hEq
  have hmod := (stewartGet_eq_hole_iff_mod (prefixPatterns t r) n).mp hEq.symm
  rw [length_prefixPatterns] at hmod; exact hne hmod

private theorem nat_lt_three_pow (n : ℕ) : n < 3 ^ (n + 1) := by
  induction n with | zero => decide | succ _ ih => rw [pow_succ']; omega

/-- At most one index `n : ℕ` can satisfy `infiniteToeplitzLimit t n = .hole`. -/
theorem infiniteToeplitzLimit_eq_hole_unique {t : ℕ → StewartPattern} {n₁ n₂ : ℕ}
    (h₁ : infiniteToeplitzLimit t n₁ = .hole) (h₂ : infiniteToeplitzLimit t n₂ = .hole) :
    n₁ = n₂ := by
  let r := n₁ + n₂ + 1
  have hr₁ : n₁ < 3 ^ r :=
    lt_of_lt_of_le (nat_lt_three_pow n₁) (Nat.pow_le_pow_right (by decide) (by omega))
  have hr₂ : n₂ < 3 ^ r :=
    lt_of_lt_of_le (nat_lt_three_pow n₂) (Nat.pow_le_pow_right (by decide) (by omega))
  have hm₁ := mod_three_pow_eq_holeIndex_of_infiniteToeplitzLimit_eq_hole h₁ r
  have hm₂ := mod_three_pow_eq_holeIndex_of_infiniteToeplitzLimit_eq_hole h₂ r
  rw [Nat.mod_eq_of_lt hr₁] at hm₁; rw [Nat.mod_eq_of_lt hr₂] at hm₂
  exact hm₁.trans hm₂.symm

/-- The limit of the Toeplitz construction for `t : ℕ → StewartPattern` contains `.hole` (`?`) if
and only if `t` has a suffix in `{e, f}^ω` (`∃ K, ∀ k ≥ K, t k = .e ∨ t k = .f`). -/
theorem exists_infiniteToeplitzLimit_eq_hole_iff (t : ℕ → StewartPattern) :
    (∃ n : ℕ, infiniteToeplitzLimit t n = .hole) ↔
      ∃ K : ℕ, ∀ k ≥ K, t k = .e ∨ t k = .f := by
  constructor
  · rintro ⟨n, hn⟩
    rw [infiniteToeplitzLimit_eq_hole_iff] at hn
    refine ⟨n + 1, fun k hk ↦ ?_⟩
    have hlt : n < 3 ^ k :=
      lt_of_lt_of_le (nat_lt_three_pow n) (Nat.pow_le_pow_right (by decide) hk)
    have hk0 := hn k; rw [Nat.div_eq_of_lt hlt] at hk0
    exact ((t k).val_holePos_eq_zero_iff).mp hk0.symm
  · rintro ⟨K, hK⟩
    refine ⟨holeIndex (prefixPatterns t K), ?_⟩
    rw [infiniteToeplitzLimit_holeIndex, infiniteToeplitzLimit_eq_hole_iff]
    intro k
    have hpos : ((t (k + K)).holePos : ℕ) = 0 :=
      ((t (k + K)).val_holePos_eq_zero_iff).mpr (hK (k + K) (by omega))
    simp [hpos]

/-- The boolean infinite **Stewart word** specified by `t : ℕ → StewartPattern` and a boolean
replacement value `fill : Bool` for any unique residual `.hole` symbol. -/
noncomputable def infiniteStewartWord (fill : Bool) (t : ℕ → StewartPattern) (n : ℕ) : Bool :=
  (infiniteToeplitzLimit t n).toBool fill

/-- Definitional unfolding of `infiniteStewartWord`. -/
theorem infiniteStewartWord_def (fill : Bool) (t : ℕ → StewartPattern) (n : ℕ) :
    infiniteStewartWord fill t n = (infiniteToeplitzLimit t n).toBool fill := rfl

/-- **Footnote 2 dichotomy**: replacing the residual hole by `false` (`0`) vs `true` (`1`) produces
two distinct infinite Stewart words if and only if `t` has a suffix in `{e, f}^ω`. -/
theorem infiniteStewartWord_false_ne_true_iff (t : ℕ → StewartPattern) :
    infiniteStewartWord false t ≠ infiniteStewartWord true t ↔
      ∃ K : ℕ, ∀ k ≥ K, t k = .e ∨ t k = .f := by
  rw [← exists_infiniteToeplitzLimit_eq_hole_iff]
  constructor
  · intro hne
    by_contra hno
    push Not at hno
    apply hne; funext n
    exact StewartSymbol.toBool_eq_of_isBoolean
      ((StewartSymbol.isBoolean_eq_true_iff _).mpr (hno n)) false true
  · rintro ⟨n, hn⟩ heq
    have hval := congrFun heq n
    simp [infiniteStewartWord_def, hn] at hval

/-- The infinite Stewart word viewed as a sequence of boolean symbols in `StewartSymbol`. -/
noncomputable def infiniteStewartSymbolWord (fill : Bool) (t : ℕ → StewartPattern) (n : ℕ) :
    StewartSymbol := StewartSymbol.ofBool (infiniteStewartWord fill t n)

/-- Definitional unfolding of `infiniteStewartSymbolWord`. -/
theorem infiniteStewartSymbolWord_def (fill : Bool) (t : ℕ → StewartPattern) (n : ℕ) :
    infiniteStewartSymbolWord fill t n =
      StewartSymbol.ofBool (infiniteStewartWord fill t n) := rfl

@[simp, grind =] theorem isBoolean_infiniteStewartSymbolWord (fill : Bool)
    (t : ℕ → StewartPattern) (n : ℕ) :
    (infiniteStewartSymbolWord fill t n).isBoolean = true := StewartSymbol.isBoolean_ofBool _

/-- Whenever `n < 3 ^ r` and `n ≠ holeIndex (prefixPatterns t r)`, `infiniteStewartSymbolWord`
agrees with `stewartGet (prefixPatterns t r) n` (independently of `fill`). -/
theorem infiniteStewartSymbolWord_eq_stewartGet_of_ne_holeIndex (fill : Bool)
    (t : ℕ → StewartPattern) {r n : ℕ} (hn : n < 3 ^ r)
    (hne : n ≠ holeIndex (prefixPatterns t r)) :
    infiniteStewartSymbolWord fill t n = stewartGet (prefixPatterns t r) n := by
  rw [infiniteStewartSymbolWord_def, infiniteStewartWord_def,
    infiniteToeplitzLimit_eq_stewartGet_of_ne_holeIndex t hn hne]
  have hn' : n < 3 ^ (prefixPatterns t r).length := by simpa using hn
  exact StewartSymbol.ofBool_toBool_of_isBoolean ((isBoolean_stewartGet_iff hn').mpr hne) fill

/-! ### 3. Section 1 Examples: Choral Sequence and Sierpiński Gasket Morphisms -/

private theorem mapSeq_eq_of_isUniform_three {α : Type*} (φ : WordMorphism α)
    (hφ : φ.IsUniform 3) (b : ℕ → α) (n : ℕ) :
    φ.mapSeq (hφ.isNonErasing (by decide)) b n =
      (φ.letterImage (b (n / 3)))[n % 3]'(by
        rw [(WordMorphism.isUniform_iff 3 φ).mp hφ (b (n / 3))]
        exact Nat.mod_lt n (by decide)) := by
  have hne := hφ.isNonErasing (by decide)
  have hlen : (φ.expandWord ((List.range (n / 3)).map b)).length = 3 * (n / 3) := by
    rw [hφ.length_expandWord, List.length_map, List.length_range]
  have hsplit : φ.expandWord ((List.range (n / 3 + 1)).map b) =
      φ.expandWord ((List.range (n / 3)).map b) ++ φ.letterImage (b (n / 3)) := by
    rw [List.range_succ, List.map_append, List.map_singleton, WordMorphism.expandWord_append,
      WordMorphism.expandWord_singleton]
  have hn_lt : n < (φ.expandWord ((List.range (n / 3 + 1)).map b)).length := by
    rw [hφ.length_expandWord, List.length_map, List.length_range]; omega
  rw [← hne.getElem_expandWord_map_range b (n / 3 + 1) hn_lt]
  have hge := List.getElem_append_right (as := φ.expandWord ((List.range (n / 3)).map b))
    (bs := φ.letterImage (b (n / 3))) (i := n) (h₁ := by rw [hlen]; omega)
    (h₂ := by rw [← hsplit]; exact hn_lt)
  simp only [← hsplit] at hge
  rw [hge]; congr 1; omega

/-- Complementing every pattern in `t : ℕ → StewartPattern` complements every boolean symbol of
`infiniteToeplitzLimit t n` while preserving `.hole`. -/
theorem infiniteToeplitzLimit_comp_compl (t : ℕ → StewartPattern) (n : ℕ) :
    infiniteToeplitzLimit (StewartPattern.compl ∘ t) n =
      match infiniteToeplitzLimit t n with | .zero => .one | .one => .zero | .hole => .hole := by
  classical
  rw [infiniteToeplitzLimit_def, infiniteToeplitzLimit_def]
  have hex : (∃ k : ℕ, (n / 3 ^ k) % 3 ≠ (((StewartPattern.compl ∘ t) k).holePos : ℕ)) ↔
      ∃ k : ℕ, (n / 3 ^ k) % 3 ≠ ((t k).holePos : ℕ) := by
    simp only [Function.comp_apply, StewartPattern.holePos_compl]
  have hex_pt : ∀ {k : ℕ}, (n / 3 ^ k) % 3 ≠ (((StewartPattern.compl ∘ t) k).holePos : ℕ) ↔
      (n / 3 ^ k) % 3 ≠ ((t k).holePos : ℕ) := by
    intro k; simp only [Function.comp_apply, StewartPattern.holePos_compl]
  by_cases h2 : ∃ k : ℕ, (n / 3 ^ k) % 3 ≠ ((t k).holePos : ℕ)
  · have h1 := hex.mpr h2
    rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
    have hfind : Nat.find h1 = Nat.find h2 := Nat.find_congr' hex_pt
    simp only [Function.comp_apply, hfind, StewartPattern.patternGet_compl]
    rfl
  · have h1 := mt hex.mp h2
    rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

/-- The constant pattern sequence `c^ω = ccc...` specifying the **Stewart choral sequence**
(OEIS `A116178`). -/
def stewartChoralPattern : ℕ → StewartPattern := fun _ ↦ .c

/-- Definitional unfolding of `stewartChoralPattern`. -/
theorem stewartChoralPattern_def (n : ℕ) : stewartChoralPattern n = .c := rfl

/-- The **Stewart choral sequence** `001001011...` specified by `c^ω` (OEIS `A116178`). -/
noncomputable def stewartChoralWord : ℕ → Bool := infiniteStewartWord false stewartChoralPattern

/-- Definitional unfolding of `stewartChoralWord`. -/
theorem stewartChoralWord_def (n : ℕ) :
    stewartChoralWord n = infiniteStewartWord false stewartChoralPattern n := rfl

/-- The $3$-uniform morphism `0 ↦ 001, 1 ↦ 011` generating the Stewart choral sequence. -/
def stewartChoralMorphism : WordMorphism Bool where
  letterImage | false => [false, false, true] | true => [false, true, true]

/-- `stewartChoralMorphism` is $3$-uniform. -/
theorem stewartChoralMorphism_isUniform : stewartChoralMorphism.IsUniform 3 :=
  (WordMorphism.isUniform_iff 3 stewartChoralMorphism).mpr fun b ↦ by cases b <;> rfl

/-- `stewartChoralMorphism` is prolongable on `false` (`0`). -/
theorem stewartChoralMorphism_isProlongable : stewartChoralMorphism.IsProlongable false :=
  (WordMorphism.isProlongable_iff stewartChoralMorphism false).mpr
    ⟨stewartChoralMorphism_isUniform.isNonErasing (by decide), [false, true], by decide, rfl⟩

/-- **Section 1 choral fixed-point theorem**: `stewartChoralWord` is the unique fixed point
starting with `0` of the $3$-uniform morphism `0 ↦ 001, 1 ↦ 011`. -/
theorem stewartChoralWord_eq_fixedPoint :
    stewartChoralWord = stewartChoralMorphism.fixedPoint stewartChoralMorphism_isProlongable := by
  refine stewartChoralMorphism_isProlongable.eq_fixedPoint_of_mapSeq_eq ?_ ?_
  · rw [stewartChoralWord_def, infiniteStewartWord_def,
      show (0 : ℕ) = 3 * 0 + ((0 : Fin 3) : ℕ) from rfl,
      infiniteToeplitzLimit_three_mul_add stewartChoralPattern 0 0]; rfl
  · funext n
    rw [mapSeq_eq_of_isUniform_three stewartChoralMorphism stewartChoralMorphism_isUniform
      stewartChoralWord n]
    have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
    have hn3 : n % 3 = ((Fin.ofNat 3 n : Fin 3) : ℕ) := rfl
    generalize Fin.ofNat 3 n = d at hn3
    have hn : n = 3 * (n / 3) + (d : ℕ) := by omega
    simp only [hn3]
    conv_rhs => rw [hn, stewartChoralWord_def, infiniteStewartWord_def,
      infiniteToeplitzLimit_three_mul_add stewartChoralPattern (n / 3) d]
    have hshift : (fun k ↦ stewartChoralPattern (k + 1)) = stewartChoralPattern := rfl
    rw [hshift]
    fin_cases d <;> dsimp
    · cases stewartChoralWord (n / 3) <;> rfl
    · cases hlim : infiniteToeplitzLimit stewartChoralPattern (n / 3) <;>
        simp [stewartChoralWord_def, infiniteStewartWord_def, hlim, stewartChoralMorphism,
          stewartChoralPattern]
    · cases stewartChoralWord (n / 3) <;> rfl

/-- The first $9$ symbols of the Stewart choral sequence `stewartChoralWord` are `001001011`. -/
theorem map_range_nine_stewartChoralWord :
    (List.range 9).map stewartChoralWord =
      [false, false, true, false, false, true, false, true, true] := by
  have hpref : prefixPatterns stewartChoralPattern 3 = [.c, .c, .c] := rfl
  have hhole : holeIndex (prefixPatterns stewartChoralPattern 3) = 13 := by rw [hpref]; decide
  have hsym : ∀ n < 9, stewartChoralWord n = (stewartGet [.c, .c, .c] n).toBool false := by
    intro n hn
    rw [stewartChoralWord_def, infiniteStewartWord_def,
      infiniteToeplitzLimit_eq_stewartGet_of_ne_holeIndex stewartChoralPattern
        (r := 3) (by omega) (by omega), hpref]
  have hr : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, hsym, Nat.lt_add_one, Nat.reduceLT, stewartGet_cons]
  decide

/-- The alternating pattern sequence `(ab)^ω = ababab...` specifying the **Sierpiński gasket word**
(OEIS `A156595`). -/
def sierpinskiGasketPattern (n : ℕ) : StewartPattern := if n % 2 = 0 then .a else .b

/-- Definitional unfolding of `sierpinskiGasketPattern`. -/
theorem sierpinskiGasketPattern_def (n : ℕ) :
    sierpinskiGasketPattern n = if n % 2 = 0 then .a else .b := rfl

/-- The **Sierpiński gasket word** `011010010...` specified by `(ab)^ω` (OEIS `A156595`). -/
noncomputable def sierpinskiGasketWord : ℕ → Bool :=
  infiniteStewartWord false sierpinskiGasketPattern

/-- Definitional unfolding of `sierpinskiGasketWord`. -/
theorem sierpinskiGasketWord_def (n : ℕ) :
    sierpinskiGasketWord n = infiniteStewartWord false sierpinskiGasketPattern n := rfl

/-- The $3$-uniform morphism `0 ↦ 011, 1 ↦ 010` generating the Sierpiński gasket word. -/
def sierpinskiGasketMorphism : WordMorphism Bool where
  letterImage | false => [false, true, true] | true => [false, true, false]

/-- `sierpinskiGasketMorphism` is $3$-uniform. -/
theorem sierpinskiGasketMorphism_isUniform : sierpinskiGasketMorphism.IsUniform 3 :=
  (WordMorphism.isUniform_iff 3 sierpinskiGasketMorphism).mpr fun b ↦ by cases b <;> rfl

/-- `sierpinskiGasketMorphism` is prolongable on `false` (`0`). -/
theorem sierpinskiGasketMorphism_isProlongable : sierpinskiGasketMorphism.IsProlongable false :=
  (WordMorphism.isProlongable_iff sierpinskiGasketMorphism false).mpr
    ⟨sierpinskiGasketMorphism_isUniform.isNonErasing (by decide), [true, true], by decide, rfl⟩

/-- **Section 1 Sierpiński fixed-point theorem**: `sierpinskiGasketWord` is the unique fixed
point starting with `0` of the $3$-uniform morphism `0 ↦ 011, 1 ↦ 010`. -/
theorem sierpinskiGasketWord_eq_fixedPoint :
    sierpinskiGasketWord =
      sierpinskiGasketMorphism.fixedPoint sierpinskiGasketMorphism_isProlongable := by
  refine sierpinskiGasketMorphism_isProlongable.eq_fixedPoint_of_mapSeq_eq ?_ ?_
  · rw [sierpinskiGasketWord_def, infiniteStewartWord_def,
      show (0 : ℕ) = 3 * 0 + ((0 : Fin 3) : ℕ) from rfl,
      infiniteToeplitzLimit_three_mul_add sierpinskiGasketPattern 0 0]; rfl
  · funext n
    rw [mapSeq_eq_of_isUniform_three sierpinskiGasketMorphism
      sierpinskiGasketMorphism_isUniform sierpinskiGasketWord n]
    have hdiv : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
    have hn3 : n % 3 = ((Fin.ofNat 3 n : Fin 3) : ℕ) := rfl
    generalize Fin.ofNat 3 n = d at hn3
    have hn : n = 3 * (n / 3) + (d : ℕ) := by omega
    simp only [hn3]
    conv_rhs => rw [hn, sierpinskiGasketWord_def, infiniteStewartWord_def,
      infiniteToeplitzLimit_three_mul_add sierpinskiGasketPattern (n / 3) d]
    have hshift : (fun k ↦ sierpinskiGasketPattern (k + 1)) =
        StewartPattern.compl ∘ sierpinskiGasketPattern := by
      funext k; simp only [sierpinskiGasketPattern, Function.comp_apply]
      split_ifs with h1 h2 h2 <;> simp [StewartPattern.compl_def] <;> omega
    rw [hshift, infiniteToeplitzLimit_comp_compl]
    have hne_hole : infiniteToeplitzLimit sierpinskiGasketPattern (n / 3) ≠ .hole := by
      intro hh
      have hex : ∃ K : ℕ, ∀ k ≥ K, sierpinskiGasketPattern k = .e ∨
          sierpinskiGasketPattern k = .f :=
        (exists_infiniteToeplitzLimit_eq_hole_iff _).mp ⟨n / 3, hh⟩
      rcases hex with ⟨K, hK⟩
      have := hK K le_rfl
      simp only [sierpinskiGasketPattern] at this
      split_ifs at this <;> simp at this
    fin_cases d <;> dsimp
    · cases sierpinskiGasketWord (n / 3) <;> rfl
    · cases sierpinskiGasketWord (n / 3) <;> rfl
    · cases hlim : infiniteToeplitzLimit sierpinskiGasketPattern (n / 3) with
      | zero =>
        have hw : sierpinskiGasketWord (n / 3) = false := by
          simp [sierpinskiGasketWord_def, infiniteStewartWord_def, hlim]
        simp [hw, sierpinskiGasketMorphism, sierpinskiGasketPattern]
      | one =>
        have hw : sierpinskiGasketWord (n / 3) = true := by
          simp [sierpinskiGasketWord_def, infiniteStewartWord_def, hlim]
        simp [hw, sierpinskiGasketMorphism, sierpinskiGasketPattern]
      | hole => exact absurd hlim hne_hole

/-- The first $9$ symbols of the Sierpiński gasket word `sierpinskiGasketWord` are `011010010`. -/
theorem map_range_nine_sierpinskiGasketWord :
    (List.range 9).map sierpinskiGasketWord =
      [false, true, true, false, true, false, false, true, false] := by
  have hpref : prefixPatterns sierpinskiGasketPattern 3 = [.a, .b, .a] := rfl
  have hhole : holeIndex (prefixPatterns sierpinskiGasketPattern 3) = 26 := by rw [hpref]; decide
  have hsym : ∀ n < 9, sierpinskiGasketWord n = (stewartGet [.a, .b, .a] n).toBool false := by
    intro n hn
    rw [sierpinskiGasketWord_def, infiniteStewartWord_def,
      infiniteToeplitzLimit_eq_stewartGet_of_ne_holeIndex sierpinskiGasketPattern
        (r := 3) (by omega) (by omega), hpref]
  have hr : List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] := rfl
  rw [hr]
  simp only [List.map_cons, List.map_nil, hsym, Nat.lt_add_one, Nat.reduceLT, stewartGet_cons]
  decide

end Papers.arxiv_2112_12125
