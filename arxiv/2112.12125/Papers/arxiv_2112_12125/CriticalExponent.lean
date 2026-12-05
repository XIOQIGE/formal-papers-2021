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

public import PaperLib.Combinatorics.Words.BlockSubstitution.Basic
public import PaperLib.Combinatorics.Words.FractionalPower
public import PaperLib.Combinatorics.Words.Period
public import PaperLib.Combinatorics.Words.WeakSquareFree
public import Papers.arxiv_2112_12125.SquaresAndSync

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Critical Exponent of the Stewart Words (Section 8)

This module formalizes Section 8 (*Critical exponent of the Stewart words*, Theorem 6
`\label{thm5}` and Lemma 7 `\label{lemma7}`) of Gabriele Fici and Jeffrey Shallit,
*Properties of a Class of Toeplitz Words* (`arXiv:2112.12125v1`,
`fici-arxiv.tex`, lines 516–576) under standard Lean axioms:

1. **Rational and real word exponents**: `wordExponent` and `wordExponentReal` measuring
   $|w| / \mathrm{per}(w)$, together with invariance under `List.map StewartSymbol.ofBool`.
2. **Cubefreeness and $3$-power-freeness (`Walnut` `hascube`)**:
   `not_exists_cube_stewartGet`, `isCubefreeWord_stewartWord`,
   `not_exists_cube_factor_infiniteStewartWord`, `isCubefreeInf_infiniteStewartWord`,
   `isCubefreeInf_infiniteToeplitzLimit`, and `isPowerFreeWord_three_stewartWord`.
3. **Strict exponent bound `< 3`**: every nonempty finite factor of `stewartWord t` or
   `infiniteStewartWord fill t` has exponent strictly below `3`
   (`length_lt_three_mul_minimalPeriod_of_infix_stewartWord`,
   `wordExponent_lt_three_of_infix_stewartWord`, `wordExponentReal_lt_three_of_infix_stewartWord`,
   `wordExponent_lt_three_of_mem_oneSidedWordFactors_infiniteStewartWord`,
   `wordExponentReal_lt_three_of_mem_oneSidedWordFactors_infiniteStewartWord`).
4. **High-exponent boolean factors (Lemma 7 `\label{lemma7}`, `Walnut` `critexp`)**:
   for `4 ≤ t.length`, `stewartWord t` contains a boolean factor of length $3^{|t|-2} - 1$ and
   minimal period $3^{|t|-3}$, hence of exponent $3 - 1 / 3^{|t|-3} = 3 - 3^{3 - |t|}$
   (`exists_high_exponent_boolean_factor_stewartWord`,
   `lemma7_high_exponent_boolean_factor_stewartWord`).
5. **Critical exponent equal to `3` and unattained (Theorem 6 `\label{thm5}`)**:
   `criticalExponent_infiniteStewartWord` and the canonical `ENNReal` identity
   `criticalExponent_infiniteStewartWord_ennreal`
   (`InfiniteWord.criticalExponent (infiniteStewartWord fill t) = 3`).
-/

@[expose] public section

namespace Papers.arxiv_2112_12125

open PaperLib

private theorem nat_lt_three_pow (n : ℕ) : n < 3 ^ (n + 1) := by
  induction n with | zero => decide | succ _ ih => rw [pow_succ']; omega

private theorem nat_lt_three_pow_self (n : ℕ) : n < 3 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    have : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    rw [pow_succ']; omega

/-! ### 1. Word Exponent API -/

/-- The rational exponent $\exp(w) = |w| / \mathrm{per}(w) \in \mathbb{Q}$ of a finite word
`w : List α`, defined as the ratio of its length to its minimal period (taking value `0` on
`[]`). -/
noncomputable def wordExponent {α : Type*} (w : List α) : ℚ :=
  (w.length : ℚ) / (w.minimalPeriod : ℚ)

/-- Definitional unfolding of `wordExponent`. -/
theorem wordExponent_def {α : Type*} (w : List α) :
    wordExponent w = (w.length : ℚ) / (w.minimalPeriod : ℚ) := rfl

@[simp, grind =] theorem wordExponent_nil {α : Type*} :
    wordExponent ([] : List α) = 0 := by
  simp [wordExponent]

/-- The real-valued exponent $\exp(w) = |w| / \mathrm{per}(w) \in \mathbb{R}$ of a finite word
`w : List α` (taking value `0` on `[]`). -/
noncomputable def wordExponentReal {α : Type*} (w : List α) : ℝ :=
  (w.length : ℝ) / (w.minimalPeriod : ℝ)

/-- Definitional unfolding of `wordExponentReal`. -/
theorem wordExponentReal_def {α : Type*} (w : List α) :
    wordExponentReal w = (w.length : ℝ) / (w.minimalPeriod : ℝ) := rfl

@[simp, grind =] theorem wordExponentReal_nil {α : Type*} :
    wordExponentReal ([] : List α) = 0 := by
  simp [wordExponentReal]

/-- Coercing `wordExponent w : ℚ` to `ℝ` yields `wordExponentReal w`. -/
@[simp, grind =] theorem cast_wordExponent {α : Type*} (w : List α) :
    (wordExponent w : ℝ) = wordExponentReal w := by
  simp [wordExponent, wordExponentReal]

private theorem hasPeriod_map_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (w : List α) (p : ℕ) :
    (w.map f).HasBoundedPeriod p ↔ w.HasBoundedPeriod p := by
  simp only [List.hasBoundedPeriod_iff_getElem, List.length_map, List.getElem_map]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun i hi ↦ hf (h3 i hi)⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun i hi ↦ congrArg f (h3 i hi)⟩⟩

private theorem minimalPeriod_map_of_injective {α β : Type*} {f : α → β}
    (hf : Function.Injective f) (w : List α) :
    (w.map f).minimalPeriod = w.minimalPeriod := by
  simp only [List.minimalPeriod_def, hasPeriod_map_of_injective hf]

/-- Mapping a boolean word by `StewartSymbol.ofBool` preserves `wordExponent`. -/
@[simp, grind =] theorem wordExponent_map_ofBool (w : List Bool) :
    wordExponent (w.map StewartSymbol.ofBool) = wordExponent w := by
  simp [wordExponent_def, minimalPeriod_map_of_injective StewartSymbol.ofBool_injective]

/-- Mapping a boolean word by `StewartSymbol.ofBool` preserves `wordExponentReal`. -/
@[simp, grind =] theorem wordExponentReal_map_ofBool (w : List Bool) :
    wordExponentReal (w.map StewartSymbol.ofBool) = wordExponentReal w := by
  simp [wordExponentReal_def, minimalPeriod_map_of_injective StewartSymbol.ofBool_injective]

/-! ### 2. Cubefreeness and 3-Power-Freeness (`Walnut` `hascube`) -/

/-- **Walnut `hascube` evaluation (cubefreeness of finite Toeplitz words)**: no finite Toeplitz
word `stewartGet t` contains a cube of period `p ≥ 1` (`i + 3 * p ≤ 3 ^ t.length`). -/
theorem not_exists_cube_stewartGet (t : List StewartPattern) {i p : ℕ}
    (hp : 1 ≤ p) (hi : i + 3 * p ≤ 3 ^ t.length) :
    ¬ ∀ j < 2 * p, stewartGet t (i + j) = stewartGet t (i + p + j) := by
  induction p using Nat.strongRecOn generalizing t i with
  | ind p ih =>
    intro hcube
    cases t with
    | nil => simp at hi; omega
    | cons g t' =>
      rcases (show p = 1 ∨ p = 2 ∨ 3 ≤ p by omega) with rfl | rfl | hp3
      · have h01 : stewartGet (g :: t') i = stewartGet (g :: t') (i + 1) := by
          simpa using hcube 0 (by decide)
        have h12 : stewartGet (g :: t') (i + 1) = stewartGet (g :: t') (i + 2) := by
          simpa [Nat.add_assoc] using hcube 1 (by decide)
        exact not_stewartGet_cons_eq_three_adj h01 h12
      · have hmod : i % 3 = (i + 2) % 3 :=
          mod_three_eq_of_stewartGet_cons_eq_three fun k hk ↦ by
            simpa only [Nat.add_assoc] using hcube k (by omega)
        omega
      · have hmod : i % 3 = (i + p) % 3 :=
          mod_three_eq_of_stewartGet_cons_eq_three fun k hk ↦ by
            simpa only [Nat.add_assoc] using hcube k (by omega)
        have hdvd : p % 3 = 0 := by omega
        let p' := p / 3
        have hp_eq : p = 3 * p' := by omega
        have hp'1 : 1 ≤ p' := by omega
        have hp'_lt : p' < p := by omega
        have hi' : holeStart g i + 3 * p' ≤ 3 ^ t'.length :=
          holeStart_add_le (by omega)
        refine ih p' hp'_lt t' hp'1 hi' fun j' hj' ↦ ?_
        have hj : holeOffset g i + 3 * j' < 2 * p := by
          rw [show 2 * p = 3 * (2 * p') by omega]
          exact holeOffset_add_three_mul_lt hj'
        have hstep := hcube (holeOffset g i + 3 * j') hj
        have hidx : i + p + (holeOffset g i + 3 * j') =
            i + (holeOffset g i + 3 * (p' + j')) := by omega
        rw [stewartGet_cons_add_holeOffset, hidx, stewartGet_cons_add_holeOffset,
          ← Nat.add_assoc] at hstep
        exact hstep

private theorem getElem_append_three {α : Type*} (x : List α) {j : ℕ}
    (hj : j < 2 * x.length) :
    (x ++ x ++ x)[j]'(by simp; omega) =
      (x ++ x ++ x)[x.length + j]'(by simp; omega) := by
  by_cases hjp : j < x.length
  · rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left hjp,
      List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by omega)]
    congr 1; omega
  · rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by omega),
      List.getElem_append_right (by simp; omega)]
    congr 1; simp; omega

/-- Every finite Toeplitz word `stewartWord t` is cubefree (`List.IsCubefreeWord`). -/
theorem isCubefreeWord_stewartWord (t : List StewartPattern) :
    (stewartWord t).IsCubefreeWord := by
  rw [List.isCubefreeWord_iff]
  rintro u hinfix ⟨x, hx, rfl⟩
  have hp : 1 ≤ x.length := List.length_pos_of_ne_nil hx
  have hwlen : (x ++ x ++ x).length = 3 * x.length := by
    simp only [List.length_append]; omega
  rw [infix_stewartWord_iff] at hinfix
  rcases hinfix with ⟨i, hi, hget⟩
  rw [hwlen] at hi
  refine not_exists_cube_stewartGet t hp hi fun j hj ↦ ?_
  have hj1 : j < (x ++ x ++ x).length := by rw [hwlen]; omega
  have hj2 : x.length + j < (x ++ x ++ x).length := by rw [hwlen]; omega
  rw [hget j hj1, Nat.add_assoc, hget (x.length + j) hj2]
  exact getElem_append_three x hj

/-- **Cubefreeness of infinite Stewart words**: no nonempty factor `x` occurs as a cube
`x ++ x ++ x` in `infiniteStewartWord fill t`. -/
theorem not_exists_cube_factor_infiniteStewartWord
    (fill : Bool) (t : ℕ → StewartPattern) {x : List Bool} (hx : x ≠ []) :
    x ++ x ++ x ∉ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t) := by
  intro hmem
  have hwlen : (x ++ x ++ x).length = 3 * x.length := by
    simp only [List.length_append]; omega
  let ℓ := 3 * x.length + 3
  have hℓ2 : 2 ≤ ℓ := by omega
  have hw_bound : (x ++ x ++ x).length ≤ 3 ^ (ℓ - 2) := by
    rw [hwlen]; exact le_of_lt (nat_lt_three_pow (3 * x.length))
  have hinfix :=
    (mem_oneSidedWordFactors_infiniteStewartWord_iff
      fill t hℓ2 (x ++ x ++ x) hw_bound).mp hmem
  refine isCubefreeWord_stewartWord (prefixPatterns t ℓ)
    ((x ++ x ++ x).map StewartSymbol.ofBool) hinfix ?_
  exact ⟨x.map StewartSymbol.ofBool, by simp [hx], by simp only [List.map_append]⟩

/-- Every boolean infinite Stewart word `infiniteStewartWord fill t` is cubefree
(`List.IsCubefreeInf`). -/
theorem isCubefreeInf_infiniteStewartWord (fill : Bool) (t : ℕ → StewartPattern) :
    List.IsCubefreeInf (infiniteStewartWord fill t) := by
  rw [List.isCubefreeInf_iff]
  rintro u hu ⟨x, hx, rfl⟩
  rw [← InfiniteWord.mem_oneSidedWordFactors_iff_isFactorOfInf] at hu
  exact not_exists_cube_factor_infiniteStewartWord fill t hx hu

/-- Every infinite Toeplitz limit word `infiniteToeplitzLimit t` (even with a residual `.hole`)
is cubefree (`List.IsCubefreeInf`). -/
theorem isCubefreeInf_infiniteToeplitzLimit (t : ℕ → StewartPattern) :
    List.IsCubefreeInf (infiniteToeplitzLimit t) := by
  rw [List.isCubefreeInf_iff]
  rintro u ⟨i, hi⟩ ⟨x, hx, rfl⟩
  have hwlen : (x ++ x ++ x).length = 3 * x.length := by
    simp only [List.length_append]; omega
  let r := i + 3 * x.length + 1
  have hir : i + 3 * x.length < 3 ^ r := nat_lt_three_pow (i + 3 * x.length)
  rcases exists_pattern_prefix_stewartWord_eq_infiniteToeplitzLimit t r with ⟨h, hpre⟩
  let uPat := prefixPatterns t r ++ [h]
  have hpow_le : i + 3 * x.length ≤ 3 ^ uPat.length := by
    simp only [uPat, List.length_append, length_prefixPatterns, List.length_singleton,
      pow_succ']
    omega
  refine not_exists_cube_stewartGet uPat (List.length_pos_of_ne_nil hx) hpow_le fun j hj ↦ ?_
  have h1 : i + j < 3 ^ r := by omega
  have h2 : i + x.length + j < 3 ^ r := by omega
  rw [hpre (i + j) h1, hpre (i + x.length + j) h2]
  have hg1 : infiniteToeplitzLimit t (i + j) = (x ++ x ++ x)[j]'(by rw [hwlen]; omega) := by
    have harg := congrArg (fun l : List StewartSymbol ↦ l[j]?) hi
    rw [List.getElem?_eq_getElem (by simp; omega),
      List.getElem?_eq_getElem (by rw [hwlen]; omega), List.getElem_infSlice,
      Option.some.injEq] at harg
    exact harg
  have hg2 : infiniteToeplitzLimit t (i + x.length + j) =
      (x ++ x ++ x)[x.length + j]'(by rw [hwlen]; omega) := by
    have harg := congrArg (fun l : List StewartSymbol ↦ l[x.length + j]?) hi
    rw [List.getElem?_eq_getElem (by simp; omega),
      List.getElem?_eq_getElem (by rw [hwlen]; omega), List.getElem_infSlice,
      Option.some.injEq] at harg
    simpa only [Nat.add_assoc] using harg
  rw [hg1, hg2]
  exact getElem_append_three x hj

/-- Every finite Toeplitz word `stewartWord t` is $3$-power-free (`List.IsPowerFreeWord 3`). -/
theorem isPowerFreeWord_three_stewartWord (t : List StewartPattern) :
    List.IsPowerFreeWord 3 (stewartWord t) := by
  rw [List.isPowerFreeWord_iff_hasBoundedPeriod]
  intro u hinfix p hp hle
  have hp_pos : 1 ≤ p := hp.pos
  have hlen3 : 3 * p ≤ u.length := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hp_pos)] at hle
    exact_mod_cast hle
  rw [infix_stewartWord_iff] at hinfix
  rcases hinfix with ⟨i, hi, hget⟩
  refine not_exists_cube_stewartGet t (i := i) (p := p) hp_pos (by omega) fun j hj ↦ ?_
  have hj1 : j < u.length := by omega
  have hj2 : j + p < u.length := by omega
  rw [hget j hj1, Nat.add_assoc, Nat.add_comm p j, hget (j + p) hj2]
  exact hp.getElem_eq_add hj2

/-! ### 3. Strict Exponent Upper Bound `< 3` on Finite Factors -/

/-- Every nonempty factor `w <:+: stewartWord t` has length strictly less than
`3 * w.minimalPeriod`. -/
theorem length_lt_three_mul_minimalPeriod_of_infix_stewartWord
    {t : List StewartPattern} {w : List StewartSymbol} (hw : w ≠ [])
    (hinfix : w <:+: stewartWord t) :
    w.length < 3 * w.minimalPeriod := by
  by_contra! hge
  have hp_pos : 0 < w.minimalPeriod := List.minimalPeriod_pos hw
  have hper : w.HasBoundedPeriod w.minimalPeriod :=
    List.hasBoundedPeriod_minimalPeriod
      ⟨w.length, List.hasBoundedPeriod_length (List.length_pos_of_ne_nil hw)⟩
  refine (List.isPowerFreeWord_iff_hasBoundedPeriod.mp
    (isPowerFreeWord_three_stewartWord t)) w hinfix w.minimalPeriod hper ?_
  rw [le_div_iff₀ (Nat.cast_pos.mpr hp_pos)]
  exact_mod_cast hge

/-- Every nonempty factor `w <:+: stewartWord t` has rational word exponent `wordExponent w < 3`.
-/
theorem wordExponent_lt_three_of_infix_stewartWord
    {t : List StewartPattern} {w : List StewartSymbol} (hw : w ≠ [])
    (hinfix : w <:+: stewartWord t) :
    wordExponent w < 3 := by
  rw [wordExponent_def]
  have hp_pos : (0 : ℚ) < (w.minimalPeriod : ℚ) :=
    Nat.cast_pos.mpr (List.minimalPeriod_pos hw)
  rw [div_lt_iff₀ hp_pos]
  exact_mod_cast length_lt_three_mul_minimalPeriod_of_infix_stewartWord hw hinfix

/-- Every nonempty factor `w <:+: stewartWord t` has real word exponent
`wordExponentReal w < 3`. -/
theorem wordExponentReal_lt_three_of_infix_stewartWord
    {t : List StewartPattern} {w : List StewartSymbol} (hw : w ≠ [])
    (hinfix : w <:+: stewartWord t) :
    wordExponentReal w < 3 := by
  rw [← cast_wordExponent]
  exact_mod_cast wordExponent_lt_three_of_infix_stewartWord hw hinfix

/-- Every nonempty factor `w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t)`
satisfies `wordExponent w < 3`. -/
theorem wordExponent_lt_three_of_mem_oneSidedWordFactors_infiniteStewartWord
    (fill : Bool) (t : ℕ → StewartPattern) {w : List Bool}
    (hw_mem : w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t))
    (hw : w ≠ []) :
    wordExponent w < 3 := by
  let ℓ := w.length + 3
  have hℓ2 : 2 ≤ ℓ := by omega
  have hw_bound : w.length ≤ 3 ^ (ℓ - 2) := le_of_lt (nat_lt_three_pow w.length)
  have hinfix :=
    (mem_oneSidedWordFactors_infiniteStewartWord_iff fill t hℓ2 w hw_bound).mp hw_mem
  rw [← wordExponent_map_ofBool]
  exact wordExponent_lt_three_of_infix_stewartWord (by simp [hw]) hinfix

/-- Every nonempty factor `w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t)`
satisfies `wordExponentReal w < 3`. -/
theorem wordExponentReal_lt_three_of_mem_oneSidedWordFactors_infiniteStewartWord
    (fill : Bool) (t : ℕ → StewartPattern) {w : List Bool}
    (hw_mem : w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t))
    (hw : w ≠ []) :
    wordExponentReal w < 3 := by
  rw [← cast_wordExponent]
  exact_mod_cast wordExponent_lt_three_of_mem_oneSidedWordFactors_infiniteStewartWord
    fill t hw_mem hw

/-! ### 4. High-Exponent Boolean Factors (Lemma 7, `Walnut` `critexp`) -/

private theorem list_drop_three_of_three_le_length {α : Type*} {t : List α}
    (ht : 3 ≤ t.length) :
    ∃ (t₀ : List α) (g₁ g₂ g₃ : α),
      t = t₀ ++ [g₁, g₂, g₃] ∧ t₀.length = t.length - 3 := by
  have hd : (t.drop (t.length - 3)).length = 3 := by simp; omega
  rcases hdrop : t.drop (t.length - 3) with _ | ⟨g₁, _ | ⟨g₂, _ | ⟨g₃, _ | _⟩⟩⟩
  · rw [hdrop] at hd; simp at hd
  · rw [hdrop] at hd; simp at hd
  · rw [hdrop] at hd; simp at hd
  · refine ⟨t.take (t.length - 3), g₁, g₂, g₃, ?_, by simp⟩
    rw [← hdrop, List.take_append_drop]
  · rw [hdrop] at hd; simp at hd

private theorem add_mod_ne_of_lt_three_mul {p h₀ m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m < 3 * p) (hne1 : m ≠ p) (hne2 : m ≠ 2 * p) :
    (h₀ + m) % p ≠ h₀ := by
  intro hEq
  have hdm := Nat.div_add_mod (h₀ + m) p
  rw [hEq] at hdm
  generalize (h₀ + m) / p = d at hdm
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ 3 ≤ d by omega) with rfl | rfl | rfl | hd3
  · omega
  · exact hne1 (by omega)
  · exact hne2 (by omega)
  · have : p * 3 ≤ p * d := Nat.mul_le_mul_left p hd3
    omega

private theorem stewartGet_append_triple_shifted (t₀ : List StewartPattern)
    (g₁ g₂ g₃ : StewartPattern) (q m : ℕ) (hm1 : 1 ≤ m)
    (hm2 : m < 3 * 3 ^ t₀.length) :
    stewartGet (t₀ ++ [g₁, g₂, g₃])
        ((q - 1) * 3 ^ t₀.length + holeIndex t₀ + m) =
      if m = 3 ^ t₀.length then stewartGet [g₁, g₂, g₃] (q - 1 + 1)
      else if m = 2 * 3 ^ t₀.length then stewartGet [g₁, g₂, g₃] (q - 1 + 2)
      else stewartGet t₀ ((holeIndex t₀ + m) % 3 ^ t₀.length) := by
  have hp_pos : 0 < 3 ^ t₀.length := Nat.pow_pos (by decide)
  have hh₀ : holeIndex t₀ < 3 ^ t₀.length := holeIndex_lt t₀
  rw [stewartGet_append]
  have hmod_eq : ((q - 1) * 3 ^ t₀.length + holeIndex t₀ + m) % 3 ^ t₀.length =
      (holeIndex t₀ + m) % 3 ^ t₀.length := by
    rw [Nat.add_assoc, Nat.mul_comm (q - 1) (3 ^ t₀.length), Nat.mul_add_mod]
  rw [hmod_eq]
  by_cases hm_p : m = 3 ^ t₀.length
  · have h1 : (holeIndex t₀ + m) % 3 ^ t₀.length = holeIndex t₀ := by
      rw [hm_p, Nat.add_mod_right, Nat.mod_eq_of_lt hh₀]
    have h2 : ((q - 1) * 3 ^ t₀.length + holeIndex t₀ + m) / 3 ^ t₀.length = q - 1 + 1 := by
      have hrew : (q - 1) * 3 ^ t₀.length + holeIndex t₀ + m =
          3 ^ t₀.length * (q - 1 + 1) + holeIndex t₀ := by rw [hm_p]; ring
      rw [hrew, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hh₀, Nat.add_zero]
    rw [h1, h2]
    simp only [hm_p, ↓reduceIte]
  · by_cases hm_2p : m = 2 * 3 ^ t₀.length
    · have h1 : (holeIndex t₀ + m) % 3 ^ t₀.length = holeIndex t₀ := by
        rw [hm_2p, Nat.mul_comm 2 (3 ^ t₀.length), Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hh₀]
      have h2 : ((q - 1) * 3 ^ t₀.length + holeIndex t₀ + m) / 3 ^ t₀.length = q - 1 + 2 := by
        have hrew : (q - 1) * 3 ^ t₀.length + holeIndex t₀ + m =
            3 ^ t₀.length * (q - 1 + 2) + holeIndex t₀ := by rw [hm_2p]; ring
        rw [hrew, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hh₀, Nat.add_zero]
      rw [h1, h2]
      simp only [hm_p, ↓reduceIte]
      simp only [hm_2p, ↓reduceIte]
    · have hne : (holeIndex t₀ + m) % 3 ^ t₀.length ≠ holeIndex t₀ :=
        add_mod_ne_of_lt_three_mul hm1 hm2 hm_p hm_2p
      simp only [hm_p, hm_2p, hne, ↓reduceIte]

/-- **High-exponent boolean factors of finite Toeplitz words (Walnut `critexp` evaluation)**:
for every finite pattern sequence `t : List StewartPattern` of length `4 ≤ t.length`, there exists
an index `i` with `i + 3 * 3 ^ (t.length - 3) ≤ 3 ^ t.length` such that the slice of length
$3^{|t| - 2} - 1 = 3 \cdot 3^{|t| - 3} - 1$ starting at `i` is boolean and has period
$3^{|t| - 3}$. -/
theorem exists_high_exponent_boolean_factor_stewartWord (t : List StewartPattern)
    (ht : 4 ≤ t.length) :
    ∃ i : ℕ, i + 3 * 3 ^ (t.length - 3) ≤ 3 ^ t.length ∧
      (∀ k < 3 ^ (t.length - 2) - 1, (stewartGet t (i + k)).isBoolean = true) ∧
      ∀ k < 2 * 3 ^ (t.length - 3) - 1,
        stewartGet t (i + k) = stewartGet t (i + 3 ^ (t.length - 3) + k) := by
  rcases list_drop_three_of_three_le_length (by omega : 3 ≤ t.length) with
    ⟨t₀, g₁, g₂, g₃, htEq, hlen₀⟩
  let p := 3 ^ t₀.length
  have hp_eq : p = 3 ^ (t.length - 3) := by simp [p, hlen₀]
  have hp_pos : 0 < p := Nat.pow_pos (by decide)
  have h3p : 3 ^ (t.length - 2) = 3 * p := by
    have : t.length - 2 = t₀.length + 1 := by omega
    rw [this, pow_succ']
  have h27p : 3 ^ t.length = 27 * p := by
    have : t.length = t₀.length + 3 := by omega
    rw [this, pow_add]; dsimp [p]; omega
  have hh₀ : holeIndex t₀ < p := holeIndex_lt t₀
  rcases exists_mem_Icc_one_twentyfour_boolean_square_order_one g₁ g₂ g₃ with
    ⟨q, hqmem, hqbool, hqeq⟩
  rw [Finset.mem_Icc] at hqmem
  have hq1 : q - 1 + 1 = q := by omega
  have hq2 : q - 1 + 2 = q + 1 := by omega
  let i := (q - 1) * p + holeIndex t₀ + 1
  refine ⟨i, ?_, ?_, ?_⟩
  · rw [← hp_eq, h27p]
    have : (q - 1 + 3) * p ≤ 26 * p := Nat.mul_le_mul_right p (by omega)
    dsimp [i]; linarith
  · intro k hk
    rw [h3p] at hk
    have hrew : i + k = (q - 1) * 3 ^ t₀.length + holeIndex t₀ + (1 + k) := by dsimp [i, p]; omega
    rw [htEq, hrew,
      stewartGet_append_triple_shifted t₀ g₁ g₂ g₃ q (1 + k) (by omega)
        (by dsimp [p] at hk; omega),
      hq1, hq2]
    split_ifs with h1 h2
    · exact hqbool
    · exact hqeq ▸ hqbool
    · apply (isBoolean_stewartGet_iff (Nat.mod_lt _ hp_pos)).mpr
      exact add_mod_ne_of_lt_three_mul (by omega) (by dsimp [p] at hk; omega) h1 h2
  · intro k hk
    rw [← hp_eq] at hk ⊢
    have hrew1 : i + k = (q - 1) * 3 ^ t₀.length + holeIndex t₀ + (1 + k) := by
      dsimp [i, p]; omega
    have hrew2 : i + p + k = (q - 1) * 3 ^ t₀.length + holeIndex t₀ + (1 + k + p) := by
      dsimp [i, p]; omega
    rw [htEq, hrew1, hrew2,
      stewartGet_append_triple_shifted t₀ g₁ g₂ g₃ q (1 + k) (by omega)
        (by dsimp [p] at hk; omega),
      stewartGet_append_triple_shifted t₀ g₁ g₂ g₃ q (1 + k + p) (by omega)
        (by dsimp [p] at hk ⊢; omega),
      hq1, hq2]
    change (if 1 + k = p then stewartGet [g₁, g₂, g₃] q
        else if 1 + k = 2 * p then stewartGet [g₁, g₂, g₃] (q + 1)
        else stewartGet t₀ ((holeIndex t₀ + (1 + k)) % p)) =
      if 1 + k + p = p then stewartGet [g₁, g₂, g₃] q
      else if 1 + k + p = 2 * p then stewartGet [g₁, g₂, g₃] (q + 1)
      else stewartGet t₀ ((holeIndex t₀ + (1 + k + p)) % p)
    by_cases h1 : 1 + k = p
    · have h2 : 2 * p ≠ p := by omega
      have h3 : 1 + k + p = 2 * p := by omega
      simp only [h3, h2, ↓reduceIte]
      simp only [h1, ↓reduceIte, hqeq]
    · have h1' : 1 + k ≠ 2 * p := by omega
      have h2' : 1 + k + p ≠ p := by omega
      have h3' : 1 + k + p ≠ 2 * p := by omega
      have hmod : (holeIndex t₀ + (1 + k + p)) % p = (holeIndex t₀ + (1 + k)) % p := by
        rw [← Nat.add_assoc, Nat.add_mod_right]
      simp only [h1, h1', h2', h3', ↓reduceIte, hmod]

/-- **Lemma 7**: for every finite pattern sequence `t` of length
`4 ≤ t.length`, `stewartWord t` contains a boolean factor `w` of length $3^{|t| - 2} - 1$ and
minimal period $3^{|t| - 3}$, hence of word exponent $3 - 1 / 3^{|t| - 3} = 3 - 3^{3 - |t|}$. -/
theorem lemma7_high_exponent_boolean_factor_stewartWord (t : List StewartPattern)
    (ht : 4 ≤ t.length) :
    ∃ w : List Bool,
      w.map StewartSymbol.ofBool <:+: stewartWord t ∧
      w.length = 3 ^ (t.length - 2) - 1 ∧
      w.minimalPeriod = 3 ^ (t.length - 3) ∧
      wordExponentReal w = 3 - 1 / (3 : ℝ) ^ (t.length - 3) ∧
      wordExponentReal w = 3 - (3 : ℝ) ^ (3 - (t.length : ℤ)) := by
  rcases exists_high_exponent_boolean_factor_stewartWord t ht with ⟨i, hi, hbool, hper⟩
  let p := 3 ^ (t.length - 3)
  have hp_ge3 : 3 ≤ p := by
    have : 3 ^ 1 ≤ 3 ^ (t.length - 3) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [p] using this
  let L := 3 ^ (t.length - 2) - 1
  have hL_eq : L = 3 * p - 1 := by
    have hpow : 3 ^ (t.length - 2) = 3 * p := by
      rw [show t.length - 2 = (t.length - 3) + 1 by omega, pow_succ']
    simp [L, p, hpow]
  let w : List Bool := (List.range L).map (fun k ↦ (stewartGet t (i + k)).toBool false)
  have hw_len : w.length = L := by simp [w]
  have hw_ne : w ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    rw [hw_len, hL_eq, List.length_nil] at this
    omega
  have hinfix : w.map StewartSymbol.ofBool <:+: stewartWord t := by
    rw [infix_stewartWord_iff]
    refine ⟨i, ?_, fun k hk ↦ ?_⟩
    · simp only [List.length_map, hw_len, hL_eq]
      dsimp [p] at hi ⊢; omega
    · simp only [List.length_map, hw_len] at hk
      simp only [w, List.getElem_map, List.getElem_range]
      exact (StewartSymbol.ofBool_toBool_of_isBoolean (hbool k hk) false).symm
  have hw_hasPeriod : w.HasBoundedPeriod p := by
    rw [← hasPeriod_map_of_injective StewartSymbol.ofBool_injective,
      List.hasBoundedPeriod_iff_getElem]
    simp only [List.length_map, hw_len, hL_eq]
    refine ⟨by omega, by omega, fun k hk ↦ ?_⟩
    have hk1 : k < 3 ^ (t.length - 2) - 1 := by change k < L; rw [hL_eq]; omega
    have hk2 : k + p < 3 ^ (t.length - 2) - 1 := by change k + p < L; rw [hL_eq]; omega
    have h1 := StewartSymbol.ofBool_toBool_of_isBoolean (hbool k hk1) false
    have h2 := StewartSymbol.ofBool_toBool_of_isBoolean (hbool (k + p) hk2) false
    simp only [w, List.getElem_map, List.getElem_range]
    rw [h1, h2, show i + (k + p) = i + p + k by omega]
    exact hper k (by dsimp [p] at hk; omega)
  have hw_minPer : w.minimalPeriod = p := by
    have hle : w.minimalPeriod ≤ p := List.minimalPeriod_le hw_hasPeriod
    have hlt3 :=
      length_lt_three_mul_minimalPeriod_of_infix_stewartWord (by simp [hw_ne]) hinfix
    rw [List.length_map, minimalPeriod_map_of_injective StewartSymbol.ofBool_injective,
      hw_len, hL_eq] at hlt3
    omega
  have hw_exp : wordExponentReal w = 3 - 1 / (3 : ℝ) ^ (t.length - 3) := by
    rw [wordExponentReal_def, hw_len, hw_minPer, hL_eq]
    have hp_pos_real : (0 : ℝ) < (3 : ℝ) ^ (t.length - 3) := by positivity
    have hcast : ((3 * p - 1 : ℕ) : ℝ) = 3 * (3 : ℝ) ^ (t.length - 3) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp [p]
    rw [hcast, Nat.cast_pow, Nat.cast_ofNat, sub_div, mul_div_cancel_right₀ 3 hp_pos_real.ne']
  have hexp_int : (3 : ℤ) - (t.length : ℤ) = -((t.length - 3 : ℕ) : ℤ) := by omega
  have hw_exp_zpow : wordExponentReal w = 3 - (3 : ℝ) ^ (3 - (t.length : ℤ)) := by
    rw [hw_exp, hexp_int, zpow_neg, zpow_natCast, one_div]
  exact ⟨w, hinfix, hw_len, hw_minPer, hw_exp, hw_exp_zpow⟩

/-! ### 5. Critical Exponent of Infinite Stewart Words (Theorem 6) -/

/-- For every `fill : Bool`, `t : ℕ → StewartPattern`, and `m ≥ 1`, `infiniteStewartWord fill t`
contains a nonempty factor `w` of length $3^{m + 1} - 1$ and minimal period $3^m$, hence of real
word exponent $3 - 1 / 3^m$. -/
theorem exists_factor_infiniteStewartWord_wordExponentReal_eq
    (fill : Bool) (t : ℕ → StewartPattern) {m : ℕ} (hm : 1 ≤ m) :
    ∃ w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t),
      w ≠ [] ∧ w.length = 3 ^ (m + 1) - 1 ∧ w.minimalPeriod = 3 ^ m ∧
      wordExponentReal w = 3 - 1 / (3 : ℝ) ^ m := by
  let ℓ := m + 3
  have hℓ4 : 4 ≤ (prefixPatterns t ℓ).length := by simp [ℓ]; omega
  rcases lemma7_high_exponent_boolean_factor_stewartWord (prefixPatterns t ℓ) hℓ4 with
    ⟨w, hinfix, hw_len, hw_minPer, hw_exp, _⟩
  simp only [length_prefixPatterns, show ℓ - 2 = m + 1 by omega,
    show ℓ - 3 = m by omega] at hinfix hw_len hw_minPer hw_exp
  have hpow9 : 9 ≤ 3 ^ (m + 1) := by
    have : 3 ^ 2 ≤ 3 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hw_ne : w ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    rw [hw_len, List.length_nil] at this
    omega
  have hw_mem : w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t) := by
    refine (mem_oneSidedWordFactors_infiniteStewartWord_iff fill t (ℓ := ℓ) (by omega) w
      ?_).mpr hinfix
    rw [hw_len]; simp [ℓ]
  exact ⟨w, hw_mem, hw_ne, hw_len, hw_minPer, hw_exp⟩

/-- For every `fill : Bool`, `t : ℕ → StewartPattern`, and `ε > 0`, `infiniteStewartWord fill t`
contains a nonempty factor `w` with `3 - ε < wordExponentReal w`. -/
theorem exists_factor_infiniteStewartWord_wordExponentReal_gt
    (fill : Bool) (t : ℕ → StewartPattern) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t),
      w ≠ [] ∧ 3 - ε < wordExponentReal w := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  let m := max N 1
  have hm1 : 1 ≤ m := le_max_right N 1
  rcases exists_factor_infiniteStewartWord_wordExponentReal_eq fill t hm1 with
    ⟨w, hw_mem, hw_ne, _, _, hw_exp⟩
  refine ⟨w, hw_mem, hw_ne, ?_⟩
  rw [hw_exp]
  have hm_lt : (m : ℝ) < (3 : ℝ) ^ m := by exact_mod_cast nat_lt_three_pow_self m
  have h1 : 1 / ε < (3 : ℝ) ^ m :=
    lt_trans (lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)) hm_lt
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have h2 : 1 / (3 : ℝ) ^ m < ε := by
    rw [div_lt_iff₀ hpow_pos]
    have := (div_lt_iff₀ hε).mp h1
    linarith
  linarith

/-- The set of real word exponents of nonempty factors of `infiniteStewartWord fill t` is nonempty
and bounded above by `3`. -/
theorem nonempty_and_bddAbove_wordExponentReal_infiniteStewartWord
    (fill : Bool) (t : ℕ → StewartPattern) :
    {e : ℝ | ∃ w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t),
      w ≠ [] ∧ e = wordExponentReal w}.Nonempty ∧
    BddAbove {e : ℝ | ∃ w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t),
      w ≠ [] ∧ e = wordExponentReal w} := by
  refine ⟨?_, ?_⟩
  · rcases exists_factor_infiniteStewartWord_wordExponentReal_eq fill t le_rfl with
      ⟨w, hw_mem, hw_ne, _, _, _⟩
    exact ⟨wordExponentReal w, w, hw_mem, hw_ne, rfl⟩
  · refine ⟨3, fun e he ↦ ?_⟩
    rcases he with ⟨w, hw_mem, hw_ne, rfl⟩
    exact le_of_lt
      (wordExponentReal_lt_three_of_mem_oneSidedWordFactors_infiniteStewartWord
        fill t hw_mem hw_ne)

/-- **Theorem 6 (`\label{thm5}`, critical exponent of the Stewart words)**: for every
`fill : Bool` and `t : ℕ → StewartPattern`, the critical exponent (supremum of real word exponents
over all nonempty finite factors) of `infiniteStewartWord fill t` is `3`, and no nonempty finite
factor attains exponent `3`. -/
theorem criticalExponent_infiniteStewartWord
    (fill : Bool) (t : ℕ → StewartPattern) :
    sSup {e : ℝ | ∃ w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t),
      w ≠ [] ∧ e = wordExponentReal w} = 3 ∧
    ∀ w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t),
      w ≠ [] → wordExponentReal w < 3 := by
  rcases nonempty_and_bddAbove_wordExponentReal_infiniteStewartWord fill t with ⟨hne, hbdd⟩
  refine ⟨le_antisymm ?_ ?_, fun w hw_mem hw_ne ↦
    wordExponentReal_lt_three_of_mem_oneSidedWordFactors_infiniteStewartWord fill t hw_mem hw_ne⟩
  · refine csSup_le hne fun e he ↦ ?_
    rcases he with ⟨w, hw_mem, hw_ne, rfl⟩
    exact le_of_lt
      (wordExponentReal_lt_three_of_mem_oneSidedWordFactors_infiniteStewartWord
        fill t hw_mem hw_ne)
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rcases exists_factor_infiniteStewartWord_wordExponentReal_gt fill t hε with
      ⟨w, hw_mem, hw_ne, hgt⟩
    have hle_sup : wordExponentReal w ≤
        sSup {e : ℝ | ∃ w ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t),
          w ≠ [] ∧ e = wordExponentReal w} :=
      le_csSup hbdd ⟨w, hw_mem, hw_ne, rfl⟩
    linarith

/-- Canonical `ENNReal` critical exponent (`InfiniteWord.criticalExponent`) of every infinite
Stewart word equals `3`. -/
theorem criticalExponent_infiniteStewartWord_ennreal
    (fill : Bool) (t : ℕ → StewartPattern) :
    InfiniteWord.criticalExponent (infiniteStewartWord fill t) = 3 := by
  refine le_antisymm ?_ ?_
  · rw [InfiniteWord.criticalExponent_def]
    refine sSup_le ?_
    rintro _ ⟨v, p, _, hfac, hwp, rfl⟩
    rw [InfiniteWord.hasWordPeriod_def] at hwp
    rcases hwp with ⟨hp, hper⟩
    have hv_le : v.length ≤ 3 * p := by
      by_contra! hgt
      have hv_mem : v ∈ InfiniteWord.oneSidedWordFactors (infiniteStewartWord fill t) :=
        InfiniteWord.mem_oneSidedWordFactors_iff_isFactorOfInf.mpr hfac
      let ℓ := v.length + 3
      have hinfix :=
        (mem_oneSidedWordFactors_infiniteStewartWord_iff
          fill t (ℓ := ℓ) (by omega) v (le_of_lt (nat_lt_three_pow v.length))).mp hv_mem
      rw [infix_stewartWord_iff] at hinfix
      rcases hinfix with ⟨i, hi, hget⟩
      simp only [List.length_map, length_prefixPatterns] at hi hget
      refine not_exists_cube_stewartGet (prefixPatterns t ℓ) (i := i) (p := p) hp
        (by simp only [length_prefixPatterns]; omega) fun j hj ↦ ?_
      have hj1 : j < v.length := by omega
      have hj2 : j + p < v.length := by omega
      rw [hget j hj1, Nat.add_assoc, Nat.add_comm p j, hget (j + p) hj2, List.getElem_map,
        List.getElem_map, hper j hj2]
    rw [ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hp.ne') (ENNReal.natCast_ne_top p)]
    exact_mod_cast hv_le
  · by_contra! hlt
    have hne_top : InfiniteWord.criticalExponent (infiniteStewartWord fill t) ≠ ⊤ := hlt.ne_top
    let x : ℝ := (InfiniteWord.criticalExponent (infiniteStewartWord fill t)).toReal
    have hx_eq : ENNReal.ofReal x = InfiniteWord.criticalExponent (infiniteStewartWord fill t) :=
      ENNReal.ofReal_toReal hne_top
    have hx_lt : x < 3 := by
      by_contra! hge
      have h3le : (3 : ENNReal) ≤ InfiniteWord.criticalExponent (infiniteStewartWord fill t) := by
        rw [← hx_eq, show (3 : ENNReal) = ENNReal.ofReal 3 by norm_num]
        exact ENNReal.ofReal_le_ofReal hge
      exact (not_le_of_gt hlt) h3le
    let ε := 3 - x
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    let m := max N 1
    rcases exists_factor_infiniteStewartWord_wordExponentReal_eq fill t (le_max_right N 1) with
      ⟨w, hw_mem, hw_ne, _, _, hw_exp⟩
    have hm_lt : (m : ℝ) < (3 : ℝ) ^ m := by exact_mod_cast nat_lt_three_pow_self m
    have h1 : 1 / ε < (3 : ℝ) ^ m :=
      lt_trans (lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)) hm_lt
    have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    have h2 : 1 / (3 : ℝ) ^ m < ε := by
      rw [div_lt_iff₀ hpow_pos]
      have := (div_lt_iff₀ hε).mp h1
      linarith
    have hx_lt_w : x < wordExponentReal w := by rw [hw_exp]; dsimp [ε] at h2; linarith
    have hp_b : w.HasBoundedPeriod w.minimalPeriod :=
      List.hasBoundedPeriod_minimalPeriod
        ⟨w.length, List.hasBoundedPeriod_length (List.length_pos_of_ne_nil hw_ne)⟩
    have hp_w : InfiniteWord.HasWordPeriod w w.minimalPeriod := by
      rw [InfiniteWord.hasWordPeriod_def]
      exact ⟨hp_b.pos, fun i hi ↦ hp_b.getElem_eq_add hi⟩
    have hfac : List.IsFactorOfInf w (infiniteStewartWord fill t) :=
      InfiniteWord.mem_oneSidedWordFactors_iff_isFactorOfInf.mp hw_mem
    have hle_E : (w.length : ENNReal) / (w.minimalPeriod : ENNReal) ≤
        InfiniteWord.criticalExponent (infiniteStewartWord fill t) :=
      InfiniteWord.le_criticalExponent_of_isFactorOfInf_hasWordPeriod hw_ne hfac hp_w
    have hofReal : ENNReal.ofReal (wordExponentReal w) =
        (w.length : ENNReal) / (w.minimalPeriod : ENNReal) := by
      rw [wordExponentReal_def,
        ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (List.minimalPeriod_pos hw_ne)),
        ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [← hofReal, ← hx_eq, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle_E
    linarith

end Papers.arxiv_2112_12125
