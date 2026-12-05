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

public import PaperLib.Combinatorics.Words.InfiniteWord
public import Papers.arxiv_2112_12125.InfiniteWords
public import TauCeti.Computability.AutomaticSequence
public import TauCeti.Computability.AutomaticSequence.Kernel

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Automatic Stewart Words and Worked Example 12 (Section 12)

This module formalizes **Section 12** (*Automatic Stewart words*, lines 755–802, Theorem 11 and
Example 12 / Figure 6 `\label{fig7}` `adad.pdf`) of Gabriele Fici and Jeffrey Shallit, *Properties
of a Class of Toeplitz Words* (`arXiv:2112.12125v1`,
`fici-arxiv.tex`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Base-$3$ recurrence and pattern recovery**:
   one-step base-$3$ substitution recurrence (`infiniteStewartWord_three_mul_add`), unique recovery
   of the initial Stewart pattern `t 0` from the first `9` entries of `infiniteStewartWord fill t`
   (`recoverFirstPattern`, `recoverFirstPattern_infiniteStewartWord`), and injectivity of
   `infiniteStewartWord fill` in the pattern sequence `t : ℕ → StewartPattern`
   (`infiniteStewartWord_injective`).
2. **Exact $3$-kernel and automaticity characterization (Theorem 11)**:
   explicit characterization of `TauCeti.kernel 3 (infiniteStewartWord fill t)` as the shifted
   Stewart words `infiniteStewartWord fill (fun m ↦ t (m + k))` together with the two constant
   boolean sequences (`kernel_three_infiniteStewartWord`), yielding the equivalence
   `TauCeti.IsAutomatic 3 (infiniteStewartWord fill t) ↔`
   `InfiniteWord.IsEventuallyPeriodicOneSided t` (`isAutomatic_infiniteStewartWord_iff`).
3. **Worked Example 12 and Figure 6 (`adad.pdf`)**:
   formalization of the exact $4$-state base-$3$ DFAO depicted in `adad.pdf` (`fig7DFAO`), proof
   that `fig7DFAO` computes `infiniteStewartWord false aePattern` ($T((\texttt{ae})^\omega)$,
   `fig7DFAO_computes_aePattern`), counterexample at index `n = 2` showing that `fig7DFAO` does
   not compute `infiniteStewartWord false adPattern` (`fig7DFAO_eval_two_ne_adPattern`), and
   formalization of the repaired $4$-state DFAO `adadDFAO` computing
   `infiniteStewartWord false adPattern` (`adadDFAO_computes_adPattern`).
-/

@[expose] public section

namespace Papers.arxiv_2112_12125

/-! ### 1. Base-3 Substitution Recurrence and Initial Pattern Recovery -/

/-- Base-$3$ one-step substitution recurrence for `infiniteStewartWord`: at index `3 * n + d`
(`d : Fin 3`), `infiniteStewartWord fill t` evaluates to the shifted Stewart word
`infiniteStewartWord fill (fun k ↦ t (k + 1)) n` when `d = (t 0).holePos`, and to
`((t 0).patternGet d).toBool fill` otherwise. -/
theorem infiniteStewartWord_three_mul_add
    (fill : Bool) (t : ℕ → StewartPattern) (n : ℕ) (d : Fin 3) :
    infiniteStewartWord fill t (3 * n + d) =
      if d = (t 0).holePos then infiniteStewartWord fill (fun k ↦ t (k + 1)) n
      else ((t 0).patternGet d).toBool fill := by
  rw [infiniteStewartWord_def, infiniteToeplitzLimit_three_mul_add]
  split_ifs <;> rfl

/-- At `3 * n + (t 0).zeroPos`, `infiniteStewartWord fill t` takes the value `false`. -/
@[simp, grind =] theorem infiniteStewartWord_three_mul_add_zeroPos
    (fill : Bool) (t : ℕ → StewartPattern) (n : ℕ) :
    infiniteStewartWord fill t (3 * n + (t 0).zeroPos) = false := by
  rw [infiniteStewartWord_three_mul_add]
  have hne : (t 0).zeroPos ≠ (t 0).holePos := by generalize t 0 = g; cases g <;> decide
  simp [hne, StewartPattern.patternGet_zeroPos]

/-- At `3 * n + (t 0).onePos`, `infiniteStewartWord fill t` takes the value `true`. -/
@[simp, grind =] theorem infiniteStewartWord_three_mul_add_onePos
    (fill : Bool) (t : ℕ → StewartPattern) (n : ℕ) :
    infiniteStewartWord fill t (3 * n + (t 0).onePos) = true := by
  rw [infiniteStewartWord_three_mul_add]
  have hne : (t 0).onePos ≠ (t 0).holePos := by generalize t 0 = g; cases g <;> decide
  simp [hne, StewartPattern.patternGet_onePos]

/-- At `(t 0).zeroPos`, `infiniteStewartWord fill t` takes the value `false`. -/
@[simp, grind =] theorem infiniteStewartWord_zeroPos
    (fill : Bool) (t : ℕ → StewartPattern) :
    infiniteStewartWord fill t (t 0).zeroPos = false := by
  simpa using infiniteStewartWord_three_mul_add_zeroPos fill t 0

/-- At `(t 0).onePos`, `infiniteStewartWord fill t` takes the value `true`. -/
@[simp, grind =] theorem infiniteStewartWord_onePos
    (fill : Bool) (t : ℕ → StewartPattern) :
    infiniteStewartWord fill t (t 0).onePos = true := by
  simpa using infiniteStewartWord_three_mul_add_onePos fill t 0

/-- An infinite Stewart word `infiniteStewartWord fill t` is never a constant boolean sequence. -/
theorem infiniteStewartWord_ne_const
    (fill : Bool) (t : ℕ → StewartPattern) (b : Bool) :
    infiniteStewartWord fill t ≠ fun _ ↦ b := by
  intro h
  cases b with
  | false =>
    have h1 := congrFun h (t 0).onePos
    simp at h1
  | true =>
    have h0 := congrFun h (t 0).zeroPos
    simp at h0

/-- Recovery of the initial Stewart pattern `t 0` of an infinite Stewart word `w : ℕ → Bool` from
its first `9` values `w 0, ..., w 8`: the unique residue class `d ∈ {0, 1, 2}` on which
`w d, w (3 + d), w (6 + d)` are not all equal identifies `(t 0).holePos`, and one remaining symbol
identifies the cyclic orientation. -/
def recoverFirstPattern (w : ℕ → Bool) : StewartPattern :=
  if ¬ (w 0 = w 3 ∧ w 3 = w 6) then
    if w 1 then .f else .e
  else if ¬ (w 1 = w 4 ∧ w 4 = w 7) then
    if w 0 then .d else .c
  else
    if w 0 then .b else .a

/-- Definitional unfolding of `recoverFirstPattern`. -/
theorem recoverFirstPattern_def (w : ℕ → Bool) :
    recoverFirstPattern w =
      if ¬ (w 0 = w 3 ∧ w 3 = w 6) then
        if w 1 then .f else .e
      else if ¬ (w 1 = w 4 ∧ w 4 = w 7) then
        if w 0 then .d else .c
      else
        if w 0 then .b else .a := rfl

private theorem not_three_first_eq_infiniteStewartWord
    (fill : Bool) (t : ℕ → StewartPattern) :
    ¬ (infiniteStewartWord fill t 0 = infiniteStewartWord fill t 1 ∧
      infiniteStewartWord fill t 1 = infiniteStewartWord fill t 2) := by
  rintro ⟨h01, h12⟩
  have hval : ∀ n : Fin 3, infiniteStewartWord fill t n = infiniteStewartWord fill t 0 := by
    intro ⟨n, hn⟩
    have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rfl
    · exact h01.symm
    · exact h12.symm.trans h01.symm
  have hz := hval (t 0).zeroPos
  have ho := hval (t 0).onePos
  rw [infiniteStewartWord_zeroPos] at hz
  rw [infiniteStewartWord_onePos] at ho
  cases hz.trans ho.symm

/-- For every `fill : Bool` and `t : ℕ → StewartPattern`, `recoverFirstPattern` applied to
`infiniteStewartWord fill t` recovers `t 0`. -/
@[simp, grind =] theorem recoverFirstPattern_infiniteStewartWord
    (fill : Bool) (t : ℕ → StewartPattern) :
    recoverFirstPattern (infiniteStewartWord fill t) = t 0 := by
  let t' : ℕ → StewartPattern := fun k ↦ t (k + 1)
  have hstep (n : ℕ) (d : Fin 3) :
      infiniteStewartWord fill t (3 * n + d) =
        if d = (t 0).holePos then infiniteStewartWord fill t' n
        else ((t 0).patternGet d).toBool fill :=
    infiniteStewartWord_three_mul_add fill t n d
  have h00 : infiniteStewartWord fill t 0 = infiniteStewartWord fill t (3 * 0 + (0 : Fin 3)) := rfl
  have h10 : infiniteStewartWord fill t 3 = infiniteStewartWord fill t (3 * 1 + (0 : Fin 3)) := rfl
  have h20 : infiniteStewartWord fill t 6 = infiniteStewartWord fill t (3 * 2 + (0 : Fin 3)) := rfl
  have h01 : infiniteStewartWord fill t 1 = infiniteStewartWord fill t (3 * 0 + (1 : Fin 3)) := rfl
  have h11 : infiniteStewartWord fill t 4 = infiniteStewartWord fill t (3 * 1 + (1 : Fin 3)) := rfl
  have h21 : infiniteStewartWord fill t 7 = infiniteStewartWord fill t (3 * 2 + (1 : Fin 3)) := rfl
  have hnot := not_three_first_eq_infiniteStewartWord fill t'
  rw [recoverFirstPattern_def, h00, h10, h20, h01, h11, h21,
    hstep 0 0, hstep 1 0, hstep 2 0, hstep 0 1, hstep 1 1, hstep 2 1]
  generalize t 0 = g₀
  cases g₀ <;> simp [hnot] <;> rfl

/-- **Injectivity of `infiniteStewartWord` in the pattern sequence**: if
`infiniteStewartWord fill₁ t₁ = infiniteStewartWord fill₂ t₂`, then `t₁ = t₂`. -/
theorem infiniteStewartWord_injective
    {fill₁ fill₂ : Bool} {t₁ t₂ : ℕ → StewartPattern}
    (h : infiniteStewartWord fill₁ t₁ = infiniteStewartWord fill₂ t₂) :
    t₁ = t₂ := by
  have hind : ∀ (m : ℕ) {t₁ t₂ : ℕ → StewartPattern},
      infiniteStewartWord fill₁ t₁ = infiniteStewartWord fill₂ t₂ → t₁ m = t₂ m := by
    intro m
    induction m with
    | zero =>
      intro t₁ t₂ hEq
      have hrec := congrArg recoverFirstPattern hEq
      rw [recoverFirstPattern_infiniteStewartWord,
        recoverFirstPattern_infiniteStewartWord] at hrec
      exact hrec
    | succ m ih =>
      intro t₁ t₂ hEq
      have h0 : t₁ 0 = t₂ 0 := by
        have hrec := congrArg recoverFirstPattern hEq
        rw [recoverFirstPattern_infiniteStewartWord,
          recoverFirstPattern_infiniteStewartWord] at hrec
        exact hrec
      apply ih
      funext n
      have hn := congrFun hEq (3 * n + (t₁ 0).holePos)
      rw [infiniteStewartWord_three_mul_add, infiniteStewartWord_three_mul_add, ← h0] at hn
      simp only [↓reduceIte] at hn
      exact hn
  funext m
  exact hind m h

/-! ### 2. Explicit `3`-Kernel and Automaticity Characterization (Theorem 11) -/

private theorem shift_infiniteStewartWord_mem_kernel
    (fill : Bool) (t : ℕ → StewartPattern) (k : ℕ) :
    infiniteStewartWord fill (fun m ↦ t (m + k)) ∈
      TauCeti.kernel 3 (infiniteStewartWord fill t) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    apply TauCeti.kernel_subset ih
    let d : Fin 3 := (t k).holePos
    have hstep : infiniteStewartWord fill (fun m ↦ t (m + (k + 1))) =
        fun n ↦ infiniteStewartWord fill (fun m ↦ t (m + k)) (3 * n + d) := by
      funext n
      have h := infiniteStewartWord_three_mul_add fill (fun m ↦ t (m + k)) n d
      simp only [Nat.zero_add, d, ↓reduceIte] at h
      rw [h]
      congr 1; funext m; congr 1; omega
    rw [hstep]
    exact TauCeti.apply_mul_add_mem_kernel d.isLt

/-- **Explicit calculation of the `3`-kernel of an infinite Stewart word**:
`TauCeti.kernel 3 (infiniteStewartWord fill t)` consists of all shifted Stewart words
`infiniteStewartWord fill (fun m ↦ t (m + k))` (`k : ℕ`) together with the two constant boolean
sequences `fun _ ↦ false` and `fun _ ↦ true`. -/
theorem kernel_three_infiniteStewartWord
    (fill : Bool) (t : ℕ → StewartPattern) :
    TauCeti.kernel 3 (infiniteStewartWord fill t) =
      (Set.range fun k : ℕ ↦ infiniteStewartWord fill (fun m ↦ t (m + k))) ∪
        {fun _ ↦ false, fun _ ↦ true} := by
  apply Set.Subset.antisymm
  · refine TauCeti.kernel_subset_of_mem_of_forall ?_ ?_
    · exact Or.inl ⟨0, rfl⟩
    · rintro b (⟨k, rfl⟩ | rfl | rfl) d hd
      · let d' : Fin 3 := ⟨d, hd⟩
        have hstep : (fun n ↦ infiniteStewartWord fill (fun m ↦ t (m + k)) (3 * n + d)) =
            if d' = (t k).holePos then
              infiniteStewartWord fill (fun m ↦ t (m + (k + 1)))
            else
              fun _ ↦ ((t k).patternGet d').toBool fill := by
          funext n
          have h := infiniteStewartWord_three_mul_add fill (fun m ↦ t (m + k)) n d'
          simp only [Nat.zero_add] at h
          rw [show (3 * n + d) = (3 * n + (d' : ℕ)) from rfl, h]
          split_ifs with hEq
          · congr 1; funext m; congr 1; omega
          · rfl
        rw [hstep]
        split_ifs with hEq
        · exact Or.inl ⟨k + 1, rfl⟩
        · cases hbool : ((t k).patternGet d').toBool fill
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro b (⟨k, rfl⟩ | rfl | rfl)
    · exact shift_infiniteStewartWord_mem_kernel fill t k
    · have h0 : (fun _ : ℕ ↦ false) =
          fun n ↦ infiniteStewartWord fill t (3 * n + (t 0).zeroPos) := by
        funext n; exact (infiniteStewartWord_three_mul_add_zeroPos fill t n).symm
      rw [h0]
      exact TauCeti.apply_mul_add_mem_kernel (t 0).zeroPos.isLt
    · have h1 : (fun _ : ℕ ↦ true) =
          fun n ↦ infiniteStewartWord fill t (3 * n + (t 0).onePos) := by
        funext n; exact (infiniteStewartWord_three_mul_add_onePos fill t n).symm
      rw [h1]
      exact TauCeti.apply_mul_add_mem_kernel (t 0).onePos.isLt

private theorem apply_add_mul_period {α : Type*} {t : ℕ → α} {p N : ℕ}
    (h : ∀ i ≥ N, t (i + p) = t i) {i : ℕ} (hi : N ≤ i) (q : ℕ) :
    t (i + q * p) = t i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h (i + q * p) (by omega), ih]

private theorem finite_range_shift_iff_isEventuallyPeriodicOneSided
    {α : Type*} (t : ℕ → α) :
    (Set.range fun k : ℕ ↦ (fun m ↦ t (m + k))).Finite ↔
      InfiniteWord.IsEventuallyPeriodicOneSided t := by
  constructor
  · intro hfin
    have : Finite (Set.range fun k : ℕ ↦ (fun m ↦ t (m + k))) := hfin.to_subtype
    have hnotinj : ¬ Function.Injective
        (fun k : ℕ ↦ (⟨fun m ↦ t (m + k), ⟨k, rfl⟩⟩ :
          Set.range fun k : ℕ ↦ (fun m ↦ t (m + k)))) := fun hinj ↦ by
      have : Finite ℕ := Finite.of_injective _ hinj
      exact not_finite ℕ
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨a, b, hab, hne⟩
    have hEq : (fun m ↦ t (m + a)) = (fun m ↦ t (m + b)) := congrArg Subtype.val hab
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨b - a, by omega, a, fun i hi ↦ ?_⟩
      have hm := congrFun hEq (i - a)
      rw [show i - a + a = i by omega, show i - a + b = i + (b - a) by omega] at hm
      exact hm.symm
    · refine ⟨a - b, by omega, b, fun i hi ↦ ?_⟩
      have hm := congrFun hEq (i - b)
      rw [show i - b + a = i + (a - b) by omega, show i - b + b = i by omega] at hm
      exact hm
  · rintro ⟨p, hp, N, hN⟩
    refine ((Finset.range (N + p)).finite_toSet.image
      (fun k : ℕ ↦ (fun m ↦ t (m + k)))).subset ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : k < N
    · refine ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), rfl⟩
    · refine ⟨N + (k - N) % p,
        Finset.mem_coe.mpr (Finset.mem_range.mpr (by
          have := Nat.mod_lt (k - N) hp; omega)), ?_⟩
      funext m
      dsimp only
      have hdiv := Nat.div_add_mod (k - N) p
      have hk_eq : m + k = (m + (N + (k - N) % p)) + ((k - N) / p) * p := by
        rw [Nat.mul_comm ((k - N) / p) p]; omega
      rw [hk_eq]
      exact (apply_add_mul_period hN (by omega) ((k - N) / p)).symm

/-- **Characterization of `3`-automatic Stewart words (Theorem 11)**: for every `fill : Bool` and
`t : ℕ → StewartPattern`, the infinite Stewart word `infiniteStewartWord fill t` is `3`-automatic
(`TauCeti.IsAutomatic 3 (infiniteStewartWord fill t)`) if and only if the pattern sequence `t` is
ultimately periodic (`InfiniteWord.IsEventuallyPeriodicOneSided t`). -/
theorem isAutomatic_infiniteStewartWord_iff
    (fill : Bool) (t : ℕ → StewartPattern) :
    TauCeti.IsAutomatic 3 (infiniteStewartWord fill t) ↔
      InfiniteWord.IsEventuallyPeriodicOneSided t := by
  rw [TauCeti.isAutomatic_iff_finite_kernel (by decide : 2 ≤ 3),
    kernel_three_infiniteStewartWord, Set.finite_union]
  have hconst : ({fun _ : ℕ ↦ false, fun _ : ℕ ↦ true} : Set (ℕ → Bool)).Finite :=
    Set.toFinite _
  have hrange : (Set.range fun k : ℕ ↦ infiniteStewartWord fill (fun m ↦ t (m + k))) =
      (infiniteStewartWord fill) '' (Set.range fun k : ℕ ↦ (fun m ↦ t (m + k))) := by
    ext b; simp
  have hinj : Function.Injective (infiniteStewartWord fill) := fun _ _ h ↦
    infiniteStewartWord_injective h
  rw [hrange, Set.finite_image_iff hinj.injOn,
    finite_range_shift_iff_isEventuallyPeriodicOneSided]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hconst⟩⟩

/-! ### 3. Worked Example 12 and Figure 6 (`adad.pdf`) -/

/-- The `2`-periodic pattern sequence `(ae)^ω = aeaeae...`. -/
def aePattern (n : ℕ) : StewartPattern := if n % 2 = 0 then .a else .e

/-- Definitional unfolding of `aePattern`. -/
theorem aePattern_def (n : ℕ) :
    aePattern n = if n % 2 = 0 then .a else .e := rfl

/-- The `2`-periodic pattern sequence `(ea)^ω = eaeaea...` (the shift of `aePattern` by `1`). -/
def eaPattern (n : ℕ) : StewartPattern := if n % 2 = 0 then .e else .a

/-- Definitional unfolding of `eaPattern`. -/
theorem eaPattern_def (n : ℕ) :
    eaPattern n = if n % 2 = 0 then .e else .a := rfl

/-- The `2`-periodic pattern sequence `(ad)^ω = adadad...` from Example 12. -/
def adPattern (n : ℕ) : StewartPattern := if n % 2 = 0 then .a else .d

/-- Definitional unfolding of `adPattern`. -/
theorem adPattern_def (n : ℕ) :
    adPattern n = if n % 2 = 0 then .a else .d := rfl

/-- The `2`-periodic pattern sequence `(da)^ω = dadada...` (the shift of `adPattern` by `1`). -/
def daPattern (n : ℕ) : StewartPattern := if n % 2 = 0 then .d else .a

/-- Definitional unfolding of `daPattern`. -/
theorem daPattern_def (n : ℕ) :
    daPattern n = if n % 2 = 0 then .d else .a := rfl

@[simp, grind =] theorem aePattern_zero : aePattern 0 = .a := rfl
@[simp, grind =] theorem eaPattern_zero : eaPattern 0 = .e := rfl
@[simp, grind =] theorem adPattern_zero : adPattern 0 = .a := rfl
@[simp, grind =] theorem daPattern_zero : daPattern 0 = .d := rfl

/-- Shifting `aePattern` by `1` yields `eaPattern`. -/
theorem aePattern_shift : (fun k ↦ aePattern (k + 1)) = eaPattern := by
  funext k; simp only [aePattern, eaPattern]
  have : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
  by_cases h : k % 2 = 0 <;> simp [h, this]

/-- Shifting `eaPattern` by `1` yields `aePattern`. -/
theorem eaPattern_shift : (fun k ↦ eaPattern (k + 1)) = aePattern := by
  funext k; simp only [aePattern, eaPattern]
  have : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
  by_cases h : k % 2 = 0 <;> simp [h, this]

/-- Shifting `adPattern` by `1` yields `daPattern`. -/
theorem adPattern_shift : (fun k ↦ adPattern (k + 1)) = daPattern := by
  funext k; simp only [adPattern, daPattern]
  have : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
  by_cases h : k % 2 = 0 <;> simp [h, this]

/-- Shifting `daPattern` by `1` yields `adPattern`. -/
theorem daPattern_shift : (fun k ↦ daPattern (k + 1)) = adPattern := by
  funext k; simp only [adPattern, daPattern]
  have : (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 := by omega
  by_cases h : k % 2 = 0 <;> simp [h, this]

/-- The `4`-state base-$3$ DFAO depicted in Figure 6 (`adad.pdf`). -/
def fig7DFAO : TauCeti.DFAO (Fin 3) (Fin 4) Bool where
  start := 0
  output
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => false
    | ⟨2, _⟩ => true
    | ⟨3, _⟩ => false
  step q d :=
    match q, d with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => 2
    | ⟨0, _⟩, ⟨2, _⟩ => 3
    | ⟨3, _⟩, ⟨0, _⟩ => 0
    | ⟨3, _⟩, ⟨1, _⟩ => 1
    | ⟨3, _⟩, ⟨2, _⟩ => 2
    | ⟨1, _⟩, _ => 1
    | ⟨2, _⟩, _ => 2

/-- Definitional unfolding of `fig7DFAO`. -/
theorem fig7DFAO_def :
    fig7DFAO =
      { start := 0
        output := fun
          | ⟨0, _⟩ => false
          | ⟨1, _⟩ => false
          | ⟨2, _⟩ => true
          | ⟨3, _⟩ => false
        step := fun q d ↦
          match q, d with
          | ⟨0, _⟩, ⟨0, _⟩ => 1
          | ⟨0, _⟩, ⟨1, _⟩ => 2
          | ⟨0, _⟩, ⟨2, _⟩ => 3
          | ⟨3, _⟩, ⟨0, _⟩ => 0
          | ⟨3, _⟩, ⟨1, _⟩ => 1
          | ⟨3, _⟩, ⟨2, _⟩ => 2
          | ⟨1, _⟩, _ => 1
          | ⟨2, _⟩, _ => 2 } := rfl

@[simp, grind =] theorem fig7DFAO_evalFrom_one (w : List (Fin 3)) :
    fig7DFAO.evalFrom 1 w = 1 := by
  induction w with
  | nil => exact TauCeti.DFAO.evalFrom_nil fig7DFAO 1
  | cons d w ih => rw [TauCeti.DFAO.evalFrom_cons]; exact ih

@[simp, grind =] theorem fig7DFAO_evalFrom_two (w : List (Fin 3)) :
    fig7DFAO.evalFrom 2 w = 2 := by
  induction w with
  | nil => exact TauCeti.DFAO.evalFrom_nil fig7DFAO 2
  | cons d w ih => rw [TauCeti.DFAO.evalFrom_cons]; exact ih

private theorem fig7DFAO_evalFrom_zero_and_three (n : ℕ) :
    fig7DFAO.output (fig7DFAO.evalFrom 0 ((Nat.digits 3 n).map (Fin.ofNat 3))) =
      infiniteStewartWord false aePattern n ∧
    fig7DFAO.output (fig7DFAO.evalFrom 3 ((Nat.digits 3 n).map (Fin.ofNat 3))) =
      infiniteStewartWord false eaPattern n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · have hae0 : infiniteStewartWord false aePattern 0 = false :=
        infiniteStewartWord_zeroPos false aePattern
      have hea0 : infiniteStewartWord false eaPattern 0 = false := by
        have h1 := infiniteStewartWord_three_mul_add false eaPattern 0 0
        rw [eaPattern_zero, eaPattern_shift] at h1
        simpa [hae0] using h1
      rw [Nat.digits_zero, List.map_nil, TauCeti.DFAO.evalFrom_nil,
        TauCeti.DFAO.evalFrom_nil, hae0, hea0]
      exact ⟨rfl, rfl⟩
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [Nat.digits_def' (by decide : 1 < 3) hpos, List.map_cons,
        TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_cons]
      have hlt : n / 3 < n := Nat.div_lt_self hpos (by decide)
      rcases ih (n / 3) hlt with ⟨ih0, ih3⟩
      let d : Fin 3 := Fin.ofNat 3 n
      have hd : Fin.ofNat 3 (n % 3) = d := by ext; simp [d]
      have hae_n : infiniteStewartWord false aePattern n =
          infiniteStewartWord false aePattern (3 * (n / 3) + (d : ℕ)) :=
        congrArg _ (Nat.div_add_mod n 3).symm
      have hea_n : infiniteStewartWord false eaPattern n =
          infiniteStewartWord false eaPattern (3 * (n / 3) + (d : ℕ)) :=
        congrArg _ (Nat.div_add_mod n 3).symm
      rw [hd, hae_n, hea_n,
        infiniteStewartWord_three_mul_add false aePattern (n / 3) d,
        infiniteStewartWord_three_mul_add false eaPattern (n / 3) d,
        aePattern_zero, eaPattern_zero, aePattern_shift, eaPattern_shift]
      rcases d with ⟨_ | _ | _ | d, hd_lt⟩
      · refine ⟨?_, ih0⟩
        change fig7DFAO.output (fig7DFAO.evalFrom 1 _) = _
        rw [fig7DFAO_evalFrom_one]; rfl
      · refine ⟨?_, ?_⟩
        · change fig7DFAO.output (fig7DFAO.evalFrom 2 _) = _
          rw [fig7DFAO_evalFrom_two]; rfl
        · change fig7DFAO.output (fig7DFAO.evalFrom 1 _) = _
          rw [fig7DFAO_evalFrom_one]; rfl
      · refine ⟨ih3, ?_⟩
        change fig7DFAO.output (fig7DFAO.evalFrom 2 _) = _
        rw [fig7DFAO_evalFrom_two]; rfl
      · omega

/-- The `4`-state DFAO `fig7DFAO` depicted in Figure 6 (`adad.pdf`) computes the infinite Stewart
word `infiniteStewartWord false aePattern` for `(ae)^ω`. -/
theorem fig7DFAO_computes_aePattern (n : ℕ) :
    fig7DFAO.output (fig7DFAO.eval ((Nat.digits 3 n).map (Fin.ofNat 3))) =
      infiniteStewartWord false aePattern n := by
  rw [TauCeti.DFAO.eval_eq_evalFrom]
  exact (fig7DFAO_evalFrom_zero_and_three n).1

/-- In particular, `infiniteStewartWord false aePattern` is `3`-automatic, witnessed directly by
the `4`-state DFAO `fig7DFAO`. -/
theorem isAutomatic_aePattern :
    TauCeti.IsAutomatic 3 (infiniteStewartWord false aePattern) := by
  have hfn : infiniteStewartWord false aePattern =
      fun n ↦ fig7DFAO.output (fig7DFAO.eval ((Nat.digits 3 n).map (Fin.ofNat 3))) :=
    funext fun n ↦ (fig7DFAO_computes_aePattern n).symm
  rw [hfn]
  exact TauCeti.DFAO.isAutomatic_of_finite_reachable fig7DFAO (Set.toFinite _)

/-- **Counterexample to the prose claim in Example 12**: at index `n = 2`, the Figure 6 DFAO
`fig7DFAO` outputs `false` (`0`), whereas `infiniteStewartWord false adPattern 2 = true` (`1`). -/
theorem fig7DFAO_eval_two_ne_adPattern :
    fig7DFAO.output (fig7DFAO.eval ((Nat.digits 3 2).map (Fin.ofNat 3))) ≠
      infiniteStewartWord false adPattern 2 := by
  have hlhs : fig7DFAO.output (fig7DFAO.eval ((Nat.digits 3 2).map (Fin.ofNat 3))) = false := by
    rw [fig7DFAO_computes_aePattern 2]
    have h1 := infiniteStewartWord_three_mul_add false aePattern 0 2
    have h2 := infiniteStewartWord_three_mul_add false eaPattern 0 0
    have h3 := infiniteStewartWord_three_mul_add false aePattern 0 0
    rw [aePattern_zero, aePattern_shift] at h1
    rw [eaPattern_zero, eaPattern_shift] at h2
    rw [aePattern_zero] at h3
    simp only [StewartPattern.holePos_a, ↓reduceIte] at h1
    simp only [StewartPattern.holePos_e, ↓reduceIte] at h2
    exact h1.trans (h2.trans h3)
  have hrhs : infiniteStewartWord false adPattern 2 = true := by
    have h1 := infiniteStewartWord_three_mul_add false adPattern 0 2
    have h2 := infiniteStewartWord_three_mul_add false daPattern 0 0
    rw [adPattern_zero, adPattern_shift] at h1
    rw [daPattern_zero] at h2
    simp only [StewartPattern.holePos_a, ↓reduceIte] at h1
    exact h1.trans h2
  rw [hlhs, hrhs]
  decide

/-- The repaired `4`-state base-$3$ DFAO computing `infiniteStewartWord false adPattern` for
`(ad)^ω`, obtained by giving state `3` output `true` (`1`) and transitions `0 ↦ 2, 1 ↦ 0, 2 ↦ 1`
matching `d = 1?0`. -/
def adadDFAO : TauCeti.DFAO (Fin 3) (Fin 4) Bool where
  start := 0
  output
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => false
    | ⟨2, _⟩ => true
    | ⟨3, _⟩ => true
  step q d :=
    match q, d with
    | ⟨0, _⟩, ⟨0, _⟩ => 1
    | ⟨0, _⟩, ⟨1, _⟩ => 2
    | ⟨0, _⟩, ⟨2, _⟩ => 3
    | ⟨3, _⟩, ⟨0, _⟩ => 2
    | ⟨3, _⟩, ⟨1, _⟩ => 0
    | ⟨3, _⟩, ⟨2, _⟩ => 1
    | ⟨1, _⟩, _ => 1
    | ⟨2, _⟩, _ => 2

/-- Definitional unfolding of `adadDFAO`. -/
theorem adadDFAO_def :
    adadDFAO =
      { start := 0
        output := fun
          | ⟨0, _⟩ => false
          | ⟨1, _⟩ => false
          | ⟨2, _⟩ => true
          | ⟨3, _⟩ => true
        step := fun q d ↦
          match q, d with
          | ⟨0, _⟩, ⟨0, _⟩ => 1
          | ⟨0, _⟩, ⟨1, _⟩ => 2
          | ⟨0, _⟩, ⟨2, _⟩ => 3
          | ⟨3, _⟩, ⟨0, _⟩ => 2
          | ⟨3, _⟩, ⟨1, _⟩ => 0
          | ⟨3, _⟩, ⟨2, _⟩ => 1
          | ⟨1, _⟩, _ => 1
          | ⟨2, _⟩, _ => 2 } := rfl

@[simp, grind =] theorem adadDFAO_evalFrom_one (w : List (Fin 3)) :
    adadDFAO.evalFrom 1 w = 1 := by
  induction w with
  | nil => exact TauCeti.DFAO.evalFrom_nil adadDFAO 1
  | cons d w ih => rw [TauCeti.DFAO.evalFrom_cons]; exact ih

@[simp, grind =] theorem adadDFAO_evalFrom_two (w : List (Fin 3)) :
    adadDFAO.evalFrom 2 w = 2 := by
  induction w with
  | nil => exact TauCeti.DFAO.evalFrom_nil adadDFAO 2
  | cons d w ih => rw [TauCeti.DFAO.evalFrom_cons]; exact ih

private theorem adadDFAO_evalFrom_zero_and_three (n : ℕ) :
    adadDFAO.output (adadDFAO.evalFrom 0 ((Nat.digits 3 n).map (Fin.ofNat 3))) =
      infiniteStewartWord false adPattern n ∧
    adadDFAO.output (adadDFAO.evalFrom 3 ((Nat.digits 3 n).map (Fin.ofNat 3))) =
      infiniteStewartWord false daPattern n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · have had0 : infiniteStewartWord false adPattern 0 = false :=
        infiniteStewartWord_zeroPos false adPattern
      have hda0 : infiniteStewartWord false daPattern 0 = true :=
        infiniteStewartWord_onePos false daPattern
      rw [Nat.digits_zero, List.map_nil, TauCeti.DFAO.evalFrom_nil,
        TauCeti.DFAO.evalFrom_nil, had0, hda0]
      exact ⟨rfl, rfl⟩
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [Nat.digits_def' (by decide : 1 < 3) hpos, List.map_cons,
        TauCeti.DFAO.evalFrom_cons, TauCeti.DFAO.evalFrom_cons]
      have hlt : n / 3 < n := Nat.div_lt_self hpos (by decide)
      rcases ih (n / 3) hlt with ⟨ih0, ih3⟩
      let d : Fin 3 := Fin.ofNat 3 n
      have hd : Fin.ofNat 3 (n % 3) = d := by ext; simp [d]
      have had_n : infiniteStewartWord false adPattern n =
          infiniteStewartWord false adPattern (3 * (n / 3) + (d : ℕ)) :=
        congrArg _ (Nat.div_add_mod n 3).symm
      have hda_n : infiniteStewartWord false daPattern n =
          infiniteStewartWord false daPattern (3 * (n / 3) + (d : ℕ)) :=
        congrArg _ (Nat.div_add_mod n 3).symm
      rw [hd, had_n, hda_n,
        infiniteStewartWord_three_mul_add false adPattern (n / 3) d,
        infiniteStewartWord_three_mul_add false daPattern (n / 3) d,
        adPattern_zero, daPattern_zero, adPattern_shift, daPattern_shift]
      rcases d with ⟨_ | _ | _ | d, hd_lt⟩
      · refine ⟨?_, ?_⟩
        · change adadDFAO.output (adadDFAO.evalFrom 1 _) = _
          rw [adadDFAO_evalFrom_one]; rfl
        · change adadDFAO.output (adadDFAO.evalFrom 2 _) = _
          rw [adadDFAO_evalFrom_two]; rfl
      · refine ⟨?_, ih0⟩
        change adadDFAO.output (adadDFAO.evalFrom 2 _) = _
        rw [adadDFAO_evalFrom_two]; rfl
      · refine ⟨ih3, ?_⟩
        change adadDFAO.output (adadDFAO.evalFrom 1 _) = _
        rw [adadDFAO_evalFrom_one]; rfl
      · omega

/-- The repaired `4`-state DFAO `adadDFAO` computes the infinite Stewart word
`infiniteStewartWord false adPattern` for `(ad)^ω`. -/
theorem adadDFAO_computes_adPattern (n : ℕ) :
    adadDFAO.output (adadDFAO.eval ((Nat.digits 3 n).map (Fin.ofNat 3))) =
      infiniteStewartWord false adPattern n := by
  rw [TauCeti.DFAO.eval_eq_evalFrom]
  exact (adadDFAO_evalFrom_zero_and_three n).1

/-- In particular, `infiniteStewartWord false adPattern` is `3`-automatic, witnessed directly by
the repaired `4`-state DFAO `adadDFAO`. -/
theorem isAutomatic_adPattern :
    TauCeti.IsAutomatic 3 (infiniteStewartWord false adPattern) := by
  have hfn : infiniteStewartWord false adPattern =
      fun n ↦ adadDFAO.output (adadDFAO.eval ((Nat.digits 3 n).map (Fin.ofNat 3))) :=
    funext fun n ↦ (adadDFAO_computes_adPattern n).symm
  rw [hfn]
  exact TauCeti.DFAO.isAutomatic_of_finite_reachable adadDFAO (Set.toFinite _)

end Papers.arxiv_2112_12125
