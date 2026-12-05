module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian H. A. Streib,
   "Minimal Presentation of PSL(2, Z) Using Continuant Matrices with Integer Coefficients",
   arXiv:2104.01274 (v1), https://arxiv.org/abs/2104.01274. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.ContinuedFractions.Basic
public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.ContinuedFractions.ConvergentsEquiv

/-!
# Continued Fractions and the Negative Euclidean Algorithm

Formalizes Section 2.3 (`01_ordner/03_Continuedfractions.tex`) of Christian H. A. Streib,
*Minimal Presentation of $PSL(2,\mathbb{Z})$ Using Continuant Matrices with Integer
Coefficients* (`arXiv:2104.01274v1`). All declarations reside in
`namespace Papers.arxiv_2104_01274.Rat` (names below are relative to `Papers.arxiv_2104_01274`):

1. **Standard and negative continued fraction evaluations and `GenContFract` bridge**:
   `Rat.evalContFract`, `Rat.evalNegContFract`, strict denominator non-vanishing and interval
   bounds, the ceiling identity `Rat.ceil_evalNegContFract_cons`, and the bridge to Mathlib's
   `GenContFract ℚ` (`Rat.toGenContFract`, `Rat.toNegGenContFract`).
2. **Even-length standard continued fractions**: `Rat.IsEvenContFractSeq`,
   `Rat.evenContFractOfRat`, uniqueness and existence (`Rat.existsUnique_evenContFract`), the
   bundled equivalence `Rat.evenContFractEquiv`, and interval and ceiling characterizations.
3. **Negative continued fractions and Hirzebruch–Jung formula**: `Rat.IsNegContFractSeq`,
   `Rat.negContFractOfRat`, `Rat.existsUnique_negContFract`, `Rat.negContFractEquiv`, and the
   Hirzebruch–Jung transformation `Rat.hirzebruchSeq` preserving evaluation and negative
   continued fraction admissibility.
4. **Negative Euclidean algorithm**: `Rat.IsNegEuclidChain`, sharp existence/uniqueness for
   `0 < c`, continued fraction evaluation, ceiling characterization, coprimality of adjacent
   remainders and terminal divisor `1` under `IsCoprime a c`, plus the `c = -2` counterexample
   `Rat.not_exists_isNegEuclidChain_one_neg_two`.

## Main declarations

- `Rat.evalContFract`, `Rat.evalNegContFract`, `Rat.toGenContFract`, `Rat.toNegGenContFract`,
  `Rat.convs'_toGenContFract`, `Rat.convs'_toNegGenContFract`, `Rat.ceil_evalNegContFract_cons`.
- `Rat.IsEvenContFractSeq`, `Rat.evenContFractOfRat`, `Rat.existsUnique_evenContFract`,
  `Rat.evenContFractEquiv`, `Rat.evalContFract_mem_Ioc_of_isEvenContFractSeq`.
- `Rat.IsNegContFractSeq`, `Rat.negContFractOfRat`, `Rat.existsUnique_negContFract`,
  `Rat.negContFractEquiv`, `Rat.hirzebruchSeq`, `Rat.isNegContFractSeq_hirzebruchSeq`,
  `Rat.evalNegContFract_hirzebruchSeq`, `Rat.hirzebruchSeq_eq_of_evalContFract_eq_evalNegContFract`.
- `Rat.IsNegEuclidChain`, `Rat.existsUnique_isNegEuclidChain`,
  `Rat.evalNegContFract_of_isNegEuclidChain`, `Rat.quot_eq_ceil_of_isNegEuclidChain`,
  `Rat.isCoprime_of_isNegEuclidChain`, `Rat.last_divisor_eq_one_of_isNegEuclidChain`,
  `Rat.existsUnique_isNegEuclidChain_of_isCoprime`,
  `Rat.not_exists_isNegEuclidChain_one_neg_two`.

## Source correspondence

- `01_ordner/03_Continuedfractions.tex`, Section 2.3 (`arXiv:2104.01274v1`):
  - `` (Theorem 2.9): `Rat.IsEvenContFractSeq`, `Rat.existsUnique_evenContFract`,
    `Rat.evenContFractEquiv`, `Rat.evalContFract_mem_Ioc_of_isEvenContFractSeq`.
  - ``, `` (Theorem 2.10): `Rat.evalNegContFract`,
    `Rat.IsNegContFractSeq`, `Rat.existsUnique_negContFract`, `Rat.negContFractEquiv`,
    `Rat.hirzebruchSeq`, `Rat.isNegContFractSeq_hirzebruchSeq`,
    `Rat.evalNegContFract_hirzebruchSeq`,
    `Rat.hirzebruchSeq_eq_of_evalContFract_eq_evalNegContFract`.
  - ``, `` (Lemma 2.11): `Rat.IsNegEuclidChain`,
    `Rat.existsUnique_isNegEuclidChain`, `Rat.evalNegContFract_of_isNegEuclidChain`,
    `Rat.quot_eq_ceil_of_isNegEuclidChain`, `Rat.isCoprime_of_isNegEuclidChain`,
    `Rat.last_divisor_eq_one_of_isNegEuclidChain`,
    `Rat.existsUnique_isNegEuclidChain_of_isCoprime`.

## Formalization Notes

- In `01_ordner/03_Continuedfractions.tex` line 33 (`arXiv:2104.01274v1`), Lemma 2.11
  hypothesizes `c ≠ 0` while requiring `r_0 = c` and `0 < r_i < r_{i-1}` for
  `i ∈ {1, ..., k - 1}`. This forces `0 < c` whenever `k ≥ 2` (for `a = 1, c = -2`,
  `IsCoprime 1 (-2)` and `(-2 : ℤ) ≠ 0`, yet no chain exists:
  `Rat.not_exists_isNegEuclidChain_one_neg_two`). The sharp repaired theorem assumes `0 < c`.
- In `01_ordner/03_Continuedfractions.tex` line 10 (`arXiv:2104.01274v1`), the prose of
  Theorem `` states `a_1 = \lfloor q \rfloor` after showing `q ∈ (a_1, a_1 + 1]`;
  for integer `q`, `q = a_1 + 1` gives `a_1 = ⌈q⌉ - 1 = q - 1` rather than `⌊q⌋ = q`
  (`Rat.head_eq_ceil_sub_one_of_isEvenContFractSeq`,
  `Rat.head_evenContFract_int_ne_floor`).
-/

@[expose] public section

namespace Papers.arxiv_2104_01274.Rat

open _root_.Rat

/-! ### 1. Standard and Negative Continued Fraction Evaluations -/

section Evaluation

/-- Evaluate a finite standard continued fraction `[a₁, ..., aₙ]` in `ℚ`, returning `0` on `[]`.
-/
def evalContFract : List ℤ → ℚ
  | [] => 0
  | [a] => (a : ℚ)
  | a :: b :: rest => (a : ℚ) + 1 / evalContFract (b :: rest)

theorem evalContFract_def (l : List ℤ) :
    evalContFract l = match l with
      | [] => 0
      | [a] => (a : ℚ)
      | a :: b :: rest => (a : ℚ) + 1 / evalContFract (b :: rest) := by
  cases l with | nil => rfl | cons _ t => cases t <;> rfl

@[simp, grind =] theorem evalContFract_nil : evalContFract [] = 0 := by rfl
@[simp, grind =] theorem evalContFract_singleton (a : ℤ) : evalContFract [a] = (a : ℚ) := by rfl
@[simp, grind =]
theorem evalContFract_cons_cons (a b : ℤ) (rest : List ℤ) :
    evalContFract (a :: b :: rest) = (a : ℚ) + 1 / evalContFract (b :: rest) := by rfl

/-- Evaluate `evalContFract (a :: tail)` when `tail ≠ []`. -/
theorem evalContFract_cons_of_ne_nil (a : ℤ) {tail : List ℤ} (htail : tail ≠ []) :
    evalContFract (a :: tail) = (a : ℚ) + 1 / evalContFract tail := by
  cases tail with | nil => exact absurd rfl htail | cons _ _ => rfl

/-- Evaluate a finite negative (Hirzebruch–Jung) continued fraction `[[d₁, ..., dₖ]]` in `ℚ`,
returning `0` on `[]`. -/
def evalNegContFract : List ℤ → ℚ
  | [] => 0
  | [d] => (d : ℚ)
  | d₁ :: d₂ :: rest => (d₁ : ℚ) - 1 / evalNegContFract (d₂ :: rest)

theorem evalNegContFract_def (l : List ℤ) :
    evalNegContFract l = match l with
      | [] => 0
      | [d] => (d : ℚ)
      | d₁ :: d₂ :: rest => (d₁ : ℚ) - 1 / evalNegContFract (d₂ :: rest) := by
  cases l with | nil => rfl | cons _ t => cases t <;> rfl

@[simp, grind =] theorem evalNegContFract_nil : evalNegContFract [] = 0 := by rfl
@[simp, grind =] theorem evalNegContFract_singleton (d : ℤ) : evalNegContFract [d] = (d : ℚ) := by
  rfl
@[simp, grind =]
theorem evalNegContFract_cons_cons (d₁ d₂ : ℤ) (rest : List ℤ) :
    evalNegContFract (d₁ :: d₂ :: rest) = (d₁ : ℚ) - 1 / evalNegContFract (d₂ :: rest) := by
  rfl

/-- Evaluate `evalNegContFract (d :: tail)` when `tail ≠ []`. -/
theorem evalNegContFract_cons_of_ne_nil (d : ℤ) {tail : List ℤ} (htail : tail ≠ []) :
    evalNegContFract (d :: tail) = (d : ℚ) - 1 / evalNegContFract tail := by
  cases tail with | nil => exact absurd rfl htail | cons _ _ => rfl

/-- Incrementing the head of a nonempty negative continued fraction adds `1` to its value. -/
theorem evalNegContFract_add_one_cons (d : ℤ) (tail : List ℤ) :
    evalNegContFract ((d + 1) :: tail) = evalNegContFract (d :: tail) + 1 := by
  cases tail with
  | nil => simp
  | cons _ _ => simp only [evalNegContFract_cons_cons, Int.cast_add, Int.cast_one]; ring

end Evaluation

/-! ### 2. Denominator Non-Vanishing, Interval Bounds, and Ceiling Formula -/

section Bounds

/-- Every standard continued fraction `[b, ...]` whose entries are at least `1` evaluates to at
least `1`. -/
theorem one_le_evalContFract (b : ℤ) (rest : List ℤ) (h : ∀ x ∈ b :: rest, 1 ≤ x) :
    1 ≤ evalContFract (b :: rest) := by
  induction rest generalizing b with
  | nil => rw [evalContFract_singleton]; exact_mod_cast h b List.mem_cons_self
  | cons c tl ih =>
    have hb : (1 : ℚ) ≤ b := by exact_mod_cast h b List.mem_cons_self
    have ihc := ih c fun x hx ↦ h x (List.mem_cons_of_mem b hx)
    rw [evalContFract_cons_cons]
    linarith [one_div_pos.mpr (lt_of_lt_of_le zero_lt_one ihc)]

/-- Positivity of `evalContFract (b :: rest)` when all entries are at least `1`. -/
theorem evalContFract_pos (b : ℤ) (rest : List ℤ) (h : ∀ x ∈ b :: rest, 1 ≤ x) :
    0 < evalContFract (b :: rest) :=
  lt_of_lt_of_le zero_lt_one (one_le_evalContFract b rest h)

/-- Non-vanishing of `evalContFract (b :: rest)` when all entries are at least `1`. -/
theorem evalContFract_ne_zero (b : ℤ) (rest : List ℤ) (h : ∀ x ∈ b :: rest, 1 ≤ x) :
    evalContFract (b :: rest) ≠ 0 :=
  (evalContFract_pos b rest h).ne'

/-- When `b :: c :: tl` has all entries at least `1`, its evaluation exceeds `(b : ℚ)` and `1`. -/
theorem one_lt_evalContFract_cons_cons (b c : ℤ) (tl : List ℤ)
    (h : ∀ x ∈ b :: c :: tl, 1 ≤ x) :
    1 < evalContFract (b :: c :: tl) := by
  have hb : (1 : ℚ) ≤ b := by exact_mod_cast h b List.mem_cons_self
  have hct := evalContFract_pos c tl fun x hx ↦ h x (List.mem_cons_of_mem b hx)
  rw [evalContFract_cons_cons]
  linarith [one_div_pos.mpr hct]

/-- Interval bound `a < evalContFract (a :: b :: rest) ≤ a + 1` when `b :: rest` has entries
at least `1`. -/
theorem evalContFract_cons_cons_bounds (a b : ℤ) (rest : List ℤ)
    (h : ∀ x ∈ b :: rest, 1 ≤ x) :
    (a : ℚ) < evalContFract (a :: b :: rest) ∧ evalContFract (a :: b :: rest) ≤ (a : ℚ) + 1 := by
  have hge := one_le_evalContFract b rest h
  have hpos := one_div_pos.mpr (lt_of_lt_of_le zero_lt_one hge)
  have hle : 1 / evalContFract (b :: rest) ≤ 1 :=
    (div_le_one (lt_of_lt_of_le zero_lt_one hge)).mpr hge
  rw [evalContFract_cons_cons]
  exact ⟨by linarith, by linarith⟩

/-- Every negative continued fraction `[[d₂, ...]]` with all entries at least `2` evaluates
strictly above `1`. -/
theorem one_lt_evalNegContFract (d₂ : ℤ) (rest : List ℤ) (h : ∀ x ∈ d₂ :: rest, 2 ≤ x) :
    1 < evalNegContFract (d₂ :: rest) := by
  induction rest generalizing d₂ with
  | nil =>
    have hd : (2 : ℚ) ≤ d₂ := by exact_mod_cast h d₂ List.mem_cons_self
    simpa using show (1 : ℚ) < d₂ by linarith
  | cons d₃ tl ih =>
    have hd : (2 : ℚ) ≤ d₂ := by exact_mod_cast h d₂ List.mem_cons_self
    have iht := ih d₃ fun x hx ↦ h x (List.mem_cons_of_mem d₂ hx)
    have hinv_lt := (div_lt_one (lt_trans zero_lt_one iht)).mpr iht
    rw [evalNegContFract_cons_cons]
    linarith

/-- Positivity of `evalNegContFract (d₂ :: rest)` when all entries are at least `2`. -/
theorem evalNegContFract_pos (d₂ : ℤ) (rest : List ℤ) (h : ∀ x ∈ d₂ :: rest, 2 ≤ x) :
    0 < evalNegContFract (d₂ :: rest) :=
  lt_trans zero_lt_one (one_lt_evalNegContFract d₂ rest h)

/-- Non-vanishing of `evalNegContFract (d₂ :: rest)` when all entries are at least `2`. -/
theorem evalNegContFract_ne_zero (d₂ : ℤ) (rest : List ℤ) (h : ∀ x ∈ d₂ :: rest, 2 ≤ x) :
    evalNegContFract (d₂ :: rest) ≠ 0 :=
  (evalNegContFract_pos d₂ rest h).ne'

/-- Unit-interval bounds `0 < 1 / evalNegContFract (d₂ :: rest) < 1` when all entries are at
least `2`. -/
theorem inv_evalNegContFract_bounds (d₂ : ℤ) (rest : List ℤ) (h : ∀ x ∈ d₂ :: rest, 2 ≤ x) :
    0 < 1 / evalNegContFract (d₂ :: rest) ∧ 1 / evalNegContFract (d₂ :: rest) < 1 := by
  have hgt := one_lt_evalNegContFract d₂ rest h
  exact ⟨one_div_pos.mpr (lt_trans zero_lt_one hgt),
    (div_lt_one (lt_trans zero_lt_one hgt)).mpr hgt⟩

/-- Half-open interval bound `d₁ - 1 < evalNegContFract (d₁ :: tail) ≤ d₁` whenever all entries
of `tail` are at least `2`. -/
theorem evalNegContFract_cons_bounds (d₁ : ℤ) {tail : List ℤ} (htail : ∀ x ∈ tail, 2 ≤ x) :
    (d₁ : ℚ) - 1 < evalNegContFract (d₁ :: tail) ∧ evalNegContFract (d₁ :: tail) ≤ (d₁ : ℚ) := by
  cases tail with
  | nil => simp
  | cons d₂ rest =>
    obtain ⟨h0, h1⟩ := inv_evalNegContFract_bounds d₂ rest htail
    rw [evalNegContFract_cons_cons]
    exact ⟨by linarith, by linarith⟩

/-- A negative continued fraction `[[d₁, ...]]` with tail entries `≥ 2` equals `d₁` if and only
if the tail is empty. -/
theorem evalNegContFract_cons_eq_head_iff (d₁ : ℤ) {tail : List ℤ} (htail : ∀ x ∈ tail, 2 ≤ x) :
    evalNegContFract (d₁ :: tail) = (d₁ : ℚ) ↔ tail = [] := by
  cases tail with
  | nil => simp
  | cons d₂ rest =>
    obtain ⟨h0, _⟩ := inv_evalNegContFract_bounds d₂ rest htail
    rw [evalNegContFract_cons_cons]
    exact ⟨fun h ↦ by linarith, fun h ↦ by simp at h⟩

/-- Ceiling formula for any negative continued fraction whose tail entries are at least `2`. -/
@[simp]
theorem ceil_evalNegContFract_cons (d₁ : ℤ) {tail : List ℤ} (htail : ∀ x ∈ tail, 2 ≤ x) :
    ⌈evalNegContFract (d₁ :: tail)⌉ = d₁ :=
  Int.ceil_eq_iff.mpr (evalNegContFract_cons_bounds d₁ htail)

end Bounds

/-! ### 3. Bridge to Mathlib's `GenContFract` -/

section GenContFractBridge

/-- Convert a finite standard continued fraction `a :: tail` into a terminating `GenContFract ℚ`
with partial numerators `1`. -/
def toGenContFract (a : ℤ) (tail : List ℤ) : GenContFract ℚ :=
  ⟨(a : ℚ), Stream'.Seq.ofList (tail.map fun b : ℤ ↦ GenContFract.Pair.mk 1 (b : ℚ))⟩

theorem toGenContFract_def (a : ℤ) (tail : List ℤ) :
    toGenContFract a tail =
      ⟨(a : ℚ), Stream'.Seq.ofList (tail.map fun b : ℤ ↦ GenContFract.Pair.mk 1 (b : ℚ))⟩ := rfl

@[simp, grind =]
theorem toGenContFract_h (a : ℤ) (tail : List ℤ) : (toGenContFract a tail).h = (a : ℚ) := rfl

@[simp, grind =]
theorem toGenContFract_s (a : ℤ) (tail : List ℤ) :
    (toGenContFract a tail).s =
      Stream'.Seq.ofList (tail.map fun b : ℤ ↦ GenContFract.Pair.mk 1 (b : ℚ)) := rfl

/-- Convert a finite negative continued fraction `d :: tail` into a terminating `GenContFract ℚ`
with partial numerators `-1`. -/
def toNegGenContFract (d : ℤ) (tail : List ℤ) : GenContFract ℚ :=
  ⟨(d : ℚ), Stream'.Seq.ofList (tail.map fun b : ℤ ↦ GenContFract.Pair.mk (-1) (b : ℚ))⟩

theorem toNegGenContFract_def (d : ℤ) (tail : List ℤ) :
    toNegGenContFract d tail =
      ⟨(d : ℚ), Stream'.Seq.ofList (tail.map fun b : ℤ ↦ GenContFract.Pair.mk (-1) (b : ℚ))⟩ :=
  rfl

@[simp, grind =]
theorem toNegGenContFract_h (d : ℤ) (tail : List ℤ) : (toNegGenContFract d tail).h = (d : ℚ) := rfl

@[simp, grind =]
theorem toNegGenContFract_s (d : ℤ) (tail : List ℤ) :
    (toNegGenContFract d tail).s =
      Stream'.Seq.ofList (tail.map fun b : ℤ ↦ GenContFract.Pair.mk (-1) (b : ℚ)) := rfl

/-- `Rat.toGenContFract a tail` is a simple continued fraction in the sense of Mathlib. -/
theorem isSimpContFract_toGenContFract (a : ℤ) (tail : List ℤ) :
    (toGenContFract a tail).IsSimpContFract := by
  intro n aₙ h
  simp only [toGenContFract, GenContFract.partNums, Stream'.Seq.map_get?,
    Stream'.Seq.ofList_get?, List.getElem?_map, Option.map_map] at h
  cases hget : tail[n]? with
  | none => simp [hget] at h
  | some b =>
    simp only [hget, Option.map_some, Function.comp_apply, Option.some.injEq] at h
    exact h.symm

/-- `Rat.toGenContFract a tail` terminates at `tail.length`. -/
theorem terminatedAt_toGenContFract (a : ℤ) (tail : List ℤ) :
    (toGenContFract a tail).TerminatedAt tail.length := by
  simp [GenContFract.TerminatedAt, Stream'.Seq.TerminatedAt, toGenContFract]

/-- `Rat.toNegGenContFract d tail` terminates at `tail.length`. -/
theorem terminatedAt_toNegGenContFract (d : ℤ) (tail : List ℤ) :
    (toNegGenContFract d tail).TerminatedAt tail.length := by
  simp [GenContFract.TerminatedAt, Stream'.Seq.TerminatedAt, toNegGenContFract]

private lemma ofList_map_tail (p : ℚ) (b : ℤ) (rest : List ℤ) :
    (Stream'.Seq.ofList ((b :: rest).map fun x : ℤ ↦ GenContFract.Pair.mk p (x : ℚ))).tail =
      Stream'.Seq.ofList (rest.map fun x : ℤ ↦ GenContFract.Pair.mk p (x : ℚ)) := by
  simp [Stream'.Seq.ofList_cons]

private lemma convs'Aux_toGenContFract (tail : List ℤ) :
    GenContFract.convs'Aux
        (Stream'.Seq.ofList (tail.map fun x : ℤ ↦ GenContFract.Pair.mk 1 (x : ℚ))) tail.length =
      if tail = [] then 0 else 1 / evalContFract tail := by
  induction tail with
  | nil => simp
  | cons b rest ih =>
    simp only [List.length_cons, List.cons_ne_nil, ↓reduceIte]
    have hhead : (Stream'.Seq.ofList
        ((b :: rest).map fun x : ℤ ↦ GenContFract.Pair.mk 1 (x : ℚ))).head =
        some ⟨1, (b : ℚ)⟩ := by simp [Stream'.Seq.ofList_cons]
    rw [GenContFract.convs'Aux_succ_some hhead, ofList_map_tail, ih]
    cases rest <;> simp

/-- The terminal `GenContFract.convs'` of `Rat.toGenContFract a tail` equals
`Rat.evalContFract (a :: tail)`. -/
theorem convs'_toGenContFract (a : ℤ) (tail : List ℤ) :
    (toGenContFract a tail).convs' tail.length = evalContFract (a :: tail) := by
  rw [GenContFract.convs', toGenContFract_h, toGenContFract_s, convs'Aux_toGenContFract]
  cases tail <;> simp

private lemma convs'Aux_toNegGenContFract (tail : List ℤ) :
    GenContFract.convs'Aux
        (Stream'.Seq.ofList (tail.map fun x : ℤ ↦ GenContFract.Pair.mk (-1) (x : ℚ)))
        tail.length =
      if tail = [] then 0 else -1 / evalNegContFract tail := by
  induction tail with
  | nil => simp
  | cons b rest ih =>
    simp only [List.length_cons, List.cons_ne_nil, ↓reduceIte]
    have hhead : (Stream'.Seq.ofList
        ((b :: rest).map fun x : ℤ ↦ GenContFract.Pair.mk (-1) (x : ℚ))).head =
        some ⟨-1, (b : ℚ)⟩ := by simp [Stream'.Seq.ofList_cons]
    rw [GenContFract.convs'Aux_succ_some hhead, ofList_map_tail, ih]
    cases rest with
    | nil => simp
    | cons _ _ => simp only [List.cons_ne_nil, ↓reduceIte, evalNegContFract_cons_cons]; ring

/-- The terminal `GenContFract.convs'` of `Rat.toNegGenContFract d tail` equals
`Rat.evalNegContFract (d :: tail)`. -/
theorem convs'_toNegGenContFract (d : ℤ) (tail : List ℤ) :
    (toNegGenContFract d tail).convs' tail.length = evalNegContFract (d :: tail) := by
  rw [GenContFract.convs', toNegGenContFract_h, toNegGenContFract_s, convs'Aux_toNegGenContFract]
  cases tail with
  | nil => simp
  | cons _ _ => simp only [List.cons_ne_nil, ↓reduceIte, evalNegContFract_cons_cons]; ring

/-- When all entries of `tail` are at least `1`, the recurrence convergent `GenContFract.convs` of
`Rat.toGenContFract a tail` at `tail.length` also equals `Rat.evalContFract (a :: tail)`. -/
theorem convs_toGenContFract (a : ℤ) {tail : List ℤ} (htail : ∀ x ∈ tail, 1 ≤ x) :
    (toGenContFract a tail).convs tail.length = evalContFract (a :: tail) := by
  rw [GenContFract.convs_eq_convs', convs'_toGenContFract]
  intro gp m _ hm
  simp only [toGenContFract_s, Stream'.Seq.ofList_get?, List.getElem?_map] at hm
  cases hget : tail[m]? with
  | none => simp [hget] at hm
  | some b =>
    simp only [hget, Option.map_some, Option.some.injEq] at hm
    subst gp
    obtain ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp hget
    have hb : (1 : ℚ) ≤ b := by exact_mod_cast htail b (hval ▸ List.getElem_mem hlt)
    exact ⟨zero_lt_one, lt_of_lt_of_le zero_lt_one hb⟩

end GenContFractBridge

/-! ### 4. Even-Length Standard Continued Fractions -/

section EvenContFract

/-- Predicate for a valid even-length standard continued fraction sequence `(a₁, ..., a_{2m})`:
nonempty, of even length, with every entry after the head at least `1`. -/
def IsEvenContFractSeq (a : List ℤ) : Prop :=
  a ≠ [] ∧ Even a.length ∧ ∀ x ∈ a.tail, 1 ≤ x

theorem isEvenContFractSeq_def (a : List ℤ) :
    IsEvenContFractSeq a ↔ a ≠ [] ∧ Even a.length ∧ ∀ x ∈ a.tail, 1 ≤ x := Iff.rfl

@[simp, grind =]
theorem isEvenContFractSeq_iff (a : List ℤ) :
    IsEvenContFractSeq a ↔ a ≠ [] ∧ Even a.length ∧ ∀ x ∈ a.tail, 1 ≤ x := Iff.rfl

theorem not_isEvenContFractSeq_nil : ¬ IsEvenContFractSeq [] := by
  simp [IsEvenContFractSeq]

theorem not_isEvenContFractSeq_singleton (a : ℤ) : ¬ IsEvenContFractSeq [a] := by
  simp [IsEvenContFractSeq]

/-- Characterization of a two-element even-length standard continued fraction sequence `[a, b]`.
-/
theorem isEvenContFractSeq_pair_iff (a b : ℤ) : IsEvenContFractSeq [a, b] ↔ 1 ≤ b := by
  simp [IsEvenContFractSeq]

/-- Recursive step characterization of a valid even-length standard continued fraction sequence
of length at least `3`. -/
theorem isEvenContFractSeq_cons_cons_cons_iff (a b c : ℤ) (rest : List ℤ) :
    IsEvenContFractSeq (a :: b :: c :: rest) ↔
      1 ≤ b ∧ 1 ≤ c ∧ IsEvenContFractSeq (c :: rest) := by
  simp only [IsEvenContFractSeq, List.length_cons, List.tail_cons, ne_eq,
    List.cons_ne_nil, not_false_eq_true, true_and]
  have hev : Even (rest.length + 1 + 1 + 1) ↔ Even (rest.length + 1) := by
    rw [Nat.even_add_one, Nat.even_add_one, not_not]
  constructor
  · rintro ⟨hEven, hmem⟩
    exact ⟨hmem b List.mem_cons_self, hmem c (List.mem_cons_of_mem b List.mem_cons_self),
      hev.mp hEven, fun x hx ↦ hmem x (List.mem_cons_of_mem b (List.mem_cons_of_mem c hx))⟩
  · rintro ⟨hb, hc, hEven, hmem⟩
    refine ⟨hev.mpr hEven, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact hmem x hx

/-- Every valid even-length standard continued fraction evaluates inside `(a₁, a₁ + 1]`. -/
theorem evalContFract_mem_Ioc_of_isEvenContFractSeq {a : List ℤ} (ha : IsEvenContFractSeq a) :
    evalContFract a ∈ Set.Ioc ((a.head ha.1 : ℚ)) ((a.head ha.1 : ℚ) + 1) := by
  rcases a with _ | ⟨a₁, t⟩
  · exact absurd rfl ha.1
  · rcases t with _ | ⟨b, rest⟩
    · exact absurd ha (not_isEvenContFractSeq_singleton a₁)
    · exact evalContFract_cons_cons_bounds a₁ b rest ha.2.2

/-- The head coefficient of any valid even-length standard continued fraction equals `⌈q⌉ - 1`. -/
theorem head_eq_ceil_sub_one_of_isEvenContFractSeq {a : List ℤ} (ha : IsEvenContFractSeq a) :
    a.head ha.1 = ⌈evalContFract a⌉ - 1 := by
  obtain ⟨hlo, hhi⟩ := evalContFract_mem_Ioc_of_isEvenContFractSeq ha
  have hceil : ⌈evalContFract a⌉ = a.head ha.1 + 1 :=
    Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; exact hhi⟩
  omega

/-- For non-integer rationals, the head of the even-length standard continued fraction agrees with
the floor `⌊q⌋`. -/
theorem head_eq_floor_of_isEvenContFractSeq_of_ne_ceil {a : List ℤ} (ha : IsEvenContFractSeq a)
    (hne : evalContFract a ≠ (⌈evalContFract a⌉ : ℚ)) :
    a.head ha.1 = ⌊evalContFract a⌋ := by
  obtain ⟨hlo, hhi⟩ := evalContFract_mem_Ioc_of_isEvenContFractSeq ha
  have hhead := head_eq_ceil_sub_one_of_isEvenContFractSeq ha
  have hne' : evalContFract a ≠ (a.head ha.1 : ℚ) + 1 := fun h ↦ by
    have h1 : (a.head ha.1 : ℚ) + 1 = (⌈evalContFract a⌉ : ℚ) := by
      exact_mod_cast (by omega : a.head ha.1 + 1 = ⌈evalContFract a⌉)
    exact hne (h.trans h1)
  exact (Int.floor_eq_iff.mpr ⟨hlo.le, lt_of_le_of_ne hhi hne'⟩).symm

/-- For any integer `k`, `[k - 1, 1]` is an even-length standard continued fraction evaluating to
`k`. -/
theorem isEvenContFractSeq_sub_one_one (k : ℤ) : IsEvenContFractSeq [k - 1, 1] := by
  simp [IsEvenContFractSeq]

/-- Evaluation of `[k - 1, 1]` equals `(k : ℚ)`. -/
theorem evalContFract_sub_one_one (k : ℤ) : evalContFract [k - 1, 1] = (k : ℚ) := by simp

/-- For every integer `k`, the head `k - 1` of the canonical even-length continued fraction
`[k - 1, 1]` differs from `⌊(k : ℚ)⌋ = k`. -/
theorem head_evenContFract_int_ne_floor (k : ℤ) :
    ([k - 1, 1] : List ℤ).head (by simp) ≠ ⌊evalContFract [k - 1, 1]⌋ := by simp

private lemma rat_inv_den_lt {r : ℚ} (hr0 : 0 < r) (hr1 : r < 1) : r⁻¹.den < r.den := by
  have hr_num_pos : 0 < r.num := Rat.num_pos.mpr hr0
  have hr_lt_num : (r.num : ℚ) < (r.den : ℚ) :=
    (div_lt_one (Nat.cast_pos.mpr r.den_pos)).mp (by rwa [Rat.num_div_den])
  have hr_num_lt_den : r.num < (r.den : ℤ) := by exact_mod_cast hr_lt_num
  have hinv_den : r⁻¹.den = r.num.natAbs := Rat.den_inv_of_ne_zero hr0.ne'
  omega

private lemma rat_inv_sub_ceil_sub_one_den_lt {q : ℚ} (hq : q - ((⌈q⌉ - 1 : ℤ) : ℚ) ≠ 1) :
    (q - ((⌈q⌉ - 1 : ℤ) : ℚ))⁻¹.den < q.den := by
  set r : ℚ := q - ((⌈q⌉ - 1 : ℤ) : ℚ)
  have hceil : (⌈q⌉ : ℚ) - 1 < q ∧ q ≤ (⌈q⌉ : ℚ) := Int.ceil_eq_iff.mp rfl
  have hcast : ((⌈q⌉ - 1 : ℤ) : ℚ) = (⌈q⌉ : ℚ) - 1 := by push_cast; ring
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < 1 := lt_of_le_of_ne (by linarith) hq
  have hr_den : r.den = q.den := Rat.sub_intCast_den q (⌈q⌉ - 1)
  rw [← hr_den]
  exact rat_inv_den_lt hr_pos hr_lt

private lemma rat_inv_fract_den_lt_of_ne_zero {x : ℚ} (hx : x - (⌊x⌋ : ℚ) ≠ 0) :
    (x - (⌊x⌋ : ℚ))⁻¹.den < x.den := by
  set r : ℚ := x - (⌊x⌋ : ℚ)
  have hr_pos : 0 < r :=
    sub_pos.mpr (lt_of_le_of_ne (Int.floor_le x) (Ne.symm (sub_ne_zero.mp hx)))
  have hr_lt : r < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
  have hr_den : r.den = x.den := Rat.sub_intCast_den x ⌊x⌋
  rw [← hr_den]
  exact rat_inv_den_lt hr_pos hr_lt

/-- Canonical computable even-length standard continued fraction expansion of a rational `q : ℚ`.
-/
def evenContFractOfRat (q : ℚ) : List ℤ :=
  let a₁ := ⌈q⌉ - 1
  let r₁ := q - (a₁ : ℚ)
  dite (r₁ = 1) (fun _ ↦ [a₁, 1]) fun _h₁ ↦
    let inv₁ := r₁⁻¹
    let b := ⌊inv₁⌋
    let r₂ := inv₁ - (b : ℚ)
    dite (r₂ = 0) (fun _ ↦ [a₁, b]) fun _h₂ ↦ a₁ :: b :: evenContFractOfRat r₂⁻¹
termination_by q.den
decreasing_by
  exact (rat_inv_fract_den_lt_of_ne_zero ‹_›).trans (rat_inv_sub_ceil_sub_one_den_lt ‹_›)

theorem evenContFractOfRat_def (q : ℚ) :
    evenContFractOfRat q =
      let a₁ := ⌈q⌉ - 1
      let r₁ := q - (a₁ : ℚ)
      if r₁ = 1 then [a₁, 1]
      else
        let inv₁ := r₁⁻¹
        let b := ⌊inv₁⌋
        let r₂ := inv₁ - (b : ℚ)
        if r₂ = 0 then [a₁, b]
        else a₁ :: b :: evenContFractOfRat r₂⁻¹ := by
  conv_lhs => rw [evenContFractOfRat]
  simp only [dite_eq_ite]

private lemma evenContFractOfRat_spec (q : ℚ) :
    IsEvenContFractSeq (evenContFractOfRat q) ∧
      evalContFract (evenContFractOfRat q) = q ∧
      ∃ t : List ℤ, evenContFractOfRat q = (⌈q⌉ - 1) :: t := by
  induction hn : q.den using Nat.strong_induction_on generalizing q with
  | ind n ih =>
    set a₁ : ℤ := ⌈q⌉ - 1
    set r₁ : ℚ := q - (a₁ : ℚ)
    have hceil : (⌈q⌉ : ℚ) - 1 < q ∧ q ≤ (⌈q⌉ : ℚ) := Int.ceil_eq_iff.mp rfl
    have ha₁_cast : (a₁ : ℚ) = (⌈q⌉ : ℚ) - 1 := by push_cast [a₁]; ring
    have hr₁_pos : 0 < r₁ := by linarith
    have hr₁_le : r₁ ≤ 1 := by linarith
    by_cases h₁ : r₁ = 1
    · have heq : evenContFractOfRat q = [a₁, 1] := by
        rw [evenContFractOfRat_def]; exact ite_eq_left h₁
      refine ⟨heq ▸ (isEvenContFractSeq_pair_iff a₁ 1).mpr le_rfl, ?_, ⟨[1], heq⟩⟩
      rw [heq, evalContFract_cons_cons, evalContFract_singleton]; linarith
    · have hr₁_lt : r₁ < 1 := lt_of_le_of_ne hr₁_le h₁
      set inv₁ : ℚ := r₁⁻¹
      have hinv₁_gt : 1 < inv₁ := (one_lt_inv₀ hr₁_pos).mpr hr₁_lt
      set b : ℤ := ⌊inv₁⌋
      have hb_ge1 : 1 ≤ b := Int.le_floor.mpr (by exact_mod_cast hinv₁_gt.le)
      set r₂ : ℚ := inv₁ - (b : ℚ)
      by_cases h₂ : r₂ = 0
      · have heq : evenContFractOfRat q = [a₁, b] := by
          rw [evenContFractOfRat_def]; dsimp only; rw [ite_eq_right h₁]; exact ite_eq_left h₂
        refine ⟨heq ▸ (isEvenContFractSeq_pair_iff a₁ b).mpr hb_ge1, ?_, ⟨[b], heq⟩⟩
        rw [heq, evalContFract_cons_cons, evalContFract_singleton]
        have hinv_eq : (b : ℚ) = inv₁ := by linarith
        rw [hinv_eq, show inv₁ = r₁⁻¹ from rfl, one_div, inv_inv]; linarith
      · have hr₂_pos : 0 < r₂ :=
          sub_pos.mpr (lt_of_le_of_ne (Int.floor_le inv₁) (Ne.symm (sub_ne_zero.mp h₂)))
        have hr₂_lt : r₂ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one inv₁)
        have hq'_gt : 1 < r₂⁻¹ := (one_lt_inv₀ hr₂_pos).mpr hr₂_lt
        have hden_lt : r₂⁻¹.den < n :=
          hn ▸ (rat_inv_fract_den_lt_of_ne_zero h₂).trans (rat_inv_sub_ceil_sub_one_den_lt h₁)
        obtain ⟨hseq', heval', ⟨t', ht'⟩⟩ := ih r₂⁻¹.den hden_lt r₂⁻¹ rfl
        have h2 : (1 : ℤ) < ⌈r₂⁻¹⌉ := Int.lt_ceil.mpr (by exact_mod_cast hq'_gt)
        have heq : evenContFractOfRat q = a₁ :: b :: evenContFractOfRat r₂⁻¹ := by
          rw [evenContFractOfRat_def]; dsimp only; rw [ite_eq_right h₁, ite_eq_right h₂]
        have hseq : IsEvenContFractSeq (evenContFractOfRat q) := by
          rw [heq, ht', isEvenContFractSeq_cons_cons_cons_iff]
          exact ⟨hb_ge1, by omega, ht' ▸ hseq'⟩
        refine ⟨hseq, ?_, ⟨b :: evenContFractOfRat r₂⁻¹, heq⟩⟩
        rw [heq, evalContFract_cons_cons, evalContFract_cons_of_ne_nil b hseq'.1, heval',
          one_div r₂⁻¹, inv_inv]
        have : (b : ℚ) + r₂ = r₁⁻¹ := by linarith
        rw [this, one_div, inv_inv]; linarith

/-- `Rat.evenContFractOfRat q` is always a valid even-length standard continued fraction
sequence. -/
@[simp 1100]
theorem isEvenContFractSeq_evenContFractOfRat (q : ℚ) :
    IsEvenContFractSeq (evenContFractOfRat q) :=
  (evenContFractOfRat_spec q).1

/-- Evaluating `Rat.evenContFractOfRat q` recovers `q`. -/
@[simp]
theorem evalContFract_evenContFractOfRat (q : ℚ) :
    evalContFract (evenContFractOfRat q) = q :=
  (evenContFractOfRat_spec q).2.1

private lemma evalContFract_not_int_of_even_tail (y : ℤ) {z : ℤ} (hz : 1 ≤ z) {u : List ℤ}
    (hseq : IsEvenContFractSeq (z :: u)) (y' : ℤ) :
    evalContFract (y :: z :: u) ≠ (y' : ℚ) := by
  intro heq
  rcases u with _ | ⟨w, v⟩
  · exact not_isEvenContFractSeq_singleton z hseq
  have hz_gt1 : 1 < evalContFract (z :: w :: v) :=
    one_lt_evalContFract_cons_cons z w v fun x hx ↦
      (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hz) (hseq.2.2 x)
  have hinv0 := one_div_pos.mpr (lt_trans zero_lt_one hz_gt1)
  have hinv1 := (div_lt_one (lt_trans zero_lt_one hz_gt1)).mpr hz_gt1
  rw [evalContFract_cons_cons] at heq
  have h1 : y < y' := by exact_mod_cast (by linarith : (y : ℚ) < (y' : ℚ))
  have h2 : y' < y + 1 := by exact_mod_cast (by linarith : (y' : ℚ) < (y : ℚ) + 1)
  omega

/-- Uniqueness of even-length standard continued fractions having the same evaluation. -/
theorem eq_of_isEvenContFractSeq_of_evalContFract_eq {a₁ a₂ : List ℤ}
    (ha₁ : IsEvenContFractSeq a₁) (ha₂ : IsEvenContFractSeq a₂)
    (heq : evalContFract a₁ = evalContFract a₂) : a₁ = a₂ := by
  induction hn : a₁.length using Nat.strong_induction_on generalizing a₁ a₂ with
  | ind n ih =>
    rcases a₁ with _ | ⟨x₁, t₁⟩
    · exact absurd rfl ha₁.1
    rcases a₂ with _ | ⟨x₂, t₂⟩
    · exact absurd rfl ha₂.1
    have hx : x₁ = x₂ := by
      have h1 := head_eq_ceil_sub_one_of_isEvenContFractSeq ha₁
      have h2 := head_eq_ceil_sub_one_of_isEvenContFractSeq ha₂
      simp only [List.head_cons] at h1 h2
      rw [h1, h2, heq]
    subst hx
    rcases t₁ with _ | ⟨y₁, r₁⟩
    · exact absurd ha₁ (not_isEvenContFractSeq_singleton x₁)
    rcases t₂ with _ | ⟨y₂, r₂⟩
    · exact absurd ha₂ (not_isEvenContFractSeq_singleton x₁)
    have htail_eq : evalContFract (y₁ :: r₁) = evalContFract (y₂ :: r₂) := by
      simp only [evalContFract_cons_cons, add_right_inj, one_div, inv_inj] at heq
      exact heq
    rcases r₁ with _ | ⟨z₁, u₁⟩ <;> rcases r₂ with _ | ⟨z₂, u₂⟩
    · have hy : (y₁ : ℚ) = (y₂ : ℚ) := by simpa using htail_eq
      exact congrArg (fun y ↦ [x₁, y]) (Int.cast_injective hy)
    · obtain ⟨_, hz₂, hseq₂⟩ := (isEvenContFractSeq_cons_cons_cons_iff x₁ y₂ z₂ u₂).mp ha₂
      exact absurd (by simpa using htail_eq.symm)
        (evalContFract_not_int_of_even_tail y₂ hz₂ hseq₂ y₁)
    · obtain ⟨_, hz₁, hseq₁⟩ := (isEvenContFractSeq_cons_cons_cons_iff x₁ y₁ z₁ u₁).mp ha₁
      exact absurd (by simpa using htail_eq)
        (evalContFract_not_int_of_even_tail y₁ hz₁ hseq₁ y₂)
    · obtain ⟨_, hz₁, hseq₁⟩ := (isEvenContFractSeq_cons_cons_cons_iff x₁ y₁ z₁ u₁).mp ha₁
      obtain ⟨_, hz₂, hseq₂⟩ := (isEvenContFractSeq_cons_cons_cons_iff x₁ y₂ z₂ u₂).mp ha₂
      have hbd₁ := evalContFract_cons_cons_bounds y₁ z₁ u₁ fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hz₁) (hseq₁.2.2 x)
      have hbd₂ := evalContFract_cons_cons_bounds y₂ z₂ u₂ fun x hx ↦
        (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hz₂) (hseq₂.2.2 x)
      have hy : y₁ = y₂ := by
        have h1 : y₁ < y₂ + 1 := by exact_mod_cast (by linarith : (y₁ : ℚ) < (y₂ : ℚ) + 1)
        have h2 : y₂ < y₁ + 1 := by exact_mod_cast (by linarith : (y₂ : ℚ) < (y₁ : ℚ) + 1)
        omega
      subst hy
      have hzu_eq : evalContFract (z₁ :: u₁) = evalContFract (z₂ :: u₂) := by
        simp only [evalContFract_cons_cons, add_right_inj, one_div, inv_inj] at htail_eq
        exact htail_eq
      rw [ih (z₁ :: u₁).length (by simp [← hn]) hseq₁ hseq₂ hzu_eq rfl]

/-- Characterization of `Rat.evenContFractOfRat q`: a sequence equals `evenContFractOfRat q` iff
it is a valid even-length standard continued fraction evaluating to `q`. -/
theorem eq_evenContFractOfRat_of_evalContFract {a : List ℤ}
    (ha : IsEvenContFractSeq a) {q : ℚ} (heq : evalContFract a = q) :
    a = evenContFractOfRat q :=
  eq_of_isEvenContFractSeq_of_evalContFract_eq ha (isEvenContFractSeq_evenContFractOfRat q)
    (by simp [heq])

/-- Every rational has a unique even-length standard continued fraction expansion. -/
theorem existsUnique_evenContFract (q : ℚ) :
    ∃! a : List ℤ, IsEvenContFractSeq a ∧ evalContFract a = q :=
  ⟨evenContFractOfRat q,
    ⟨isEvenContFractSeq_evenContFractOfRat q, evalContFract_evenContFractOfRat q⟩,
    fun _ ⟨ha, he⟩ ↦ eq_evenContFractOfRat_of_evalContFract ha he⟩

/-- Bundled equivalence between valid even-length standard continued fraction sequences and `ℚ`.
-/
def evenContFractEquiv : { a : List ℤ // IsEvenContFractSeq a } ≃ ℚ where
  toFun a := evalContFract a.1
  invFun q := ⟨evenContFractOfRat q, isEvenContFractSeq_evenContFractOfRat q⟩
  left_inv a := Subtype.ext (eq_evenContFractOfRat_of_evalContFract a.2 rfl).symm
  right_inv q := evalContFract_evenContFractOfRat q

@[simp]
theorem evenContFractEquiv_apply (a : { a : List ℤ // IsEvenContFractSeq a }) :
    evenContFractEquiv a = evalContFract a.1 := rfl

@[simp]
theorem evalContFract_evenContFractEquiv_symm (q : ℚ) :
    evalContFract (evenContFractEquiv.symm q).1 = q :=
  evalContFract_evenContFractOfRat q

theorem evenContFractEquiv_symm_apply (q : ℚ) :
    evenContFractEquiv.symm q =
      ⟨evenContFractOfRat q, isEvenContFractSeq_evenContFractOfRat q⟩ := rfl

/-- Interval membership `evalContFract a.1 ∈ Set.Ioc (a.1.head _) (a.1.head _ + 1)` on the subtype
domain of `Rat.evenContFractEquiv`. -/
theorem evenContFractEquiv_mem_Ioc (a : { a : List ℤ // IsEvenContFractSeq a }) :
    evalContFract a.1 ∈ Set.Ioc ((a.1.head a.2.1 : ℚ)) ((a.1.head a.2.1 : ℚ) + 1) :=
  evalContFract_mem_Ioc_of_isEvenContFractSeq a.2

end EvenContFract

/-! ### 5. Negative Continued Fractions and the Hirzebruch–Jung Formula -/

section NegContFract

/-- Predicate for a valid negative (Hirzebruch–Jung) continued fraction sequence
`(d₁, ..., dₖ)`: nonempty with every entry after the head at least `2`. -/
def IsNegContFractSeq (d : List ℤ) : Prop :=
  d ≠ [] ∧ ∀ x ∈ d.tail, 2 ≤ x

theorem isNegContFractSeq_def (d : List ℤ) :
    IsNegContFractSeq d ↔ d ≠ [] ∧ ∀ x ∈ d.tail, 2 ≤ x := Iff.rfl

@[simp, grind =]
theorem isNegContFractSeq_iff (d : List ℤ) :
    IsNegContFractSeq d ↔ d ≠ [] ∧ ∀ x ∈ d.tail, 2 ≤ x := Iff.rfl

theorem not_isNegContFractSeq_nil : ¬ IsNegContFractSeq [] := by simp [IsNegContFractSeq]
theorem isNegContFractSeq_singleton (d : ℤ) : IsNegContFractSeq [d] := by
  simp [IsNegContFractSeq]

/-- Recursive step characterization of a valid negative continued fraction sequence of length at
least `2`. -/
theorem isNegContFractSeq_cons_cons_iff (d₁ d₂ : ℤ) (rest : List ℤ) :
    IsNegContFractSeq (d₁ :: d₂ :: rest) ↔ 2 ≤ d₂ ∧ IsNegContFractSeq (d₂ :: rest) := by
  simp only [IsNegContFractSeq, List.tail_cons, ne_eq, List.cons_ne_nil, not_false_eq_true,
    true_and]
  constructor
  · intro h; exact ⟨h d₂ List.mem_cons_self, fun x hx ↦ h x (List.mem_cons_of_mem d₂ hx)⟩
  · rintro ⟨hd₂, hrest⟩ x hx
    exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hd₂) (hrest x)

private lemma negEuclid_mod_lt (a c : ℤ) (hc : 0 < c) :
    0 ≤ (-a) % c ∧ (-a) % c < c ∧ a = -((-a) / c) * c - (-a) % c := by
  have h0 : 0 ≤ (-a) % c := Int.emod_nonneg (-a) hc.ne'
  have hlt : (-a) % c < c := Int.emod_lt_of_pos (-a) hc
  have hdiv : c * ((-a) / c) + (-a) % c = -a := Int.mul_ediv_add_emod (-a) c
  exact ⟨h0, hlt, by linarith⟩

private lemma negEuclid_next_quot_ge_two {c r : ℤ} (hr0 : 0 < r) (hrc : r < c) :
    2 ≤ -((-c) / r) := by
  have hmod0 : 0 ≤ (-c) % r := Int.emod_nonneg (-c) hr0.ne'
  have hmod : (-c) % r < r := Int.emod_lt_of_pos (-c) hr0
  have hdiv : r * ((-c) / r) + (-c) % r = -c := Int.mul_ediv_add_emod (-c) r
  have hlt : (-c) / r < -1 := by nlinarith
  omega

/-- Compute the quotient and remainder lists `(q, r)` of the negative Euclidean algorithm for
integers `a` and `c > 0` (returning `([0], [])` when `c ≤ 0`). -/
def negEuclidAux (a c : ℤ) : List ℤ × List ℤ :=
  dite (0 < c) (fun _hc ↦
    let q₁ := -((-a) / c)
    let r₁ := (-a) % c
    dite (r₁ = 0) (fun _ ↦ ([q₁], [])) fun _ ↦
      let res := negEuclidAux c r₁
      (q₁ :: res.1, r₁ :: res.2))
    (fun _ ↦ ([0], []))
termination_by c.toNat
decreasing_by
  have hlt : (-a) % c < c := Int.emod_lt_of_pos (-a) (by assumption)
  omega

theorem negEuclidAux_def (a c : ℤ) :
    negEuclidAux a c =
      if 0 < c then
        let q₁ := -((-a) / c)
        let r₁ := (-a) % c
        if r₁ = 0 then ([q₁], [])
        else
          let res := negEuclidAux c r₁
          (q₁ :: res.1, r₁ :: res.2)
      else ([0], []) := by
  conv_lhs => rw [negEuclidAux]
  simp only [dite_eq_ite]

/-- Canonical computable negative continued fraction expansion of `q : ℚ`, computed via the
negative Euclidean algorithm on `q.num` and `q.den`. -/
def negContFractOfRat (q : ℚ) : List ℤ := (negEuclidAux q.num q.den).1

theorem negContFractOfRat_def (q : ℚ) :
    negContFractOfRat q = (negEuclidAux q.num q.den).1 := rfl

/-- Predicate characterizing a negative Euclidean algorithm chain for `(a, c)` with quotient
sequence `q = [q₁, ..., qₖ]` and intermediate remainder sequence `r = [r₁, ..., r_{k-1}]`: `q` is
nonempty with tail entries `≥ 2`, `r.length + 1 = q.length`, `0 < rᵢ < r_{i-1}` (with `r₀ = c`),
and `(a :: c :: r)[i] = q[i] * (c :: r)[i] - (r ++ [0])[i]` for all `i < q.length`. -/
def IsNegEuclidChain (a c : ℤ) (q r : List ℤ) : Prop :=
  q ≠ [] ∧ (∀ x ∈ q.tail, 2 ≤ x) ∧ r.length + 1 = q.length ∧
    (∀ i (hi : i < r.length), 0 < r[i] ∧ r[i] < (c :: r)[i]'(by simp; omega)) ∧
    (∀ i (hi : i < q.length) (_ : i < r.length + 1),
      (a :: c :: r)[i]'(by simp; omega) =
        q[i] * (c :: r)[i]'(by simp; omega) - (r ++ [0])[i]'(by simp; omega))

theorem isNegEuclidChain_def (a c : ℤ) (q r : List ℤ) :
    IsNegEuclidChain a c q r ↔
      q ≠ [] ∧ (∀ x ∈ q.tail, 2 ≤ x) ∧ r.length + 1 = q.length ∧
        (∀ i (hi : i < r.length), 0 < r[i] ∧ r[i] < (c :: r)[i]'(by simp; omega)) ∧
        (∀ i (hi : i < q.length) (_ : i < r.length + 1),
          (a :: c :: r)[i]'(by simp; omega) =
            q[i] * (c :: r)[i]'(by simp; omega) - (r ++ [0])[i]'(by simp; omega)) := Iff.rfl

@[simp, grind =]
theorem isNegEuclidChain_iff (a c : ℤ) (q r : List ℤ) :
    IsNegEuclidChain a c q r ↔
      q ≠ [] ∧ (∀ x ∈ q.tail, 2 ≤ x) ∧ r.length + 1 = q.length ∧
        (∀ i (hi : i < r.length), 0 < r[i] ∧ r[i] < (c :: r)[i]'(by simp; omega)) ∧
        (∀ i (hi : i < q.length) (_ : i < r.length + 1),
          (a :: c :: r)[i]'(by simp; omega) =
            q[i] * (c :: r)[i]'(by simp; omega) - (r ++ [0])[i]'(by simp; omega)) := Iff.rfl

private lemma negEuclidAux_basic (a c : ℤ) (hc : 0 < c) :
    IsNegEuclidChain a c (negEuclidAux a c).1 (negEuclidAux a c).2 ∧
      evalNegContFract (negEuclidAux a c).1 = (a : ℚ) / c := by
  induction hn : c.toNat using Nat.strong_induction_on generalizing a c with
  | ind n ih =>
    set q₁ : ℤ := -((-a) / c)
    set r₁ : ℤ := (-a) % c
    obtain ⟨hr0, hrc, haeq⟩ := negEuclid_mod_lt a c hc
    by_cases hr : r₁ = 0
    · have haux : negEuclidAux a c = ([q₁], []) := by
        rw [negEuclidAux_def, ite_eq_left hc]; exact ite_eq_left hr
      rw [haux]
      have haq : a = q₁ * c := by linarith
      have hdiv : (q₁ : ℚ) = (a : ℚ) / c := by
        have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
        rw [eq_div_iff hc0]; exact_mod_cast haq.symm
      refine ⟨⟨by simp, by simp, by simp, fun i hi ↦ by simp at hi, fun i hi _ ↦ ?_⟩, ?_⟩
      · simp only [List.length_singleton] at hi; obtain rfl : i = 0 := by omega
        simpa using haq
      · simpa using hdiv
    · have hr_pos : 0 < r₁ := lt_of_le_of_ne hr0 (Ne.symm hr)
      obtain ⟨hchain', heval'⟩ := ih r₁.toNat (by omega) c r₁ hr_pos rfl
      have haux : negEuclidAux a c =
          (q₁ :: (negEuclidAux c r₁).1, r₁ :: (negEuclidAux c r₁).2) := by
        rw [negEuclidAux_def, ite_eq_left hc]; exact ite_eq_right hr
      set qs := (negEuclidAux c r₁).1
      set rs := (negEuclidAux c r₁).2
      obtain ⟨q₂, qt, hqs⟩ := List.exists_cons_of_ne_nil hchain'.1
      have hq2 : 2 ≤ q₂ := by
        have heq0 := hchain'.2.2.2.2 0 (by simp [hqs]) (by simp)
        simp only [hqs, List.getElem_cons_zero] at heq0
        have hlt_r : (rs ++ [0])[0] < r₁ := by
          cases hrs : rs with
          | nil => simpa using hr_pos
          | cons _ _ => simpa [hrs] using (hchain'.2.2.2.1 0 (by simp [hrs])).2
        have hnn_r : 0 ≤ (rs ++ [0])[0] := by
          cases hrs : rs with
          | nil => simp
          | cons _ _ => simpa [hrs] using (hchain'.2.2.2.1 0 (by simp [hrs])).1.le
        have hq2_eq : q₂ = -((-c) / r₁) := by
          have h1 : r₁ * q₂ = c + (rs ++ [0])[0] := by linarith
          have : r₁ * ((-c) / r₁) + (-c) % r₁ = -c := Int.mul_ediv_add_emod (-c) r₁
          nlinarith [Int.emod_nonneg (-c) hr_pos.ne', Int.emod_lt_of_pos (-c) hr_pos]
        rw [hq2_eq]; exact negEuclid_next_quot_ge_two hr_pos hrc
      have htail2 : ∀ x ∈ qs, 2 ≤ x := fun x hx ↦ by
        rw [hqs] at hx
        exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hq2)
          (fun h ↦ hchain'.2.1 x (by simpa [hqs] using h))
      have heval : evalNegContFract (q₁ :: qs) = (a : ℚ) / c := by
        rw [evalNegContFract_cons_of_ne_nil q₁ hchain'.1, heval', one_div_div]
        have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
        field_simp [hc0]
        exact_mod_cast (show q₁ * c - r₁ = a by linarith)
      rw [haux]
      refine ⟨⟨by simp, by simpa using htail2, by simp [hchain'.2.2.1], ?_, ?_⟩, heval⟩
      · intro i hi
        rcases i with _ | j
        · exact ⟨hr_pos, hrc⟩
        · exact hchain'.2.2.2.1 j (by simpa using hi)
      · intro i hi hir
        rcases i with _ | j
        · simpa using (show a = q₁ * c - r₁ by linarith)
        · exact hchain'.2.2.2.2 j (by simpa using hi) (by simpa using hir)

/-- `Rat.negContFractOfRat q` is always a valid negative continued fraction sequence. -/
@[simp 1100]
theorem isNegContFractSeq_negContFractOfRat (q : ℚ) :
    IsNegContFractSeq (negContFractOfRat q) :=
  let h := (negEuclidAux_basic q.num q.den (by exact_mod_cast q.den_pos)).1
  ⟨h.1, h.2.1⟩

/-- Evaluating `Rat.negContFractOfRat q` recovers `q`. -/
@[simp]
theorem evalNegContFract_negContFractOfRat (q : ℚ) :
    evalNegContFract (negContFractOfRat q) = q := by
  have h := (negEuclidAux_basic q.num q.den (by exact_mod_cast q.den_pos)).2
  rw [← negContFractOfRat_def] at h
  rw [h, Int.cast_natCast, Rat.num_div_den]

/-- Uniqueness of negative continued fractions having the same evaluation. -/
theorem eq_of_isNegContFractSeq_of_evalNegContFract_eq {d₁ d₂ : List ℤ}
    (hd₁ : IsNegContFractSeq d₁) (hd₂ : IsNegContFractSeq d₂)
    (heq : evalNegContFract d₁ = evalNegContFract d₂) : d₁ = d₂ := by
  induction d₁ generalizing d₂ with
  | nil => exact absurd rfl hd₁.1
  | cons x₁ t₁ ih =>
    rcases d₂ with _ | ⟨x₂, t₂⟩
    · exact absurd rfl hd₂.1
    have ht₁ : ∀ x ∈ t₁, 2 ≤ x := hd₁.2
    have ht₂ : ∀ x ∈ t₂, 2 ≤ x := hd₂.2
    have hx : x₁ = x₂ := by
      rw [← ceil_evalNegContFract_cons x₁ ht₁, ← ceil_evalNegContFract_cons x₂ ht₂, heq]
    subst hx
    rcases t₁ with _ | ⟨y₁, s₁⟩ <;> rcases t₂ with _ | ⟨y₂, s₂⟩
    · rfl
    · exact absurd ((evalNegContFract_cons_eq_head_iff x₁ ht₂).mp (by simpa using heq.symm))
        (by simp)
    · exact absurd ((evalNegContFract_cons_eq_head_iff x₁ ht₁).mp (by simpa using heq)) (by simp)
    · have hsub : evalNegContFract (y₁ :: s₁) = evalNegContFract (y₂ :: s₂) := by
        simp only [evalNegContFract_cons_cons, sub_right_inj, one_div, inv_inj] at heq
        exact heq
      obtain ⟨_, hs₁⟩ := (isNegContFractSeq_cons_cons_iff x₁ y₁ s₁).mp hd₁
      obtain ⟨_, hs₂⟩ := (isNegContFractSeq_cons_cons_iff x₁ y₂ s₂).mp hd₂
      rw [ih hs₁ hs₂ hsub]

/-- Any valid negative continued fraction evaluating to `q` equals `Rat.negContFractOfRat q`. -/
theorem eq_negContFractOfRat_of_evalNegContFract {d : List ℤ}
    (hd : IsNegContFractSeq d) {q : ℚ} (heq : evalNegContFract d = q) :
    d = negContFractOfRat q :=
  eq_of_isNegContFractSeq_of_evalNegContFract_eq hd (isNegContFractSeq_negContFractOfRat q)
    (by simp [heq])

/-- Every rational has a unique negative continued fraction expansion. -/
theorem existsUnique_negContFract (q : ℚ) :
    ∃! d : List ℤ, IsNegContFractSeq d ∧ evalNegContFract d = q :=
  ⟨negContFractOfRat q,
    ⟨isNegContFractSeq_negContFractOfRat q, evalNegContFract_negContFractOfRat q⟩,
    fun _ ⟨hd, he⟩ ↦ eq_negContFractOfRat_of_evalNegContFract hd he⟩

/-- Bundled equivalence between valid negative continued fraction sequences and `ℚ`. -/
def negContFractEquiv : { d : List ℤ // IsNegContFractSeq d } ≃ ℚ where
  toFun d := evalNegContFract d.1
  invFun q := ⟨negContFractOfRat q, isNegContFractSeq_negContFractOfRat q⟩
  left_inv d := Subtype.ext (eq_negContFractOfRat_of_evalNegContFract d.2 rfl).symm
  right_inv q := evalNegContFract_negContFractOfRat q

@[simp]
theorem negContFractEquiv_apply (d : { d : List ℤ // IsNegContFractSeq d }) :
    negContFractEquiv d = evalNegContFract d.1 := rfl

@[simp]
theorem negContFractEquiv_symm_apply (q : ℚ) :
    negContFractEquiv.symm q =
      ⟨negContFractOfRat q, isNegContFractSeq_negContFractOfRat q⟩ := rfl

theorem evalNegContFract_negContFractEquiv_symm (q : ℚ) :
    evalNegContFract (negContFractEquiv.symm q).1 = q := by simp

/-- Hirzebruch–Jung transformation sending an even-length standard continued fraction
`(a₁, a₂, ..., a_{2m})` to
`(a₁ + 1, 2^{a₂ - 1}, a₃ + 2, 2^{a₄ - 1}, ..., a_{2m-1} + 2, 2^{a_{2m} - 1})`. -/
def hirzebruchSeq : List ℤ → List ℤ
  | [] => []
  | [a] => [a + 1]
  | [a, b] => (a + 1) :: List.replicate (b - 1).toNat 2
  | a :: b :: c :: rest =>
    (a + 1) :: List.replicate (b - 1).toNat 2 ++
      match hirzebruchSeq (c :: rest) with
      | [] => []
      | d :: ds => (d + 1) :: ds
termination_by l => l.length

theorem hirzebruchSeq_def (l : List ℤ) :
    hirzebruchSeq l = match l with
      | [] => []
      | [a] => [a + 1]
      | [a, b] => (a + 1) :: List.replicate (b - 1).toNat 2
      | a :: b :: c :: rest =>
        (a + 1) :: List.replicate (b - 1).toNat 2 ++
          match hirzebruchSeq (c :: rest) with
          | [] => []
          | d :: ds => (d + 1) :: ds := by
  cases l with
  | nil => rw [hirzebruchSeq]
  | cons _ t => cases t with
    | nil => rw [hirzebruchSeq]
    | cons _ u => cases u <;> rw [hirzebruchSeq]

@[simp, grind =] theorem hirzebruchSeq_nil : hirzebruchSeq [] = [] := by rw [hirzebruchSeq_def]
@[simp, grind =] theorem hirzebruchSeq_singleton (a : ℤ) : hirzebruchSeq [a] = [a + 1] := by
  rw [hirzebruchSeq_def]
@[simp, grind =]
theorem hirzebruchSeq_pair (a b : ℤ) :
    hirzebruchSeq [a, b] = (a + 1) :: List.replicate (b - 1).toNat 2 := by
  rw [hirzebruchSeq_def]

private lemma hirzebruchSeq_cons_head (a : ℤ) (l : List ℤ) :
    ∃ ds, hirzebruchSeq (a :: l) = (a + 1) :: ds := by
  cases l with
  | nil => exact ⟨[], by simp⟩
  | cons b u =>
    cases u with
    | nil => exact ⟨List.replicate (b - 1).toNat 2, by simp⟩
    | cons c rest => rw [hirzebruchSeq_def]; exact ⟨_, rfl⟩

@[simp, grind =]
theorem hirzebruchSeq_cons_cons_cons (a b c : ℤ) (rest : List ℤ) :
    hirzebruchSeq (a :: b :: c :: rest) =
      (a + 1) :: List.replicate (b - 1).toNat 2 ++
        (c + 2) :: (hirzebruchSeq (c :: rest)).tail := by
  obtain ⟨ds, hds⟩ := hirzebruchSeq_cons_head c rest
  rw [hirzebruchSeq_def]; dsimp only; rw [hds, List.tail_cons]; dsimp only
  rw [show c + 1 + 1 = c + 2 by ring]

private lemma evalNegContFract_replicate_two (k : ℕ) (hk : 1 ≤ k) :
    evalNegContFract (List.replicate k 2) = ((k : ℚ) + 1) / (k : ℚ) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ m' =>
      have hm0 : ((m' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [List.replicate_succ, evalNegContFract_cons_of_ne_nil 2 (by simp), ih (Nat.succ_pos m')]
      field_simp [hm0]; push_cast; ring

private lemma evalNegContFract_replicate_two_append (k : ℕ) {tail : List ℤ}
    (htail : tail ≠ []) (hgt : 1 < evalNegContFract tail) :
    evalNegContFract (List.replicate k 2 ++ tail) =
      ((k + 1 : ℚ) * (evalNegContFract tail - 1) + 1) /
        ((k : ℚ) * (evalNegContFract tail - 1) + 1) := by
  set x := evalNegContFract tail
  have hx0 : 0 < x - 1 := sub_pos.mpr hgt
  induction k with
  | zero => simp only [List.replicate_zero, List.nil_append, Nat.cast_zero, zero_add, one_mul,
      zero_mul, div_one]; ring
  | succ m ih =>
    have hne : List.replicate m 2 ++ tail ≠ [] := by cases tail <;> simp_all
    rw [List.replicate_succ, List.cons_append, evalNegContFract_cons_of_ne_nil 2 hne, ih]
    have hnum0 : (m + 1 : ℚ) * (x - 1) + 1 ≠ 0 := by positivity
    have hden0 : (m : ℚ) * (x - 1) + 1 ≠ 0 := by positivity
    rw [one_div_div]; field_simp [hnum0, hden0]; push_cast; ring

private lemma evalNegContFract_sub_one_replicate_two_append (a : ℤ) (m : ℤ) (hm : 1 ≤ m)
    {tail : List ℤ} (htail : tail ≠ []) (hgt : 1 < evalNegContFract tail) :
    evalNegContFract ((a + 1) :: List.replicate (m - 1).toNat 2 ++ tail) =
      (a : ℚ) + 1 / ((m : ℚ) + 1 / (evalNegContFract tail - 1)) := by
  have hrep_ne : List.replicate (m - 1).toNat (2 : ℤ) ++ tail ≠ [] := by cases tail <;> simp_all
  rw [List.cons_append, evalNegContFract_cons_of_ne_nil (a + 1) hrep_ne,
    evalNegContFract_replicate_two_append (m - 1).toNat htail hgt]
  have hcast : (((m - 1).toNat : ℕ) : ℚ) = (m : ℚ) - 1 := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m - 1)
  have hm1 : (0 : ℚ) ≤ (m : ℚ) - 1 := by exact_mod_cast (by omega : 0 ≤ m - 1)
  have hm0 : (0 : ℚ) < m := by exact_mod_cast lt_of_lt_of_le zero_lt_one hm
  have hx0 : 0 < evalNegContFract tail - 1 := sub_pos.mpr hgt
  have hA : (((m - 1).toNat : ℚ) + 1) * (evalNegContFract tail - 1) + 1 ≠ 0 := by
    rw [hcast]; positivity
  have hB : (m : ℚ) * (evalNegContFract tail - 1) + 1 ≠ 0 := by positivity
  rw [one_div_div, hcast]; field_simp [hA, hB, hx0.ne']; push_cast; ring

private lemma evalNegContFract_sub_one_replicate_two (a m : ℤ) (hm : 2 ≤ m) :
    evalNegContFract ((a + 1) :: List.replicate (m - 1).toNat (2 : ℤ)) =
      (a : ℚ) + 1 / (m : ℚ) := by
  have hk : 1 ≤ (m - 1).toNat := by omega
  have hrep_ne : List.replicate (m - 1).toNat (2 : ℤ) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_replicate, List.length_nil] at this
    omega
  rw [evalNegContFract_cons_of_ne_nil (a + 1) hrep_ne,
    evalNegContFract_replicate_two (m - 1).toNat hk]
  have hcast : (((m - 1).toNat : ℕ) : ℚ) = (m : ℚ) - 1 := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m - 1)
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hk0 : (((m - 1).toNat : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (by omega : (m - 1).toNat ≠ 0)
  rw [one_div_div, hcast]; field_simp [hm0, hk0]; push_cast; ring

private lemma hirzebruchSeq_spec {a : List ℤ} (ha : IsEvenContFractSeq a) :
    IsNegContFractSeq (hirzebruchSeq a) ∧ evalNegContFract (hirzebruchSeq a) = evalContFract a := by
  induction hn : a.length using Nat.strong_induction_on generalizing a with
  | ind n ih =>
    rcases a with _ | ⟨a₁, t⟩
    · exact absurd rfl ha.1
    rcases t with _ | ⟨a₂, rest⟩
    · exact absurd ha (not_isEvenContFractSeq_singleton a₁)
    rcases rest with _ | ⟨a₃, rest'⟩
    · have ha₂ : 1 ≤ a₂ := (isEvenContFractSeq_pair_iff a₁ a₂).mp ha
      rw [hirzebruchSeq_pair]
      refine ⟨⟨by simp, fun x hx ↦ ?_⟩, ?_⟩
      · simp only [List.tail_cons] at hx; exact (List.eq_of_mem_replicate hx).symm ▸ le_rfl
      · rcases eq_or_lt_of_le ha₂ with rfl | hgt
        · simp
        · exact evalNegContFract_sub_one_replicate_two a₁ a₂ hgt
    · obtain ⟨ha₂, ha₃, ha_rest⟩ := (isEvenContFractSeq_cons_cons_cons_iff a₁ a₂ a₃ rest').mp ha
      obtain ⟨hneg', heval'⟩ := ih (a₃ :: rest').length (by simp [← hn]) ha_rest rfl
      obtain ⟨ds, hds⟩ := hirzebruchSeq_cons_head a₃ rest'
      have htail_mem : ∀ x ∈ (a₃ + 2) :: ds, 2 ≤ x := fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have htail := hneg'.2; rw [hds, List.tail_cons] at htail; exact htail x hx
      have hgt_tail := one_lt_evalNegContFract (a₃ + 2) ds htail_mem
      have htail_eq : evalNegContFract ((a₃ + 2) :: ds) = evalContFract (a₃ :: rest') + 1 := by
        rw [show (a₃ + 2 : ℤ) = (a₃ + 1) + 1 by ring, evalNegContFract_add_one_cons, ← hds, heval']
      rw [hirzebruchSeq_cons_cons_cons, hds, List.tail_cons]
      refine ⟨⟨by simp, fun x hx ↦ ?_⟩, ?_⟩
      · rw [List.cons_append] at hx
        simp only [List.tail_cons, List.mem_append] at hx
        exact hx.elim (fun h ↦ (List.eq_of_mem_replicate h).symm ▸ le_rfl) (htail_mem x)
      · rw [evalNegContFract_sub_one_replicate_two_append a₁ a₂ ha₂ (by simp) hgt_tail,
          htail_eq, add_sub_cancel_right, ← evalContFract_cons_cons a₂ a₃ rest',
          ← evalContFract_cons_cons a₁ a₂ (a₃ :: rest')]

/-- The Hirzebruch–Jung sequence of any valid even-length standard continued fraction sequence is
a valid negative continued fraction sequence. -/
theorem isNegContFractSeq_hirzebruchSeq {a : List ℤ} (ha : IsEvenContFractSeq a) :
    IsNegContFractSeq (hirzebruchSeq a) := (hirzebruchSeq_spec ha).1

/-- Evaluating `Rat.hirzebruchSeq a` as a negative continued fraction equals `Rat.evalContFract a`.
-/
theorem evalNegContFract_hirzebruchSeq {a : List ℤ} (ha : IsEvenContFractSeq a) :
    evalNegContFract (hirzebruchSeq a) = evalContFract a := (hirzebruchSeq_spec ha).2

/-- Hirzebruch–Jung uniqueness formula: if `a` is a valid even-length standard continued fraction
sequence and `d` is a valid negative continued fraction sequence with
`evalContFract a = evalNegContFract d`, then `d = Rat.hirzebruchSeq a`. -/
theorem hirzebruchSeq_eq_of_evalContFract_eq_evalNegContFract {a d : List ℤ}
    (ha : IsEvenContFractSeq a) (hd : IsNegContFractSeq d)
    (heq : evalContFract a = evalNegContFract d) : d = hirzebruchSeq a :=
  eq_of_isNegContFractSeq_of_evalNegContFract_eq hd (isNegContFractSeq_hirzebruchSeq ha)
    (heq.symm.trans (evalNegContFract_hirzebruchSeq ha).symm)

/-- The Hirzebruch–Jung sequence of `a` equals `Rat.negContFractOfRat (Rat.evalContFract a)`. -/
theorem hirzebruchSeq_eq_negContFractOfRat {a : List ℤ} (ha : IsEvenContFractSeq a) :
    hirzebruchSeq a = negContFractOfRat (evalContFract a) :=
  (hirzebruchSeq_eq_of_evalContFract_eq_evalNegContFract ha
    (isNegContFractSeq_negContFractOfRat (evalContFract a))
    (evalNegContFract_negContFractOfRat (evalContFract a)).symm).symm

/-- Commuting triangle between `Rat.evenContFractEquiv`, `Rat.hirzebruchSeq`, and
`Rat.negContFractEquiv`. -/
theorem negContFractEquiv_hirzebruchSeq (a : { a : List ℤ // IsEvenContFractSeq a }) :
    negContFractEquiv ⟨hirzebruchSeq a.1, isNegContFractSeq_hirzebruchSeq a.2⟩ =
      evenContFractEquiv a := by
  simp [evalNegContFract_hirzebruchSeq a.2]

end NegContFract

/-! ### 6. Negative Euclidean Algorithm and Positive-Divisor Characterization -/

section NegEuclid

private lemma isNegEuclidChain_tail {a c q₀ q₁ : ℤ} {qs : List ℤ} {r₀ : ℤ} {rs : List ℤ}
    (h : IsNegEuclidChain a c (q₀ :: q₁ :: qs) (r₀ :: rs)) :
    IsNegEuclidChain c r₀ (q₁ :: qs) rs := by
  rcases h with ⟨_, htail, hlen, hrem, heqn⟩
  refine ⟨List.cons_ne_nil q₁ qs, fun x hx ↦ htail x (List.mem_cons_of_mem q₁ hx),
    by simpa using hlen, fun i hi ↦ hrem (i + 1) (by simpa using hi),
    fun i hi hir ↦ heqn (i + 1) (by simpa using hi) (by simpa using hir)⟩

/-- Equation projection on `IsNegEuclidChain` requiring only `i < q.length`. -/
theorem eq_at_of_isNegEuclidChain {a c : ℤ} {q r : List ℤ} (h : IsNegEuclidChain a c q r)
    (i : ℕ) (hi : i < q.length) :
    (a :: c :: r)[i]'(by have := h.2.2.1; simp; omega) =
      q[i] * (c :: r)[i]'(by have := h.2.2.1; simp; omega) -
        (r ++ [0])[i]'(by have := h.2.2.1; simp; omega) :=
  h.2.2.2.2 i hi (by have := h.2.2.1; omega)

/-- Every divisor `(c :: r)[i]` in a negative Euclidean chain starting from `c > 0` is strictly
positive. -/
theorem divisor_pos_of_isNegEuclidChain {a c : ℤ} (hc : 0 < c) {q r : List ℤ}
    (h : IsNegEuclidChain a c q r) (i : ℕ) (hi : i < q.length) :
    0 < (c :: r)[i]'(by have := h.2.2.1; simp; omega) := by
  cases i with
  | zero => simpa using hc
  | succ j => exact (h.2.2.2.1 j (by have := h.2.2.1; omega)).1

/-- Explicit ceiling characterization of every quotient step in a negative Euclidean chain:
`q[i] = ⌈((a :: c :: r)[i] : ℚ) / (c :: r)[i]⌉`. -/
theorem quot_eq_ceil_of_isNegEuclidChain {a c : ℤ} (hc : 0 < c) {q r : List ℤ}
    (h : IsNegEuclidChain a c q r) (i : ℕ) (hi : i < q.length) :
    q[i] = ⌈((a :: c :: r)[i]'(by have := h.2.2.1; simp; omega) : ℚ) /
      (c :: r)[i]'(by have := h.2.2.1; simp; omega)⌉ := by
  have hlen : r.length + 1 = q.length := h.2.2.1
  have hy_pos_q : (0 : ℚ) < ((c :: r)[i]'(by simp; omega) : ℚ) :=
    by exact_mod_cast divisor_pos_of_isNegEuclidChain hc h i hi
  have heq := eq_at_of_isNegEuclidChain h i hi
  have hdiv : ((a :: c :: r)[i]'(by simp; omega) : ℚ) / (c :: r)[i]'(by simp; omega) =
      (q[i] : ℚ) - ((r ++ [0])[i]'(by simp; omega) : ℚ) / (c :: r)[i]'(by simp; omega) := by
    have heq_q : ((a :: c :: r)[i]'(by simp; omega) : ℚ) =
        (q[i] : ℚ) * (c :: r)[i]'(by simp; omega) - (r ++ [0])[i]'(by simp; omega) := by
      exact_mod_cast heq
    field_simp [hy_pos_q.ne']; linarith
  rw [hdiv]
  refine (Int.ceil_eq_iff.mpr ?_).symm
  by_cases hir : i < r.length
  · have hrem := h.2.2.2.1 i hir
    have hz_eq : (r ++ [0])[i]'(by simp; omega) = r[i] := List.getElem_append_left hir
    have hz_pos : (0 : ℚ) < ((r ++ [0])[i]'(by simp; omega) : ℚ) := by
      rw [hz_eq]; exact_mod_cast hrem.1
    have hz_lt : ((r ++ [0])[i]'(by simp; omega) : ℚ) < ((c :: r)[i]'(by simp; omega) : ℚ) := by
      rw [hz_eq]; exact_mod_cast hrem.2
    have hfrac_pos := div_pos hz_pos hy_pos_q
    have hfrac_lt := (div_lt_one hy_pos_q).mpr hz_lt
    exact ⟨by linarith, by linarith⟩
  · have hz_eq : (r ++ [0])[i]'(by simp; omega) = 0 := by
      rw [List.getElem_append_right (by omega)]; simp [show i = r.length by omega]
    rw [hz_eq, Int.cast_zero, zero_div, sub_zero]
    exact ⟨by linarith, le_rfl⟩

/-- For any negative Euclidean chain for `(a, c)` with `0 < c`, `evalNegContFract q = (a : ℚ) / c`.
-/
theorem evalNegContFract_of_isNegEuclidChain {a c : ℤ} (hc : 0 < c) {q r : List ℤ}
    (h : IsNegEuclidChain a c q r) : evalNegContFract q = (a : ℚ) / c := by
  induction q generalizing a c r with
  | nil => exact absurd rfl h.1
  | cons q₀ qs ih =>
    rcases qs with _ | ⟨q₁, qt⟩
    · have hlen := h.2.2.1; simp only [List.length_singleton] at hlen
      have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hr
      have heq0 := eq_at_of_isNegEuclidChain h 0 (by simp)
      simp only [List.getElem_cons_zero, List.nil_append] at heq0
      have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
      rw [evalNegContFract_singleton, eq_div_iff hc0]; exact_mod_cast (show q₀ * c = a by linarith)
    · rcases r with _ | ⟨r₀, rs⟩
      · have := h.2.2.1; simp at this
      have hr₀_pos : 0 < r₀ := (h.2.2.2.1 0 (by simp)).1
      have iht := ih hr₀_pos (isNegEuclidChain_tail h)
      have heq0 := eq_at_of_isNegEuclidChain h 0 (by simp)
      simp only [List.getElem_cons_zero, List.cons_append] at heq0
      have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast hc.ne'
      rw [evalNegContFract_cons_cons, iht, one_div_div]; field_simp [hc0]
      exact_mod_cast (show q₀ * c - r₀ = a by linarith)

/-- Every negative Euclidean chain for `(a, c)` with `0 < c` has quotient sequence equal to
`Rat.negContFractOfRat ((a : ℚ) / c)`. -/
theorem eq_negContFractOfRat_of_isNegEuclidChain {a c : ℤ} (hc : 0 < c) {q r : List ℤ}
    (h : IsNegEuclidChain a c q r) : q = negContFractOfRat ((a : ℚ) / c) :=
  eq_negContFractOfRat_of_evalNegContFract ⟨h.1, h.2.1⟩
    (evalNegContFract_of_isNegEuclidChain hc h)

private lemma isNegEuclidChain_unique {a c : ℤ} (hc : 0 < c) {q₁ r₁ q₂ r₂ : List ℤ}
    (h₁ : IsNegEuclidChain a c q₁ r₁) (h₂ : IsNegEuclidChain a c q₂ r₂) :
    q₁ = q₂ ∧ r₁ = r₂ := by
  induction q₁ generalizing a c r₁ q₂ r₂ with
  | nil => exact absurd rfl h₁.1
  | cons x₁ t₁ ih =>
    rcases q₂ with _ | ⟨x₂, t₂⟩
    · exact absurd rfl h₂.1
    have hx : x₁ = x₂ := by
      have hq1 := quot_eq_ceil_of_isNegEuclidChain hc h₁ 0 (by simp)
      have hq2 := quot_eq_ceil_of_isNegEuclidChain hc h₂ 0 (by simp)
      simpa using hq1.trans hq2.symm
    subst hx
    have heq1 := eq_at_of_isNegEuclidChain h₁ 0 (by simp)
    have heq2 := eq_at_of_isNegEuclidChain h₂ 0 (by simp)
    simp only [List.getElem_cons_zero] at heq1 heq2
    rcases r₁ with _ | ⟨u₁, rs₁⟩ <;> rcases r₂ with _ | ⟨u₂, rs₂⟩
    · have hl₁ := h₁.2.2.1; simp only [List.length_nil, List.length_cons, zero_add] at hl₁
      have hl₂ := h₂.2.2.1; simp only [List.length_nil, List.length_cons, zero_add] at hl₂
      obtain rfl : t₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
      obtain rfl : t₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
      exact ⟨rfl, rfl⟩
    · have h0 := (h₂.2.2.2.1 0 (by simp)).1
      simp only [List.nil_append, List.cons_append, List.getElem_cons_zero] at heq1 heq2 h0; omega
    · have h0 := (h₁.2.2.2.1 0 (by simp)).1
      simp only [List.nil_append, List.cons_append, List.getElem_cons_zero] at heq1 heq2 h0; omega
    · have hu : u₁ = u₂ := by
        simp only [List.cons_append, List.getElem_cons_zero] at heq1 heq2; omega
      subst hu
      rcases t₁ with _ | ⟨y₁, qs₁⟩
      · have := h₁.2.2.1; simp at this
      rcases t₂ with _ | ⟨y₂, qs₂⟩
      · have := h₂.2.2.1; simp at this
      obtain ⟨hqt, hrt⟩ := ih (h₁.2.2.2.1 0 (by simp)).1
        (isNegEuclidChain_tail h₁) (isNegEuclidChain_tail h₂)
      exact ⟨by rw [hqt], by rw [hrt]⟩

/-- Sharp existence and uniqueness for the negative Euclidean algorithm: for any `a : ℤ` and
`c > 0`, there is a unique pair `(q, r)` satisfying `IsNegEuclidChain a c q r`. -/
theorem existsUnique_isNegEuclidChain (a : ℤ) {c : ℤ} (hc : 0 < c) :
    ∃! p : List ℤ × List ℤ, IsNegEuclidChain a c p.1 p.2 := by
  have hb := (negEuclidAux_basic a c hc).1
  refine ⟨negEuclidAux a c, hb, fun p hp ↦ ?_⟩
  obtain ⟨hq, hr⟩ := isNegEuclidChain_unique hc hp hb
  exact Prod.ext hq hr

/-- Coprimality propagates along every adjacent remainder pair `(a :: c :: r)[i], (c :: r)[i]`
and `(c :: r)[i], (r ++ [0])[i]` in a negative Euclidean chain when `IsCoprime a c`. -/
theorem isCoprime_of_isNegEuclidChain {a c : ℤ} (hcop : IsCoprime a c) {q r : List ℤ}
    (h : IsNegEuclidChain a c q r) (i : ℕ) (hi : i < q.length) :
    IsCoprime ((a :: c :: r)[i]'(by have := h.2.2.1; simp; omega))
        ((c :: r)[i]'(by have := h.2.2.1; simp; omega)) ∧
      IsCoprime ((c :: r)[i]'(by have := h.2.2.1; simp; omega))
        ((r ++ [0])[i]'(by have := h.2.2.1; simp; omega)) := by
  induction i generalizing a c q r with
  | zero =>
    have heq0 := eq_at_of_isNegEuclidChain h 0 hi
    simp only [List.getElem_cons_zero] at heq0
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨⟨u, v, huv⟩, ⟨u * q[0] + v, -u, ?_⟩⟩
    calc
      (u * q[0] + v) * (c :: r)[0] + -u * (r ++ [0])[0]
        = u * (q[0] * c - (r ++ [0])[0]) + v * c := by simp only [List.getElem_cons_zero]; ring
      _ = u * a + v * c := by rw [← heq0]
      _ = 1 := huv
  | succ j ih =>
    rcases q with _ | ⟨q₀, qs⟩
    · exact absurd rfl h.1
    rcases qs with _ | ⟨q₁, qt⟩
    · simp at hi
    rcases r with _ | ⟨r₀, rs⟩
    · have := h.2.2.1; simp at this
    have heq0 := eq_at_of_isNegEuclidChain h 0 (by simp)
    simp only [List.getElem_cons_zero, List.cons_append] at heq0
    obtain ⟨u, v, huv⟩ := hcop
    have hcop' : IsCoprime c r₀ := ⟨u * q₀ + v, -u, by
      calc
        (u * q₀ + v) * c + -u * r₀ = u * (q₀ * c - r₀) + v * c := by ring
        _ = u * a + v * c := by rw [← heq0]
        _ = 1 := huv⟩
    exact ih hcop' (isNegEuclidChain_tail h) (by simpa using hi)

/-- When `IsCoprime a c` and `0 < c`, the final positive divisor `(c :: r)[q.length - 1]` in the
negative Euclidean chain equals `1`. -/
theorem last_divisor_eq_one_of_isNegEuclidChain {a c : ℤ} (hcop : IsCoprime a c) (hc : 0 < c)
    {q r : List ℤ} (h : IsNegEuclidChain a c q r) :
    (c :: r)[q.length - 1]'(by have := h.2.2.1; simp; omega) = 1 := by
  have hlen : r.length + 1 = q.length := h.2.2.1
  have hlt : q.length - 1 < q.length := Nat.sub_lt (List.length_pos_iff.mpr h.1) zero_lt_one
  have hpos := divisor_pos_of_isNegEuclidChain hc h (q.length - 1) hlt
  have hcop_last := (isCoprime_of_isNegEuclidChain hcop h (q.length - 1) hlt).2
  have hzero : (r ++ [0])[q.length - 1]'(by simp; omega) = 0 := by
    rw [List.getElem_append_right (by omega)]; simp [show q.length - 1 - r.length = 0 by omega]
  rw [hzero, isCoprime_zero_right] at hcop_last
  rcases Int.isUnit_iff.mp hcop_last with h1 | h1 <;> omega

/-- `getLast` form of `Rat.last_divisor_eq_one_of_isNegEuclidChain`. -/
theorem getLast_divisor_eq_one_of_isNegEuclidChain {a c : ℤ} (hcop : IsCoprime a c) (hc : 0 < c)
    {q r : List ℤ} (h : IsNegEuclidChain a c q r) :
    (c :: r).getLast (List.cons_ne_nil c r) = 1 := by
  have hlen : r.length + 1 = q.length := h.2.2.1
  have hget : (c :: r)[q.length - 1]'(by simp; omega) = 1 :=
    last_divisor_eq_one_of_isNegEuclidChain hcop hc h
  have hidx : (c :: r).length - 1 = q.length - 1 := by simp [hlen]
  have hopt : (c :: r)[(c :: r).length - 1]? = some 1 := by
    rw [hidx, List.getElem?_eq_getElem (by simp [hlen]; omega), hget]
  rw [List.getLast_eq_getElem]
  exact Option.some.inj ((List.getElem?_eq_getElem (by simp)).symm.trans hopt)

/-- For coprime integers `a` and `c > 0`, there exists a unique negative Euclidean chain `(q, r)`,
satisfying `(a : ℚ) / c = evalNegContFract q`, `q = negContFractOfRat ((a : ℚ) / c)`, and final
divisor `1`. -/
theorem existsUnique_isNegEuclidChain_of_isCoprime {a c : ℤ} (hcop : IsCoprime a c) (hc : 0 < c) :
    ∃! p : List ℤ × List ℤ, IsNegEuclidChain a c p.1 p.2 ∧
      (a : ℚ) / c = evalNegContFract p.1 ∧
      p.1 = negContFractOfRat ((a : ℚ) / c) ∧
      (c :: p.2).getLast (List.cons_ne_nil c p.2) = 1 := by
  obtain ⟨p, hp, hpuniq⟩ := existsUnique_isNegEuclidChain a hc
  refine ⟨p, ⟨hp, (evalNegContFract_of_isNegEuclidChain hc hp).symm,
    eq_negContFractOfRat_of_isNegEuclidChain hc hp,
    getLast_divisor_eq_one_of_isNegEuclidChain hcop hc hp⟩, fun p' ⟨hp', _⟩ ↦ hpuniq p' hp'⟩

/-- Obstruction for negative divisors: if `c ≤ -2` and `IsCoprime a c`, no negative Euclidean chain
can exist because `c ∤ a` forces a first remainder `0 < r₁ < c ≤ -2`. -/
theorem not_exists_isNegEuclidChain_of_le_neg_two {a c : ℤ} (hc : c ≤ -2)
    (hcop : IsCoprime a c) : ¬ ∃ q r : List ℤ, IsNegEuclidChain a c q r := by
  rintro ⟨q, r, h⟩
  rcases r with _ | ⟨r₀, rs⟩
  · have heq0 := eq_at_of_isNegEuclidChain h 0 (List.length_pos_iff.mpr h.1)
    simp only [List.getElem_cons_zero, List.nil_append, sub_zero] at heq0
    obtain ⟨u, v, huv⟩ := hcop
    have hmul : (u * q[0]'(List.length_pos_iff.mpr h.1) + v) * c = 1 := by
      calc
        (u * q[0]'(List.length_pos_iff.mpr h.1) + v) * c
          = u * (q[0]'(List.length_pos_iff.mpr h.1) * c) + v * c := by ring
        _ = u * a + v * c := by rw [← heq0]
        _ = 1 := huv
    by_cases hk : 0 ≤ u * q[0]'(List.length_pos_iff.mpr h.1) + v
    · nlinarith
    · have hk1 : u * q[0]'(List.length_pos_iff.mpr h.1) + v ≤ -1 := by omega
      nlinarith
  · have hrem := h.2.2.2.1 0 (by simp)
    simp only [List.getElem_cons_zero] at hrem
    omega

/-- Counterexample showing that `0 < c` cannot be weakened to `c ≠ 0` in the negative Euclidean
algorithm: `1` and `-2` are coprime with `-2 ≠ 0`, yet no negative Euclidean chain exists for
`(1, -2)`. -/
theorem not_exists_isNegEuclidChain_one_neg_two :
    IsCoprime (1 : ℤ) (-2) ∧ (-2 : ℤ) ≠ 0 ∧ ¬ ∃ q r : List ℤ, IsNegEuclidChain 1 (-2) q r :=
  ⟨isCoprime_one_left, by norm_num,
    not_exists_isNegEuclidChain_of_le_neg_two (by norm_num) isCoprime_one_left⟩

end NegEuclid

end Papers.arxiv_2104_01274.Rat
