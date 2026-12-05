module

/- Source paper attribution (adapted work):
Franziskus Wiesnet and Nils Köpp, "Limits of real numbers in the binary signed digit
representation", arXiv:2103.15702 (https://arxiv.org/abs/2103.15702),
DOI 10.46298/lmcs-18(3:24)2022, Copyright © 2021–2022 Franziskus Wiesnet and Nils Köpp,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode
https://creativecommons.org/licenses/by/4.0/legalcode). Provided as-is without warranties
(see Section 5 of CC BY 4.0). Adapted into an AI-generated Lean 4 formalization with
modifications; no endorsement by the original authors is implied. -/

public import PaperLib.Analysis.Calculus.SignedDigit.Arithmetic
public import Papers.arxiv_2103_15702.Defs

import Mathlib.Data.Stream.Init

/-!
# Direct Coinductive Limit Theorem for Signed-Digit Reals

This module formalizes the direct coinductive proof of the convergence theorem for the binary
signed-digit interval `Real.CoI` and its extracted stream limit algorithms:

1. **Unit-shift and doubling closure via coinduction**:
   `Papers.arxiv_2103_15702.coINegToCoIPlusOne` and
   `Papers.arxiv_2103_15702.coIPosToCoIMinusOne` (proved directly via `Real.coI_coind`),
   computation rule checks for `Real.coIShiftPlusOneStream` and `Real.coIShiftMinusOneStream`, and
   `Papers.arxiv_2103_15702.coIToCoIDouble`.
2. **Quarter-shifted halving**: `Papers.arxiv_2103_15702.coIAvHalfPlus` and
   `Papers.arxiv_2103_15702.coIAvHalfMinus` together with the extracted two-digit stream
   transformers `Papers.arxiv_2103_15702.qPlus` and `Papers.arxiv_2103_15702.qMinus` and their
   exact evaluation theorems `Papers.arxiv_2103_15702.evalSignedDigit_qPlus` and
   `Papers.arxiv_2103_15702.evalSignedDigit_qMinus`.
3. **Three-way lookahead classification**: `Papers.arxiv_2103_15702.tripleCases` on `Real.CoI`,
   the inductive branch tag `Papers.arxiv_2103_15702.TripleCase`, the 3-digit lookahead classifier
   `Papers.arxiv_2103_15702.cTripleCases`, and its soundness lemmas
   `Papers.arxiv_2103_15702.cTripleCases_eq_caseR`,
   `Papers.arxiv_2103_15702.cTripleCases_eq_caseM`, and
   `Papers.arxiv_2103_15702.cTripleCases_eq_caseL`.
4. **Direct limit theorem and extracted algorithms**: `Papers.arxiv_2103_15702.sdLim_direct`
   (proved directly via `Real.coI_coind` and `Papers.arxiv_2103_15702.tripleCases`), the
   corecursive limit algorithms `Papers.arxiv_2103_15702.coilim` (using `max (M 4) n`) and
   `Papers.arxiv_2103_15702.coilimAdd` (using `M 4 + n`) with soundness proofs
   `Papers.arxiv_2103_15702.evalSignedDigit_coilim` and
   `Papers.arxiv_2103_15702.evalSignedDigit_coilimAdd`, prefix-lookahead congruence bounds
   (`Papers.arxiv_2103_15702.coIDoubleStream_prefix_congr`,
   `Papers.arxiv_2103_15702.qPlus_prefix_congr`,
   `Papers.arxiv_2103_15702.qMinus_prefix_congr`,
   `Papers.arxiv_2103_15702.coilim_prefix_congr`,
   `Papers.arxiv_2103_15702.coilimAdd_prefix_congr`), and concrete non-vacuity checks on
   constant and non-constant converging sequences.

## Main declarations

- `Papers.arxiv_2103_15702.coINegToCoIPlusOne`, `Papers.arxiv_2103_15702.coIPosToCoIMinusOne`,
  `Papers.arxiv_2103_15702.coIShiftPlusOneStream_rules`,
  `Papers.arxiv_2103_15702.coIShiftMinusOneStream_rules`,
  `Papers.arxiv_2103_15702.coIToCoIDouble`.
- `Papers.arxiv_2103_15702.coIAvHalfPlus`, `Papers.arxiv_2103_15702.coIAvHalfMinus`,
  `Papers.arxiv_2103_15702.qPlus`, `Papers.arxiv_2103_15702.qMinus`,
  `Papers.arxiv_2103_15702.evalSignedDigit_qPlus`,
  `Papers.arxiv_2103_15702.evalSignedDigit_qMinus`.
- `Papers.arxiv_2103_15702.tripleCases`, `Papers.arxiv_2103_15702.cTripleCases`,
  `Papers.arxiv_2103_15702.cTripleCases_eq_caseR`,
  `Papers.arxiv_2103_15702.cTripleCases_eq_caseM`,
  `Papers.arxiv_2103_15702.cTripleCases_eq_caseL`.
- `Papers.arxiv_2103_15702.sdLim_direct`, `Papers.arxiv_2103_15702.coilimStep`,
  `Papers.arxiv_2103_15702.coilim`, `Papers.arxiv_2103_15702.evalSignedDigit_coilim`,
  `Papers.arxiv_2103_15702.coilimAddStep`, `Papers.arxiv_2103_15702.coilimAdd`,
  `Papers.arxiv_2103_15702.evalSignedDigit_coilimAdd`.
- `Papers.arxiv_2103_15702.coIDoubleStream_prefix_congr`,
  `Papers.arxiv_2103_15702.qPlus_prefix_congr`,
  `Papers.arxiv_2103_15702.qMinus_prefix_congr`,
  `Papers.arxiv_2103_15702.coilim_prefix_congr`,
  `Papers.arxiv_2103_15702.coilimAdd_prefix_congr`,
  `Papers.arxiv_2103_15702.halfPowStream`, `Papers.arxiv_2103_15702.thirdApproxStream`.

## Source correspondence

- `limit.tex` (`arXiv:2103.15702`):
  - Section `` (`Convergence theorem`), Subsection 3.1 (`Direct approach`):
    - ``: `Papers.arxiv_2103_15702.coINegToCoIPlusOne`,
      `Papers.arxiv_2103_15702.coIPosToCoIMinusOne`,
      `Papers.arxiv_2103_15702.coIShiftPlusOneStream_rules`,
      `Papers.arxiv_2103_15702.coIShiftMinusOneStream_rules`.
    - ``: `Papers.arxiv_2103_15702.coIToCoIDouble` (reusing
      `Real.coIDoubleStream` from `PaperLib.Analysis.SignedDigit.Arithmetic`).
    - ``: `Papers.arxiv_2103_15702.coIAvHalfPlus`,
      `Papers.arxiv_2103_15702.coIAvHalfMinus`, `Papers.arxiv_2103_15702.qPlus`,
      `Papers.arxiv_2103_15702.qMinus`, `Papers.arxiv_2103_15702.evalSignedDigit_qPlus`,
      `Papers.arxiv_2103_15702.evalSignedDigit_qMinus`.
    - ``: `Papers.arxiv_2103_15702.tripleCases`,
      `Papers.arxiv_2103_15702.TripleCase`, `Papers.arxiv_2103_15702.cTripleCases`,
      `Papers.arxiv_2103_15702.cTripleCases_eq_caseR`,
      `Papers.arxiv_2103_15702.cTripleCases_eq_caseM`,
      `Papers.arxiv_2103_15702.cTripleCases_eq_caseL`.
    - `` (direct proof and extracted algorithms):
      `Papers.arxiv_2103_15702.sdLim_direct`, `Papers.arxiv_2103_15702.coilimStep`,
      `Papers.arxiv_2103_15702.coilim`, `Papers.arxiv_2103_15702.evalSignedDigit_coilim`,
      `Papers.arxiv_2103_15702.coilimAddStep`, `Papers.arxiv_2103_15702.coilimAdd`,
      `Papers.arxiv_2103_15702.evalSignedDigit_coilimAdd`.
  - Section ``, Subsection 3.3 (`Comparison`): prefix-lookahead congruence
    lemmas `Papers.arxiv_2103_15702.coIDoubleStream_prefix_congr`,
    `Papers.arxiv_2103_15702.qPlus_prefix_congr`,
    `Papers.arxiv_2103_15702.qMinus_prefix_congr`,
    `Papers.arxiv_2103_15702.coilim_prefix_congr`,
    `Papers.arxiv_2103_15702.coilimAdd_prefix_congr`, and the constant-zero stream test
    `Papers.arxiv_2103_15702.coilim_const_zero`.

## Formalization Notes

All mathematical statements in Section `` Subsection 3.1 hold as stated. Minor
typographical slips appear only in explanatory prose and an auxiliary Haskell snippet:
- In the proof of ``, the `e = 1` branch writes `y = (-1 + y') / 2`
  where `y = (1 + y') / 2`.
- In the third branch of the direct proof of ``, `f(M(4))` denotes `xs(M(4))`
  and `|2(ys n)|` denotes `|(ys n) / 2|` (which is bounded by `3 / 8 ≤ 1 / 2`).
- In the Haskell snippet for `cSdLimCaseR`/`cSdLimCaseM`/`cSdLimCaseL`, `m0 3` appears in place
  of `m0 4` (whereas `coilim` itself, the mathematical proof, and the `Lim` rule all use `M 4`;
  using `M 3` would fail to keep `2 * xs (M 3 + n) - 1` inside `[-1, 1]`).
-/

public section

namespace Papers.arxiv_2103_15702

open Real PaperLib.Real
open scoped Stream'

/-! ### Unit-shift and doubling closure via coinduction -/

section ShiftAndDoubleDirect

/-- Direct coinductive proof that `Real.CoI` is closed under `+ 1` on `[-1, 0]`. -/
theorem coINegToCoIPlusOne {x : ℝ} (hx : x ∈ CoI) (hx0 : x ≤ 0) : x + 1 ∈ CoI := by
  let P : Set ℝ := {z : ℝ | ∃ y ∈ CoI, y ≤ 0 ∧ y + 1 = z}
  have hxP : x + 1 ∈ P := ⟨x, hx, hx0, rfl⟩
  refine coI_coind (X := P) ?_ hxP
  intro z hz
  obtain ⟨y, hy, hy0, rfl⟩ := hz
  obtain ⟨e, y', hy', hy'1, hy_eq⟩ := coI_elim hy
  rw [mem_signedDigitOp_iff]
  cases e with
  | negOne =>
    refine ⟨.one, y', Or.inl hy', hy'1, ?_⟩
    rw [hy_eq]
    simp only [SignedDigit.toReal_negOne, SignedDigit.toReal_one]
    ring
  | zero =>
    have hy'0 : y' ≤ 0 := by
      rw [hy_eq, SignedDigit.toReal_zero, zero_add] at hy0
      linarith
    have hy'1_bounds := abs_le.mp hy'1
    have hx'1 : |y' + 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨.one, y' + 1, Or.inr ⟨y', hy', hy'0, rfl⟩, hx'1, ?_⟩
    rw [hy_eq]
    simp only [SignedDigit.toReal_zero, SignedDigit.toReal_one]
    ring
  | one =>
    have hy'1_bounds := abs_le.mp hy'1
    have hy'eq : y' = -1 := by
      rw [hy_eq, SignedDigit.toReal_one] at hy0
      linarith
    have hy_zero : y = 0 := by
      rw [hy_eq, hy'eq, SignedDigit.toReal_one]
      norm_num
    refine ⟨.one, 1, Or.inl one_mem_coI, by norm_num, ?_⟩
    rw [hy_zero]
    simp only [SignedDigit.toReal_one]
    norm_num

/-- Direct coinductive proof that `Real.CoI` is closed under `- 1` on `[0, 1]`. -/
theorem coIPosToCoIMinusOne {x : ℝ} (hx : x ∈ CoI) (hx0 : 0 ≤ x) : x - 1 ∈ CoI := by
  have hneg : -x + 1 ∈ CoI := coINegToCoIPlusOne (coI_neg hx) (neg_nonpos.mpr hx0)
  have heq : -(-x + 1) = x - 1 := by ring
  exact heq ▸ coI_neg hneg

/-- Computation rule showing `Real.coIShiftPlusOneStream (.one :: v)` equals `Real.coIOneStream`. -/
theorem coIShiftPlusOneStream_cons_one_eq (v : Stream' SignedDigit) :
    coIShiftPlusOneStream (.one :: v) = coIOneStream := by
  rw [coIShiftPlusOneStream_cons_one]
  conv_rhs => rw [← Stream'.eta coIOneStream, head_coIOneStream, tail_coIOneStream]

/-- Computation rule showing `Real.coIShiftMinusOneStream (.negOne :: v)` equals
`Real.coINegOneStream`. -/
theorem coIShiftMinusOneStream_cons_negOne_eq (v : Stream' SignedDigit) :
    coIShiftMinusOneStream (.negOne :: v) = coINegOneStream := by
  rw [coIShiftMinusOneStream_cons_negOne]
  conv_rhs => rw [← Stream'.eta coINegOneStream, head_coINegOneStream, tail_coINegOneStream]

/-- Bundled computation rules for `Real.coIShiftPlusOneStream` on `.negOne :: v`, `.zero :: v`,
and `.one :: v`. -/
theorem coIShiftPlusOneStream_rules (v : Stream' SignedDigit) :
    coIShiftPlusOneStream (.negOne :: v) = .one :: v ∧
      coIShiftPlusOneStream (.zero :: v) = .one :: coIShiftPlusOneStream v ∧
      coIShiftPlusOneStream (.one :: v) = coIOneStream :=
  ⟨coIShiftPlusOneStream_cons_negOne v, coIShiftPlusOneStream_cons_zero v,
    coIShiftPlusOneStream_cons_one_eq v⟩

/-- Bundled computation rules for `Real.coIShiftMinusOneStream` on `.negOne :: v`, `.zero :: v`,
and `.one :: v`. -/
theorem coIShiftMinusOneStream_rules (v : Stream' SignedDigit) :
    coIShiftMinusOneStream (.negOne :: v) = coINegOneStream ∧
      coIShiftMinusOneStream (.zero :: v) = .negOne :: coIShiftMinusOneStream v ∧
      coIShiftMinusOneStream (.one :: v) = .negOne :: v :=
  ⟨coIShiftMinusOneStream_cons_negOne_eq v, coIShiftMinusOneStream_cons_zero v,
    coIShiftMinusOneStream_cons_one v⟩

/-- Direct proof of doubling closure on `Real.CoI` via `Real.coI_elim`,
`coINegToCoIPlusOne`, and `coIPosToCoIMinusOne`. -/
theorem coIToCoIDouble {x : ℝ} (hx : x ∈ CoI) (habs : |x| ≤ 1 / 2) : 2 * x ∈ CoI := by
  obtain ⟨d, x', hx', _, hx_eq⟩ := coI_elim hx
  obtain ⟨hx_lo, hx_hi⟩ := abs_le.mp habs
  cases d with
  | one =>
    have hx'0 : x' ≤ 0 := by
      rw [hx_eq, SignedDigit.toReal_one] at hx_hi
      linarith
    have heq : x' + 1 = 2 * x := by
      rw [hx_eq, SignedDigit.toReal_one]
      ring
    exact heq ▸ coINegToCoIPlusOne hx' hx'0
  | zero =>
    have heq : x' = 2 * x := by
      rw [hx_eq, SignedDigit.toReal_zero]
      ring
    exact heq ▸ hx'
  | negOne =>
    have hx'0 : 0 ≤ x' := by
      rw [hx_eq, SignedDigit.toReal_negOne] at hx_lo
      linarith
    have heq : x' - 1 = 2 * x := by
      rw [hx_eq, SignedDigit.toReal_negOne]
      ring
    exact heq ▸ coIPosToCoIMinusOne hx' hx'0

end ShiftAndDoubleDirect

/-! ### Quarter-shifted halving `qPlus` and `qMinus` -/

section AvHalf

/-- Direct closure of `Real.CoI` under `x ↦ x / 2 + 1 / 4`. -/
theorem coIAvHalfPlus {x : ℝ} (hx : x ∈ CoI) : x / 2 + 1 / 4 ∈ CoI := by
  obtain ⟨d, x', hx', _, hx_eq⟩ := coI_elim hx
  cases d with
  | one =>
    have hmem : (SignedDigit.one.toReal + (SignedDigit.zero.toReal + x') / 2) / 2 ∈ CoI :=
      coI_closure_inv (coI_closure_inv hx' .zero) .one
    have heq : (SignedDigit.one.toReal + (SignedDigit.zero.toReal + x') / 2) / 2 =
        x / 2 + 1 / 4 := by
      rw [hx_eq]
      simp only [SignedDigit.toReal_one, SignedDigit.toReal_zero]
      ring
    exact heq ▸ hmem
  | zero =>
    have hmem : (SignedDigit.zero.toReal + (SignedDigit.one.toReal + x') / 2) / 2 ∈ CoI :=
      coI_closure_inv (coI_closure_inv hx' .one) .zero
    have heq : (SignedDigit.zero.toReal + (SignedDigit.one.toReal + x') / 2) / 2 =
        x / 2 + 1 / 4 := by
      rw [hx_eq]
      simp only [SignedDigit.toReal_one, SignedDigit.toReal_zero]
      ring
    exact heq ▸ hmem
  | negOne =>
    have hmem : (SignedDigit.zero.toReal + (SignedDigit.zero.toReal + x') / 2) / 2 ∈ CoI :=
      coI_closure_inv (coI_closure_inv hx' .zero) .zero
    have heq : (SignedDigit.zero.toReal + (SignedDigit.zero.toReal + x') / 2) / 2 =
        x / 2 + 1 / 4 := by
      rw [hx_eq]
      simp only [SignedDigit.toReal_negOne, SignedDigit.toReal_zero]
      ring
    exact heq ▸ hmem

/-- Direct closure of `Real.CoI` under `x ↦ x / 2 - 1 / 4`. -/
theorem coIAvHalfMinus {x : ℝ} (hx : x ∈ CoI) : x / 2 - 1 / 4 ∈ CoI := by
  obtain ⟨d, x', hx', _, hx_eq⟩ := coI_elim hx
  cases d with
  | one =>
    have hmem : (SignedDigit.zero.toReal + (SignedDigit.zero.toReal + x') / 2) / 2 ∈ CoI :=
      coI_closure_inv (coI_closure_inv hx' .zero) .zero
    have heq : (SignedDigit.zero.toReal + (SignedDigit.zero.toReal + x') / 2) / 2 =
        x / 2 - 1 / 4 := by
      rw [hx_eq]
      simp only [SignedDigit.toReal_one, SignedDigit.toReal_zero]
      ring
    exact heq ▸ hmem
  | zero =>
    have hmem : (SignedDigit.zero.toReal + (SignedDigit.negOne.toReal + x') / 2) / 2 ∈ CoI :=
      coI_closure_inv (coI_closure_inv hx' .negOne) .zero
    have heq : (SignedDigit.zero.toReal + (SignedDigit.negOne.toReal + x') / 2) / 2 =
        x / 2 - 1 / 4 := by
      rw [hx_eq]
      simp only [SignedDigit.toReal_negOne, SignedDigit.toReal_zero]
      ring
    exact heq ▸ hmem
  | negOne =>
    have hmem : (SignedDigit.negOne.toReal + (SignedDigit.zero.toReal + x') / 2) / 2 ∈ CoI :=
      coI_closure_inv (coI_closure_inv hx' .zero) .negOne
    have heq : (SignedDigit.negOne.toReal + (SignedDigit.zero.toReal + x') / 2) / 2 =
        x / 2 - 1 / 4 := by
      rw [hx_eq]
      simp only [SignedDigit.toReal_negOne, SignedDigit.toReal_zero]
      ring
    exact heq ▸ hmem

/-- Stream transformer extracted from `coIAvHalfPlus`, computing `u / 2 + 1 / 4` by
replacing the head digit with two leading digits. -/
@[expose]
def qPlus (u : Stream' SignedDigit) : Stream' SignedDigit :=
  match u.head with
  | .negOne => .zero :: .zero :: u.tail
  | .zero => .zero :: .one :: u.tail
  | .one => .one :: .zero :: u.tail

/-- Definitional expansion of `qPlus`. -/
lemma qPlus_def (u : Stream' SignedDigit) :
    qPlus u =
      match u.head with
      | .negOne => .zero :: .zero :: u.tail
      | .zero => .zero :: .one :: u.tail
      | .one => .one :: .zero :: u.tail :=
  rfl

/-- Unfolding of `qPlus` on a stream starting with `-1`. -/
@[simp]
lemma qPlus_cons_negOne (u : Stream' SignedDigit) :
    qPlus (.negOne :: u) = .zero :: .zero :: u :=
  rfl

/-- Unfolding of `qPlus` on a stream starting with `0`. -/
@[simp]
lemma qPlus_cons_zero (u : Stream' SignedDigit) :
    qPlus (.zero :: u) = .zero :: .one :: u :=
  rfl

/-- Unfolding of `qPlus` on a stream starting with `1`. -/
@[simp]
lemma qPlus_cons_one (u : Stream' SignedDigit) :
    qPlus (.one :: u) = .one :: .zero :: u :=
  rfl

/-- Correctness of `qPlus`:
`Real.evalSignedDigit (qPlus u) = Real.evalSignedDigit u / 2 + 1 / 4`. -/
@[simp]
theorem evalSignedDigit_qPlus (u : Stream' SignedDigit) :
    evalSignedDigit (qPlus u) = evalSignedDigit u / 2 + 1 / 4 := by
  have htail : evalSignedDigit u = (u.head.toReal + evalSignedDigit u.tail) / 2 :=
    evalSignedDigit_tail u
  rw [qPlus_def]
  cases hd : u.head with
  | negOne =>
    simp only [hd, SignedDigit.toReal_negOne] at htail
    simp only [evalSignedDigit_cons, SignedDigit.toReal_zero]
    linarith
  | zero =>
    simp only [hd, SignedDigit.toReal_zero] at htail
    simp only [evalSignedDigit_cons, SignedDigit.toReal_zero, SignedDigit.toReal_one]
    linarith
  | one =>
    simp only [hd, SignedDigit.toReal_one] at htail
    simp only [evalSignedDigit_cons, SignedDigit.toReal_one, SignedDigit.toReal_zero]
    linarith

/-- Stream transformer extracted from `coIAvHalfMinus`, computing `u / 2 - 1 / 4` by
replacing the head digit with two leading digits. -/
@[expose]
def qMinus (u : Stream' SignedDigit) : Stream' SignedDigit :=
  match u.head with
  | .negOne => .negOne :: .zero :: u.tail
  | .zero => .zero :: .negOne :: u.tail
  | .one => .zero :: .zero :: u.tail

/-- Definitional expansion of `qMinus`. -/
lemma qMinus_def (u : Stream' SignedDigit) :
    qMinus u =
      match u.head with
      | .negOne => .negOne :: .zero :: u.tail
      | .zero => .zero :: .negOne :: u.tail
      | .one => .zero :: .zero :: u.tail :=
  rfl

/-- Unfolding of `qMinus` on a stream starting with `-1`. -/
@[simp]
lemma qMinus_cons_negOne (u : Stream' SignedDigit) :
    qMinus (.negOne :: u) = .negOne :: .zero :: u :=
  rfl

/-- Unfolding of `qMinus` on a stream starting with `0`. -/
@[simp]
lemma qMinus_cons_zero (u : Stream' SignedDigit) :
    qMinus (.zero :: u) = .zero :: .negOne :: u :=
  rfl

/-- Unfolding of `qMinus` on a stream starting with `1`. -/
@[simp]
lemma qMinus_cons_one (u : Stream' SignedDigit) :
    qMinus (.one :: u) = .zero :: .zero :: u :=
  rfl

/-- Correctness of `qMinus`:
`Real.evalSignedDigit (qMinus u) = Real.evalSignedDigit u / 2 - 1 / 4`. -/
@[simp]
theorem evalSignedDigit_qMinus (u : Stream' SignedDigit) :
    evalSignedDigit (qMinus u) = evalSignedDigit u / 2 - 1 / 4 := by
  have htail : evalSignedDigit u = (u.head.toReal + evalSignedDigit u.tail) / 2 :=
    evalSignedDigit_tail u
  rw [qMinus_def]
  cases hd : u.head with
  | negOne =>
    simp only [hd, SignedDigit.toReal_negOne] at htail
    simp only [evalSignedDigit_cons, SignedDigit.toReal_negOne, SignedDigit.toReal_zero]
    linarith
  | zero =>
    simp only [hd, SignedDigit.toReal_zero] at htail
    simp only [evalSignedDigit_cons, SignedDigit.toReal_zero, SignedDigit.toReal_negOne]
    linarith
  | one =>
    simp only [hd, SignedDigit.toReal_one] at htail
    simp only [evalSignedDigit_cons, SignedDigit.toReal_zero]
    linarith

end AvHalf

/-! ### Three-way lookahead classification (`TripleCases`) -/

section TripleCases

/-- Three-digit lookahead classifier `cTripleCases` deciding the overlapping interval partition
`[1 / 8, 1]`, `[-1 / 4, 1 / 4]`, and `[-1, -1 / 8]` from `(u.get 0, u.get 1, u.get 2)`. -/
@[expose]
def cTripleCases (u : Stream' SignedDigit) : TripleCase :=
  match u.get 0, u.get 1, u.get 2 with
  | .one, .one, _ => .caseR
  | .one, .zero, _ => .caseR
  | .one, .negOne, .one => .caseR
  | .one, .negOne, .zero => .caseR
  | .zero, .one, .one => .caseR
  | .zero, .one, .zero => .caseR
  | .negOne, .negOne, _ => .caseL
  | .negOne, .zero, _ => .caseL
  | .negOne, .one, .negOne => .caseL
  | .negOne, .one, .zero => .caseL
  | .zero, .negOne, .negOne => .caseL
  | .zero, .negOne, .zero => .caseL
  | .zero, .zero, _ => .caseM
  | .negOne, .one, .one => .caseM
  | .one, .negOne, .negOne => .caseM
  | .zero, .one, .negOne => .caseM
  | .zero, .negOne, .one => .caseM

/-- Definitional expansion of `cTripleCases`. -/
lemma cTripleCases_def (u : Stream' SignedDigit) :
    cTripleCases u =
      match u.get 0, u.get 1, u.get 2 with
      | .one, .one, _ => .caseR
      | .one, .zero, _ => .caseR
      | .one, .negOne, .one => .caseR
      | .one, .negOne, .zero => .caseR
      | .zero, .one, .one => .caseR
      | .zero, .one, .zero => .caseR
      | .negOne, .negOne, _ => .caseL
      | .negOne, .zero, _ => .caseL
      | .negOne, .one, .negOne => .caseL
      | .negOne, .one, .zero => .caseL
      | .zero, .negOne, .negOne => .caseL
      | .zero, .negOne, .zero => .caseL
      | .zero, .zero, _ => .caseM
      | .negOne, .one, .one => .caseM
      | .one, .negOne, .negOne => .caseM
      | .zero, .one, .negOne => .caseM
      | .zero, .negOne, .one => .caseM :=
  rfl

private lemma cTripleCases_bounds (d₁ d₂ d₃ : SignedDigit) {y : ℝ} (hy : |y| ≤ 1) :
    let s := (4 * d₁.toReal + 2 * d₂.toReal + d₃.toReal + y) / 8
    match cTripleCases (d₁ :: d₂ :: d₃ :: coIZeroStream) with
    | .caseR => 1 / 8 ≤ s ∧ s ≤ 1
    | .caseM => -1 / 4 ≤ s ∧ s ≤ 1 / 4
    | .caseL => -1 ≤ s ∧ s ≤ -1 / 8 := by
  have hy_bounds := abs_le.mp hy
  rw [cTripleCases_def]
  have h0 : (d₁ :: d₂ :: d₃ :: coIZeroStream).get 0 = d₁ := rfl
  have h1 : (d₁ :: d₂ :: d₃ :: coIZeroStream).get 1 = d₂ := rfl
  have h2 : (d₁ :: d₂ :: d₃ :: coIZeroStream).get 2 = d₃ := rfl
  rw [h0, h1, h2]
  cases d₁ <;> cases d₂ <;> cases d₃ <;>
    simp only [SignedDigit.toReal_negOne, SignedDigit.toReal_zero, SignedDigit.toReal_one]
  all_goals constructor <;> linarith

/-- Three-way interval cover of `Real.CoI` by `[1 / 8, 1]`, `[-1, -1 / 8]`, and `[-1 / 4, 1 / 4]`,
proved by triple elimination of `Real.CoI` and 27-way case analysis on the first three digits. -/
theorem tripleCases {x : ℝ} (hx : x ∈ CoI) :
    (1 / 8 ≤ x ∧ x ≤ 1) ∨ (-1 ≤ x ∧ x ≤ -1 / 8) ∨ (-1 / 4 ≤ x ∧ x ≤ 1 / 4) := by
  obtain ⟨d₁, x₁, hx₁, _, hx_eq⟩ := coI_elim hx
  obtain ⟨d₂, x₂, hx₂, _, hx₁_eq⟩ := coI_elim hx₁
  obtain ⟨d₃, y', _, hy', hx₂_eq⟩ := coI_elim hx₂
  have hsum : x = (4 * d₁.toReal + 2 * d₂.toReal + d₃.toReal + y') / 8 := by
    rw [hx_eq, hx₁_eq, hx₂_eq]
    ring
  rw [hsum]
  have hb := cTripleCases_bounds d₁ d₂ d₃ hy'
  cases hc : cTripleCases (d₁ :: d₂ :: d₃ :: coIZeroStream) with
  | caseR =>
    rw [hc] at hb
    exact Or.inl hb
  | caseL =>
    rw [hc] at hb
    exact Or.inr (Or.inl hb)
  | caseM =>
    rw [hc] at hb
    exact Or.inr (Or.inr hb)

private lemma cTripleCases_prefix_congr {u v : Stream' SignedDigit}
    (h : ∀ i < 3, u.get i = v.get i) : cTripleCases u = cTripleCases v := by
  rw [cTripleCases_def, cTripleCases_def, h 0 (by decide), h 1 (by decide), h 2 (by decide)]

private lemma evalSignedDigit_eq_three_digits (u : Stream' SignedDigit) :
    evalSignedDigit u =
      (4 * (u.get 0).toReal + 2 * (u.get 1).toReal + (u.get 2).toReal +
        evalSignedDigit (u.drop 3)) / 8 := by
  rw [evalSignedDigit_eq_partialSum_add u 3]
  simp only [partialSumSignedDigit_succ, partialSumSignedDigit_zero, evalSignedDigitTerm_def]
  norm_num
  ring

private lemma cTripleCases_eq_three_digits (u : Stream' SignedDigit) :
    cTripleCases u = cTripleCases (u.get 0 :: u.get 1 :: u.get 2 :: coIZeroStream) :=
  cTripleCases_prefix_congr fun i hi ↦ by
    rcases i with _ | _ | _ | i
    · rfl
    · rfl
    · rfl
    · omega

/-- Soundness of `cTripleCases` on `TripleCase.caseR`: `Real.evalSignedDigit u ∈ [1 / 8, 1]`. -/
theorem cTripleCases_eq_caseR {u : Stream' SignedDigit} (hu : cTripleCases u = .caseR) :
    1 / 8 ≤ evalSignedDigit u ∧ evalSignedDigit u ≤ 1 := by
  have hb := cTripleCases_bounds (u.get 0) (u.get 1) (u.get 2)
    (abs_evalSignedDigit_le_one (u.drop 3))
  rw [← cTripleCases_eq_three_digits, hu] at hb
  simpa only [← evalSignedDigit_eq_three_digits u] using hb

/-- Soundness of `cTripleCases` on `TripleCase.caseM`:
`Real.evalSignedDigit u ∈ [-1 / 4, 1 / 4]`. -/
theorem cTripleCases_eq_caseM {u : Stream' SignedDigit} (hu : cTripleCases u = .caseM) :
    -1 / 4 ≤ evalSignedDigit u ∧ evalSignedDigit u ≤ 1 / 4 := by
  have hb := cTripleCases_bounds (u.get 0) (u.get 1) (u.get 2)
    (abs_evalSignedDigit_le_one (u.drop 3))
  rw [← cTripleCases_eq_three_digits, hu] at hb
  simpa only [← evalSignedDigit_eq_three_digits u] using hb

/-- Soundness of `cTripleCases` on `TripleCase.caseL`:
`Real.evalSignedDigit u ∈ [-1, -1 / 8]`. -/
theorem cTripleCases_eq_caseL {u : Stream' SignedDigit} (hu : cTripleCases u = .caseL) :
    -1 ≤ evalSignedDigit u ∧ evalSignedDigit u ≤ -1 / 8 := by
  have hb := cTripleCases_bounds (u.get 0) (u.get 1) (u.get 2)
    (abs_evalSignedDigit_le_one (u.drop 3))
  rw [← cTripleCases_eq_three_digits, hu] at hb
  simpa only [← evalSignedDigit_eq_three_digits u] using hb

end TripleCases

/-! ### Direct coinductive convergence theorem and extracted algorithms -/

section DirectLimit

private lemma abs_le_one_of_converges {x : ℝ} {xs : ℕ → ℝ} {M : ℕ+ → ℕ}
    (hxs : ∀ n, xs n ∈ CoI) (hconv : ConvergesWithModulus xs x M) : |x| ≤ 1 := by
  rw [convergesWithModulus_iff] at hconv
  have hle : ∀ p : ℕ+, |x| ≤ 1 + (2 : ℝ) ^ (-(p : ℤ)) := by
    intro p
    have hx_err := hconv p (M p) le_rfl
    have hxs_bdd : |xs (M p)| ≤ 1 := abs_le_one_of_mem_coI (hxs (M p))
    have htri : |x| ≤ |x - xs (M p)| + |xs (M p)| := by
      simpa [sub_add_cancel] using abs_add_le (x - xs (M p)) (xs (M p))
    linarith
  by_contra hnot
  have hgt : 0 < |x| - 1 := sub_pos.mpr (lt_of_not_ge hnot)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hgt (by norm_num : (1 : ℝ) / 2 < 1)
  let p : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  have hp : (p : ℕ) = n + 1 := rfl
  have hpow : (2 : ℝ) ^ (-(p : ℤ)) ≤ (1 / 2 : ℝ) ^ n := by
    rw [hp, Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_neg, zpow_natCast, ← inv_pow, ← one_div]
    have hle_pow : (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ (-1 : ℤ) ≤ (1 / 2 : ℝ) ^ n * 1 :=
      mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    linarith
  have hbound := hle p
  linarith

private lemma monotone_shift_one {M : ℕ+ → ℕ} (hM : Monotone M) :
    Monotone (fun p : ℕ+ ↦ M (p + 1)) :=
  fun _ _ hpq ↦ hM (add_le_add_left hpq 1)

private lemma convergesWithModulus_shift_affine {z : ℝ} {ys : ℕ → ℝ} {N : ℕ+ → ℕ}
    (hconv : ConvergesWithModulus ys z N) (idx : ℕ → ℕ) (hidx : ∀ n, n ≤ idx n) (c : ℝ) :
    ConvergesWithModulus (fun n ↦ 2 * ys (idx n) - c) (2 * z - c) (fun p ↦ N (p + 1)) := by
  rw [convergesWithModulus_iff] at hconv ⊢
  intro p n hn
  have h1 : N (p + 1) ≤ idx n := hn.trans (hidx n)
  have h2 := hconv (p + 1) (idx n) h1
  have hpow : (2 : ℝ) ^ (-(((p + 1 : ℕ+) : ℤ))) = (2 : ℝ) ^ (-(p : ℤ)) / 2 := by
    change (2 : ℝ) ^ (-(((p : ℕ) + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(p : ℤ)) / 2
    rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num [div_eq_mul_inv]
  have heq : 2 * z - c - (2 * ys (idx n) - c) = 2 * (z - ys (idx n)) := by ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hpow] at h2
  linarith

private lemma abs_sub_anchor_le_eighth {z : ℝ} {ys : ℕ → ℝ} {N : ℕ+ → ℕ}
    (hconv : ConvergesWithModulus ys z N) {m : ℕ} (hm : N 4 ≤ m) :
    |ys m - ys (N 4)| ≤ 1 / 8 := by
  rw [convergesWithModulus_iff] at hconv
  have hm_err : |z - ys m| ≤ 1 / 16 := by
    simpa using (hconv 4 m hm).trans_eq (by norm_num)
  have h4_err : |z - ys (N 4)| ≤ 1 / 16 := by
    simpa using (hconv 4 (N 4) le_rfl).trans_eq (by norm_num)
  have htri : |ys m - ys (N 4)| ≤ |z - ys m| + |z - ys (N 4)| := by
    rw [abs_sub_comm z (ys m)]
    exact abs_sub_le (ys m) z (ys (N 4))
  linarith

/-- Direct coinductive proof of the signed-digit convergence theorem: the limit of any
sequence in `Real.CoI` converging with a monotone modulus `M` belongs to `Real.CoI`. -/
theorem sdLim_direct {x : ℝ} {xs : ℕ → ℝ} {M : ℕ+ → ℕ} (hM : Monotone M)
    (hxs : ∀ n, xs n ∈ CoI) (hconv : ConvergesWithModulus xs x M) : x ∈ CoI := by
  let P : Set ℝ :=
    {z : ℝ | ∃ (ys : ℕ → ℝ) (N : ℕ+ → ℕ),
      Monotone N ∧ (∀ n, ys n ∈ CoI) ∧ ConvergesWithModulus ys z N}
  have hxP : x ∈ P := ⟨xs, M, hM, hxs, hconv⟩
  refine coI_coind (X := P) ?_ hxP
  intro z hz
  obtain ⟨ys, N, hN, hys, hconv_z⟩ := hz
  have hz_abs : |z| ≤ 1 := abs_le_one_of_converges hys hconv_z
  have hz_bounds := abs_le.mp hz_abs
  have hz_err4 : |z - ys (N 4)| ≤ 1 / 16 := by
    rw [convergesWithModulus_iff] at hconv_z
    simpa using (hconv_z 4 (N 4) le_rfl).trans_eq (by norm_num)
  have hz_err4_bounds := abs_le.mp hz_err4
  rw [mem_signedDigitOp_iff]
  rcases tripleCases (hys (N 4)) with ⟨hR_lo, _⟩ | ⟨_, hL_hi⟩ | ⟨hM_lo, hM_hi⟩
  · have hz'1 : |2 * z - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨.one, 2 * z - 1, Or.inr ⟨fun n ↦ 2 * ys (max (N 4) n) - 1,
      fun p ↦ N (p + 1), monotone_shift_one hN, fun n ↦ ?_,
      convergesWithModulus_shift_affine hconv_z _ (fun n ↦ le_max_right _ _) 1⟩, hz'1, ?_⟩
    · have hw_mem : ys (max (N 4) n) ∈ CoI := hys _
      have hw_bounds := abs_le.mp (abs_le_one_of_mem_coI hw_mem)
      have hw_diff := abs_le.mp (abs_sub_anchor_le_eighth hconv_z (le_max_left (N 4) n))
      have hw_nonneg : 0 ≤ ys (max (N 4) n) := by linarith
      have hq_mem : ys (max (N 4) n) / 2 - 1 / 4 ∈ CoI := coIAvHalfMinus hw_mem
      have hq_abs : |ys (max (N 4) n) / 2 - 1 / 4| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hd1_mem : 2 * (ys (max (N 4) n) / 2 - 1 / 4) ∈ CoI := coIToCoIDouble hq_mem hq_abs
      have hd1_abs : |2 * (ys (max (N 4) n) / 2 - 1 / 4)| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hd2_mem : 2 * (2 * (ys (max (N 4) n) / 2 - 1 / 4)) ∈ CoI :=
        coIToCoIDouble hd1_mem hd1_abs
      have heq : 2 * (2 * (ys (max (N 4) n) / 2 - 1 / 4)) = 2 * ys (max (N 4) n) - 1 := by ring
      dsimp only
      rw [← heq]
      exact hd2_mem
    · simp only [SignedDigit.toReal_one]
      ring
  · have hz'1 : |2 * z + 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨.negOne, 2 * z + 1, Or.inr ⟨fun n ↦ 2 * ys (max (N 4) n) + 1,
      fun p ↦ N (p + 1), monotone_shift_one hN, fun n ↦ ?_, ?_⟩, hz'1, ?_⟩
    · have hw_mem : ys (max (N 4) n) ∈ CoI := hys _
      have hw_bounds := abs_le.mp (abs_le_one_of_mem_coI hw_mem)
      have hw_diff := abs_le.mp (abs_sub_anchor_le_eighth hconv_z (le_max_left (N 4) n))
      have hw_nonpos : ys (max (N 4) n) ≤ 0 := by linarith
      have hq_mem : ys (max (N 4) n) / 2 + 1 / 4 ∈ CoI := coIAvHalfPlus hw_mem
      have hq_abs : |ys (max (N 4) n) / 2 + 1 / 4| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hd1_mem : 2 * (ys (max (N 4) n) / 2 + 1 / 4) ∈ CoI := coIToCoIDouble hq_mem hq_abs
      have hd1_abs : |2 * (ys (max (N 4) n) / 2 + 1 / 4)| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hd2_mem : 2 * (2 * (ys (max (N 4) n) / 2 + 1 / 4)) ∈ CoI :=
        coIToCoIDouble hd1_mem hd1_abs
      have heq : 2 * (2 * (ys (max (N 4) n) / 2 + 1 / 4)) = 2 * ys (max (N 4) n) + 1 := by ring
      dsimp only
      rw [← heq]
      exact hd2_mem
    · simpa [sub_neg_eq_add] using
        convergesWithModulus_shift_affine hconv_z _ (fun n ↦ le_max_right _ _) (-1)
    · simp only [SignedDigit.toReal_negOne]
      ring
  · have hz'1 : |2 * z| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    refine ⟨.zero, 2 * z, Or.inr ⟨fun n ↦ 2 * ys (max (N 4) n),
      fun p ↦ N (p + 1), monotone_shift_one hN, fun n ↦ ?_, ?_⟩, hz'1, ?_⟩
    · have hw_mem : ys (max (N 4) n) ∈ CoI := hys _
      have hw_diff := abs_le.mp (abs_sub_anchor_le_eighth hconv_z (le_max_left (N 4) n))
      have hw_abs : |ys (max (N 4) n)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      exact coIToCoIDouble hw_mem hw_abs
    · simpa only [sub_zero] using
        convergesWithModulus_shift_affine hconv_z _ (fun n ↦ le_max_right _ _) 0
    · simp only [SignedDigit.toReal_zero]
      ring

/-- Corecursive step coalgebra for the direct limit algorithm `coilim` using shifted index
`max (M 4) n`. -/
@[expose]
def coilimStep (st : (ℕ+ → ℕ) × (ℕ → Stream' SignedDigit)) :
    SignedDigit × (Stream' SignedDigit ⊕ ((ℕ+ → ℕ) × (ℕ → Stream' SignedDigit))) :=
  let (M, F) := st
  match cTripleCases (F (M 4)) with
  | .caseR =>
    (.one, .inr (fun p ↦ M (p + 1),
      fun n ↦ coIDoubleStream (coIDoubleStream (qMinus (F (max (M 4) n))))))
  | .caseM =>
    (.zero, .inr (fun p ↦ M (p + 1),
      fun n ↦ coIDoubleStream (F (max (M 4) n))))
  | .caseL =>
    (.negOne, .inr (fun p ↦ M (p + 1),
      fun n ↦ coIDoubleStream (coIDoubleStream (qPlus (F (max (M 4) n))))))

/-- Definitional expansion of `coilimStep`. -/
lemma coilimStep_def (M : ℕ+ → ℕ) (F : ℕ → Stream' SignedDigit) :
    coilimStep (M, F) =
      match cTripleCases (F (M 4)) with
      | .caseR =>
        (.one, .inr (fun p ↦ M (p + 1),
          fun n ↦ coIDoubleStream (coIDoubleStream (qMinus (F (max (M 4) n))))))
      | .caseM =>
        (.zero, .inr (fun p ↦ M (p + 1),
          fun n ↦ coIDoubleStream (F (max (M 4) n))))
      | .caseL =>
        (.negOne, .inr (fun p ↦ M (p + 1),
          fun n ↦ coIDoubleStream (coIDoubleStream (qPlus (F (max (M 4) n)))))) :=
  rfl

/-- Direct corecursive signed-digit limit algorithm using `max (M 4) n` as the shifted sequence
index. -/
@[expose]
def coilim (M : ℕ+ → ℕ) (F : ℕ → Stream' SignedDigit) : Stream' SignedDigit :=
  strCoRec (M, F) coilimStep

/-- Definitional expansion of `coilim`. -/
lemma coilim_def (M : ℕ+ → ℕ) (F : ℕ → Stream' SignedDigit) :
    coilim M F = strCoRec (M, F) coilimStep :=
  rfl

/-- Head digit of `coilim M F`. -/
@[simp]
lemma head_coilim (M : ℕ+ → ℕ) (F : ℕ → Stream' SignedDigit) :
    (coilim M F).head = (coilimStep (M, F)).1 := by
  rw [coilim_def, head_strCoRec]

/-- Tail stream of `coilim M F`. -/
@[simp]
lemma tail_coilim (M : ℕ+ → ℕ) (F : ℕ → Stream' SignedDigit) :
    (coilim M F).tail =
      match cTripleCases (F (M 4)) with
      | .caseR =>
        coilim (fun p ↦ M (p + 1))
          (fun n ↦ coIDoubleStream (coIDoubleStream (qMinus (F (max (M 4) n)))))
      | .caseM =>
        coilim (fun p ↦ M (p + 1)) (fun n ↦ coIDoubleStream (F (max (M 4) n)))
      | .caseL =>
        coilim (fun p ↦ M (p + 1))
          (fun n ↦ coIDoubleStream (coIDoubleStream (qPlus (F (max (M 4) n))))) := by
  rw [coilim_def, tail_strCoRec, coilimStep_def]
  cases cTripleCases (F (M 4)) <;> rfl

/-- One-step unfolding equation for `coilim`. -/
theorem coilim_eq (M : ℕ+ → ℕ) (F : ℕ → Stream' SignedDigit) :
    coilim M F =
      match cTripleCases (F (M 4)) with
      | .caseR =>
        .one :: coilim (fun p ↦ M (p + 1))
          (fun n ↦ coIDoubleStream (coIDoubleStream (qMinus (F (max (M 4) n)))))
      | .caseM =>
        .zero :: coilim (fun p ↦ M (p + 1)) (fun n ↦ coIDoubleStream (F (max (M 4) n)))
      | .caseL =>
        .negOne :: coilim (fun p ↦ M (p + 1))
          (fun n ↦ coIDoubleStream (coIDoubleStream (qPlus (F (max (M 4) n))))) := by
  rw [← Stream'.eta (coilim M F), head_coilim, tail_coilim, coilimStep_def]
  cases cTripleCases (F (M 4)) <;> rfl

/-- Corecursive step coalgebra for the additive-shift variant `coilimAdd` using `M 4 + n`. -/
@[expose]
def coilimAddStep (st : (ℕ+ → ℕ) × (ℕ → Stream' SignedDigit)) :
    SignedDigit × (Stream' SignedDigit ⊕ ((ℕ+ → ℕ) × (ℕ → Stream' SignedDigit))) :=
  let (M, F) := st
  match cTripleCases (F (M 4)) with
  | .caseR =>
    (.one, .inr (fun p ↦ M (p + 1),
      fun n ↦ coIDoubleStream (coIDoubleStream (qMinus (F (M 4 + n))))))
  | .caseM =>
    (.zero, .inr (fun p ↦ M (p + 1),
      fun n ↦ coIDoubleStream (F (M 4 + n))))
  | .caseL =>
    (.negOne, .inr (fun p ↦ M (p + 1),
      fun n ↦ coIDoubleStream (coIDoubleStream (qPlus (F (M 4 + n))))))

/-- Definitional expansion of `coilimAddStep`. -/
lemma coilimAddStep_def (M : ℕ+ → ℕ) (F : ℕ → Stream' SignedDigit) :
    coilimAddStep (M, F) =
      match cTripleCases (F (M 4)) with
      | .caseR =>
        (.one, .inr (fun p ↦ M (p + 1),
          fun n ↦ coIDoubleStream (coIDoubleStream (qMinus (F (M 4 + n))))))
      | .caseM =>
        (.zero, .inr (fun p ↦ M (p + 1),
          fun n ↦ coIDoubleStream (F (M 4 + n))))
      | .caseL =>
        (.negOne, .inr (fun p ↦ M (p + 1),
          fun n ↦ coIDoubleStream (coIDoubleStream (qPlus (F (M 4 + n)))))) :=
  rfl

/-- Direct corecursive signed-digit limit algorithm using `M 4 + n` as the shifted sequence
index. -/
@[expose]
def coilimAdd (M : ℕ+ → ℕ) (F : ℕ → Stream' SignedDigit) : Stream' SignedDigit :=
  strCoRec (M, F) coilimAddStep

/-- Definitional expansion of `coilimAdd`. -/
lemma coilimAdd_def (M : ℕ+ → ℕ) (F : ℕ → Stream' SignedDigit) :
    coilimAdd M F = strCoRec (M, F) coilimAddStep :=
  rfl

/-- Head digit of `coilimAdd M F`. -/
@[simp]
lemma head_coilimAdd (M : ℕ+ → ℕ) (F : ℕ → Stream' SignedDigit) :
    (coilimAdd M F).head = (coilimAddStep (M, F)).1 := by
  rw [coilimAdd_def, head_strCoRec]

/-- Tail stream of `coilimAdd M F`. -/
@[simp]
lemma tail_coilimAdd (M : ℕ+ → ℕ) (F : ℕ → Stream' SignedDigit) :
    (coilimAdd M F).tail =
      match cTripleCases (F (M 4)) with
      | .caseR =>
        coilimAdd (fun p ↦ M (p + 1))
          (fun n ↦ coIDoubleStream (coIDoubleStream (qMinus (F (M 4 + n)))))
      | .caseM =>
        coilimAdd (fun p ↦ M (p + 1)) (fun n ↦ coIDoubleStream (F (M 4 + n)))
      | .caseL =>
        coilimAdd (fun p ↦ M (p + 1))
          (fun n ↦ coIDoubleStream (coIDoubleStream (qPlus (F (M 4 + n))))) := by
  rw [coilimAdd_def, tail_strCoRec, coilimAddStep_def]
  cases cTripleCases (F (M 4)) <;> rfl

/-- One-step unfolding equation for `coilimAdd`. -/
theorem coilimAdd_eq (M : ℕ+ → ℕ) (F : ℕ → Stream' SignedDigit) :
    coilimAdd M F =
      match cTripleCases (F (M 4)) with
      | .caseR =>
        .one :: coilimAdd (fun p ↦ M (p + 1))
          (fun n ↦ coIDoubleStream (coIDoubleStream (qMinus (F (M 4 + n)))))
      | .caseM =>
        .zero :: coilimAdd (fun p ↦ M (p + 1)) (fun n ↦ coIDoubleStream (F (M 4 + n)))
      | .caseL =>
        .negOne :: coilimAdd (fun p ↦ M (p + 1))
          (fun n ↦ coIDoubleStream (coIDoubleStream (qPlus (F (M 4 + n))))) := by
  rw [← Stream'.eta (coilimAdd M F), head_coilimAdd, tail_coilimAdd, coilimAddStep_def]
  cases cTripleCases (F (M 4)) <;> rfl

private lemma evalSignedDigit_double_double_qMinus {u : Stream' SignedDigit}
    (hu : 0 ≤ evalSignedDigit u) :
    evalSignedDigit (coIDoubleStream (coIDoubleStream (qMinus u))) =
      2 * evalSignedDigit u - 1 := by
  have hu_le : evalSignedDigit u ≤ 1 := (abs_le.mp (abs_evalSignedDigit_le_one u)).2
  have hq : evalSignedDigit (qMinus u) = evalSignedDigit u / 2 - 1 / 4 :=
    evalSignedDigit_qMinus u
  have hq_abs : |evalSignedDigit (qMinus u)| ≤ 1 / 2 := by
    rw [hq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd1 : evalSignedDigit (coIDoubleStream (qMinus u)) = evalSignedDigit u - 1 / 2 := by
    rw [evalSignedDigit_coIDoubleStream hq_abs, hq]
    ring
  have hd1_abs : |evalSignedDigit (coIDoubleStream (qMinus u))| ≤ 1 / 2 := by
    rw [hd1]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [evalSignedDigit_coIDoubleStream hd1_abs, hd1]
  ring

private lemma evalSignedDigit_double_double_qPlus {u : Stream' SignedDigit}
    (hu : evalSignedDigit u ≤ 0) :
    evalSignedDigit (coIDoubleStream (coIDoubleStream (qPlus u))) =
      2 * evalSignedDigit u + 1 := by
  have hu_ge : -1 ≤ evalSignedDigit u := (abs_le.mp (abs_evalSignedDigit_le_one u)).1
  have hq : evalSignedDigit (qPlus u) = evalSignedDigit u / 2 + 1 / 4 :=
    evalSignedDigit_qPlus u
  have hq_abs : |evalSignedDigit (qPlus u)| ≤ 1 / 2 := by
    rw [hq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd1 : evalSignedDigit (coIDoubleStream (qPlus u)) = evalSignedDigit u + 1 / 2 := by
    rw [evalSignedDigit_coIDoubleStream hq_abs, hq]
    ring
  have hd1_abs : |evalSignedDigit (coIDoubleStream (qPlus u))| ≤ 1 / 2 := by
    rw [hd1]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [evalSignedDigit_coIDoubleStream hd1_abs, hd1]
  ring

private lemma evalSignedDigit_coilim_parametric
    (idx : (ℕ+ → ℕ) → ℕ → ℕ)
    (hidx_anchor : ∀ N n, N 4 ≤ idx N n)
    (hidx_mono : ∀ N n, n ≤ idx N n)
    (step : (ℕ+ → ℕ) × (ℕ → Stream' SignedDigit) →
      SignedDigit × (Stream' SignedDigit ⊕ ((ℕ+ → ℕ) × (ℕ → Stream' SignedDigit))))
    (hstep : ∀ N G, step (N, G) =
      match cTripleCases (G (N 4)) with
      | .caseR =>
        (.one, .inr (fun p ↦ N (p + 1),
          fun n ↦ coIDoubleStream (coIDoubleStream (qMinus (G (idx N n))))))
      | .caseM =>
        (.zero, .inr (fun p ↦ N (p + 1),
          fun n ↦ coIDoubleStream (G (idx N n))))
      | .caseL =>
        (.negOne, .inr (fun p ↦ N (p + 1),
          fun n ↦ coIDoubleStream (coIDoubleStream (qPlus (G (idx N n)))))))
    {M : ℕ+ → ℕ} {F : ℕ → Stream' SignedDigit} {x : ℝ}
    (hM : Monotone M)
    (hconv : ConvergesWithModulus (fun n ↦ evalSignedDigit (F n)) x M) :
    evalSignedDigit (strCoRec (M, F) step) = x := by
  let R : (ℕ+ → ℕ) × (ℕ → Stream' SignedDigit) → ℝ → Prop :=
    fun (N, G) z ↦ Monotone N ∧ ConvergesWithModulus (fun n ↦ evalSignedDigit (G n)) z N
  refine evalSignedDigit_strCoRec_of_abs_le_one R ?_ ?_ ⟨hM, hconv⟩
  · rintro ⟨N, G⟩ z ⟨_, hconv_z⟩
    exact abs_le_one_of_converges (fun n ↦ evalSignedDigit_mem_coI (G n)) hconv_z
  · rintro ⟨N, G⟩ z ⟨hN, hconv_z⟩
    rw [hstep N G]
    cases hc : cTripleCases (G (N 4)) with
    | caseR =>
      have hR_bound := cTripleCases_eq_caseR hc
      have hnext_eval : ∀ n,
          evalSignedDigit (coIDoubleStream (coIDoubleStream (qMinus (G (idx N n))))) =
            2 * evalSignedDigit (G (idx N n)) - 1 := by
        intro n
        have hdiff := abs_le.mp (abs_sub_anchor_le_eighth hconv_z (hidx_anchor N n))
        exact evalSignedDigit_double_double_qMinus (by linarith)
      refine ⟨2 * z - 1, ⟨monotone_shift_one hN, ?_⟩, ?_⟩
      · simpa [hnext_eval] using
          convergesWithModulus_shift_affine hconv_z (idx N) (hidx_mono N) 1
      · simp only [SignedDigit.toReal_one]
        ring
    | caseM =>
      have hM_bound := cTripleCases_eq_caseM hc
      have hnext_eval : ∀ n,
          evalSignedDigit (coIDoubleStream (G (idx N n))) =
            2 * evalSignedDigit (G (idx N n)) := by
        intro n
        have hdiff := abs_le.mp (abs_sub_anchor_le_eighth hconv_z (hidx_anchor N n))
        exact evalSignedDigit_coIDoubleStream (abs_le.mpr ⟨by linarith, by linarith⟩)
      refine ⟨2 * z, ⟨monotone_shift_one hN, ?_⟩, ?_⟩
      · simpa [hnext_eval] using
          convergesWithModulus_shift_affine hconv_z (idx N) (hidx_mono N) 0
      · simp only [SignedDigit.toReal_zero]
        ring
    | caseL =>
      have hL_bound := cTripleCases_eq_caseL hc
      have hnext_eval : ∀ n,
          evalSignedDigit (coIDoubleStream (coIDoubleStream (qPlus (G (idx N n))))) =
            2 * evalSignedDigit (G (idx N n)) + 1 := by
        intro n
        have hdiff := abs_le.mp (abs_sub_anchor_le_eighth hconv_z (hidx_anchor N n))
        exact evalSignedDigit_double_double_qPlus (by linarith)
      refine ⟨2 * z + 1, ⟨monotone_shift_one hN, ?_⟩, ?_⟩
      · simpa [hnext_eval, sub_neg_eq_add] using
          convergesWithModulus_shift_affine hconv_z (idx N) (hidx_mono N) (-1)
      · simp only [SignedDigit.toReal_negOne]
        ring

/-- Correctness of `coilim`: for any sequence `F` of signed-digit streams whose real
evaluations converge to `x` with monotone modulus `M`, `coilim M F` evaluates to `x`. -/
theorem evalSignedDigit_coilim {M : ℕ+ → ℕ} {F : ℕ → Stream' SignedDigit} {x : ℝ}
    (hM : Monotone M)
    (hconv : ConvergesWithModulus (fun n ↦ evalSignedDigit (F n)) x M) :
    evalSignedDigit (coilim M F) = x := by
  rw [coilim_def]
  exact evalSignedDigit_coilim_parametric
    (fun N n ↦ max (N 4) n)
    (fun N n ↦ le_max_left (N 4) n)
    (fun N n ↦ le_max_right (N 4) n)
    coilimStep coilimStep_def hM hconv

/-- Correctness of `coilimAdd`: for any sequence `F` of signed-digit streams whose real
evaluations converge to `x` with monotone modulus `M`, `coilimAdd M F` evaluates to `x`. -/
theorem evalSignedDigit_coilimAdd {M : ℕ+ → ℕ} {F : ℕ → Stream' SignedDigit} {x : ℝ}
    (hM : Monotone M)
    (hconv : ConvergesWithModulus (fun n ↦ evalSignedDigit (F n)) x M) :
    evalSignedDigit (coilimAdd M F) = x := by
  rw [coilimAdd_def]
  exact evalSignedDigit_coilim_parametric
    (fun N n ↦ N 4 + n)
    (fun N n ↦ Nat.le_add_right (N 4) n)
    (fun N n ↦ Nat.le_add_left n (N 4))
    coilimAddStep coilimAddStep_def hM hconv

end DirectLimit

/-! ### Prefix-lookahead congruence theorems -/

section Lookahead

private lemma coIShiftPlusOneStream_prefix_congr {u v : Stream' SignedDigit} {k : ℕ}
    (h : ∀ i < k, u.get i = v.get i) :
    ∀ i < k, (coIShiftPlusOneStream u).get i = (coIShiftPlusOneStream v).get i := by
  induction k generalizing u v with
  | zero =>
    intro i hi
    omega
  | succ k ih =>
    intro i hi
    have h0 : u.head = v.head := h 0 (Nat.succ_pos k)
    have htail : ∀ j < k, u.tail.get j = v.tail.get j := by
      intro j hj
      simpa only [Stream'.get_tail] using h (j + 1) (Nat.succ_lt_succ hj)
    have hcons : ∀ w : Stream' SignedDigit, w = w.head :: w.tail := fun w ↦ (Stream'.eta w).symm
    cases i with
    | zero =>
      change (coIShiftPlusOneStream u).head = (coIShiftPlusOneStream v).head
      rw [head_coIShiftPlusOneStream, head_coIShiftPlusOneStream]
    | succ i =>
      have hi' : i < k := Nat.lt_of_succ_lt_succ hi
      rw [hcons u, hcons v, h0]
      cases hv : v.head with
      | negOne =>
        rw [coIShiftPlusOneStream_cons_negOne, coIShiftPlusOneStream_cons_negOne]
        exact htail i hi'
      | zero =>
        rw [coIShiftPlusOneStream_cons_zero, coIShiftPlusOneStream_cons_zero]
        exact ih htail i hi'
      | one =>
        rw [coIShiftPlusOneStream_cons_one, coIShiftPlusOneStream_cons_one]

private lemma coIShiftMinusOneStream_prefix_congr {u v : Stream' SignedDigit} {k : ℕ}
    (h : ∀ i < k, u.get i = v.get i) :
    ∀ i < k, (coIShiftMinusOneStream u).get i = (coIShiftMinusOneStream v).get i := by
  induction k generalizing u v with
  | zero =>
    intro i hi
    omega
  | succ k ih =>
    intro i hi
    have h0 : u.head = v.head := h 0 (Nat.succ_pos k)
    have htail : ∀ j < k, u.tail.get j = v.tail.get j := by
      intro j hj
      simpa only [Stream'.get_tail] using h (j + 1) (Nat.succ_lt_succ hj)
    have hcons : ∀ w : Stream' SignedDigit, w = w.head :: w.tail := fun w ↦ (Stream'.eta w).symm
    cases i with
    | zero =>
      change (coIShiftMinusOneStream u).head = (coIShiftMinusOneStream v).head
      rw [head_coIShiftMinusOneStream, head_coIShiftMinusOneStream]
    | succ i =>
      have hi' : i < k := Nat.lt_of_succ_lt_succ hi
      rw [hcons u, hcons v, h0]
      cases hv : v.head with
      | negOne =>
        rw [coIShiftMinusOneStream_cons_negOne, coIShiftMinusOneStream_cons_negOne]
      | zero =>
        rw [coIShiftMinusOneStream_cons_zero, coIShiftMinusOneStream_cons_zero]
        exact ih htail i hi'
      | one =>
        rw [coIShiftMinusOneStream_cons_one, coIShiftMinusOneStream_cons_one]
        exact htail i hi'

/-- Prefix lookahead congruence for `Real.coIDoubleStream`: digits `< k` of `coIDoubleStream u`
depend only on digits `< k + 1` of `u`. -/
theorem coIDoubleStream_prefix_congr {u v : Stream' SignedDigit} {k : ℕ}
    (h : ∀ i < k + 1, u.get i = v.get i) :
    ∀ i < k, (coIDoubleStream u).get i = (coIDoubleStream v).get i := by
  have h0 : u.head = v.head := h 0 (Nat.succ_pos k)
  have htail : ∀ j < k, u.tail.get j = v.tail.get j := by
    intro j hj
    simpa only [Stream'.get_tail] using h (j + 1) (Nat.succ_lt_succ hj)
  rw [coIDoubleStream_def, coIDoubleStream_def, h0]
  cases v.head with
  | one => exact coIShiftPlusOneStream_prefix_congr htail
  | zero => exact htail
  | negOne => exact coIShiftMinusOneStream_prefix_congr htail

/-- Prefix lookahead congruence for `qPlus`: digits `< k` of `qPlus u` depend only on
digits `< k + 1` of `u`. -/
theorem qPlus_prefix_congr {u v : Stream' SignedDigit} {k : ℕ}
    (h : ∀ i < k + 1, u.get i = v.get i) :
    ∀ i < k, (qPlus u).get i = (qPlus v).get i := by
  intro i hi
  have h0 : u.head = v.head := h 0 (Nat.succ_pos k)
  rw [qPlus_def, qPlus_def, h0]
  cases v.head with
  | negOne =>
    rcases i with _ | _ | i
    · rfl
    · rfl
    · exact h (i + 1) (by omega)
  | zero =>
    rcases i with _ | _ | i
    · rfl
    · rfl
    · exact h (i + 1) (by omega)
  | one =>
    rcases i with _ | _ | i
    · rfl
    · rfl
    · exact h (i + 1) (by omega)

/-- Prefix lookahead congruence for `qMinus`: digits `< k` of `qMinus u` depend only on
digits `< k + 1` of `u`. -/
theorem qMinus_prefix_congr {u v : Stream' SignedDigit} {k : ℕ}
    (h : ∀ i < k + 1, u.get i = v.get i) :
    ∀ i < k, (qMinus u).get i = (qMinus v).get i := by
  intro i hi
  have h0 : u.head = v.head := h 0 (Nat.succ_pos k)
  rw [qMinus_def, qMinus_def, h0]
  cases v.head with
  | negOne =>
    rcases i with _ | _ | i
    · rfl
    · rfl
    · exact h (i + 1) (by omega)
  | zero =>
    rcases i with _ | _ | i
    · rfl
    · rfl
    · exact h (i + 1) (by omega)
  | one =>
    rcases i with _ | _ | i
    · rfl
    · rfl
    · exact h (i + 1) (by omega)

private lemma coilim_parametric_prefix_congr
    (idx : (ℕ+ → ℕ) → ℕ → ℕ)
    (hidx_anchor : ∀ M n, M 4 ≤ idx M n)
    (step : (ℕ+ → ℕ) × (ℕ → Stream' SignedDigit) →
      SignedDigit × (Stream' SignedDigit ⊕ ((ℕ+ → ℕ) × (ℕ → Stream' SignedDigit))))
    (hstep : ∀ M F, step (M, F) =
      match cTripleCases (F (M 4)) with
      | .caseR =>
        (.one, .inr (fun p ↦ M (p + 1),
          fun n ↦ coIDoubleStream (coIDoubleStream (qMinus (F (idx M n))))))
      | .caseM =>
        (.zero, .inr (fun p ↦ M (p + 1),
          fun n ↦ coIDoubleStream (F (idx M n))))
      | .caseL =>
        (.negOne, .inr (fun p ↦ M (p + 1),
          fun n ↦ coIDoubleStream (coIDoubleStream (qPlus (F (idx M n)))))))
    (M : ℕ+ → ℕ) {F G : ℕ → Stream' SignedDigit} {n : ℕ}
    (h : ∀ m, M 4 ≤ m → ∀ i < 3 * n, (F m).get i = (G m).get i) :
    ∀ k < n, (strCoRec (M, F) step).get k = (strCoRec (M, G) step).get k := by
  induction n generalizing M F G with
  | zero =>
    intro k hk
    omega
  | succ n ih =>
    intro k hk
    have htriple : cTripleCases (F (M 4)) = cTripleCases (G (M 4)) :=
      cTripleCases_prefix_congr fun i hi ↦ h (M 4) le_rfl i (by omega)
    cases k with
    | zero =>
      change (strCoRec (M, F) step).head = (strCoRec (M, G) step).head
      rw [head_strCoRec, head_strCoRec, hstep M F, hstep M G, htriple]
      cases cTripleCases (G (M 4)) <;> rfl
    | succ k =>
      have hk' : k < n := Nat.lt_of_succ_lt_succ hk
      change (strCoRec (M, F) step).tail.get k = (strCoRec (M, G) step).tail.get k
      rw [tail_strCoRec, tail_strCoRec, hstep M F, hstep M G, htriple]
      cases cTripleCases (G (M 4)) with
      | caseR =>
        refine ih (fun p ↦ M (p + 1)) (fun m _ i hi ↦ ?_) k hk'
        refine coIDoubleStream_prefix_congr (coIDoubleStream_prefix_congr
          (qMinus_prefix_congr fun j hj ↦ ?_)) i hi
        exact h (idx M m) (hidx_anchor M m) j (by omega)
      | caseM =>
        refine ih (fun p ↦ M (p + 1)) (fun m _ i hi ↦ ?_) k hk'
        refine coIDoubleStream_prefix_congr (fun j hj ↦ ?_) i hi
        exact h (idx M m) (hidx_anchor M m) j (by omega)
      | caseL =>
        refine ih (fun p ↦ M (p + 1)) (fun m _ i hi ↦ ?_) k hk'
        refine coIDoubleStream_prefix_congr (coIDoubleStream_prefix_congr
          (qPlus_prefix_congr fun j hj ↦ ?_)) i hi
        exact h (idx M m) (hidx_anchor M m) j (by omega)

/-- Prefix lookahead congruence for `coilim`: the first `n` digits of `coilim M F`
depend on at most `3 * n` digits of the streams `F m` for `m ≥ M 4`. -/
theorem coilim_prefix_congr (M : ℕ+ → ℕ) {F G : ℕ → Stream' SignedDigit} {n : ℕ}
    (h : ∀ m, M 4 ≤ m → ∀ i < 3 * n, (F m).get i = (G m).get i) :
    ∀ k < n, (coilim M F).get k = (coilim M G).get k := by
  rw [coilim_def, coilim_def]
  exact coilim_parametric_prefix_congr
    (fun N m ↦ max (N 4) m)
    (fun N m ↦ le_max_left (N 4) m)
    coilimStep coilimStep_def M h

/-- Prefix lookahead congruence for `coilimAdd`: the first `n` digits of `coilimAdd M F`
depend on at most `3 * n` digits of the streams `F m` for `m ≥ M 4`. -/
theorem coilimAdd_prefix_congr (M : ℕ+ → ℕ) {F G : ℕ → Stream' SignedDigit} {n : ℕ}
    (h : ∀ m, M 4 ≤ m → ∀ i < 3 * n, (F m).get i = (G m).get i) :
    ∀ k < n, (coilimAdd M F).get k = (coilimAdd M G).get k := by
  rw [coilimAdd_def, coilimAdd_def]
  exact coilim_parametric_prefix_congr
    (fun N m ↦ N 4 + m)
    (fun N m ↦ Nat.le_add_right (N 4) m)
    coilimAddStep coilimAddStep_def M h

end Lookahead

/-! ### Non-vacuity checks -/

section NonVacuity

/-- Non-vacuity check: `coilim` applied to the constant zero stream sequence with constant
modulus `0` produces `Real.coIZeroStream`. -/
theorem coilim_const_zero :
    coilim (fun _ ↦ 0) (fun _ ↦ coIZeroStream) = coIZeroStream := by
  have hc : cTripleCases coIZeroStream = .caseM := by decide
  ext n
  induction n with
  | zero =>
    change (coilim (fun _ ↦ 0) (fun _ ↦ coIZeroStream)).head = coIZeroStream.head
    rw [head_coilim, coilimStep_def, hc, head_coIZeroStream]
  | succ n ih =>
    change ((coilim (fun _ ↦ 0) (fun _ ↦ coIZeroStream)).tail).get n =
      (coIZeroStream.tail).get n
    have hd : coIDoubleStream coIZeroStream = coIZeroStream := by
      rw [coIDoubleStream_def, head_coIZeroStream, tail_coIZeroStream]
    rw [tail_coilim, hc, tail_coIZeroStream]
    simpa only [hd] using ih

/-- Non-vacuity check: `coilim (fun _ ↦ 0) (fun _ ↦ Real.coIZeroStream)` evaluates to `0`. -/
theorem evalSignedDigit_coilim_const_zero :
    evalSignedDigit (coilim (fun _ ↦ 0) (fun _ ↦ coIZeroStream)) = 0 := by
  rw [coilim_const_zero, evalSignedDigit_coIZeroStream]

/-- Non-vacuity check: `coilimAdd (fun _ ↦ 0) (fun _ ↦ Real.coIZeroStream)` evaluates to `0`. -/
theorem evalSignedDigit_coilimAdd_const_zero :
    evalSignedDigit (coilimAdd (fun _ ↦ 0) (fun _ ↦ coIZeroStream)) = 0 := by
  refine evalSignedDigit_coilimAdd (fun _ _ _ ↦ le_rfl) ?_
  rw [convergesWithModulus_iff]
  intro p n _
  simp only [evalSignedDigit_coIZeroStream, sub_self, abs_zero]
  exact zpow_nonneg (by norm_num) _

/-- Non-constant sequence of signed-digit streams `0^n :: coIOneStream` representing `2^{-n}`. -/
@[expose]
def halfPowStream : ℕ → Stream' SignedDigit
  | 0 => coIOneStream
  | n + 1 => .zero :: halfPowStream n

/-- Base case of `halfPowStream` at `0`. -/
@[simp]
lemma halfPowStream_zero : halfPowStream 0 = coIOneStream :=
  rfl

/-- Successor unfolding of `halfPowStream`. -/
@[simp]
lemma halfPowStream_succ (n : ℕ) : halfPowStream (n + 1) = .zero :: halfPowStream n :=
  rfl

/-- `halfPowStream n` evaluates to `2^{-n}`. -/
@[simp]
theorem evalSignedDigit_halfPowStream (n : ℕ) :
    evalSignedDigit (halfPowStream n) = (2 : ℝ) ^ (-(n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [halfPowStream_succ, evalSignedDigit_cons, ih, SignedDigit.toReal_zero, zero_add,
      Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num [div_eq_mul_inv]

/-- Non-vacuity check on a non-constant converging sequence: `coilim` computes `0` from
`halfPowStream` with identity modulus `p ↦ (p : ℕ)`. -/
theorem evalSignedDigit_coilim_halfPowStream :
    evalSignedDigit (coilim (fun p ↦ (p : ℕ)) halfPowStream) = 0 := by
  refine evalSignedDigit_coilim (fun _ _ h ↦ h) ?_
  rw [convergesWithModulus_iff]
  intro p n hn
  rw [evalSignedDigit_halfPowStream, zero_sub, abs_neg,
    abs_of_nonneg (zpow_nonneg (by norm_num) _)]
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

/-- Sequence of finite signed-digit approximations to `thirdStream`, taking the first `n`
digits of `thirdStream` and padding with `0`. -/
@[expose]
def thirdApproxStream (n : ℕ) : Stream' SignedDigit :=
  fun k ↦ if k < n then thirdStream.get k else .zero

/-- Definitional expansion of `thirdApproxStream`. -/
lemma thirdApproxStream_def (n k : ℕ) :
    (thirdApproxStream n).get k = if k < n then thirdStream.get k else .zero :=
  rfl

/-- `thirdApproxStream n` evaluates to `Real.partialSumSignedDigit thirdStream n`. -/
theorem evalSignedDigit_thirdApproxStream (n : ℕ) :
    evalSignedDigit (thirdApproxStream n) = partialSumSignedDigit thirdStream n := by
  rw [evalSignedDigit_eq_partialSum_add (thirdApproxStream n) n]
  have hdrop : (thirdApproxStream n).drop n = coIZeroStream := by
    ext k
    rw [Stream'.get_drop, coIZeroStream_def, Stream'.get_const, thirdApproxStream_def]
    split_ifs with h
    · exact absurd h (by omega)
    · rfl
  have hpart : partialSumSignedDigit (thirdApproxStream n) n =
      partialSumSignedDigit thirdStream n := by
    simp only [partialSumSignedDigit_def]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    simp only [evalSignedDigitTerm_def, thirdApproxStream_def]
    split_ifs
    rfl
  rw [hdrop, evalSignedDigit_coIZeroStream, mul_zero, add_zero, hpart]

/-- Non-vacuity check on a non-dyadic limit: `coilim` recovers `1 / 3` from the
non-constant stream sequence `thirdApproxStream`. -/
theorem evalSignedDigit_coilim_thirdApproxStream :
    evalSignedDigit (coilim (fun p ↦ (p : ℕ)) thirdApproxStream) = 1 / 3 := by
  refine evalSignedDigit_coilim (fun _ _ h ↦ h) ?_
  simpa only [evalSignedDigit_thirdApproxStream] using convergesWithModulus_thirdStream

/-- Non-vacuity check on a non-dyadic limit for `coilimAdd`: `coilimAdd` recovers
`1 / 3` from `thirdApproxStream`. -/
theorem evalSignedDigit_coilimAdd_thirdApproxStream :
    evalSignedDigit (coilimAdd (fun p ↦ (p : ℕ)) thirdApproxStream) = 1 / 3 := by
  refine evalSignedDigit_coilimAdd (fun _ _ h ↦ h) ?_
  simpa only [evalSignedDigit_thirdApproxStream] using convergesWithModulus_thirdStream

/-- Concrete first-digit check: `coilim (fun p ↦ (p : ℕ)) thirdApproxStream` emits
head digit `.one`. -/
theorem head_coilim_thirdApproxStream :
    (coilim (fun p ↦ (p : ℕ)) thirdApproxStream).head = .one := by
  have h0 : (thirdApproxStream 4).get 0 = .one := rfl
  have h1 : (thirdApproxStream 4).get 1 = .negOne := rfl
  have h2 : (thirdApproxStream 4).get 2 = .one := rfl
  have hc : cTripleCases (thirdApproxStream 4) = .caseR := by
    rw [cTripleCases_def, h0, h1, h2]
  have h4 : ((4 : ℕ+) : ℕ) = 4 := rfl
  rw [head_coilim, coilimStep_def, h4, hc]

/-- Non-vacuity check on a non-constant converging sequence for `coilimAdd`: `coilimAdd`
computes `0` from `halfPowStream` with identity modulus `p ↦ (p : ℕ)`. -/
theorem evalSignedDigit_coilimAdd_halfPowStream :
    evalSignedDigit (coilimAdd (fun p ↦ (p : ℕ)) halfPowStream) = 0 := by
  refine evalSignedDigit_coilimAdd (fun _ _ h ↦ h) ?_
  rw [convergesWithModulus_iff]
  intro p n hn
  rw [evalSignedDigit_halfPowStream, zero_sub, abs_neg,
    abs_of_nonneg (zpow_nonneg (by norm_num) _)]
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

/-- Boundary classification checks on `cTripleCases` in the overlapping region
`[1 / 8, 1 / 4]`: `0 1 0 0...` (value `1 / 4`) selects `TripleCase.caseR`, while `0 1 (-1) 0...`
(value `1 / 8`) selects `TripleCase.caseM`, and `Real.coIZeroStream` never selects
`TripleCase.caseL`. -/
theorem cTripleCases_overlap_checks :
    cTripleCases (.zero :: .one :: .zero :: coIZeroStream) = .caseR ∧
      cTripleCases (.zero :: .one :: .negOne :: coIZeroStream) = .caseM ∧
      cTripleCases coIZeroStream ≠ .caseL := by
  decide

end NonVacuity

end Papers.arxiv_2103_15702
