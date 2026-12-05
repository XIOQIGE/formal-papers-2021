module

/- Source paper attribution (adapted work):
Franziskus Wiesnet and Nils Köpp, "Limits of real numbers in the binary signed digit
representation", arXiv:2103.15702 (https://arxiv.org/abs/2103.15702),
DOI 10.46298/lmcs-18(3:24)2022, Copyright © 2021–2022 Franziskus Wiesnet and Nils Köpp,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode
https://creativecommons.org/licenses/by/4.0/legalcode). Provided as-is without warranties
(see Section 5 of CC BY 4.0). Adapted into an AI-generated Lean 4 formalization with
modifications; no endorsement by the original authors is implied. -/

public import PaperLib.Analysis.Approximation.HeronSqrt
public import Papers.arxiv_2103_15702.DirectLimit

import Mathlib.Data.Stream.Init

/-!
# Signed-Digit Square Roots via Heron's Method and Multiplication

This module formalizes the two applications of the direct coinductive convergence theorem
`Papers.arxiv_2103_15702.sdLim_direct` and extracted limit algorithm
`Papers.arxiv_2103_15702.coilim`:

1. **Square roots via Heron's method**:
   - Convergence of `Real.heronSeq x` to `√x` on `[0, 1]` with modulus `fun p ↦ (p : ℕ)`
     (`Papers.arxiv_2103_15702.heronConv`) and on `[1 / 4, 1]` with the faster bit-length modulus
     `PNat.posLog` (`Papers.arxiv_2103_15702.heronPosLogConv`).
   - Closure of `Real.CoI` under `Real.heronSeq` for `1 / 16 ≤ x`
     (`Papers.arxiv_2103_15702.heronCoI`), together with the extracted stream sequence
     `Papers.arxiv_2103_15702.cCoIHeron` and its evaluation theorem
     `Papers.arxiv_2103_15702.evalSignedDigit_cCoIHeron`.
   - Coinductive square-root closure `Papers.arxiv_2103_15702.coISqrt` on `Real.CoI ∩ [0, 1]` via
     triple elimination, `Papers.arxiv_2103_15702.heronCoI`,
     `Papers.arxiv_2103_15702.heronConv`, and `Papers.arxiv_2103_15702.sdLim_direct`, together
     with the corecursive stream square-root algorithm `Papers.arxiv_2103_15702.sqrtStream`
     (`Papers.arxiv_2103_15702.sqrtStreamStep`), its six computation rules, and soundness theorem
     `Papers.arxiv_2103_15702.evalSignedDigit_sqrtStream`.
2. **Multiplication via finite signed-digit approximations**:
   - Closure of `Real.CoI` under multiplication by finite signed-digit sums
     `Papers.arxiv_2103_15702.sdListSum` (`Papers.arxiv_2103_15702.coIMultSum`) and its
     extracted stream transformer `Papers.arxiv_2103_15702.cCoIMultSum` with
     `Papers.arxiv_2103_15702.evalSignedDigit_cCoIMultSum`.
   - Finite-prefix approximation sequence `Papers.arxiv_2103_15702.coIToConvSeq` with its
     extracted stream prefix function `Papers.arxiv_2103_15702.cCoIToConvSeq`,
     `Papers.arxiv_2103_15702.cCoIToConvSeq_eq_take`, and
     `Papers.arxiv_2103_15702.convergesWithModulus_cCoIToConvSeq`.
   - Closure of modulus convergence under left multiplication by scalars `|x| ≤ 1`
     (`Papers.arxiv_2103_15702.convergesWithModulus_mul_left`), multiplication closure
     `Papers.arxiv_2103_15702.coIMul`, and the extracted stream multiplier
     `Papers.arxiv_2103_15702.cCoIMultLim` with
     `Papers.arxiv_2103_15702.evalSignedDigit_cCoIMultLim`.
3. **Non-vacuity and sharpness checks**:
   - Concrete evaluations of `Papers.arxiv_2103_15702.sqrtStream` on `Real.coIOneStream`,
     `Real.coIZeroStream`, `.zero :: .zero :: Real.coIOneStream`, `.zero :: Real.coIOneStream`,
     and `.zero :: .one :: .negOne :: Real.coIZeroStream`.
   - Concrete evaluations of `Papers.arxiv_2103_15702.cCoIMultLim` on
     `Papers.arxiv_2103_15702.thirdStream` with `.zero :: Real.coIOneStream` (`1 / 6`) and
     `Papers.arxiv_2103_15702.thirdStream` (`1 / 9`).
   - Sharpness witnesses showing why `1 / 16 ≤ x` is needed in `Papers.arxiv_2103_15702.heronCoI`
     to respect the `1 / 4 ≤ y` guard of `Real.coI_div` (at `x = 0`,
     `heronSeq 0 3 = 1 / 8 < 1 / 4`) and why `|x| ≤ 1` is necessary in
     `Papers.arxiv_2103_15702.convergesWithModulus_mul_left` (at `x = 2`).

## Main declarations

- `Papers.arxiv_2103_15702.heronConv`, `Papers.arxiv_2103_15702.heronPosLogConv`,
  `Papers.arxiv_2103_15702.heronCoI`, `Papers.arxiv_2103_15702.cCoIHeron`,
  `Papers.arxiv_2103_15702.evalSignedDigit_cCoIHeron`.
- `Papers.arxiv_2103_15702.coISqrt`, `Papers.arxiv_2103_15702.sqrtStreamStep`,
  `Papers.arxiv_2103_15702.sqrtStream`, `Papers.arxiv_2103_15702.sqrtStream_negOne`,
  `Papers.arxiv_2103_15702.sqrtStream_zero_negOne`,
  `Papers.arxiv_2103_15702.sqrtStream_zero_zero`,
  `Papers.arxiv_2103_15702.sqrtStream_zero_one_negOne`,
  `Papers.arxiv_2103_15702.sqrtStream_one_negOne_negOne`,
  `Papers.arxiv_2103_15702.sqrtStream_else`,
  `Papers.arxiv_2103_15702.evalSignedDigit_sqrtStream`.
- `Papers.arxiv_2103_15702.coIMultSum`, `Papers.arxiv_2103_15702.cCoIMultSum`,
  `Papers.arxiv_2103_15702.evalSignedDigit_cCoIMultSum`,
  `Papers.arxiv_2103_15702.coIToConvSeq`, `Papers.arxiv_2103_15702.cCoIToConvSeq`,
  `Papers.arxiv_2103_15702.cCoIToConvSeq_eq_take`,
  `Papers.arxiv_2103_15702.convergesWithModulus_cCoIToConvSeq`,
  `Papers.arxiv_2103_15702.convergesWithModulus_mul_left`, `Papers.arxiv_2103_15702.coIMul`,
  `Papers.arxiv_2103_15702.cCoIMultLim`,
  `Papers.arxiv_2103_15702.evalSignedDigit_cCoIMultLim`.

## Source correspondence

- `limit.tex` (`arXiv:2103.15702`):
  - Section ``, Subsection 4.1 (`Heron's method`):
    - ``: `Papers.arxiv_2103_15702.heronConv`.
    - ``: `Papers.arxiv_2103_15702.heronPosLogConv`.
    - `` (`cCoIHeron`): `Papers.arxiv_2103_15702.heronCoI`,
      `Papers.arxiv_2103_15702.cCoIHeron`, `Papers.arxiv_2103_15702.evalSignedDigit_cCoIHeron`.
    - `` (`sqrt`): `Papers.arxiv_2103_15702.coISqrt`,
      `Papers.arxiv_2103_15702.sqrtStreamStep`, `Papers.arxiv_2103_15702.sqrtStream`,
      `Papers.arxiv_2103_15702.sqrtStream_negOne`,
      `Papers.arxiv_2103_15702.sqrtStream_zero_negOne`,
      `Papers.arxiv_2103_15702.sqrtStream_zero_zero`,
      `Papers.arxiv_2103_15702.sqrtStream_zero_one_negOne`,
      `Papers.arxiv_2103_15702.sqrtStream_one_negOne_negOne`,
      `Papers.arxiv_2103_15702.sqrtStream_else`,
      `Papers.arxiv_2103_15702.evalSignedDigit_sqrtStream`.
  - Section ``, Subsection 4.2 (`Multiplication`):
    - `` (`CoIMultSum` / `cCoIMultSum`):
      `Papers.arxiv_2103_15702.coIMultSum`, `Papers.arxiv_2103_15702.cCoIMultSum`,
      `Papers.arxiv_2103_15702.evalSignedDigit_cCoIMultSum`.
    - `` (`CoIToConvSeq` / `cCoIToConvSeq`):
      `Papers.arxiv_2103_15702.coIToConvSeq`, `Papers.arxiv_2103_15702.cCoIToConvSeq`,
      `Papers.arxiv_2103_15702.cCoIToConvSeq_eq_take`,
      `Papers.arxiv_2103_15702.convergesWithModulus_cCoIToConvSeq`.
    - ``: `Papers.arxiv_2103_15702.convergesWithModulus_mul_left`.
    - Multiplication theorem (`cCoIMultLim`): `Papers.arxiv_2103_15702.coIMul`,
      `Papers.arxiv_2103_15702.cCoIMultLim`,
      `Papers.arxiv_2103_15702.evalSignedDigit_cCoIMultLim`.

## Formalization Notes

All mathematical statements in Section `` hold as stated. Minor typographical
notes appear only in the explanatory prose and informal notation:
- In the proofs of `` and ``, `H(n, x)` is written
  in place of `H(x, n)`.
- In the proof of ``, `0 ≤ x` appears once for `0 ≤ y`, and `\sqrt{(e+y)/2}`
  appears once for `\sqrt{(e+y')/2}`.
- In the informal recursion for `g` after ``, `g(C s v, n + 1) = g(v, n) ⋆ s`
  reverses the prefix order of `cCoIToConvSeq` (which computes `u.take n` via `l ++ [head u1]`).
- In the proof of the multiplication theorem, `\ref{lem:limclosedmult}` is cited once where
  `\ref{lem:multdecomp}` (`CoIMultSum`) is used.
-/

public section

namespace Papers.arxiv_2103_15702

open Real PaperLib.Real PaperLib
open scoped Stream'

/-! ### Heron's method and square roots -/

section HeronAndSqrt

private lemma two_zpow_neg_le_of_le {p : ℕ+} {n : ℕ} (hp : (p : ℕ) ≤ n) :
    (2 : ℝ) ^ (-(n : ℤ)) ≤ (2 : ℝ) ^ (-(p : ℤ)) := by
  refine zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ?_
  omega

/-- On `[0, 1]`, Heron's sequence `Real.heronSeq x` converges to `√x` with identity modulus
`fun p ↦ (p : ℕ)` and bounds `√x` from above at every step. -/
theorem heronConv {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    ConvergesWithModulus (heronSeq x) √x (fun p ↦ (p : ℕ)) ∧ ∀ n, √x ≤ heronSeq x n := by
  refine ⟨?_, sqrt_le_heronSeq hx₀ hx₁⟩
  rw [convergesWithModulus_iff]
  intro p n hn
  rw [abs_sub_comm]
  exact (abs_heronSeq_sub_sqrt_le hx₀ hx₁ n).trans (two_zpow_neg_le_of_le hn)

/-- On `[1 / 4, 1]`, `PNat.posLog` is a convergence modulus for `Real.heronSeq x` to `√x`. -/
theorem heronPosLogConv {x : ℝ} (hx₀ : 1 / 4 ≤ x) (hx₁ : x ≤ 1) :
    ConvergesWithModulus (heronSeq x) √x PNat.posLog := by
  rw [convergesWithModulus_iff]
  intro p n hn
  rw [abs_sub_comm]
  exact abs_heronSeq_sub_sqrt_le_of_posLog_le hx₀ hx₁ p hn

private lemma quarter_le_heronSeq_and_abs_le {x : ℝ} (hx_lb : 1 / 16 ≤ x) (hx₁ : x ≤ 1)
    (n : ℕ) : 1 / 4 ≤ heronSeq x n ∧ |x| ≤ heronSeq x n := by
  have hx₀ : 0 ≤ x := by linarith
  have hsqrt_le : √x ≤ heronSeq x n := sqrt_le_heronSeq hx₀ hx₁ n
  have h14 : (1 / 4 : ℝ) = √(1 / 16 : ℝ) := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hquarter : 1 / 4 ≤ heronSeq x n :=
    h14 ▸ (Real.sqrt_le_sqrt hx_lb).trans hsqrt_le
  have hx_le_sqrt : x ≤ √x := by
    calc
      x = √x * √x := (Real.mul_self_sqrt hx₀).symm
      _ ≤ 1 * √x := mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr hx₁) (Real.sqrt_nonneg x)
      _ = √x := one_mul √x
  have h_abs : |x| ≤ heronSeq x n := by
    rw [abs_of_nonneg hx₀]
    exact hx_le_sqrt.trans hsqrt_le
  exact ⟨hquarter, h_abs⟩

/-- For `x ∈ Real.CoI` with `1 / 16 ≤ x`, every iterate `Real.heronSeq x n` belongs to
`Real.CoI`. -/
theorem heronCoI {x : ℝ} (hx : x ∈ CoI) (hx_lb : 1 / 16 ≤ x) (n : ℕ) : heronSeq x n ∈ CoI := by
  have hx₁ : x ≤ 1 := (abs_le.mp (abs_le_one_of_mem_coI hx)).2
  induction n with
  | zero =>
    rw [heronSeq_zero]
    exact one_mem_coI
  | succ n ih =>
    obtain ⟨hquarter, habs⟩ := quarter_le_heronSeq_and_abs_le hx_lb hx₁ n
    have hdiv : x / heronSeq x n ∈ CoI := coI_div hx ih habs hquarter
    rw [heronSeq_succ]
    exact coI_average ih hdiv

/-- Extracted stream sequence for Heron's method starting from `Real.coIOneStream`. -/
@[expose]
def cCoIHeron (u : Stream' SignedDigit) : ℕ → Stream' SignedDigit
  | 0 => coIOneStream
  | n + 1 => coIAvgStream (cCoIHeron u n) (coIDivStream u (cCoIHeron u n))

/-- Base step of `cCoIHeron` at `0`. -/
@[simp]
lemma cCoIHeron_zero (u : Stream' SignedDigit) : cCoIHeron u 0 = coIOneStream :=
  rfl

/-- Recursive step of `cCoIHeron` at `n + 1`. -/
@[simp]
lemma cCoIHeron_succ (u : Stream' SignedDigit) (n : ℕ) :
    cCoIHeron u (n + 1) = coIAvgStream (cCoIHeron u n) (coIDivStream u (cCoIHeron u n)) :=
  rfl

/-- Soundness of `cCoIHeron`: when `1 / 16 ≤ Real.evalSignedDigit u`, the `n`-th output
stream evaluates to `Real.heronSeq (Real.evalSignedDigit u) n`. -/
theorem evalSignedDigit_cCoIHeron {u : Stream' SignedDigit} (hu : 1 / 16 ≤ evalSignedDigit u)
    (n : ℕ) : evalSignedDigit (cCoIHeron u n) = heronSeq (evalSignedDigit u) n := by
  have hu₁ : evalSignedDigit u ≤ 1 := (abs_le.mp (abs_evalSignedDigit_le_one u)).2
  induction n with
  | zero =>
    rw [cCoIHeron_zero, evalSignedDigit_coIOneStream, heronSeq_zero]
  | succ n ih =>
    obtain ⟨hquarter, habs⟩ := quarter_le_heronSeq_and_abs_le hu hu₁ n
    have hquarter' : 1 / 4 ≤ evalSignedDigit (cCoIHeron u n) := ih ▸ hquarter
    have habs' : |evalSignedDigit u| ≤ evalSignedDigit (cCoIHeron u n) := ih ▸ habs
    rw [cCoIHeron_succ, evalSignedDigit_coIAvgStream, evalSignedDigit_coIDivStream habs' hquarter',
      ih, heronSeq_succ]

private lemma sqrt_div_four_eq {y z : ℝ} (hz₀ : 0 ≤ z) (hy : y = z / 4) :
    √y = (SignedDigit.zero.toReal + √z) / 2 := by
  rw [hy, show z / 4 = z / 2 ^ 2 by norm_num, Real.sqrt_div hz₀,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), SignedDigit.toReal_zero, zero_add]

private lemma coISqrt_three_digit_cases (d₁ d₂ d₃ : SignedDigit) {y' : ℝ} (hy' : y' ∈ CoI)
    (hy'1 : |y'| ≤ 1)
    (hy : (4 * d₁.toReal + 2 * d₂.toReal + d₃.toReal + y') / 8 ∈ CoI)
    (hy₀ : 0 ≤ (4 * d₁.toReal + 2 * d₂.toReal + d₃.toReal + y') / 8) :
    √((4 * d₁.toReal + 2 * d₂.toReal + d₃.toReal + y') / 8) ∈
      signedDigitOp (CoI ∪ {z : ℝ | ∃ w ∈ CoI, 0 ≤ w ∧ √w = z}) := by
  let P : Set ℝ := {z : ℝ | ∃ w ∈ CoI, 0 ≤ w ∧ √w = z}
  let y : ℝ := (4 * d₁.toReal + 2 * d₂.toReal + d₃.toReal + y') / 8
  let k : ℤ := 4 * d₁.toInt + 2 * d₂.toInt + d₃.toInt
  have hy_eq : y = ((k : ℝ) + y') / 8 := by
    dsimp [y, k]
    simp only [SignedDigit.toReal_eq_intCast]
    push_cast
    ring
  have hy'b := abs_le.mp hy'1
  have hy1 : y ≤ 1 := (abs_le.mp (abs_le_one_of_mem_coI hy)).2
  have hshift_case : ∀ (e : SignedDigit), y = ((e.toReal + y') / 2) / 4 →
      √y ∈ signedDigitOp (CoI ∪ P) := by
    intro e heq
    have hz_mem : (e.toReal + y') / 2 ∈ CoI := coI_closure_inv hy' e
    have hz₀ : 0 ≤ (e.toReal + y') / 2 := by
      have hz_div : 0 ≤ ((e.toReal + y') / 2) / 4 := heq ▸ hy₀
      linarith
    have hz₁ : (e.toReal + y') / 2 ≤ 1 := (abs_le.mp (abs_le_one_of_mem_coI hz_mem)).2
    have hsqrt_abs : |√((e.toReal + y') / 2)| ≤ 1 :=
      abs_le.mpr ⟨(Real.sqrt_nonneg _).trans' (by norm_num), Real.sqrt_le_one.mpr hz₁⟩
    rw [mem_signedDigitOp_iff]
    refine ⟨.zero, √((e.toReal + y') / 2), Or.inr ⟨(e.toReal + y') / 2, hz_mem, hz₀, rfl⟩,
      hsqrt_abs, sqrt_div_four_eq hz₀ heq⟩
  rcases (by omega : k ≤ -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k) with hk | hk | hk | hk
  · have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast hk
    have hy_le : y ≤ 0 := by
      rw [hy_eq]
      linarith
    have hy_zero : y = 0 := le_antisymm hy_le hy₀
    rw [mem_signedDigitOp_iff]
    refine ⟨.zero, 0, Or.inl zero_mem_coI, by norm_num, ?_⟩
    change √y = (SignedDigit.zero.toReal + 0) / 2
    rw [hy_zero, Real.sqrt_zero, SignedDigit.toReal_zero]
    norm_num
  · refine hshift_case .zero ?_
    rw [hy_eq, hk]
    simp only [Int.cast_zero, SignedDigit.toReal_zero]
    ring
  · refine hshift_case .one ?_
    rw [hy_eq, hk]
    simp only [Int.cast_one, SignedDigit.toReal_one]
    ring
  · have hkr : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hy8 : 1 / 8 ≤ y := by
      rw [hy_eq]
      linarith
    have hy16 : 1 / 16 ≤ y := by linarith
    have hsqrt_mem : √y ∈ CoI :=
      sdLim_direct (fun _ _ h ↦ h) (heronCoI hy hy16) (heronConv hy₀ hy1).1
    obtain ⟨d, x', hx', hx'1, hx'eq⟩ := coI_elim hsqrt_mem
    rw [mem_signedDigitOp_iff]
    exact ⟨d, x', Or.inl hx', hx'1, hx'eq⟩

/-- Closure of `Real.CoI` under nonnegative square roots, proved coinductively by triple
elimination, `heronCoI`, `heronConv`, and `sdLim_direct`. -/
theorem coISqrt {x : ℝ} (hx : x ∈ CoI) (hx₀ : 0 ≤ x) : √x ∈ CoI := by
  let P : Set ℝ := {z : ℝ | ∃ w ∈ CoI, 0 ≤ w ∧ √w = z}
  have hxP : √x ∈ P := ⟨x, hx, hx₀, rfl⟩
  refine coI_coind (X := P) ?_ hxP
  intro z hz
  obtain ⟨y, hy, hy₀, rfl⟩ := hz
  obtain ⟨d₁, y₁, hy₁, _, hy_eq⟩ := coI_elim hy
  obtain ⟨d₂, y₂, hy₂, _, hy₁_eq⟩ := coI_elim hy₁
  obtain ⟨d₃, y', hy', hy'1, hy₂_eq⟩ := coI_elim hy₂
  have hsum : y = (4 * d₁.toReal + 2 * d₂.toReal + d₃.toReal + y') / 8 := by
    rw [hy_eq, hy₁_eq, hy₂_eq]
    ring
  have hy_mem : (4 * d₁.toReal + 2 * d₂.toReal + d₃.toReal + y') / 8 ∈ CoI := hsum ▸ hy
  have hy_nonneg : 0 ≤ (4 * d₁.toReal + 2 * d₂.toReal + d₃.toReal + y') / 8 := hsum ▸ hy₀
  rw [hsum]
  exact coISqrt_three_digit_cases d₁ d₂ d₃ hy' hy'1 hy_mem hy_nonneg

/-- Corecursive step coalgebra for the extracted signed-digit square-root stream algorithm
`sqrtStream`. -/
@[expose]
def sqrtStreamStep (u : Stream' SignedDigit) :
    SignedDigit × (Stream' SignedDigit ⊕ Stream' SignedDigit) :=
  if u.get 0 = .negOne then
    (.zero, .inl coIZeroStream)
  else if u.get 0 = .zero ∧ u.get 1 = .negOne then
    (.zero, .inl coIZeroStream)
  else if u.get 0 = .zero ∧ u.get 1 = .zero then
    (.zero, .inr (u.drop 2))
  else if (u.get 0 = .zero ∧ u.get 1 = .one ∧ u.get 2 = .negOne) ∨
      (u.get 0 = .one ∧ u.get 1 = .negOne ∧ u.get 2 = .negOne) then
    (.zero, .inr (.one :: u.drop 3))
  else
    let res := coilim (fun p ↦ (p : ℕ)) (cCoIHeron u)
    (res.head, .inl res.tail)

/-- Definitional expansion of `sqrtStreamStep`. -/
lemma sqrtStreamStep_def (u : Stream' SignedDigit) :
    sqrtStreamStep u =
      if u.get 0 = .negOne then
        (.zero, .inl coIZeroStream)
      else if u.get 0 = .zero ∧ u.get 1 = .negOne then
        (.zero, .inl coIZeroStream)
      else if u.get 0 = .zero ∧ u.get 1 = .zero then
        (.zero, .inr (u.drop 2))
      else if (u.get 0 = .zero ∧ u.get 1 = .one ∧ u.get 2 = .negOne) ∨
          (u.get 0 = .one ∧ u.get 1 = .negOne ∧ u.get 2 = .negOne) then
        (.zero, .inr (.one :: u.drop 3))
      else
        let res := coilim (fun p ↦ (p : ℕ)) (cCoIHeron u)
        (res.head, .inl res.tail) :=
  rfl

/-- Extracted corecursive stream algorithm computing `√u` on nonnegative signed-digit streams. -/
@[expose]
def sqrtStream (u : Stream' SignedDigit) : Stream' SignedDigit :=
  strCoRec u sqrtStreamStep

/-- Definitional expansion of `sqrtStream`. -/
lemma sqrtStream_def (u : Stream' SignedDigit) :
    sqrtStream u = strCoRec u sqrtStreamStep :=
  rfl

private lemma zero_cons_coIZeroStream : (.zero :: coIZeroStream) = coIZeroStream := by
  conv_rhs => rw [← Stream'.eta coIZeroStream, head_coIZeroStream, tail_coIZeroStream]

/-- Rule for `sqrtStream` on streams starting with `-1`. -/
theorem sqrtStream_negOne (u : Stream' SignedDigit) :
    sqrtStream (.negOne :: u) = coIZeroStream := by
  rw [sqrtStream_def, strCoRec_eq, sqrtStreamStep_def]
  simp only [Stream'.get_zero_cons, ↓reduceIte]
  exact zero_cons_coIZeroStream

/-- Rule for `sqrtStream` on streams starting with `0, -1`. -/
theorem sqrtStream_zero_negOne (u : Stream' SignedDigit) :
    sqrtStream (.zero :: .negOne :: u) = coIZeroStream := by
  have h1 : SignedDigit.zero ≠ .negOne := by decide
  rw [sqrtStream_def, strCoRec_eq, sqrtStreamStep_def]
  simp only [Stream'.get_zero_cons, Stream'.get_succ_cons, h1, ↓reduceIte, and_self]
  exact zero_cons_coIZeroStream

/-- Rule for `sqrtStream` on streams starting with `0, 0`. -/
theorem sqrtStream_zero_zero (u : Stream' SignedDigit) :
    sqrtStream (.zero :: .zero :: u) = .zero :: sqrtStream u := by
  have h1 : SignedDigit.zero ≠ .negOne := by decide
  rw [sqrtStream_def, strCoRec_eq, sqrtStreamStep_def]
  simp only [Stream'.get_zero_cons, Stream'.get_succ_cons, h1, ↓reduceIte, and_self]
  rfl

/-- Rule for `sqrtStream` on streams starting with `0, 1, -1`. -/
theorem sqrtStream_zero_one_negOne (u : Stream' SignedDigit) :
    sqrtStream (.zero :: .one :: .negOne :: u) = .zero :: sqrtStream (.one :: u) := by
  have h1 : SignedDigit.zero ≠ .negOne := by decide
  rw [sqrtStream_def, strCoRec_eq, sqrtStreamStep_def]
  simp only [Stream'.get_zero_cons, Stream'.get_succ_cons, h1, ↓reduceIte, and_self, true_or]
  rfl

/-- Rule for `sqrtStream` on streams starting with `1, -1, -1`. -/
theorem sqrtStream_one_negOne_negOne (u : Stream' SignedDigit) :
    sqrtStream (.one :: .negOne :: .negOne :: u) = .zero :: sqrtStream (.one :: u) := by
  have h1 : SignedDigit.one ≠ .negOne := by decide
  have h3 : ¬ (SignedDigit.one = .zero ∧ SignedDigit.negOne = .zero) := by decide
  rw [sqrtStream_def, strCoRec_eq, sqrtStreamStep_def]
  simp only [Stream'.get_zero_cons, Stream'.get_succ_cons, h1, h3, ↓reduceIte, and_self]
  rfl

/-- Fallback rule for `sqrtStream` when none of the leading-digit prefix cases apply. -/
theorem sqrtStream_else {u : Stream' SignedDigit}
    (h1 : u.get 0 ≠ .negOne)
    (h2 : ¬ (u.get 0 = .zero ∧ u.get 1 = .negOne))
    (h3 : ¬ (u.get 0 = .zero ∧ u.get 1 = .zero))
    (h4 : ¬ (u.get 0 = .zero ∧ u.get 1 = .one ∧ u.get 2 = .negOne))
    (h5 : ¬ (u.get 0 = .one ∧ u.get 1 = .negOne ∧ u.get 2 = .negOne)) :
    sqrtStream u = coilim (fun p ↦ (p : ℕ)) (cCoIHeron u) := by
  have h45 : ¬ ((u.get 0 = .zero ∧ u.get 1 = .one ∧ u.get 2 = .negOne) ∨
      (u.get 0 = .one ∧ u.get 1 = .negOne ∧ u.get 2 = .negOne)) := not_or.mpr ⟨h4, h5⟩
  rw [sqrtStream_def, strCoRec_eq, sqrtStreamStep_def]
  simp only [h1, h2, h3, h45, ↓reduceIte]
  exact Stream'.eta _

private lemma evalSignedDigit_eq_two_digits (u : Stream' SignedDigit) :
    evalSignedDigit u =
      (2 * (u.get 0).toReal + (u.get 1).toReal + evalSignedDigit (u.drop 2)) / 4 := by
  rw [evalSignedDigit_eq_partialSum_add u 2]
  simp only [partialSumSignedDigit_succ, partialSumSignedDigit_zero, evalSignedDigitTerm_def]
  norm_num
  ring

private lemma evalSignedDigit_eq_three_digits_drop (u : Stream' SignedDigit) :
    evalSignedDigit u =
      (4 * (u.get 0).toReal + 2 * (u.get 1).toReal + (u.get 2).toReal +
        evalSignedDigit (u.drop 3)) / 8 := by
  rw [evalSignedDigit_eq_partialSum_add u 3]
  simp only [partialSumSignedDigit_succ, partialSumSignedDigit_zero, evalSignedDigitTerm_def]
  norm_num
  ring

private lemma eighth_le_evalSignedDigit_else {v : Stream' SignedDigit}
    (h1 : v.get 0 ≠ .negOne)
    (h2 : ¬ (v.get 0 = .zero ∧ v.get 1 = .negOne))
    (h3 : ¬ (v.get 0 = .zero ∧ v.get 1 = .zero))
    (h4 : ¬ ((v.get 0 = .zero ∧ v.get 1 = .one ∧ v.get 2 = .negOne) ∨
      (v.get 0 = .one ∧ v.get 1 = .negOne ∧ v.get 2 = .negOne))) :
    1 / 8 ≤ evalSignedDigit v := by
  have htail := abs_le.mp (abs_evalSignedDigit_le_one (v.drop 3))
  rw [evalSignedDigit_eq_three_digits_drop v]
  cases hd0 : v.get 0 <;> cases hd1 : v.get 1 <;> cases hd2 : v.get 2
  all_goals rw [hd0] at h1 h2 h3 h4
  all_goals rw [hd1] at h2 h3 h4
  all_goals rw [hd2] at h4
  all_goals first
    | exact absurd rfl h1
    | exact absurd ⟨rfl, rfl⟩ h2
    | exact absurd ⟨rfl, rfl⟩ h3
    | exact absurd (Or.inl ⟨rfl, rfl, rfl⟩) h4
    | exact absurd (Or.inr ⟨rfl, rfl, rfl⟩) h4
    | (simp only [SignedDigit.toReal_negOne, SignedDigit.toReal_zero, SignedDigit.toReal_one]
       linarith)

/-- Correctness of `sqrtStream`: for any signed-digit stream `u` with
`0 ≤ Real.evalSignedDigit u`, `sqrtStream u` evaluates to `√(Real.evalSignedDigit u)`. -/
theorem evalSignedDigit_sqrtStream {u : Stream' SignedDigit} (hu : 0 ≤ evalSignedDigit u) :
    evalSignedDigit (sqrtStream u) = √(evalSignedDigit u) := by
  let R : Stream' SignedDigit → ℝ → Prop :=
    fun v r ↦ 0 ≤ evalSignedDigit v ∧ r = √(evalSignedDigit v)
  rw [sqrtStream_def]
  refine evalSignedDigit_strCoRec_of_abs_le_one R ?_ ?_ ⟨hu, rfl⟩
  · intro v r ⟨hv₀, hr⟩
    have hv₁ : evalSignedDigit v ≤ 1 := (abs_le.mp (abs_evalSignedDigit_le_one v)).2
    rw [hr]
    exact abs_le.mpr ⟨(Real.sqrt_nonneg _).trans' (by norm_num), Real.sqrt_le_one.mpr hv₁⟩
  · intro v r ⟨hv₀, hr⟩
    rw [sqrtStreamStep_def]
    dsimp only
    split_ifs with h1 h2 h3 h4
    · have htail := abs_le.mp (abs_evalSignedDigit_le_one v.tail)
      have hv_le : evalSignedDigit v ≤ 0 := by
        rw [evalSignedDigit_tail v, show v.head = v.get 0 from rfl, h1, SignedDigit.toReal_negOne]
        linarith
      have hv_eq : evalSignedDigit v = 0 := le_antisymm hv_le hv₀
      dsimp only
      rw [hr, hv_eq, Real.sqrt_zero, SignedDigit.toReal_zero, evalSignedDigit_coIZeroStream]
      norm_num
    · have htail := abs_le.mp (abs_evalSignedDigit_le_one (v.drop 2))
      have hv_le : evalSignedDigit v ≤ 0 := by
        rw [evalSignedDigit_eq_two_digits v, h2.1, h2.2, SignedDigit.toReal_zero,
          SignedDigit.toReal_negOne]
        linarith
      have hv_eq : evalSignedDigit v = 0 := le_antisymm hv_le hv₀
      dsimp only
      rw [hr, hv_eq, Real.sqrt_zero, SignedDigit.toReal_zero, evalSignedDigit_coIZeroStream]
      norm_num
    · have hveq : evalSignedDigit v = evalSignedDigit (v.drop 2) / 4 := by
        rw [evalSignedDigit_eq_two_digits v, h3.1, h3.2, SignedDigit.toReal_zero]
        ring
      have hdrop₀ : 0 ≤ evalSignedDigit (v.drop 2) := by
        rw [hveq] at hv₀
        linarith
      refine ⟨√(evalSignedDigit (v.drop 2)), ⟨hdrop₀, rfl⟩, ?_⟩
      exact hr.trans (sqrt_div_four_eq hdrop₀ hveq)
    · have hveq : evalSignedDigit v = evalSignedDigit (.one :: v.drop 3) / 4 := by
        rw [evalSignedDigit_eq_three_digits_drop v, evalSignedDigit_cons]
        rcases h4 with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
        · rw [ha, hb, hc]
          simp only [SignedDigit.toReal_zero, SignedDigit.toReal_one, SignedDigit.toReal_negOne]
          ring
        · rw [ha, hb, hc]
          simp only [SignedDigit.toReal_one, SignedDigit.toReal_negOne]
          ring
      have hnext₀ : 0 ≤ evalSignedDigit (.one :: v.drop 3) := by
        rw [hveq] at hv₀
        linarith
      refine ⟨√(evalSignedDigit (.one :: v.drop 3)), ⟨hnext₀, rfl⟩, ?_⟩
      exact hr.trans (sqrt_div_four_eq hnext₀ hveq)
    · have hv_lb : 1 / 8 ≤ evalSignedDigit v := eighth_le_evalSignedDigit_else h1 h2 h3 h4
      have hv₁ : evalSignedDigit v ≤ 1 := (abs_le.mp (abs_evalSignedDigit_le_one v)).2
      have hconv : ConvergesWithModulus (fun n ↦ evalSignedDigit (cCoIHeron v n))
          √(evalSignedDigit v) (fun p ↦ (p : ℕ)) := by
        have hc := (heronConv hv₀ hv₁).1
        rw [convergesWithModulus_iff] at hc ⊢
        intro p n hn
        rw [evalSignedDigit_cCoIHeron (by linarith) n]
        exact hc p n hn
      have hres := evalSignedDigit_coilim (fun _ _ h ↦ h) hconv
      dsimp only
      rw [hr, ← hres]
      exact evalSignedDigit_tail _

end HeronAndSqrt

/-! ### Multiplication via finite signed-digit approximations -/

section Multiplication

/-- Closure of `Real.CoI` under multiplication by a finite signed-digit sum `sdListSum l`. -/
theorem coIMultSum {x : ℝ} (hx : x ∈ CoI) (l : List SignedDigit) :
    x * (sdListSum l : ℝ) ∈ CoI := by
  induction l with
  | nil =>
    simp only [sdListSum_nil, Rat.cast_zero, mul_zero]
    exact zero_mem_coI
  | cons d l ih =>
    have hmul : d.toReal * x ∈ CoI := coI_sdMul hx d
    have heq : x * (sdListSum (d :: l) : ℝ) = (d.toReal * x + x * (sdListSum l : ℝ)) / 2 := by
      rw [sdListSum_cons]
      push_cast
      rw [SignedDigit.toReal_eq_intCast]
      ring
    rw [heq]
    exact coI_average hmul ih

/-- Extracted stream transformer computing `u * sdListSum l`. -/
@[expose]
def cCoIMultSum (u : Stream' SignedDigit) : List SignedDigit → Stream' SignedDigit
  | .nil => coIZeroStream
  | .cons d l => coIAvgStream (coISdMulStream d u) (cCoIMultSum u l)

/-- Empty-list rule for `cCoIMultSum`. -/
@[simp]
lemma cCoIMultSum_nil (u : Stream' SignedDigit) : cCoIMultSum u [] = coIZeroStream :=
  rfl

/-- Cons rule for `cCoIMultSum`. -/
@[simp]
lemma cCoIMultSum_cons (u : Stream' SignedDigit) (d : SignedDigit) (l : List SignedDigit) :
    cCoIMultSum u (d :: l) = coIAvgStream (coISdMulStream d u) (cCoIMultSum u l) :=
  rfl

/-- Soundness of `cCoIMultSum`: `cCoIMultSum u l` evaluates to
`Real.evalSignedDigit u * sdListSum l`. -/
theorem evalSignedDigit_cCoIMultSum (u : Stream' SignedDigit) (l : List SignedDigit) :
    evalSignedDigit (cCoIMultSum u l) = evalSignedDigit u * (sdListSum l : ℝ) := by
  induction l with
  | nil =>
    rw [cCoIMultSum_nil, evalSignedDigit_coIZeroStream, sdListSum_nil, Rat.cast_zero, mul_zero]
  | cons d l ih =>
    rw [cCoIMultSum_cons, evalSignedDigit_coIAvgStream, evalSignedDigit_coISdMulStream, ih,
      sdListSum_cons]
    push_cast
    rw [SignedDigit.toReal_eq_intCast]
    ring

/-- Every `x ∈ Real.CoI` is the limit of finite signed-digit sums `sdListSum (G n)` with
identity modulus `fun p ↦ (p : ℕ)`. -/
theorem coIToConvSeq {x : ℝ} (hx : x ∈ CoI) :
    ∃ G : ℕ → List SignedDigit,
      ConvergesWithModulus (fun n ↦ (sdListSum (G n) : ℝ)) x (fun p ↦ (p : ℕ)) := by
  have hex : ∀ n : ℕ, ∃ l : List SignedDigit, ∃ y ∈ CoI,
      l.length = n ∧ x = (sdListSum l : ℝ) + y / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨[], x, hx, List.length_nil, ?_⟩
      simp only [sdListSum_nil, Rat.cast_zero, zero_add, pow_zero, div_one]
    | succ n ih =>
      obtain ⟨l', z, hz, hl', hxeq⟩ := ih
      obtain ⟨d, y, hy, _, hzeq⟩ := coI_elim hz
      refine ⟨l' ++ [d], y, hy, ?_, ?_⟩
      · rw [List.length_append, List.length_singleton, hl']
      · rw [sdListSum_append_singleton]
        push_cast
        rw [hl', hxeq, hzeq, SignedDigit.toReal_eq_intCast]
        have hpow : (2 : ℝ) ^ (-((n : ℤ) + 1)) = 1 / (2 : ℝ) ^ (n + 1) := by
          rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg, zpow_natCast, zpow_neg,
            zpow_one, pow_succ]
          ring
        rw [hpow, pow_succ]
        ring
  choose G hG using hex
  refine ⟨G, ?_⟩
  rw [convergesWithModulus_iff]
  intro p n hn
  obtain ⟨y, hy, _, hx_eq⟩ := hG n
  have hy1 : |y| ≤ 1 := abs_le_one_of_mem_coI hy
  have herr : |x - (sdListSum (G n) : ℝ)| ≤ (2 : ℝ) ^ (-(n : ℤ)) := by
    rw [hx_eq, add_sub_cancel_left, abs_div, abs_of_pos (pow_pos (by norm_num : (0 : ℝ) < 2) n)]
    have hdiv : |y| / (2 : ℝ) ^ n ≤ 1 / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right hy1 (pow_nonneg (by norm_num) n)
    have hpow : (1 : ℝ) / (2 : ℝ) ^ n = (2 : ℝ) ^ (-(n : ℤ)) := by
      rw [zpow_neg, zpow_natCast, one_div]
    exact hdiv.trans_eq hpow
  exact herr.trans (two_zpow_neg_le_of_le hn)

/-- Extracted finite-prefix sequence producing the first `n` digits of `u`. -/
@[expose]
def cCoIToConvSeq (u : Stream' SignedDigit) (n : ℕ) : List SignedDigit :=
  (Nat.rec (motive := fun _ ↦ List SignedDigit × Stream' SignedDigit)
    ([], u) (fun _ p ↦ (p.1 ++ [p.2.head], p.2.tail)) n).1

/-- Definitional expansion of `cCoIToConvSeq`. -/
lemma cCoIToConvSeq_def (u : Stream' SignedDigit) (n : ℕ) :
    cCoIToConvSeq u n =
      (Nat.rec (motive := fun _ ↦ List SignedDigit × Stream' SignedDigit)
        ([], u) (fun _ p ↦ (p.1 ++ [p.2.head], p.2.tail)) n).1 :=
  rfl

private lemma cCoIToConvSeq_pair_eq (u : Stream' SignedDigit) (n : ℕ) :
    Nat.rec (motive := fun _ ↦ List SignedDigit × Stream' SignedDigit)
      ([], u) (fun _ p ↦ (p.1 ++ [p.2.head], p.2.tail)) n = (u.take n, u.drop n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (fun p : List SignedDigit × Stream' SignedDigit ↦ (p.1 ++ [p.2.head], p.2.tail))
      (Nat.rec (motive := fun _ ↦ List SignedDigit × Stream' SignedDigit)
        ([], u) (fun _ p ↦ (p.1 ++ [p.2.head], p.2.tail)) n) =
      (u.take (n + 1), u.drop (n + 1))
    rw [ih]
    dsimp only
    rw [Stream'.take_succ', Stream'.head_drop, Stream'.tail_drop']

/-- `cCoIToConvSeq u n` computes the `n`-element prefix `u.take n`. -/
theorem cCoIToConvSeq_eq_take (u : Stream' SignedDigit) (n : ℕ) :
    cCoIToConvSeq u n = u.take n := by
  rw [cCoIToConvSeq_def, cCoIToConvSeq_pair_eq]

/-- Rational sums along `cCoIToConvSeq u` converge to `Real.evalSignedDigit u` with modulus
`fun p ↦ (p : ℕ)`. -/
theorem convergesWithModulus_cCoIToConvSeq (u : Stream' SignedDigit) :
    ConvergesWithModulus (fun n ↦ (sdListSum (cCoIToConvSeq u n) : ℝ))
      (evalSignedDigit u) (fun p ↦ (p : ℕ)) := by
  rw [convergesWithModulus_iff]
  intro p n hn
  rw [cCoIToConvSeq_eq_take, sdListSum_take, ratCast_ratPartialSumSignedDigit]
  exact (abs_evalSignedDigit_sub_partialSum_le u n).trans (two_zpow_neg_le_of_le hn)

/-- Modulus convergence is preserved under left multiplication by any scalar `x` with `|x| ≤ 1`. -/
theorem convergesWithModulus_mul_left {ys : ℕ → ℝ} {y x : ℝ} {M : ℕ+ → ℕ}
    (hconv : ConvergesWithModulus ys y M) (hx : |x| ≤ 1) :
    ConvergesWithModulus (fun n ↦ x * ys n) (x * y) M := by
  rw [convergesWithModulus_iff] at hconv ⊢
  intro p n hn
  have hy := hconv p n hn
  have heq : x * y - x * ys n = x * (y - ys n) := by ring
  rw [heq, abs_mul]
  calc
    |x| * |y - ys n| ≤ 1 * (2 : ℝ) ^ (-(p : ℤ)) :=
      mul_le_mul hx hy (abs_nonneg _) (by norm_num)
    _ = (2 : ℝ) ^ (-(p : ℤ)) := one_mul _

/-- Closure of `Real.CoI` under multiplication, proved via `coIToConvSeq`,
`coIMultSum`, `convergesWithModulus_mul_left`, and `sdLim_direct`. -/
theorem coIMul {x y : ℝ} (hx : x ∈ CoI) (hy : y ∈ CoI) : x * y ∈ CoI := by
  obtain ⟨G, hG⟩ := coIToConvSeq hy
  have hxs : ∀ n, x * (sdListSum (G n) : ℝ) ∈ CoI := fun n ↦ coIMultSum hx (G n)
  have hconv : ConvergesWithModulus (fun n ↦ x * (sdListSum (G n) : ℝ)) (x * y)
      (fun p ↦ (p : ℕ)) :=
    convergesWithModulus_mul_left hG (abs_le_one_of_mem_coI hx)
  exact sdLim_direct (fun _ _ h ↦ h) hxs hconv

/-- Extracted stream multiplication algorithm obtained by applying `coilim` to
`cCoIMultSum` along `cCoIToConvSeq`. -/
@[expose]
def cCoIMultLim (u v : Stream' SignedDigit) : Stream' SignedDigit :=
  coilim (fun p ↦ (p : ℕ)) (fun n ↦ cCoIMultSum u (cCoIToConvSeq v n))

/-- Definitional expansion of `cCoIMultLim`. -/
lemma cCoIMultLim_def (u v : Stream' SignedDigit) :
    cCoIMultLim u v = coilim (fun p ↦ (p : ℕ)) (fun n ↦ cCoIMultSum u (cCoIToConvSeq v n)) :=
  rfl

/-- Correctness of `cCoIMultLim`: for all signed-digit streams `u` and `v`,
`cCoIMultLim u v` evaluates to `Real.evalSignedDigit u * Real.evalSignedDigit v`. -/
theorem evalSignedDigit_cCoIMultLim (u v : Stream' SignedDigit) :
    evalSignedDigit (cCoIMultLim u v) = evalSignedDigit u * evalSignedDigit v := by
  rw [cCoIMultLim_def]
  refine evalSignedDigit_coilim (fun _ _ h ↦ h) ?_
  have heq : (fun n ↦ evalSignedDigit (cCoIMultSum u (cCoIToConvSeq v n))) =
      fun n ↦ evalSignedDigit u * (sdListSum (cCoIToConvSeq v n) : ℝ) := by
    ext n
    exact evalSignedDigit_cCoIMultSum u (cCoIToConvSeq v n)
  rw [heq]
  exact convergesWithModulus_mul_left (convergesWithModulus_cCoIToConvSeq v)
    (abs_evalSignedDigit_le_one u)

end Multiplication

/-! ### Non-vacuity and sharpness checks -/

section Witnesses

/-- Non-vacuity check: `sqrtStream Real.coIOneStream` evaluates to `1`. -/
theorem evalSignedDigit_sqrtStream_one : evalSignedDigit (sqrtStream coIOneStream) = 1 := by
  rw [evalSignedDigit_sqrtStream (by rw [evalSignedDigit_coIOneStream]; norm_num),
    evalSignedDigit_coIOneStream, Real.sqrt_one]

/-- Non-vacuity check: `sqrtStream Real.coIZeroStream` equals `Real.coIZeroStream`. -/
theorem sqrtStream_coIZeroStream : sqrtStream coIZeroStream = coIZeroStream := by
  have hzero : coIZeroStream = .zero :: .zero :: coIZeroStream := by
    ext n
    rcases n with _ | _ | n <;> rfl
  have hstep : sqrtStream coIZeroStream = .zero :: sqrtStream coIZeroStream := by
    conv_lhs => rw [hzero, sqrtStream_zero_zero]
  ext n
  rw [coIZeroStream_def, Stream'.get_const]
  induction n with
  | zero => exact congrArg (·.get 0) hstep
  | succ n ih => exact (congrArg (·.get (n + 1)) hstep).trans ih

/-- Non-vacuity check: `sqrtStream Real.coIZeroStream` evaluates to `0`. -/
theorem evalSignedDigit_sqrtStream_zero : evalSignedDigit (sqrtStream coIZeroStream) = 0 := by
  rw [sqrtStream_coIZeroStream, evalSignedDigit_coIZeroStream]

/-- Concrete prefix unfolding check: `sqrtStream (.zero :: .zero :: coIOneStream)` steps to
`.zero :: sqrtStream coIOneStream`. -/
theorem sqrtStream_quarter :
    sqrtStream (.zero :: .zero :: coIOneStream) = .zero :: sqrtStream coIOneStream :=
  sqrtStream_zero_zero coIOneStream

/-- Non-vacuity check: `sqrtStream (.zero :: .zero :: Real.coIOneStream)` evaluates to
`1 / 2`. -/
theorem evalSignedDigit_sqrtStream_quarter :
    evalSignedDigit (sqrtStream (.zero :: .zero :: coIOneStream)) = 1 / 2 := by
  rw [sqrtStream_quarter, evalSignedDigit_cons, evalSignedDigit_sqrtStream_one,
    SignedDigit.toReal_zero]
  norm_num

/-- Non-vacuity check on an irrational output: `sqrtStream (.zero :: Real.coIOneStream)`
evaluates to `√(1 / 2)`. -/
theorem evalSignedDigit_sqrtStream_half :
    evalSignedDigit (sqrtStream (.zero :: coIOneStream)) = √(1 / 2) := by
  have heval : evalSignedDigit (.zero :: coIOneStream) = 1 / 2 := by
    rw [evalSignedDigit_cons, evalSignedDigit_coIOneStream, SignedDigit.toReal_zero]
    norm_num
  rw [evalSignedDigit_sqrtStream (by rw [heval]; norm_num), heval]

/-- Non-vacuity check exercising the `0 1 (-1)` prefix branch of `sqrtStream`:
`sqrtStream (.zero :: .one :: .negOne :: coIZeroStream)` evaluates to `√(1 / 8)`. -/
theorem evalSignedDigit_sqrtStream_eighth :
    evalSignedDigit (sqrtStream (.zero :: .one :: .negOne :: coIZeroStream)) = √(1 / 8) := by
  have heval : evalSignedDigit (.zero :: .one :: .negOne :: coIZeroStream) = 1 / 8 := by
    simp only [evalSignedDigit_cons, evalSignedDigit_coIZeroStream, SignedDigit.toReal_zero,
      SignedDigit.toReal_one, SignedDigit.toReal_negOne]
    norm_num
  rw [evalSignedDigit_sqrtStream (by rw [heval]; norm_num), heval]

/-- Non-vacuity check: `cCoIMultLim thirdStream (.zero :: Real.coIOneStream)`
computes `(1 / 3) * (1 / 2) = 1 / 6`. -/
theorem evalSignedDigit_cCoIMultLim_third_half :
    evalSignedDigit (cCoIMultLim thirdStream (.zero :: coIOneStream)) = 1 / 6 := by
  rw [evalSignedDigit_cCoIMultLim, evalSignedDigit_thirdStream, evalSignedDigit_cons,
    evalSignedDigit_coIOneStream, SignedDigit.toReal_zero]
  norm_num

/-- Non-vacuity check on two non-dyadic inputs: `cCoIMultLim thirdStream thirdStream`
computes `(1 / 3) * (1 / 3) = 1 / 9`. -/
theorem evalSignedDigit_cCoIMultLim_third_third :
    evalSignedDigit (cCoIMultLim thirdStream thirdStream) = 1 / 9 := by
  rw [evalSignedDigit_cCoIMultLim, evalSignedDigit_thirdStream]
  norm_num

/-- Sharpness check for `heronCoI`: at `x = 0 ∈ Real.CoI`, `heronSeq 0 3 = 1 / 8 < 1 / 4`,
so the `1 / 16 ≤ x` lower bound cannot be dropped if iterates are to stay inside the `1 / 4 ≤ y`
guard required by `Real.coI_div`. -/
theorem heronSeq_zero_three_lt_quarter : (0 : ℝ) ∈ CoI ∧ heronSeq 0 3 < 1 / 4 := by
  refine ⟨zero_mem_coI, ?_⟩
  rw [heronSeq_zero_eq 3]
  norm_num

/-- Sharpness check for `convergesWithModulus_mul_left`: dropping `|x| ≤ 1` fails at `x = 2`
and `ys n = 2 ^ (-(n : ℤ))`, even though `ys` converges to `0` with modulus `fun p ↦ (p : ℕ)`. -/
theorem not_convergesWithModulus_mul_left_of_abs_gt_one :
    ConvergesWithModulus (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) 0 (fun p ↦ (p : ℕ)) ∧
      ¬ ConvergesWithModulus (fun n : ℕ ↦ (2 : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) (2 * 0)
        (fun p ↦ (p : ℕ)) := by
  refine ⟨?_, ?_⟩
  · rw [convergesWithModulus_iff]
    intro p n hn
    rw [zero_sub, abs_neg, abs_of_nonneg (zpow_nonneg (by norm_num) _)]
    exact two_zpow_neg_le_of_le hn
  · intro hc
    rw [convergesWithModulus_iff] at hc
    have h1 := hc 1 1 le_rfl
    norm_num at h1

end Witnesses

end Papers.arxiv_2103_15702
