module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihang Liu, Wilfredo O. Urbina, "On the
   Cantor set and the Cantor-Lebesgue functions", arXiv:2108.13791 (v1),
   https://arxiv.org/abs/2108.13791. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13791.TernaryCharacterization
public import TauCeti.Analysis.SpecialFunctions.CantorFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Cantor-Lebesgue Function: Continuity, Monotonicity, Nowhere Differentiability, and Singularity

This module formalizes the ternary-to-binary characterization, endpoint compatibility,
non-injectivity, surjectivity onto $[0, 1]$, quantitative modulus of continuity on `cantorSet`,
constant extension across removed middle-third open intervals, continuity and monotonicity on
$[0, 1]$, nowhere differentiability on `cantorSet`, almost-everywhere vanishing derivative, and
failure of the Fundamental Theorem of Calculus for the Cantor--Lebesgue function
`TauCeti.cantorFunction`, proved under standard Lean axioms.

## Main definitions

- `halveTernaryDigit`: maps ternary digits in `Fin 3` to binary digits in `Fin 2` via `d ↦ d / 2`.
- `wordBinarySeq`: binary digit sequence determined by a finite word `w : Fin n → Bool`, a middle
  bit, and a binary tail.
- `cantorDigitFlip`: point of `cantorSet` obtained by flipping the $m$-th ternary digit of
  `cantorTernarySeq x` between $0$ and $2$.

## Main declarations

- `cantorFunction_ofDigits_zero_two`, `cantorFunction_cantorTernarySeq`,
  `cantorFunction_triadic_endpoint_compat`: binary-halving evaluation on `{0, 2}`-ternary
  sequences and compatibility across dual ternary and binary representations at triadic endpoints.
- `cantorFunction_not_injOn_cantorSet`, `cantorFunction_surjOn_cantorSet`: failure of injectivity
  (witnessed by $F(1/3) = 1/2 = F(2/3)$) and surjectivity of `TauCeti.cantorFunction` from
  `cantorSet` onto $[0, 1]$.
- `cantorTernarySeq_eq_of_abs_sub_lt`, `abs_cantorFunction_sub_le_of_abs_sub_lt`,
  `abs_cantorFunction_sub_le_of_abs_sub_lt_even`, `cantorFunction_uniformContinuousOn_cantorSet`,
  `cantorFunction_zero_eq`, `cantorFunction_one_eq`: prefix stability and quantitative
  $3^{-m} \mapsto 2^{-m}$ modulus of uniform continuity on `cantorSet`, plus boundary values.
- `cantorFunction_removedLeftEndpoint_eq_rightEndpoint`, `cantorFunction_eq_on_removedInterval`,
  `cantorFunction_continuousOn_Icc`, `cantorFunction_monotoneOn_Icc`: equality at removed interval
  endpoints, constancy on each removed middle-third interval, and continuity and monotonicity on
  $[0, 1]$.
- `cantorDigitFlip_mem_cantorSet`, `cantorDigitFlip_ne_self`, `abs_sub_cantorDigitFlip`,
  `abs_cantorFunction_sub_cantorDigitFlip`, `cantorFunction_digitFlip_diff_quotient`,
  `cantorFunction_oddDigitFlip_diff_quotient`, `cantorFunction_diffQuotient_odd_counterexample`,
  `tendsto_cantorDigitFlip`, `cantorFunction_not_differentiableAt_of_mem_cantorSet`,
  `cantorFunction_not_differentiableWithinAt_Icc_of_mem_cantorSet`,
  `cantorFunction_not_differentiableWithinAt_cantorSet`: difference-quotient blowup and nowhere
  differentiability on `cantorSet`.
- `cantorFunction_hasDerivAt_zero_of_notMem`, `cantorFunction_ae_hasDerivAt_zero`,
  `cantorFunction_ftc_fails`: zero derivative off `cantorSet` and almost everywhere on $\mathbb{R}$,
  yielding $\int_0^1 F'(x)\,dx = 0 \neq 1 = F(1) - F(0)$.

## Source correspondence

- `CantorSet_CantorLebesgueFunction2.tex` (`arXiv:2108.13791v1`,
  Section 2, lines 220–339).

## Formalization notes

- Statement discrepancy in `arXiv:2108.13791v1` (Section 2, lines 330–334): when flipping a
  single ternary digit at position $2n + 1$ (0-indexed position $2n$), the paper writes
  $F(x) - F(x_n) = (t_{2n+1} - \tau_{2n+1}) / 2^{n+1}$ (with $2^{n+1}$ in place of $2^{2n+1}$ and
  unhalved digits in the numerator) and concludes
  $|F(x) - F(x_n)| / |x - x_n| = \frac{3}{4} \left(\frac{9}{2}\right)^n$. Since
  $|F(x) - F(x_n)| = 2^{-(2n+1)}$ and $|x - x_n| = 2 \cdot 3^{-(2n+1)}$, the exact difference
  quotient is $\frac{3}{4} \left(\frac{9}{4}\right)^n$
  (`cantorFunction_oddDigitFlip_diff_quotient`), which diverges to $\infty$ as $n \to \infty$ as
  claimed; `cantorFunction_diffQuotient_odd_counterexample` records the discrepancy at $x = 0$ and
  $n = 1$ ($27 / 16 \neq 27 / 8$).
-/

@[expose] public section

open Filter Metric Real Set
open scoped Topology

namespace Papers.arxiv_2108_13791

/-! ### Binary-Halving Formula and Representation Compatibility -/

section BinaryHalvingFormula

/-- Map a ternary digit $d \in \mathrm{Fin}\ 3$ to its halved binary digit
$d / 2 \in \mathrm{Fin}\ 2$. -/
def halveTernaryDigit (d : Fin 3) : Fin 2 := ⟨d.1 / 2, by omega⟩

/-- Definitional unfolding of `halveTernaryDigit`. -/
theorem halveTernaryDigit_def (d : Fin 3) :
    halveTernaryDigit d = ⟨d.1 / 2, by omega⟩ := rfl

@[simp]
theorem halveTernaryDigit_zero : halveTernaryDigit 0 = 0 := rfl

@[simp]
theorem halveTernaryDigit_one : halveTernaryDigit 1 = 0 := rfl

@[simp]
theorem halveTernaryDigit_two : halveTernaryDigit 2 = 1 := rfl

/-- On any `{0, 2}`-ternary digit sequence $\varepsilon$, `TauCeti.cantorFunction` evaluates the
binary expansion obtained by halving every ternary digit. -/
theorem cantorFunction_ofDigits_zero_two {ε : ℕ → Fin 3} (h02 : ∀ k, ε k = 0 ∨ ε k = 2) :
    TauCeti.cantorFunction (Real.ofDigits ε) =
      Real.ofDigits (fun k ↦ halveTernaryDigit (ε k)) := by
  let s : ℕ → Bool := fun k ↦ decide (ε k = 2)
  have hε : ε = fun k ↦ cond (s k) (2 : Fin 3) 0 := by
    funext k
    rcases h02 k with hk | hk <;> simp [s, hk]
  have hη : (fun k ↦ halveTernaryDigit (ε k)) = fun k ↦ cond (s k) (1 : Fin 2) 0 := by
    funext k
    rcases h02 k with hk | hk <;> simp [s, hk]
  have hter : Real.ofDigits ε = (cantorSetEquivNatToBool.symm s : ℝ) := by
    rw [hε]
    rfl
  rw [hter, hη, TauCeti.cantorFunction_cantorSetEquivNatToBool_symm]

/-- For every $x \in \mathrm{cantorSet}$, `TauCeti.cantorFunction x` is the base-$2$ value of the
halved canonical `{0, 2}`-ternary digit sequence `cantorTernarySeq x`. -/
theorem cantorFunction_cantorTernarySeq {x : ℝ} (hx : x ∈ cantorSet) :
    TauCeti.cantorFunction x =
      Real.ofDigits (fun k ↦ halveTernaryDigit (cantorTernarySeq x k)) := by
  nth_rw 1 [← ofDigits_cantorTernarySeq hx]
  exact cantorFunction_ofDigits_zero_two (cantorTernarySeq_zero_or_two x)

/-- Binary sequence matching a finite word $w : \mathrm{Fin}\ n \to \mathrm{Bool}$ on indices
$< n$ (with $0$ for `false` and $1$ for `true`), digit $d$ at index $n$, and tail sequence
`tail` from index $n + 1$ onwards. -/
def wordBinarySeq {n : ℕ} (w : Fin n → Bool) (d : Fin 2) (tail : ℕ → Fin 2) : ℕ → Fin 2 :=
  fun k ↦ if h : k < n then cond (w ⟨k, h⟩) 1 0 else if k = n then d else tail (k - (n + 1))

/-- Definitional unfolding of `wordBinarySeq`. -/
theorem wordBinarySeq_def {n : ℕ} (w : Fin n → Bool) (d : Fin 2) (tail : ℕ → Fin 2) :
    wordBinarySeq w d tail = fun k ↦
      if h : k < n then cond (w ⟨k, h⟩) 1 0 else if k = n then d else tail (k - (n + 1)) :=
  rfl

@[simp, grind =]
theorem wordBinarySeq_lt {n : ℕ} (w : Fin n → Bool) (d : Fin 2) (tail : ℕ → Fin 2)
    {k : ℕ} (hk : k < n) :
    wordBinarySeq w d tail k = cond (w ⟨k, hk⟩) 1 0 := by
  simp [wordBinarySeq_def, hk]

@[simp, grind =]
theorem wordBinarySeq_eq {n : ℕ} (w : Fin n → Bool) (d : Fin 2) (tail : ℕ → Fin 2) :
    wordBinarySeq w d tail n = d := by
  simp [wordBinarySeq_def]

@[simp, grind =]
theorem wordBinarySeq_gt {n : ℕ} (w : Fin n → Bool) (d : Fin 2) (tail : ℕ → Fin 2) (j : ℕ) :
    wordBinarySeq w d tail (j + (n + 1)) = tail j := by
  have h1 : ¬ (j + (n + 1) < n) := by omega
  have h2 : j + (n + 1) ≠ n := by omega
  simp [wordBinarySeq_def, h1, h2]

private lemma sum_ofDigitsTerm_wordBinarySeq {n : ℕ} (w : Fin n → Bool) (d : Fin 2)
    (tail : ℕ → Fin 2) :
    ∑ k ∈ Finset.range n, Real.ofDigitsTerm (wordBinarySeq w d tail) k =
      ∑ i : Fin n, (if w i then (1 : ℝ) else 0) / (2 : ℝ) ^ (i.1 + 1) := by
  rw [Finset.sum_fin_eq_sum_range]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  simp only [Real.ofDigitsTerm, wordBinarySeq_lt w d tail hk_lt, hk_lt, ↓reduceDIte,
    Nat.cast_ofNat, div_eq_mul_inv]
  cases w ⟨k, hk_lt⟩ <;> simp

/-- Positional value of `wordBinarySeq w d tail` in base $2$. -/
theorem ofDigits_wordBinarySeq {n : ℕ} (w : Fin n → Bool) (d : Fin 2) (tail : ℕ → Fin 2) :
    Real.ofDigits (wordBinarySeq w d tail) =
      (∑ i : Fin n, (if w i then (1 : ℝ) else 0) / (2 : ℝ) ^ (i.1 + 1)) +
        (d : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹ + ((2 : ℝ) ^ (n + 1))⁻¹ * Real.ofDigits tail := by
  rw [Real.ofDigits_eq_sum_add_ofDigits (wordBinarySeq w d tail) (n + 1),
    Finset.sum_range_succ, sum_ofDigitsTerm_wordBinarySeq]
  have hn : Real.ofDigitsTerm (wordBinarySeq w d tail) n =
      (d : ℝ) * ((2 : ℝ) ^ (n + 1))⁻¹ := by
    simp [Real.ofDigitsTerm]
  have htail : (fun j : ℕ ↦ wordBinarySeq w d tail (j + (n + 1))) = tail :=
    funext fun j ↦ wordBinarySeq_gt w d tail j
  rw [hn, htail]
  simp only [Nat.cast_ofNat]

/-- Equality of the two binary expansions `...0111...` and `...1000...` at dyadic endpoints. -/
theorem ofDigits_wordBinarySeq_zero_one_eq_one_zero {n : ℕ} (w : Fin n → Bool) :
    Real.ofDigits (wordBinarySeq w 0 (fun _ ↦ 1)) =
      Real.ofDigits (wordBinarySeq w 1 (fun _ ↦ 0)) := by
  have hlast : Real.ofDigits (fun _ : ℕ ↦ (1 : Fin 2)) = 1 := Real.ofDigits_const_last_eq_one 1
  rw [ofDigits_wordBinarySeq, hlast, mul_one, ofDigits_wordBinarySeq,
    Real.ofDigits_const_zero, mul_zero, add_zero]
  simp

private lemma halveTernaryDigit_comp_wordTernarySeq {n : ℕ} (w : Fin n → Bool)
    (d : Fin 3) (tail : ℕ → Fin 3) :
    (fun k ↦ halveTernaryDigit (wordTernarySeq w d tail k)) =
      wordBinarySeq w (halveTernaryDigit d) (fun j ↦ halveTernaryDigit (tail j)) := by
  funext k
  rcases lt_trichotomy k n with hk | rfl | hk
  · rw [wordTernarySeq_lt w d tail hk, wordBinarySeq_lt w _ _ hk]
    cases w ⟨k, hk⟩ <;> simp
  · rw [wordTernarySeq_eq, wordBinarySeq_eq]
  · have hk' : k = (k - (n + 1)) + (n + 1) := by omega
    rw [hk', wordTernarySeq_gt, wordBinarySeq_gt]

/-- Compatibility of `TauCeti.cantorFunction` across the two ternary expansions
`...1000...` and `...0222...` of a triadic endpoint $a_w$. -/
theorem cantorFunction_triadic_endpoint_compat {n : ℕ} (w : Fin n → Bool) :
    TauCeti.cantorFunction (Real.ofDigits (wordTernarySeq w 1 (fun _ ↦ 0))) =
      TauCeti.cantorFunction (Real.ofDigits (wordTernarySeq w 0 (fun _ ↦ 2))) := by
  rw [ofDigits_wordTernarySeq_one_zero w, ofDigits_wordTernarySeq_zero_two w]

end BinaryHalvingFormula

/-! ### Endpoint Values, Non-Injectivity, Surjectivity, and Modulus of Continuity -/

section ContinuityAndMappingProperties

/-- Explicit dyadic evaluation of `TauCeti.cantorFunction` at a removed left endpoint $a_w$. -/
theorem cantorFunction_removedLeftEndpoint_eq {n : ℕ} (w : Fin n → Bool) :
    TauCeti.cantorFunction (removedLeftEndpoint w) =
      (∑ i : Fin n, (if w i then (1 : ℝ) else 0) / (2 : ℝ) ^ (i.1 + 1)) +
        ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have h02 : ∀ k, wordTernarySeq w 0 (fun _ ↦ 2) k = 0 ∨
      wordTernarySeq w 0 (fun _ ↦ 2) k = 2 := by
    intro k
    rcases lt_trichotomy k n with hk | rfl | hk
    · rw [wordTernarySeq_lt w 0 _ hk]
      cases w ⟨k, hk⟩ <;> simp
    · simp
    · have hk' : k = (k - (n + 1)) + (n + 1) := by omega
      rw [hk', wordTernarySeq_gt]
      exact Or.inr rfl
  rw [← ofDigits_wordTernarySeq_zero_two w, cantorFunction_ofDigits_zero_two h02,
    halveTernaryDigit_comp_wordTernarySeq]
  simp only [halveTernaryDigit_zero, halveTernaryDigit_two]
  have hlast : Real.ofDigits (fun _ : ℕ ↦ (1 : Fin 2)) = 1 := Real.ofDigits_const_last_eq_one 1
  rw [ofDigits_wordBinarySeq, hlast, mul_one]
  simp

/-- Explicit dyadic evaluation of `TauCeti.cantorFunction` at a removed right endpoint $b_w$. -/
theorem cantorFunction_removedRightEndpoint_eq {n : ℕ} (w : Fin n → Bool) :
    TauCeti.cantorFunction (removedRightEndpoint w) =
      (∑ i : Fin n, (if w i then (1 : ℝ) else 0) / (2 : ℝ) ^ (i.1 + 1)) +
        ((2 : ℝ) ^ (n + 1))⁻¹ := by
  have h02 : ∀ k, wordTernarySeq w 2 (fun _ ↦ 0) k = 0 ∨
      wordTernarySeq w 2 (fun _ ↦ 0) k = 2 := by
    intro k
    rcases lt_trichotomy k n with hk | rfl | hk
    · rw [wordTernarySeq_lt w 2 _ hk]
      cases w ⟨k, hk⟩ <;> simp
    · simp
    · have hk' : k = (k - (n + 1)) + (n + 1) := by omega
      rw [hk', wordTernarySeq_gt]
      exact Or.inl rfl
  rw [← ofDigits_wordTernarySeq_two_zero w, cantorFunction_ofDigits_zero_two h02,
    halveTernaryDigit_comp_wordTernarySeq]
  simp only [halveTernaryDigit_two, halveTernaryDigit_zero]
  rw [ofDigits_wordBinarySeq, Real.ofDigits_const_zero, mul_zero, add_zero]
  simp

/-- Evaluation of `TauCeti.cantorFunction` at a triadic endpoint $a_w$ via both binary
representations `...0111...` and `...1000...`. -/
theorem cantorFunction_triadic_endpoint_eq_binary {n : ℕ} (w : Fin n → Bool) :
    TauCeti.cantorFunction (Real.ofDigits (wordTernarySeq w 1 (fun _ ↦ 0))) =
        Real.ofDigits (wordBinarySeq w 0 (fun _ ↦ 1)) ∧
      TauCeti.cantorFunction (Real.ofDigits (wordTernarySeq w 0 (fun _ ↦ 2))) =
        Real.ofDigits (wordBinarySeq w 1 (fun _ ↦ 0)) := by
  rw [ofDigits_wordTernarySeq_one_zero w, ofDigits_wordTernarySeq_zero_two w,
    cantorFunction_removedLeftEndpoint_eq w, ← ofDigits_wordBinarySeq_zero_one_eq_one_zero w]
  have hlast : Real.ofDigits (fun _ : ℕ ↦ (1 : Fin 2)) = 1 := Real.ofDigits_const_last_eq_one 1
  rw [ofDigits_wordBinarySeq, hlast, mul_one]
  simp

private lemma removedLeftEndpoint_elim0 :
    removedLeftEndpoint (Fin.elim0 : Fin 0 → Bool) = 1 / 3 := by
  rw [removedLeftEndpoint_def, MeasureTheory.cantorWordVal_zero]
  norm_num

private lemma removedRightEndpoint_elim0 :
    removedRightEndpoint (Fin.elim0 : Fin 0 → Bool) = 2 / 3 := by
  rw [removedRightEndpoint_def, MeasureTheory.cantorWordVal_zero]
  norm_num

/-- $1 / 3 \in \mathrm{cantorSet}$. -/
theorem one_third_mem_cantorSet : (1 / 3 : ℝ) ∈ cantorSet :=
  removedLeftEndpoint_elim0 ▸ removedLeftEndpoint_mem_cantorSet (Fin.elim0 : Fin 0 → Bool)

/-- $2 / 3 \in \mathrm{cantorSet}$. -/
theorem two_thirds_mem_cantorSet : (2 / 3 : ℝ) ∈ cantorSet :=
  removedRightEndpoint_elim0 ▸ removedRightEndpoint_mem_cantorSet (Fin.elim0 : Fin 0 → Bool)

/-- `TauCeti.cantorFunction (1 / 3) = 1 / 2`. -/
theorem cantorFunction_one_third : TauCeti.cantorFunction (1 / 3) = 1 / 2 := by
  rw [← removedLeftEndpoint_elim0, cantorFunction_removedLeftEndpoint_eq]
  norm_num

/-- `TauCeti.cantorFunction (2 / 3) = 1 / 2`. -/
theorem cantorFunction_two_thirds : TauCeti.cantorFunction (2 / 3) = 1 / 2 := by
  rw [← removedRightEndpoint_elim0, cantorFunction_removedRightEndpoint_eq]
  norm_num

/-- `TauCeti.cantorFunction` is not injective on `cantorSet`, since
$1/3, 2/3 \in \mathrm{cantorSet}$ are distinct and both map to $1/2$. -/
theorem cantorFunction_not_injOn_cantorSet :
    ¬ Set.InjOn TauCeti.cantorFunction cantorSet := by
  intro hinj
  have heq : (1 / 3 : ℝ) = 2 / 3 :=
    hinj one_third_mem_cantorSet two_thirds_mem_cantorSet
      (cantorFunction_one_third.trans cantorFunction_two_thirds.symm)
  norm_num at heq

/-- `TauCeti.cantorFunction` maps `cantorSet` surjectively onto $[0, 1]$. -/
theorem cantorFunction_surjOn_cantorSet :
    Set.SurjOn TauCeti.cantorFunction cantorSet (Set.Icc 0 1) := by
  intro y hy
  obtain ⟨η, rfl, _⟩ := exists_binaryDigits_Icc hy
  let ε : ℕ → Fin 3 := fun k ↦ if η k = 1 then 2 else 0
  have h02 : ∀ k, ε k = 0 ∨ ε k = 2 := fun k ↦ by
    by_cases hk : η k = 1 <;> simp [ε, hk]
  have hxC : Real.ofDigits ε ∈ cantorSet :=
    mem_cantorSet_iff_exists_zero_two_ternary.mpr
      ⟨⟨Real.ofDigits_nonneg ε, Real.ofDigits_le_one ε⟩, ε, h02, rfl⟩
  refine ⟨Real.ofDigits ε, hxC, ?_⟩
  rw [cantorFunction_ofDigits_zero_two h02]
  congr 1
  funext k
  dsimp [ε]
  split_ifs with hk
  · rw [hk]
    rfl
  · have h0 : η k = 0 := by omega
    rw [h0]
    rfl

/-- Any two points $x, x_0 \in \mathrm{cantorSet}$ with $|x - x_0| < 3^{-m}$ agree in their first
$m$ canonical `{0, 2}`-ternary digits. -/
theorem cantorTernarySeq_eq_of_abs_sub_lt {x x₀ : ℝ} (hx : x ∈ cantorSet)
    (hx₀ : x₀ ∈ cantorSet) {m : ℕ} (hdist : |x - x₀| < ((3 : ℝ) ^ m)⁻¹) :
    ∀ k < m, cantorTernarySeq x k = cantorTernarySeq x₀ k := by
  classical
  intro k hk
  by_contra hne
  have hex : ∃ i, cantorTernarySeq x i ≠ cantorTernarySeq x₀ i := ⟨k, hne⟩
  set j := Nat.find hex
  have hj_le : j ≤ k := Nat.find_le hne
  have hj_lt : j < m := lt_of_le_of_lt hj_le hk
  have hj_ne : cantorTernarySeq x j ≠ cantorTernarySeq x₀ j := Nat.find_spec hex
  have hj_min : ∀ i < j, cantorTernarySeq x i = cantorTernarySeq x₀ i :=
    fun i hi ↦ not_not.mp (Nat.find_min hex hi)
  have hinv_le : ((3 : ℝ) ^ (j + 1))⁻¹ ≤ |x - x₀| := by
    rcases cantorTernarySeq_zero_or_two x j with hx0 | hx2 <;>
      rcases cantorTernarySeq_zero_or_two x₀ j with hx₀0 | hx₀2
    · exact absurd (hx0.trans hx₀0.symm) hj_ne
    · have hle := Real.ofDigits_add_le_ofDigits hj_min
      rw [ofDigits_cantorTernarySeq hx, ofDigits_cantorTernarySeq hx₀, hx0, hx₀2] at hle
      simp only [Fin.val_two, Nat.cast_ofNat, Fin.val_zero, CharP.cast_eq_zero, sub_zero] at hle
      have h1 : ((3 : ℝ) ^ (j + 1))⁻¹ ≤ x₀ - x := by linarith
      exact h1.trans (neg_le_abs (x - x₀) |>.trans_eq' (by ring))
    · have hle := Real.ofDigits_add_le_ofDigits (fun i hi ↦ (hj_min i hi).symm)
      rw [ofDigits_cantorTernarySeq hx, ofDigits_cantorTernarySeq hx₀, hx2, hx₀0] at hle
      simp only [Fin.val_two, Nat.cast_ofNat, Fin.val_zero, CharP.cast_eq_zero, sub_zero] at hle
      have h1 : ((3 : ℝ) ^ (j + 1))⁻¹ ≤ x - x₀ := by linarith
      exact h1.trans (le_abs_self (x - x₀))
    · exact absurd (hx2.trans hx₀2.symm) hj_ne
  have hm_le : ((3 : ℝ) ^ m)⁻¹ ≤ ((3 : ℝ) ^ (j + 1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  linarith

/-- Quantitative modulus of continuity on `cantorSet`: if $x, x_0 \in \mathrm{cantorSet}$ satisfy
$|x - x_0| < 3^{-m}$, then $|F(x) - F(x_0)| \le 2^{-m}$. -/
theorem abs_cantorFunction_sub_le_of_abs_sub_lt {x x₀ : ℝ} (hx : x ∈ cantorSet)
    (hx₀ : x₀ ∈ cantorSet) {m : ℕ} (hdist : |x - x₀| < ((3 : ℝ) ^ m)⁻¹) :
    |TauCeti.cantorFunction x - TauCeti.cantorFunction x₀| ≤ ((2 : ℝ) ^ m)⁻¹ := by
  let η : ℕ → Fin 2 := fun k ↦ halveTernaryDigit (cantorTernarySeq x k)
  let η₀ : ℕ → Fin 2 := fun k ↦ halveTernaryDigit (cantorTernarySeq x₀ k)
  have hpre : ∀ k < m, η k = η₀ k := fun k hk ↦ by
    simp only [η, η₀, cantorTernarySeq_eq_of_abs_sub_lt hx hx₀ hdist k hk]
  have hsum : ∑ k ∈ Finset.range m, Real.ofDigitsTerm η k =
      ∑ k ∈ Finset.range m, Real.ofDigitsTerm η₀ k :=
    Finset.sum_congr rfl fun k hk ↦ by
      simp only [Real.ofDigitsTerm, hpre k (Finset.mem_range.mp hk)]
  have hx_low := Real.sum_ofDigitsTerm_le_ofDigits η m
  have hx_high := Real.ofDigits_le_sum_ofDigitsTerm_add η m
  have hx₀_low := Real.sum_ofDigitsTerm_le_ofDigits η₀ m
  have hx₀_high := Real.ofDigits_le_sum_ofDigitsTerm_add η₀ m
  rw [cantorFunction_cantorTernarySeq hx, cantorFunction_cantorTernarySeq hx₀]
  change |Real.ofDigits η - Real.ofDigits η₀| ≤ ((2 : ℝ) ^ m)⁻¹
  rw [hsum] at hx_low hx_high
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Even-index modulus of continuity on `cantorSet`: if $x, x_0 \in \mathrm{cantorSet}$ satisfy
$|x - x_0| < 3^{-2n}$, then $|F(x) - F(x_0)| \le 2^{-2n}$. -/
theorem abs_cantorFunction_sub_le_of_abs_sub_lt_even {x x₀ : ℝ} (hx : x ∈ cantorSet)
    (hx₀ : x₀ ∈ cantorSet) {n : ℕ} (hdist : |x - x₀| < ((3 : ℝ) ^ (2 * n))⁻¹) :
    |TauCeti.cantorFunction x - TauCeti.cantorFunction x₀| ≤ ((2 : ℝ) ^ (2 * n))⁻¹ :=
  abs_cantorFunction_sub_le_of_abs_sub_lt hx hx₀ hdist

/-- `TauCeti.cantorFunction` is uniformly continuous on `cantorSet`. -/
theorem cantorFunction_uniformContinuousOn_cantorSet :
    UniformContinuousOn TauCeti.cantorFunction cantorSet := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 4 : ℝ) < 1)
  have h2N : ((2 : ℝ) ^ (2 * N))⁻¹ < ε := by
    rw [pow_mul, ← inv_pow]
    norm_num
    exact hN
  refine ⟨((3 : ℝ) ^ (2 * N))⁻¹, by positivity, fun x hx x₀ hx₀ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  exact (abs_cantorFunction_sub_le_of_abs_sub_lt_even hx hx₀ hdist).trans_lt h2N

/-- Boundary value $F(0) = 0$. -/
theorem cantorFunction_zero_eq : TauCeti.cantorFunction 0 = 0 := by
  rw [← Real.ofDigits_const_zero (b := 3), cantorFunction_ofDigits_zero_two (fun _ ↦ Or.inl rfl)]
  simp

/-- Boundary value $F(1) = 1$. -/
theorem cantorFunction_one_eq : TauCeti.cantorFunction 1 = 1 := by
  have h1 : (1 : ℝ) = Real.ofDigits (fun _ : ℕ ↦ (2 : Fin 3)) :=
    (Real.ofDigits_const_last_eq_one 2).symm
  nth_rw 1 [h1]
  rw [cantorFunction_ofDigits_zero_two (fun _ ↦ Or.inr rfl)]
  simpa [show (1 : Fin 2) = Fin.last 1 from rfl] using Real.ofDigits_const_last_eq_one 1

end ContinuityAndMappingProperties

/-! ### Removed Interval Constancy, Continuity, and Monotonicity on `[0, 1]` -/

section ExtensionOnUnitInterval

/-- `TauCeti.cantorFunction` takes equal values at the left and right endpoints $a_w$ and $b_w$ of
every removed middle-third open interval. -/
theorem cantorFunction_removedLeftEndpoint_eq_rightEndpoint {n : ℕ} (w : Fin n → Bool) :
    TauCeti.cantorFunction (removedLeftEndpoint w) =
      TauCeti.cantorFunction (removedRightEndpoint w) := by
  rw [cantorFunction_removedLeftEndpoint_eq, cantorFunction_removedRightEndpoint_eq]

/-- `TauCeti.cantorFunction` is constant on the closed middle-third interval $[a_w, b_w]$ for
every finite binary word $w$. -/
theorem cantorFunction_eq_on_removedInterval {n : ℕ} (w : Fin n → Bool) {x : ℝ}
    (hx : x ∈ Set.Icc (removedLeftEndpoint w) (removedRightEndpoint w)) :
    TauCeti.cantorFunction x = TauCeti.cantorFunction (removedLeftEndpoint w) := by
  refine le_antisymm ?_ (TauCeti.monotone_cantorFunction hx.1)
  rw [cantorFunction_removedLeftEndpoint_eq_rightEndpoint w]
  exact TauCeti.monotone_cantorFunction hx.2

/-- Any function on $\mathbb{R}$ that agrees with `TauCeti.cantorFunction` on `cantorSet` and takes
the constant value `TauCeti.cantorFunction (removedLeftEndpoint w)` on each removed open interval
$(a_w, b_w)$ coincides with `TauCeti.cantorFunction` on all of $[0, 1]$. -/
theorem eqOn_Icc_cantorFunction_of_eqOn_cantorSet_of_eqOn_removedInterval {G : ℝ → ℝ}
    (hC : ∀ x ∈ cantorSet, G x = TauCeti.cantorFunction x)
    (hI : ∀ (n : ℕ) (w : Fin n → Bool), ∀ x ∈ removedInterval w,
      G x = TauCeti.cantorFunction (removedLeftEndpoint w)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, G x = TauCeti.cantorFunction x := by
  intro x hx
  by_cases hxC : x ∈ cantorSet
  · exact hC x hxC
  · have hmem : x ∈ Set.Icc (0 : ℝ) 1 \ cantorSet := ⟨hx, hxC⟩
    rw [Icc_sdiff_cantorSet_eq_iUnion_removedInterval, Set.mem_iUnion] at hmem
    obtain ⟨n, hn⟩ := hmem
    rw [Set.mem_iUnion] at hn
    obtain ⟨w, hxw⟩ := hn
    rw [hI n w x hxw, cantorFunction_eq_on_removedInterval w (Set.Ioo_subset_Icc_self hxw)]

/-- `TauCeti.cantorFunction` is continuous on $[0, 1]$. -/
theorem cantorFunction_continuousOn_Icc :
    ContinuousOn TauCeti.cantorFunction (Set.Icc 0 1) :=
  TauCeti.continuous_cantorFunction.continuousOn

/-- `TauCeti.cantorFunction` is monotone on $[0, 1]$. -/
theorem cantorFunction_monotoneOn_Icc :
    MonotoneOn TauCeti.cantorFunction (Set.Icc 0 1) :=
  TauCeti.monotone_cantorFunction.monotoneOn (Set.Icc 0 1)

end ExtensionOnUnitInterval

/-! ### Nowhere Differentiability on `cantorSet` and Singularity -/

section NowhereDifferentiabilityAndSingularity

/-- Point of `cantorSet` obtained by flipping the $m$-th ternary digit of `cantorTernarySeq x`
between $0$ and $2$. -/
noncomputable def cantorDigitFlip (x : ℝ) (m : ℕ) : ℝ :=
  Real.ofDigits (fun k ↦ if k = m then (if cantorTernarySeq x m = 0 then 2 else 0)
    else cantorTernarySeq x k)

/-- Definitional unfolding of `cantorDigitFlip`. -/
theorem cantorDigitFlip_def (x : ℝ) (m : ℕ) :
    cantorDigitFlip x m =
      Real.ofDigits (fun k ↦ if k = m then (if cantorTernarySeq x m = 0 then 2 else 0)
        else cantorTernarySeq x k) := rfl

private lemma cantorDigitFlipSeq_zero_or_two (x : ℝ) (m k : ℕ) :
    (if k = m then (if cantorTernarySeq x m = 0 then (2 : Fin 3) else 0)
      else cantorTernarySeq x k) = 0 ∨
    (if k = m then (if cantorTernarySeq x m = 0 then (2 : Fin 3) else 0)
      else cantorTernarySeq x k) = 2 := by
  by_cases hkm : k = m
  · subst hkm
    rcases cantorTernarySeq_zero_or_two x k with hk | hk
    · rw [hk]
      simp
    · rw [hk]
      simp
  · simp only [hkm, ↓reduceIte]
    exact cantorTernarySeq_zero_or_two x k

/-- Flipping the $m$-th ternary digit of `cantorTernarySeq x` produces a point in `cantorSet`. -/
theorem cantorDigitFlip_mem_cantorSet (x : ℝ) (m : ℕ) :
    cantorDigitFlip x m ∈ cantorSet := by
  rw [cantorDigitFlip_def]
  exact mem_cantorSet_iff_exists_zero_two_ternary.mpr
    ⟨⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩, _,
      cantorDigitFlipSeq_zero_or_two x m, rfl⟩

private lemma abs_ofDigits_sub_ofDigits_single {b : ℕ} {d₁ d₂ : ℕ → Fin b} (m : ℕ)
    (hdiff : ∀ k ≠ m, d₁ k = d₂ k) :
    |Real.ofDigits d₁ - Real.ofDigits d₂| =
      |(d₁ m : ℝ) - (d₂ m : ℝ)| / (b : ℝ) ^ (m + 1) := by
  have hsub : Real.ofDigits d₁ - Real.ofDigits d₂ =
      ∑' k : ℕ, (Real.ofDigitsTerm d₁ k - Real.ofDigitsTerm d₂ k) :=
    (Real.summable_ofDigitsTerm.tsum_sub Real.summable_ofDigitsTerm).symm
  have hsingle : (∑' k : ℕ, (Real.ofDigitsTerm d₁ k - Real.ofDigitsTerm d₂ k)) =
      Real.ofDigitsTerm d₁ m - Real.ofDigitsTerm d₂ m := by
    refine tsum_eq_single m fun k hk ↦ ?_
    simp [Real.ofDigitsTerm, hdiff k hk]
  rw [hsub, hsingle]
  simp only [Real.ofDigitsTerm]
  rw [← sub_mul, abs_mul, abs_inv,
    abs_of_nonneg (show (0 : ℝ) ≤ (b : ℝ) ^ (m + 1) by positivity), div_eq_mul_inv]

/-- Distance $|x - x_m| = 2 / 3^{m+1}$ after flipping the $m$-th ternary digit of
$x \in \mathrm{cantorSet}$. -/
theorem abs_sub_cantorDigitFlip {x : ℝ} (hx : x ∈ cantorSet) (m : ℕ) :
    |x - cantorDigitFlip x m| = 2 / (3 : ℝ) ^ (m + 1) := by
  nth_rw 1 [← ofDigits_cantorTernarySeq hx]
  rw [cantorDigitFlip_def]
  have hdiff : ∀ k ≠ m, cantorTernarySeq x k =
      (if k = m then (if cantorTernarySeq x m = 0 then (2 : Fin 3) else 0)
        else cantorTernarySeq x k) := fun k hk ↦ by simp [hk]
  rw [abs_ofDigits_sub_ofDigits_single m hdiff]
  simp only [↓reduceIte, Nat.cast_ofNat]
  congr 1
  rcases cantorTernarySeq_zero_or_two x m with hm | hm
  · rw [hm]
    norm_num
  · rw [hm]
    norm_num

/-- Flipping the $m$-th ternary digit of $x \in \mathrm{cantorSet}$ yields a point distinct from
$x$. -/
theorem cantorDigitFlip_ne_self {x : ℝ} (hx : x ∈ cantorSet) (m : ℕ) :
    cantorDigitFlip x m ≠ x := by
  intro heq
  have h0 : |x - cantorDigitFlip x m| = 0 := by simp [heq]
  rw [abs_sub_cantorDigitFlip hx m] at h0
  have hpos : (0 : ℝ) < 2 / (3 : ℝ) ^ (m + 1) := by positivity
  linarith

/-- Image gap $|F(x) - F(x_m)| = 2^{-(m+1)}$ after flipping the $m$-th ternary digit of
$x \in \mathrm{cantorSet}$. -/
theorem abs_cantorFunction_sub_cantorDigitFlip {x : ℝ} (hx : x ∈ cantorSet) (m : ℕ) :
    |TauCeti.cantorFunction x - TauCeti.cantorFunction (cantorDigitFlip x m)| =
      ((2 : ℝ) ^ (m + 1))⁻¹ := by
  rw [cantorFunction_cantorTernarySeq hx, cantorDigitFlip_def,
    cantorFunction_ofDigits_zero_two (cantorDigitFlipSeq_zero_or_two x m)]
  have hdiff : ∀ k ≠ m, halveTernaryDigit (cantorTernarySeq x k) =
      halveTernaryDigit (if k = m then (if cantorTernarySeq x m = 0 then 2 else 0)
        else cantorTernarySeq x k) := fun k hk ↦ by simp [hk]
  rw [abs_ofDigits_sub_ofDigits_single m hdiff]
  simp only [↓reduceIte, Nat.cast_ofNat, ← one_div]
  congr 1
  rcases cantorTernarySeq_zero_or_two x m with hm | hm
  · rw [hm]
    norm_num
  · rw [hm]
    norm_num

/-- Exact difference quotient $|F(x) - F(x_m)| / |x - x_m| = \frac{1}{2} (3/2)^{m+1}$ when flipping
the $m$-th ternary digit of $x \in \mathrm{cantorSet}$. -/
theorem cantorFunction_digitFlip_diff_quotient {x : ℝ} (hx : x ∈ cantorSet) (m : ℕ) :
    |TauCeti.cantorFunction x - TauCeti.cantorFunction (cantorDigitFlip x m)| /
        |x - cantorDigitFlip x m| =
      (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m + 1) := by
  rw [abs_cantorFunction_sub_cantorDigitFlip hx m, abs_sub_cantorDigitFlip hx m, div_pow]
  field_simp

/-- Difference quotient $|F(x) - F(x_{2n})| / |x - x_{2n}| = \frac{3}{4} (9/4)^n$ when flipping the
$2n$-th (0-indexed) ternary digit of $x \in \mathrm{cantorSet}$. -/
theorem cantorFunction_oddDigitFlip_diff_quotient {x : ℝ} (hx : x ∈ cantorSet) (n : ℕ) :
    |TauCeti.cantorFunction x - TauCeti.cantorFunction (cantorDigitFlip x (2 * n))| /
        |x - cantorDigitFlip x (2 * n)| =
      (3 / 4 : ℝ) * (9 / 4 : ℝ) ^ n := by
  rw [cantorFunction_digitFlip_diff_quotient hx (2 * n), pow_succ', pow_mul]
  ring

/-- Counterexample at $x = 0$ and $n = 1$ showing that the odd-place digit-flip difference quotient
equals $(3/4)(9/4)^n = 27/16$ rather than $(3/4)(9/2)^n = 27/8$. -/
theorem cantorFunction_diffQuotient_odd_counterexample :
    (0 : ℝ) ∈ cantorSet ∧
      |(0 : ℝ) - cantorDigitFlip 0 2| = 2 / (3 : ℝ) ^ 3 ∧
      |TauCeti.cantorFunction 0 - TauCeti.cantorFunction (cantorDigitFlip 0 2)| /
        |(0 : ℝ) - cantorDigitFlip 0 2| ≠ (3 / 4 : ℝ) * (9 / 2 : ℝ) ^ 1 := by
  refine ⟨zero_mem_cantorSet, by simpa using abs_sub_cantorDigitFlip zero_mem_cantorSet 2, ?_⟩
  have hq : |TauCeti.cantorFunction 0 - TauCeti.cantorFunction (cantorDigitFlip 0 2)| /
      |(0 : ℝ) - cantorDigitFlip 0 2| = (3 / 4 : ℝ) * (9 / 4 : ℝ) ^ 1 :=
    cantorFunction_oddDigitFlip_diff_quotient zero_mem_cantorSet 1
  rw [hq]
  norm_num

/-- The single-digit-flipped sequence $m \mapsto \mathrm{cantorDigitFlip}\ x\ m$ converges to $x$
for every $x \in \mathrm{cantorSet}$. -/
theorem tendsto_cantorDigitFlip {x : ℝ} (hx : x ∈ cantorSet) :
    Filter.Tendsto (fun m ↦ cantorDigitFlip x m) Filter.atTop (nhds x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
  refine ⟨N, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm, abs_sub_cantorDigitFlip hx m]
  have h1 : 2 / (3 : ℝ) ^ (m + 1) ≤ (1 / 3 : ℝ) ^ m := by
    rw [pow_succ', one_div, inv_pow, div_eq_mul_inv, mul_inv]
    have hpos : (0 : ℝ) ≤ ((3 : ℝ) ^ m)⁻¹ := by positivity
    linarith
  have h2 : (1 / 3 : ℝ) ^ m ≤ (1 / 3 : ℝ) ^ N :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hm
  exact (h1.trans h2).trans_lt hN

/-- `TauCeti.cantorFunction` is not differentiable within `cantorSet` at any
$x \in \mathrm{cantorSet}$. -/
theorem cantorFunction_not_differentiableWithinAt_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    ¬ DifferentiableWithinAt ℝ TauCeti.cantorFunction cantorSet x := by
  intro hdiff
  set L : ℝ := derivWithin TauCeti.cantorFunction cantorSet x
  have hderiv : HasDerivWithinAt TauCeti.cantorFunction L cantorSet x :=
    hdiff.hasDerivWithinAt
  have htend : Filter.Tendsto
      (fun x' : ℝ ↦ ‖x' - x‖⁻¹ * ‖TauCeti.cantorFunction x' - TauCeti.cantorFunction x -
        (x' - x) • L‖)
      (nhdsWithin x cantorSet) (nhds 0) :=
    hasDerivWithinAt_iff_tendsto.mp hderiv
  have hseq : Filter.Tendsto (fun m : ℕ ↦ cantorDigitFlip x m) Filter.atTop
      (nhdsWithin x cantorSet) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_cantorDigitFlip hx)
      (Filter.Eventually.of_forall (cantorDigitFlip_mem_cantorSet x))
  have hcomp : Filter.Tendsto
      (fun m : ℕ ↦ ‖cantorDigitFlip x m - x‖⁻¹ *
        ‖TauCeti.cantorFunction (cantorDigitFlip x m) - TauCeti.cantorFunction x -
          (cantorDigitFlip x m - x) • L‖)
      Filter.atTop (nhds 0) :=
    htend.comp hseq
  have hbound : ∀ m : ℕ, (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m + 1) - |L| ≤
      ‖cantorDigitFlip x m - x‖⁻¹ *
        ‖TauCeti.cantorFunction (cantorDigitFlip x m) - TauCeti.cantorFunction x -
          (cantorDigitFlip x m - x) • L‖ := by
    intro m
    set y : ℝ := cantorDigitFlip x m
    have hdx : |x - y| = 2 / (3 : ℝ) ^ (m + 1) := abs_sub_cantorDigitFlip hx m
    have hdx_pos : 0 < |x - y| := by
      rw [hdx]
      positivity
    have htri : |TauCeti.cantorFunction x - TauCeti.cantorFunction y| - |x - y| * |L| ≤
        |TauCeti.cantorFunction y - TauCeti.cantorFunction x - (y - x) * L| := by
      have h1 : |TauCeti.cantorFunction x - TauCeti.cantorFunction y| ≤
          |TauCeti.cantorFunction y - TauCeti.cantorFunction x - (y - x) * L| + |x - y| * |L| := by
        calc |TauCeti.cantorFunction x - TauCeti.cantorFunction y|
            = |(TauCeti.cantorFunction y - TauCeti.cantorFunction x - (y - x) * L) +
                (y - x) * L| := by
              rw [← abs_neg]
              congr 1
              ring
          _ ≤ |TauCeti.cantorFunction y - TauCeti.cantorFunction x - (y - x) * L| +
                |(y - x) * L| := abs_add_le _ _
          _ = |TauCeti.cantorFunction y - TauCeti.cantorFunction x - (y - x) * L| +
                |x - y| * |L| := by
              rw [abs_mul, abs_sub_comm y x]
      linarith
    have hdiv : |TauCeti.cantorFunction x - TauCeti.cantorFunction y| / |x - y| - |L| ≤
        |y - x|⁻¹ * |TauCeti.cantorFunction y - TauCeti.cantorFunction x - (y - x) * L| := by
      have hdiv' : (|TauCeti.cantorFunction x - TauCeti.cantorFunction y| - |x - y| * |L|) /
          |x - y| ≤
          |TauCeti.cantorFunction y - TauCeti.cantorFunction x - (y - x) * L| / |x - y| :=
        div_le_div_of_nonneg_right htri hdx_pos.le
      have hne0 : |x - y| ≠ 0 := hdx_pos.ne'
      have hL1 : (|TauCeti.cantorFunction x - TauCeti.cantorFunction y| - |x - y| * |L|) /
          |x - y| = |TauCeti.cantorFunction x - TauCeti.cantorFunction y| / |x - y| - |L| := by
        field_simp
      have hR1 : |TauCeti.cantorFunction y - TauCeti.cantorFunction x - (y - x) * L| / |x - y| =
          |y - x|⁻¹ * |TauCeti.cantorFunction y - TauCeti.cantorFunction x - (y - x) * L| := by
        rw [abs_sub_comm y x, div_eq_inv_mul]
      linarith
    have hq : |TauCeti.cantorFunction x - TauCeti.cantorFunction y| / |x - y| =
        (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m + 1) :=
      cantorFunction_digitFlip_diff_quotient hx m
    simpa only [Real.norm_eq_abs, smul_eq_mul, hq] using hdiv
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hcomp 1 zero_lt_one
  have hpow_top : Filter.Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m + 1))
      Filter.atTop Filter.atTop := by
    refine Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) ?_
    exact (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).comp
      (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hpow_top (|L| + 1))
  set m : ℕ := max N₁ N₂
  have hm1 : ‖cantorDigitFlip x m - x‖⁻¹ *
      ‖TauCeti.cantorFunction (cantorDigitFlip x m) - TauCeti.cantorFunction x -
        (cantorDigitFlip x m - x) • L‖ < 1 := by
    have hd := hN₁ m (le_max_left N₁ N₂)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd
  have hm2 : |L| + 1 ≤ (1 / 2 : ℝ) * (3 / 2 : ℝ) ^ (m + 1) := hN₂ m (le_max_right N₁ N₂)
  have hm3 := hbound m
  linarith

/-- `TauCeti.cantorFunction` is not differentiable within $[0, 1]$ at any
$x \in \mathrm{cantorSet}$. -/
theorem cantorFunction_not_differentiableWithinAt_Icc_of_mem_cantorSet {x : ℝ}
    (hx : x ∈ cantorSet) :
    ¬ DifferentiableWithinAt ℝ TauCeti.cantorFunction (Set.Icc 0 1) x :=
  fun h ↦ cantorFunction_not_differentiableWithinAt_cantorSet hx
    (h.mono cantorSet_subset_unitInterval)

/-- `TauCeti.cantorFunction` is not differentiable at any $x \in \mathrm{cantorSet}$. -/
theorem cantorFunction_not_differentiableAt_of_mem_cantorSet {x : ℝ} (hx : x ∈ cantorSet) :
    ¬ DifferentiableAt ℝ TauCeti.cantorFunction x :=
  fun h ↦ cantorFunction_not_differentiableWithinAt_cantorSet hx h.differentiableWithinAt

/-- At every point $x \notin \mathrm{cantorSet}$, `TauCeti.cantorFunction` is differentiable with
derivative $0$. -/
theorem cantorFunction_hasDerivAt_zero_of_notMem {x : ℝ} (hx : x ∉ cantorSet) :
    HasDerivAt TauCeti.cantorFunction 0 x :=
  TauCeti.hasDerivAt_cantorFunction_of_notMem hx

/-- `TauCeti.cantorFunction` has derivative $0$ almost everywhere with respect to Lebesgue
measure. -/
theorem cantorFunction_ae_hasDerivAt_zero :
    ∀ᵐ x ∂MeasureTheory.volume, HasDerivAt TauCeti.cantorFunction 0 x :=
  TauCeti.ae_hasDerivAt_cantorFunction

/-- Failure of the Fundamental Theorem of Calculus for `TauCeti.cantorFunction` on $[0, 1]$:
$\int_0^1 F'(x)\,dx = 0$ while $F(1) - F(0) = 1$. -/
theorem cantorFunction_ftc_fails :
    (∫ x in (0 : ℝ)..1, deriv TauCeti.cantorFunction x) = 0 ∧
      TauCeti.cantorFunction 1 - TauCeti.cantorFunction 0 = 1 := by
  refine ⟨?_, ?_⟩
  · exact intervalIntegral.integral_zero_ae
      (cantorFunction_ae_hasDerivAt_zero.mono fun _ hx _ ↦ hx.deriv)
  · rw [cantorFunction_one_eq, cantorFunction_zero_eq]
    norm_num

end NowhereDifferentiabilityAndSingularity

end Papers.arxiv_2108_13791
