module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emerson León, Julián Pulido, "Combinatorial
   Relationship Between Finite Fields and Fixed Points of Functions Going Up and Down",
   arXiv:2111.13745, https://arxiv.org/abs/2111.13745. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2111_13745.BasePRepresentation
public import Papers.arxiv_2111_13745.PermutationAndBijection

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Counterexamples Documenting Printed Boundary and Formula Discrepancies

This module provides concrete, machine-checked counterexamples on canonical carriers
(`unitInterval`, `Real.ofDigits`, `Polynomial.Chebyshev.T`, `GaloisField`, `IsPrimitiveRoot`,
`sawtoothGen`, and `permGen`) documenting the printed typographical and boundary-condition
discrepancies in `arXiv:2111.13745v3` (`ff2023.tex`), with all standing and local hypotheses
verified simultaneously under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2111.13745».defg_printed_subintervals_not_cover`: for $p = 2, n = 2$, the point
  $3 / 4 \in [0, 1]$ lies outside $\bigcup_{k=0}^{p-1} [k / p^n, (k + 1) / p^n]$.
* `Papers.«arxiv-2111.13745».chebyshev_printed_factorization_eval_ne_two_one`,
  `Papers.«arxiv-2111.13745».chebyshev_printed_factorization_natDegree_ne_three_one`: value
  mismatch at $(p, n, x) = (2, 1, 0)$ and degree mismatch at $(p, n) = (3, 1)$ for the printed
  Chebyshev factorization formula.
* `Papers.«arxiv-2111.13745».fractMap`,
  `Papers.«arxiv-2111.13745».fractMap_eq_sawtoothGen_on_Ico`,
  `Papers.«arxiv-2111.13745».ncard_fixedPoints_fractMap_two_ne`: fractional-part map
  $x \mapsto \{p x\}$ on $[0, 1]$, agreeing with $g_{2, \{0, 1\}}$ on $[0, 1)$ while having only
  $1 \neq 2^1$ fixed point on $[0, 1]$ without the left-continuous value at $x = 1$.
* `Papers.«arxiv-2111.13745».ginbasepI_unguarded_counterexample`: interior point $x = 1 / 3 =
  (0.0\overline{2})_3 \in (0, 1)$ for $p = 3, I = \{0, 1\}$ where $g_{3, \{0, 1\}}(x) = 0$ whereas
  the unguarded base-$p$ shift formula evaluates to $1$.
* `Papers.«arxiv-2111.13745».exists_isPrimitiveRoot_galoisField_three_three`,
  `Papers.«arxiv-2111.13745».bijAlphaGen_printed_zero_rule_not_bijective`,
  `Papers.«arxiv-2111.13745».bijAlphaGen_naive_zero_rule_counterexample`: over $\mathbb{F}_{3^3}$
  with $p = 3, n = 3, I = \{2\}$, primitive $(3^3 - 1)$-th roots exist, and for every such
  primitive root $\alpha$ both the printed zero-index clause $x_{\pi_{p^n, I}(0)} \mapsto 0$ and
  the naive clause $x_0 \mapsto 0$ fail injectivity (colliding at $k = 6$ and $k = 26$) and fail
  Frobenius equivariance.

## Source correspondence

* `ff2023.tex`, §1, Definition 1.1: `defg_printed_subintervals_not_cover`.
* `ff2023.tex`, §5.1, Proposition 5.9:
  `chebyshev_printed_factorization_eval_ne_two_one`,
  `chebyshev_printed_factorization_natDegree_ne_three_one`.
* `ff2023.tex`, §6, Definition 6.1 and Proposition 6.3: `fractMap`,
  `fractMap_eq_sawtoothGen_on_Ico`, `ncard_fixedPoints_fractMap_two_ne`.
* `ff2023.tex`, §6, Proposition 6.4: `ginbasepI_unguarded_counterexample`.
* `ff2023.tex`, §6, Definition 6.9, Theorem 6.10, and Example 6.11:
  `exists_isPrimitiveRoot_galoisField_three_three`,
  `bijAlphaGen_printed_zero_rule_not_bijective`,
  `bijAlphaGen_naive_zero_rule_counterexample`.
-/

public section

namespace Papers.arxiv_2111_13745

open scoped BigOperators

/-! ### 1. Subinterval Denominator in the Continuous Sawtooth Definition -/

/-- For `p = 2` and `n = 2`, the point `3 / 4 ∈ [0, 1]` does not belong to
`[k / 2^2, (k + 1) / 2^2]` for any `k ∈ {0, 1}`. -/
theorem defg_printed_subintervals_not_cover :
    Nat.Prime 2 ∧ 1 ≤ (2 : ℕ) ∧ (3 / 4 : ℝ) ∈ unitInterval ∧
      ∀ k ∈ Finset.range 2,
        (3 / 4 : ℝ) ∉ Set.Icc ((k : ℝ) / (2 : ℝ) ^ 2) (((k : ℝ) + 1) / (2 : ℝ) ^ 2) := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [unitInterval]
    norm_num
  · intro k hk
    have hk_cases : k = 0 ∨ k = 1 := by
      rw [Finset.mem_range] at hk
      omega
    rcases hk_cases with rfl | rfl <;> norm_num

/-! ### 2. Printed Chebyshev Factorization Formula -/

/-- At `p = 2`, `n = 1`, and `x = 0 ∈ [-1, 1]`, the Chebyshev polynomial `T ℝ (2 ^ 1)` evaluates to
`-1`, whereas the printed product formula in `ff2023.tex` Proposition 5.9 evaluates to
`cos (π / 3) ≥ 0`. -/
theorem chebyshev_printed_factorization_eval_ne_two_one :
    Nat.Prime 2 ∧ 1 ≤ (1 : ℕ) ∧ (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
      (Polynomial.Chebyshev.T ℝ (2 ^ 1)).eval (0 : ℝ) ≠
        (0 : ℝ) +
          ∏ k ∈ Finset.Icc (0 : ℕ) ((2 ^ 1 - 1) / 2),
            ((0 : ℝ) - Real.cos ((2 * (k : ℝ) * Real.pi) / ((2 : ℝ) ^ 1 - 1))) *
              ((0 : ℝ) - Real.cos (((2 * (k : ℝ) + 1) * Real.pi) / ((2 : ℝ) ^ 1 + 1))) := by
  refine ⟨by decide, by decide, by norm_num, ?_⟩
  have hlhs : (Polynomial.Chebyshev.T ℝ (2 ^ 1)).eval (0 : ℝ) = -1 := by
    norm_num [Polynomial.Chebyshev.T_two]
  have hIcc : Finset.Icc (0 : ℕ) ((2 ^ 1 - 1) / 2) = {0} := by decide
  rw [hlhs, hIcc, Finset.prod_singleton]
  have hrhs :
      (0 : ℝ) +
          ((0 : ℝ) - Real.cos ((2 * ((0 : ℕ) : ℝ) * Real.pi) / ((2 : ℝ) ^ 1 - 1))) *
            ((0 : ℝ) - Real.cos (((2 * ((0 : ℕ) : ℝ) + 1) * Real.pi) / ((2 : ℝ) ^ 1 + 1))) =
        Real.cos (Real.pi / 3) := by
    norm_num [Real.cos_zero]
  rw [hrhs]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmem : (Real.pi / 3 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have hcos : 0 ≤ Real.cos (Real.pi / 3) := Real.cos_nonneg_of_mem_Icc hmem
  linarith

/-- At `p = 3` and `n = 1`, the Chebyshev polynomial `T ℝ (3 ^ 1)` has degree `3`, whereas the
printed product expression in `ff2023.tex` Proposition 5.9 over `k ∈ {0, 1}` is a polynomial of
degree `4`, so the two polynomials are distinct in `ℝ[X]`. -/
theorem chebyshev_printed_factorization_natDegree_ne_three_one :
    let Q : Polynomial ℝ :=
      Polynomial.X +
        ∏ k ∈ Finset.Icc (0 : ℕ) ((3 ^ 1 - 1) / 2),
          (Polynomial.X -
              Polynomial.C (Real.cos ((2 * (k : ℝ) * Real.pi) / ((3 : ℝ) ^ 1 - 1)))) *
            (Polynomial.X -
              Polynomial.C (Real.cos (((2 * (k : ℝ) + 1) * Real.pi) / ((3 : ℝ) ^ 1 + 1))))
    Nat.Prime 3 ∧ 1 ≤ (1 : ℕ) ∧
      (Polynomial.Chebyshev.T ℝ (3 ^ 1)).natDegree = 3 ∧
      Q.natDegree = 4 ∧
      Polynomial.Chebyshev.T ℝ (3 ^ 1) ≠ Q := by
  intro Q
  have hdegT : (Polynomial.Chebyshev.T ℝ (3 ^ 1)).natDegree = 3 := by
    simp [Polynomial.Chebyshev.natDegree_T]
  set f : ℕ → Polynomial ℝ := fun k ↦
    (Polynomial.X -
        Polynomial.C (Real.cos ((2 * (k : ℝ) * Real.pi) / ((3 : ℝ) ^ 1 - 1)))) *
      (Polynomial.X -
        Polynomial.C (Real.cos (((2 * (k : ℝ) + 1) * Real.pi) / ((3 : ℝ) ^ 1 + 1))))
  have hf_monic : ∀ k, (f k).Monic := fun k ↦
    (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
  have hf_deg : ∀ k, (f k).natDegree = 2 := by
    intro k
    dsimp [f]
    rw [(Polynomial.monic_X_sub_C _).natDegree_mul (Polynomial.monic_X_sub_C _),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hIcc : Finset.Icc (0 : ℕ) ((3 ^ 1 - 1) / 2) = {0, 1} := by decide
  have hprod_deg : (∏ k ∈ Finset.Icc (0 : ℕ) ((3 ^ 1 - 1) / 2), f k).natDegree = 4 := by
    rw [hIcc, Finset.prod_pair (by decide), (hf_monic 0).natDegree_mul (hf_monic 1),
      hf_deg 0, hf_deg 1]
  have hdegQ : Q.natDegree = 4 := by
    change (Polynomial.X + ∏ k ∈ Finset.Icc (0 : ℕ) ((3 ^ 1 - 1) / 2), f k).natDegree = 4
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
    · exact hprod_deg
    · rw [Polynomial.natDegree_X, hprod_deg]
      decide
  refine ⟨by decide, by decide, hdegT, hdegQ, fun heq ↦ ?_⟩
  have h34 : 3 = 4 := hdegT.symm.trans (congrArg Polynomial.natDegree heq |>.trans hdegQ)
  omega

/-! ### 3. Fractional-Part Boundary Value at $x = 1$ vs. Fixed-Point Count -/

/-- The fractional-part map `x ↦ Int.fract (p * x)` on `unitInterval`. -/
noncomputable def fractMap (p : ℕ) (x : unitInterval) : unitInterval :=
  ⟨Int.fract ((p : ℝ) * x.1), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩

/-- Unfolding equation for `fractMap`. -/
theorem fractMap_def (p : ℕ) (x : unitInterval) :
    fractMap p x =
      ⟨Int.fract ((p : ℝ) * x.1), ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩ := by
  rfl

/-- Coercion of `fractMap p x` to `ℝ`. -/
@[simp, grind =]
theorem fractMap_val (p : ℕ) (x : unitInterval) :
    (fractMap p x : ℝ) = Int.fract ((p : ℝ) * x.1) := by
  rfl

/-- For `p = 2` and `I = {0, 1} ⊆ Finset.range 2`, `fractMap 2` agrees with `sawtoothGen 2 {0, 1}`
at every `x ∈ [0, 1)` (`x.1 < 1`). -/
theorem fractMap_eq_sawtoothGen_on_Ico :
    Nat.Prime 2 ∧ ({0, 1} : Finset ℕ) ⊆ Finset.range 2 ∧
      ∀ x : unitInterval, x.1 < 1 → fractMap 2 x = sawtoothGen 2 {0, 1} x := by
  refine ⟨by decide, by decide, fun x hx1 ↦ Subtype.ext ?_⟩
  rw [fractMap_val]
  have hx0 : 0 ≤ x.1 := x.2.1
  rcases lt_or_ge x.1 (1 / 2 : ℝ) with hlt | hge
  · have hxL : ((0 : ℕ) : ℝ) / (2 : ℝ) ≤ x.1 := by simpa using hx0
    have hxR : x.1 < ((0 : ℕ) + 1 : ℝ) / (2 : ℝ) := by norm_num; exact hlt
    rw [sawtoothGen_apply_of_Ico (by decide : 1 ≤ 2) {0, 1} (by decide : 0 < 2) hxL hxR]
    have hmem : (0 : ℕ) ∈ ({0, 1} : Finset ℕ) := by decide
    simp only [hmem, ↓reduceIte, Nat.cast_zero, sub_zero, Nat.cast_ofNat]
    exact Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by simp⟩⟩
  · have hxL : ((1 : ℕ) : ℝ) / (2 : ℝ) ≤ x.1 := by norm_num; exact hge
    have hxR : x.1 < ((1 : ℕ) + 1 : ℝ) / (2 : ℝ) := by norm_num; exact hx1
    rw [sawtoothGen_apply_of_Ico (by decide : 1 ≤ 2) {0, 1} (by decide : 1 < 2) hxL hxR]
    have hmem : (1 : ℕ) ∈ ({0, 1} : Finset ℕ) := by decide
    simp only [hmem, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat]
    exact Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨1, by push_cast; ring⟩⟩

private lemma fixedPoints_fractMap_two_eq_singleton :
    Function.fixedPoints (fractMap 2)^[1] = {0} := by
  ext x
  simp only [Function.iterate_one, Function.mem_fixedPoints, Set.mem_singleton_iff]
  constructor
  · intro hfx
    have hval : Int.fract ((2 : ℝ) * x.1) = x.1 := by
      have := congrArg Subtype.val hfx
      simpa using this
    have hx_lt_one : x.1 < 1 := hval ▸ Int.fract_lt_one ((2 : ℝ) * x.1)
    have hx0 : 0 ≤ x.1 := x.2.1
    rcases lt_or_ge x.1 (1 / 2 : ℝ) with hlt | hge
    · have hfr : Int.fract ((2 : ℝ) * x.1) = (2 : ℝ) * x.1 :=
        Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by simp⟩⟩
      apply Subtype.ext
      change x.1 = 0
      linarith
    · have hfr : Int.fract ((2 : ℝ) * x.1) = (2 : ℝ) * x.1 - 1 :=
        Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨1, by push_cast; ring⟩⟩
      exfalso
      linarith
  · rintro rfl
    apply Subtype.ext
    simp

/-- Unlike `(sawtoothGen 2 {0, 1})^[1]` (which has `2 ^ 1 = 2` fixed points `0` and `1`), the
fractional-part map `(fractMap 2)^[1]` sends `1 ↦ 0` and has `ncard = 1 ≠ 2 ^ 1` fixed points. -/
theorem ncard_fixedPoints_fractMap_two_ne :
    Nat.Prime 2 ∧ 1 ≤ (1 : ℕ) ∧ ({0, 1} : Finset ℕ) ⊆ Finset.range 2 ∧
      fractMap 2 1 ≠ sawtoothGen 2 {0, 1} 1 ∧
      (Function.fixedPoints (fractMap 2)^[1]).ncard = 1 ∧
      (Function.fixedPoints (fractMap 2)^[1]).ncard ≠ 2 ^ 1 := by
  have hne1 : fractMap 2 1 ≠ sawtoothGen 2 {0, 1} 1 := by
    intro heq
    have hval := congrArg Subtype.val heq
    rw [fractMap_val, sawtoothGen_one (by decide : 1 ≤ 2)] at hval
    have hmem : (2 - 1 : ℕ) ∈ ({0, 1} : Finset ℕ) := by decide
    have hone : ((1 : unitInterval) : ℝ) = 1 := rfl
    rw [hone] at hval
    simp only [hmem, ↓reduceIte, Nat.cast_ofNat, mul_one] at hval
    have hfr : Int.fract (2 : ℝ) = 0 := by exact_mod_cast Int.fract_intCast (2 : ℤ)
    linarith
  rw [fixedPoints_fractMap_two_eq_singleton, Set.ncard_singleton]
  exact ⟨by decide, by decide, by decide, hne1, rfl, by decide⟩

/-! ### 4. Improper Base-$p$ Expansions at Interior Subinterval Endpoints -/

/-- For `p = 3`, `I = {0, 1} ⊆ Finset.range 3`, and the improper base-`3` digit stream
`a = (0, 2, 2, 2, ...)` representing the interior point `1 / 3 ∈ (0, 1)`, `a 0 = 0 ∈ I` and
`sawtoothGen 3 {0, 1} (ofDigitsUnitInterval a) = 0`, whereas the unguarded digit-shift formula
evaluates to `1`. -/
theorem ginbasepI_unguarded_counterexample :
    let a : ℕ → Fin 3 := fun i ↦ if i = 0 then 0 else 2
    Nat.Prime 3 ∧ ({0, 1} : Finset ℕ) ⊆ Finset.range 3 ∧
      ((ofDigitsUnitInterval a : ℝ) = 1 / 3 ∧ (ofDigitsUnitInterval a : ℝ) ∈ Set.Ioo (0 : ℝ) 1) ∧
      (a 0 : ℕ) ∈ ({0, 1} : Finset ℕ) ∧
      (sawtoothGen 3 {0, 1} (ofDigitsUnitInterval a) : ℝ) = 0 ∧
      (Real.ofDigits (fun i ↦ a (i + 1)) = 1 ∧
        (∑' i : ℕ, ((a (i + 1) : ℕ) : ℝ) / (3 : ℝ) ^ (i + 1)) = 1) ∧
      (sawtoothGen 3 {0, 1} (ofDigitsUnitInterval a) : ℝ) ≠
        (if (a 0 : ℕ) ∈ ({0, 1} : Finset ℕ) then Real.ofDigits (fun i ↦ a (i + 1))
          else Real.ofDigits (fun i ↦ complementDigits a (i + 1))) := by
  intro a
  have htail : Real.ofDigits (fun i ↦ a (i + 1)) = 1 :=
    (ofDigits_eq_one_iff (by decide : 2 ≤ 3)).mpr fun i ↦ by simp [a]
  have htsum : (∑' i : ℕ, ((a (i + 1) : ℕ) : ℝ) / (3 : ℝ) ^ (i + 1)) = 1 := by
    have h := (ofDigits_eq_tsum (fun i ↦ a (i + 1))).symm.trans htail
    simpa using h
  have hx : (ofDigitsUnitInterval a : ℝ) = 1 / 3 := by
    rw [ofDigitsUnitInterval_val, ofDigits_eq_ofDigitsBig_add_shift a 1, htail, ofDigitsBig_def]
    simp only [Fin.sum_univ_one, Fin.val_zero, a, ↓reduceIte, zero_mul, Nat.cast_zero,
      Nat.cast_ofNat]
    norm_num
  have ha0 : (a 0 : ℕ) ∈ ({0, 1} : Finset ℕ) := by decide
  have hsaw : (sawtoothGen 3 {0, 1} (ofDigitsUnitInterval a) : ℝ) = 0 := by
    have hxL : ((1 : ℕ) : ℝ) / (3 : ℝ) ≤ (ofDigitsUnitInterval a : ℝ) := by
      rw [hx]; norm_num
    have hxR : (ofDigitsUnitInterval a : ℝ) < ((1 : ℕ) + 1 : ℝ) / (3 : ℝ) := by
      rw [hx]; norm_num
    rw [sawtoothGen_apply_of_Ico (by decide : 1 ≤ 3) {0, 1} (by decide : 1 < 3) hxL hxR, hx]
    have h1 : (1 : ℕ) ∈ ({0, 1} : Finset ℕ) := by decide
    simp only [h1, ↓reduceIte]
    norm_num
  refine ⟨by decide, by decide, ⟨hx, by rw [hx]; constructor <;> norm_num⟩, ha0, hsaw,
    ⟨htail, htsum⟩, ?_⟩
  rw [hsaw]
  simp only [ha0, ↓reduceIte, htail]
  norm_num

/-! ### 5. Zero-Element Index Clause in the Generalized Finite-Field Bijection -/

private lemma permGen_three_singleton_two_three_eval :
    (permGen 3 {2} 3 ⟨0, by decide⟩ : ℕ) = 8 ∧
      (permGen 3 {2} 3 ⟨2, by decide⟩ : ℕ) = 6 ∧
      (permGen 3 {2} 3 ⟨6, by decide⟩ : ℕ) = 0 ∧
      (permGen 3 {2} 3 ⟨24, by decide⟩ : ℕ) = 24 ∧
      (permGen 3 {2} 3 ⟨26, by decide⟩ : ℕ) = 26 := by
  simp only [coe_permGen_apply, permGenNat_succ, permGenNat_zero]
  decide

/-- `GaloisField 3 3` admits a primitive `(3 ^ 3 - 1)`-th root of unity, witnessing that hypotheses
quantifying over primitive roots of `GaloisField 3 3` are non-vacuous. -/
theorem exists_isPrimitiveRoot_galoisField_three_three :
    ∃ α : GaloisField 3 3, IsPrimitiveRoot α (3 ^ 3 - 1) := by
  let _ : Fintype (GaloisField 3 3) := Fintype.ofFinite (GaloisField 3 3)
  have hcard : Fintype.card (GaloisField 3 3) = 3 ^ 3 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 3 3 (by decide)]
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField 3 3)ˣ)
  exact ⟨(u : GaloisField 3 3),
    (isPrimitiveRoot_iff_generates_units (by decide : Nat.Prime 3) (by decide : 1 ≤ 3) hcard).mpr
      ⟨u, rfl, hu⟩⟩

/-- For `p = 3`, `n = 3`, `I = {2} ⊆ Finset.range 3`, and every primitive `(3 ^ 3 - 1)`-th root
`α : GaloisField 3 3`, the printed formula mapping index `k = permGen 3 {2} 3 0` (`= 8`) to `0` and
all other `k` to `α ^ permGen 3 {2} 3 k` maps both fixed points `k = 6` (`permGen = 0`) and
`k = 26` (`permGen = 26`) to `1`, failing injectivity, bijectivity, and Frobenius equivariance. -/
theorem bijAlphaGen_printed_zero_rule_not_bijective :
    Nat.Prime 3 ∧ 1 ≤ (3 : ℕ) ∧ ({2} : Finset ℕ) ⊆ Finset.range 3 ∧
      ∀ α : GaloisField 3 3, IsPrimitiveRoot α (3 ^ 3 - 1) →
        let f : Function.fixedPoints (sawtoothGen 3 {2})^[3] → GaloisField 3 3 :=
          fun x ↦
            let k := (fixedPtGenOrderIso (by decide) {2} (by decide)).symm x
            if k.1 = (permGen 3 {2} 3 0 : ℕ) then (0 : GaloisField 3 3)
            else α ^ (permGen 3 {2} 3 k : ℕ)
        ¬ Function.Injective f ∧ ¬ Function.Bijective f ∧
          ∃ x : Function.fixedPoints (sawtoothGen 3 {2})^[3],
            (f x) ^ 3 ≠ f ⟨sawtoothGen 3 {2} x.1, mapsTo_fixedPoints_iterate _ _ x.2⟩ := by
  refine ⟨by decide, by decide, by decide, fun α hα ↦ ?_⟩
  intro f
  obtain ⟨hp0, hp2, hp6, _, hp26⟩ := permGen_three_singleton_two_three_eval
  have hp0' : (permGen 3 {2} 3 0 : ℕ) = 8 := hp0
  set iso := fixedPtGenOrderIso (by decide : 2 ≤ 3) {2} (by decide : 1 ≤ 3)
  have hinj : ¬ Function.Injective f := by
    intro hf
    set k₆ : Fin (3 ^ 3) := ⟨6, by decide⟩
    set k₂₆ : Fin (3 ^ 3) := ⟨26, by decide⟩
    have hf6 : f (iso k₆) = 1 := by
      dsimp only [f]
      rw [iso.symm_apply_apply, hp0']
      have hne : k₆.1 ≠ 8 := by decide
      simp only [hne, ↓reduceIte]
      rw [hp6, pow_zero]
    have hf26 : f (iso k₂₆) = 1 := by
      dsimp only [f]
      rw [iso.symm_apply_apply, hp0']
      have hne : k₂₆.1 ≠ 8 := by decide
      simp only [hne, ↓reduceIte]
      rw [hp26]
      exact hα.pow_eq_one
    have heq : k₆ = k₂₆ := iso.injective (hf (hf6.trans hf26.symm))
    exact absurd (congrArg Fin.val heq) (by decide)
  refine ⟨hinj, fun hbij ↦ hinj hbij.1, ?_⟩
  set k₈ : Fin (3 ^ 3) := ⟨8, by decide⟩
  set k₂ : Fin (3 ^ 3) := ⟨2, by decide⟩
  refine ⟨iso k₈, ?_⟩
  have hf8 : f (iso k₈) = 0 := by
    dsimp only [f]
    rw [iso.symm_apply_apply, hp0']
    have heq8 : k₈.1 = 8 := rfl
    simp only [heq8, ↓reduceIte]
  have hnext8 : nextFixedPtIndex 3 {2} 3 8 = 2 := by
    rw [nextFixedPtIndex_def, increasingIndices_three_three_singleton_two]
    decide
  have hstep8 :
      (⟨sawtoothGen 3 {2} (iso k₈).1, mapsTo_fixedPoints_iterate _ _ (iso k₈).2⟩ :
        Function.fixedPoints (sawtoothGen 3 {2})^[3]) = iso k₂ := by
    apply Subtype.ext
    change sawtoothGen 3 {2} (iso k₈).1 = (iso k₂ : unitInterval)
    rw [fixedPtGenOrderIso_apply_coe, fixedPtGenOrderIso_apply_coe,
      sawtoothGen_fixedPtGen (by decide : 2 ≤ 3) {2} (by decide : 1 ≤ 3) k₈]
    congr 1
    exact Fin.ext hnext8
  rw [hf8, hstep8]
  have hf2 : f (iso k₂) = α ^ 6 := by
    dsimp only [f]
    rw [iso.symm_apply_apply, hp0']
    have hne2 : k₂.1 ≠ 8 := by decide
    simp only [hne2, ↓reduceIte]
    rw [hp2]
  rw [hf2]
  have hα_ne : α ≠ 0 := hα.ne_zero (by decide)
  have hpow_ne : α ^ 6 ≠ 0 := pow_ne_zero 6 hα_ne
  simpa using hpow_ne.symm

/-- For `p = 3`, `n = 3`, `I = {2} ⊆ Finset.range 3`, and every primitive `(3 ^ 3 - 1)`-th root
`α : GaloisField 3 3`, the naive formula mapping index `k = 0` to `0` and every `k > 0` to
`α ^ permGen 3 {2} 3 k` fails injectivity (colliding at `k = 6` and `k = 26`), fails bijectivity,
and fails Frobenius equivariance `(f x)^3 = f (sawtoothGen 3 {2} x)` at `k = 0`. -/
theorem bijAlphaGen_naive_zero_rule_counterexample :
    Nat.Prime 3 ∧ 1 ≤ (3 : ℕ) ∧ ({2} : Finset ℕ) ⊆ Finset.range 3 ∧
      ∀ α : GaloisField 3 3, IsPrimitiveRoot α (3 ^ 3 - 1) →
        let f : Function.fixedPoints (sawtoothGen 3 {2})^[3] → GaloisField 3 3 :=
          fun x ↦
            let k := (fixedPtGenOrderIso (by decide) {2} (by decide)).symm x
            if k.1 = 0 then (0 : GaloisField 3 3) else α ^ (permGen 3 {2} 3 k : ℕ)
        ¬ Function.Injective f ∧ ¬ Function.Bijective f ∧
          ∃ x : Function.fixedPoints (sawtoothGen 3 {2})^[3],
            (f x) ^ 3 ≠ f ⟨sawtoothGen 3 {2} x.1, mapsTo_fixedPoints_iterate _ _ x.2⟩ := by
  refine ⟨by decide, by decide, by decide, fun α hα ↦ ?_⟩
  intro f
  obtain ⟨_, _, hp6, hp24, hp26⟩ := permGen_three_singleton_two_three_eval
  set iso := fixedPtGenOrderIso (by decide : 2 ≤ 3) {2} (by decide : 1 ≤ 3)
  have hinj : ¬ Function.Injective f := by
    intro hf
    set k₆ : Fin (3 ^ 3) := ⟨6, by decide⟩
    set k₂₆ : Fin (3 ^ 3) := ⟨26, by decide⟩
    have hf6 : f (iso k₆) = 1 := by
      dsimp only [f]
      rw [iso.symm_apply_apply]
      have hne : k₆.1 ≠ 0 := by decide
      simp only [hne, ↓reduceIte]
      rw [hp6, pow_zero]
    have hf26 : f (iso k₂₆) = 1 := by
      dsimp only [f]
      rw [iso.symm_apply_apply]
      have hne : k₂₆.1 ≠ 0 := by decide
      simp only [hne, ↓reduceIte]
      rw [hp26]
      exact hα.pow_eq_one
    have heq : k₆ = k₂₆ := iso.injective (hf (hf6.trans hf26.symm))
    exact absurd (congrArg Fin.val heq) (by decide)
  refine ⟨hinj, fun hbij ↦ hinj hbij.1, ?_⟩
  set k₀ : Fin (3 ^ 3) := ⟨0, by decide⟩
  set k₂₄ : Fin (3 ^ 3) := ⟨24, by decide⟩
  refine ⟨iso k₀, ?_⟩
  have hf0 : f (iso k₀) = 0 := by
    dsimp only [f]
    rw [iso.symm_apply_apply]
    have heq0 : k₀.1 = 0 := rfl
    simp only [heq0, ↓reduceIte]
  have hnext : nextFixedPtIndex 3 {2} 3 0 = 24 := by
    rw [nextFixedPtIndex_def, increasingIndices_three_three_singleton_two]
    decide
  have hstep :
      (⟨sawtoothGen 3 {2} (iso k₀).1, mapsTo_fixedPoints_iterate _ _ (iso k₀).2⟩ :
        Function.fixedPoints (sawtoothGen 3 {2})^[3]) = iso k₂₄ := by
    apply Subtype.ext
    change sawtoothGen 3 {2} (iso k₀).1 = (iso k₂₄ : unitInterval)
    rw [fixedPtGenOrderIso_apply_coe, fixedPtGenOrderIso_apply_coe,
      sawtoothGen_fixedPtGen (by decide : 2 ≤ 3) {2} (by decide : 1 ≤ 3) k₀]
    congr 1
    exact Fin.ext hnext
  rw [hf0, hstep]
  have hf24 : f (iso k₂₄) = α ^ 24 := by
    dsimp only [f]
    rw [iso.symm_apply_apply]
    have hne : k₂₄.1 ≠ 0 := by decide
    simp only [hne, ↓reduceIte]
    rw [hp24]
  rw [hf24]
  have hα_ne : α ≠ 0 := hα.ne_zero (by decide)
  have hpow_ne : α ^ 24 ≠ 0 := pow_ne_zero 24 hα_ne
  simpa using hpow_ne.symm

end Papers.arxiv_2111_13745
