module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Jaklitsch, Thomas C. Martinez,
   Steven J. Miller, Sagnik Mukherjee, "Connections of Class Numbers to the Group Structure of
   Generalized Pythagorean Triples", arXiv:2112.03663, https://arxiv.org/abs/2112.03663.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2112_03663.FactorizationAndBasis

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Solution Counting, Main Structure Theorem, Remarks, and Section 5.1 Examples

This module formalizes Section 4, Remarks 4.1–4.2, and Section 5.1 of
Jaklitsch–Martinez–Miller–Mukherjee, together with boundary counterexamples for the minor
edge-case omissions documented in `README.md#formalization-notes`:

1. **Exact solution count (`natCard_normalizedSolutionsFor_eq_two_pow`,
   `theorem_numsols_posDefProperClass`, `theorem_numsols_classGroup`)**: Theorem 4.1
   (`thm:numsols`), establishing a 4-to-1 bijection
   `(Bool × Bool) × normalizedSolutionsFor D c ≃ pellCircleFiber D c` and a `2^{k+1}` bijection
   `pellUnits D × (c.primeFactors → Bool) ≃ pellCircleFiber D c` to prove that for `1 < D`
   squarefree with `-D ≡ 2, 3 (mod 4)`, elementary-$2$ class group, and odd
   `c = p₁^{n₁} ⋯ p_k^{n_k} > 1`, there are `2^{k - 1}` normalized solutions `(a, b, c)` when
   every `p_i ∈ S` and `0` otherwise.
2. **Main theorem (`theorem_mainresult`)**: Theorem 1.2 (`thm:mainresult`), uniting the direct
   product decomposition `G_D(ℚ) ≃* U × ⨁_{q ∈ S} ℤ` with the `2^{k - 1}` solution count.
3. **Remarks 4.1–4.2**: even `c = 2` in `(1, 1, 2)` when `-D ≡ 1 (mod 4)` (`D = 3`), and the
   4-element unit group `{±1, ±i}` and `(a, b) ↔ (b, a)` symmetry when `D = 1`.
4. **Section 5.1 concrete examples**:
   - `D ∈ {1, 2, 5, 6, 10, 13, 22, 37, 58}`: class number `≤ 2` and elementary-$2$ class group;
   - `D = 210`: class number `8 > 2` with elementary-$2$ class group;
   - `D = 26`: class number `6` (not elementary-$2$), `legendreSym 5 (-26) = 1`, yet no normalized
     solution `(a, b, 5)`;
   - `D = 34`: class number `4 = 2^2` (cyclic of order `4`, containing the non-ambiguous reduced
     form `[5, 2, 7]`), not elementary-$2$.
5. **Boundary counterexamples (`README.md#formalization-notes`)**: `c = 1` (`k = 0`) in Lemma 3.3 /
   Theorems 1.2 & 4.1,
   `α = 0` in Lemma 3.4, and `legendreSym p (-D) ≠ 1` in Lemma 3.5.

## Main declarations

- `Papers.arxiv_2112_03663.normalizedSolutionsFor`, `Papers.arxiv_2112_03663.pellCircleFiber`
- `Papers.arxiv_2112_03663.natCard_normalizedSolutionsFor_eq_two_pow`,
  `Papers.arxiv_2112_03663.theorem_numsols_posDefProperClass`,
  `Papers.arxiv_2112_03663.theorem_numsols_classGroup`,
  `Papers.arxiv_2112_03663.theorem_mainresult`
- `Papers.arxiv_2112_03663.remark_even_c_when_negD_mod_four_eq_one`,
  `Papers.arxiv_2112_03663.remark_D_eq_one_units_and_symmetry`
- `Papers.arxiv_2112_03663.example_small_classNumber_le_two`,
  `Papers.arxiv_2112_03663.example_D_210_elemTwoGroup_card_eight`,
  `Papers.arxiv_2112_03663.example_D_26_not_elemTwoGroup_and_no_sol_five`,
  `Papers.arxiv_2112_03663.example_D_34_card_four_not_elemTwoGroup`
- `Papers.arxiv_2112_03663.erratum_c_eq_one_vacuous_prime_condition`,
  `Papers.arxiv_2112_03663.erratum_alpha_eq_zero_both_divide`,
  `Papers.arxiv_2112_03663.erratum_non_residue_prime_no_solution`

## Source correspondence

- `generalizedpellstructure10.tex`:
  - `\label{thm:numsols}`: `natCard_normalizedSolutionsFor_eq_two_pow`,
    `theorem_numsols_posDefProperClass`, `theorem_numsols_classGroup`
  - `\label{thm:mainresult}`: `theorem_mainresult`
  - `\label{rek: evenc}`: `remark_even_c_when_negD_mod_four_eq_one`
  - `\label{rek: D=1}`: `remark_D_eq_one_units_and_symmetry`
  - Section 5.1 (`\subsection{Examples}`): `example_small_classNumber_le_two`,
    `example_D_210_elemTwoGroup_card_eight`, `example_D_26_not_elemTwoGroup_and_no_sol_five`,
    `example_D_34_card_four_not_elemTwoGroup`

## Formalization Notes

- At `c = 1` (`k = 0`), the prime-divisor condition `∀ p ∈ c.primeFactors, legendreSym p (-D) = 1`
  holds vacuously, yet zero positive normalized solutions `(a, b, 1)` exist
  (`erratum_c_eq_one_vacuous_prime_condition`). Accordingly, Theorems 1.2 and 4.1 require `1 < c`
  in the positive-solution branch.
-/

@[expose] public section

open QuadraticAlgebra
open scoped NumberField

namespace Papers.arxiv_2112_03663

/-! ### Solution Sets, Fiber Bijections, and Theorem 4.1 (`thm:numsols`) -/

/-- The set of normalized solution pairs `(a, b)` for fixed `D` and `c`. -/
def normalizedSolutionsFor (D c : ℕ) : Set (ℕ × ℕ) :=
  {p : ℕ × ℕ | IsNormalizedSolution D p.1 p.2 c}

/-- The fiber of `PellCircle D` consisting of rational points with reduced denominator `c`. -/
def pellCircleFiber (D c : ℕ) : Set (PellCircle D) :=
  {z : PellCircle D | ∃ a b : ℤ, Int.gcd a b = 1 ∧ a ^ 2 + (D : ℤ) * b ^ 2 = (c : ℤ) ^ 2 ∧
    z.1 = ⟨(a : ℚ) / c, (b : ℚ) / c⟩}

/-- For `1 ≤ D`, `normalizedSolutionsFor D c` is finite (bounded inside `[0, c] × [0, c]`). -/
theorem finite_normalizedSolutionsFor {D : ℕ} (hD : 1 ≤ D) (c : ℕ) :
    (normalizedSolutionsFor D c).Finite := by
  refine ((Set.finite_Iic c).prod (Set.finite_Iic c)).subset fun p hp ↦ ?_
  have heq : p.1 ^ 2 + D * p.2 ^ 2 = c ^ 2 := hp.2.2.2.1
  have ha_le : p.1 ≤ c := by nlinarith
  have hb_le : p.2 ≤ c := by nlinarith
  exact ⟨ha_le, hb_le⟩

/-- When `-D ≡ 2, 3 (mod 4)` and `c` is even, `normalizedSolutionsFor D c` is empty. -/
theorem normalizedSolutionsFor_eq_empty_of_even {D c : ℕ}
    (hmod : (-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3) (hc : Even c) :
    normalizedSolutionsFor D c = ∅ := by
  ext ⟨a, b⟩
  simp only [normalizedSolutionsFor, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hsol
  exact Nat.not_odd_iff_even.mpr hc (odd_c_of_isNormalizedSolution hmod hsol)

/-- When `D` is squarefree and some prime `p ∣ c` has `legendreSym p (-D) ≠ 1`,
`normalizedSolutionsFor D c` is empty. -/
theorem normalizedSolutionsFor_eq_empty_of_not_legendreSym {D c p : ℕ}
    (hsf : Squarefree D) (hp : p ∈ c.primeFactors)
    (hnot : ∀ [Fact p.Prime], legendreSym p (-(D : ℤ)) ≠ 1) :
    normalizedSolutionsFor D c = ∅ := by
  obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hp_prime⟩
  ext ⟨a, b⟩
  simp only [normalizedSolutionsFor, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro hsol
  exact hnot (legendreSym_eq_one_of_isNormalizedSolution hsf hsol hp_prime hp_dvd)

/-- Chosen reduced integer numerator pair `(a', b')` for an element of `pellCircleFiber D c`. -/
noncomputable def fiberCoords {D c : ℕ} (z : pellCircleFiber D c) : ℤ × ℤ :=
  ⟨Classical.choose z.2, Classical.choose (Classical.choose_spec z.2)⟩

/-- Specification of `fiberCoords`. -/
theorem fiberCoords_spec {D c : ℕ} (z : pellCircleFiber D c) :
    Int.gcd (fiberCoords z).1 (fiberCoords z).2 = 1 ∧
      (fiberCoords z).1 ^ 2 + (D : ℤ) * (fiberCoords z).2 ^ 2 = (c : ℤ) ^ 2 ∧
      z.1.1 = ⟨((fiberCoords z).1 : ℚ) / c, ((fiberCoords z).2 : ℚ) / c⟩ :=
  Classical.choose_spec (Classical.choose_spec z.2)

/-- **4-to-1 sign-orbit bijection**: for `D` squarefree and `1 < c`, attaching signs
`(sa, sb) : Bool × Bool` to `(a, b) ∈ normalizedSolutionsFor D c` yields a bijection onto
`pellCircleFiber D c`. -/
noncomputable def boolProdNormalizedSolutionsEquivFiber {D c : ℕ}
    (hsf : Squarefree D) (hc : 1 < c) :
    (Bool × Bool) × normalizedSolutionsFor D c ≃ pellCircleFiber D c where
  toFun := fun ⟨⟨sa, sb⟩, ⟨⟨a, b⟩, hsol⟩⟩ ↦
    let a' : ℤ := if sa then (a : ℤ) else -(a : ℤ)
    let b' : ℤ := if sb then (b : ℤ) else -(b : ℤ)
    have ha'_sq : a' ^ 2 = (a : ℤ) ^ 2 := by
      dsimp [a']; split_ifs <;> ring
    have hb'_sq : b' ^ 2 = (b : ℤ) ^ 2 := by
      dsimp [b']; split_ifs <;> ring
    have heq' : a' ^ 2 + (D : ℤ) * b' ^ 2 = (c : ℤ) ^ 2 := by
      rw [ha'_sq, hb'_sq]
      exact_mod_cast hsol.2.2.2.1
    have hgcd' : Int.gcd a' b' = 1 := by
      have habs_a : a'.natAbs = a := by dsimp [a']; split_ifs <;> simp
      have habs_b : b'.natAbs = b := by dsimp [b']; split_ifs <;> simp
      change a'.natAbs.gcd b'.natAbs = 1
      rw [habs_a, habs_b]
      exact hsol.coprime_ab
    ⟨⟨⟨(a' : ℚ) / c, (b' : ℚ) / c⟩, by
      rw [mem_pellCircle_iff]
      have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have heqQ : (a' : ℚ) ^ 2 + (D : ℚ) * (b' : ℚ) ^ 2 = (c : ℚ) ^ 2 := by exact_mod_cast heq'
      dsimp only
      field_simp
      linarith⟩, ⟨a', b', hgcd', heq', rfl⟩⟩
  invFun := fun z ↦
    let a' : ℤ := (fiberCoords z).1
    let b' : ℤ := (fiberCoords z).2
    have hspec := fiberCoords_spec z
    have ha'_ne : a' ≠ 0 := by
      intro h0
      have hgcd : Int.gcd a' b' = 1 := hspec.1
      rw [h0, Int.gcd_zero_left] at hgcd
      have hb2 : b' ^ 2 = 1 := by
        have : (b'.natAbs : ℤ) = 1 := by exact_mod_cast hgcd
        nlinarith [sq_abs b', Int.natCast_natAbs b']
      have heq : a' ^ 2 + (D : ℤ) * b' ^ 2 = (c : ℤ) ^ 2 := hspec.2.1
      rw [h0, zero_pow two_ne_zero, zero_add, hb2, mul_one] at heq
      have hDc : D = c ^ 2 := by exact_mod_cast heq
      have : c = 1 := Nat.isUnit_iff.mp (hsf c (by rw [hDc, sq]))
      omega
    have hb'_ne : b' ≠ 0 := by
      intro h0
      have hgcd : Int.gcd a' b' = 1 := hspec.1
      rw [h0, Int.gcd_zero_right] at hgcd
      have ha2 : a' ^ 2 = 1 := by
        have : (a'.natAbs : ℤ) = 1 := by exact_mod_cast hgcd
        nlinarith [sq_abs a', Int.natCast_natAbs a']
      have heq : a' ^ 2 + (D : ℤ) * b' ^ 2 = (c : ℤ) ^ 2 := hspec.2.1
      rw [h0, zero_pow two_ne_zero, mul_zero, add_zero, ha2] at heq
      have hc_le : c ≤ 1 := by nlinarith
      omega
    ⟨⟨decide (0 < a'), decide (0 < b')⟩, ⟨⟨a'.natAbs, b'.natAbs⟩,
      isNormalizedSolution_natAbs (by omega) ha'_ne hb'_ne hspec.2.1 hspec.1⟩⟩
  left_inv := by
    rintro ⟨⟨sa, sb⟩, ⟨⟨a, b⟩, hsol⟩⟩
    let a₀ : ℤ := if sa then (a : ℤ) else -(a : ℤ)
    let b₀ : ℤ := if sb then (b : ℤ) else -(b : ℤ)
    have hgcd₀ : Int.gcd a₀ b₀ = 1 := by
      have habs_a : a₀.natAbs = a := by dsimp [a₀]; split_ifs <;> simp
      have habs_b : b₀.natAbs = b := by dsimp [b₀]; split_ifs <;> simp
      change a₀.natAbs.gcd b₀.natAbs = 1
      rw [habs_a, habs_b]
      exact hsol.coprime_ab
    set z : pellCircleFiber D c :=
      ⟨⟨⟨(a₀ : ℚ) / c, (b₀ : ℚ) / c⟩, by
        rw [mem_pellCircle_iff]
        have hc_ne : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have ha₀_sq : a₀ ^ 2 = (a : ℤ) ^ 2 := by dsimp [a₀]; split_ifs <;> ring
        have hb₀_sq : b₀ ^ 2 = (b : ℤ) ^ 2 := by dsimp [b₀]; split_ifs <;> ring
        have heqQ : (a₀ : ℚ) ^ 2 + (D : ℚ) * (b₀ : ℚ) ^ 2 = (c : ℚ) ^ 2 := by
          have heqZ : a₀ ^ 2 + (D : ℤ) * b₀ ^ 2 = (c : ℤ) ^ 2 := by
            rw [ha₀_sq, hb₀_sq]
            exact_mod_cast hsol.2.2.2.1
          exact_mod_cast heqZ
        dsimp only
        field_simp
        linarith⟩, ⟨a₀, b₀, hgcd₀, by
        have ha₀_sq : a₀ ^ 2 = (a : ℤ) ^ 2 := by dsimp [a₀]; split_ifs <;> ring
        have hb₀_sq : b₀ ^ 2 = (b : ℤ) ^ 2 := by dsimp [b₀]; split_ifs <;> ring
        rw [ha₀_sq, hb₀_sq]
        exact_mod_cast hsol.2.2.2.1, rfl⟩⟩
    have hspec := fiberCoords_spec z
    have hre : (a₀ : ℚ) / c = ((fiberCoords z).1 : ℚ) / c := by
      simpa [z] using congrArg QuadraticAlgebra.re hspec.2.2
    have him : (b₀ : ℚ) / c = ((fiberCoords z).2 : ℚ) / c := by
      simpa [z] using congrArg QuadraticAlgebra.im hspec.2.2
    have hu := unique_reduced_rat_repr (by omega : 0 < c) (by omega : 0 < c) hgcd₀ hspec.1 hre him
    have ha'_eq : (fiberCoords z).1 = a₀ := hu.1.symm
    have hb'_eq : (fiberCoords z).2 = b₀ := hu.2.1.symm
    have ha_pos : (0 : ℤ) < a := Nat.cast_pos.mpr hsol.1
    have hb_pos : (0 : ℤ) < b := Nat.cast_pos.mpr hsol.2.1
    apply Prod.ext
    · dsimp only
      rw [ha'_eq, hb'_eq]
      ext
      · dsimp only [a₀]
        cases sa
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]
          omega
        · simp only [↓reduceIte, Nat.cast_pos, decide_eq_true_eq]
          exact hsol.1
      · dsimp only [b₀]
        cases sb
        · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]
          omega
        · simp only [↓reduceIte, Nat.cast_pos, decide_eq_true_eq]
          exact hsol.2.1
    · apply Subtype.ext
      dsimp only
      rw [ha'_eq, hb'_eq]
      ext
      · dsimp only [a₀]
        cases sa <;> simp
      · dsimp only [b₀]
        cases sb <;> simp
  right_inv := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    dsimp only
    have hspec := fiberCoords_spec z
    have ha_eq :
        (if decide (0 < (fiberCoords z).1) then ((fiberCoords z).1.natAbs : ℤ)
          else -((fiberCoords z).1.natAbs : ℤ)) = (fiberCoords z).1 := by
      by_cases h : 0 < (fiberCoords z).1
      · simp [h, Int.natAbs_of_nonneg h.le]
      · simp [h, Int.ofNat_natAbs_of_nonpos (not_lt.mp h)]
    have hb_eq :
        (if decide (0 < (fiberCoords z).2) then ((fiberCoords z).2.natAbs : ℤ)
          else -((fiberCoords z).2.natAbs : ℤ)) = (fiberCoords z).2 := by
      by_cases h : 0 < (fiberCoords z).2
      · simp [h, Int.natAbs_of_nonneg h.le]
      · simp [h, Int.ofNat_natAbs_of_nonpos (not_lt.mp h)]
    rw [ha_eq, hb_eq, ← hspec.2.2]

/-- For `1 < D`, `pellUnits D` (`{±1}`) is equivalent to `Bool`. -/
noncomputable def pellUnitsEquivBool {D : ℕ} (hD : 1 < D) : pellUnits D ≃ Bool where
  toFun := fun u ↦ decide (0 < u.1.1.re)
  invFun := fun b ↦ if b then ⟨1, (pellUnits D).one_mem⟩
    else ⟨-1, (mem_pellUnits_iff_eq_one_or_neg_one hD _).mpr (Or.inr rfl)⟩
  left_inv := fun u ↦ by
    rcases (mem_pellUnits_iff_eq_one_or_neg_one hD u.1).mp u.2 with h1 | hm1
    · apply Subtype.ext
      simp only [h1]
      have hpos : 0 < (1 : PellCircle D).1.re := by change (0 : ℚ) < 1; norm_num
      simp only [decide_eq_true hpos, ↓reduceIte]
    · apply Subtype.ext
      simp only [hm1]
      have hneg : ¬ (0 < (-1 : PellCircle D).1.re) := by
        rw [Unitary.coe_neg]
        change ¬ (0 < -(1 : ℚ))
        norm_num
      simp only [decide_eq_false hneg, Bool.false_eq_true, ↓reduceIte]
  right_inv := fun b ↦ by
    cases b
    · have hre : (-1 : PellCircle D).1.re = -1 := by
        rw [Unitary.coe_neg]
        change -(1 : ℚ) = -1
        rfl
      have hneg : ¬ (0 < (-1 : PellCircle D).1.re) := by rw [hre]; norm_num
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false hneg]
    · have hre : (1 : PellCircle D).1.re = 1 := rfl
      have hpos : 0 < (1 : PellCircle D).1.re := by rw [hre]; norm_num
      simp only [↓reduceIte, decide_eq_true hpos]

/-- `Nat.card (pellUnits D) = 2` whenever `1 < D`. -/
theorem natCard_pellUnits_eq_two {D : ℕ} (hD : 1 < D) : Nat.card (pellUnits D) = 2 := by
  rw [Nat.card_congr (pellUnitsEquivBool hD), Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Chosen prime-power factorization `(u, f)` of an element `z ∈ PellCircle D`. -/
noncomputable def pellFactor (D : ℕ) [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD : 1 < D) (hsf : Squarefree D)
    (hmod : (-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)))
    (z : PellCircle D) : pellUnits D × (SplitOddPrime D →₀ ℤ) :=
  ⟨Classical.choose (exists_factorization_pellCircle D hD hsf hmod hC z),
    Classical.choose (Classical.choose_spec (exists_factorization_pellCircle D hD hsf hmod hC z))⟩

/-- Specification of `pellFactor`. -/
theorem pellFactor_spec (D : ℕ) [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD : 1 < D) (hsf : Squarefree D)
    (hmod : (-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)))
    (z : PellCircle D) :
    z = (pellFactor D hD hsf hmod hC z).1.1 *
        (pellFactor D hD hsf hmod hC z).2.prod (fun q e ↦ elemZeta D hD hsf hC q ^ e) ∧
      ∃ (a b : ℤ) (c : ℕ), 0 < c ∧ Int.gcd a b = 1 ∧
        z.1 = ⟨(a : ℚ) / c, (b : ℚ) / c⟩ ∧
        ∀ q : SplitOddPrime D, ((pellFactor D hD hsf hmod hC z).2 q).natAbs = c.factorization q.1 :=
  Classical.choose_spec (Classical.choose_spec (exists_factorization_pellCircle D hD hsf hmod hC z))

/-- **Prime-power sign bijection onto `pellCircleFiber D c`**: when `1 < D` is squarefree,
`-D ≡ 2, 3 (mod 4)`, `C(-4D)` is an elementary `2`-group, `1 < c` is odd, and every
`p ∈ c.primeFactors` satisfies `legendreSym p (-D) = 1`, `pellUnits D × (c.primeFactors → Bool)`
is in bijection with `pellCircleFiber D c`. -/
noncomputable def pellUnitsProdSignsEquivFiber (D c : ℕ) [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD : 1 < D) (hsf : Squarefree D)
    (hmod : (-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)))
    (hc : 1 < c) (hc_odd : Odd c)
    (hleg : ∀ p ∈ c.primeFactors, ∀ [Fact p.Prime], legendreSym p (-(D : ℤ)) = 1) :
    pellUnits D × (c.primeFactors → Bool) ≃ pellCircleFiber D c :=
  let toSplit : c.primeFactors → SplitOddPrime D := fun p ↦
    have hp_mem := Nat.mem_primeFactors.mp p.2
    ⟨p.1, hp_mem.1, hc_odd.of_dvd_nat hp_mem.2.1, hleg p.1 p.2⟩
  have htoSplit_inj : Function.Injective toSplit := fun p₁ p₂ h ↦
    Subtype.ext (congrArg (Subtype.val : SplitOddPrime D → ℕ) h)
  let mkFinsupp : (c.primeFactors → Bool) → (SplitOddPrime D →₀ ℤ) := fun ε ↦
    Finsupp.onFinset (c.primeFactors.attach.image toSplit)
      (fun q ↦ if hq : q.1 ∈ c.primeFactors then
        (if ε ⟨q.1, hq⟩ then (1 : ℤ) else -1) * (c.factorization q.1 : ℤ)
      else 0)
      (fun q hq_ne ↦ by
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        by_cases hq : q.1 ∈ c.primeFactors
        · exact ⟨q.1, hq, Subtype.ext rfl⟩
        · exfalso
          apply hq_ne
          simp only [hq, ↓reduceDIte])
  have hmkFinsupp_apply : ∀ (ε : c.primeFactors → Bool) (q : SplitOddPrime D),
      mkFinsupp ε q = if hq : q.1 ∈ c.primeFactors then
        (if ε ⟨q.1, hq⟩ then (1 : ℤ) else -1) * (c.factorization q.1 : ℤ)
      else 0 := fun _ _ ↦ Finsupp.onFinset_apply
  have hmkFinsupp_denom : ∀ ε : c.primeFactors → Bool,
      ((mkFinsupp ε).prod fun q e ↦ q.1 ^ e.natAbs) = c := by
    intro ε
    have hsup : (mkFinsupp ε).support = c.primeFactors.attach.image toSplit := by
      ext q
      simp only [Finsupp.mem_support_iff, hmkFinsupp_apply, ne_eq, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · intro hne
        by_cases hq : q.1 ∈ c.primeFactors
        · exact ⟨q.1, hq, Subtype.ext rfl⟩
        · simp only [hq, ↓reduceDIte, not_true_eq_false] at hne
      · rintro ⟨p, hp, rfl⟩
        dsimp [toSplit]
        simp only [hp, ↓reduceDIte]
        have hfac_ne : c.factorization p ≠ 0 :=
          Nat.ne_of_gt (((Nat.mem_primeFactors.mp hp).1.dvd_iff_one_le_factorization
            (by omega)).mp (Nat.mem_primeFactors.mp hp).2.1)
        split_ifs <;> simp [hfac_ne]
    rw [Finsupp.prod, hsup, Finset.prod_image (fun p₁ _ p₂ _ h ↦ htoSplit_inj h)]
    have hprod_attach :
        (∏ p ∈ c.primeFactors.attach,
          (toSplit p).1 ^ (mkFinsupp ε (toSplit p)).natAbs) =
        ∏ p ∈ c.primeFactors, p ^ c.factorization p := by
      rw [← Finset.prod_attach c.primeFactors (fun p ↦ p ^ c.factorization p)]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      dsimp [toSplit]
      rw [hmkFinsupp_apply]
      simp only [p.2, ↓reduceDIte]
      congr 1
      split_ifs <;> simp
    rw [hprod_attach, ← Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.prod_factorization_pow_eq_self (by omega : c ≠ 0)
  { toFun := fun ⟨u, ε⟩ ↦
      ⟨pellCircleMulEquiv D hD hsf hmod hC (u, Multiplicative.ofAdd (mkFinsupp ε)), by
        have hrepr := finsupp_prod_elemZeta_reduced_repr D hD hsf hC u (mkFinsupp ε)
        rw [hmkFinsupp_denom ε] at hrepr
        obtain ⟨a, b, _, hgcd, heq, hval⟩ := hrepr
        exact ⟨a, b, hgcd, heq, hval⟩⟩
    invFun := fun z ↦
      let fac := pellFactor D hD hsf hmod hC z.1
      ⟨fac.1, fun p ↦ decide (0 < fac.2 (toSplit p))⟩
    left_inv := by
      rintro ⟨u, ε⟩
      set z : PellCircle D :=
        pellCircleMulEquiv D hD hsf hmod hC (u, Multiplicative.ofAdd (mkFinsupp ε))
      have hspec := pellFactor_spec D hD hsf hmod hC z
      let u' : pellUnits D := (pellFactor D hD hsf hmod hC z).1
      let f' : SplitOddPrime D →₀ ℤ := (pellFactor D hD hsf hmod hC z).2
      have hmul_eq :
          pellCircleMulEquiv D hD hsf hmod hC (u', Multiplicative.ofAdd f') =
            pellCircleMulEquiv D hD hsf hmod hC (u, Multiplicative.ofAdd (mkFinsupp ε)) := by
        simp only [pellCircleMulEquiv_apply, toAdd_ofAdd, u', f']
        exact hspec.1.symm
      have hinj := (pellCircleMulEquiv D hD hsf hmod hC).injective hmul_eq
      have hu_eq : u' = u := congrArg Prod.fst hinj
      have hf_eq : f' = mkFinsupp ε :=
        Multiplicative.ofAdd.injective (congrArg Prod.snd hinj)
      refine Prod.ext (Subtype.ext (congrArg Subtype.val hu_eq)) (funext fun p ↦ ?_)
      change decide (0 < f' (toSplit p)) = ε p
      rw [hf_eq]
      dsimp [toSplit]
      rw [hmkFinsupp_apply]
      simp only [p.2, ↓reduceDIte, Subtype.eta]
      have hfac_pos : (0 : ℤ) < c.factorization p.1 := Nat.cast_pos.mpr
        (((Nat.mem_primeFactors.mp p.2).1.dvd_iff_one_le_factorization (by omega)).mp
          (Nat.mem_primeFactors.mp p.2).2.1)
      cases hε : ε p
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul,
          decide_eq_false_iff_not, not_lt]
        omega
      · simp only [↓reduceIte, one_mul, decide_eq_true_eq]
        exact hfac_pos
    right_inv := by
      rintro ⟨z, hz⟩
      apply Subtype.ext
      have hspec := pellFactor_spec D hD hsf hmod hC z
      let u' : pellUnits D := (pellFactor D hD hsf hmod hC z).1
      let f' : SplitOddPrime D →₀ ℤ := (pellFactor D hD hsf hmod hC z).2
      change pellCircleMulEquiv D hD hsf hmod hC
        (u', Multiplicative.ofAdd (mkFinsupp fun p ↦ decide (0 < f' (toSplit p)))) = z
      obtain ⟨a₀, b₀, hgcd₀, heq₀, hval₀⟩ := hz
      obtain ⟨a₁, b₁, c₁, hc₁_pos, hgcd₁, hval₁, hexp₁⟩ := hspec.2
      rw [hval₀] at hval₁
      have hre : (a₀ : ℚ) / c = (a₁ : ℚ) / c₁ := by
        simpa using congrArg QuadraticAlgebra.re hval₁
      have him : (b₀ : ℚ) / c = (b₁ : ℚ) / c₁ := by
        simpa using congrArg QuadraticAlgebra.im hval₁
      have hc_eq : c = c₁ :=
        (unique_reduced_rat_repr (by omega : 0 < c) hc₁_pos hgcd₀ hgcd₁ hre him).2.2
      have hf_eq : mkFinsupp (fun p ↦ decide (0 < f' (toSplit p))) = f' := by
        ext q
        rw [hmkFinsupp_apply (fun p ↦ decide (0 < f' (toSplit p))) q]
        have habs_q : (f' q).natAbs = c.factorization q.1 := by
          dsimp [f']
          rw [hexp₁ q, hc_eq]
        by_cases hq : q.1 ∈ c.primeFactors
        · simp only [hq, ↓reduceDIte]
          have hq_sub : toSplit ⟨q.1, hq⟩ = q := Subtype.ext rfl
          rw [hq_sub]
          have habs_int : |f' q| = (c.factorization q.1 : ℤ) := by
            rw [← Int.natCast_natAbs, habs_q]
          by_cases hpos : 0 < f' q
          · simp only [decide_eq_true hpos, ↓reduceIte, one_mul, abs_of_pos hpos] at habs_int ⊢
            exact habs_int.symm
          · have hneg : f' q < 0 := by
              have hne0 : f' q ≠ 0 := by
                intro h0
                rw [h0, abs_zero] at habs_int
                have hfac_pos : (0 : ℤ) < c.factorization q.1 := Nat.cast_pos.mpr
                  (((Nat.mem_primeFactors.mp hq).1.dvd_iff_one_le_factorization (by omega)).mp
                    (Nat.mem_primeFactors.mp hq).2.1)
                omega
              omega
            simp only [decide_eq_false hpos, Bool.false_eq_true, ↓reduceIte, Int.reduceNeg, neg_mul,
              one_mul, abs_of_neg hneg] at habs_int ⊢
            linarith
        · rw [dite_eq_right_iff.mpr fun hq' ↦ absurd hq' hq]
          have hfac0 : c.factorization q.1 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd (fun hdvd ↦
              hq (Nat.mem_primeFactors.mpr ⟨q.2.1, hdvd, by omega⟩))
          rw [hfac0, Int.natAbs_eq_zero] at habs_q
          exact habs_q.symm
      simp only [pellCircleMulEquiv_apply, toAdd_ofAdd, hf_eq, u', f']
      exact hspec.1.symm }

/-- **Cardinality formula in Theorem 4.1 (`thm:numsols`)**: for `1 < D` squarefree with
`-D ≡ 2, 3 (mod 4)`, elementary-$2$ class group `C(-4D)`, and odd `c > 1` whose `k` prime
factors all satisfy `legendreSym p (-D) = 1`, there are `2 ^ (k - 1)` normalized solutions
`(a, b, c)` to `x^2 + D y^2 = z^2`. -/
theorem natCard_normalizedSolutionsFor_eq_two_pow (D c : ℕ) [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD : 1 < D) (hsf : Squarefree D)
    (hmod : (-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)))
    (hc : 1 < c) (hc_odd : Odd c)
    (hleg : ∀ p ∈ c.primeFactors, ∀ [Fact p.Prime], legendreSym p (-(D : ℤ)) = 1) :
    Nat.card (normalizedSolutionsFor D c) = 2 ^ (c.primeFactors.card - 1) := by
  have hcard1 :
      4 * Nat.card (normalizedSolutionsFor D c) = Nat.card (pellCircleFiber D c) := by
    have heq := Nat.card_congr (boolProdNormalizedSolutionsEquivFiber hsf hc)
    rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool] at heq
    linarith
  have hcard2 :
      Nat.card (pellCircleFiber D c) = 2 ^ (c.primeFactors.card + 1) := by
    have heq := Nat.card_congr
      (pellUnitsProdSignsEquivFiber D c hD hsf hmod hC hc hc_odd hleg)
    rw [Nat.card_prod, natCard_pellUnits_eq_two hD, Nat.card_fun,
      Nat.card_eq_fintype_card, Fintype.card_bool,
      Nat.card_eq_fintype_card, Fintype.card_coe] at heq
    rw [← heq, pow_succ']
  have hk_pos : 1 ≤ c.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hc)
  have hpow : 2 ^ (c.primeFactors.card + 1) = 4 * 2 ^ (c.primeFactors.card - 1) := by
    have hexp : c.primeFactors.card + 1 = 2 + (c.primeFactors.card - 1) := by omega
    rw [hexp, pow_add]
    norm_num
  omega

/-- **Theorem 4.1 (`thm:numsols`, form class group version)**: suppose `1 < D` is squarefree,
`-D ≡ 2, 3 (mod 4)`, `C(-4D)` is an elementary `2`-group, and `1 < c`. Then a normalized solution
`(a, b, c)` exists if and only if `c` is odd and every `p ∈ c.primeFactors` satisfies
`legendreSym p (-D) = 1`; moreover, in that case there are `2 ^ (c.primeFactors.card - 1)`
normalized solutions `(a, b, c)`, and `0` otherwise. -/
theorem theorem_numsols_posDefProperClass (D c : ℕ) [NeZero D] [NeZero (4 * D)]
    [Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)]
    (hD : 1 < D) (hsf : Squarefree D)
    (hmod : (-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3)
    (hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)))
    (hc : 1 < c) :
    ((∃ a b : ℕ, IsNormalizedSolution D a b c) ↔
      Odd c ∧ ∀ p ∈ c.primeFactors, ∀ [Fact p.Prime], legendreSym p (-(D : ℤ)) = 1) ∧
    (∀ (_ : Odd c)
      (_ : ∀ p ∈ c.primeFactors, ∀ [Fact p.Prime], legendreSym p (-(D : ℤ)) = 1),
      Nat.card (normalizedSolutionsFor D c) = 2 ^ (c.primeFactors.card - 1)) ∧
    ((¬ (Odd c ∧ ∀ p ∈ c.primeFactors, ∀ [Fact p.Prime], legendreSym p (-(D : ℤ)) = 1)) →
      Nat.card (normalizedSolutionsFor D c) = 0) := by
  refine ⟨?_, fun hc_odd hleg ↦
    natCard_normalizedSolutionsFor_eq_two_pow D c hD hsf hmod hC hc hc_odd hleg, fun hnot ↦ ?_⟩
  · constructor
    · rintro ⟨a, b, hsol⟩
      refine ⟨odd_c_of_isNormalizedSolution hmod hsol, fun p hp _ ↦ ?_⟩
      obtain ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
      exact legendreSym_eq_one_of_isNormalizedSolution hsf hsol hp_prime hp_dvd
    · rintro ⟨hc_odd, hleg⟩
      exact exists_isNormalizedSolution_of_forall_legendreSym D hc hc_odd hC hleg
  · by_cases hc_odd : Odd c
    · push Not at hnot
      obtain ⟨p, hp, _, hleg_ne⟩ := hnot hc_odd
      rw [normalizedSolutionsFor_eq_empty_of_not_legendreSym hsf hp hleg_ne, Nat.card_eq_zero]
      exact Or.inl (Set.isEmpty_coe_sort.mpr rfl)
    · rw [normalizedSolutionsFor_eq_empty_of_even hmod (Nat.not_odd_iff_even.mp hc_odd),
        Nat.card_eq_zero]
      exact Or.inl (Set.isEmpty_coe_sort.mpr rfl)

/-- **Theorem 4.1 (`thm:numsols`, ideal class group version)**: restated with the hypothesis
that `ClassGroup (𝓞 ℚ[√(-D)])` is a free `ℤ / 2ℤ`-module (`IsElemTwoGroup`). -/
theorem theorem_numsols_classGroup (D c : ℕ) [NeZero D]
    (hD : 1 < D) (hsf : Squarefree D)
    (hmod : (-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3)
    (hCl : IsElemTwoGroup (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0))))
    (hc : 1 < c) :
    ((∃ a b : ℕ, IsNormalizedSolution D a b c) ↔
      Odd c ∧ ∀ p ∈ c.primeFactors, ∀ [Fact p.Prime], legendreSym p (-(D : ℤ)) = 1) ∧
    (∀ (_ : Odd c)
      (_ : ∀ p ∈ c.primeFactors, ∀ [Fact p.Prime], legendreSym p (-(D : ℤ)) = 1),
      Nat.card (normalizedSolutionsFor D c) = 2 ^ (c.primeFactors.card - 1)) ∧
    ((¬ (Odd c ∧ ∀ p ∈ c.primeFactors, ∀ [Fact p.Prime], legendreSym p (-(D : ℤ)) = 1)) →
      Nat.card (normalizedSolutionsFor D c) = 0) := by
  have : NeZero (4 * D) := ⟨by have := NeZero.ne D; omega⟩
  have : Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1) :=
    ⟨Or.inl (by omega)⟩
  have hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)) :=
    (isElemTwoGroup_classGroup_iff_posDefProperClass D hsf hmod).mp hCl
  exact theorem_numsols_posDefProperClass D c hD hsf hmod hC hc

/-- **Theorem 1.2 (`thm:mainresult`)**: for squarefree `1 < D` with `-D ≡ 2, 3 (mod 4)` such
that the class group of `ℚ[√(-D)]` is a free `ℤ / 2ℤ`-module, `G_D(ℚ) ≃* U × ⨁_{q ∈ S} ℤ`
with `|U| = 2`, and for every `c > 1` there are `2 ^ (k - 1)` normalized solutions `(a, b, c)`
when `c = p₁^{n₁} ⋯ p_k^{n_k}` is odd with `legendreSym p_i (-D) = 1` for all `i`, and `0`
otherwise. -/
theorem theorem_mainresult (D : ℕ) [NeZero D]
    (hD : 1 < D) (hsf : Squarefree D)
    (hmod : (-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3)
    (hCl : IsElemTwoGroup (ClassGroup (𝓞 (QuadraticAlgebra ℚ ((-D : ℤ) : ℚ) 0)))) :
    Nonempty (pellUnits D × Multiplicative (SplitOddPrime D →₀ ℤ) ≃* PellCircle D) ∧
    Nat.card (pellUnits D) = 2 ∧
    ∀ c : ℕ, 1 < c →
      ((∃ a b : ℕ, IsNormalizedSolution D a b c) ↔
        Odd c ∧ ∀ p ∈ c.primeFactors, ∀ [Fact p.Prime], legendreSym p (-(D : ℤ)) = 1) ∧
      (∀ (_ : Odd c)
        (_ : ∀ p ∈ c.primeFactors, ∀ [Fact p.Prime], legendreSym p (-(D : ℤ)) = 1),
        Nat.card (normalizedSolutionsFor D c) = 2 ^ (c.primeFactors.card - 1)) ∧
      ((¬ (Odd c ∧ ∀ p ∈ c.primeFactors, ∀ [Fact p.Prime], legendreSym p (-(D : ℤ)) = 1)) →
        Nat.card (normalizedSolutionsFor D c) = 0) := by
  have : NeZero (4 * D) := ⟨by have := NeZero.ne D; omega⟩
  have : Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1) :=
    ⟨Or.inl (by omega)⟩
  have hC : IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)) :=
    (isElemTwoGroup_classGroup_iff_posDefProperClass D hsf hmod).mp hCl
  exact ⟨⟨pellCircleMulEquiv D hD hsf hmod hC⟩, natCard_pellUnits_eq_two hD,
    fun c hc ↦ theorem_numsols_posDefProperClass D c hD hsf hmod hC hc⟩

/-! ### Remarks 4.1 (`rek: evenc`) and 4.2 (`rek: D=1`) -/

/-- **Remark 4.1 (`rek: evenc`)**: when `-D ≡ 1 (mod 4)` (e.g., `D = 3`), normalized solutions
`(a, b, c)` with `c` even can exist: `(1, 1, 2)` is a normalized solution for `D = 3`. -/
theorem remark_even_c_when_negD_mod_four_eq_one :
    (-(3 : ℤ)) % 4 = 1 ∧ IsNormalizedSolution 3 1 1 2 ∧ Even 2 := by
  refine ⟨by norm_num, ?_, by decide⟩
  rw [isNormalizedSolution_iff]
  decide

/-- **Remark 4.2 (`rek: D=1`)**: when `D = 1`, the unit group `pellUnits 1` (`{±1, ±i}`) has
cardinality `4`, and the symmetry `(a, b, c) ↔ (b, a, c)` produces distinct positive coprime
triples `(3, 4, 5)` and `(4, 3, 5)` with the same hypotenuse `5`. -/
theorem remark_D_eq_one_units_and_symmetry :
    Nat.card (pellUnits 1) = 4 ∧
    IsNormalizedSolution 1 3 4 5 ∧
    IsNormalizedSolution 1 4 3 5 ∧
    ((3, 4) : ℕ × ℕ) ≠ (4, 3) := by
  let iUnit : PellCircle 1 := ⟨⟨0, 1⟩, by rw [mem_pellCircle_iff]; norm_num⟩
  let miUnit : PellCircle 1 := ⟨⟨0, -1⟩, by rw [mem_pellCircle_iff]; norm_num⟩
  have hne_m1_1 : (-1 : PellCircle 1) ≠ 1 := by
    intro h
    have hre := congrArg (fun w : PellCircle 1 ↦ w.1.re) h
    change (-1 : ℚ) = 1 at hre
    norm_num at hre
  have hne_i_1 : iUnit ≠ 1 := by
    intro h
    have hre := congrArg (fun w : PellCircle 1 ↦ w.1.re) h
    change (0 : ℚ) = 1 at hre
    norm_num at hre
  have hne_i_m1 : iUnit ≠ -1 := by
    intro h
    have hre := congrArg (fun w : PellCircle 1 ↦ w.1.re) h
    change (0 : ℚ) = -1 at hre
    norm_num at hre
  have hne_mi_1 : miUnit ≠ 1 := by
    intro h
    have hre := congrArg (fun w : PellCircle 1 ↦ w.1.re) h
    change (0 : ℚ) = 1 at hre
    norm_num at hre
  have hne_mi_m1 : miUnit ≠ -1 := by
    intro h
    have hre := congrArg (fun w : PellCircle 1 ↦ w.1.re) h
    change (0 : ℚ) = -1 at hre
    norm_num at hre
  have hne_mi_i : miUnit ≠ iUnit := by
    intro h
    have him := congrArg (fun w : PellCircle 1 ↦ w.1.im) h
    change (-1 : ℚ) = 1 at him
    norm_num at him
  have hunit_equiv : pellUnits 1 ≃ Bool × Bool :=
    { toFun := fun u ↦
        if _ : u.1 = 1 then (true, true)
        else if _ : u.1 = -1 then (false, true)
        else if _ : u.1 = iUnit then (true, false)
        else (false, false)
      invFun := fun p ↦
        match p with
        | (true, true) => ⟨1, (pellUnits 1).one_mem⟩
        | (false, true) => ⟨-1, (mem_pellUnits_one_iff (-1)).mpr (Or.inr (Or.inl rfl))⟩
        | (true, false) => ⟨iUnit, (mem_pellUnits_one_iff iUnit).mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
        | (false, false) =>
            ⟨miUnit, (mem_pellUnits_one_iff miUnit).mpr (Or.inr (Or.inr (Or.inr rfl)))⟩
      left_inv := fun u ↦ by
        rcases (mem_pellUnits_one_iff u.1).mp u.2 with h1 | hm1 | hi | hmi
        · apply Subtype.ext
          simp only [h1, ↓reduceDIte]
        · apply Subtype.ext
          simp only [hm1, hne_m1_1, ↓reduceDIte]
        · change u.1 = iUnit at hi
          apply Subtype.ext
          simp only [hi, hne_i_1, hne_i_m1, ↓reduceDIte]
        · change u.1 = miUnit at hmi
          apply Subtype.ext
          simp only [hmi, hne_mi_1, hne_mi_m1, hne_mi_i, ↓reduceDIte]
      right_inv := fun p ↦ by
        rcases p with ⟨_ | _, _ | _⟩
        · simp only [hne_mi_1, hne_mi_m1, hne_mi_i, ↓reduceDIte]
        · simp only [hne_m1_1, ↓reduceDIte]
        · simp only [hne_i_1, hne_i_m1, ↓reduceDIte]
        · simp only [↓reduceDIte] }
  refine ⟨?_, by rw [isNormalizedSolution_iff]; decide,
    by rw [isNormalizedSolution_iff]; decide, by decide⟩
  rw [Nat.card_congr hunit_equiv, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool]

/-! ### Section 5.1 Examples -/

/-- The class number `Nat.card (PosDefProperClass n)` equals the number of primitive reduced
binary quadratic forms `(TauCeti.primitiveReducedForms n).card`. -/
theorem natCard_posDefProperClass_eq_card_primitiveReducedForms (n : ℕ) [NeZero n] :
    Nat.card (TauCeti.BinaryQuadraticForm.PosDefProperClass n) =
      (TauCeti.primitiveReducedForms n).card := by
  rw [← Nat.card_congr
    (Equiv.ofBijective _
      TauCeti.BinaryQuadraticForm.posDefProperClass_mk_primitiveReducedForms_bijective)]
  simp

/-- Computable list of integer pairs `(a, b)` with `aLo ≤ a < aHi` and `-a ≤ b ≤ a`. -/
private def reducedSearchPairs (aLo aHi : ℕ) : List (ℤ × ℤ) :=
  (List.range' aLo (aHi - aLo)).flatMap fun a ↦
    (List.range (2 * a + 1)).map fun k : ℕ ↦ (Int.ofNat a, Int.ofNat k - Int.ofNat a)

/-- Membership in `reducedSearchPairs aLo aHi` for integers `(a, b)` with `aLo ≤ a < aHi` and
`-a ≤ b ≤ a`. -/
private theorem mem_reducedSearchPairs {aLo aHi : ℕ} {a b : ℤ}
    (ha_lo : (aLo : ℤ) ≤ a) (ha_hi : a < (aHi : ℤ)) (hb_lo : -a ≤ b) (hb_hi : b ≤ a) :
    (a, b) ∈ reducedSearchPairs aLo aHi := by
  rw [reducedSearchPairs, List.mem_flatMap]
  have hlt : (b + a).toNat < 2 * a.natAbs + 1 := by omega
  have hmem : (Int.ofNat a.natAbs, Int.ofNat (b + a).toNat - Int.ofNat a.natAbs) ∈
      (List.range (2 * a.natAbs + 1)).map
        fun k : ℕ ↦ (Int.ofNat a.natAbs, Int.ofNat k - Int.ofNat a.natAbs) :=
    List.mem_map_of_mem (List.mem_range.mpr hlt)
  have heq_pair : (Int.ofNat a.natAbs, Int.ofNat (b + a).toNat - Int.ofNat a.natAbs) = (a, b) := by
    ext <;> dsimp only <;> simp only [Int.ofNat_eq_natCast] <;> omega
  rw [heq_pair] at hmem
  exact ⟨a.natAbs,
    List.mem_range'.mpr
      (⟨a.natAbs - aLo, by omega, by omega⟩ : ∃ i < aHi - aLo, a.natAbs = aLo + 1 * i),
    hmem⟩

/-- Computable Boolean check that every triple `(a, b, c)` in `L` is a primitive reduced
binary quadratic form of discriminant `-4 * D`. -/
private def checkReducedList (D : ℕ) (L : List (ℤ × ℤ × ℤ)) : Bool :=
  L.all fun t ↦
    decide (t.2.1 ^ 2 - 4 * t.1 * t.2.2 = -(4 * (D : ℤ)) ∧
      |t.2.1| ≤ t.1 ∧ t.1 ≤ t.2.2 ∧ (|t.2.1| = t.1 ∨ t.1 = t.2.2 → 0 ≤ t.2.1) ∧
      Int.gcd t.1 (Int.gcd t.2.1 t.2.2) = 1)

/-- Soundness of `checkReducedList`. -/
private theorem checkReducedList_sound {D : ℕ} {L : List (ℤ × ℤ × ℤ)}
    (h : checkReducedList D L = true) :
    ∀ t ∈ L,
      (⟨t.1, t.2.1, t.2.2⟩ : TauCeti.BinaryQuadraticForm ℤ).discrim = -(4 * (D : ℤ)) ∧
      TauCeti.IsReducedForm ⟨t.1, t.2.1, t.2.2⟩ ∧
      (⟨t.1, t.2.1, t.2.2⟩ : TauCeti.BinaryQuadraticForm ℤ).IsPrimitive := by
  intro t ht
  have hdec := of_decide_eq_true (List.all_eq_true.mp h t ht)
  simp only [TauCeti.BinaryQuadraticForm.discrim_def, discrim,
    TauCeti.isReducedForm_iff, TauCeti.BinaryQuadraticForm.isPrimitive_iff,
    TauCeti.BinaryQuadraticForm.content_def]
  exact ⟨hdec.1, ⟨hdec.2.1, hdec.2.2.1, hdec.2.2.2.1⟩, hdec.2.2.2.2⟩

/-- Computable Boolean check that every triple `(a, b, c)` in `L` satisfies the ambiguous
boundary condition `b = 0 ∨ b = a ∨ a = c`. -/
private def checkAmbiguousList (L : List (ℤ × ℤ × ℤ)) : Bool :=
  L.all fun t ↦ decide (t.2.1 = 0 ∨ t.2.1 = t.1 ∨ t.1 = t.2.2)

/-- Soundness of `checkAmbiguousList`. -/
private theorem checkAmbiguousList_sound {L : List (ℤ × ℤ × ℤ)}
    (h : checkAmbiguousList L = true) :
    ∀ t ∈ L, TauCeti.IsAmbiguousBoundary ⟨t.1, t.2.1, t.2.2⟩ := by
  intro t ht
  have hdec := of_decide_eq_true (List.all_eq_true.mp h t ht)
  rw [TauCeti.isAmbiguousBoundary_iff]
  exact hdec

/-- Computable Boolean check that every candidate `(a, b) ∈ pairs` yielding a primitive reduced
form of discriminant `-4 * D` appears in `L`. -/
private def checkReducedCandidates (D : ℕ) (pairs : List (ℤ × ℤ))
    (L : List (ℤ × ℤ × ℤ)) : Bool :=
  pairs.all fun p ↦
    let a := p.1
    let b := p.2
    let num := b ^ 2 + 4 * (D : ℤ)
    let c := num / (4 * a)
    !(decide (4 * a ∣ num) && decide (-a ≤ b) && decide (b ≤ a) && decide (a ≤ c) &&
      decide (|b| = a ∨ a = c → 0 ≤ b) && decide (Int.gcd a (Int.gcd b c) = 1)) ||
      L.contains (a, b, c)

/-- Characterizes `TauCeti.primitiveReducedForms (4 * D)` by a finite search list `pairs` covering
all `(a, b)` with `0 < a`, `3 * a^2 ≤ 4 * D`, `-a ≤ b ≤ a`, and a computable list `L` of reduced
primitive coefficient triples `(a, b, c)`. -/
private theorem primitiveReducedForms_four_mul_eq_map_toFinset (D : ℕ) [NeZero D]
    (pairs : List (ℤ × ℤ))
    (hcover : ∀ a b : ℤ, 0 < a → 3 * a ^ 2 ≤ 4 * (D : ℤ) → -a ≤ b → b ≤ a → (a, b) ∈ pairs)
    (L : List (ℤ × ℤ × ℤ))
    (hL_sub : checkReducedList D L = true)
    (hbox : checkReducedCandidates D pairs L = true) :
    TauCeti.primitiveReducedForms (4 * D) =
      L.toFinset.map ⟨fun t ↦ ⟨t.1, t.2.1, t.2.2⟩, fun t₁ t₂ h ↦ by
        rcases t₁ with ⟨a₁, b₁, c₁⟩
        rcases t₂ with ⟨a₂, b₂, c₂⟩
        cases h
        rfl⟩ := by
  have h4D : 4 * D ≠ 0 := by have := NeZero.ne D; omega
  have hD_pos : (0 : ℤ) < D := Nat.cast_pos.mpr (NeZero.pos D)
  ext f
  rw [TauCeti.mem_primitiveReducedForms h4D, Finset.mem_map]
  constructor
  · rintro ⟨hd, hred, hprim⟩
    obtain ⟨a, b, c⟩ := f
    simp only [TauCeti.BinaryQuadraticForm.discrim_def, discrim,
      TauCeti.isReducedForm_iff, TauCeti.BinaryQuadraticForm.isPrimitive_iff,
      TauCeti.BinaryQuadraticForm.content_def, Nat.cast_mul, Nat.cast_ofNat] at hd hred hprim
    obtain ⟨hba, hac, hsign⟩ := hred
    have ha_pos : 0 < a := by nlinarith [sq_abs b, abs_nonneg b]
    have h3a2 : 3 * a ^ 2 ≤ 4 * (D : ℤ) := by
      have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith [sq_abs b, abs_nonneg b]
      have hac' : 4 * a ^ 2 ≤ 4 * a * c := by nlinarith
      linarith
    have hc_eq : c = (b ^ 2 + 4 * (D : ℤ)) / (4 * a) := by
      have hnum : b ^ 2 + 4 * (D : ℤ) = c * (4 * a) := by linarith
      rw [hnum, Int.mul_ediv_cancel _ (by omega)]
    have hdvd : (4 * a) ∣ (b ^ 2 + 4 * (D : ℤ)) := ⟨c, by linarith⟩
    have hmem_pairs : (a, b) ∈ pairs :=
      hcover a b ha_pos h3a2 (abs_le.mp hba).1 (abs_le.mp hba).2
    have hstep := List.all_eq_true.mp hbox (a, b) hmem_pairs
    dsimp only [checkReducedCandidates] at hstep
    rw [Bool.or_eq_true, Bool.not_eq_true'] at hstep
    rcases hstep with hfalse | hcont
    · exfalso
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hfalse
      have hac' : a ≤ (b ^ 2 + 4 * (D : ℤ)) / (4 * a) := by simpa [← hc_eq] using hac
      have hsign' : |b| = a ∨ a = (b ^ 2 + 4 * (D : ℤ)) / (4 * a) → 0 ≤ b := by
        simpa [← hc_eq] using hsign
      have hprim' : Int.gcd a (Int.gcd b ((b ^ 2 + 4 * (D : ℤ)) / (4 * a))) = 1 := by
        simpa [← hc_eq] using hprim
      rcases hfalse with (((((h1 | h2) | h3) | h4) | h5) | h6)
      · exact h1 hdvd
      · exact h2 (abs_le.mp hba).1
      · exact h3 (abs_le.mp hba).2
      · exact h4 hac'
      · exact h5 hsign'
      · exact h6 hprim'
    · refine ⟨(a, b, c), List.mem_toFinset.mpr ?_, rfl⟩
      rw [hc_eq]
      exact List.contains_iff_mem.mp hcont
  · rintro ⟨t, ht, rfl⟩
    exact checkReducedList_sound hL_sub t (List.mem_toFinset.mp ht)

/-- **Section 5.1, Item 1**: for `D ∈ {1, 2, 5, 6, 10, 13, 22, 37, 58}`, `D` is squarefree with
`-D ≡ 2, 3 (mod 4)`, `|C(-4D)| ≤ 2`, and `C(-4D)` is an elementary `2`-group. -/
theorem example_small_classNumber_le_two :
    ∀ D ∈ ([1, 2, 5, 6, 10, 13, 22, 37, 58] : List ℕ),
      ∃ (_ : NeZero (4 * D))
        (_ : Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)),
        Squarefree D ∧
        ((-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3) ∧
        Nat.card (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)) ≤ 2 ∧
        IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)) := by
  intro D hD_mem
  have hcase : ∀ (D B : ℕ) (L : List (ℤ × ℤ × ℤ)),
      NeZero D → NeZero (4 * D) →
      Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1) →
      Squarefree D → ((-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3) →
      4 * D < 3 * (B + 1) ^ 2 →
      checkReducedList D L = true →
      checkReducedCandidates D (reducedSearchPairs 1 (B + 1)) L = true →
      L.length ≤ 2 →
      ∃ (_ : NeZero (4 * D))
        (_ : Fact ((-((4 * D : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * D : ℕ) : ℤ)) % 4 = 1)),
        Squarefree D ∧
        ((-(D : ℤ)) % 4 = 2 ∨ (-(D : ℤ)) % 4 = 3) ∧
        Nat.card (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)) ≤ 2 ∧
        IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)) := by
    intro D B L hDz hnz hfact hsf hmod hB hL_sub hbox hLlen
    have hcover : ∀ a b : ℤ, 0 < a → 3 * a ^ 2 ≤ 4 * (D : ℤ) → -a ≤ b → b ≤ a →
        (a, b) ∈ reducedSearchPairs 1 (B + 1) := by
      intro a b ha h3a2 hba1 hba2
      have hB_Z : 4 * (D : ℤ) < 3 * ((B : ℤ) + 1) ^ 2 := by exact_mod_cast hB
      have ha_le : a ≤ (B : ℤ) := by nlinarith
      exact mem_reducedSearchPairs (by exact_mod_cast ha) (by push_cast; omega) hba1 hba2
    have hS_eq := primitiveReducedForms_four_mul_eq_map_toFinset D (reducedSearchPairs 1 (B + 1))
      hcover L hL_sub hbox
    have hcard_le : (TauCeti.primitiveReducedForms (4 * D)).card ≤ 2 := by
      rw [hS_eq, Finset.card_map]
      exact (List.toFinset_card_le L).trans hLlen
    have hcard' : Nat.card (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * D)) ≤ 2 := by
      rwa [natCard_posDefProperClass_eq_card_primitiveReducedForms]
    exact ⟨hnz, hfact, hsf, hmod, hcard', isElemTwoGroup_of_natCard_le_two hcard'⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hD_mem
  rcases hD_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hcase 1 1 [(1, 0, 1)] ⟨by decide⟩ ⟨by decide⟩ ⟨Or.inl (by decide)⟩
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hcase 2 1 [(1, 0, 2)] ⟨by decide⟩ ⟨by decide⟩ ⟨Or.inl (by decide)⟩
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hcase 5 2 [(1, 0, 5), (2, 2, 3)] ⟨by decide⟩ ⟨by decide⟩ ⟨Or.inl (by decide)⟩
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hcase 6 2 [(1, 0, 6), (2, 0, 3)] ⟨by decide⟩ ⟨by decide⟩ ⟨Or.inl (by decide)⟩
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hcase 10 3 [(1, 0, 10), (2, 0, 5)] ⟨by decide⟩ ⟨by decide⟩ ⟨Or.inl (by decide)⟩
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hcase 13 4 [(1, 0, 13), (2, 2, 7)] ⟨by decide⟩ ⟨by decide⟩ ⟨Or.inl (by decide)⟩
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hcase 22 5 [(1, 0, 22), (2, 0, 11)] ⟨by decide⟩ ⟨by decide⟩ ⟨Or.inl (by decide)⟩
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hcase 37 7 [(1, 0, 37), (2, 2, 19)] ⟨by decide⟩ ⟨by decide⟩ ⟨Or.inl (by decide)⟩
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hcase 58 8 [(1, 0, 58), (2, 0, 29)] ⟨by decide⟩ ⟨by decide⟩ ⟨Or.inl (by decide)⟩
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Section 5.1, Item 2**: for `D = 210`, `|C(-4 · 210)| = 8 > 2` yet every primitive reduced
form is ambiguous, so `C(-840)` is a free `ℤ / 2ℤ`-module of rank `3`. -/
theorem example_D_210_elemTwoGroup_card_eight :
    ∃ (_ : NeZero (4 * 210))
      (_ : Fact ((-((4 * 210 : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * 210 : ℕ) : ℤ)) % 4 = 1)),
      Squarefree 210 ∧
      (-(210 : ℤ)) % 4 = 2 ∧
      Nat.card (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * 210)) = 8 ∧
      IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * 210)) := by
  have hnz : NeZero (4 * 210) := ⟨by decide⟩
  have hfact : Fact ((-((4 * 210 : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * 210 : ℕ) : ℤ)) % 4 = 1) :=
    ⟨Or.inl (by decide)⟩
  let L210 : List (ℤ × ℤ × ℤ) :=
    [(1, 0, 210), (2, 0, 105), (3, 0, 70), (5, 0, 42),
     (6, 0, 35), (7, 0, 30), (10, 0, 21), (14, 0, 15)]
  let P210 := reducedSearchPairs 1 9 ++ reducedSearchPairs 9 17
  have hbox1 : checkReducedCandidates 210 (reducedSearchPairs 1 9) L210 = true := by decide
  have hbox2 : checkReducedCandidates 210 (reducedSearchPairs 9 17) L210 = true := by decide
  have hS210 := primitiveReducedForms_four_mul_eq_map_toFinset 210 P210
    (fun a b ha h3a2 hba1 hba2 ↦ by
      norm_num at h3a2
      have ha16 : a ≤ 16 := by nlinarith
      rw [List.mem_append]
      by_cases ha9 : a < 9
      · exact Or.inl (mem_reducedSearchPairs (by exact_mod_cast ha) ha9 hba1 hba2)
      · exact Or.inr (mem_reducedSearchPairs (by omega) (by omega) hba1 hba2))
    L210 (by decide)
    (by
      dsimp only [checkReducedCandidates, P210] at hbox1 hbox2 ⊢
      rw [List.all_append, hbox1, hbox2, Bool.and_self])
  refine ⟨hnz, hfact, by decide +kernel, by decide, ?_, ?_⟩
  · rw [natCard_posDefProperClass_eq_card_primitiveReducedForms, hS210, Finset.card_map,
      List.toFinset_card_of_nodup (by decide)]
    decide
  · rw [isElemTwoGroup_posDefProperClass_iff_ambiguous, hS210]
    rintro f hf
    rcases Finset.mem_map.mp hf with ⟨t, ht, rfl⟩
    exact checkAmbiguousList_sound (by decide : checkAmbiguousList L210 = true) t
      (List.mem_toFinset.mp ht)

/-- **Section 5.1, Items 3 & 4**: for `D = 26`, `|C(-104)| = 6` (not a power of `2`, so `C(-104)`
is not an elementary `2`-group), and although `legendreSym 5 (-26) = 1`, the equation
`x^2 + 26 y^2 = 5^2` has no normalized solution `(a, b, 5)`. -/
theorem example_D_26_not_elemTwoGroup_and_no_sol_five :
    ∃ (_ : NeZero (4 * 26))
      (_ : Fact ((-((4 * 26 : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * 26 : ℕ) : ℤ)) % 4 = 1))
      (_ : Fact (Nat.Prime 5)),
      Squarefree 26 ∧
      (-(26 : ℤ)) % 4 = 2 ∧
      Nat.card (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * 26)) = 6 ∧
      ¬ IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * 26)) ∧
      legendreSym 5 (-(26 : ℤ)) = 1 ∧
      ∀ a b : ℕ, ¬ IsNormalizedSolution 26 a b 5 := by
  have hnz : NeZero (4 * 26) := ⟨by decide⟩
  have hfact : Fact ((-((4 * 26 : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * 26 : ℕ) : ℤ)) % 4 = 1) :=
    ⟨Or.inl (by decide)⟩
  let L26 : List (ℤ × ℤ × ℤ) :=
    [(1, 0, 26), (2, 0, 13), (3, 2, 9), (3, -2, 9), (5, 4, 6), (5, -4, 6)]
  have hS26 := primitiveReducedForms_four_mul_eq_map_toFinset 26 (reducedSearchPairs 1 6)
    (fun a b ha h3a2 hba1 hba2 ↦ by
      norm_num at h3a2
      have ha5 : a ≤ 5 := by nlinarith
      exact mem_reducedSearchPairs (by exact_mod_cast ha) (by omega) hba1 hba2)
    L26 (by decide) (by decide)
  have hne0 : (-(26 : ℤ) : ZMod 5) ≠ 0 := by decide
  have hsq : IsSquare (-(26 : ℤ) : ZMod 5) := ⟨2, by decide⟩
  have hleg5 : ∀ [Fact (Nat.Prime 5)], legendreSym 5 (-(26 : ℤ)) = 1 := by
    intro _
    rw [legendreSym.eq_one_iff 5 hne0]
    exact hsq
  have hprime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨hnz, hfact, hprime5, by decide +kernel, by decide, ?_, ?_, hleg5, ?_⟩
  · rw [natCard_posDefProperClass_eq_card_primitiveReducedForms, hS26, Finset.card_map,
      List.toFinset_card_of_nodup (by decide)]
    decide
  · rw [isElemTwoGroup_posDefProperClass_iff_ambiguous, hS26]
    intro hall
    have hmem : (⟨3, 2, 9⟩ : TauCeti.BinaryQuadraticForm ℤ) ∈
        L26.toFinset.map ⟨fun t ↦ ⟨t.1, t.2.1, t.2.2⟩, fun t₁ t₂ h ↦ by
          rcases t₁ with ⟨a₁, b₁, c₁⟩; rcases t₂ with ⟨a₂, b₂, c₂⟩; cases h; rfl⟩ :=
      Finset.mem_map.mpr ⟨(3, 2, 9), List.mem_toFinset.mpr (by decide), rfl⟩
    have hamb := hall _ hmem
    rw [TauCeti.isAmbiguousBoundary_iff] at hamb
    norm_num at hamb
  · intro a b hsol
    have hb1 : 1 ≤ b := hsol.2.1
    have heq : a ^ 2 + 26 * b ^ 2 = 25 := hsol.2.2.2.1
    nlinarith

/-- **Section 5.1, Item 3**: for `D = 34`, `|C(-136)| = 4 = 2^2`, yet `C(-136)` is cyclic of
order `4` (not an elementary `2`-group) because it contains the non-ambiguous primitive reduced
form `[5, 2, 7]`. -/
theorem example_D_34_card_four_not_elemTwoGroup :
    ∃ (_ : NeZero (4 * 34))
      (_ : Fact ((-((4 * 34 : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * 34 : ℕ) : ℤ)) % 4 = 1)),
      Squarefree 34 ∧
      (-(34 : ℤ)) % 4 = 2 ∧
      Nat.card (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * 34)) = 4 ∧
      ¬ IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * 34)) ∧
      ∃ g : TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * 34), orderOf g = 4 := by
  have hnz : NeZero (4 * 34) := ⟨by decide⟩
  have hfact : Fact ((-((4 * 34 : ℕ) : ℤ)) % 4 = 0 ∨ (-((4 * 34 : ℕ) : ℤ)) % 4 = 1) :=
    ⟨Or.inl (by decide)⟩
  let L34 : List (ℤ × ℤ × ℤ) := [(1, 0, 34), (2, 0, 17), (5, 2, 7), (5, -2, 7)]
  have hS34 := primitiveReducedForms_four_mul_eq_map_toFinset 34 (reducedSearchPairs 1 7)
    (fun a b ha h3a2 hba1 hba2 ↦ by
      norm_num at h3a2
      have ha6 : a ≤ 6 := by nlinarith
      exact mem_reducedSearchPairs (by exact_mod_cast ha) (by omega) hba1 hba2)
    L34 (by decide) (by decide)
  have hcard : Nat.card (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * 34)) = 4 := by
    rw [natCard_posDefProperClass_eq_card_primitiveReducedForms, hS34, Finset.card_map,
      List.toFinset_card_of_nodup (by decide)]
    decide
  have hnot_elem : ¬ IsElemTwoGroup (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * 34)) := by
    rw [isElemTwoGroup_posDefProperClass_iff_ambiguous, hS34]
    intro hall
    have hmem : (⟨5, 2, 7⟩ : TauCeti.BinaryQuadraticForm ℤ) ∈
        L34.toFinset.map ⟨fun t ↦ ⟨t.1, t.2.1, t.2.2⟩, fun t₁ t₂ h ↦ by
          rcases t₁ with ⟨a₁, b₁, c₁⟩
          rcases t₂ with ⟨a₂, b₂, c₂⟩
          cases h
          rfl⟩ :=
      Finset.mem_map.mpr ⟨(5, 2, 7), List.mem_toFinset.mpr (by decide), rfl⟩
    have hamb := hall _ hmem
    rw [TauCeti.isAmbiguousBoundary_iff] at hamb
    norm_num at hamb
  refine ⟨hnz, hfact, by decide +kernel, by decide, hcard, hnot_elem, ?_⟩
  rw [isElemTwoGroup_def, not_forall] at hnot_elem
  obtain ⟨g, hg2⟩ := hnot_elem
  refine ⟨g, ?_⟩
  have hft : Fintype (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * 34)) := Fintype.ofFinite _
  have hfcard :
      Fintype.card (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * 34)) = 4 := by
    rw [← Nat.card_eq_fintype_card, hcard]
  have hdvd : orderOf g ∣ 2 ^ 2 := by
    have hdvd0 :
        orderOf g ∣ Fintype.card (TauCeti.BinaryQuadraticForm.PosDefProperClass (4 * 34)) :=
      orderOf_dvd_card
    rwa [hfcard] at hdvd0
  have hne1 : orderOf g ≠ 1 := fun h1 ↦ hg2 (by simp [orderOf_eq_one_iff.mp h1])
  have hne2 : orderOf g ≠ 2 := fun h2 ↦ hg2 (by rw [← h2]; exact pow_orderOf_eq_one g)
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  interval_cases k
  · exact absurd hk_eq hne1
  · exact absurd hk_eq hne2
  · exact hk_eq

/-! ### Boundary Counterexamples for Source Discrepancies (`README.md#formalization-notes`) -/

/-- **Erratum 1 counterexample (`c = 1`, `k = 0`)**: for `D = 2` (which satisfies `1 < D`,
`Squarefree D`, `-D ≡ 2 (mod 4)`, and `|C(-8)| = 1`), `c = 1` is odd and satisfies
`∀ p ∈ (1 : ℕ).primeFactors, legendreSym p (-2) = 1` vacuously, yet zero positive normalized
solutions `(a, b, 1)` exist (`Nat.card (normalizedSolutionsFor 2 1) = 0`). -/
theorem erratum_c_eq_one_vacuous_prime_condition :
    Odd 1 ∧
    (∀ p ∈ (1 : ℕ).primeFactors, ∀ [Fact p.Prime], legendreSym p (-(2 : ℤ)) = 1) ∧
    (∀ a b : ℕ, ¬ IsNormalizedSolution 2 a b 1) ∧
    Nat.card (normalizedSolutionsFor 2 1) = 0 := by
  refine ⟨by decide, by simp, ?_, ?_⟩
  · intro a b hsol
    have ha1 : 1 ≤ a := hsol.1
    have hb1 : 1 ≤ b := hsol.2.1
    have heq : a ^ 2 + 2 * b ^ 2 = 1 := hsol.2.2.2.1
    nlinarith
  · have hemp : normalizedSolutionsFor 2 1 = ∅ := by
      ext ⟨a, b⟩
      simp only [normalizedSolutionsFor, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hsol
      have ha1 : 1 ≤ a := hsol.1
      have hb1 : 1 ≤ b := hsol.2.1
      have heq : a ^ 2 + 2 * b ^ 2 = 1 := hsol.2.2.2.1
      nlinarith
    rw [hemp, Nat.card_eq_zero]
    exact Or.inl (Set.isEmpty_coe_sort.mpr rfl)

/-- **Erratum 2 counterexample (`α = 0` in Lemma 3.4)**: for `D = 2`, `p = 3`, `α = 0`,
`(x₀, y₀) = (1, 0)`, and `(c, d) = (1, 0)`, all congruence and coprimality hypotheses hold,
yet **both** `1 + 0√(-2)` and `1 - 0√(-2)` divide `1 + 0√(-2)` in `ℤ[√(-2)]`. -/
theorem erratum_alpha_eq_zero_both_divide :
    (1 : ℤ) ^ 2 + (2 : ℤ) * 0 ^ 2 = (3 : ℤ) ^ (2 * 0) ∧
    Int.gcd (1 : ℤ) 0 = 1 ∧
    (3 : ℤ) ^ (2 * 0) ∣ (1 : ℤ) ^ 2 + (2 : ℤ) * 0 ^ 2 ∧
    ((⟨1, 0⟩ : ℤ√(-2)) ∣ ⟨1, 0⟩) ∧
    ((⟨1, -0⟩ : ℤ√(-2)) ∣ ⟨1, 0⟩) := by
  exact ⟨by norm_num, by decide, dvd_rfl, dvd_rfl, by simp⟩

/-- **Erratum 3 counterexample (`legendreSym p (-D) ≠ 1` in Lemma 3.5)**: for `D = 2` and
odd prime `p = 5`, `legendreSym 5 (-2) ≠ 1` and `x^2 + 2 y^2 = 5^2` has zero normalized solutions
`(a, b, 5)`. -/
theorem erratum_non_residue_prime_no_solution :
    ∃ _ : Fact (Nat.Prime 5),
      Odd 5 ∧ legendreSym 5 (-(2 : ℤ)) ≠ 1 ∧ ∀ a b : ℕ, ¬ IsNormalizedSolution 2 a b 5 := by
  have hne0 : (-(2 : ℤ) : ZMod 5) ≠ 0 := by decide
  have hnsq : ¬ IsSquare (-(2 : ℤ) : ZMod 5) := by
    rintro ⟨r, hr⟩
    have hall : ∀ r : ZMod 5, (-(2 : ℤ) : ZMod 5) ≠ r * r := by decide
    exact hall r hr
  have hleg5 : ∀ [Fact (Nat.Prime 5)], legendreSym 5 (-(2 : ℤ)) ≠ 1 := by
    intro _
    rw [ne_eq, legendreSym.eq_one_iff 5 hne0]
    exact hnsq
  have hprime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨hprime5, by decide, @hleg5 hprime5, ?_⟩
  intro a b hsol
  have ha1 : 1 ≤ a := hsol.1
  have hb1 : 1 ≤ b := hsol.2.1
  have heq : a ^ 2 + 2 * b ^ 2 = 25 := hsol.2.2.2.1
  have hpair : (a, b) ∈ Finset.Icc 1 5 ×ˢ Finset.Icc 1 5 :=
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha1, by nlinarith⟩,
      Finset.mem_Icc.mpr ⟨hb1, by nlinarith⟩⟩
  have hall : ∀ p ∈ Finset.Icc 1 5 ×ˢ Finset.Icc 1 5, p.1 ^ 2 + 2 * p.2 ^ 2 ≠ 25 := by decide
  exact hall (a, b) hpair heq

end Papers.arxiv_2112_03663
