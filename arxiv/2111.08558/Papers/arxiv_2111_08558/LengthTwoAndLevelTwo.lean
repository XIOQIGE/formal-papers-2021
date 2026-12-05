module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Przemysław Koprowski, "Solving sums of
   squares in global fields", arXiv:2111.08558 (v1), https://arxiv.org/abs/2111.08558.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QuadraticForm.GlobalSquareSum.LevelPythagoras
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Sums of Squares of Length One, Length Two, and Length Three in Level Two

Formalization under standard Lean axioms of the opening algorithms and level reductions in
Section 2 of Przemysław Koprowski, *"Solving sums of squares in global fields"*
(`arXiv:2111.08558v1`): length-one square-root reduction, Algorithm 1 for length-two elements over
global fields of characteristic $\neq 2$, level consequences of length-three elements
($P(K) \ge 3$, $s(K) \ge 2$), Algorithm 2 for length-three elements in global fields of level
$s(K) = 2$, reduction of $s(K) > 2$ to number fields, and concrete executions over $\mathbb{Q}$,
$\mathbb{Q}(\sqrt{-1})$, and $\mathbb{F}_3(X)$.

## Main declarations

* `Papers.arxiv_2111_08558.algOneSquareOfSqrt`, `Papers.arxiv_2111_08558.solveLengthOne`,
  `Papers.arxiv_2111_08558.norm_quadraticAlgebra_neg_one`,
  `Papers.arxiv_2111_08558.algebraNorm_quadraticAlgebra_neg_one`.
* `Papers.arxiv_2111_08558.algTwoSquaresOfSqrtNegOne`,
  `Papers.arxiv_2111_08558.algTwoSquaresOfNormSol`,
  `Papers.arxiv_2111_08558.algTwoSquaresOfSqrtNegOne_correct`,
  `Papers.arxiv_2111_08558.algTwoSquaresOfNormSol_correct`,
  `Papers.arxiv_2111_08558.exists_norm_eq_of_sumSqLength_eq_two`,
  `Papers.arxiv_2111_08558.exists_algTwoSquares_field`,
  `Papers.arxiv_2111_08558.algTwoSquares_numberField`,
  `Papers.arxiv_2111_08558.algTwoSquares_functionField`.
* `Papers.arxiv_2111_08558.three_le_pythagorasNumber_of_sumSqLength_eq_three`,
  `Papers.arxiv_2111_08558.stufe_ne_one_of_exists_sumSqLength_eq_three`,
  `Papers.arxiv_2111_08558.one_lt_stufe_of_exists_sumSqLength_eq_three`,
  `Papers.arxiv_2111_08558.two_le_stufe_of_exists_sumSqLength_eq_three`,
  `Papers.arxiv_2111_08558.not_isSquare_neg_one_of_exists_sumSqLength_eq_three`,
  `Papers.arxiv_2111_08558.stufe_mem_two_four_top_of_exists_sumSqLength_eq_three`.
* `Papers.arxiv_2111_08558.algThreeSquaresLevelTwoOfNormSol`,
  `Papers.arxiv_2111_08558.algThreeSquaresLevelTwoOfNormSol_correct`,
  `Papers.arxiv_2111_08558.exists_norm_eq_neg_one_of_stufe_eq_two`,
  `Papers.arxiv_2111_08558.algThreeSquaresLevelTwo_field`,
  `Papers.arxiv_2111_08558.algThreeSquaresLevelTwo_numberField`,
  `Papers.arxiv_2111_08558.algThreeSquaresLevelTwo_functionField`.
* `Papers.arxiv_2111_08558.stufe_le_two_of_functionField`,
  `Papers.arxiv_2111_08558.not_isFunctionField_of_two_lt_stufe`,
  `Papers.arxiv_2111_08558.numberField_of_two_lt_stufe`.
* `Papers.arxiv_2111_08558.GaussianRat`, `Papers.arxiv_2111_08558.sumSqLength_five_rat`,
  `Papers.arxiv_2111_08558.sumSqLength_three_gaussianRat`,
  `Papers.arxiv_2111_08558.sumSqLength_two_ratFunc_zmod_three`,
  `Papers.arxiv_2111_08558.sumSqLength_X_sq_add_one_ratFunc_zmod_three`,
  `Papers.arxiv_2111_08558.sumSqLength_X_ratFunc_zmod_three`,
  `Papers.arxiv_2111_08558.pythagorasNumber_ratFunc_zmod_three`.

## Source correspondence

* `SolveSOS.tex`, Section 2 (`Algorithms`, lines 97–141):
  * Line 98 ($\ell(a) = 1$): `Papers.arxiv_2111_08558.algOneSquareOfSqrt`,
    `Papers.arxiv_2111_08558.solveLengthOne`.
  * Algorithm 1 (Steps 1–3): `Papers.arxiv_2111_08558.algTwoSquaresOfSqrtNegOne`,
    `Papers.arxiv_2111_08558.algTwoSquaresOfNormSol`,
    `Papers.arxiv_2111_08558.algTwoSquaresOfSqrtNegOne_correct`,
    `Papers.arxiv_2111_08558.algTwoSquaresOfNormSol_correct`,
    `Papers.arxiv_2111_08558.exists_algTwoSquares_field`,
    `Papers.arxiv_2111_08558.algTwoSquares_numberField`,
    `Papers.arxiv_2111_08558.algTwoSquares_functionField`.
  * Line 121 remark ($P(K) \ge 3$, $s(K) > 1$):
    `Papers.arxiv_2111_08558.three_le_pythagorasNumber_of_sumSqLength_eq_three`,
    `Papers.arxiv_2111_08558.two_le_stufe_of_exists_sumSqLength_eq_three`,
    `Papers.arxiv_2111_08558.stufe_mem_two_four_top_of_exists_sumSqLength_eq_three`.
  * Algorithm 2 (Steps 1–3):
    `Papers.arxiv_2111_08558.algThreeSquaresLevelTwoOfNormSol`,
    `Papers.arxiv_2111_08558.algThreeSquaresLevelTwoOfNormSol_correct`,
    `Papers.arxiv_2111_08558.algThreeSquaresLevelTwo_field`,
    `Papers.arxiv_2111_08558.algThreeSquaresLevelTwo_numberField`,
    `Papers.arxiv_2111_08558.algThreeSquaresLevelTwo_functionField`.
  * Line 140 remark ($s(K) \le 2$ for function fields; $s(K) > 2$ implies number field):
    `Papers.arxiv_2111_08558.stufe_le_two_of_functionField`,
    `Papers.arxiv_2111_08558.not_isFunctionField_of_two_lt_stufe`,
    `Papers.arxiv_2111_08558.numberField_of_two_lt_stufe`.
-/

@[expose] public section

open IntermediateField PaperLib Polynomial TauCeti

namespace Papers.arxiv_2111_08558

/-! ### 1. Case $\ell(a) = 1$: nonzero square-root witness -/

section LengthOne
variable {K : Type*} [Field K]

/-- Computable promotion of `c : K` satisfying `c ^ 2 = a` for `a : Kˣ` to a unit in `Kˣ`. -/
def algOneSquareOfSqrt (a : Kˣ) (c : K) (hc : c ^ 2 = (a : K)) : Kˣ :=
  Units.mk0 c fun h0 ↦ a.ne_zero (by rw [← hc, h0, sq, zero_mul])

/-- Definitional expansion of `algOneSquareOfSqrt`. -/
theorem algOneSquareOfSqrt_def (a : Kˣ) (c : K) (hc : c ^ 2 = (a : K)) :
    algOneSquareOfSqrt a c hc =
      Units.mk0 c (fun h0 ↦ a.ne_zero (by rw [← hc, h0, sq, zero_mul])) := rfl

@[simp, grind =] theorem coe_algOneSquareOfSqrt (a : Kˣ) (c : K) (hc : c ^ 2 = (a : K)) :
    ((algOneSquareOfSqrt a c hc : Kˣ) : K) = c := rfl

/-- The unit `algOneSquareOfSqrt a c hc` squares to `a`. -/
theorem sq_algOneSquareOfSqrt (a : Kˣ) (c : K) (hc : c ^ 2 = (a : K)) :
    ((algOneSquareOfSqrt a c hc : Kˣ) : K) ^ 2 = (a : K) := hc

/-- Over any field `K`, every unit `a : Kˣ` with `Ring.sumSqLength (a : K) = 1` is the square of
some unit `c : Kˣ`. -/
theorem solveLengthOne (a : Kˣ) (hla : Ring.sumSqLength (a : K) = 1) :
    ∃ c : Kˣ, (a : K) = (c : K) ^ 2 := by
  obtain ⟨c, hc⟩ := Units.isSquare_coe_iff.mp (Ring.sumSqLength_eq_one_iff.mp hla)
  exact ⟨c, by rw [hc, Units.val_mul, sq]⟩

end LengthOne

/-! ### 2. Quadratic algebra norm $N_{K(\sqrt{-1})/K}(c_1 + c_2 \sqrt{-1}) = c_1^2 + c_2^2$ -/

section QuadraticNormBridge

/-- In `QuadraticAlgebra K (-1 : K) 0`, the quadratic norm `z.norm` equals `z.re ^ 2 + z.im ^ 2`. -/
@[simp, grind =] theorem norm_quadraticAlgebra_neg_one {K : Type*} [CommRing K]
    (z : QuadraticAlgebra K (-1 : K) 0) : z.norm = z.re ^ 2 + z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]; ring

/-- Over any field `K`, the `K`-algebra norm `Algebra.norm K z` on
`QuadraticAlgebra K (-1 : K) 0` agrees with `z.norm = z.re ^ 2 + z.im ^ 2`. -/
theorem algebraNorm_quadraticAlgebra_neg_one {K : Type*} [Field K]
    (z : QuadraticAlgebra K (-1 : K) 0) : Algebra.norm K z = z.norm := by
  have : Algebra.IsQuadraticExtension K (QuadraticAlgebra K (-1 : K) 0) :=
    ⟨QuadraticAlgebra.finrank_eq_two (-1 : K) 0⟩
  have hω : (QuadraticAlgebra.omega : QuadraticAlgebra K (-1 : K) 0) ∉
      Set.range (algebraMap K (QuadraticAlgebra K (-1 : K) 0)) := by
    rintro ⟨x, hx⟩; simpa using congrArg QuadraticAlgebra.im hx
  have hω2 : (QuadraticAlgebra.omega : QuadraticAlgebra K (-1 : K) 0) ^ 2 =
      algebraMap K (QuadraticAlgebra K (-1 : K) 0) (-1 : K) := by
    simp [QuadraticAlgebra.omega_pow_two_eq_add, Algebra.algebraMap_eq_smul_one]
  have hz : z = algebraMap K _ z.re + algebraMap K _ z.im * QuadraticAlgebra.omega := by
    ext <;> simp
  rw [norm_quadraticAlgebra_neg_one]
  conv_lhs => rw [hz]
  rw [Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq hω hω2]; ring

end QuadraticNormBridge

/-! ### 3. Algorithm 1: sums of two squares in characteristic $\neq 2$ -/

section AlgorithmOneDefs

/-- Step 1 of Algorithm 1 (`-1 ∈ Kˣ²`): construct `((a + 1) / 2, ((a - 1) / 2) * i)`. -/
def algTwoSquaresOfSqrtNegOne {K : Type*} [Field K] (a i : K) : K × K :=
  ((a + 1) / 2, ((a - 1) / 2) * i)

/-- Definitional expansion of `algTwoSquaresOfSqrtNegOne`. -/
theorem algTwoSquaresOfSqrtNegOne_def {K : Type*} [Field K] (a i : K) :
    algTwoSquaresOfSqrtNegOne a i = ((a + 1) / 2, ((a - 1) / 2) * i) := rfl

@[simp, grind =] theorem algTwoSquaresOfSqrtNegOne_fst {K : Type*} [Field K] (a i : K) :
    (algTwoSquaresOfSqrtNegOne a i).1 = (a + 1) / 2 := rfl

@[simp, grind =] theorem algTwoSquaresOfSqrtNegOne_snd {K : Type*} [Field K] (a i : K) :
    (algTwoSquaresOfSqrtNegOne a i).2 = ((a - 1) / 2) * i := rfl

/-- Steps 2–3 of Algorithm 1 (`-1 ∉ Kˣ²`): extract `(z.re, z.im)` from `z` with `z.norm = a`. -/
def algTwoSquaresOfNormSol {K : Type*} [CommRing K]
    (z : QuadraticAlgebra K (-1 : K) 0) : K × K := (z.re, z.im)

/-- Definitional expansion of `algTwoSquaresOfNormSol`. -/
theorem algTwoSquaresOfNormSol_def {K : Type*} [CommRing K]
    (z : QuadraticAlgebra K (-1 : K) 0) : algTwoSquaresOfNormSol z = (z.re, z.im) := rfl

@[simp, grind =] theorem algTwoSquaresOfNormSol_fst {K : Type*} [CommRing K]
    (z : QuadraticAlgebra K (-1 : K) 0) : (algTwoSquaresOfNormSol z).1 = z.re := rfl

@[simp, grind =] theorem algTwoSquaresOfNormSol_snd {K : Type*} [CommRing K]
    (z : QuadraticAlgebra K (-1 : K) 0) : (algTwoSquaresOfNormSol z).2 = z.im := rfl

end AlgorithmOneDefs

section AlgorithmOneCorrectness

/-- Correctness of Step 1 of Algorithm 1: when `Invertible (2 : K)`, `i ^ 2 = -1`, and
`Ring.sumSqLength (a : K) = 2`, both outputs of `algTwoSquaresOfSqrtNegOne (a : K) i` are nonzero
and their squares sum to `a`. -/
theorem algTwoSquaresOfSqrtNegOne_correct {K : Type*} [Field K] [Invertible (2 : K)] (a : Kˣ)
    (hla : Ring.sumSqLength (a : K) = 2) {i : K} (hi : i ^ 2 = -1) :
    (algTwoSquaresOfSqrtNegOne (a : K) i).1 ≠ 0 ∧ (algTwoSquaresOfSqrtNegOne (a : K) i).2 ≠ 0 ∧
      (a : K) = (algTwoSquaresOfSqrtNegOne (a : K) i).1 ^ 2 +
        (algTwoSquaresOfSqrtNegOne (a : K) i).2 ^ 2 := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero (2 : K)
  have hi0 : i ≠ 0 := fun h0 ↦ one_ne_zero (neg_eq_zero.mp (by rw [← hi, h0, sq, zero_mul]))
  have ha_ne_neg_one : (a : K) ≠ -1 := fun hneg ↦ by
    have hlen1 := Ring.sumSqLength_eq_one_iff.mpr (⟨i, by rw [hneg, ← hi, sq]⟩ : IsSquare (a : K))
    rw [hlen1] at hla; norm_num at hla
  have ha_ne_one : (a : K) ≠ 1 := fun hone ↦ by
    rw [hone, Ring.sumSqLength_one] at hla; norm_num at hla
  refine ⟨div_ne_zero (fun hsum ↦ ha_ne_neg_one (eq_neg_of_add_eq_zero_left hsum)) h2,
    mul_ne_zero (div_ne_zero (sub_ne_zero.mpr ha_ne_one) h2) hi0, ?_⟩
  simp only [algTwoSquaresOfSqrtNegOne_fst, algTwoSquaresOfSqrtNegOne_snd, mul_pow, hi]
  field_simp [h2]; ring

/-- Correctness of Steps 2–3 of Algorithm 1: if `Ring.sumSqLength (a : K) = 2` and `z.norm = a`,
both `z.re` and `z.im` are nonzero and `(a : K) = z.re ^ 2 + z.im ^ 2`. -/
theorem algTwoSquaresOfNormSol_correct {K : Type*} [Field K] (a : Kˣ)
    (hla : Ring.sumSqLength (a : K) = 2) {z : QuadraticAlgebra K (-1 : K) 0}
    (hz : z.norm = (a : K)) :
    (algTwoSquaresOfNormSol z).1 ≠ 0 ∧ (algTwoSquaresOfNormSol z).2 ≠ 0 ∧
      (a : K) = (algTwoSquaresOfNormSol z).1 ^ 2 + (algTwoSquaresOfNormSol z).2 ^ 2 := by
  have hsum : (a : K) = z.re ^ 2 + z.im ^ 2 := by rw [← hz, norm_quadraticAlgebra_neg_one]
  refine ⟨fun hre ↦ ?_, fun him ↦ ?_, hsum⟩
  · rw [algTwoSquaresOfNormSol_fst] at hre
    have h1 := Ring.sumSqLength_eq_one_iff.mpr (⟨z.im, by rw [hsum, hre]; ring⟩ : IsSquare (a : K))
    rw [h1] at hla; norm_num at hla
  · rw [algTwoSquaresOfNormSol_snd] at him
    have h1 := Ring.sumSqLength_eq_one_iff.mpr (⟨z.re, by rw [hsum, him]; ring⟩ : IsSquare (a : K))
    rw [h1] at hla; norm_num at hla

/-- Solvability of the norm equation in Step 2 of Algorithm 1 from `Ring.sumSqLength a = 2`. -/
theorem exists_norm_eq_of_sumSqLength_eq_two {K : Type*} [CommRing K] {a : K}
    (hla : Ring.sumSqLength a = 2) : ∃ z : QuadraticAlgebra K (-1 : K) 0, z.norm = a := by
  obtain ⟨x₁, x₂, hx⟩ := Ring.mem_sumSqBounded_two_iff.mp
    (((Ring.sumSqLength_eq_nat_iff (n := 2) (by omega)).mp hla).1)
  exact ⟨⟨x₁, x₂⟩, by rw [norm_quadraticAlgebra_neg_one, hx]⟩

/-- Unconditional execution of Algorithm 1 over any field `K` with `Invertible (2 : K)` on `a : Kˣ`
of sum-of-squares length `2`. -/
theorem exists_algTwoSquares_field {K : Type*} [Field K] [Invertible (2 : K)] (a : Kˣ)
    (hla : Ring.sumSqLength (a : K) = 2) :
    ∃ c₁ c₂ : Kˣ, (a : K) = (c₁ : K) ^ 2 + (c₂ : K) ^ 2 ∧
      ((∃ i : K, i ^ 2 = -1 ∧ ((c₁ : K), (c₂ : K)) = algTwoSquaresOfSqrtNegOne (a : K) i) ∨
        (¬ IsSquare (-1 : K) ∧ ∃ z : QuadraticAlgebra K (-1 : K) 0,
          z.norm = (a : K) ∧ ((c₁ : K), (c₂ : K)) = algTwoSquaresOfNormSol z)) := by
  by_cases hsq : IsSquare (-1 : K)
  · obtain ⟨i, hi⟩ := hsq
    have hi' : i ^ 2 = -1 := by rw [sq, ← hi]
    obtain ⟨hc₁, hc₂, hsum⟩ := algTwoSquaresOfSqrtNegOne_correct a hla hi'
    exact ⟨Units.mk0 _ hc₁, Units.mk0 _ hc₂, hsum, Or.inl ⟨i, hi', rfl⟩⟩
  · obtain ⟨z, hz⟩ := exists_norm_eq_of_sumSqLength_eq_two hla
    obtain ⟨hc₁, hc₂, hsum⟩ := algTwoSquaresOfNormSol_correct a hla hz
    exact ⟨Units.mk0 _ hc₁, Units.mk0 _ hc₂, hsum, Or.inr ⟨hsq, z, hz, rfl⟩⟩

/-- Specialization of Algorithm 1 to any number field `K`: every `a : Kˣ` of length `2` decomposes
into two nonzero squares via Step 1 or a norm solution in the number field `K(√-1)`. -/
theorem algTwoSquares_numberField {K : Type*} [Field K] [NumberField K] (a : Kˣ)
    (hla : Ring.sumSqLength (a : K) = 2) :
    ∃ c₁ c₂ : Kˣ, (a : K) = (c₁ : K) ^ 2 + (c₂ : K) ^ 2 ∧
      ((∃ i : K, i ^ 2 = -1 ∧ ((c₁ : K), (c₂ : K)) = algTwoSquaresOfSqrtNegOne (a : K) i) ∨
        (∃ hnsq : ¬ IsSquare (-1 : K),
          (let _ : Fact (¬ IsSquare (-1 : K)) := ⟨hnsq⟩;
            NumberField (QuadraticAlgebra K (-1 : K) 0)) ∧
          ∃ z : QuadraticAlgebra K (-1 : K) 0,
            z.norm = (a : K) ∧ ((c₁ : K), (c₂ : K)) = algTwoSquaresOfNormSol z)) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨c₁, c₂, hsum, hbranch⟩ := exists_algTwoSquares_field a hla
  refine ⟨c₁, c₂, hsum, hbranch.imp id ?_⟩
  rintro ⟨hnsq, z, hz, hc⟩
  let _ : Fact (¬ IsSquare (-1 : K)) := ⟨hnsq⟩
  exact ⟨hnsq, NumberField.of_module_finite K (QuadraticAlgebra K (-1 : K) 0), z, hz, hc⟩

/-- Specialization of Algorithm 1 to an odd-characteristic global function field `F / k` (`k`
finite): every `a : Fˣ` of length `2` decomposes into two nonzero squares via Step 1 (constant
level `1`) or a norm solution in the global function field `F(√-1)` (constant level `2`). -/
theorem algTwoSquares_functionField {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    [Invertible (2 : F)] (hF : TauCeti.IsFunctionField k F) (a : Fˣ)
    (hla : Ring.sumSqLength (a : F) = 2) :
    ∃ c₁ c₂ : Fˣ, (a : F) = (c₁ : F) ^ 2 + (c₂ : F) ^ 2 ∧
      ((Ring.stufe (algebraicClosure k F) = 1 ∧
          ∃ i : F, i ^ 2 = -1 ∧ ((c₁ : F), (c₂ : F)) = algTwoSquaresOfSqrtNegOne (a : F) i) ∨
        (Ring.stufe (algebraicClosure k F) = 2 ∧
          ∃ hnsq : ¬ IsSquare (-1 : F),
            (let _ : Fact (¬ IsSquare (-1 : F)) := ⟨hnsq⟩;
              TauCeti.IsFunctionField k (QuadraticAlgebra F (-1 : F) 0)) ∧
            ∃ z : QuadraticAlgebra F (-1 : F) 0,
              z.norm = (a : F) ∧ ((c₁ : F), (c₂ : F)) = algTwoSquaresOfNormSol z)) := by
  obtain ⟨c₁, c₂, hsum, hbranch⟩ := exists_algTwoSquares_field a hla
  have hst_eq := PaperLib.FunctionField.stufe_eq_stufe_algebraicClosure hF
  refine ⟨c₁, c₂, hsum, ?_⟩
  rcases hbranch with ⟨i, hi, hc⟩ | ⟨hnsq, z, hz, hc⟩
  · exact Or.inl ⟨hst_eq ▸ Ring.stufe_eq_one_iff_isSquare_neg_one.mpr ⟨i, by rw [← sq, hi]⟩,
      i, hi, hc⟩
  · have hs2 : Ring.stufe F = 2 :=
      (PaperLib.FunctionField.stufe_eq_one_or_two hF).resolve_left
        (mt Ring.stufe_eq_one_iff_isSquare_neg_one.mp hnsq)
    let _ : Fact (¬ IsSquare (-1 : F)) := ⟨hnsq⟩
    exact Or.inr ⟨hst_eq ▸ hs2, hnsq,
      hF.finite_extension (E := QuadraticAlgebra F (-1 : F) 0), z, hz, hc⟩

end AlgorithmOneCorrectness

/-! ### 4. Level consequences of $\ell(a) = 3$ and Algorithm 2 ($s(K) = 2$) -/

section LevelBoundsFromLengthThree

/-- If `a : R` has `Ring.sumSqLength a = 3`, then `3 ≤ Ring.pythagorasNumber R`. -/
theorem three_le_pythagorasNumber_of_sumSqLength_eq_three {R : Type*} [CommSemiring R] {a : R}
    (hla : Ring.sumSqLength a = 3) : 3 ≤ Ring.pythagorasNumber R :=
  hla ▸ Ring.sumSqLength_le_pythagorasNumber
    (Ring.sumSqLength_lt_top_iff.mp (by rw [hla]; exact ENat.natCast_lt_top 3))

/-- Over `K` with `Invertible (2 : K)`, `∃ a : Kˣ, Ring.sumSqLength a = 3` implies `stufe K ≠ 1`. -/
theorem stufe_ne_one_of_exists_sumSqLength_eq_three {K : Type*} [Field K] [Invertible (2 : K)]
    (h : ∃ a : Kˣ, Ring.sumSqLength (a : K) = 3) : Ring.stufe K ≠ 1 := by
  obtain ⟨a, hla⟩ := h
  intro hs1
  have hcontra : (3 : ℕ∞) ≤ 2 := (three_le_pythagorasNumber_of_sumSqLength_eq_three hla).trans
    (Field.stufe_le_pythagorasNumber_and_le_succ (n := 1) hs1).2
  norm_num at hcontra

/-- Over `K` with `Invertible (2 : K)`, `∃ a : Kˣ, Ring.sumSqLength a = 3` implies `1 < stufe K`. -/
theorem one_lt_stufe_of_exists_sumSqLength_eq_three {K : Type*} [Field K] [Invertible (2 : K)]
    (h : ∃ a : Kˣ, Ring.sumSqLength (a : K) = 3) : 1 < Ring.stufe K :=
  lt_of_le_of_ne (Ring.one_le_stufe K) (stufe_ne_one_of_exists_sumSqLength_eq_three h).symm

/-- Over `K` with `Invertible (2 : K)`, `∃ a : Kˣ, Ring.sumSqLength a = 3` implies
`3 ≤ Ring.pythagorasNumber K` and `2 ≤ Ring.stufe K`. -/
theorem two_le_stufe_of_exists_sumSqLength_eq_three {K : Type*} [Field K] [Invertible (2 : K)]
    (h : ∃ a : Kˣ, Ring.sumSqLength (a : K) = 3) :
    3 ≤ Ring.pythagorasNumber K ∧ 2 ≤ Ring.stufe K := by
  have hlt := one_lt_stufe_of_exists_sumSqLength_eq_three h
  obtain ⟨a, hla⟩ := h
  refine ⟨three_le_pythagorasNumber_of_sumSqLength_eq_three hla, ?_⟩
  cases hst : Ring.stufe K with
  | top => exact le_top
  | coe n =>
    rw [hst] at hlt
    have hn : 1 < n := by exact_mod_cast hlt
    exact_mod_cast (by omega : 2 ≤ n)

/-- Over `K` with `Invertible (2 : K)`, `∃ a : Kˣ, Ring.sumSqLength a = 3` implies `-1 ∉ Kˣ²`. -/
theorem not_isSquare_neg_one_of_exists_sumSqLength_eq_three {K : Type*} [Field K]
    [Invertible (2 : K)] (h : ∃ a : Kˣ, Ring.sumSqLength (a : K) = 3) : ¬ IsSquare (-1 : K) :=
  mt Ring.stufe_eq_one_iff_isSquare_neg_one.mpr (stufe_ne_one_of_exists_sumSqLength_eq_three h)

/-- Over a number field `K`, `∃ a : Kˣ, Ring.sumSqLength a = 3` implies `stufe K ∈ {2, 4, ⊤}`. -/
theorem stufe_mem_two_four_top_of_exists_sumSqLength_eq_three {K : Type*} [Field K] [NumberField K]
    (h : ∃ a : Kˣ, Ring.sumSqLength (a : K) = 3) :
    Ring.stufe K = 2 ∨ Ring.stufe K = 4 ∨ Ring.stufe K = ⊤ := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hne1 := stufe_ne_one_of_exists_sumSqLength_eq_three h
  rcases NumberField.stufe_mem_one_two_four_top K with h1 | h2 | h4 | htop
  exacts [absurd h1 hne1, Or.inl h2, Or.inr (Or.inl h4), Or.inr (Or.inr htop)]

end LevelBoundsFromLengthThree

section AlgorithmTwo

/-- Step 3 of Algorithm 2 (`s(K) = 2`, `ℓ(a) = 3`): construct
`((a + 1) / 2, ((a - 1) / 2) * z.re, ((a - 1) / 2) * z.im)` from `z` with `z.norm = -1`. -/
def algThreeSquaresLevelTwoOfNormSol {K : Type*} [Field K] (a : K)
    (z : QuadraticAlgebra K (-1 : K) 0) : K × K × K :=
  ((a + 1) / 2, ((a - 1) / 2) * z.re, ((a - 1) / 2) * z.im)

/-- Definitional expansion of `algThreeSquaresLevelTwoOfNormSol`. -/
theorem algThreeSquaresLevelTwoOfNormSol_def {K : Type*} [Field K] (a : K)
    (z : QuadraticAlgebra K (-1 : K) 0) :
    algThreeSquaresLevelTwoOfNormSol a z =
      ((a + 1) / 2, ((a - 1) / 2) * z.re, ((a - 1) / 2) * z.im) := rfl

@[simp, grind =] theorem algThreeSquaresLevelTwoOfNormSol_fst {K : Type*} [Field K] (a : K)
    (z : QuadraticAlgebra K (-1 : K) 0) :
    (algThreeSquaresLevelTwoOfNormSol a z).1 = (a + 1) / 2 := rfl

@[simp, grind =] theorem algThreeSquaresLevelTwoOfNormSol_snd_fst {K : Type*} [Field K] (a : K)
    (z : QuadraticAlgebra K (-1 : K) 0) :
    (algThreeSquaresLevelTwoOfNormSol a z).2.1 = ((a - 1) / 2) * z.re := rfl

@[simp, grind =] theorem algThreeSquaresLevelTwoOfNormSol_snd_snd {K : Type*} [Field K] (a : K)
    (z : QuadraticAlgebra K (-1 : K) 0) :
    (algThreeSquaresLevelTwoOfNormSol a z).2.2 = ((a - 1) / 2) * z.im := rfl

/-- Solvability of `z.norm = -1` in Step 2 of Algorithm 2 from `Ring.stufe K = 2`, together with
`-1 ∉ Kˣ²`. -/
theorem exists_norm_eq_neg_one_of_stufe_eq_two {K : Type*} [CommRing K] (hs : Ring.stufe K = 2) :
    ¬ IsSquare (-1 : K) ∧ ∃ z : QuadraticAlgebra K (-1 : K) 0, z.norm = -1 := by
  have hnsq : ¬ IsSquare (-1 : K) := fun hsq ↦ by
    have h1 := Ring.stufe_eq_one_iff_isSquare_neg_one.mpr hsq
    rw [h1] at hs; norm_num at hs
  obtain ⟨d₁, d₂, hd⟩ :=
    Ring.mem_sumSqBounded_two_iff.mp ((Ring.stufe_eq_nat_iff (n := 2) |>.mp hs).2.1)
  exact ⟨hnsq, ⟨⟨d₁, d₂⟩, by rw [norm_quadraticAlgebra_neg_one, hd]⟩⟩

/-- Correctness of Algorithm 2: when `Invertible (2 : K)`, `Ring.stufe K = 2`,
`Ring.sumSqLength (a : K) = 3`, and `z.norm = -1`, all three outputs of
`algThreeSquaresLevelTwoOfNormSol (a : K) z` are nonzero and their squares sum to `a`. -/
theorem algThreeSquaresLevelTwoOfNormSol_correct {K : Type*} [Field K] [Invertible (2 : K)]
    (hs : Ring.stufe K = 2) (a : Kˣ) (hla : Ring.sumSqLength (a : K) = 3)
    {z : QuadraticAlgebra K (-1 : K) 0} (hz : z.norm = -1) :
    (algThreeSquaresLevelTwoOfNormSol (a : K) z).1 ≠ 0 ∧
      (algThreeSquaresLevelTwoOfNormSol (a : K) z).2.1 ≠ 0 ∧
      (algThreeSquaresLevelTwoOfNormSol (a : K) z).2.2 ≠ 0 ∧
      (a : K) = (algThreeSquaresLevelTwoOfNormSol (a : K) z).1 ^ 2 +
        (algThreeSquaresLevelTwoOfNormSol (a : K) z).2.1 ^ 2 +
        (algThreeSquaresLevelTwoOfNormSol (a : K) z).2.2 ^ 2 := by
  have h2 : (2 : K) ≠ 0 := Invertible.ne_zero (2 : K)
  have hnsq : ¬ IsSquare (-1 : K) := (exists_norm_eq_neg_one_of_stufe_eq_two hs).1
  have hz_sum : z.re ^ 2 + z.im ^ 2 = -1 := by rwa [norm_quadraticAlgebra_neg_one] at hz
  have hre_ne : z.re ≠ 0 := fun h0 ↦ hnsq ⟨z.im, by
    have h02 : z.re ^ 2 = 0 := by rw [h0]; ring
    linear_combination -hz_sum + h02⟩
  have him_ne : z.im ≠ 0 := fun h0 ↦ hnsq ⟨z.re, by
    have h02 : z.im ^ 2 = 0 := by rw [h0]; ring
    linear_combination -hz_sum + h02⟩
  have ha_ne_neg_one : (a : K) ≠ -1 := fun hneg ↦ by
    rw [hneg, Ring.sumSqLength_neg_one_eq_stufe, hs] at hla; norm_num at hla
  have ha_ne_one : (a : K) ≠ 1 := fun hone ↦ by
    rw [hone, Ring.sumSqLength_one] at hla; norm_num at hla
  have hsub_div : ((a : K) - 1) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr ha_ne_one) h2
  refine ⟨div_ne_zero (fun hadd ↦ ha_ne_neg_one (eq_neg_of_add_eq_zero_left hadd)) h2,
    mul_ne_zero hsub_div hre_ne, mul_ne_zero hsub_div him_ne, ?_⟩
  simp only [algThreeSquaresLevelTwoOfNormSol_fst, algThreeSquaresLevelTwoOfNormSol_snd_fst,
    algThreeSquaresLevelTwoOfNormSol_snd_snd]
  have hcomb : (((a : K) - 1) / 2 * z.re) ^ 2 + (((a : K) - 1) / 2 * z.im) ^ 2 =
      (((a : K) - 1) / 2) ^ 2 * (z.re ^ 2 + z.im ^ 2) := by ring
  rw [add_assoc, hcomb, hz_sum]; field_simp [h2]; ring

/-- Unconditional execution of Algorithm 2 over any field `K` with `Invertible (2 : K)` and
`Ring.stufe K = 2` on `a : Kˣ` of sum-of-squares length `3`. -/
theorem algThreeSquaresLevelTwo_field {K : Type*} [Field K] [Invertible (2 : K)]
    (hs : Ring.stufe K = 2) (a : Kˣ) (hla : Ring.sumSqLength (a : K) = 3) :
    ¬ IsSquare (-1 : K) ∧ ∃ (z : QuadraticAlgebra K (-1 : K) 0) (c₁ c₂ c₃ : Kˣ),
      z.norm = -1 ∧
        ((c₁ : K), (c₂ : K), (c₃ : K)) = algThreeSquaresLevelTwoOfNormSol (a : K) z ∧
        (a : K) = (c₁ : K) ^ 2 + (c₂ : K) ^ 2 + (c₃ : K) ^ 2 := by
  obtain ⟨hnsq, z, hz⟩ := exists_norm_eq_neg_one_of_stufe_eq_two hs
  obtain ⟨hc₁, hc₂, hc₃, hsum⟩ := algThreeSquaresLevelTwoOfNormSol_correct hs a hla hz
  exact ⟨hnsq, z, Units.mk0 _ hc₁, Units.mk0 _ hc₂, Units.mk0 _ hc₃, hz, rfl, hsum⟩

/-- Specialization of Algorithm 2 to any number field `K` of level `2`: every `a : Kˣ` of length `3`
decomposes into three nonzero squares via a norm-`-1` element in the number field `K(√-1)`. -/
theorem algThreeSquaresLevelTwo_numberField {K : Type*} [Field K] [NumberField K]
    (hs : Ring.stufe K = 2) (a : Kˣ) (hla : Ring.sumSqLength (a : K) = 3) :
    ∃ hnsq : ¬ IsSquare (-1 : K),
      (let _ : Fact (¬ IsSquare (-1 : K)) := ⟨hnsq⟩;
        NumberField (QuadraticAlgebra K (-1 : K) 0)) ∧
      ∃ (z : QuadraticAlgebra K (-1 : K) 0) (c₁ c₂ c₃ : Kˣ),
        z.norm = -1 ∧
          ((c₁ : K), (c₂ : K), (c₃ : K)) = algThreeSquaresLevelTwoOfNormSol (a : K) z ∧
          (a : K) = (c₁ : K) ^ 2 + (c₂ : K) ^ 2 + (c₃ : K) ^ 2 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  obtain ⟨hnsq, z, c₁, c₂, c₃, hz, hc, hsum⟩ := algThreeSquaresLevelTwo_field hs a hla
  let _ : Fact (¬ IsSquare (-1 : K)) := ⟨hnsq⟩
  exact ⟨hnsq, NumberField.of_module_finite K (QuadraticAlgebra K (-1 : K) 0),
    z, c₁, c₂, c₃, hz, hc, hsum⟩

/-- Specialization of Algorithm 2 to an odd-characteristic global function field `F / k` (`k`
finite): `Ring.sumSqLength (a : F) = 3` forces `Ring.stufe F = 2` and decomposes `a` into three
nonzero squares via a norm-`-1` element in the global function field `F(√-1)`. -/
theorem algThreeSquaresLevelTwo_functionField {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] [Invertible (2 : F)] (hF : TauCeti.IsFunctionField k F) (a : Fˣ)
    (hla : Ring.sumSqLength (a : F) = 3) :
    Ring.stufe F = 2 ∧ ∃ hnsq : ¬ IsSquare (-1 : F),
      (let _ : Fact (¬ IsSquare (-1 : F)) := ⟨hnsq⟩;
        TauCeti.IsFunctionField k (QuadraticAlgebra F (-1 : F) 0)) ∧
      ∃ (z : QuadraticAlgebra F (-1 : F) 0) (c₁ c₂ c₃ : Fˣ),
        z.norm = -1 ∧
          ((c₁ : F), (c₂ : F), (c₃ : F)) = algThreeSquaresLevelTwoOfNormSol (a : F) z ∧
          (a : F) = (c₁ : F) ^ 2 + (c₂ : F) ^ 2 + (c₃ : F) ^ 2 := by
  have hs : Ring.stufe F = 2 :=
    (PaperLib.FunctionField.stufe_eq_one_or_two hF).resolve_left
      (stufe_ne_one_of_exists_sumSqLength_eq_three ⟨a, hla⟩)
  obtain ⟨hnsq, z, c₁, c₂, c₃, hz, hc, hsum⟩ := algThreeSquaresLevelTwo_field hs a hla
  let _ : Fact (¬ IsSquare (-1 : F)) := ⟨hnsq⟩
  exact ⟨hs, hnsq, hF.finite_extension (E := QuadraticAlgebra F (-1 : F) 0),
    z, c₁, c₂, c₃, hz, hc, hsum⟩

end AlgorithmTwo

/-! ### 5. Function-field level bound $s(F) \le 2$ and reduction of $s(K) > 2$ to number fields -/

section HigherLevelIsNumberField

/-- Every global function field `F / k` (`k` finite) has level bounded above by `2`. -/
theorem stufe_le_two_of_functionField {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : TauCeti.IsFunctionField k F) : Ring.stufe F ≤ 2 := by
  by_cases h2 : (2 : F) = 0
  · have hs1 : Ring.stufe F = 1 :=
      Ring.stufe_eq_one_iff_isSquare_neg_one.mpr ⟨1, by linear_combination -h2⟩
    rw [hs1]; norm_num
  · let _ : Invertible (2 : F) := invertibleOfNonzero h2
    rcases PaperLib.FunctionField.stufe_eq_one_or_two hF with h1 | h2'
    · rw [h1]; norm_num
    · rw [h2']

/-- No field `K` with `2 < Ring.stufe K` can be an algebraic function field over a finite field. -/
theorem not_isFunctionField_of_two_lt_stufe {k K : Type*} [Field k] [Finite k] [Field K]
    [Algebra k K] (hs : 2 < Ring.stufe K) : ¬ TauCeti.IsFunctionField k K :=
  fun hF ↦ not_le_of_gt hs (stufe_le_two_of_functionField hF)

/-- Any global field `K` (either a number field or a global function field over a finite field)
satisfying `2 < Ring.stufe K` must be a number field of level `4` or `⊤`. -/
theorem numberField_of_two_lt_stufe.{u, v} {K : Type u} [Field K]
    (hglobal : Nonempty (NumberField K) ∨
      ∃ (k : Type v) (_ : Field k) (_ : Finite k) (_ : Algebra k K), TauCeti.IsFunctionField k K)
    (hs : 2 < Ring.stufe K) :
    Nonempty (NumberField K) ∧ (Ring.stufe K = 4 ∨ Ring.stufe K = ⊤) := by
  rcases hglobal with hNF | ⟨k, hk, hfin, halg, hF⟩
  · refine ⟨hNF, ?_⟩
    obtain ⟨instNF⟩ := hNF
    rcases NumberField.stufe_mem_one_two_four_top K with h1 | h2 | h4 | htop
    · rw [h1] at hs; norm_num at hs
    · rw [h2] at hs; norm_num at hs
    · exact Or.inl h4
    · exact Or.inr htop
  · exact False.elim (not_isFunctionField_of_two_lt_stufe hs hF)

end HigherLevelIsNumberField

/-! ### 6. Concrete benchmarks over $\mathbb{Q}$, $\mathbb{Q}(\sqrt{-1})$, and $\mathbb{F}_3(X)$ -/

section ConcreteBenchmarks

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Over `ℚ`, `5 = 1 ^ 2 + 2 ^ 2` is not a rational square, so `Ring.sumSqLength (5 : ℚ) = 2`. -/
theorem sumSqLength_five_rat : Ring.sumSqLength (5 : ℚ) = 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ring.sumSqLength_eq_nat_iff (by omega)]
  refine ⟨Ring.mem_sumSqBounded_two_iff.mpr ⟨1, 2, by norm_num⟩, fun m hm1 hm2 hmem ↦ ?_⟩
  obtain rfl : m = 1 := by omega
  obtain ⟨r, hr⟩ := Ring.mem_sumSqBounded_one_iff.mp hmem
  obtain ⟨z, hz⟩ := Rat.isSquare_intCast_iff.mp (⟨r, by simpa using hr⟩ : IsSquare ((5 : ℤ) : ℚ))
  rcases (by omega : z ≤ -3 ∨ z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2 ∨ 3 ≤ z) with
    h | rfl | rfl | rfl | rfl | rfl | h <;> nlinarith

/-- Explicit Algorithm 1 witness for `5 : ℚˣ` via the norm solution `1 + 2 √(-1)`. -/
theorem algTwoSquares_five_rat :
    let u5 : ℚˣ := Units.mk0 5 (by norm_num)
    let z : QuadraticAlgebra ℚ (-1 : ℚ) 0 := ⟨1, 2⟩
    z.norm = (u5 : ℚ) ∧ (algTwoSquaresOfNormSol z).1 ≠ 0 ∧ (algTwoSquaresOfNormSol z).2 ≠ 0 ∧
      (u5 : ℚ) = (algTwoSquaresOfNormSol z).1 ^ 2 + (algTwoSquaresOfNormSol z).2 ^ 2 := by
  intro u5 z
  have hz : z.norm = (u5 : ℚ) := by rw [norm_quadraticAlgebra_neg_one]; norm_num [z, u5]
  exact ⟨hz, algTwoSquaresOfNormSol_correct u5 sumSqLength_five_rat hz⟩

/-- `-1 : ℚ` is not a rational square, equipping `QuadraticAlgebra ℚ (-1 : ℚ) 0` with `Field` and
`NumberField` instances. -/
local instance instFactNotIsSquareNegOneRat : Fact (¬ IsSquare (-1 : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by nlinarith⟩

/-- The Gaussian rationals $\mathbb{Q}(\sqrt{-1})$, modeled as `QuadraticAlgebra ℚ (-1 : ℚ) 0`. -/
abbrev GaussianRat : Type := QuadraticAlgebra ℚ (-1 : ℚ) 0

private lemma omega_sq_gaussianRat : (QuadraticAlgebra.omega : GaussianRat) ^ 2 = -1 := by
  rw [QuadraticAlgebra.omega_pow_two_eq_add]; ext <;> simp

/-- Over `GaussianRat`, `-1 = ω ^ 2` is a square, so `Ring.stufe GaussianRat = 1`. -/
theorem stufe_gaussianRat : Ring.stufe GaussianRat = 1 :=
  Ring.stufe_eq_one_iff_isSquare_neg_one.mpr
    ⟨QuadraticAlgebra.omega, by rw [← sq, omega_sq_gaussianRat]⟩

/-- Over `GaussianRat`, `3 = 2 ^ 2 + ω ^ 2` has sum-of-squares length `2`. -/
theorem sumSqLength_three_gaussianRat : Ring.sumSqLength (3 : GaussianRat) = 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ring.sumSqLength_eq_nat_iff (by omega)]
  refine ⟨Ring.mem_sumSqBounded_two_iff.mpr ⟨2, QuadraticAlgebra.omega,
      by rw [omega_sq_gaussianRat]; norm_num⟩, fun m hm1 hm2 hmem ↦ ?_⟩
  obtain rfl : m = 1 := by omega
  obtain ⟨r, hr⟩ := Ring.mem_sumSqBounded_one_iff.mp hmem
  have him : 2 * r.re * r.im = 0 := by
    have h0 := congrArg QuadraticAlgebra.im hr
    simp only [QuadraticAlgebra.im_ofNat, QuadraticAlgebra.im_mul] at h0; linarith
  have hre : r.re * r.re - r.im * r.im = 3 := by
    have h3 := congrArg QuadraticAlgebra.re hr
    simp only [QuadraticAlgebra.re_ofNat, QuadraticAlgebra.re_mul] at h3; linarith
  rcases mul_eq_zero.mp him with hre0 | him0
  · rw [(mul_eq_zero.mp hre0).resolve_left two_ne_zero] at hre; nlinarith
  · rw [him0] at hre
    have h1 := Ring.sumSqLength_eq_one_iff.mpr (⟨r.re, by linarith⟩ : IsSquare (3 : ℚ))
    rw [Ring.sumSqLength_three_rat] at h1; norm_num at h1

/-- Explicit Algorithm 1 (Step 1) execution on `3 : GaussianRatˣ`, producing `(2, ω)` with
`3 = 2 ^ 2 + ω ^ 2`. -/
theorem algTwoSquares_three_gaussianRat :
    let u3 : GaussianRatˣ := Units.mk0 3 (by norm_num)
    algTwoSquaresOfSqrtNegOne (u3 : GaussianRat) QuadraticAlgebra.omega =
        (2, QuadraticAlgebra.omega) ∧
      (algTwoSquaresOfSqrtNegOne (u3 : GaussianRat) QuadraticAlgebra.omega).1 ≠ 0 ∧
      (algTwoSquaresOfSqrtNegOne (u3 : GaussianRat) QuadraticAlgebra.omega).2 ≠ 0 ∧
      (u3 : GaussianRat) =
        (algTwoSquaresOfSqrtNegOne (u3 : GaussianRat) QuadraticAlgebra.omega).1 ^ 2 +
          (algTwoSquaresOfSqrtNegOne (u3 : GaussianRat) QuadraticAlgebra.omega).2 ^ 2 := by
  intro u3
  have heval : algTwoSquaresOfSqrtNegOne (u3 : GaussianRat) QuadraticAlgebra.omega =
      (2, QuadraticAlgebra.omega) := by
    apply Prod.ext
    · simp only [algTwoSquaresOfSqrtNegOne_fst, u3, Units.val_mk0]; norm_num
    · simp only [algTwoSquaresOfSqrtNegOne_snd, u3, Units.val_mk0]; norm_num
  exact ⟨heval,
    algTwoSquaresOfSqrtNegOne_correct u3 sumSqLength_three_gaussianRat omega_sq_gaussianRat⟩

private lemma two_ne_zero_ratFunc_zmod_three : (2 : RatFunc (ZMod 3)) ≠ 0 := fun h0 ↦
  (by decide : (2 : ZMod 3) ≠ 0)
    ((algebraMap (ZMod 3) (RatFunc (ZMod 3))).injective (by rw [map_ofNat, h0, map_zero]))

/-- Over `RatFunc (ZMod 3)`, the constant `2 = -1` has sum-of-squares length `2`. -/
theorem sumSqLength_two_ratFunc_zmod_three : Ring.sumSqLength (2 : RatFunc (ZMod 3)) = 2 := by
  have h2_eq : (2 : RatFunc (ZMod 3)) = -1 := by
    have hmod := congrArg (algebraMap (ZMod 3) (RatFunc (ZMod 3))) (by decide : (2 : ZMod 3) = -1)
    rwa [map_ofNat, map_neg, map_one] at hmod
  rw [h2_eq, Ring.sumSqLength_neg_one_eq_stufe, Ring.stufe_ratFunc_zmod_three]

/-- Over `RatFunc (ZMod 3)`, the non-constant rational function `X ^ 2 + 1` has sum-of-squares
length `2`. -/
theorem sumSqLength_X_sq_add_one_ratFunc_zmod_three :
    Ring.sumSqLength ((RatFunc.X : RatFunc (ZMod 3)) ^ 2 + 1) = 2 := by
  classical
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ring.sumSqLength_eq_nat_iff (by omega)]
  refine ⟨Ring.mem_sumSqBounded_two_iff.mpr ⟨RatFunc.X, 1, by ring⟩, fun m hm1 hm2 hmem ↦ ?_⟩
  obtain rfl : m = 1 := by omega
  obtain ⟨c, hc⟩ := Ring.mem_sumSqBounded_one_iff.mp hmem
  let q : Polynomial (ZMod 3) := Polynomial.X ^ 2 + 1
  have hq_monic : q.Monic := Polynomial.monic_X_pow_add_C 1 (by omega)
  have hq_deg : q.natDegree = 2 := Polynomial.natDegree_X_pow_add_C
  have hq_irred : Irreducible q := by
    rw [hq_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
      Multiset.eq_zero_iff_forall_notMem]
    intro a ha
    have heval : Polynomial.eval a q = 0 := (Polynomial.mem_roots hq_monic.ne_zero).mp ha
    exact (by decide : ∀ x : ZMod 3, x ^ 2 + 1 ≠ 0) a
      (by simpa [q, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one] using heval)
  have hmap : algebraMap (Polynomial (ZMod 3)) (RatFunc (ZMod 3)) q =
      (RatFunc.X : RatFunc (ZMod 3)) ^ 2 + 1 := by simp [q, RatFunc.algebraMap_X]
  have hc0 : c ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero, ← hmap] at hc
    exact hq_monic.ne_zero
      (IsFractionRing.injective (Polynomial (ZMod 3)) (RatFunc (ZMod 3))
        (hc.trans (map_zero _).symm))
  have hord := congrArg (TauCeti.Place.adicOfIrreducible hq_irred).ord hc
  rw [← hmap, TauCeti.Place.ord_adicOfIrreducible_algebraMap_irreducible hq_irred hq_irred,
    (TauCeti.Place.adicOfIrreducible hq_irred).ord_mul hc0 hc0] at hord
  simp only [Associated.rfl, ↓reduceIte] at hord
  omega

/-- Over the global function field `RatFunc (ZMod 3)` (of level `2`), the generator `X` has
`Ring.sumSqLength (RatFunc.X : RatFunc (ZMod 3)) = 3`. -/
theorem sumSqLength_X_ratFunc_zmod_three :
    Ring.sumSqLength (RatFunc.X : RatFunc (ZMod 3)) = 3 := by
  have h2 : (2 : RatFunc (ZMod 3)) ≠ 0 := two_ne_zero_ratFunc_zmod_three
  let _ : Invertible (2 : RatFunc (ZMod 3)) := invertibleOfNonzero h2
  have hF : TauCeti.IsFunctionField (ZMod 3) (RatFunc (ZMod 3)) :=
    TauCeti.IsFunctionField.ratFunc (ZMod 3)
  let P : TauCeti.Place (ZMod 3) (RatFunc (ZMod 3)) := TauCeti.Place.infty (ZMod 3)
  let uX : (RatFunc (ZMod 3))ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
  have hcard : (Nat.card (ZMod 3) ^ P.degree) % 4 = 3 := by
    rw [TauCeti.Place.degree_infty, Nat.card_zmod]; decide
  have hodd : Odd (P.ord (uX : RatFunc (ZMod 3))) := by
    change Odd ((TauCeti.Place.infty (ZMod 3)).ord (RatFunc.X : RatFunc (ZMod 3)))
    rw [TauCeti.Place.ord_infty, RatFunc.intDegree_X]; exact ⟨-1, by omega⟩
  have hloc : Ring.sumSqLength (P.completionEmbedding (uX : RatFunc (ZMod 3))) = 3 :=
    (TauCeti.FunctionField.sumSqLength_completionEmbedding_eq_three_iff hF P h2 uX).mpr
      ⟨hcard, hodd⟩
  have hle : Ring.sumSqLength (P.completionEmbedding (uX : RatFunc (ZMod 3))) ≤
      Ring.sumSqLength (RatFunc.X : RatFunc (ZMod 3)) :=
    Ring.sumSqLength_le_of_ringHom P.completionEmbedding.toRingHom RatFunc.X
  exact le_antisymm (PaperLib.FunctionField.sumSqLength_le_three hF RatFunc.X) (hloc ▸ hle)

/-- The Pythagoras number of `RatFunc (ZMod 3)` equals `3`. -/
theorem pythagorasNumber_ratFunc_zmod_three : Ring.pythagorasNumber (RatFunc (ZMod 3)) = 3 :=
  le_antisymm Ring.pythagorasNumber_ratFunc_zmod_three_le_three
    (three_le_pythagorasNumber_of_sumSqLength_eq_three sumSqLength_X_ratFunc_zmod_three)

/-- Explicit Algorithm 2 execution on `RatFunc.X` in `RatFunc (ZMod 3)` using `-1 = 1 ^ 2 + 1 ^ 2`,
producing `((X + 1) / 2, (X - 1) / 2, (X - 1) / 2)`. -/
theorem algThreeSquaresLevelTwo_X_ratFunc_zmod_three :
    let uX : (RatFunc (ZMod 3))ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    let z : QuadraticAlgebra (RatFunc (ZMod 3)) (-1 : RatFunc (ZMod 3)) 0 := ⟨1, 1⟩
    z.norm = -1 ∧
      algThreeSquaresLevelTwoOfNormSol (uX : RatFunc (ZMod 3)) z =
        ((RatFunc.X + 1) / 2, (RatFunc.X - 1) / 2, (RatFunc.X - 1) / 2) ∧
      (algThreeSquaresLevelTwoOfNormSol (uX : RatFunc (ZMod 3)) z).1 ≠ 0 ∧
      (algThreeSquaresLevelTwoOfNormSol (uX : RatFunc (ZMod 3)) z).2.1 ≠ 0 ∧
      (algThreeSquaresLevelTwoOfNormSol (uX : RatFunc (ZMod 3)) z).2.2 ≠ 0 ∧
      (uX : RatFunc (ZMod 3)) =
        (algThreeSquaresLevelTwoOfNormSol (uX : RatFunc (ZMod 3)) z).1 ^ 2 +
          (algThreeSquaresLevelTwoOfNormSol (uX : RatFunc (ZMod 3)) z).2.1 ^ 2 +
          (algThreeSquaresLevelTwoOfNormSol (uX : RatFunc (ZMod 3)) z).2.2 ^ 2 := by
  intro uX z
  let _ : Invertible (2 : RatFunc (ZMod 3)) := invertibleOfNonzero two_ne_zero_ratFunc_zmod_three
  have hz : z.norm = -1 := by
    rw [norm_quadraticAlgebra_neg_one]
    simpa [z] using congrArg (algebraMap (ZMod 3) (RatFunc (ZMod 3)))
      (by decide : (1 : ZMod 3) ^ 2 + 1 ^ 2 = -1)
  exact ⟨hz, by rw [algThreeSquaresLevelTwoOfNormSol_def]; simp [uX, z],
    algThreeSquaresLevelTwoOfNormSol_correct Ring.stufe_ratFunc_zmod_three uX
      sumSqLength_X_ratFunc_zmod_three hz⟩

end ConcreteBenchmarks
end Papers.arxiv_2111_08558
end
