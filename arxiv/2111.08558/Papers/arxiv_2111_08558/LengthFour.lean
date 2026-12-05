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

public import PaperLib.NumberTheory.QuadraticForm.GlobalSquareSum.LeepWadsworth
public import PaperLib.NumberTheory.QuadraticForm.GlobalSquareSum.LevelPythagoras
public import PaperLib.NumberTheory.QuadraticForm.GlobalSquareSum.SingularSquareClass
public import Papers.arxiv_2111_08558.LengthThree
public import Papers.arxiv_2111_08558.LengthTwoAndLevelTwo

import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.LocalField.QuadraticForm.Isotropy
import TauCeti.NumberTheory.QuadraticForm.Global.FiniteHasse
import TauCeti.NumberTheory.QuadraticForm.Global.ProductFormula
import TauCeti.NumberTheory.QuadraticForm.Global.RealHasse

/-!
# Sums of Four Squares in Number Fields (Algorithm 4)

Formalization under standard Lean axioms of the function-field Pythagoras bound reduction
($\ell(a) = 4 \implies K$ is a number field with $s(K) \in \{4, \infty\}$), Algorithm 4, its
local-global proof of correctness, and the dyadic auxiliary-pair density analysis (Remark 2)
from Section 2 of Przemysław Koprowski, *"Solving sums of squares in global fields"*
(`arXiv:2111.08558v1`).

## Main declarations

* `Papers.arxiv_2111_08558.four_le_stufe_of_exists_sumSqLength_eq_four`,
  `Papers.arxiv_2111_08558.stufe_eq_four_or_top_of_exists_sumSqLength_eq_four`,
  `Papers.arxiv_2111_08558.numberField_of_sumSqLength_eq_four`.
* `Papers.arxiv_2111_08558.IsLen4AuxPairs`,
  `Papers.arxiv_2111_08558.exists_isLen4AuxPairs`,
  `Papers.arxiv_2111_08558.dyadicOdd_auxPair_squareClass_densities`.
* `Papers.arxiv_2111_08558.len4VecU`, `Papers.arxiv_2111_08558.len4VecV`,
  `Papers.arxiv_2111_08558.len4VecW`, `Papers.arxiv_2111_08558.len4MatrixA`,
  `Papers.arxiv_2111_08558.len4MatrixB`, `Papers.arxiv_2111_08558.len4MatrixC`,
  `Papers.arxiv_2111_08558.IsLen4SystemSolution`,
  `Papers.arxiv_2111_08558.algFourSquaresOfNormSols`.
* `Papers.arxiv_2111_08558.not_anisotropic_len4Forms_of_isLen4SystemSolution`,
  `Papers.arxiv_2111_08558.exists_positiveDensity_prime_insert_solvable_len4System`,
  `Papers.arxiv_2111_08558.exists_rationalPrime_ge_three_above_solvable_len4System`,
  `Papers.arxiv_2111_08558.sumSqLength_neg_eq_three_of_len4Forms`,
  `Papers.arxiv_2111_08558.algFourSquaresOfNormSols_correct`,
  `Papers.arxiv_2111_08558.algFourSquares_numberField`.
* `Papers.arxiv_2111_08558.algFourSquares_seven_rat`.

## Source correspondence

* `SolveSOS.tex`, Section 2:
  * Line 325 remark ($P(F) \le 3$ for function fields; $\ell(a) = 4$ implies number field):
    `Papers.arxiv_2111_08558.four_le_stufe_of_exists_sumSqLength_eq_four`,
    `Papers.arxiv_2111_08558.stufe_eq_four_or_top_of_exists_sumSqLength_eq_four`,
    `Papers.arxiv_2111_08558.numberField_of_sumSqLength_eq_four`.
  * Algorithm 4 (Steps 1–10, system $(\spadesuit)$, lines 327–396):
    `Papers.arxiv_2111_08558.IsLen4AuxPairs`, `Papers.arxiv_2111_08558.IsLen4SystemSolution`,
    `Papers.arxiv_2111_08558.algFourSquaresOfNormSols`,
    `Papers.arxiv_2111_08558.algFourSquares_numberField`.
  * Proof of correctness (`lines 398–456`):
    `Papers.arxiv_2111_08558.not_anisotropic_len4Forms_of_isLen4SystemSolution`,
    `Papers.arxiv_2111_08558.exists_positiveDensity_prime_insert_solvable_len4System`,
    `Papers.arxiv_2111_08558.sumSqLength_neg_eq_three_of_len4Forms`,
    `Papers.arxiv_2111_08558.algFourSquaresOfNormSols_correct`.
  * Remark 2 (`lines 462–472`, local square-class densities of `(g_i, h_i)` at dyadic primes):
    `Papers.arxiv_2111_08558.dyadicOdd_auxPair_squareClass_densities`.
-/

@[expose] public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
  NumberField.InfinitePlace PaperLib QuadraticMap TauCeti
open scoped BigOperators NumberField

namespace Papers.arxiv_2111_08558

/-! ### 1. Level and global-field consequences of $\ell(a) = 4$ (`line 325` of `SolveSOS.tex`) -/

section LevelAndGlobalFieldOfLengthFour

/-- If a field `K` with `Invertible (2 : K)` admits an element `a : Kˣ` of sum-of-squares length
`4`, then `4 ≤ Ring.stufe K` (since `Ring.stufe K ≤ 2` forces `Ring.pythagorasNumber K ≤ 3`). -/
theorem four_le_stufe_of_exists_sumSqLength_eq_four {K : Type*} [Field K] [Invertible (2 : K)]
    (h : ∃ a : Kˣ, Ring.sumSqLength (a : K) = 4) : 4 ≤ Ring.stufe K := by
  obtain ⟨a, hla⟩ := h
  have hpyth4 : 4 ≤ Ring.pythagorasNumber K :=
    hla ▸ Ring.sumSqLength_le_pythagorasNumber
      (Ring.sumSqLength_lt_top_iff.mp (by rw [hla]; exact ENat.natCast_lt_top 4))
  by_contra hlt4
  push Not at hlt4
  have hle2 : Ring.stufe K ≤ 2 := by
    cases hst : Ring.stufe K with
    | top => rw [hst] at hlt4; exact absurd hlt4 (not_lt_of_ge le_top)
    | coe n =>
      rw [hst] at hlt4
      have hn : n ≤ 3 := by norm_cast at hlt4; omega
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl
      · have h1 := Ring.one_le_stufe K; rw [hst] at h1; norm_num at h1
      · norm_num
      · norm_num
      · obtain ⟨f, hf⟩ := Ring.mem_sumSqBounded_iff.mp
          ((Ring.stufe_eq_nat_iff (n := 3) |>.mp hst).2.1)
        rw [Fin.sum_univ_three] at hf
        set x₁ := f 0; set x₂ := f 1; set x₃ := f 2
        have hx : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + 1 = 0 := by linear_combination -hf
        have hnsq : ¬ IsSquare (-1 : K) := fun hsq ↦ by
          rw [Ring.stufe_eq_one_iff_isSquare_neg_one.mpr hsq] at hst; norm_num at hst
        -- Over any field, `s(K) = 3` is impossible via `(1 + x₁²)(1 + x₁² + x₂² + x₃²) = ...`.
        have hden : 1 + x₁ ^ 2 ≠ 0 := fun h0 ↦
          hnsq ⟨x₁, by rw [← _root_.sq]; linear_combination -h0⟩
        have hst2 : Ring.stufe K ≤ 2 := by
          rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ring.stufe_le_nat_iff (by omega),
            Ring.mem_sumSqBounded_two_iff]
          refine ⟨(x₂ - x₁ * x₃) / (1 + x₁ ^ 2), (x₃ + x₁ * x₂) / (1 + x₁ ^ 2), ?_⟩
          rw [div_pow, div_pow, ← add_div, eq_div_iff (pow_ne_zero 2 hden)]
          linear_combination -(1 + x₁ ^ 2) * hx
        exact absurd hst2 (by rw [hst]; norm_num)
  have hpyth3 : Ring.pythagorasNumber K ≤ 3 := by
    cases hst : Ring.stufe K with
    | top => rw [hst] at hle2; exact absurd hle2 (not_le_of_gt (ENat.natCast_lt_top 2))
    | coe n =>
      rw [hst] at hle2
      have hn : n ≤ 2 := by exact_mod_cast hle2
      exact (Field.stufe_le_pythagorasNumber_and_le_succ hst).2.trans
        (by exact_mod_cast (by omega : n + 1 ≤ 3))
  exact not_lt_of_ge hpyth3 (lt_of_lt_of_le (by norm_num) hpyth4)

/-- Over a number field `K`, `∃ a : Kˣ, Ring.sumSqLength (a : K) = 4` implies `s(K) = 4` or
`s(K) = ⊤`. -/
theorem stufe_eq_four_or_top_of_exists_sumSqLength_eq_four {K : Type*} [Field K] [NumberField K]
    (h : ∃ a : Kˣ, Ring.sumSqLength (a : K) = 4) :
    Ring.stufe K = 4 ∨ Ring.stufe K = ⊤ := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have h4 := four_le_stufe_of_exists_sumSqLength_eq_four h
  rcases NumberField.stufe_mem_one_two_four_top K with h1 | h2 | h4' | htop
  · rw [h1] at h4; norm_num at h4
  · rw [h2] at h4; norm_num at h4
  · exact Or.inl h4'
  · exact Or.inr htop

/-- Any global field `K` (number field or global function field over a finite field) with an
element `a` of sum-of-squares length `4` must be a number field with `4 ≤ Ring.stufe K`
(`line 325` of `SolveSOS.tex`). -/
theorem numberField_of_sumSqLength_eq_four.{u, v} {K : Type u} [Field K]
    (hglobal : Nonempty (NumberField K) ∨
      ∃ (k : Type v) (_ : Field k) (_ : Finite k) (_ : Algebra k K), TauCeti.IsFunctionField k K)
    {a : K} (hla : Ring.sumSqLength a = 4) :
    Nonempty (NumberField K) ∧ 4 ≤ Ring.stufe K := by
  rcases hglobal with hNF | ⟨k, hk, hfin, halg, hF⟩
  · obtain ⟨instNF⟩ := hNF
    have : NumberField K := instNF
    let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
    have ha0 : a ≠ 0 := fun h0 ↦ by rw [h0, Ring.sumSqLength_zero] at hla; norm_num at hla
    exact ⟨⟨instNF⟩, four_le_stufe_of_exists_sumSqLength_eq_four ⟨Units.mk0 a ha0, hla⟩⟩
  · exfalso
    by_cases h2 : (2 : K) = 0
    · have hsq : IsSquare a := by
        obtain ⟨f, hf⟩ := ((Ring.sumSqLength_eq_nat_iff (n := 4) (by omega)).mp hla).1
        rw [Fin.sum_univ_four] at hf
        refine ⟨f 0 + f 1 + f 2 + f 3, ?_⟩
        have hchar2 : ∀ x y : K, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y ↦ by
          calc (x + y) ^ 2 = x ^ 2 + y ^ 2 + (2 : K) * (x * y) := by ring
            _ = x ^ 2 + y ^ 2 := by rw [h2, zero_mul, add_zero]
        rw [← _root_.sq, hchar2, hchar2, hchar2, ← hf]
      rw [Ring.sumSqLength_eq_one_iff.mpr hsq] at hla; norm_num at hla
    · let _ : Invertible (2 : K) := invertibleOfNonzero h2
      have hle3 := PaperLib.FunctionField.sumSqLength_le_three hF a
      rw [hla] at hle3; norm_num at hle3

end LevelAndGlobalFieldOfLengthFour

/-! ### 2. Auxiliary pairs `(g_d, h_d)`, Remark 2 densities, and `(\spadesuit)` -/

section AlgorithmFourDefs

/-- Right-hand side vector `u = (1, ..., 1)` indexed by real places of `K`. -/
def len4VecU (K : Type*) [Field K] :
    {w : InfinitePlace K // w.IsReal} → ZMod 2 :=
  fun _ ↦ 1

/-- Right-hand side vector `v = (1, ..., 1)` indexed by odd-degree dyadic primes `d ∈ D`. -/
def len4VecV (K : Type*) [Field K] [NumberField K] :
    NumberField.dyadicOddPrimeFinset K → ZMod 2 :=
  fun _ ↦ 1

variable {K : Type*} [Field K] [NumberField K]

/-- Step 4 of Algorithm 4: global families
`g, h : dyadicOddPrimeFinset K → Kˣ` satisfying `(a, g_d)_d = 1` and `(g_d, h_d)_d = -1`
for every odd-degree dyadic prime `d`. -/
def IsLen4AuxPairs (a : Kˣ) (g h : NumberField.dyadicOddPrimeFinset K → Kˣ) : Prop :=
  ∀ d : NumberField.dyadicOddPrimeFinset K,
    TauCeti.hilbertSymbol (d.1.unitAtFinitePlace a) (d.1.unitAtFinitePlace (g d)) = 1 ∧
      TauCeti.hilbertSymbol (d.1.unitAtFinitePlace (g d)) (d.1.unitAtFinitePlace (h d)) = -1

/-- Definitional expansion of `IsLen4AuxPairs`. -/
theorem isLen4AuxPairs_def (a : Kˣ) (g h : NumberField.dyadicOddPrimeFinset K → Kˣ) :
    IsLen4AuxPairs a g h =
      (∀ d : NumberField.dyadicOddPrimeFinset K,
        TauCeti.hilbertSymbol (d.1.unitAtFinitePlace a) (d.1.unitAtFinitePlace (g d)) = 1 ∧
          TauCeti.hilbertSymbol (d.1.unitAtFinitePlace (g d)) (d.1.unitAtFinitePlace (h d)) = -1) :=
  rfl

@[simp, grind =] theorem isLen4AuxPairs_iff {a : Kˣ}
    {g h : NumberField.dyadicOddPrimeFinset K → Kˣ} :
    IsLen4AuxPairs a g h ↔
      ∀ d : NumberField.dyadicOddPrimeFinset K,
        TauCeti.hilbertSymbol (d.1.unitAtFinitePlace a) (d.1.unitAtFinitePlace (g d)) = 1 ∧
          TauCeti.hilbertSymbol (d.1.unitAtFinitePlace (g d)) (d.1.unitAtFinitePlace (h d)) = -1 :=
  Iff.rfl

/-- Unconditional existence of global auxiliary pairs `(g, h)` for Step 4 of Algorithm 4. -/
theorem exists_isLen4AuxPairs (a : Kˣ) :
    ∃ g h : NumberField.dyadicOddPrimeFinset K → Kˣ, IsLen4AuxPairs a g h := by
  choose g h hgh using fun d : NumberField.dyadicOddPrimeFinset K ↦
    NumberField.exists_hilbertSymbol_eq_one_and_eq_neg_one_at_prime d.1 a
  exact ⟨g, h, fun d ↦ hgh d⟩

/-- **Remark 2 (`lines 462–472` of `SolveSOS.tex`)**: at every odd-degree dyadic prime
`d ∈ dyadicOddPrimeFinset K` with `n_d = [K_d : ℚ_2]`, the square-class density of valid `g_d`
(`(a, g_d)_d = 1` and `[g_d] ≠ [1]`) is `1 / 2 - 1 / 2 ^ (n_d + 2) ≥ 1 / 4` when `a ∉ K_dˣ²` and
`1 - 1 / 2 ^ (n_d + 2) ≥ 3 / 4` when `a ∈ K_dˣ²`, and for any nonsquare `g_d` the square-class
density of `h_d` with `(g_d, h_d)_d = -1` is `1 / 2`. -/
theorem dyadicOdd_auxPair_squareClass_densities (d : NumberField.dyadicOddPrimeFinset K) (a : Kˣ) :
    have hd_odd : NumberField.IsOddDegreeDyadicPrime d.1 := by
      have hmem := d.2
      rw [← Finset.mem_coe, NumberField.dyadicOddPrimeFinset_def] at hmem
      exact hmem
    have hd2 : (2 : 𝓞 K) ∈ d.1.asIdeal := hd_odd.1
    let _ := NumberField.finitePadicExtensionAdicCompletionTwo hd2
    ((¬ IsSquare (d.1.unitAtFinitePlace a) →
        ((NumberField.dyadicGoodFirstClasses d.1 a).ncard : ℚ) /
            (Nat.card (TauCeti.SquareClassGroup (d.1.adicCompletion K)) : ℚ) =
          1 / 2 - 1 / (2 : ℚ) ^ (Module.finrank ℚ_[2] (d.1.adicCompletion K) + 2) ∧
        (1 / 4 : ℚ) ≤ ((NumberField.dyadicGoodFirstClasses d.1 a).ncard : ℚ) /
            (Nat.card (TauCeti.SquareClassGroup (d.1.adicCompletion K)) : ℚ)) ∧
      (IsSquare (d.1.unitAtFinitePlace a) →
        ((NumberField.dyadicGoodFirstClasses d.1 a).ncard : ℚ) /
            (Nat.card (TauCeti.SquareClassGroup (d.1.adicCompletion K)) : ℚ) =
          1 - 1 / (2 : ℚ) ^ (Module.finrank ℚ_[2] (d.1.adicCompletion K) + 2) ∧
        (3 / 4 : ℚ) ≤ ((NumberField.dyadicGoodFirstClasses d.1 a).ncard : ℚ) /
            (Nat.card (TauCeti.SquareClassGroup (d.1.adicCompletion K)) : ℚ))) ∧
      ∀ {x : TauCeti.SquareClassGroup (d.1.adicCompletion K)}, x ≠ 0 →
        (({y | TauCeti.hilbertSymbolOnSquareClasses x y = -1}.ncard : ℚ) /
          (Nat.card (TauCeti.SquareClassGroup (d.1.adicCompletion K)) : ℚ)) = 1 / 2 := by
  have hd_odd : NumberField.IsOddDegreeDyadicPrime d.1 := by
    have hmem := d.2
    rw [← Finset.mem_coe, NumberField.dyadicOddPrimeFinset_def] at hmem
    exact hmem
  have hd2 : (2 : 𝓞 K) ∈ d.1.asIdeal := hd_odd.1
  exact ⟨⟨fun hnsq ↦ ⟨NumberField.density_dyadicGoodFirstClasses_of_not_isSquare hd2 hnsq,
      NumberField.one_fourth_le_density_dyadicGoodFirstClasses_of_not_isSquare hd2 hnsq⟩,
    fun hsq ↦ ⟨NumberField.density_dyadicGoodFirstClasses_of_isSquare hd2 hsq,
      NumberField.three_fourths_le_density_dyadicGoodFirstClasses_of_isSquare hd2 hsq⟩⟩,
    fun hx ↦ NumberField.density_hilbertSymbolOnSquareClasses_eq_neg_one d.1 hx⟩

/-- Right-hand side vector `w = (0, ..., 0)` indexed by `p ∈ S`. -/
def len4VecW (S : Finset (HeightOneSpectrum (𝓞 K))) : S → ZMod 2 :=
  fun _ ↦ 0

/-- Matrix `A` with rows indexed by real places `w` and columns by `κ_j`. -/
noncomputable def len4MatrixA {k : ℕ} (κ : Fin k → Kˣ) :
    Matrix {w : InfinitePlace K // w.IsReal} (Fin k) (ZMod 2) :=
  len3MatrixA κ

/-- Matrix `B` with rows indexed by `d ∈ dyadicOddPrimeFinset K` and columns by `κ_j`, with
`B_{d, j} = 1` iff `(h_d, κ_j)_d = -1`. -/
noncomputable def len4MatrixB (h : NumberField.dyadicOddPrimeFinset K → Kˣ) {k : ℕ}
    (κ : Fin k → Kˣ) : Matrix (NumberField.dyadicOddPrimeFinset K) (Fin k) (ZMod 2) :=
  fun d j ↦ if TauCeti.hilbertSymbol (d.1.unitAtFinitePlace (h d))
    (d.1.unitAtFinitePlace (κ j)) = -1 then 1 else 0

/-- Matrix `C` with rows indexed by `p ∈ S` and columns by `κ_j`. -/
noncomputable def len4MatrixC (a : Kˣ) (S : Finset (HeightOneSpectrum (𝓞 K))) {k : ℕ}
    (κ : Fin k → Kˣ) : Matrix S (Fin k) (ZMod 2) :=
  len3MatrixC a S κ

/-- The $\mathbb{F}_2$-linear system $(\spadesuit)$ of Algorithm 4. -/
def IsLen4SystemSolution (a : Kˣ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (h : NumberField.dyadicOddPrimeFinset K → Kˣ) {k : ℕ} (κ : Fin k → Kˣ)
    (ξ : Fin k → ZMod 2) : Prop :=
  len4MatrixA κ *ᵥ ξ = len4VecU K ∧
    len4MatrixB h κ *ᵥ ξ = len4VecV K ∧
    len4MatrixC a S κ *ᵥ ξ = len4VecW S

/-- Definitional expansion of `IsLen4SystemSolution`. -/
theorem isLen4SystemSolution_def (a : Kˣ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (h : NumberField.dyadicOddPrimeFinset K → Kˣ) {k : ℕ} (κ : Fin k → Kˣ)
    (ξ : Fin k → ZMod 2) :
    IsLen4SystemSolution a S h κ ξ =
      (len4MatrixA κ *ᵥ ξ = len4VecU K ∧
        len4MatrixB h κ *ᵥ ξ = len4VecV K ∧
        len4MatrixC a S κ *ᵥ ξ = len4VecW S) := rfl

@[simp, grind =] theorem isLen4SystemSolution_iff {a : Kˣ}
    {S : Finset (HeightOneSpectrum (𝓞 K))} {h : NumberField.dyadicOddPrimeFinset K → Kˣ}
    {k : ℕ} {κ : Fin k → Kˣ} {ξ : Fin k → ZMod 2} :
    IsLen4SystemSolution a S h κ ξ ↔
      len4MatrixA κ *ᵥ ξ = len4VecU K ∧
        len4MatrixB h κ *ᵥ ξ = len4VecV K ∧
        len4MatrixC a S κ *ᵥ ξ = len4VecW S := Iff.rfl

end AlgorithmFourDefs

section PureFourTupleOps

/-- Step 10 of Algorithm 4: form `(d₁/d₅, d₂/d₅, d₃/d₅, d₄/d₅)`. -/
def algFourSquaresOfNormSols {F : Type*} [Field F] (d₁ d₂ d₃ d₄ d₅ : F) : F × F × F × F :=
  (d₁ / d₅, d₂ / d₅, d₃ / d₅, d₄ / d₅)

/-- Definitional expansion of `algFourSquaresOfNormSols`. -/
theorem algFourSquaresOfNormSols_def {F : Type*} [Field F] (d₁ d₂ d₃ d₄ d₅ : F) :
    algFourSquaresOfNormSols d₁ d₂ d₃ d₄ d₅ = (d₁ / d₅, d₂ / d₅, d₃ / d₅, d₄ / d₅) := rfl

@[simp, grind =] theorem algFourSquaresOfNormSols_fst {F : Type*} [Field F]
    (d₁ d₂ d₃ d₄ d₅ : F) : (algFourSquaresOfNormSols d₁ d₂ d₃ d₄ d₅).1 = d₁ / d₅ := rfl

@[simp, grind =] theorem algFourSquaresOfNormSols_snd_fst {F : Type*} [Field F]
    (d₁ d₂ d₃ d₄ d₅ : F) : (algFourSquaresOfNormSols d₁ d₂ d₃ d₄ d₅).2.1 = d₂ / d₅ := rfl

@[simp, grind =] theorem algFourSquaresOfNormSols_snd_snd_fst {F : Type*} [Field F]
    (d₁ d₂ d₃ d₄ d₅ : F) : (algFourSquaresOfNormSols d₁ d₂ d₃ d₄ d₅).2.2.1 = d₃ / d₅ := rfl

@[simp, grind =] theorem algFourSquaresOfNormSols_snd_snd_snd {F : Type*} [Field F]
    (d₁ d₂ d₃ d₄ d₅ : F) : (algFourSquaresOfNormSols d₁ d₂ d₃ d₄ d₅).2.2.2 = d₄ / d₅ := rfl

end PureFourTupleOps

/-! ### 3. Local-global soundness of `(\spadesuit)` and Leep–Wadsworth family solvability -/

section AlgorithmFourProofOfCorrectness

variable {K : Type*} [Field K] [NumberField K]

private lemma zmod_two_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma hilbertSign_ite_neg_one (s : ℤˣ) :
    TauCeti.hilbertSign (if s = -1 then (1 : ZMod 2) else 0) = s := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

private lemma hilbertSymbol_finset_prod_right {L : Type*} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Invertible (2 : L)]
    (u : Lˣ) {k : ℕ} (f : Fin k → Lˣ) (s : Finset (Fin k)) :
    TauCeti.hilbertSymbol u (∏ j ∈ s, f j) = ∏ j ∈ s, TauCeti.hilbertSymbol u (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [TauCeti.hilbertSymbol_one_right]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      TauCeti.hilbertSymbol_mul_right (Invertible.ne_zero 2), ih]

/-- Row `d` of `B *ᵥ ξ = v` holds iff `(h_d, b)_d = -1`. -/
theorem len4MatrixB_mulVec_eq_one_iff (h : NumberField.dyadicOddPrimeFinset K → Kˣ)
    {k : ℕ} (κ : Fin k → Kˣ) (ξ : Fin k → ZMod 2) (d : NumberField.dyadicOddPrimeFinset K) :
    (len4MatrixB h κ *ᵥ ξ) d = 1 ↔
      TauCeti.hilbertSymbol (d.1.unitAtFinitePlace (h d))
        (d.1.unitAtFinitePlace (len3CandidateOfCoords κ ξ)) = -1 := by
  let _ : Invertible (2 : d.1.adicCompletion K) := invertibleOfNonzero two_ne_zero
  have hsign : TauCeti.hilbertSign ((len4MatrixB h κ *ᵥ ξ) d) =
      TauCeti.hilbertSymbol (d.1.unitAtFinitePlace (h d))
        (d.1.unitAtFinitePlace (len3CandidateOfCoords κ ξ)) := by
    dsimp [Matrix.mulVec, dotProduct, len4MatrixB]
    rw [TauCeti.hilbertSign_sum, len3CandidateOfCoords_def, map_prod,
      hilbertSymbol_finset_prod_right]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rcases zmod_two_cases (ξ j) with h0 | h1
    · simp [h0]
    · simp [h1, ZMod.val_one, hilbertSign_ite_neg_one]
  constructor
  · intro h1
    rw [h1, TauCeti.hilbertSign_one] at hsign
    exact hsign.symm
  · intro hneg
    rcases zmod_two_cases ((len4MatrixB h κ *ᵥ ξ) d) with h0 | h1
    · rw [h0, TauCeti.hilbertSign_zero, hneg] at hsign
      exact absurd hsign (by decide)
    · exact h1

private lemma not_anisotropic_atFinitePlace_four_iff (v : HeightOneSpectrum (𝓞 K))
    (c₀ c₁ c₂ c₃ : K) :
    ¬ (QuadraticForm.atFinitePlace
          (QuadraticMap.weightedSumSquares K ![c₀, c₁, c₂, c₃] :
            _root_.QuadraticForm K (Fin 4 → K)) v).Anisotropic ↔
      ¬ (QuadraticMap.weightedSumSquares (v.adicCompletion K)
        ![algebraMap K (v.adicCompletion K) c₀,
          algebraMap K (v.adicCompletion K) c₁,
          algebraMap K (v.adicCompletion K) c₂,
          algebraMap K (v.adicCompletion K) c₃]).Anisotropic :=
  not_congr (Equivalent.anisotropic_iff
    ⟨QuadraticForm.atFinitePlaceWeightedSumSquares v ![c₀, c₁, c₂, c₃]⟩)

omit [NumberField K] in
private lemma not_anisotropic_atRealPlace_four_iff (w : {w : InfinitePlace K // w.IsReal})
    (c₀ c₁ c₂ c₃ : K) :
    ¬ (QuadraticForm.atRealPlace
          (QuadraticMap.weightedSumSquares K ![c₀, c₁, c₂, c₃] :
            _root_.QuadraticForm K (Fin 4 → K)) w).Anisotropic ↔
      ¬ (QuadraticMap.weightedSumSquares ℝ
        ![embedding_of_isReal w.2 c₀, embedding_of_isReal w.2 c₁,
          embedding_of_isReal w.2 c₂, embedding_of_isReal w.2 c₃]).Anisotropic :=
  not_congr (Equivalent.anisotropic_iff
    ⟨QuadraticForm.atRealPlaceWeightedSumSquares w ![c₀, c₁, c₂, c₃]⟩)

/-- **Soundness of `(\spadesuit)` (`lines 420–455` of `SolveSOS.tex`)**: for any valid prime set
`S`, any `h`, and any solution `ξ` to `(\spadesuit)`, the forms `⟨1, 1, 1, b⟩` and `⟨1, -a, -b⟩`
(`b = len3CandidateOfCoords κ ξ`) are globally isotropic over `K`. -/
theorem not_anisotropic_len4Forms_of_isLen4SystemSolution {a : Kˣ}
    (ha_pos : ∀ w : {w : InfinitePlace K // w.IsReal}, 0 < embedding_of_isReal w.2 (a : K))
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : IsLen3ValidPrimeSet a S)
    (h : NumberField.dyadicOddPrimeFinset K → Kˣ) {k : ℕ} {κ : Fin k → Kˣ}
    (B : Module.Basis (Fin k) (ZMod 2) (NumberField.singularSquareClasses S))
    (hB : ∀ j, (B j : TauCeti.SquareClassGroup K) = TauCeti.squareClass (κ j))
    {ξ : Fin k → ZMod 2} (hξ : IsLen4SystemSolution a S h κ ξ) :
    ¬ (QuadraticMap.weightedSumSquares K
        ![1, 1, 1, ((len3CandidateOfCoords κ ξ : Kˣ) : K)] :
        _root_.QuadraticForm K (Fin 4 → K)).Anisotropic ∧
      ¬ (QuadraticMap.weightedSumSquares K
        ![1, -(a : K), -((len3CandidateOfCoords κ ξ : Kˣ) : K)] :
        _root_.QuadraticForm K (Fin 3 → K)).Anisotropic := by
  set b := len3CandidateOfCoords κ ξ
  have hbS : TauCeti.squareClass b ∈ NumberField.singularSquareClasses S :=
    squareClass_len3CandidateOfCoords_mem_singularSquareClasses B hB ξ
  obtain ⟨hA, hB', hC⟩ := hξ
  refine ⟨?_, ?_⟩
  · -- Global isotropy of `⟨1, 1, 1, b⟩` via Hasse–Minkowski in rank 4.
    have hfr4 : 3 ≤ Module.finrank K (Fin 4 → K) := by
      rw [Module.finrank_fin_fun]; omega
    refine QuadraticForm.not_anisotropic_of_isLocallyIsotropic_of_three_le_finrank_univ _ hfr4
      ((QuadraticForm.isLocallyIsotropic_iff _).mpr ⟨fun v ↦ ?_, fun w ↦ ?_⟩)
    · rw [not_anisotropic_atFinitePlace_four_iff, map_one, ← v.unitAtFinitePlace_apply b]
      by_cases hv_odd : NumberField.IsOddDegreeDyadicPrime v
      · have hvD : v ∈ NumberField.dyadicOddPrimeFinset K := by
          rw [← Finset.mem_coe, NumberField.dyadicOddPrimeFinset_def]; exact hv_odd
        have hhb : TauCeti.hilbertSymbol (v.unitAtFinitePlace (h ⟨v, hvD⟩))
            (v.unitAtFinitePlace b) = -1 :=
          (len4MatrixB_mulVec_eq_one_iff h κ ξ ⟨v, hvD⟩).mp (congrFun hB' ⟨v, hvD⟩)
        have hnsq_b : ¬ IsSquare (v.unitAtFinitePlace b) := by
          intro hsq
          rw [TauCeti.hilbertSymbol_eq_one_of_isSquare_right _ hsq] at hhb
          exact absurd hhb (by decide)
        exact (NumberField.not_anisotropic_weightedSumSquares_four_adicCompletion_iff_not_isSquare
          hv_odd (v.unitAtFinitePlace b)).mpr hnsq_b
      · exact NumberField.not_anisotropic_weightedSumSquares_four_of_not_isOddDegreeDyadicPrime
          hv_odd _
    · have hb_neg : embedding_of_isReal w.2 (b : K) < 0 :=
        (len3MatrixA_mulVec_eq_one_iff κ ξ w).mp (congrFun hA w)
      rw [not_anisotropic_atRealPlace_four_iff, QuadraticMap.not_anisotropic_iff_exists]
      refine ⟨![Real.sqrt (-embedding_of_isReal w.2 (b : K)), 0, 0, 1], fun h0 ↦ ?_, ?_⟩
      · have h3 := congrFun h0 3; simp at h3
      · rw [weightedSumSquares_apply, Fin.sum_univ_four]
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, map_one, Fin.isValue,
          Matrix.cons_val_zero, smul_eq_mul, one_mul, Matrix.cons_val_one, mul_zero,
          add_zero, Matrix.cons_val, mul_one]
        rw [Real.mul_self_sqrt (neg_nonneg.mpr hb_neg.le), neg_add_cancel]
  · -- Global isotropy of `⟨1, -a, -b⟩` via Hasse–Minkowski in rank 3.
    have hfr3 : Module.finrank K (Fin 3 → K) = 3 := Module.finrank_fin_fun K
    refine QuadraticForm.not_anisotropic_of_isLocallyIsotropic_ternary_univ _ hfr3
      ((QuadraticForm.isLocallyIsotropic_iff _).mpr ⟨fun v ↦ ?_, fun w ↦ ?_⟩)
    · by_cases hvS : v ∈ S
      · let _ : Invertible (2 : v.adicCompletion K) := invertibleOfNonzero two_ne_zero
        have hv_sym : TauCeti.hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) = 1 :=
          (len3MatrixC_mulVec_eq_zero_iff a S κ ξ ⟨v, hvS⟩).mp (congrFun hC ⟨v, hvS⟩)
        have hhp : TauCeti.presentedForm
            ⟨3, ![1, -(v.unitAtFinitePlace a), -(v.unitAtFinitePlace b)]⟩ =
            QuadraticMap.weightedSumSquares (v.adicCompletion K)
              ![1, -(v.unitAtFinitePlace a : v.adicCompletion K),
                -(v.unitAtFinitePlace b : v.adicCompletion K)] := by
          rw [TauCeti.presentedForm_eq_weightedSumSquares_coe]
          congr 1; ext i; fin_cases i <;> simp
        have hloc3 : ¬ (QuadraticMap.weightedSumSquares (v.adicCompletion K)
            ![1, -(v.unitAtFinitePlace a : v.adicCompletion K),
              -(v.unitAtFinitePlace b : v.adicCompletion K)]).Anisotropic := by
          rw [← hhp, TauCeti.not_anisotropic_presentedForm_three_iff]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons,
            TauCeti.hilbertSymbol_one_left, one_mul, mul_neg, neg_mul, neg_neg]
          have h2 : (2 : v.adicCompletion K) ≠ 0 := Invertible.ne_zero 2
          have hsym : TauCeti.hilbertSymbol (-(v.unitAtFinitePlace a)) (-(v.unitAtFinitePlace b)) =
              TauCeti.hilbertSymbol (-1 : (v.adicCompletion K)ˣ)
                (-(v.unitAtFinitePlace a * v.unitAtFinitePlace b)) *
              TauCeti.hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b) := by
            rw [neg_eq_neg_one_mul (v.unitAtFinitePlace a),
              neg_eq_neg_one_mul (v.unitAtFinitePlace b),
              neg_eq_neg_one_mul (v.unitAtFinitePlace a * v.unitAtFinitePlace b),
              TauCeti.hilbertSymbol_mul_left h2, TauCeti.hilbertSymbol_mul_right h2,
              TauCeti.hilbertSymbol_mul_right h2, TauCeti.hilbertSymbol_mul_right h2,
              TauCeti.hilbertSymbol_mul_right h2,
              TauCeti.hilbertSymbol_comm (v.unitAtFinitePlace a) (-1)]
            rcases Int.units_eq_one_or (TauCeti.hilbertSymbol (-1 : (v.adicCompletion K)ˣ) (-1))
              with h1 | h1 <;>
              rcases Int.units_eq_one_or
                (TauCeti.hilbertSymbol (-1 : (v.adicCompletion K)ˣ) (v.unitAtFinitePlace a)) with
                h2' | h2' <;>
              rcases Int.units_eq_one_or
                (TauCeti.hilbertSymbol (-1 : (v.adicCompletion K)ˣ) (v.unitAtFinitePlace b)) with
                h3 | h3 <;>
              rcases Int.units_eq_one_or
                (TauCeti.hilbertSymbol (v.unitAtFinitePlace a) (v.unitAtFinitePlace b)) with
                h4 | h4 <;>
              (simp only [h1, h2', h3, h4]; decide)
          rw [hsym, hv_sym, mul_one]
        have hvec : (fun i ↦ algebraMap K (v.adicCompletion K) (![1, -(a : K), -(b : K)] i)) =
            ![1, -(v.unitAtFinitePlace a : v.adicCompletion K),
              -(v.unitAtFinitePlace b : v.adicCompletion K)] := by
          ext i; fin_cases i <;> simp [v.unitAtFinitePlace_apply]
        refine (not_congr (Equivalent.anisotropic_iff
          ⟨QuadraticForm.atFinitePlaceWeightedSumSquares v ![1, -(a : K), -(b : K)]⟩)).mpr ?_
        rw [hvec]; exact hloc3
      · exact (not_anisotropic_len3Forms_atFinitePlace_of_not_mem hS hbS hvS).2
    · have hb_neg : embedding_of_isReal w.2 (b : K) < 0 :=
        (len3MatrixA_mulVec_eq_one_iff κ ξ w).mp (congrFun hA w)
      have ha_pos' := ha_pos w
      refine (not_congr (Equivalent.anisotropic_iff
        ⟨QuadraticForm.atRealPlaceWeightedSumSquares w ![1, -(a : K), -(b : K)]⟩)).mpr ?_
      rw [QuadraticMap.not_anisotropic_iff_exists]
      refine ⟨![0, Real.sqrt (-embedding_of_isReal w.2 (b : K) / embedding_of_isReal w.2 (a : K)),
          1], fun h0 ↦ ?_, ?_⟩
      · have h2 := congrFun h0 2; simp at h2
      · rw [weightedSumSquares_apply, Fin.sum_univ_three]
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
          map_one, mul_zero, smul_eq_mul, Matrix.cons_val_one, map_neg, neg_mul, zero_add,
          Matrix.cons_val, mul_one]
        have ha0 : embedding_of_isReal w.2 (a : K) ≠ 0 := ha_pos'.ne'
        rw [Real.mul_self_sqrt (by positivity [neg_pos.mpr hb_neg, ha_pos'])]
        field_simp [ha0]; ring

/-- From `Ring.sumSqLength (a : K) = 4`, there exists `c : Kˣ` such that `⟨1, 1, 1, c⟩` and
`⟨1, -a, -c⟩` are isotropic over `K` (`line 399` of `SolveSOS.tex`). -/
theorem exists_witness_c_of_sumSqLength_eq_four {a : Kˣ}
    (hla : Ring.sumSqLength (a : K) = 4) :
    ∃ c : Kˣ,
      ¬ (QuadraticMap.weightedSumSquares K ![1, 1, 1, (c : K)] :
          _root_.QuadraticForm K (Fin 4 → K)).Anisotropic ∧
      ¬ (QuadraticMap.weightedSumSquares K ![1, -(a : K), -(c : K)] :
          _root_.QuadraticForm K (Fin 3 → K)).Anisotropic := by
  obtain ⟨f, hf⟩ := ((Ring.sumSqLength_eq_nat_iff (n := 4) (by omega)).mp hla).1
  rw [Fin.sum_univ_four] at hf
  have hc_ne : f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 ≠ 0 := by
    intro h0
    have h1 := Ring.sumSqLength_eq_one_iff.mpr
      (⟨f 3, by linear_combination hf + h0⟩ : IsSquare (a : K))
    rw [h1] at hla; norm_num at hla
  let c : Kˣ := Units.mk0 (-(f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2)) (neg_ne_zero.mpr hc_ne)
  refine ⟨c, ?_, ?_⟩
  · rw [QuadraticMap.not_anisotropic_iff_exists]
    refine ⟨![f 0, f 1, f 2, 1], fun h0 ↦ by have h3 := congrFun h0 3; simp at h3, ?_⟩
    rw [weightedSumSquares_apply, Fin.sum_univ_four]
    simp [c]; ring
  · rw [QuadraticMap.not_anisotropic_iff_exists]
    refine ⟨![f 3, 1, 1], fun h0 ↦ by have h2 := congrFun h0 2; simp at h2, ?_⟩
    rw [weightedSumSquares_apply, Fin.sum_univ_three]
    simp [c]; linear_combination -hf

private lemma hilbertSymbol_eq_of_isSquare_mul_div {F : Type*} [Field F]
    {a b b' g : Fˣ} (hbb' : IsSquare (b' * b)) (hbg : IsSquare (b / g)) :
    TauCeti.hilbertSymbol a b' = TauCeti.hilbertSymbol a g := by
  refine TauCeti.hilbertSymbol_congr_sq _ _ _ _ (IsSquare.mul_self _) ?_
  obtain ⟨u₁, hu₁⟩ := hbb'
  obtain ⟨u₂, hu₂⟩ := hbg
  refine ⟨u₁ * u₂⁻¹, ?_⟩
  have hu₂' : b = (u₂ * u₂) * g := eq_mul_of_div_eq hu₂
  calc b' * g = (b' * b) * b⁻¹ * g := by group
    _ = (u₁ * u₁) * ((u₂ * u₂) * g)⁻¹ * g := by rw [hu₁, hu₂']
    _ = (u₁ * u₂⁻¹) * (u₁ * u₂⁻¹) := by
          apply Units.ext; push_cast; field_simp [Units.ne_zero]

private lemma isSquare_unitAtFinitePlace_mul {v : HeightOneSpectrum (𝓞 K)}
    {b' b : Kˣ} (hbb' : IsSquare (b' * b)) :
    IsSquare (v.unitAtFinitePlace b' * v.unitAtFinitePlace b) := by
  rw [← map_mul]; exact hbb'.map v.unitAtFinitePlace

private lemma len4System_of_witness
    {_ : DecidableEq (HeightOneSpectrum (𝓞 K))} {a c b : Kˣ}
    (ha_pos : ∀ w : {w : InfinitePlace K // w.IsReal}, 0 < embedding_of_isReal w.2 (a : K))
    {S : Finset (HeightOneSpectrum (𝓞 K))} (hS : IsLen3ValidPrimeSet a S)
    {g h : NumberField.dyadicOddPrimeFinset K → Kˣ} (hgh : IsLen4AuxPairs a g h)
    (hc1 : ¬ (QuadraticMap.weightedSumSquares K ![1, 1, 1, (c : K)] :
        _root_.QuadraticForm K (Fin 4 → K)).Anisotropic)
    (hc2 : ¬ (QuadraticMap.weightedSumSquares K ![1, -(a : K), -(c : K)] :
        _root_.QuadraticForm K (Fin 3 → K)).Anisotropic)
    {q : HeightOneSpectrum (𝓞 K)}
    (hb_wit : NumberField.IsLeepWadsworthFamilyWitness S
      (fun v : S ↦ if hvD : v.1 ∈ NumberField.dyadicOddPrimeFinset K then
        v.1.unitAtFinitePlace (g ⟨v.1, hvD⟩) else v.1.unitAtFinitePlace c)
      (fun w : {w : InfinitePlace K // w.IsReal} ↦ TauCeti.unitAtRealPlace w c) q b)
    {k : ℕ} {κ : Fin k → Kˣ}
    (B : Module.Basis (Fin k) (ZMod 2) (NumberField.singularSquareClasses (insert q S)))
    (hB : ∀ j, (B j : TauCeti.SquareClassGroup K) = TauCeti.squareClass (κ j)) :
    ∃ ξ : Fin k → ZMod 2, IsLen4SystemSolution a (insert q S) h κ ξ := by
  classical
  have hb_sing : TauCeti.squareClass b ∈ NumberField.singularSquareClasses (insert q S) := by
    rw [NumberField.squareClass_mem_singularSquareClasses_iff]
    intro v hv
    rw [NumberField.ordAt_def]
    exact hb_wit.2.2.1 v (by simpa using hv)
  obtain ⟨ξ, hξ_eq⟩ := exists_coords_squareClass_eq B hB hb_sing
  set b' := len3CandidateOfCoords κ ξ
  have hbb' : IsSquare (b' * b) := (TauCeti.squareClass_eq_iff_isSquare_mul b' b).mp hξ_eq
  refine ⟨ξ, funext fun w ↦ ?_, funext fun d ↦ ?_, funext fun p ↦ ?_⟩
  · -- Row `w` of `A *ᵥ ξ = u`: `b'` is negative at every real place `w`.
    rw [len4VecU, len4MatrixA, len3MatrixA_mulVec_eq_one_iff]
    have hwc1 := (QuadraticForm.isLocallyIsotropic_iff _).mp
      ((QuadraticForm.isLocallyIsotropic_iff_not_anisotropic_univ _
        (by rw [Module.finrank_fin_fun]; omega)).mpr hc1)
    have hwc1' := (not_congr (Equivalent.anisotropic_iff
      ⟨QuadraticForm.atRealPlaceWeightedSumSquares w ![1, 1, 1, (c : K)]⟩)).mp (hwc1.2 w)
    rw [QuadraticMap.not_anisotropic_iff_exists] at hwc1'
    obtain ⟨x, hx0, hxq⟩ := hwc1'
    rw [weightedSumSquares_apply, Fin.sum_univ_four] at hxq
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
      map_one, smul_eq_mul, one_mul, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val] at hxq
    have hc_neg : embedding_of_isReal w.2 (c : K) < 0 := by
      by_contra hnonneg; push Not at hnonneg
      have hc_pos : 0 < embedding_of_isReal w.2 (c : K) :=
        (((map_ne_zero (embedding_of_isReal w.2)).mpr c.ne_zero).lt_or_gt.resolve_left
          (not_lt.mpr hnonneg))
      have hx3 : x 3 = 0 := by
        by_contra hx30
        have hpos : 0 < embedding_of_isReal w.2 (c : K) * (x 3 * x 3) :=
          mul_pos hc_pos (mul_self_pos.mpr hx30)
        linarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
      rw [hx3] at hxq
      have hx0' : x 0 = 0 := by
        nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
      have hx1' : x 1 = 0 := by
        nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
      have hx2' : x 2 = 0 := by
        nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1), mul_self_nonneg (x 2)]
      exact hx0 (funext fun i ↦ by fin_cases i <;> assumption)
    obtain ⟨u₁, hu₁⟩ := hb_wit.2.2.2.1 w
    obtain ⟨u₂, hu₂⟩ := hbb'
    have hu₁' := congrArg Units.val hu₁
    have hu₂' := congrArg Units.val hu₂
    simp only [Units.val_div_eq_div_val, Units.val_mul, TauCeti.unitAtRealPlace_apply] at hu₁' hu₂'
    have hprod_pos : 0 < embedding_of_isReal w.2 (b' : K) * embedding_of_isReal w.2 (c : K) := by
      have hb_eq : embedding_of_isReal w.2 (b : K) =
          (u₁ : ℝ) ^ 2 * embedding_of_isReal w.2 (c : K) := by
        have hc0 : embedding_of_isReal w.2 (c : K) ≠ 0 :=
          (map_ne_zero (embedding_of_isReal w.2)).mpr c.ne_zero
        field_simp [hc0] at hu₁'; linear_combination hu₁'
      have hb'b : embedding_of_isReal w.2 (b' : K) * embedding_of_isReal w.2 (b : K) =
          (embedding_of_isReal w.2 u₂) ^ 2 := by rw [← map_mul, hu₂', map_mul, _root_.sq]
      have hb'c_sq : embedding_of_isReal w.2 (b' : K) * embedding_of_isReal w.2 (c : K) *
          (u₁ : ℝ) ^ 2 = (embedding_of_isReal w.2 u₂) ^ 2 := by
        linear_combination hb'b - embedding_of_isReal w.2 (b' : K) * hb_eq
      have hu₂0 : embedding_of_isReal w.2 u₂ ≠ 0 :=
        (map_ne_zero (embedding_of_isReal w.2)).mpr u₂.ne_zero
      have hu₁_pos : 0 < (u₁ : ℝ) ^ 2 := sq_pos_of_ne_zero u₁.ne_zero
      have hsq_pos : 0 < (embedding_of_isReal w.2 u₂) ^ 2 := sq_pos_of_ne_zero hu₂0
      by_contra h'; push Not at h'; nlinarith
    by_contra h'; push Not at h'; nlinarith
  · -- Row `d` of `B *ᵥ ξ = v`: `(h d, b')_d = -1` since `b' = g d` mod squares at `d`.
    rw [len4VecV, len4MatrixB_mulVec_eq_one_iff]
    have hdS : d.1 ∈ S := hS.1 (NumberField.dyadicOddPrimeFinset_subset_dyadicPrimeFinset d.2)
    have hbg : IsSquare (d.1.unitAtFinitePlace b / d.1.unitAtFinitePlace (g d)) := by
      have h := hb_wit.2.2.2.2 ⟨d.1, hdS⟩; dsimp only at h
      split_ifs at h with hD
      · exact h
      · exact absurd d.2 hD
    rw [← (hgh d).2, TauCeti.hilbertSymbol_comm (d.1.unitAtFinitePlace (g d))]
    exact hilbertSymbol_eq_of_isSquare_mul_div (isSquare_unitAtFinitePlace_mul hbb') hbg
  · -- Row `p` of `C *ᵥ ξ = w`: `(a, b')_p = 1` for all `p ∈ insert q S`.
    rw [len4VecW, len4MatrixC, len3MatrixC_mulVec_eq_zero_iff]
    by_cases hpS : p.1 ∈ S
    · by_cases hpD : p.1 ∈ NumberField.dyadicOddPrimeFinset K
      · have hbg : IsSquare (p.1.unitAtFinitePlace b / p.1.unitAtFinitePlace (g ⟨p.1, hpD⟩)) := by
          have h := hb_wit.2.2.2.2 ⟨p.1, hpS⟩; dsimp only at h
          rw [dite_eq_left hpD] at h; exact h
        rw [← (hgh ⟨p.1, hpD⟩).1]
        exact hilbertSymbol_eq_of_isSquare_mul_div (isSquare_unitAtFinitePlace_mul hbb') hbg
      · have hbc : IsSquare (p.1.unitAtFinitePlace b / p.1.unitAtFinitePlace c) := by
          have h := hb_wit.2.2.2.2 ⟨p.1, hpS⟩; dsimp only at h
          rw [dite_eq_right hpD] at h; exact h
        have hloc_c := (QuadraticForm.isLocallyIsotropic_iff _).mp
          ((QuadraticForm.isLocallyIsotropic_iff_not_anisotropic_univ _
            (by rw [Module.finrank_fin_fun])).mpr hc2)
        have hpc := (not_congr (Equivalent.anisotropic_iff
          ⟨QuadraticForm.atFinitePlaceWeightedSumSquares p.1 ![1, -(a : K), -(c : K)]⟩)).mp
          (hloc_c.1 p.1)
        let _ : Invertible (2 : p.1.adicCompletion K) := invertibleOfNonzero two_ne_zero
        have hhp : TauCeti.presentedForm
            ⟨3, ![1, -(p.1.unitAtFinitePlace a), -(p.1.unitAtFinitePlace c)]⟩ =
            QuadraticMap.weightedSumSquares (p.1.adicCompletion K)
              ![1, -(p.1.unitAtFinitePlace a : p.1.adicCompletion K),
                -(p.1.unitAtFinitePlace c : p.1.adicCompletion K)] := by
          rw [TauCeti.presentedForm_eq_weightedSumSquares_coe]
          congr 1; ext i; fin_cases i <;> simp
        have hvec : (fun i ↦ algebraMap K (p.1.adicCompletion K) (![1, -(a : K), -(c : K)] i)) =
            ![1, -(p.1.unitAtFinitePlace a : p.1.adicCompletion K),
              -(p.1.unitAtFinitePlace c : p.1.adicCompletion K)] := by
          ext i; fin_cases i <;> simp [p.1.unitAtFinitePlace_apply]
        have hpac :
            TauCeti.hilbertSymbol (p.1.unitAtFinitePlace a) (p.1.unitAtFinitePlace c) = 1 := by
          rw [hvec, ← hhp, TauCeti.not_anisotropic_presentedForm_three_iff] at hpc
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons,
            TauCeti.hilbertSymbol_one_left, one_mul, mul_neg, neg_mul, neg_neg] at hpc
          have h2 : (2 : p.1.adicCompletion K) ≠ 0 := Invertible.ne_zero 2
          have hsym : TauCeti.hilbertSymbol (-(p.1.unitAtFinitePlace a))
              (-(p.1.unitAtFinitePlace c)) =
              TauCeti.hilbertSymbol (-1 : (p.1.adicCompletion K)ˣ)
                (-(p.1.unitAtFinitePlace a * p.1.unitAtFinitePlace c)) *
              TauCeti.hilbertSymbol (p.1.unitAtFinitePlace a) (p.1.unitAtFinitePlace c) := by
            rw [neg_eq_neg_one_mul (p.1.unitAtFinitePlace a),
              neg_eq_neg_one_mul (p.1.unitAtFinitePlace c),
              neg_eq_neg_one_mul (p.1.unitAtFinitePlace a * p.1.unitAtFinitePlace c),
              TauCeti.hilbertSymbol_mul_left h2, TauCeti.hilbertSymbol_mul_right h2,
              TauCeti.hilbertSymbol_mul_right h2, TauCeti.hilbertSymbol_mul_right h2,
              TauCeti.hilbertSymbol_mul_right h2,
              TauCeti.hilbertSymbol_comm (p.1.unitAtFinitePlace a) (-1)]
            rcases Int.units_eq_one_or (TauCeti.hilbertSymbol (-1 : (p.1.adicCompletion K)ˣ) (-1))
              with h1 | h1 <;>
              rcases Int.units_eq_one_or
                (TauCeti.hilbertSymbol (-1 : (p.1.adicCompletion K)ˣ) (p.1.unitAtFinitePlace a))
                with h2' | h2' <;>
              rcases Int.units_eq_one_or
                (TauCeti.hilbertSymbol (-1 : (p.1.adicCompletion K)ˣ) (p.1.unitAtFinitePlace c))
                with h3 | h3 <;>
              rcases Int.units_eq_one_or
                (TauCeti.hilbertSymbol (p.1.unitAtFinitePlace a) (p.1.unitAtFinitePlace c))
                with h4 | h4 <;>
              (simp only [h1, h2', h3, h4]; decide)
          rw [hsym] at hpc
          rcases Int.units_eq_one_or
            (TauCeti.hilbertSymbol (-1 : (p.1.adicCompletion K)ˣ)
              (-(p.1.unitAtFinitePlace a * p.1.unitAtFinitePlace c))) with h1 | h1 <;>
            rcases Int.units_eq_one_or
              (TauCeti.hilbertSymbol (p.1.unitAtFinitePlace a) (p.1.unitAtFinitePlace c))
              with h4 | h4 <;>
            simp [h1, h4] at hpc ⊢
        rw [← hpac]
        exact hilbertSymbol_eq_of_isSquare_mul_div (isSquare_unitAtFinitePlace_mul hbb') hbc
    · -- `p = q`: apply Hilbert's product formula to `(a, b')`!
      have hpq : p.1 = q := (Finset.mem_insert.mp p.2).resolve_right hpS
      have hprod := TauCeti.hilbertSymbol_productFormula a b'
      have hfin_other : ∀ r : HeightOneSpectrum (𝓞 K), r ≠ p.1 →
          TauCeti.hilbertSymbol (r.unitAtFinitePlace a) (r.unitAtFinitePlace b') = 1 := by
        intro r hrp
        by_cases hrS : r ∈ S
        · by_cases hrD : r ∈ NumberField.dyadicOddPrimeFinset K
          · have hbg : IsSquare (r.unitAtFinitePlace b / r.unitAtFinitePlace (g ⟨r, hrD⟩)) := by
              have h := hb_wit.2.2.2.2 ⟨r, hrS⟩; dsimp only at h
              rw [dite_eq_left hrD] at h; exact h
            rw [← (hgh ⟨r, hrD⟩).1]
            exact hilbertSymbol_eq_of_isSquare_mul_div (isSquare_unitAtFinitePlace_mul hbb') hbg
          · have hbc : IsSquare (r.unitAtFinitePlace b / r.unitAtFinitePlace c) := by
              have h := hb_wit.2.2.2.2 ⟨r, hrS⟩; dsimp only at h
              rw [dite_eq_right hrD] at h; exact h
            have hloc_c := (QuadraticForm.isLocallyIsotropic_iff _).mp
              ((QuadraticForm.isLocallyIsotropic_iff_not_anisotropic_univ _
                (by rw [Module.finrank_fin_fun])).mpr hc2)
            have hrc := (not_congr (Equivalent.anisotropic_iff
              ⟨QuadraticForm.atFinitePlaceWeightedSumSquares r ![1, -(a : K), -(c : K)]⟩)).mp
              (hloc_c.1 r)
            let _ : Invertible (2 : r.adicCompletion K) := invertibleOfNonzero two_ne_zero
            have hhp : TauCeti.presentedForm
                ⟨3, ![1, -(r.unitAtFinitePlace a), -(r.unitAtFinitePlace c)]⟩ =
                QuadraticMap.weightedSumSquares (r.adicCompletion K)
                  ![1, -(r.unitAtFinitePlace a : r.adicCompletion K),
                    -(r.unitAtFinitePlace c : r.adicCompletion K)] := by
              rw [TauCeti.presentedForm_eq_weightedSumSquares_coe]
              congr 1; ext i; fin_cases i <;> simp
            have hvec : (fun i ↦ algebraMap K (r.adicCompletion K) (![1, -(a : K), -(c : K)] i)) =
                ![1, -(r.unitAtFinitePlace a : r.adicCompletion K),
                  -(r.unitAtFinitePlace c : r.adicCompletion K)] := by
              ext i; fin_cases i <;> simp [r.unitAtFinitePlace_apply]
            have hrac :
                TauCeti.hilbertSymbol (r.unitAtFinitePlace a) (r.unitAtFinitePlace c) = 1 := by
              rw [hvec, ← hhp, TauCeti.not_anisotropic_presentedForm_three_iff] at hrc
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
                Matrix.head_cons, Matrix.tail_cons,
                TauCeti.hilbertSymbol_one_left, one_mul, mul_neg, neg_mul, neg_neg] at hrc
              have h2 : (2 : r.adicCompletion K) ≠ 0 := Invertible.ne_zero 2
              have hsym : TauCeti.hilbertSymbol (-(r.unitAtFinitePlace a))
                  (-(r.unitAtFinitePlace c)) =
                  TauCeti.hilbertSymbol (-1 : (r.adicCompletion K)ˣ)
                    (-(r.unitAtFinitePlace a * r.unitAtFinitePlace c)) *
                  TauCeti.hilbertSymbol (r.unitAtFinitePlace a) (r.unitAtFinitePlace c) := by
                rw [neg_eq_neg_one_mul (r.unitAtFinitePlace a),
                  neg_eq_neg_one_mul (r.unitAtFinitePlace c),
                  neg_eq_neg_one_mul (r.unitAtFinitePlace a * r.unitAtFinitePlace c),
                  TauCeti.hilbertSymbol_mul_left h2, TauCeti.hilbertSymbol_mul_right h2,
                  TauCeti.hilbertSymbol_mul_right h2, TauCeti.hilbertSymbol_mul_right h2,
                  TauCeti.hilbertSymbol_mul_right h2,
                  TauCeti.hilbertSymbol_comm (r.unitAtFinitePlace a) (-1)]
                rcases Int.units_eq_one_or (TauCeti.hilbertSymbol (-1 : (r.adicCompletion K)ˣ) (-1))
                  with h1 | h1 <;>
                  rcases Int.units_eq_one_or
                    (TauCeti.hilbertSymbol (-1 : (r.adicCompletion K)ˣ) (r.unitAtFinitePlace a))
                    with h2' | h2' <;>
                  rcases Int.units_eq_one_or
                    (TauCeti.hilbertSymbol (-1 : (r.adicCompletion K)ˣ) (r.unitAtFinitePlace c))
                    with h3 | h3 <;>
                  rcases Int.units_eq_one_or
                    (TauCeti.hilbertSymbol (r.unitAtFinitePlace a) (r.unitAtFinitePlace c))
                    with h4 | h4 <;>
                  (simp only [h1, h2', h3, h4]; decide)
              rw [hsym] at hrc
              rcases Int.units_eq_one_or
                (TauCeti.hilbertSymbol (-1 : (r.adicCompletion K)ˣ)
                  (-(r.unitAtFinitePlace a * r.unitAtFinitePlace c))) with h1 | h1 <;>
                rcases Int.units_eq_one_or
                  (TauCeti.hilbertSymbol (r.unitAtFinitePlace a) (r.unitAtFinitePlace c))
                  with h4 | h4 <;>
                simp [h1, h4] at hrc ⊢
            rw [← hrac]
            exact hilbertSymbol_eq_of_isSquare_mul_div (isSquare_unitAtFinitePlace_mul hbb') hbc
        · have hr_not' : r ∉ insert q (S : Set (HeightOneSpectrum (𝓞 K))) := by
            simp [hpq ▸ hrp, hrS]
          have hbr : Even (NumberField.ordAt r b) := by
            rw [NumberField.ordAt_def]
            exact hb_wit.2.2.1 r hr_not'
          have hb'r : Even (NumberField.ordAt r b') := by
            have hsq := NumberField.even_ordAt_of_isSquare hbb' r
            rw [NumberField.ordAt_mul] at hsq
            exact (Int.even_add.mp hsq).mpr hbr
          exact NumberField.hilbertSymbol_unitAtFinitePlace_eq_one_of_not_mem_two_of_even_ordAt
            (hS.not_mem_two hrS) (hS.even_ordAt hrS) hb'r
      have hreal_all : ∀ w : {w : InfinitePlace K // w.IsReal},
          TauCeti.hilbertSymbol (TauCeti.unitAtRealPlace w a)
            (TauCeti.unitAtRealPlace w b') = 1 := by
        intro w
        rw [TauCeti.hilbertSymbol_real_eq_one_iff]
        left
        simpa [TauCeti.unitAtRealPlace_apply] using ha_pos w
      rw [finprod_eq_single _ p.1 hfin_other,
        Finset.prod_eq_one (fun w _ ↦ hreal_all w), mul_one] at hprod
      exact hprod

/-- **Positive-Dirichlet-density solvability of `(\spadesuit)` after appending one prime `q ∉ S`**
via Leep–Wadsworth family approximation (`lines 399–455` of `SolveSOS.tex`). -/
theorem exists_positiveDensity_prime_insert_solvable_len4System
    {_ : DecidableEq (HeightOneSpectrum (𝓞 K))} {a : Kˣ}
    (hla : Ring.sumSqLength (a : K) = 4) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : IsLen3ValidPrimeSet a S) {g h : NumberField.dyadicOddPrimeFinset K → Kˣ}
    (hgh : IsLen4AuxPairs a g h) :
    ∃ (P : Set (HeightOneSpectrum (𝓞 K))) (δ : ℝ),
      0 < δ ∧ NumberField.Set.HasDirichletDensity P δ ∧
      ∀ q ∈ P, q ∉ S ∧ ∀ {k : ℕ} {κ : Fin k → Kˣ}
        (B : Module.Basis (Fin k) (ZMod 2) (NumberField.singularSquareClasses (insert q S))),
        (∀ j, (B j : TauCeti.SquareClassGroup K) = TauCeti.squareClass (κ j)) →
        ∃ ξ : Fin k → ZMod 2, IsLen4SystemSolution a (insert q S) h κ ξ := by
  classical
  have ha_pos : ∀ w : {w : InfinitePlace K // w.IsReal}, 0 < embedding_of_isReal w.2 (a : K) :=
    (NumberField.mem_sumSqBounded_four_iff_forall_realPlace_pos a).mp
      (((Ring.sumSqLength_eq_nat_iff (n := 4) (by omega)).mp hla).1)
  obtain ⟨c, hc1, hc2⟩ := exists_witness_c_of_sumSqLength_eq_four hla
  let γFin : ∀ v : S, (v.1.adicCompletion K)ˣ := fun v ↦
    if hvD : v.1 ∈ NumberField.dyadicOddPrimeFinset K then
      v.1.unitAtFinitePlace (g ⟨v.1, hvD⟩)
    else
      v.1.unitAtFinitePlace c
  let γReal : {w : InfinitePlace K // w.IsReal} → ℝˣ := fun w ↦ TauCeti.unitAtRealPlace w c
  obtain ⟨P, δ, hδ, hdens, hP⟩ :=
    NumberField.exists_positiveDensity_leepWadsworth_family S γFin γReal
  refine ⟨P, δ, hδ, hdens, fun q hqP ↦ ?_⟩
  obtain ⟨b, hb_wit⟩ := hP q hqP
  exact ⟨hb_wit.1, fun B hB ↦ len4System_of_witness ha_pos hS hgh hc1 hc2 hb_wit B hB⟩

/-- **Deterministic prime-search termination for Algorithm 4**: exhaustive search over rational
primes `p ≥ 3` and primes `q` of `𝓞 K` over `(p : ℤ)` terminates in finitely many steps with a
prime `q ∉ S` making `(\spadesuit)` solvable on `insert q S`. -/
theorem exists_rationalPrime_ge_three_above_solvable_len4System
    {_ : DecidableEq (HeightOneSpectrum (𝓞 K))} {a : Kˣ}
    (hla : Ring.sumSqLength (a : K) = 4) {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : IsLen3ValidPrimeSet a S) {g h : NumberField.dyadicOddPrimeFinset K → Kˣ}
    (hgh : IsLen4AuxPairs a g h) :
    ∃ (p : ℕ) (q : HeightOneSpectrum (𝓞 K)),
      Nat.Prime p ∧ 3 ≤ p ∧ Ideal.LiesOver q.asIdeal (Ideal.span {(p : ℤ)}) ∧
      q ∉ S ∧ ∀ {k : ℕ} {κ : Fin k → Kˣ}
        (B : Module.Basis (Fin k) (ZMod 2) (NumberField.singularSquareClasses (insert q S))),
        (∀ j, (B j : TauCeti.SquareClassGroup K) = TauCeti.squareClass (κ j)) →
        ∃ ξ : Fin k → ZMod 2, IsLen4SystemSolution a (insert q S) h κ ξ := by
  classical
  obtain ⟨P, δ, hδ, hdens, hP⟩ := exists_positiveDensity_prime_insert_solvable_len4System hla hS hgh
  have hP_inf : P.Infinite := hdens.infinite hδ.ne'
  let S2 : Set (HeightOneSpectrum (𝓞 K)) :=
    (NumberField.dyadicPrimeFinset K : Set (HeightOneSpectrum (𝓞 K)))
  have hdiff_inf : (P \ S2).Infinite := hP_inf.sdiff (NumberField.dyadicPrimeFinset K).finite_toSet
  obtain ⟨q, hqP, hqS2⟩ := hdiff_inf.nonempty
  have hq_not_two : (2 : 𝓞 K) ∉ q.asIdeal := by
    intro h2
    apply hqS2
    change q ∈ NumberField.dyadicPrimeFinset K
    rw [← Finset.mem_coe, NumberField.dyadicPrimeFinset_def]
    exact h2
  have hchar : ringChar (𝓞 K ⧸ q.asIdeal) ≠ 2 := by
    intro hc2
    have h0 : ((2 : ℕ) : 𝓞 K ⧸ q.asIdeal) = 0 := by rw [← hc2, CharP.cast_eq_zero]
    change Ideal.Quotient.mk q.asIdeal (2 : 𝓞 K) = 0 at h0
    rw [Ideal.Quotient.eq_zero_iff_mem] at h0
    exact hq_not_two h0
  let p := ringChar (𝓞 K ⧸ q.asIdeal)
  have hp_prime : Nat.Prime p := CharP.prime_ringChar (𝓞 K ⧸ q.asIdeal)
  have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
  have hlies : Ideal.LiesOver q.asIdeal (Ideal.span {(p : ℤ)}) := by
    refine ⟨Ideal.ext fun z ↦ ?_⟩
    rw [Ideal.mem_span_singleton, Ideal.mem_comap]
    have hiff : algebraMap ℤ (𝓞 K) z ∈ q.asIdeal ↔ (p : ℤ) ∣ z := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← RingHom.comp_apply]
      have hcomp : (Ideal.Quotient.mk q.asIdeal).comp (algebraMap ℤ (𝓞 K)) =
          Int.castRingHom (𝓞 K ⧸ q.asIdeal) := Subsingleton.elim _ _
      rw [hcomp, eq_intCast, CharP.intCast_eq_zero_iff (𝓞 K ⧸ q.asIdeal) p]
    exact hiff.symm
  exact ⟨p, q, hp_prime, hp3, hlies, (hP q hqP).1, (hP q hqP).2⟩

end AlgorithmFourProofOfCorrectness

/-! ### 4. Reduction to Algorithm 3 on `-b` and complete Algorithm 4 correctness -/

section AlgorithmFourCorrectness

variable {K : Type*} [Field K] [NumberField K]

/-- If `ℓ(a) = 4` and both `⟨1, 1, 1, b⟩` and `⟨1, -a, -b⟩` are isotropic over `K`, then
`ℓ(-b) = 3` (so Algorithm 3 applies to `-b`) and there exists `z : QuadraticAlgebra K a 0` with
`z.norm = b` and `z.im ≠ 0` (`lines 386–394` of `SolveSOS.tex`). -/
theorem sumSqLength_neg_eq_three_of_len4Forms {a b : Kˣ}
    (hla : Ring.sumSqLength (a : K) = 4)
    (hq1 : ¬ (QuadraticMap.weightedSumSquares K ![1, 1, 1, (b : K)] :
        _root_.QuadraticForm K (Fin 4 → K)).Anisotropic)
    (hq2 : ¬ (QuadraticMap.weightedSumSquares K ![1, -(a : K), -(b : K)] :
        _root_.QuadraticForm K (Fin 3 → K)).Anisotropic) :
    Ring.sumSqLength (-(b : K)) = 3 ∧
      ∃ z : QuadraticAlgebra K (a : K) 0, z.norm = (b : K) ∧ z.im ≠ 0 := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have hs4 := four_le_stufe_of_exists_sumSqLength_eq_four ⟨a, hla⟩
  have hnsq_a : ¬ IsSquare (a : K) := by
    intro hsq
    have h1 := Ring.sumSqLength_eq_one_iff.mpr hsq
    rw [h1] at hla; norm_num at hla
  -- From isotropy of `⟨1, 1, 1, b⟩` and `4 ≤ s(K)`, `-b` is a sum of 3 squares.
  rw [QuadraticMap.not_anisotropic_iff_exists] at hq1
  obtain ⟨x, hx0, hxq1⟩ := hq1
  rw [weightedSumSquares_apply, Fin.sum_univ_four] at hxq1
  simp only [Fin.isValue, Matrix.cons_val_zero, smul_eq_mul, one_mul, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hxq1
  have hx3 : x 3 ≠ 0 := by
    intro h0; rw [h0] at hxq1
    have hu_ne : ![x 0, x 1, x 2] ≠ 0 := fun h123 ↦ hx0 (funext fun i ↦ by
      fin_cases i
      · exact congrFun h123 0
      · exact congrFun h123 1
      · exact congrFun h123 2
      · exact h0)
    have h123_zero : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0 := by linear_combination hxq1
    by_cases hx0_0 : x 0 ≠ 0
    · have hst2 : Ring.stufe K ≤ 2 := by
        rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Ring.stufe_le_nat_iff (by omega),
          Ring.mem_sumSqBounded_two_iff]
        exact ⟨x 1 / x 0, x 2 / x 0, by field_simp [hx0_0]; linear_combination -h123_zero⟩
      exact not_lt_of_ge hst2 (lt_of_lt_of_le (by norm_num) hs4)
    · push Not at hx0_0
      have hx1_0 : x 1 ≠ 0 := fun h1 ↦ hu_ne (funext fun i ↦ by
        fin_cases i
        · exact hx0_0
        · exact h1
        · change x 2 = 0
          exact sq_eq_zero_iff.mp (by linear_combination h123_zero - hx0_0 * x 0 - h1 * x 1))
      have hst1 : Ring.stufe K ≤ 1 := by
        rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, Ring.stufe_le_nat_iff (by omega),
          Ring.mem_sumSqBounded_one_iff]
        exact ⟨x 2 / x 1, by field_simp [hx1_0]; linear_combination -h123_zero + hx0_0 * x 0⟩
      exact not_lt_of_ge hst1 (lt_of_lt_of_le (by norm_num) hs4)
  have hnegb_le3 : Ring.sumSqLength (-(b : K)) ≤ 3 := by
    rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, Ring.sumSqLength_le_nat_iff (by omega),
      Ring.mem_sumSqBounded_iff]
    refine ⟨![x 0 / x 3, x 1 / x 3, x 2 / x 3], ?_⟩
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hx3]
    linear_combination -hxq1
  -- From isotropy of `⟨1, -a, -b⟩` and `¬ IsSquare a`, extract `z = y₀/y₂ + (y₁/y₂) √a`
  -- with norm `b`.
  rw [QuadraticMap.not_anisotropic_iff_exists] at hq2
  obtain ⟨y, hy0, hyq2⟩ := hq2
  rw [weightedSumSquares_apply, Fin.sum_univ_three] at hyq2
  simp only [Fin.isValue, Matrix.cons_val_zero, smul_eq_mul, one_mul,
    Matrix.cons_val_one, neg_mul, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hyq2
  have hy2 : y 2 ≠ 0 := by
    intro h0; rw [h0] at hyq2
    have hy1 : y 1 ≠ 0 := fun h1 ↦ hy0 (funext fun i ↦ by
      fin_cases i
      · exact sq_eq_zero_iff.mp (by simpa [h0, h1] using hyq2)
      · exact h1
      · exact h0)
    exact hnsq_a ⟨y 0 / y 1, by field_simp [hy1]; linear_combination -hyq2⟩
  let z : QuadraticAlgebra K (a : K) 0 := ⟨y 0 / y 2, y 1 / y 2⟩
  have hz : z.norm = (b : K) := by
    rw [QuadraticAlgebra.norm_def]
    simp only [z, zero_mul, add_zero]
    field_simp [hy2]
    linear_combination hyq2
  have hz_im : z.im ≠ 0 := by
    intro him0
    have hb_sq : (b : K) = z.re ^ 2 := by rw [← hz, QuadraticAlgebra.norm_def, him0]; ring
    generalize z.re = zr at hb_sq
    have hz_re0 : zr ≠ 0 := fun h0 ↦ b.ne_zero (by rw [hb_sq, h0]; ring)
    have ha_le3 : Ring.sumSqLength (a : K) ≤ 3 := by
      rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, Ring.sumSqLength_le_nat_iff (by omega),
        Ring.mem_sumSqBounded_iff]
      refine ⟨![(x 0 / x 3) / zr, (x 1 / x 3) / zr, (x 2 / x 3) / zr], ?_⟩
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h3sum : (x 0 / x 3) ^ 2 + (x 1 / x 3) ^ 2 + (x 2 / x 3) ^ 2 = -(zr ^ 2) := by
        have h3b : (x 0 / x 3) ^ 2 + (x 1 / x 3) ^ 2 + (x 2 / x 3) ^ 2 = -(b : K) := by
          field_simp [hx3]; linear_combination hxq1
        rw [h3b, hb_sq]
      -- Since `-1 = ((x 0 / x 3)/zr)^2 + ((x 1 / x 3)/zr)^2 + ((x 2 / x 3)/zr)^2`,
      -- `s(K) ≤ 3`, contradicting `4 ≤ s(K)`.
      exfalso
      have hst3 : Ring.stufe K ≤ 3 := by
        rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, Ring.stufe_le_nat_iff (by omega),
          Ring.mem_sumSqBounded_iff]
        refine ⟨![(x 0 / x 3) / zr, (x 1 / x 3) / zr, (x 2 / x 3) / zr], ?_⟩
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        symm
        calc ((x 0 / x 3) / zr) ^ 2 + ((x 1 / x 3) / zr) ^ 2 + ((x 2 / x 3) / zr) ^ 2
            = ((x 0 / x 3) ^ 2 + (x 1 / x 3) ^ 2 + (x 2 / x 3) ^ 2) / zr ^ 2 := by ring
          _ = -(zr ^ 2) / zr ^ 2 := by rw [h3sum]
          _ = -1 := by field_simp [hz_re0]
      exact not_lt_of_ge hst3 (lt_of_lt_of_le (by norm_num) hs4)
    rw [hla] at ha_le3; norm_num at ha_le3
  -- Finally, `ℓ(-b) ≥ 3` because `ℓ(-b) ≤ 2` would give `ℓ(a) ≤ 3` via
  -- `a = (-b + y₀²/y₂²) / (y₁²/y₂²)`.
  have hnegb_ge3 : 3 ≤ Ring.sumSqLength (-(b : K)) := by
    by_contra hlt3
    push Not at hlt3
    have hle2 : Ring.sumSqLength (-(b : K)) ≤ 2 := by
      cases hl : Ring.sumSqLength (-(b : K)) with
      | top => rw [hl] at hlt3; exact absurd hlt3 (not_lt_of_ge le_top)
      | coe n =>
        rw [hl] at hlt3
        have hn : n < 3 := by exact_mod_cast hlt3
        have hn2 : n ≤ 2 := by omega
        exact_mod_cast hn2
    obtain ⟨u₁, u₂, hu⟩ := Ring.mem_sumSqBounded_two_iff.mp
      ((Ring.sumSqLength_le_nat_iff (by omega)).mp hle2)
    have hz' : z.re ^ 2 - (a : K) * z.im ^ 2 = (b : K) := by
      rw [QuadraticAlgebra.norm_def] at hz; linear_combination hz
    have ha_le3 : Ring.sumSqLength (a : K) ≤ 3 := by
      rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, Ring.sumSqLength_le_nat_iff (by omega),
        Ring.mem_sumSqBounded_iff]
      refine ⟨![u₁ / z.im, u₂ / z.im, z.re / z.im], ?_⟩
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hz_im]
      linear_combination hu - hz'
    rw [hla] at ha_le3; norm_num at ha_le3
  exact ⟨le_antisymm hnegb_le3 hnegb_ge3, z, hz, hz_im⟩

omit [NumberField K] in
/-- **Correctness of Step 10 of Algorithm 4** (`line 394` of `SolveSOS.tex`): if `ℓ(a) = 4`,
`-b = d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2`, `z.norm = b`, and `z.im ≠ 0`, then
`c_i = d_i / z.im` (`i = 1, ..., 4`, `d₄ = z.re`) are all nonzero and satisfy
`a = c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + c₄ ^ 2`. -/
theorem algFourSquaresOfNormSols_correct (a : Kˣ)
    (hla : Ring.sumSqLength (a : K) = 4) {b d₁ d₂ d₃ : K}
    (hd123 : -b = d₁ ^ 2 + d₂ ^ 2 + d₃ ^ 2) {z : QuadraticAlgebra K (a : K) 0}
    (hz : z.norm = b) (hd₅ : z.im ≠ 0) :
    (algFourSquaresOfNormSols d₁ d₂ d₃ z.re z.im).1 ≠ 0 ∧
      (algFourSquaresOfNormSols d₁ d₂ d₃ z.re z.im).2.1 ≠ 0 ∧
      (algFourSquaresOfNormSols d₁ d₂ d₃ z.re z.im).2.2.1 ≠ 0 ∧
      (algFourSquaresOfNormSols d₁ d₂ d₃ z.re z.im).2.2.2 ≠ 0 ∧
      (a : K) =
        (algFourSquaresOfNormSols d₁ d₂ d₃ z.re z.im).1 ^ 2 +
        (algFourSquaresOfNormSols d₁ d₂ d₃ z.re z.im).2.1 ^ 2 +
        (algFourSquaresOfNormSols d₁ d₂ d₃ z.re z.im).2.2.1 ^ 2 +
        (algFourSquaresOfNormSols d₁ d₂ d₃ z.re z.im).2.2.2 ^ 2 := by
  have hz' : z.re ^ 2 - (a : K) * z.im ^ 2 = b := by
    rw [QuadraticAlgebra.norm_def] at hz; linear_combination hz
  have hsum : (a : K) =
      (d₁ / z.im) ^ 2 + (d₂ / z.im) ^ 2 + (d₃ / z.im) ^ 2 + (z.re / z.im) ^ 2 := by
    field_simp [hd₅]
    linear_combination hd123 - hz'
  have hnot_three (x y w : K) (hxyw : (a : K) = x ^ 2 + y ^ 2 + w ^ 2) : False := by
    have hle : Ring.sumSqLength (a : K) ≤ 3 := by
      rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) from rfl, Ring.sumSqLength_le_nat_iff (by omega),
        Ring.mem_sumSqBounded_iff]
      refine ⟨![x, y, w], ?_⟩
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      exact hxyw
    rw [hla] at hle; norm_num at hle
  refine ⟨fun h1 ↦ hnot_three (d₂ / z.im) (d₃ / z.im) (z.re / z.im) ?_,
    fun h2 ↦ hnot_three (d₁ / z.im) (d₃ / z.im) (z.re / z.im) ?_,
    fun h3 ↦ hnot_three (d₁ / z.im) (d₂ / z.im) (z.re / z.im) ?_,
    fun h4 ↦ hnot_three (d₁ / z.im) (d₂ / z.im) (d₃ / z.im) ?_, by
    simpa [algFourSquaresOfNormSols_def] using hsum⟩
  · simp only [algFourSquaresOfNormSols_fst] at h1
    calc (a : K) = (d₁ / z.im) ^ 2 + (d₂ / z.im) ^ 2 + (d₃ / z.im) ^ 2 + (z.re / z.im) ^ 2 := hsum
      _ = (d₂ / z.im) ^ 2 + (d₃ / z.im) ^ 2 + (z.re / z.im) ^ 2 := by rw [h1]; ring
  · simp only [algFourSquaresOfNormSols_snd_fst] at h2
    calc (a : K) = (d₁ / z.im) ^ 2 + (d₂ / z.im) ^ 2 + (d₃ / z.im) ^ 2 + (z.re / z.im) ^ 2 := hsum
      _ = (d₁ / z.im) ^ 2 + (d₃ / z.im) ^ 2 + (z.re / z.im) ^ 2 := by rw [h2]; ring
  · simp only [algFourSquaresOfNormSols_snd_snd_fst] at h3
    calc (a : K) = (d₁ / z.im) ^ 2 + (d₂ / z.im) ^ 2 + (d₃ / z.im) ^ 2 + (z.re / z.im) ^ 2 := hsum
      _ = (d₁ / z.im) ^ 2 + (d₂ / z.im) ^ 2 + (z.re / z.im) ^ 2 := by rw [h3]; ring
  · simp only [algFourSquaresOfNormSols_snd_snd_snd] at h4
    calc (a : K) = (d₁ / z.im) ^ 2 + (d₂ / z.im) ^ 2 + (d₃ / z.im) ^ 2 + (z.re / z.im) ^ 2 := hsum
      _ = (d₁ / z.im) ^ 2 + (d₂ / z.im) ^ 2 + (d₃ / z.im) ^ 2 := by rw [h4]; ring

/-- **Complete unconditional execution of Algorithm 4** over any number field
`K`: for every `a : Kˣ` of length `4` and every valid initial prime set `S₀`, there exist
auxiliary pairs `(g, h)` on `dyadicOddPrimeFinset K` and a prime `q ∉ S₀` (found by deterministic
search over rational primes `p ≥ 3`) such that for any basis `κ` of
`singularSquareClasses (insert q S₀)`, the linear system `(\spadesuit)` has a solution `ξ`,
`-b` has length `3` and decomposes into `d₁² + d₂² + d₃²` via Algorithm 3,
`b = N_{K(√a)/K}(d₄ + d₅√a)` with `d₅ ≠ 0`, and `algFourSquaresOfNormSols` outputs four nonzero
units `c₁, c₂, c₃, c₄ : Kˣ` with `a = c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 + c₄ ^ 2`. -/
theorem algFourSquares_numberField
    {_ : DecidableEq (HeightOneSpectrum (𝓞 K))} (a : Kˣ) (hla : Ring.sumSqLength (a : K) = 4)
    {S₀ : Finset (HeightOneSpectrum (𝓞 K))} (hS₀ : IsLen3ValidPrimeSet a S₀) :
    ∃ (g h : NumberField.dyadicOddPrimeFinset K → Kˣ)
      (p : ℕ) (q : HeightOneSpectrum (𝓞 K)),
      IsLen4AuxPairs a g h ∧
      Nat.Prime p ∧ 3 ≤ p ∧ Ideal.LiesOver q.asIdeal (Ideal.span {(p : ℤ)}) ∧ q ∉ S₀ ∧
      ∀ {k : ℕ} {κ : Fin k → Kˣ}
        (B : Module.Basis (Fin k) (ZMod 2) (NumberField.singularSquareClasses (insert q S₀))),
        (∀ j, (B j : TauCeti.SquareClassGroup K) = TauCeti.squareClass (κ j)) →
        ∃ (ξ : Fin k → ZMod 2) (d₁ d₂ d₃ : Kˣ)
          (z : QuadraticAlgebra K (a : K) 0) (c₁ c₂ c₃ c₄ : Kˣ),
          IsLen4SystemSolution a (insert q S₀) h κ ξ ∧
          Ring.sumSqLength (-((len3CandidateOfCoords κ ξ : Kˣ) : K)) = 3 ∧
          -((len3CandidateOfCoords κ ξ : Kˣ) : K) =
            (d₁ : K) ^ 2 + (d₂ : K) ^ 2 + (d₃ : K) ^ 2 ∧
          z.norm = ((len3CandidateOfCoords κ ξ : Kˣ) : K) ∧
          ((c₁ : K), (c₂ : K), (c₃ : K), (c₄ : K)) =
            algFourSquaresOfNormSols (d₁ : K) (d₂ : K) (d₃ : K) z.re z.im ∧
          (a : K) = (c₁ : K) ^ 2 + (c₂ : K) ^ 2 + (c₃ : K) ^ 2 + (c₄ : K) ^ 2 := by
  classical
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have ha_pos : ∀ w : {w : InfinitePlace K // w.IsReal}, 0 < embedding_of_isReal w.2 (a : K) :=
    (NumberField.mem_sumSqBounded_four_iff_forall_realPlace_pos a).mp
      (((Ring.sumSqLength_eq_nat_iff (n := 4) (by omega)).mp hla).1)
  have hs4 : 2 < Ring.stufe K :=
    lt_of_lt_of_le (by norm_num) (four_le_stufe_of_exists_sumSqLength_eq_four ⟨a, hla⟩)
  obtain ⟨g, h, hgh⟩ := exists_isLen4AuxPairs a
  obtain ⟨p, q, hp, hp3, hlies, hqS₀, hq_solv⟩ :=
    exists_rationalPrime_ge_three_above_solvable_len4System hla hS₀ hgh
  refine ⟨g, h, p, q, hgh, hp, hp3, hlies, hqS₀, fun {k} {κ} B hB ↦ ?_⟩
  obtain ⟨ξ, hξ⟩ := hq_solv B hB
  have hS' : IsLen3ValidPrimeSet a (insert q S₀) := hS₀.mono (Finset.subset_insert q S₀)
  obtain ⟨hq1, hq2⟩ := not_anisotropic_len4Forms_of_isLen4SystemSolution ha_pos hS' h B hB hξ
  obtain ⟨hl_negb, z, hz, hd₅⟩ := sumSqLength_neg_eq_three_of_len4Forms hla hq1 hq2
  -- Invoke Algorithm 3 (`algThreeSquares_numberField`) on `-b`!
  set b := len3CandidateOfCoords κ ξ
  have hS_negb : IsLen3ValidPrimeSet (-b) (insert q S₀) := by
    refine ⟨hS'.1, fun v hv ↦ ?_⟩
    have hb_sing := squareClass_len3CandidateOfCoords_mem_singularSquareClasses B hB ξ
    by_contra hv_not
    have hev : Even (NumberField.ordAt v (-b)) := by
      rw [NumberField.ordAt_neg]
      exact (NumberField.squareClass_mem_singularSquareClasses_iff.mp hb_sing) v hv_not
    exact Int.not_odd_iff_even.mpr hev (NumberField.mem_oddValuationPrimeFinset_iff.mp hv)
  obtain ⟨_, q₃, _, _, _, _, hq₃_solv⟩ := algThreeSquares_numberField hs4 (-b) hl_negb hS_negb
  let k₃ := Module.finrank (ZMod 2) (NumberField.singularSquareClasses (insert q₃ (insert q S₀)))
  let B₃ := Module.finBasis (ZMod 2) (NumberField.singularSquareClasses (insert q₃ (insert q S₀)))
  let κ₃ : Fin k₃ → Kˣ := fun j ↦ Additive.toMul (Quotient.out (B₃ j : TauCeti.SquareClassGroup K))
  have hB₃ : ∀ j, (B₃ j : TauCeti.SquareClassGroup K) = TauCeti.squareClass (κ₃ j) :=
    fun j ↦ (TauCeti.squareClass_toMul_out _).symm
  obtain ⟨_, _, _, d₁, d₂, d₃, _, _, _, _, hd123⟩ := hq₃_solv B₃ hB₃
  have hd123' : -(b : K) = (d₁ : K) ^ 2 + (d₂ : K) ^ 2 + (d₃ : K) ^ 2 := by
    simpa [b] using hd123
  obtain ⟨hc₁, hc₂, hc₃, hc₄, hsum⟩ := algFourSquaresOfNormSols_correct a hla hd123' hz hd₅
  exact ⟨ξ, d₁, d₂, d₃, z, Units.mk0 _ hc₁, Units.mk0 _ hc₂, Units.mk0 _ hc₃, Units.mk0 _ hc₄,
    hξ, hl_negb, hd123', hz, rfl, hsum⟩

end AlgorithmFourCorrectness

/-! ### 5. Concrete execution of Algorithm 4 on $a = 7 \in \mathbb{Q}^\times$ -/

section ConcreteBenchmark

/-- Explicit execution of Algorithm 4 on `7 : ℚˣ` (`Ring.sumSqLength (7 : ℚ) = 4`): with basis
`κ = ![-1, 2, 3, 7]` and coordinates `ξ = ![1, 1, 1, 0]`, the candidate is `b = -6`, `-b = 6 =
2 ^ 2 + 1 ^ 2 + 1 ^ 2` has length `3`, `z = 1 + √7 ∈ ℚ(√7)` satisfies `z.norm = -6 = b`, and
`algFourSquaresOfNormSols 2 1 1 1 1 = (2, 1, 1, 1)` gives `7 = 2 ^ 2 + 1 ^ 2 + 1 ^ 2 + 1 ^ 2`. -/
theorem algFourSquares_seven_rat :
    let u7 : ℚˣ := Units.mk0 7 (by norm_num)
    let κ : Fin 4 → ℚˣ := ![-1, Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num), u7]
    let ξ : Fin 4 → ZMod 2 := ![1, 1, 1, 0]
    let z : QuadraticAlgebra ℚ (u7 : ℚ) 0 := ⟨1, 1⟩
    len3CandidateOfCoords κ ξ = Units.mk0 (-6) (by norm_num) ∧
      -((len3CandidateOfCoords κ ξ : ℚˣ) : ℚ) = (2 : ℚ) ^ 2 + (1 : ℚ) ^ 2 + (1 : ℚ) ^ 2 ∧
      z.norm = ((len3CandidateOfCoords κ ξ : ℚˣ) : ℚ) ∧
      algFourSquaresOfNormSols 2 1 1 z.re z.im = ((2 : ℚ), 1, 1, 1) ∧
      (u7 : ℚ) = (2 : ℚ) ^ 2 + (1 : ℚ) ^ 2 + (1 : ℚ) ^ 2 + (1 : ℚ) ^ 2 := by
  intro u7 κ ξ z
  have hb : len3CandidateOfCoords κ ξ = Units.mk0 (-6) (by norm_num) := by
    ext
    simp only [len3CandidateOfCoords_def, Fin.prod_univ_four, κ, ξ, u7, ZMod.val_zero,
      pow_zero, ZMod.val_one, pow_one, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]
    norm_num
  have hz : z.norm = ((len3CandidateOfCoords κ ξ : ℚˣ) : ℚ) := by
    rw [hb, QuadraticAlgebra.norm_def]; simp [z, u7]; norm_num
  refine ⟨hb, by rw [hb]; norm_num, hz, ?_, by norm_num [u7]⟩
  simp [algFourSquaresOfNormSols_def, z]

end ConcreteBenchmark

end Papers.arxiv_2111_08558
end
