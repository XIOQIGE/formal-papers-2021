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

public import Papers.arxiv_2111_08558.LengthTwoAndLevelTwo
public import Papers.arxiv_2111_08558.LengthThree
public import Papers.arxiv_2111_08558.LengthFour

/-!
# Solving Sums of Squares in Global Fields

Complete formalization in Lean 4 under standard Lean axioms of Przemysław Koprowski,
*"Solving sums of squares in global fields"* (`arXiv:2111.08558v1`), decomposing any nonzero
element of finite sum-of-squares length in a global field of characteristic $\neq 2$ into an
exact minimal sum of nonzero squares of length $1, 2, 3,$ or $4$.

## Main modules and declarations

* `Papers/arxiv_2111_08558/LengthTwoAndLevelTwo.lean`:
  * Length $1$ square-root reduction: `Papers.arxiv_2111_08558.algOneSquareOfSqrt`,
    `Papers.arxiv_2111_08558.solveLengthOne`.
  * Algorithm 1 ($\ell(a) = 2$ over global fields of characteristic $\neq 2$):
    `Papers.arxiv_2111_08558.algTwoSquaresOfSqrtNegOne`,
    `Papers.arxiv_2111_08558.algTwoSquaresOfNormSol`,
    `Papers.arxiv_2111_08558.exists_algTwoSquares_field`,
    `Papers.arxiv_2111_08558.algTwoSquares_numberField`,
    `Papers.arxiv_2111_08558.algTwoSquares_functionField`.
  * Level and Pythagoras bounds from length $3$:
    `Papers.arxiv_2111_08558.three_le_pythagorasNumber_of_sumSqLength_eq_three`,
    `Papers.arxiv_2111_08558.two_le_stufe_of_exists_sumSqLength_eq_three`,
    `Papers.arxiv_2111_08558.stufe_mem_two_four_top_of_exists_sumSqLength_eq_three`.
  * Algorithm 2 ($\ell(a) = 3$ in global fields of level $s(K) = 2$):
    `Papers.arxiv_2111_08558.algThreeSquaresLevelTwoOfNormSol`,
    `Papers.arxiv_2111_08558.algThreeSquaresLevelTwo_field`,
    `Papers.arxiv_2111_08558.algThreeSquaresLevelTwo_numberField`,
    `Papers.arxiv_2111_08558.algThreeSquaresLevelTwo_functionField`.
  * Reduction of $s(K) > 2$ to number fields:
    `Papers.arxiv_2111_08558.stufe_le_two_of_functionField`,
    `Papers.arxiv_2111_08558.numberField_of_two_lt_stufe`.
* `Papers/arxiv_2111_08558/LengthThree.lean`:
  * Algorithm 3 ($\ell(a) = 3$ over number fields $K$ with $s(K) > 2$), system $(\clubsuit)$,
    Remark 1 deterministic prime search, and benchmark $a = 3 \in \mathbb{Q}^\times$:
    `Papers.arxiv_2111_08558.IsLen3ValidPrimeSet`,
    `Papers.arxiv_2111_08558.IsLen3SystemSolution`,
    `Papers.arxiv_2111_08558.isLen3SystemSolution_iff_not_anisotropic_len3Forms`,
    `Papers.arxiv_2111_08558.exists_positiveDensity_prime_insert_solvable_len3System`,
    `Papers.arxiv_2111_08558.exists_rationalPrime_ge_three_above_solvable_len3System`,
    `Papers.arxiv_2111_08558.algThreeSquaresOfNormSols`,
    `Papers.arxiv_2111_08558.algThreeSquares_numberField`,
    `Papers.arxiv_2111_08558.algThreeSquares_three_rat`.
* `Papers/arxiv_2111_08558/LengthFour.lean`:
  * Algorithm 4 ($\ell(a) = 4$ over number fields), system $(\spadesuit)$, Remark 2 odd-degree
    dyadic square-class density bounds, and benchmark $a = 7 \in \mathbb{Q}^\times$:
    `Papers.arxiv_2111_08558.four_le_stufe_of_exists_sumSqLength_eq_four`,
    `Papers.arxiv_2111_08558.IsLen4AuxPairs`,
    `Papers.arxiv_2111_08558.dyadicOdd_auxPair_squareClass_densities`,
    `Papers.arxiv_2111_08558.IsLen4SystemSolution`,
    `Papers.arxiv_2111_08558.exists_positiveDensity_prime_insert_solvable_len4System`,
    `Papers.arxiv_2111_08558.algFourSquaresOfNormSols`,
    `Papers.arxiv_2111_08558.algFourSquares_numberField`,
    `Papers.arxiv_2111_08558.algFourSquares_seven_rat`.
* Unified global-field decomposition:
  * `Papers.arxiv_2111_08558.solveSumOfSquares_numberField`,
    `Papers.arxiv_2111_08558.solveSumOfSquares_functionField`,
    `Papers.arxiv_2111_08558.solveSumOfSquares_globalField`.
-/

@[expose] public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField PaperLib TauCeti

namespace Papers.arxiv_2111_08558

private theorem one_le_sumSqLength_unit {K : Type*} [Field K] (a : Kˣ) :
    1 ≤ Ring.sumSqLength (a : K) := by
  by_contra hlt1
  push Not at hlt1
  obtain ⟨_, ⟨m, hm1, rfl, _⟩, hm_lt⟩ := sInf_lt_iff.mp hlt1
  norm_cast at hm_lt
  omega

/-- **Complete number-field decomposition (Algorithms 1–4)**: for every number field `K` and
every nonzero element `a : Kˣ` of finite sum-of-squares length (equivalently totally positive),
`1 ≤ Ring.sumSqLength (a : K) ≤ 4` and `a` decomposes into `cs : List Kˣ` of exact minimal
length `cs.length = (Ring.sumSqLength (a : K)).toNat` whose squares sum to `a`. -/
theorem solveSumOfSquares_numberField {K : Type*} [Field K] [NumberField K] (a : Kˣ)
    (hfin : Ring.sumSqLength (a : K) < ⊤) :
    1 ≤ Ring.sumSqLength (a : K) ∧ Ring.sumSqLength (a : K) ≤ 4 ∧
      ∃ cs : List Kˣ, cs.length = (Ring.sumSqLength (a : K)).toNat ∧
        (a : K) = (cs.map fun c ↦ (c : K) ^ 2).sum := by
  classical
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have h1 : 1 ≤ Ring.sumSqLength (a : K) := one_le_sumSqLength_unit a
  have h4 : Ring.sumSqLength (a : K) ≤ 4 :=
    NumberField.sumSqLength_le_four_of_isSumSq (Ring.sumSqLength_lt_top_iff.mp hfin)
  refine ⟨h1, h4, ?_⟩
  cases hl : Ring.sumSqLength (a : K) with
  | top => rw [hl] at hfin; exact absurd hfin (lt_irrefl _)
  | coe n =>
    rw [hl] at h1 h4
    have hn1 : 1 ≤ n := by exact_mod_cast h1
    have hn4 : n ≤ 4 := by exact_mod_cast h4
    have hln : Ring.sumSqLength (a : K) = n := hl
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl | rfl
    · obtain ⟨c, hc⟩ := solveLengthOne a hln
      exact ⟨[c], rfl, by simp [hc]⟩
    · obtain ⟨c₁, c₂, hsum, _⟩ := exists_algTwoSquares_field a hln
      exact ⟨[c₁, c₂], rfl, by simp [hsum]⟩
    · rcases stufe_mem_two_four_top_of_exists_sumSqLength_eq_three ⟨a, hln⟩ with hs2 | hs4 | hstop
      · obtain ⟨_, _, c₁, c₂, c₃, _, _, hsum⟩ := algThreeSquaresLevelTwo_field hs2 a hln
        exact ⟨[c₁, c₂, c₃], rfl, by simp [hsum]; ring⟩
      · have hs_gt2 : 2 < Ring.stufe K := by rw [hs4]; norm_num
        let S₀ : Finset (HeightOneSpectrum (𝓞 K)) :=
          NumberField.dyadicPrimeFinset K ∪ NumberField.oddValuationPrimeFinset a
        have hS₀ : IsLen3ValidPrimeSet a S₀ :=
          ⟨Finset.subset_union_left, Finset.subset_union_right⟩
        obtain ⟨_, q, _, _, _, _, hq_solv⟩ := algThreeSquares_numberField hs_gt2 a hln hS₀
        let k := Module.finrank (ZMod 2) (NumberField.singularSquareClasses (insert q S₀))
        let B := Module.finBasis (ZMod 2) (NumberField.singularSquareClasses (insert q S₀))
        let κ : Fin k → Kˣ :=
          fun j ↦ Additive.toMul (Quotient.out (B j : TauCeti.SquareClassGroup K))
        have hB : ∀ j, (B j : TauCeti.SquareClassGroup K) = TauCeti.squareClass (κ j) :=
          fun j ↦ (TauCeti.squareClass_toMul_out _).symm
        obtain ⟨_, _, _, c₁, c₂, c₃, _, _, _, _, hsum⟩ := hq_solv B hB
        exact ⟨[c₁, c₂, c₃], rfl, by simp [hsum]; ring⟩
      · have hs_gt2 : 2 < Ring.stufe K := by rw [hstop]; exact ENat.natCast_lt_top 2
        let S₀ : Finset (HeightOneSpectrum (𝓞 K)) :=
          NumberField.dyadicPrimeFinset K ∪ NumberField.oddValuationPrimeFinset a
        have hS₀ : IsLen3ValidPrimeSet a S₀ :=
          ⟨Finset.subset_union_left, Finset.subset_union_right⟩
        obtain ⟨_, q, _, _, _, _, hq_solv⟩ := algThreeSquares_numberField hs_gt2 a hln hS₀
        let k := Module.finrank (ZMod 2) (NumberField.singularSquareClasses (insert q S₀))
        let B := Module.finBasis (ZMod 2) (NumberField.singularSquareClasses (insert q S₀))
        let κ : Fin k → Kˣ :=
          fun j ↦ Additive.toMul (Quotient.out (B j : TauCeti.SquareClassGroup K))
        have hB : ∀ j, (B j : TauCeti.SquareClassGroup K) = TauCeti.squareClass (κ j) :=
          fun j ↦ (TauCeti.squareClass_toMul_out _).symm
        obtain ⟨_, _, _, c₁, c₂, c₃, _, _, _, _, hsum⟩ := hq_solv B hB
        exact ⟨[c₁, c₂, c₃], rfl, by simp [hsum]; ring⟩
    · let S₀ : Finset (HeightOneSpectrum (𝓞 K)) :=
        NumberField.dyadicPrimeFinset K ∪ NumberField.oddValuationPrimeFinset a
      have hS₀ : IsLen3ValidPrimeSet a S₀ :=
        ⟨Finset.subset_union_left, Finset.subset_union_right⟩
      obtain ⟨_, _, _, q, _, _, _, _, _, hq_solv⟩ := algFourSquares_numberField a hln hS₀
      let k := Module.finrank (ZMod 2) (NumberField.singularSquareClasses (insert q S₀))
      let B := Module.finBasis (ZMod 2) (NumberField.singularSquareClasses (insert q S₀))
      let κ : Fin k → Kˣ :=
        fun j ↦ Additive.toMul (Quotient.out (B j : TauCeti.SquareClassGroup K))
      have hB : ∀ j, (B j : TauCeti.SquareClassGroup K) = TauCeti.squareClass (κ j) :=
        fun j ↦ (TauCeti.squareClass_toMul_out _).symm
      obtain ⟨_, _, _, _, _, c₁, c₂, c₃, c₄, _, _, _, _, _, hsum⟩ := hq_solv B hB
      exact ⟨[c₁, c₂, c₃, c₄], rfl, by simp [hsum]; ring⟩

/-- **Complete global function-field decomposition (Algorithms 1–2)**: for every global function
field `F / k` (`k` finite) of characteristic `≠ 2` and every `a : Fˣ`,
`1 ≤ Ring.sumSqLength (a : F) ≤ 3` and `a` decomposes into `cs : List Fˣ` of exact minimal
length `cs.length = (Ring.sumSqLength (a : F)).toNat` whose squares sum to `a`. -/
theorem solveSumOfSquares_functionField {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] [Invertible (2 : F)] (hF : TauCeti.IsFunctionField k F) (a : Fˣ) :
    1 ≤ Ring.sumSqLength (a : F) ∧ Ring.sumSqLength (a : F) ≤ 3 ∧
      ∃ cs : List Fˣ, cs.length = (Ring.sumSqLength (a : F)).toNat ∧
        (a : F) = (cs.map fun c ↦ (c : F) ^ 2).sum := by
  have h1 : 1 ≤ Ring.sumSqLength (a : F) := one_le_sumSqLength_unit a
  have h3 : Ring.sumSqLength (a : F) ≤ 3 :=
    PaperLib.FunctionField.sumSqLength_le_three hF (a : F)
  refine ⟨h1, h3, ?_⟩
  cases hl : Ring.sumSqLength (a : F) with
  | top => rw [hl] at h3; exact absurd h3 (not_le_of_gt (ENat.natCast_lt_top 3))
  | coe n =>
    rw [hl] at h1 h3
    have hn1 : 1 ≤ n := by exact_mod_cast h1
    have hn3 : n ≤ 3 := by exact_mod_cast h3
    have hln : Ring.sumSqLength (a : F) = n := hl
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
    · obtain ⟨c, hc⟩ := solveLengthOne a hln
      exact ⟨[c], rfl, by simp [hc]⟩
    · obtain ⟨c₁, c₂, hsum, _⟩ := exists_algTwoSquares_field a hln
      exact ⟨[c₁, c₂], rfl, by simp [hsum]⟩
    · obtain ⟨_, _, _, _, c₁, c₂, c₃, _, _, hsum⟩ :=
        algThreeSquaresLevelTwo_functionField hF a hln
      exact ⟨[c₁, c₂, c₃], rfl, by simp [hsum]; ring⟩

/-- **Unified global-field sum-of-squares theorem**: over any global field `K` (number field or
global function field over a finite field) of characteristic `≠ 2`, every unit `a : Kˣ` of finite
sum-of-squares length satisfies `1 ≤ Ring.sumSqLength (a : K) ≤ 4` and decomposes into a list
`cs : List Kˣ` of exact minimal length `cs.length = (Ring.sumSqLength (a : K)).toNat` whose
squares sum to `a`. -/
theorem solveSumOfSquares_globalField.{u, v} {K : Type u} [Field K] [Invertible (2 : K)]
    (hglobal : Nonempty (NumberField K) ∨
      ∃ (k : Type v) (_ : Field k) (_ : Finite k) (_ : Algebra k K), TauCeti.IsFunctionField k K)
    (a : Kˣ) (hfin : Ring.sumSqLength (a : K) < ⊤) :
    1 ≤ Ring.sumSqLength (a : K) ∧ Ring.sumSqLength (a : K) ≤ 4 ∧
      ∃ cs : List Kˣ, cs.length = (Ring.sumSqLength (a : K)).toNat ∧
        (a : K) = (cs.map fun c ↦ (c : K) ^ 2).sum := by
  rcases hglobal with ⟨⟨instNF⟩⟩ | ⟨k, hk, hfin_k, halg, hF⟩
  · have : NumberField K := instNF
    exact solveSumOfSquares_numberField a hfin
  · obtain ⟨h1, h3, cs, hlen, hsum⟩ := solveSumOfSquares_functionField hF a
    exact ⟨h1, h3.trans (by norm_num), cs, hlen, hsum⟩

end Papers.arxiv_2111_08558
end
