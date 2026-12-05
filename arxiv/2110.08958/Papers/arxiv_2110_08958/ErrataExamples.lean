module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Maliar, "A bottom-up approach to
   Hilbert's Basis Theorem", arXiv:2110.08958, https://arxiv.org/abs/2110.08958. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_08958.VarietiesAndBasis

/-!
# Source Discrepancy Counterexamples for `arXiv:2110.08958`

This module provides compiling Lean 4 counterexamples on canonical carriers verifying the two
statement discrepancies documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2110_08958.empty_set_naive_irreducible_not_prime`: shows that `∅ ⊆ ℝ^1` is an
  algebraic set satisfying the union-indecomposability condition without nonemptiness, while
  `vanishingIdeal ∅ = ⊤` is not prime.
- `Papers.arxiv_2110_08958.componentwise_exponent_mul_counterexample`: shows that componentwise
  exponent multiplication `α_i * β_i` yields `X₀^(1 * 1) = X₀`, differing from standard
  polynomial multiplication `X₀ * X₀ = X₀^2`.

## Source correspondence

- Section 3.4 & Section 3.5: `empty_set_naive_irreducible_not_prime`.
- Section 3.2: `componentwise_exponent_mul_counterexample`.

## Formalization notes

See `README.md#formalization-notes` for full mathematical context and repaired statements.
-/

@[expose] public section

namespace Papers.arxiv_2110_08958

/-- Without requiring `X.Nonempty`, the empty algebraic set `∅ ⊆ ℝ^1` vacuously satisfies
union-indecomposability into proper subsets, yet `vanishingIdeal ∅ = ⊤` is not prime. -/
theorem empty_set_naive_irreducible_not_prime :
    let X : Set (Fin 1 → ℝ) := ∅
    IsAlgebraicSet X ∧
      (∀ X₁ X₂ : Set (Fin 1 → ℝ),
        IsAlgebraicSet X₁ → IsAlgebraicSet X₂ → X = X₁ ∪ X₂ → X = X₁ ∨ X = X₂) ∧
      ¬ (vanishingIdeal X).IsPrime := by
  intro X
  refine ⟨isAlgebraicSet_empty, ?_, ?_⟩
  · intro X₁ X₂ _ _ hunion
    left
    ext x
    simp only [X, Set.mem_empty_iff_false, false_iff]
    intro hx₁
    have hmem : x ∈ X := by
      rw [hunion]
      exact Or.inl hx₁
    exact Set.notMem_empty x hmem
  · intro hPrime
    have htop : vanishingIdeal X = ⊤ := by
      ext f
      simp [X]
    exact hPrime.ne_top htop

/-- Componentwise exponent multiplication `(α, β) ↦ (i ↦ α i * β i)` on `Fin 1 →₀ ℕ` fixes
`α = Finsupp.single 0 1`, whereas standard polynomial multiplication gives
`X₀ * X₀ = X₀^2 ≠ X₀`. -/
theorem componentwise_exponent_mul_counterexample :
    let α : Fin 1 →₀ ℕ := Finsupp.single 0 1
    let compMul : (Fin 1 →₀ ℕ) → (Fin 1 →₀ ℕ) → (Fin 1 →₀ ℕ) :=
      Finsupp.zipWith (· * ·) (mul_zero 0)
    MvPolynomial.monomial (compMul α α) (1 : ℝ) = MvPolynomial.X (0 : Fin 1) ∧
      MvPolynomial.X (R := ℝ) (0 : Fin 1) * MvPolynomial.X (0 : Fin 1) ≠
        MvPolynomial.X (0 : Fin 1) := by
  intro α compMul
  have hmul : compMul α α = α := by
    refine Finsupp.ext fun i ↦ ?_
    fin_cases i
    simp [compMul, α]
  refine ⟨?_, ?_⟩
  · rw [hmul]
    simpa [α] using (MvPolynomial.X_pow_eq_monomial (R := ℝ) (n := (0 : Fin 1)) (e := 1)).symm
  · intro heq
    have heval := congrArg (MvPolynomial.eval (![(2 : ℝ)])) heq
    norm_num at heval

end Papers.arxiv_2110_08958
