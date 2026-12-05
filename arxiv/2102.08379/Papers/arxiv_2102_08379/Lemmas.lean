module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Polynomials Consisting of
   Quadratic Factors with Roots Modulo Any Positive Integer", arXiv:2102.08379 (v1),
   https://arxiv.org/abs/2102.08379, DOI: https://doi.org/10.1080/00029890.2022.2005408.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LegendreSymbol.PrimePowerSquares
public import PaperLib.NumberTheory.LegendreSymbol.QuadraticCovering
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2102_08379.Defs

/-!
# Local-Global Reduction and Quadratic-Residue Lemmas

Prime-power reduction via the Chinese Remainder Theorem, quadratic-residue lifting criteria
modulo odd prime powers and powers of `2`, quadratic covering characterization, and prime-power
valuation obstructions for products of quadratic factors, from Bhawesh Mishra's
`arXiv:2102.08379v1` (proved under standard Lean axioms).

## Main declarations

- `hasRootModPos_iff_prime_pow`: CRT reduction of solvability modulo all positive integers to
  solvability modulo all prime powers `p ^ e` (`e ≥ 1`).
- `odd_prime_pow_sq_iff`: characterization of squares modulo `p ^ e` (`p` odd, `e ≥ 1`, `p ∤ a`)
  via `legendreSym p a = 1`.
- `odd_prime_pow_modEq_iff`: congruence form `∃ x, x ^ 2 ≡ a [ZMOD p ^ e]` of the odd
  prime-power square criterion.
- `odd_two_pow_sq_forall_iff`: odd integers that are squares modulo every `2 ^ e` (`e ≥ 1`).
- `squarefree_two_pow_sq_forall_iff`: square-free integers `≠ 1` that are squares modulo every
  `2 ^ e` (`e ≥ 1`).
- `squarefree_not_isSquare_eight`: non-squareness modulo `8` for square-free integers `≠ 1`
  not of the form `8 * m + 1` (`m ≠ 0`).
- `lemma1_quadratic_covering`: Filaseta--Richman covering equivalence between quadratic residues
  modulo primes not dividing `∏ i, a i` and an odd-cardinality subfamily with square product.
- `lemma2_not_isSquare_prime_sq`: a square-free integer with `legendreSym p a ≠ 1` (`p` odd) is
  not a square modulo `p ^ 2`.
- `lemma3_prod_not_solvable_pow_mul`: unsolvability modulo `p ^ k` for every quadratic factor
  implies unsolvability of `quadFactorPoly a` modulo `p ^ (k * n)`.

## Source correspondence

- `hasRootModPos_iff_prime_pow` formalizes the CRT reduction in Section 1 of
  `Intersective_2.tex` (`arXiv:2102.08379v1`, lines 57--58).
- `odd_prime_pow_sq_iff` and `odd_prime_pow_modEq_iff` formalize Result 1 in Section 2
  (`Intersective_2.tex`, line 91).
- `odd_two_pow_sq_forall_iff` formalizes Result 2(a) in Section 2 (`Intersective_2.tex`,
  line 96).
- `squarefree_two_pow_sq_forall_iff` and `squarefree_not_isSquare_eight` formalize Result 2(b)
  and its mod-8 obstruction in Section 2 (`Intersective_2.tex`, lines 99--103 and 154).
- `lemma1_quadratic_covering`, `lemma2_not_isSquare_prime_sq`, and
  `lemma3_prod_not_solvable_pow_mul` formalize Lemmas 1, 2, and 3 in Section 3
  (`Intersective_2.tex`, lines 114--144).
-/

public section

namespace Papers.arxiv_2102_08379

/-- An integer polynomial has a root modulo every positive integer if and only if it has a root
modulo every prime power `p ^ e` with `e ≥ 1`. -/
theorem hasRootModPos_iff_prime_pow (f : Polynomial ℤ) :
    HasRootModPos f ↔
      ∀ p : ℕ, p.Prime → ∀ e : ℕ, 1 ≤ e → ∃ x : ℤ, f.eval x ≡ 0 [ZMOD (p ^ e)] := by
  rw [HasRootModPos_def]
  exact Polynomial.exists_root_zmod_forall_pos_iff_prime_pow f

/-- For an odd prime `p`, exponent `e ≥ 1`, and integer `a` not divisible by `p`, `a` is a square
modulo `p ^ e` if and only if `legendreSym p a = 1`. -/
theorem odd_prime_pow_sq_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {e : ℕ} (he : 1 ≤ e)
    {a : ℤ} (hpa : ¬ (p : ℤ) ∣ a) :
    IsSquare (a : ZMod (p ^ e)) ↔ legendreSym p a = 1 :=
  ZMod.isSquare_intCast_prime_pow_iff hp2 he hpa

/-- For an odd prime `p`, exponent `e ≥ 1`, and integer `a` not divisible by `p`, the congruence
`x ^ 2 ≡ a [ZMOD (p ^ e)]` is solvable if and only if `legendreSym p a = 1`. -/
theorem odd_prime_pow_modEq_iff {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {e : ℕ} (he : 1 ≤ e)
    {a : ℤ} (hpa : ¬ (p : ℤ) ∣ a) :
    (∃ x : ℤ, x ^ 2 ≡ a [ZMOD (p ^ e)]) ↔ legendreSym p a = 1 :=
  (ZMod.isSquare_intCast_iff_modEq (p ^ e) a).symm.trans (odd_prime_pow_sq_iff hp2 he hpa)

/-- An odd integer `a` is a square modulo `2 ^ e` for every `e ≥ 1` if and only if
`a = 8 * m + 1` for some integer `m`. -/
theorem odd_two_pow_sq_forall_iff {a : ℤ} (ha : Odd a) :
    (∀ e : ℕ, 1 ≤ e → IsSquare (a : ZMod (2 ^ e))) ↔ ∃ m : ℤ, a = 8 * m + 1 :=
  ZMod.isSquare_intCast_two_pow_forall_iff_exists ha

/-- A square-free integer `a ≠ 1` is a square modulo `2 ^ e` for every `e ≥ 1` if and only if
`a = 8 * m + 1` for some nonzero integer `m`. -/
theorem squarefree_two_pow_sq_forall_iff {a : ℤ} (ha : Squarefree a) (ha1 : a ≠ 1) :
    (∀ e : ℕ, 1 ≤ e → IsSquare (a : ZMod (2 ^ e))) ↔ ∃ m : ℤ, m ≠ 0 ∧ a = 8 * m + 1 :=
  ZMod.isSquare_intCast_two_pow_forall_iff_of_squarefree ha ha1

/-- A square-free integer `a ≠ 1` not of the form `8 * m + 1` with `m ≠ 0` is not a square
modulo `8`. -/
theorem squarefree_not_isSquare_eight {a : ℤ} (ha : Squarefree a) (ha1 : a ≠ 1)
    (h8 : ¬ ∃ m : ℤ, m ≠ 0 ∧ a = 8 * m + 1) : ¬ IsSquare (a : ZMod 8) :=
  ZMod.not_isSquare_eight_of_squarefree ha ha1 h8

/-- A finite tuple of nonzero integers contains at least one square modulo every prime not
dividing its product if and only if some odd-cardinality subcollection has a square product. -/
theorem lemma1_quadratic_covering {n : ℕ} (a : Fin n → ℤ) (ha : ∀ i, a i ≠ 0) :
    (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ ∏ i : Fin n, a i →
      ∃ i : Fin n, IsSquare (a i : ZMod p)) ↔
    ∃ T : Finset (Fin n), Odd T.card ∧ IsSquare (∏ j ∈ T, a j) :=
  ZMod.exists_isSquare_mod_prime_iff_exists_odd_card_isSquare_prod a ha

/-- If `p` is an odd prime, `a` is square-free, and `legendreSym p a ≠ 1`, then `a` is not a
square modulo `p ^ 2`. -/
theorem lemma2_not_isSquare_prime_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a : ℤ}
    (ha : Squarefree a) (hleg : legendreSym p a ≠ 1) : ¬ IsSquare (a : ZMod (p ^ 2)) :=
  ZMod.not_isSquare_prime_sq_of_squarefree hp2 ha hleg

/-- If none of the quadratic congruences `x ^ 2 - a i ≡ 0 [ZMOD (p ^ k)]` is solvable, then
`quadFactorPoly a` has no root modulo `p ^ (k * n)`. -/
theorem lemma3_prod_not_solvable_pow_mul {n : ℕ} (hn : 0 < n) (a : Fin n → ℤ) {p : ℕ}
    (hp : p.Prime) (k : ℕ)
    (hno : ∀ i : Fin n, ¬ ∃ x : ℤ, x ^ 2 - a i ≡ 0 [ZMOD (p ^ k)]) :
    ¬ ∃ x : ℤ, (quadFactorPoly a).eval x ≡ 0 [ZMOD (p ^ (k * n))] := by
  have : Nonempty (Fin n) := Nonempty.intro ⟨0, hn⟩
  rw [quadFactorPoly_def]
  have hmain := Polynomial.not_exists_root_zmod_pow_mul
    (fun i : Fin n ↦ Polynomial.X ^ 2 - Polynomial.C (a i)) hp k (by
      intro i
      simpa [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
        using hno i)
  simpa [Fintype.card_fin] using hmain

end Papers.arxiv_2102_08379
