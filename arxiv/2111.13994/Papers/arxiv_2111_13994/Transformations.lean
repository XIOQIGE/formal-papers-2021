module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, "Bressoud's identities
   for even moduli. New companions and related positivity results", arXiv:2111.13994,
   https://arxiv.org/abs/2111.13994, DOI: https://doi.org/10.1016/j.disc.2022.113104. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.BressoudPositivity
public import PaperLib.RingTheory.HabiroRing.PositivityTransforms

/-!
# Positivity-Preserving `finsum` Transformations and Parity-Dispatch Kernel

This module formalizes the preliminary $q$-binomial identities, cutoff-free bilateral `finsum`
positivity-preserving transformations, and the unified even/odd parity-dispatch kernel
transformation from Sections 1 and 2 of Alexander Berkovich, *Bressoud's identities for even
moduli. New companions and related positivity results*, `arXiv:2111.13994`
(`main.tex`) under standard Lean axioms.

## Main declarations

- **Section 1 preliminary identities and `finsum` bridges**:
  - `Papers.arxiv_2111_13994.finite_support_bressoudG_term`,
    `Papers.arxiv_2111_13994.bressoudG_eq_finsum`: finite support and unrestricted bilateral
    `∑ᶠ j : ℤ` representation of Bressoud's alternating $q$-binomial sum
    $G(N, M, \alpha, \beta, K, q)$ for $0 < K$.
  - `Papers.arxiv_2111_13994.hasNonnegCoeffs_polyQBinom_add`: coefficient nonnegativity of
    $\binom{n + m}{n}_X$.
  - `Papers.arxiv_2111_13994.not_qBinomZ_pascal_zero_zero`,
    `Papers.arxiv_2111_13994.qBinomZ_pascal_both_of_ne_zero`: disproof of the unguarded $(0, 0)$
    $q$-Pascal specialization in $\mathbb{Z}[X]$ and proof of both $q$-Pascal recurrences for
    $n \ne 0 \lor m \ne 0$.
- **Section 2 cutoff-free `finsum` positivity-preserving transformations**:
  - `Papers.arxiv_2111_13994.finite_support_mul_qBinomZ_ediv_two`,
    `Papers.arxiv_2111_13994.finite_support_mul_qBinomZ_two_mul`,
    `Papers.arxiv_2111_13994.finite_support_mul_qBinomZ_two_mul_add_one`,
    `Papers.arxiv_2111_13994.finite_support_mul_qBinomZ_two_mul_sub_two_mul`,
    `Papers.arxiv_2111_13994.finite_support_mul_qBinomZ_two_mul_sub_two_mul_sub_one`,
    `Papers.arxiv_2111_13994.finite_support_mul_qBinomZ_parity`: finite support of bilateral
    $q$-binomial summands for arbitrary coefficient functions $\alpha : \mathbb{Z} \to A$.
  - `Papers.arxiv_2111_13994.sum_cTransform_mul_finsum`,
    `Papers.arxiv_2111_13994.hasNonnegCoeffs_finsum_polyCTransform`: cutoff-free Berkovich
    $C$-transformation and polynomial coefficient nonnegativity preservation.
  - `Papers.arxiv_2111_13994.sum_wTransform_mul_finsum`,
    `Papers.arxiv_2111_13994.hasNonnegCoeffs_finsum_polyWTransform`: cutoff-free Warnaar
    $W$-transformation and polynomial coefficient nonnegativity preservation.
  - `Papers.arxiv_2111_13994.sum_oTransform_mul_finsum`,
    `Papers.arxiv_2111_13994.hasNonnegCoeffs_finsum_polyOTransform`: cutoff-free odd
    $O$-transformation and polynomial coefficient nonnegativity preservation.
- **Unified parity-dispatch transformation**:
  - `Papers.arxiv_2111_13994.sum_parityKernel_mul_qBinomZ`,
    `Papers.arxiv_2111_13994.sum_parityKernel_finsum`,
    `Papers.arxiv_2111_13994.hasNonnegCoeffs_finsum_polyParityKernel`: unified even/odd
    $\Delta < v$ kernel identity over any commutative semiring, `finsum` linear-combination
    corollary, and polynomial positivity corollary.

## Source correspondence

Coverage of `main.tex` (`arXiv:2111.13994`) Sections 1–2:
- `\eqref{1.2x}` (`line 142`): `Papers.arxiv_2111_13994.hasNonnegCoeffs_polyQBinom_add`.
- Bilateral $G(N, M, \alpha, \beta, K, q)$ (`lines 156–158`):
  `Papers.arxiv_2111_13994.finite_support_bressoudG_term`,
  `Papers.arxiv_2111_13994.bressoudG_eq_finsum`.
- `\eqref{1.12}` (`line 263`): `Papers.arxiv_2111_13994.qBinomZ_pascal_both_of_ne_zero`,
  `Papers.arxiv_2111_13994.not_qBinomZ_pascal_zero_zero`.
- `\eqref{1.13}` (`line 267`): `Papers.arxiv_2111_13994.sum_qBinom_pow_choose_two_eq_qPochhammer`.
- `Theorem 2.1` (`\label{Ti2.1}`, `\eqref{2.i1}`–`\eqref{2.i6}`):
  `Papers.arxiv_2111_13994.sum_cTransform_qBinomZ_eq`,
  `Papers.arxiv_2111_13994.finite_support_mul_qBinomZ_ediv_two`,
  `Papers.arxiv_2111_13994.sum_cTransform_mul_finsum`,
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_finsum_polyCTransform`.
- `Theorem 2.2` (`\label{Warnaar}`, `\eqref{2.i6d}`–`\eqref{2.i6e2i}`):
  `Papers.arxiv_2111_13994.sum_wTransform_qBinomZ_eq`,
  `Papers.arxiv_2111_13994.finite_support_mul_qBinomZ_two_mul`,
  `Papers.arxiv_2111_13994.finite_support_mul_qBinomZ_two_mul_sub_two_mul`,
  `Papers.arxiv_2111_13994.sum_wTransform_mul_finsum`,
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_finsum_polyWTransform`.
- `Theorem 2.3` (`\label{Odd_companion}`, `\eqref{2.i6f}`–`\eqref{2.i6e4i}`):
  `Papers.arxiv_2111_13994.sum_oTransform_qBinomZ_eq`,
  `Papers.arxiv_2111_13994.finite_support_mul_qBinomZ_two_mul_add_one`,
  `Papers.arxiv_2111_13994.finite_support_mul_qBinomZ_two_mul_sub_two_mul_sub_one`,
  `Papers.arxiv_2111_13994.sum_oTransform_mul_finsum`,
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_finsum_polyOTransform`.
- Parity-dispatch reduction (`lines 398–400`, `728–730`):
  `Papers.arxiv_2111_13994.finite_support_mul_qBinomZ_parity`,
  `Papers.arxiv_2111_13994.sum_parityKernel_mul_qBinomZ`,
  `Papers.arxiv_2111_13994.sum_parityKernel_finsum`,
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_finsum_polyParityKernel`.

## Formalization Notes

- In `\eqref{1.12}` (`line 263`, quantified over $m, n \in \mathbb{N}$ on `line 274`), the
  $q$-Pascal identity fails at $(n, m) = (0, 0)$ where $\binom{0}{0}_q = 1$ whereas
  $\binom{-1}{-1}_q + q^0 \binom{-1}{0}_q = 0$.
  `Papers.arxiv_2111_13994.not_qBinomZ_pascal_zero_zero` proves the failure at $(0, 0)$ in
  $\mathbb{Z}[X]$ and `Papers.arxiv_2111_13994.qBinomZ_pascal_both_of_ne_zero` proves both
  equalities under $n \ne 0 \lor m \ne 0$.
-/

public section

namespace Papers.arxiv_2111_13994

open QAnalogue
open scoped Polynomial

/-! ### Finite-support helpers and Section 1 preliminary identities -/

section PreliminaryIdentities

private lemma support_mul_qBinomZ_subset_Icc {A : Type*} [Semiring A] (q : A) (g : ℤ → A)
    (u : ℤ) (v : ℤ → ℤ) (a b : ℤ)
    (hv : ∀ j : ℤ, j ∉ Finset.Icc a b → u < 0 ∨ v j < 0 ∨ u < v j) :
    Function.support (fun j : ℤ ↦ g j * qBinomZ q u (v j)) ⊆ (Finset.Icc a b : Set ℤ) := by
  intro j hj
  rw [Function.mem_support] at hj
  by_contra hnot
  have hnot' : j ∉ Finset.Icc a b := by simpa using hnot
  have hz : qBinomZ q u (v j) = 0 := by
    rcases hv j hnot' with hu | hv0 | huv
    · exact qBinomZ_of_neg_left q hu (v j)
    · exact qBinomZ_of_neg_right q u hv0
    · exact qBinomZ_of_lt q huv
  exact hj (by rw [hz, mul_zero])

private lemma finsum_mul_qBinomZ_eq_sum_Icc {A : Type*} [Semiring A] (q : A) (g : ℤ → A)
    (u : ℤ) (v : ℤ → ℤ) (a b : ℤ)
    (hv : ∀ j : ℤ, j ∉ Finset.Icc a b → u < 0 ∨ v j < 0 ∨ u < v j) :
    (∑ᶠ j : ℤ, g j * qBinomZ q u (v j)) = ∑ j ∈ Finset.Icc a b, g j * qBinomZ q u (v j) :=
  finsum_eq_sum_of_support_subset _ (support_mul_qBinomZ_subset_Icc q g u v a b hv)

private lemma bressoudG_term_vanish {N M : ℤ} {K : ℕ} (hK : 0 < K) {j : ℤ}
    (hj : j ∉ Finset.Icc (-((N.natAbs + M.natAbs : ℕ) : ℤ)) ((N.natAbs + M.natAbs : ℕ) : ℤ)) :
    N + M < 0 ∨ N - (K : ℤ) * j < 0 ∨ N + M < N - (K : ℤ) * j := by
  rw [Finset.mem_Icc] at hj
  by_cases hNM : N + M < 0
  · exact Or.inl hNM
  · right
    rcases lt_or_ge j (-((N.natAbs + M.natAbs : ℕ) : ℤ)) with hjl | hjr
    · have hmul : (K : ℤ) * j ≤ j := by nlinarith
      exact Or.inr (by omega)
    · have hjg : ((N.natAbs + M.natAbs : ℕ) : ℤ) < j := by omega
      have hmul : j ≤ (K : ℤ) * j := by nlinarith
      exact Or.inl (by omega)

/-- For every positive modulus $0 < K$, the summand of Bressoud's alternating $q$-binomial series
$j \mapsto (-1)^{|j|} q^{\mathrm{bressoudExp}(\alpha, \beta, K, j)} \binom{N + M}{N - K j}_q$ has
finite support in $\mathbb{Z}$ over any commutative ring `A`. -/
theorem finite_support_bressoudG_term {A : Type*} [CommRing A] (q : A) (N M : ℤ) (α β : ℚ)
    {K : ℕ} (hK : 0 < K) :
    (Function.support fun j : ℤ ↦
      (-1 : A) ^ j.natAbs * q ^ bressoudExp α β K j *
        qBinomZ q (N + M) (N - (K : ℤ) * j)).Finite :=
  (Finset.finite_toSet _).subset <|
    support_mul_qBinomZ_subset_Icc q (fun j ↦ (-1 : A) ^ j.natAbs * q ^ bressoudExp α β K j)
      (N + M) (fun j ↦ N - (K : ℤ) * j) (-((N.natAbs + M.natAbs : ℕ) : ℤ))
      ((N.natAbs + M.natAbs : ℕ) : ℤ) fun _ hj ↦ bressoudG_term_vanish hK hj

/-- Bilateral `finsum` representation of Bressoud's alternating $q$-binomial polynomial over any
commutative ring `A` when $0 < K$:
$G(N, M, \alpha, \beta, K, q) = \sum_{j \in \mathbb{Z}} (-1)^{|j|}
  q^{\mathrm{bressoudExp}(\alpha, \beta, K, j)} \binom{N + M}{N - K j}_q$. -/
theorem bressoudG_eq_finsum {A : Type*} [CommRing A] (q : A) (N M : ℤ) (α β : ℚ)
    {K : ℕ} (hK : 0 < K) :
    bressoudG q N M α β K =
      ∑ᶠ j : ℤ,
        (-1 : A) ^ j.natAbs * q ^ bressoudExp α β K j *
          qBinomZ q (N + M) (N - (K : ℤ) * j) := by
  rw [bressoudG_eq_sum_Icc q N M α β hK (N.natAbs + M.natAbs) le_rfl]
  exact (finsum_mul_qBinomZ_eq_sum_Icc q
    (fun j ↦ (-1 : A) ^ j.natAbs * q ^ bressoudExp α β K j) (N + M) (fun j ↦ N - (K : ℤ) * j)
    (-((N.natAbs + M.natAbs : ℕ) : ℤ)) ((N.natAbs + M.natAbs : ℕ) : ℤ)
    fun _ hj ↦ bressoudG_term_vanish hK hj).symm

/-- Every universal Gaussian $q$-binomial polynomial $\binom{n + m}{n}_X \in R[X]$ with
$n, m \in \mathbb{N}$ has nonnegative coefficients over any ordered semiring `R`. -/
theorem hasNonnegCoeffs_polyQBinom_add (R : Type*) [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (n m : ℕ) : (polyQBinomZ R ((n + m : ℕ) : ℤ) (n : ℤ)).HasNonnegCoeffs :=
  hasNonnegCoeffs_polyQBinomZ R ((n + m : ℕ) : ℤ) (n : ℤ)

/-- Boundary disproof at $(n, m) = (0, 0)$ in $\mathbb{Z}[X]$: the unguarded $q$-Pascal formula
fails because $\binom{0}{0}_X = 1$ whereas $\binom{-1}{-1}_X + X^0 \binom{-1}{0}_X = 0$. -/
theorem not_qBinomZ_pascal_zero_zero :
    qBinomZ (Polynomial.X : ℤ[X]) 0 0 ≠
      qBinomZ (Polynomial.X : ℤ[X]) (0 - 1) (0 - 1) +
        (Polynomial.X : ℤ[X]) ^ (0 : ℕ) * qBinomZ (Polynomial.X : ℤ[X]) (0 - 1) 0 := by
  rw [qBinomZ_zero_right _ le_rfl, qBinomZ_of_neg_left _ (by omega),
    qBinomZ_of_neg_left _ (by omega), mul_zero, add_zero]
  exact one_ne_zero

/-- Both $q$-Pascal recurrences for natural indices $n, m \in \mathbb{N}$ with
$n \ne 0 \lor m \ne 0$ over any semiring `A`:
$\binom{n}{m}_q = \binom{n - 1}{m - 1}_q + q^m \binom{n - 1}{m}_q$ and
$\binom{n - 1}{m - 1}_q + q^m \binom{n - 1}{m}_q =
  \binom{n - 1}{m}_q + q^{n - m} \binom{n - 1}{m - 1}_q$
(where for $n < m$ both sides of each equality vanish). -/
theorem qBinomZ_pascal_both_of_ne_zero {A : Type*} [Semiring A] (q : A) {n m : ℕ}
    (hnm : n ≠ 0 ∨ m ≠ 0) :
    qBinomZ q n m =
      qBinomZ q ((n : ℤ) - 1) ((m : ℤ) - 1) + q ^ m * qBinomZ q ((n : ℤ) - 1) m ∧
    qBinomZ q ((n : ℤ) - 1) ((m : ℤ) - 1) + q ^ m * qBinomZ q ((n : ℤ) - 1) m =
      qBinomZ q ((n : ℤ) - 1) m + q ^ (n - m) * qBinomZ q ((n : ℤ) - 1) ((m : ℤ) - 1) := by
  have hne : (n : ℤ) ≠ 0 ∨ (m : ℤ) ≠ 0 := by omega
  have h1 : qBinomZ q n m =
      qBinomZ q ((n : ℤ) - 1) ((m : ℤ) - 1) + q ^ m * qBinomZ q ((n : ℤ) - 1) m := by
    rw [qBinomZ_recurrence q hne, Int.natAbs_natCast, add_comm]
  refine ⟨h1, ?_⟩
  rw [← h1]
  rcases le_or_gt m n with hle | hlt
  · rw [qBinomZ_recurrence_dual q hne, show ((n : ℤ) - (m : ℤ)).natAbs = n - m by omega]
  · rw [qBinomZ_of_lt q (by omega : (n : ℤ) < m),
      qBinomZ_of_lt q (by omega : (n : ℤ) - 1 < m),
      qBinomZ_of_lt q (by omega : (n : ℤ) - 1 < (m : ℤ) - 1), mul_zero, add_zero]

/-- Finite Cauchy $q$-binomial identity in unrestricted `finsum` form over any commutative ring
`A`: $\sum_{n \in \mathbb{N}} q^{\binom{n}{2}} z^n \binom{L}{n}_q = (-z; q)_L$. -/
theorem sum_qBinom_pow_choose_two_eq_qPochhammer {A : Type*} [CommRing A] (q z : A) (L : ℕ) :
    (∑ᶠ n : ℕ, q ^ n.choose 2 * z ^ n * qBinom q L n) = qPochhammer (-z) q L := by
  have hsub :
      Function.support (fun n : ℕ ↦ q ^ n.choose 2 * z ^ n * qBinom q L n) ⊆
        (Finset.range (L + 1) : Set ℕ) := by
    intro n hn
    rw [Function.mem_support] at hn
    by_contra hnot
    have hgt : L < n := by
      simp only [Finset.mem_coe, Finset.mem_range] at hnot; omega
    exact hn (by rw [qBinom_eq_zero_of_lt q hgt, mul_zero])
  rw [finsum_eq_sum_of_support_subset _ hsub, sum_qBinom_mul_pow_choose_two]

end PreliminaryIdentities

/-! ### Cutoff-free bilateral `finsum` positivity-preserving transformations -/

section FinsumTransforms

/-- Berkovich's $C$-transformation summation formula in `finsum` form over $\mathbb{N}$:
$\sum_{k \ge 0} C_{L, k}(q) \binom{k}{\lfloor (k - a) / 2 \rfloor}_q =
q^{T(a)} \binom{2 L + 1}{L - a}_q$. -/
theorem sum_cTransform_qBinomZ_eq {A : Type*} [CommSemiring A] (q : A) (L : ℕ) (a : ℤ) :
    (∑ᶠ k : ℕ, cTransform q L k * qBinomZ q (k : ℤ) (((k : ℤ) - a) / 2)) =
      q ^ (triInt a).natAbs * qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - a) := by
  have hsub :
      Function.support (fun k : ℕ ↦ cTransform q L k * qBinomZ q (k : ℤ) (((k : ℤ) - a) / 2)) ⊆
        (Finset.range (L + 1) : Set ℕ) := by
    intro k hk
    rw [Function.mem_support] at hk
    by_contra hnot
    have hgt : L < k := by simp only [Finset.mem_coe, Finset.mem_range] at hnot; omega
    exact hk (by rw [cTransform_eq_zero_of_lt q hgt, zero_mul])
  rw [finsum_eq_sum_of_support_subset _ hsub, sum_cTransform_mul_qBinomZ]

/-- Warnaar's $W$-transformation summation formula in `finsum` form over $\mathbb{N}$:
$\sum_{k \ge 0} W_{L, k}(q) \binom{2 k}{k - a}_q = q^{2 a^2} \binom{2 L}{L - 2 a}_q$. -/
theorem sum_wTransform_qBinomZ_eq {A : Type*} [CommSemiring A] (q : A) (L : ℕ) (a : ℤ) :
    (∑ᶠ k : ℕ, wTransform q L k * qBinomZ q (2 * (k : ℤ)) ((k : ℤ) - a)) =
      q ^ (2 * a * a).natAbs * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * a) := by
  have hsub :
      Function.support (fun k : ℕ ↦ wTransform q L k * qBinomZ q (2 * (k : ℤ)) ((k : ℤ) - a)) ⊆
        (Finset.range (L + 1) : Set ℕ) := by
    intro k hk
    rw [Function.mem_support] at hk
    by_contra hnot
    have hgt : L < 2 * k := by simp only [Finset.mem_coe, Finset.mem_range] at hnot; omega
    exact hk (by rw [wTransform_eq_zero_of_lt q hgt, zero_mul])
  rw [finsum_eq_sum_of_support_subset _ hsub, sum_wTransform_mul_qBinomZ]

/-- Berkovich–Warnaar odd $O$-transformation summation formula in `finsum` form over $\mathbb{N}$:
$\sum_{k \ge 0} O_{L, k}(q) \binom{2 k + 1}{k - a}_q = q^{4 T(a)} \binom{2 L}{L - 2 a - 1}_q$. -/
theorem sum_oTransform_qBinomZ_eq {A : Type*} [CommSemiring A] (q : A) (L : ℕ) (a : ℤ) :
    (∑ᶠ k : ℕ, oTransform q L k * qBinomZ q (2 * (k : ℤ) + 1) ((k : ℤ) - a)) =
      q ^ (4 * (triInt a).natAbs) * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * a - 1) := by
  have hsub :
      Function.support
          (fun k : ℕ ↦ oTransform q L k * qBinomZ q (2 * (k : ℤ) + 1) ((k : ℤ) - a)) ⊆
        (Finset.range (L + 1) : Set ℕ) := by
    intro k hk
    rw [Function.mem_support] at hk
    by_contra hnot
    have hgt : L < 2 * k + 1 := by simp only [Finset.mem_coe, Finset.mem_range] at hnot; omega
    exact hk (by rw [oTransform_eq_zero_of_lt q hgt, zero_mul])
  rw [finsum_eq_sum_of_support_subset _ hsub, sum_oTransform_mul_qBinomZ]

/-- For any function $\alpha : \mathbb{Z} \to A$ into a semiring `A` and $k \in \mathbb{N}$, the
summand $j \mapsto \alpha(j) \binom{k}{\lfloor (k - j) / 2 \rfloor}_q$ has finite support
(contained in $[-(k + 1), k]$). -/
theorem finite_support_mul_qBinomZ_ediv_two {A : Type*} [Semiring A] (q : A) (α : ℤ → A)
    (k : ℕ) :
    (Function.support fun j : ℤ ↦ α j * qBinomZ q (k : ℤ) (((k : ℤ) - j) / 2)).Finite :=
  (Finset.finite_toSet _).subset <|
    support_mul_qBinomZ_subset_Icc q α (k : ℤ) (fun j ↦ ((k : ℤ) - j) / 2)
      (-((k : ℤ) + 1)) (k : ℤ) fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; right; omega

/-- For any function $\alpha : \mathbb{Z} \to A$ into a semiring `A` and $k \in \mathbb{N}$, the
summand $j \mapsto \alpha(j) \binom{2 k}{k - j}_q$ has finite support (contained in $[-k, k]$). -/
theorem finite_support_mul_qBinomZ_two_mul {A : Type*} [Semiring A] (q : A) (α : ℤ → A)
    (k : ℕ) :
    (Function.support fun j : ℤ ↦ α j * qBinomZ q (2 * (k : ℤ)) ((k : ℤ) - j)).Finite :=
  (Finset.finite_toSet _).subset <|
    support_mul_qBinomZ_subset_Icc q α (2 * (k : ℤ)) (fun j ↦ (k : ℤ) - j)
      (-(k : ℤ)) (k : ℤ) fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; right; omega

/-- For any function $\alpha : \mathbb{Z} \to A$ into a semiring `A` and $k \in \mathbb{N}$, the
summand $j \mapsto \alpha(j) \binom{2 k + 1}{k - j}_q$ has finite support
(contained in $[-(k + 1), k]$). -/
theorem finite_support_mul_qBinomZ_two_mul_add_one {A : Type*} [Semiring A] (q : A) (α : ℤ → A)
    (k : ℕ) :
    (Function.support fun j : ℤ ↦ α j * qBinomZ q (2 * (k : ℤ) + 1) ((k : ℤ) - j)).Finite :=
  (Finset.finite_toSet _).subset <|
    support_mul_qBinomZ_subset_Icc q α (2 * (k : ℤ) + 1) (fun j ↦ (k : ℤ) - j)
      (-((k : ℤ) + 1)) (k : ℤ) fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; right; omega

/-- For any function $\alpha : \mathbb{Z} \to A$ into a semiring `A` and $L \in \mathbb{N}$, the
summand $j \mapsto \alpha(j) \binom{2 L}{L - 2 j}_q$ has finite support (contained in $[-L, L]$). -/
theorem finite_support_mul_qBinomZ_two_mul_sub_two_mul {A : Type*} [Semiring A] (q : A)
    (α : ℤ → A) (L : ℕ) :
    (Function.support fun j : ℤ ↦ α j * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j)).Finite :=
  (Finset.finite_toSet _).subset <|
    support_mul_qBinomZ_subset_Icc q α (2 * (L : ℤ)) (fun j ↦ (L : ℤ) - 2 * j)
      (-(L : ℤ)) (L : ℤ) fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; right; omega

/-- For any function $\alpha : \mathbb{Z} \to A$ into a semiring `A` and $L \in \mathbb{N}$, the
summand $j \mapsto \alpha(j) \binom{2 L}{L - 2 j - 1}_q$ has finite support
(contained in $[-(L + 1), L]$). -/
theorem finite_support_mul_qBinomZ_two_mul_sub_two_mul_sub_one {A : Type*} [Semiring A] (q : A)
    (α : ℤ → A) (L : ℕ) :
    (Function.support fun j : ℤ ↦ α j * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)).Finite :=
  (Finset.finite_toSet _).subset <|
    support_mul_qBinomZ_subset_Icc q α (2 * (L : ℤ)) (fun j ↦ (L : ℤ) - 2 * j - 1)
      (-((L : ℤ) + 1)) (L : ℤ) fun j hj ↦ by
        rw [Finset.mem_Icc] at hj; right; omega

private lemma parity_qBinomZ_out_of_bounds {v : ℕ} (hv : 0 < v) {u c B : ℤ} (hu : 0 ≤ u)
    (hc : c ≤ B) (hhigh : u < c + B) {j : ℤ} (hj : j ∉ Finset.Icc (-B) B) :
    u < 0 ∨ c - (v : ℤ) * j < 0 ∨ u < c - (v : ℤ) * j := by
  rw [Finset.mem_Icc] at hj
  have hv1 : (1 : ℤ) ≤ (v : ℤ) := by omega
  right
  rcases lt_or_ge j (-B) with hjl | hjr
  · have hvj : (v : ℤ) * j ≤ j := by nlinarith
    exact Or.inr (by linarith)
  · have hjg : B < j := by omega
    have hvj : j ≤ (v : ℤ) * j := by nlinarith
    exact Or.inl (by linarith)

/-- For any function $\alpha : \mathbb{Z} \to A$ into a semiring `A`, $0 < v$, and
$k, \Delta \in \mathbb{N}$, the parity-kernel summand
$j \mapsto \alpha(j) \binom{2 k + \Delta}{k - v j}_q$ has finite support. -/
theorem finite_support_mul_qBinomZ_parity {A : Type*} [Semiring A] (q : A) (α : ℤ → A)
    {v : ℕ} (hv : 0 < v) (k Δ : ℕ) :
    (Function.support fun j : ℤ ↦
      α j * qBinomZ q (2 * (k : ℤ) + Δ) ((k : ℤ) - (v : ℤ) * j)).Finite :=
  (Finset.finite_toSet _).subset <|
    support_mul_qBinomZ_subset_Icc q α (2 * (k : ℤ) + Δ) (fun j ↦ (k : ℤ) - (v : ℤ) * j)
      (-((k + Δ + 1 : ℕ) : ℤ)) ((k + Δ + 1 : ℕ) : ℤ) fun _ hj ↦
        parity_qBinomZ_out_of_bounds hv (by omega) (by omega) (by omega) hj

/-- Cutoff-free Berkovich $C$-transformation identity over any commutative semiring `A`: if
$F_k = \sum_{j \in \mathbb{Z}} \alpha(j) \binom{k}{\lfloor (k - j) / 2 \rfloor}_q$ for all
$k \in \mathbb{N}$, then $\sum_{k = 0}^L C_{L, k}(q) F_k =
\sum_{j \in \mathbb{Z}} \alpha(j) q^{T(j)} \binom{2 L + 1}{L - j}_q$. -/
theorem sum_cTransform_mul_finsum {A : Type*} [CommSemiring A] (q : A) (L : ℕ)
    (α : ℤ → A) (F : ℕ → A)
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * qBinomZ q (k : ℤ) (((k : ℤ) - j) / 2)) :
    ∑ k ∈ Finset.range (L + 1), cTransform q L k * F k =
      ∑ᶠ j : ℤ, α j * q ^ (triInt j).natAbs * qBinomZ q (2 * (L : ℤ) + 1) ((L : ℤ) - j) := by
  let B : ℕ := L + 1
  rw [sum_cTransform_mul_sum q L B α F fun k hk ↦ by
    rw [hF k]
    exact finsum_mul_qBinomZ_eq_sum_Icc q α (k : ℤ) (fun j ↦ ((k : ℤ) - j) / 2)
      (-(B : ℤ)) (B : ℤ) fun j hj ↦ by rw [Finset.mem_Icc] at hj; right; omega]
  exact (finsum_mul_qBinomZ_eq_sum_Icc q (fun j ↦ α j * q ^ (triInt j).natAbs)
    (2 * (L : ℤ) + 1) (fun j ↦ (L : ℤ) - j) (-(B : ℤ)) (B : ℤ) fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; right; omega).symm

/-- Cutoff-free positivity preservation for Berkovich's $C$-transformation over any ordered
commutative semiring `R`: if $F_k \in R[X]$ has nonnegative coefficients and equals
$\sum_{j \in \mathbb{Z}} \alpha(j) \binom{k}{\lfloor (k - j) / 2 \rfloor}_X$ for every
$k \in \mathbb{N}$, then $\sum_{j \in \mathbb{Z}} \alpha(j) X^{T(j)} \binom{2 L + 1}{L - j}_X$
has nonnegative coefficients. -/
theorem hasNonnegCoeffs_finsum_polyCTransform (R : Type*) [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (L : ℕ) (α : ℤ → R[X]) (F : ℕ → R[X])
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * polyQBinomZ R (k : ℤ) (((k : ℤ) - j) / 2))
    (hnn : ∀ k : ℕ, (F k).HasNonnegCoeffs) :
    (∑ᶠ j : ℤ,
      α j * (Polynomial.X : R[X]) ^ (triInt j).natAbs *
        polyQBinomZ R (2 * (L : ℤ) + 1) ((L : ℤ) - j)).HasNonnegCoeffs := by
  have heq := sum_cTransform_mul_finsum (Polynomial.X : R[X]) L α F fun k ↦ by
    simpa only [polyQBinomZ_def] using hF k
  simp only [polyQBinomZ_def]
  rw [← heq]
  exact Polynomial.HasNonnegCoeffs.sum _ fun k _ ↦ by
    simpa only [polyCTransform_def] using (hasNonnegCoeffs_polyCTransform R L k).mul (hnn k)

/-- Cutoff-free Warnaar $W$-transformation identity over any commutative semiring `A`: if
$F_k = \sum_{j \in \mathbb{Z}} \alpha(j) \binom{2 k}{k - j}_q$ for all $k \in \mathbb{N}$, then
$\sum_{k = 0}^L W_{L, k}(q) F_k =
\sum_{j \in \mathbb{Z}} \alpha(j) q^{2 j^2} \binom{2 L}{L - 2 j}_q$. -/
theorem sum_wTransform_mul_finsum {A : Type*} [CommSemiring A] (q : A) (L : ℕ)
    (α : ℤ → A) (F : ℕ → A)
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ)) ((k : ℤ) - j)) :
    ∑ k ∈ Finset.range (L + 1), wTransform q L k * F k =
      ∑ᶠ j : ℤ, α j * q ^ (2 * j * j).natAbs * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j) := by
  rw [sum_wTransform_mul_sum q L L α F fun k hk ↦ by
    rw [hF k]
    exact finsum_mul_qBinomZ_eq_sum_Icc q α (2 * (k : ℤ)) (fun j ↦ (k : ℤ) - j)
      (-(L : ℤ)) (L : ℤ) fun j hj ↦ by rw [Finset.mem_Icc] at hj; right; omega]
  exact (finsum_mul_qBinomZ_eq_sum_Icc q (fun j ↦ α j * q ^ (2 * j * j).natAbs)
    (2 * (L : ℤ)) (fun j ↦ (L : ℤ) - 2 * j) (-(L : ℤ)) (L : ℤ) fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; right; omega).symm

/-- Cutoff-free positivity preservation for Warnaar's $W$-transformation over any ordered
commutative semiring `R`: if $F_k \in R[X]$ has nonnegative coefficients and equals
$\sum_{j \in \mathbb{Z}} \alpha(j) \binom{2 k}{k - j}_X$ for every $k \in \mathbb{N}$, then
$\sum_{j \in \mathbb{Z}} \alpha(j) X^{2 j^2} \binom{2 L}{L - 2 j}_X$ has nonnegative
coefficients. -/
theorem hasNonnegCoeffs_finsum_polyWTransform (R : Type*) [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (L : ℕ) (α : ℤ → R[X]) (F : ℕ → R[X])
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * polyQBinomZ R (2 * (k : ℤ)) ((k : ℤ) - j))
    (hnn : ∀ k : ℕ, (F k).HasNonnegCoeffs) :
    (∑ᶠ j : ℤ,
      α j * (Polynomial.X : R[X]) ^ (2 * j * j).natAbs *
        polyQBinomZ R (2 * (L : ℤ)) ((L : ℤ) - 2 * j)).HasNonnegCoeffs := by
  have heq := sum_wTransform_mul_finsum (Polynomial.X : R[X]) L α F fun k ↦ by
    simpa only [polyQBinomZ_def] using hF k
  simp only [polyQBinomZ_def]
  rw [← heq]
  exact Polynomial.HasNonnegCoeffs.sum _ fun k _ ↦ by
    simpa only [polyWTransform_def] using (hasNonnegCoeffs_polyWTransform R L k).mul (hnn k)

/-- Cutoff-free Berkovich–Warnaar odd $O$-transformation identity over any commutative semiring
`A`: if $F_k = \sum_{j \in \mathbb{Z}} \alpha(j) \binom{2 k + 1}{k - j}_q$ for all
$k \in \mathbb{N}$, then $\sum_{k = 0}^L O_{L, k}(q) F_k =
\sum_{j \in \mathbb{Z}} \alpha(j) q^{4 T(j)} \binom{2 L}{L - 2 j - 1}_q$. -/
theorem sum_oTransform_mul_finsum {A : Type*} [CommSemiring A] (q : A) (L : ℕ)
    (α : ℤ → A) (F : ℕ → A)
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ) + 1) ((k : ℤ) - j)) :
    ∑ k ∈ Finset.range (L + 1), oTransform q L k * F k =
      ∑ᶠ j : ℤ,
        α j * q ^ (4 * (triInt j).natAbs) * qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1) := by
  let B : ℕ := L + 1
  rw [sum_oTransform_mul_sum q L B α F fun k hk ↦ by
    rw [hF k]
    exact finsum_mul_qBinomZ_eq_sum_Icc q α (2 * (k : ℤ) + 1) (fun j ↦ (k : ℤ) - j)
      (-(B : ℤ)) (B : ℤ) fun j hj ↦ by rw [Finset.mem_Icc] at hj; right; omega]
  exact (finsum_mul_qBinomZ_eq_sum_Icc q (fun j ↦ α j * q ^ (4 * (triInt j).natAbs))
    (2 * (L : ℤ)) (fun j ↦ (L : ℤ) - 2 * j - 1) (-(B : ℤ)) (B : ℤ) fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; right; omega).symm

/-- Cutoff-free positivity preservation for the odd $O$-transformation over any ordered commutative
semiring `R`: if $F_k \in R[X]$ has nonnegative coefficients and equals
$\sum_{j \in \mathbb{Z}} \alpha(j) \binom{2 k + 1}{k - j}_X$ for every $k \in \mathbb{N}$, then
$\sum_{j \in \mathbb{Z}} \alpha(j) X^{4 T(j)} \binom{2 L}{L - 2 j - 1}_X$ has nonnegative
coefficients. -/
theorem hasNonnegCoeffs_finsum_polyOTransform (R : Type*) [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] (L : ℕ) (α : ℤ → R[X]) (F : ℕ → R[X])
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * polyQBinomZ R (2 * (k : ℤ) + 1) ((k : ℤ) - j))
    (hnn : ∀ k : ℕ, (F k).HasNonnegCoeffs) :
    (∑ᶠ j : ℤ,
      α j * (Polynomial.X : R[X]) ^ (4 * (triInt j).natAbs) *
        polyQBinomZ R (2 * (L : ℤ)) ((L : ℤ) - 2 * j - 1)).HasNonnegCoeffs := by
  have heq := sum_oTransform_mul_finsum (Polynomial.X : R[X]) L α F fun k ↦ by
    simpa only [polyQBinomZ_def] using hF k
  simp only [polyQBinomZ_def]
  rw [← heq]
  exact Polynomial.HasNonnegCoeffs.sum _ fun k _ ↦ by
    simpa only [polyOTransform_def] using (hasNonnegCoeffs_polyOTransform R L k).mul (hnn k)

end FinsumTransforms

/-! ### Unified parity-dispatch kernel identity and `finsum` transformation -/

section ParityKernel

private lemma parity_exp_nonneg {v Δ : ℕ} (hΔ : Δ < v) (j : ℤ) :
    0 ≤ 2 * (v : ℤ) * (v : ℤ) * j * j + 2 * (v : ℤ) * (Δ : ℤ) * j := by
  rcases le_or_gt 0 j with hj | hj
  · positivity
  · have hvt : (Δ : ℤ) < (v : ℤ) * (-j) := by nlinarith
    have hprod : 0 < 2 * (v : ℤ) * (-j) * ((v : ℤ) * (-j) - (Δ : ℤ)) :=
      mul_pos (by nlinarith) (by omega)
    linarith [show 2 * (v : ℤ) * (-j) * ((v : ℤ) * (-j) - (Δ : ℤ)) =
      2 * (v : ℤ) * (v : ℤ) * j * j + 2 * (v : ℤ) * (Δ : ℤ) * j by ring]

private lemma poly_X_pow_mul_left_cancel {R : Type*} [Semiring R] (n : ℕ) {p q : R[X]}
    (h : (Polynomial.X : R[X]) ^ n * p = (Polynomial.X : R[X]) ^ n * q) : p = q := by
  ext i
  simpa only [Polynomial.coeff_X_pow_mul] using congrArg (fun P ↦ P.coeff (i + n)) h

private lemma sum_range_shift_add {M : Type*} [AddCommMonoid M] (L d : ℕ) (f g : ℕ → M)
    (hlow : ∀ K' : ℕ, K' < d → K' ≤ L → f K' = 0)
    (hhigh : ∀ k : ℕ, k ≤ L → L < k + d → g k = 0)
    (heq : ∀ k : ℕ, k + d ≤ L → f (k + d) = g k) :
    ∑ K' ∈ Finset.range (L + 1), f K' = ∑ k ∈ Finset.range (L + 1), g k := by
  have hf : ∑ K' ∈ Finset.range (L + 1), f K' =
      ∑ K' ∈ (Finset.range (L + 1)).filter (fun K' ↦ d ≤ K'), f K' := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun K' hK' hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hK' hnot
    exact hlow K' (by omega) (by omega)
  have hg : ∑ k ∈ Finset.range (L + 1), g k =
      ∑ k ∈ (Finset.range (L + 1)).filter (fun k ↦ k + d ≤ L), g k := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hk hnot
    exact hhigh k (by omega) (by omega)
  rw [hf, hg]
  symm
  refine Finset.sum_bij (fun k _ ↦ k + d) ?_ ?_ ?_ fun k hk ↦ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, by omega⟩
  · intro _ _ _ _ h; omega
  · intro K' hK'
    simp only [Finset.mem_filter, Finset.mem_range] at hK'
    refine ⟨K' - d, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · simp only [Finset.mem_filter] at hk
    exact (heq k hk.2).symm

private lemma sum_parityKernel_poly_nat {v Δ : ℕ} (hΔ : Δ < v) (L : ℕ) (j : ℤ) :
    ∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
      (Polynomial.X : ℕ[X]) ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k)) *
        qTrinomPair (Polynomial.X : ℕ[X]) L m (2 * k + Δ) *
        qBinomZ (Polynomial.X : ℕ[X]) (2 * (k : ℤ) + Δ) ((k : ℤ) - (v : ℤ) * j) =
      (Polynomial.X : ℕ[X]) ^
          (2 * (v : ℤ) * (v : ℤ) * j * j + 2 * (v : ℤ) * Δ * j).natAbs *
        qBinomZ (Polynomial.X : ℕ[X]) (2 * (L : ℤ)) ((L : ℤ) - Δ - 2 * (v : ℤ) * j) := by
  set X : ℕ[X] := Polynomial.X
  have hnn := parity_exp_nonneg hΔ j
  rcases Nat.even_or_odd Δ with ⟨d, hd⟩ | ⟨d, hd⟩
  · have hΔd : Δ = 2 * d := by omega
    subst hΔd
    let a : ℤ := (d : ℤ) + (v : ℤ) * j
    have hw := sum_wTransform_mul_qBinomZ X L a
    have hmul_rhs :
        X ^ (2 * a * a).natAbs * qBinomZ X (2 * (L : ℤ)) ((L : ℤ) - 2 * a) =
          X ^ (2 * d ^ 2) *
            (X ^ (2 * (v : ℤ) * (v : ℤ) * j * j + 2 * (v : ℤ) * ((2 * d : ℕ) : ℤ) * j).natAbs *
              qBinomZ X (2 * (L : ℤ)) ((L : ℤ) - ((2 * d : ℕ) : ℤ) - 2 * (v : ℤ) * j)) := by
      have hexp :
          (2 * a * a).natAbs =
            2 * d ^ 2 +
              (2 * (v : ℤ) * (v : ℤ) * j * j + 2 * (v : ℤ) * ((2 * d : ℕ) : ℤ) * j).natAbs := by
        have ha_nn : 0 ≤ 2 * a * a := by nlinarith [sq_nonneg a]
        have hZ : 2 * a * a =
            ((2 * d ^ 2 : ℕ) : ℤ) +
              (2 * (v : ℤ) * (v : ℤ) * j * j + 2 * (v : ℤ) * ((2 * d : ℕ) : ℤ) * j) := by
          dsimp [a]; ring
        omega
      rw [hexp, pow_add, mul_assoc]
      congr 3; dsimp [a]; ring
    have hmul_lhs :
        ∑ K' ∈ Finset.range (L + 1), wTransform X L K' * qBinomZ X (2 * (K' : ℤ)) ((K' : ℤ) - a) =
          X ^ (2 * d ^ 2) *
            ∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
              X ^ ((m + k) ^ 2 + k ^ 2 + 2 * d * (m + 2 * k)) *
                qTrinomPair X (L : ℤ) (m : ℤ) (2 * (k : ℤ) + ((2 * d : ℕ) : ℤ)) *
                qBinomZ X (2 * (k : ℤ) + ((2 * d : ℕ) : ℤ)) ((k : ℤ) - (v : ℤ) * j) := by
      simp_rw [wTransform_def, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine sum_range_shift_add L d _ _ (fun K' hK' _ ↦ ?_) (fun k _ hgt ↦ ?_) (fun k _ ↦ ?_)
      · rcases le_or_gt 0 j with hj0 | hj0
        · rw [qBinomZ_of_neg_right X _ (by dsimp [a]; nlinarith : (K' : ℤ) - a < 0), mul_zero]
        · rw [qBinomZ_of_lt X (by dsimp [a]; nlinarith : 2 * (K' : ℤ) < (K' : ℤ) - a), mul_zero]
      · rw [qTrinomPair_def,
          qBinomZ_of_lt X (by omega : (L : ℤ) - (m : ℤ) < 2 * (k : ℤ) + ((2 * d : ℕ) : ℤ)),
          mul_zero, mul_zero, zero_mul, mul_zero]
      · have hexp :
            (m + (k + d)) ^ 2 + (k + d) ^ 2 =
              2 * d ^ 2 + ((m + k) ^ 2 + k ^ 2 + 2 * d * (m + 2 * k)) := by ring
        rw [hexp, pow_add]
        have h1 : 2 * ((k + d : ℕ) : ℤ) = 2 * (k : ℤ) + ((2 * d : ℕ) : ℤ) := by omega
        have h3 : ((k + d : ℕ) : ℤ) - a = (k : ℤ) - (v : ℤ) * j := by dsimp [a]; omega
        rw [h1, h3]
        simp only [mul_assoc]
    rw [hmul_lhs, hmul_rhs] at hw
    exact poly_X_pow_mul_left_cancel (2 * d ^ 2) hw
  · subst hd
    let a : ℤ := (d : ℤ) + (v : ℤ) * j
    have ho := sum_oTransform_mul_qBinomZ X L a
    have hmul_rhs :
        X ^ (4 * (triInt a).natAbs) * qBinomZ X (2 * (L : ℤ)) ((L : ℤ) - 2 * a - 1) =
          X ^ (2 * d * (d + 1)) *
            (X ^ (2 * (v : ℤ) * (v : ℤ) * j * j +
                2 * (v : ℤ) * ((2 * d + 1 : ℕ) : ℤ) * j).natAbs *
              qBinomZ X (2 * (L : ℤ))
                ((L : ℤ) - ((2 * d + 1 : ℕ) : ℤ) - 2 * (v : ℤ) * j)) := by
      have hexp :
          4 * (triInt a).natAbs =
            2 * d * (d + 1) +
              (2 * (v : ℤ) * (v : ℤ) * j * j +
                2 * (v : ℤ) * ((2 * d + 1 : ℕ) : ℤ) * j).natAbs := by
        have htr_nn : 0 ≤ triInt a := triInt_nonneg a
        have h2tr := two_mul_triInt a
        have hZ : 4 * triInt a =
            ((2 * d * (d + 1) : ℕ) : ℤ) +
              (2 * (v : ℤ) * (v : ℤ) * j * j + 2 * (v : ℤ) * ((2 * d + 1 : ℕ) : ℤ) * j) := by
          have h4 : (4 : ℤ) * triInt a = 2 * (2 * triInt a) := by ring
          rw [h4, h2tr]
          dsimp [a]
          ring
        omega
      rw [hexp, pow_add, mul_assoc]
      congr 3; dsimp [a]; ring
    have hmul_lhs :
        ∑ K' ∈ Finset.range (L + 1),
          oTransform X L K' * qBinomZ X (2 * (K' : ℤ) + 1) ((K' : ℤ) - a) =
          X ^ (2 * d * (d + 1)) *
            ∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
              X ^ ((m + k) ^ 2 + k ^ 2 + (2 * d + 1) * (m + 2 * k)) *
                qTrinomPair X (L : ℤ) (m : ℤ) (2 * (k : ℤ) + ((2 * d + 1 : ℕ) : ℤ)) *
                qBinomZ X (2 * (k : ℤ) + ((2 * d + 1 : ℕ) : ℤ)) ((k : ℤ) - (v : ℤ) * j) := by
      simp_rw [oTransform_def, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine sum_range_shift_add L d _ _ (fun K' hK' _ ↦ ?_) (fun k _ hgt ↦ ?_) (fun k _ ↦ ?_)
      · rcases le_or_gt 0 j with hj0 | hj0
        · rw [qBinomZ_of_neg_right X _ (by dsimp [a]; nlinarith : (K' : ℤ) - a < 0), mul_zero]
        · rw [qBinomZ_of_lt X (by dsimp [a]; nlinarith : 2 * (K' : ℤ) + 1 < (K' : ℤ) - a),
            mul_zero]
      · rw [qTrinomPair_def,
          qBinomZ_of_lt X
            (by omega : (L : ℤ) - (m : ℤ) < 2 * (k : ℤ) + ((2 * d + 1 : ℕ) : ℤ)),
          mul_zero, mul_zero, zero_mul, mul_zero]
      · have hexp :
            (m + (k + d)) * (m + (k + d) + 1) + (k + d) * (k + d + 1) =
              2 * d * (d + 1) + ((m + k) ^ 2 + k ^ 2 + (2 * d + 1) * (m + 2 * k)) := by ring
        rw [hexp, pow_add]
        have h1 : 2 * ((k + d : ℕ) : ℤ) + 1 = 2 * (k : ℤ) + ((2 * d + 1 : ℕ) : ℤ) := by omega
        have h3 : ((k + d : ℕ) : ℤ) - a = (k : ℤ) - (v : ℤ) * j := by dsimp [a]; omega
        rw [h1, h3]
        simp only [mul_assoc]
    rw [hmul_lhs, hmul_rhs] at ho
    exact poly_X_pow_mul_left_cancel (2 * d * (d + 1)) ho

/-- Unified even/odd parity-dispatch kernel identity over any commutative semiring `A`: for
$\Delta < v$, $L \in \mathbb{N}$, and $j \in \mathbb{Z}$,
$\sum_{m = 0}^L \sum_{k = 0}^L q^{(m + k)^2 + k^2 + \Delta (m + 2 k)}
  \binom{L}{m}_q \binom{L - m}{2 k + \Delta}_q \binom{2 k + \Delta}{k - v j}_q =
q^{|2 v^2 j^2 + 2 v \Delta j|} \binom{2 L}{L - \Delta - 2 v j}_q$. -/
theorem sum_parityKernel_mul_qBinomZ {A : Type*} [CommSemiring A] (q : A)
    {v Δ : ℕ} (hΔ : Δ < v) (L : ℕ) (j : ℤ) :
    ∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
      q ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k)) *
        qTrinomPair q L m (2 * k + Δ) *
        qBinomZ q (2 * (k : ℤ) + Δ) ((k : ℤ) - (v : ℤ) * j) =
      q ^ (2 * (v : ℤ) * (v : ℤ) * j * j + 2 * (v : ℤ) * Δ * j).natAbs *
        qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - Δ - 2 * (v : ℤ) * j) := by
  have hmap := congrArg (Polynomial.aeval q).toRingHom (sum_parityKernel_poly_nat hΔ L j)
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul, map_pow,
    Polynomial.aeval_X, map_qTrinomPair, map_qBinomZ] using hmap

/-- Cutoff-free `finsum` transformation for the unified parity-dispatch kernel over any commutative
semiring `A`: for $\Delta < v$, if
$F_k = \sum_{j \in \mathbb{Z}} \alpha(j) \binom{2 k + \Delta}{k - v j}_q$ for all
$k \in \mathbb{N}$, then
$\sum_{m = 0}^L \sum_{k = 0}^L q^{(m + k)^2 + k^2 + \Delta (m + 2 k)}
  \binom{L}{m}_q \binom{L - m}{2 k + \Delta}_q F_k =
\sum_{j \in \mathbb{Z}} \alpha(j) q^{|2 v^2 j^2 + 2 v \Delta j|}
  \binom{2 L}{L - \Delta - 2 v j}_q$. -/
theorem sum_parityKernel_finsum {A : Type*} [CommSemiring A] (q : A)
    {v Δ : ℕ} (hΔ : Δ < v) (L : ℕ) (α : ℤ → A) (F : ℕ → A)
    (hF : ∀ k : ℕ, F k = ∑ᶠ j : ℤ, α j * qBinomZ q (2 * (k : ℤ) + Δ) ((k : ℤ) - (v : ℤ) * j)) :
    ∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
      q ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k)) *
        qTrinomPair q L m (2 * k + Δ) * F k =
      ∑ᶠ j : ℤ,
        α j * q ^ (2 * (v : ℤ) * (v : ℤ) * j * j + 2 * (v : ℤ) * Δ * j).natAbs *
          qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - Δ - 2 * (v : ℤ) * j) := by
  let B : ℕ := L + Δ + 1
  have hv : 0 < v := by omega
  have h1 :
      ∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
        q ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k)) *
          qTrinomPair q L m (2 * k + Δ) * F k =
      ∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
        ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
          α j * (q ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k)) *
            qTrinomPair q L m (2 * k + Δ) *
            qBinomZ q (2 * (k : ℤ) + Δ) ((k : ℤ) - (v : ℤ) * j)) := by
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hF k, finsum_mul_qBinomZ_eq_sum_Icc q α (2 * (k : ℤ) + Δ)
      (fun j ↦ (k : ℤ) - (v : ℤ) * j) (-(B : ℤ)) (B : ℤ) (fun _ hj ↦
        parity_qBinomZ_out_of_bounds hv (by omega) (by omega) (by omega) hj), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1]
  trans ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
      α j * (∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
        q ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k)) *
          qTrinomPair q L m (2 * k + Δ) *
          qBinomZ q (2 * (k : ℤ) + Δ) ((k : ℤ) - (v : ℤ) * j))
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm, Finset.sum_comm]
  · have hrhs :
        ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
          α j * (∑ m ∈ Finset.range (L + 1), ∑ k ∈ Finset.range (L + 1),
            q ^ ((m + k) ^ 2 + k ^ 2 + Δ * (m + 2 * k)) *
              qTrinomPair q L m (2 * k + Δ) *
              qBinomZ q (2 * (k : ℤ) + Δ) ((k : ℤ) - (v : ℤ) * j)) =
        ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
          α j * q ^ (2 * (v : ℤ) * (v : ℤ) * j * j + 2 * (v : ℤ) * Δ * j).natAbs *
            qBinomZ q (2 * (L : ℤ)) ((L : ℤ) - Δ - 2 * (v : ℤ) * j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sum_parityKernel_mul_qBinomZ q hΔ L j, ← mul_assoc]
    rw [hrhs]
    exact (finsum_mul_qBinomZ_eq_sum_Icc q
      (fun j ↦ α j * q ^ (2 * (v : ℤ) * (v : ℤ) * j * j + 2 * (v : ℤ) * Δ * j).natAbs)
      (2 * (L : ℤ)) (fun j ↦ (L : ℤ) - Δ - 2 * (v : ℤ) * j) (-(B : ℤ)) (B : ℤ) fun _ hj ↦
        parity_qBinomZ_out_of_bounds (v := 2 * v) (by omega) (by omega) (by dsimp [B]; omega)
          (by dsimp [B]; omega) hj).symm

/-- Positivity preservation for the unified parity-dispatch kernel over any ordered commutative
semiring `R`: for $\Delta < v$, if $F_k \in R[X]$ has nonnegative coefficients and equals
$\sum_{j \in \mathbb{Z}} \alpha(j) \binom{2 k + \Delta}{k - v j}_X$ for every $k \in \mathbb{N}$,
then $\sum_{j \in \mathbb{Z}} \alpha(j) X^{|2 v^2 j^2 + 2 v \Delta j|}
\binom{2 L}{L - \Delta - 2 v j}_X$ has nonnegative coefficients. -/
theorem hasNonnegCoeffs_finsum_polyParityKernel (R : Type*) [CommSemiring R] [PartialOrder R]
    [IsOrderedRing R] {v Δ : ℕ} (hΔ : Δ < v) (L : ℕ) (α : ℤ → R[X]) (F : ℕ → R[X])
    (hF : ∀ k : ℕ,
      F k = ∑ᶠ j : ℤ, α j * polyQBinomZ R (2 * (k : ℤ) + Δ) ((k : ℤ) - (v : ℤ) * j))
    (hnn : ∀ k : ℕ, (F k).HasNonnegCoeffs) :
    (∑ᶠ j : ℤ,
      α j *
        (Polynomial.X : R[X]) ^
          (2 * (v : ℤ) * (v : ℤ) * j * j + 2 * (v : ℤ) * Δ * j).natAbs *
        polyQBinomZ R (2 * (L : ℤ)) ((L : ℤ) - Δ - 2 * (v : ℤ) * j)).HasNonnegCoeffs := by
  have heq := sum_parityKernel_finsum (Polynomial.X : R[X]) hΔ L α F fun k ↦ by
    simpa only [polyQBinomZ_def] using hF k
  simp only [polyQBinomZ_def]
  rw [← heq]
  refine Polynomial.HasNonnegCoeffs.sum _ fun m _ ↦ Polynomial.HasNonnegCoeffs.sum _ fun k _ ↦ ?_
  exact ((Polynomial.hasNonnegCoeffs_X_pow _).mul
    (by simpa only [polyQTrinomPair_def] using
      hasNonnegCoeffs_polyQTrinomPair R L m (2 * k + Δ))).mul (hnn k)

end ParityKernel

end Papers.arxiv_2111_13994
