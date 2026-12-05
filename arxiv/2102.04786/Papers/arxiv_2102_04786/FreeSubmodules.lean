module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaka Cimprič, "Prime and semiprime
   submodules of $R^n$ and a related Nullstellensatz for $M_n(R)$", arXiv:2102.04786 (v1),
   https://arxiv.org/abs/2102.04786, DOI: https://doi.org/10.1142/s0219498822502176. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Submodule.FreePrime
public import PaperLib.RingTheory.Submodule.Prime

/-!
# Prime and Maximal Submodules of Free Modules $R^n$

Formalizes Sections 1 and 2 of Jaka Cimprič, *Prime and semiprime submodules of $R^n$ and a
related Nullstellensatz for $M_n(R)$* (`arXiv:2102.04786v1`, published in *Journal of Algebra and
Its Applications*, DOI `10.1142/s0219498822502176`).

## Main declarations

- `Papers.arxiv_2102_04786.colonIdeal`, `Papers.arxiv_2102_04786.IsPPrime`,
  `Papers.arxiv_2102_04786.hyperplaneSubmodule`,
  `Papers.arxiv_2102_04786.pPrimeSaturation`,
  `Papers.arxiv_2102_04786.evalHyperplaneSubmodule`: paper definitions of $(N : M)$,
  $\mathfrak{p}$-prime submodules, $C_{\mathfrak{a}, \mathbf{u}}$, $K(N, \mathfrak{p})$, and
  evaluation hyperplanes over $k[x_1, \ldots, x_d]$.
- `Papers.arxiv_2102_04786.pPrimeSubmoduleOrderIsoSubspace`,
  `Papers.arxiv_2102_04786.pPrimeSaturation_eq_sInf`,
  `Papers.arxiv_2102_04786.isLeast_pPrimeSaturation`,
  `Papers.arxiv_2102_04786.thm1_part2_counterexample`: order isomorphism between
  $\mathfrak{p}$-prime submodules of $R^n$ and proper linear subspaces of $k^n$ where
  $k = \mathrm{Frac}(R/\mathfrak{p})$, characterization of $K(N, \mathfrak{p})$, and
  counterexample to the unguarded least-element formulation.
- `Papers.arxiv_2102_04786.maximal_pPrimeSubmodule_iff_eq_hyperplane`,
  `Papers.arxiv_2102_04786.isPPrime_eq_sInf_maximal_pPrime`: hyperplane classification of
  maximal $\mathfrak{p}$-prime submodules and intersection representation.
- `Papers.arxiv_2102_04786.maximal_submodule_iff_eq_hyperplane`,
  `Papers.arxiv_2102_04786.isPrime_eq_sInf_maximal_of_isJacobsonRing`: hyperplane
  classification of maximal submodules of $R^n$ and Jacobson-ring prime intersection theorem.
- `Papers.arxiv_2102_04786.maximal_mvPolynomial_submodule_iff_eq_evalHyperplane`,
  `Papers.arxiv_2102_04786.isPrime_mvPolynomial_eq_sInf_maximal`,
  `Papers.arxiv_2102_04786.maximal_quotient_mvPolynomial_submodule_iff`,
  `Papers.arxiv_2102_04786.isPrime_quotient_mvPolynomial_eq_sInf_maximal`: Nullstellensatz
  characterization of maximal submodules and prime intersections over $k[x_1, \ldots, x_d]$ and
  $k[x_1, \ldots, x_d]/J$.

## Source correspondence

- `main.tex` (`arXiv:2102.04786v1`):
  - Section 2 (``):
    - Definition of $(N : M)$, $\mathfrak{p}$-prime submodule, and properness:
      `colonIdeal`, `IsPPrime`, `IsPPrime.ne_top`.
    - Proposition 1 (``):
      `pPrimeSubmoduleOrderIsoSubspace`, `pPrimeSaturation`, `pPrimeSaturation_eq_sInf`,
      `isLeast_pPrimeSaturation`, `thm1_part2_counterexample`.
    - Definition of $C_{\mathfrak{a}, \mathbf{u}}$: `hyperplaneSubmodule`.
    - Corollary 1 (``):
      `maximal_pPrimeSubmodule_iff_eq_hyperplane`, `isPPrime_eq_sInf_maximal_pPrime`.
    - Proposition 2 (``):
      `maximal_submodule_iff_eq_hyperplane`, `isPrime_eq_sInf_maximal_of_isJacobsonRing`.
    - Corollary 2 (``) and quotient remark:
      `evalHyperplaneSubmodule`, `maximal_mvPolynomial_submodule_iff_eq_evalHyperplane`,
      `isPrime_mvPolynomial_eq_sInf_maximal`, `maximal_quotient_mvPolynomial_submodule_iff`,
      `isPrime_quotient_mvPolynomial_eq_sInf_maximal`.

## Formalization Notes

- Proposition 1(2) (``, `main.tex:181-183`) states unconditionally that for every
  submodule $N$ of $R^n$, $K(N, \mathfrak{p})$ is the smallest $\mathfrak{p}$-prime submodule
  containing $N$. When $K(N, \mathfrak{p}) = R^n$ (equivalently, no $\mathfrak{p}$-prime
  submodule contains $N$), $K(N, \mathfrak{p})$ is not $\mathfrak{p}$-prime and no least
  $\mathfrak{p}$-prime submodule above $N$ exists (`thm1_part2_counterexample`). The unconditional
  identity is the intersection formula `pPrimeSaturation_eq_sInf`, and `isLeast_pPrimeSaturation`
  adds the sharp properness hypothesis `pPrimeSaturation N p hp ≠ ⊤`.
-/

@[expose] public section

namespace Papers.arxiv_2102_04786

section Definitions

/-- The module colon ideal $(N : M) = \{r \in R \mid r M \subseteq N\}$. -/
abbrev colonIdeal {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (N : Submodule R M) : Ideal R :=
  N.colon Set.univ

/-- A submodule $P$ of an $R$-module $M$ over a commutative semiring $R$ is $\mathfrak{p}$-prime
if $P$ is prime and $(P : M) = \mathfrak{p}$. -/
def IsPPrime {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (P : Submodule R M) (p : Ideal R) : Prop :=
  P.IsPrime ∧ colonIdeal P = p

/-- Definitional unfolding of `IsPPrime`. -/
theorem isPPrime_def {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (P : Submodule R M) (p : Ideal R) :
    IsPPrime P p = (P.IsPrime ∧ colonIdeal P = p) :=
  rfl

@[simp, grind =]
theorem isPPrime_iff {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {P : Submodule R M} {p : Ideal R} :
    IsPPrime P p ↔ P.IsPrime ∧ colonIdeal P = p :=
  Iff.rfl

/-- If $\mathfrak{p}$ is a proper prime ideal of $R$, every $\mathfrak{p}$-prime submodule of $M$
is a proper submodule of $M$. -/
theorem IsPPrime.ne_top {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {P : Submodule R M} {p : Ideal R} (hP : IsPPrime P p) : P ≠ ⊤ :=
  hP.1.ne_top

/-- For a left ideal $\mathfrak{a} \le R$ and $\mathbf{u} \in R^n$, the hyperplane submodule
$C_{\mathfrak{a}, \mathbf{u}} = \{r \in R^n \mid \sum_{i=1}^n r_i u_i \in \mathfrak{a}\}$. -/
abbrev hyperplaneSubmodule {R : Type*} [Semiring R] {n : ℕ}
    (a : Ideal R) (u : Fin n → R) : Submodule R (Fin n → R) :=
  Submodule.rowHyperplane a u

/-- For a prime ideal $\mathfrak{p}$ of a commutative ring $R$ and a submodule $N \le R^n$, the
saturation
$K(N, \mathfrak{p}) = \{r \in R^n \mid \exists c \in R \setminus \mathfrak{p},\;
c r \in N + \mathfrak{p}^n\}$. -/
noncomputable abbrev pPrimeSaturation {R : Type*} [CommRing R] {n : ℕ}
    (N : Submodule R (Fin n → R)) (p : Ideal R) (hp : p.IsPrime) : Submodule R (Fin n → R) :=
  Submodule.primeSaturation N p hp

/-- For $R = k[x_1, \ldots, x_d]$, $a \in k^d$, and $v \in k^n$, the evaluation hyperplane
submodule $\{(f_1, \ldots, f_n) \in R^n \mid \sum_{i=1}^n f_i(a) v_i = 0\}$. -/
abbrev evalHyperplaneSubmodule {k : Type*} [CommSemiring k] {d n : ℕ}
    (a : Fin d → k) (v : Fin n → k) :
    Submodule (MvPolynomial (Fin d) k) (Fin n → MvPolynomial (Fin d) k) :=
  MvPolynomial.rowEvaluationSubmodule a v

end Definitions

section Section2Results

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **Proposition 1(1)** (``): for a proper prime ideal $\mathfrak{p}$ of a
commutative ring $R$ and $k = \mathrm{Frac}(R/\mathfrak{p})$, there is a natural order
isomorphism between $\mathfrak{p}$-prime submodules of $R^n$ and proper linear subspaces of
$k^n$. -/
noncomputable def pPrimeSubmoduleOrderIsoSubspace (p : Ideal R) [hp : p.IsPrime] (n : ℕ) :
    {P : Submodule R (Fin n → R) // IsPPrime P p} ≃o
      {W : Submodule (FractionRing (R ⧸ p)) (Fin n → FractionRing (R ⧸ p)) // W ≠ ⊤} :=
  Submodule.primeSubmoduleOrderIsoSubspace p (Fin n)

/-- **Proposition 1(2), infimum form** (``): for every submodule $N$ of $R^n$ and
prime ideal $\mathfrak{p}$, $K(N, \mathfrak{p})$ equals the intersection of all
$\mathfrak{p}$-prime submodules of $R^n$ containing $N$. -/
theorem pPrimeSaturation_eq_sInf (N : Submodule R (Fin n → R)) (p : Ideal R) (hp : p.IsPrime) :
    pPrimeSaturation N p hp =
      sInf {P : Submodule R (Fin n → R) | IsPPrime P p ∧ N ≤ P} := by
  simpa [pPrimeSaturation, IsPPrime, colonIdeal, and_assoc] using
    Submodule.primeSaturation_eq_sInf N p hp

/-- **Proposition 1(2), least-element form** (``): whenever at least one
$\mathfrak{p}$-prime submodule of $R^n$ contains $N$ (equivalently $K(N, \mathfrak{p}) \neq \top$),
$K(N, \mathfrak{p})$ is the smallest $\mathfrak{p}$-prime submodule containing $N$. -/
theorem isLeast_pPrimeSaturation (N : Submodule R (Fin n → R)) (p : Ideal R) (hp : p.IsPrime)
    (hne : pPrimeSaturation N p hp ≠ ⊤) :
    IsLeast {P : Submodule R (Fin n → R) | IsPPrime P p ∧ N ≤ P}
      (pPrimeSaturation N p hp) := by
  simpa [pPrimeSaturation, IsPPrime, colonIdeal, and_assoc] using
    Submodule.isLeast_primeSaturation N p hp hne

/-- **Counterexample to the unguarded least-element claim in Proposition 1(2)** (``):
over $R = \mathbb{Z}$, $n = 2$, and $\mathfrak{p} = (2)$, the proper submodule
$N = \mathrm{span}_{\mathbb{Z}}\{(3, 0), (0, 3)\}$ satisfies $K(N, \mathfrak{p}) = \top$, so
$K(N, \mathfrak{p})$ is not $\mathfrak{p}$-prime and no least $\mathfrak{p}$-prime submodule
containing $N$ exists. -/
theorem thm1_part2_counterexample :
    let p : Ideal ℤ := Ideal.span {(2 : ℤ)}
    let N : Submodule ℤ (Fin 2 → ℤ) := Submodule.span ℤ {![3, 0], ![0, 3]}
    ∃ hp : p.IsPrime, N ≠ ⊤ ∧
      pPrimeSaturation N p hp = ⊤ ∧
      ¬ IsPPrime (pPrimeSaturation N p hp) p ∧
      ¬ ∃ L : Submodule ℤ (Fin 2 → ℤ),
        IsLeast {P : Submodule ℤ (Fin 2 → ℤ) | IsPPrime P p ∧ N ≤ P} L := by
  intro p N
  obtain ⟨hp, hN_ne, hsat_top⟩ := Submodule.exists_primeSaturation_eq_top_int
  refine ⟨hp, hN_ne, hsat_top, ?_, ?_⟩
  · intro hP
    exact hP.ne_top hsat_top
  · rintro ⟨L, hL, -⟩
    have hle : pPrimeSaturation N p hp ≤ L := by
      rw [pPrimeSaturation_eq_sInf]
      exact sInf_le hL
    change pPrimeSaturation N p hp = ⊤ at hsat_top
    rw [hsat_top] at hle
    exact hL.1.ne_top (top_unique hle)

/-- **Corollary 1(1)** (``): for a proper prime ideal $\mathfrak{p}$ of $R$, a
submodule of $R^n$ is a maximal $\mathfrak{p}$-prime submodule if and only if it is of the form
$C_{\mathfrak{p}, \mathbf{u}}$ for some $\mathbf{u} \in R^n \setminus \mathfrak{p}^n$. -/
theorem maximal_pPrimeSubmodule_iff_eq_hyperplane {p : Ideal R} (hp : p.IsPrime)
    {P : Submodule R (Fin n → R)} :
    Maximal (fun Q : Submodule R (Fin n → R) ↦ IsPPrime Q p) P ↔
      ∃ u : Fin n → R,
        u ∉ Submodule.pi Set.univ (fun _ : Fin n ↦ p) ∧ P = hyperplaneSubmodule p u := by
  simpa [IsPPrime, colonIdeal, hyperplaneSubmodule] using
    Submodule.maximal_isPrime_colon_univ_iff_eq_rowHyperplane (ι := Fin n) hp (P := P)

/-- **Corollary 1(2)** (``): every $\mathfrak{p}$-prime submodule of $R^n$ is equal to
the intersection of all maximal $\mathfrak{p}$-prime submodules containing it. -/
theorem isPPrime_eq_sInf_maximal_pPrime {p : Ideal R} (hp : p.IsPrime)
    {P : Submodule R (Fin n → R)} (hP : IsPPrime P p) :
    P = sInf {M : Submodule R (Fin n → R) |
      Maximal (fun Q : Submodule R (Fin n → R) ↦ IsPPrime Q p) M ∧ P ≤ M} := by
  simpa [IsPPrime, colonIdeal] using
    Submodule.eq_sInf_maximal_isPrime_colon_univ hp hP.1 hP.2

/-- **Proposition 2(1)** (``): a submodule of $R^n$ is maximal if and only if it is
of the form $C_{\mathfrak{m}, \mathbf{v}}$ where $\mathfrak{m}$ is a maximal ideal of $R$ and
$\mathbf{v} \in R^n \setminus \mathfrak{m}^n$. -/
theorem maximal_submodule_iff_eq_hyperplane {M : Submodule R (Fin n → R)} :
    IsCoatom M ↔
      ∃ (m : Ideal R) (v : Fin n → R),
        m.IsMaximal ∧
          v ∉ Submodule.pi Set.univ (fun _ : Fin n ↦ m) ∧ M = hyperplaneSubmodule m v :=
  Submodule.isCoatom_iff_exists_rowHyperplane

/-- **Proposition 2(2)** (``): if $R$ is a Jacobson ring, then every prime submodule
of $R^n$ is equal to the intersection of all maximal submodules of $R^n$ that contain it. -/
theorem isPrime_eq_sInf_maximal_of_isJacobsonRing [IsJacobsonRing R]
    {P : Submodule R (Fin n → R)} (hP : P.IsPrime) :
    P = sInf {M : Submodule R (Fin n → R) | IsCoatom M ∧ P ≤ M} :=
  hP.eq_sInf_isCoatom_of_isJacobsonRing

/-- **Corollary 2(1)** (``): for $R = k[x_1, \ldots, x_d]$ where $k$ is an
algebraically closed field, a submodule of $R^n$ is maximal if and only if it equals
$\{(f_1, \ldots, f_n) \in R^n \mid \sum_{i=1}^n f_i(a) v_i = 0\}$ for some $a \in k^d$ and
$v \in k^n \setminus \{0\}$. -/
theorem maximal_mvPolynomial_submodule_iff_eq_evalHyperplane
    {k : Type*} [Field k] [IsAlgClosed k] {d n : ℕ}
    {M : Submodule (MvPolynomial (Fin d) k) (Fin n → MvPolynomial (Fin d) k)} :
    IsCoatom M ↔
      ∃ (a : Fin d → k) (v : Fin n → k), v ≠ 0 ∧ M = evalHyperplaneSubmodule a v :=
  Submodule.isCoatom_mvPolynomial_iff_exists_rowEvaluationSubmodule

/-- **Corollary 2(2)** (``): for $R = k[x_1, \ldots, x_d]$ over any field $k$, every
prime submodule of $R^n$ is equal to the intersection of all maximal submodules containing it. -/
theorem isPrime_mvPolynomial_eq_sInf_maximal {k : Type*} [Field k] {d n : ℕ}
    {P : Submodule (MvPolynomial (Fin d) k) (Fin n → MvPolynomial (Fin d) k)} (hP : P.IsPrime) :
    P = sInf {M : Submodule (MvPolynomial (Fin d) k) (Fin n → MvPolynomial (Fin d) k) |
      IsCoatom M ∧ P ≤ M} :=
  hP.eq_sInf_isCoatom_mvPolynomial

/-- **Quotient extension of Corollary 2(1)** (`` remark): for a finitely generated
algebra $R = k[x_1, \ldots, x_d]/J$ over an algebraically closed field $k$, maximal submodules
of $R^n$ are precisely the evaluation hyperplanes at points $a \in V(J)$ with $v \neq 0$. -/
theorem maximal_quotient_mvPolynomial_submodule_iff
    {k : Type*} [Field k] [IsAlgClosed k] {d n : ℕ}
    (J : Ideal (MvPolynomial (Fin d) k))
    {M : Submodule (MvPolynomial (Fin d) k ⧸ J) (Fin n → MvPolynomial (Fin d) k ⧸ J)} :
    IsCoatom M ↔
      ∃ (a : Fin d → k) (ha : a ∈ MvPolynomial.zeroLocus k J) (v : Fin n → k),
        v ≠ 0 ∧ M = MvPolynomial.quotientRowEvaluationSubmodule ha v :=
  MvPolynomial.isCoatom_quotient_iff J

/-- **Quotient extension of Corollary 2(2)** (`` remark): for a finitely generated
algebra $R = k[x_1, \ldots, x_d]/J$ over any field $k$, every prime submodule of $R^n$ equals the
intersection of all maximal submodules containing it. -/
theorem isPrime_quotient_mvPolynomial_eq_sInf_maximal
    {k : Type*} [Field k] {d n : ℕ} (J : Ideal (MvPolynomial (Fin d) k))
    {P : Submodule (MvPolynomial (Fin d) k ⧸ J)
      (Fin n → MvPolynomial (Fin d) k ⧸ J)}
    (hP : P.IsPrime) :
    P = sInf {M : Submodule (MvPolynomial (Fin d) k ⧸ J)
      (Fin n → MvPolynomial (Fin d) k ⧸ J) | IsCoatom M ∧ P ≤ M} :=
  hP.eq_sInf_isCoatom_of_isJacobsonRing

end Section2Results

end Papers.arxiv_2102_04786
