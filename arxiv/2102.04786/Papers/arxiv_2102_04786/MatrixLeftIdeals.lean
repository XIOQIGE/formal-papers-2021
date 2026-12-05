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

public import Papers.arxiv_2102_04786.SemiprimeSubmodules
public import Mathlib.LinearAlgebra.Matrix.Ideal

/-!
# Left Prime and Semiprime Ideals of $M_n(R)$ and Matrix Polynomial Nullstellensatz

Formalizes Section 4 of Jaka Cimprič, *Prime and semiprime submodules of $R^n$ and a related
Nullstellensatz for $M_n(R)$* (`arXiv:2102.04786v1`, published in *Journal of Algebra and Its
Applications*, DOI `10.1142/s0219498822502176`).

## Main declarations

- `Papers.arxiv_2102_04786.singleRowMatrix`,
  `Papers.arxiv_2102_04786.leftIdealToRowSubmodule`,
  `Papers.arxiv_2102_04786.rowSubmoduleToLeftIdeal`,
  `Papers.arxiv_2102_04786.leftIdealOrderIsoRowSubmodule`: order-preserving correspondence
  $(\Phi, \Psi)$ between left ideals of $M_n(R)$ and left submodules of $R^n$ over any
  associative unital ring $R$.
- `Papers.arxiv_2102_04786.matrixHyperplaneLeftIdeal`,
  `Papers.arxiv_2102_04786.rowSubmoduleToLeftIdeal_rowHyperplane`,
  `Papers.arxiv_2102_04786.isCoatom_matrixLeftIdeal_iff`: left ideals
  $D_{\mathfrak{a}, \mathbf{u}} = \{X \in M_n(R) \mid X \mathbf{u} \in \mathfrak{a}^n\}$ and
  classification of maximal left ideals of $M_n(R)$.
- `Papers.arxiv_2102_04786.IsNoncommPrimeSubmodule`,
  `Papers.arxiv_2102_04786.IsNoncommFreeSemiprimeSubmodule`,
  `Papers.arxiv_2102_04786.IsPrimeLeftIdeal`,
  `Papers.arxiv_2102_04786.IsSemiprimeLeftIdeal`: prime and semiprime submodules and left
  ideals over associative rings, together with commutative equivalence bridges.
- `Papers.arxiv_2102_04786.isNoncommPrimeSubmodule_leftIdealToRowSubmodule_iff`,
  `Papers.arxiv_2102_04786.isPrimeLeftIdeal_rowSubmoduleToLeftIdeal_iff`,
  `Papers.arxiv_2102_04786.isNoncommFreeSemiprimeSubmodule_leftIdealToRowSubmodule_iff`,
  `Papers.arxiv_2102_04786.isSemiprimeLeftIdeal_rowSubmoduleToLeftIdeal_iff`:
  correspondence of prime and semiprime submodules of $R^n$ with prime and semiprime left ideals
  of $M_n(R)$.
- `Papers.arxiv_2102_04786.leftIdealToRowSubmodule_isPPrime_tfae`,
  `Papers.arxiv_2102_04786.rem5_counterexample`,
  `Papers.arxiv_2102_04786.rem5_fin_zero_counterexample`,
  `Papers.arxiv_2102_04786.maximal_pPrime_leftIdeal_iff`: colon-ideal and maximal
  $\mathfrak{p}$-prime characterizations in $M_n(R)$ over commutative rings, plus counterexamples
  showing that the first equivalence requires primality of $I$ (and $n \ge 1$ for the second).
- `Papers.arxiv_2102_04786.isSemiprimeLeftIdeal_eq_sInf_isPrimeLeftIdeal`,
  `Papers.arxiv_2102_04786.isPrimeLeftIdeal_eq_sInf_isCoatom_of_isJacobsonRing`: intersection
  theorems for semiprime and prime left ideals of $M_n(R)$.
- `Papers.arxiv_2102_04786.mem_leastSemiprimeLeftIdeal_mvPolynomial_iff`: one-sided
  Nullstellensatz for $M_n(k[x_1, \ldots, x_d])$ over an algebraically closed field $k$.

## Source correspondence

- `main.tex` (`arXiv:2102.04786v1`):
  - Section 4 (``):
    - Submodule / left-ideal bijection $(\Phi, \Psi)$: `singleRowMatrix`,
      `leftIdealToRowSubmodule`, `rowSubmoduleToLeftIdeal`,
      `rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule`,
      `leftIdealToRowSubmodule_rowSubmoduleToLeftIdeal`, `leftIdealOrderIsoRowSubmodule`.
    - Remark 1 (``): `matrixHyperplaneLeftIdeal`,
      `mem_matrixHyperplaneLeftIdeal_iff_mulVec`, `rowSubmoduleToLeftIdeal_rowHyperplane`.
    - Remark 2 (``): `isCoatom_matrixLeftIdeal_iff`.
    - Prime and semiprime definitions over associative rings: `IsNoncommPrimeSubmodule`,
      `IsNoncommFreeSemiprimeSubmodule`, `IsPrimeLeftIdeal`, `IsSemiprimeLeftIdeal`.
    - Proposition 3 (``): `isNoncommPrimeSubmodule_leftIdealToRowSubmodule_iff`,
      `isPrimeLeftIdeal_rowSubmoduleToLeftIdeal_iff`,
      `isNoncommFreeSemiprimeSubmodule_leftIdealToRowSubmodule_iff`,
      `isSemiprimeLeftIdeal_rowSubmoduleToLeftIdeal_iff`.
    - Remark 3 (``): `leftIdealToRowSubmodule_isPPrime_tfae`,
      `rem5_counterexample`, `rem5_fin_zero_counterexample`, `maximal_pPrime_leftIdeal_iff`.
    - Theorem 3 (``): `isSemiprimeLeftIdeal_eq_sInf_isPrimeLeftIdeal`,
      `isPrimeLeftIdeal_eq_sInf_isCoatom_of_isJacobsonRing`.
    - Theorem 4 (``): `mem_leastSemiprimeLeftIdeal_mvPolynomial_iff`.

## Formalization Notes

- Remark 3(1) (``, `main.tex:556-560`) omits the hypothesis that $I$ is a *prime*
  left ideal of $M_n(R)$. Without primality of $I$, the colon-ideal equations
  $\{x \in R \mid x M_n(R) \subseteq I\} = \mathfrak{p}$ and
  $\{X \in M_n(R) \mid X M_n(R) \subseteq I\} = M_n(\mathfrak{p})$ can hold even when $\Phi(I)$
  is not prime (`rem5_counterexample`, with $R = \mathbb{Z}$, $n = 2$, $\mathfrak{p} = (0)$, and
  $I = \Psi(2\mathbb{Z} \times \{0\})$). In addition, when $n = 0$, the second equivalence also
  fails for $I = M_0(R)$ (`rem5_fin_zero_counterexample`). Both equivalences hold under the
  repaired hypothesis `IsPrimeLeftIdeal I` (`leftIdealToRowSubmodule_isPPrime_tfae`).
-/

@[expose] public section

namespace Papers.arxiv_2102_04786

open scoped Matrix

section RowLeftIdealCorrespondence

/-- The $n \times n$ matrix having row $i$ equal to $m \in R^n$ and all other rows zero. -/
def singleRowMatrix {R : Type*} [Zero R] {n : ℕ} (i : Fin n) (m : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r c ↦ if r = i then m c else 0

@[simp, grind =]
theorem singleRowMatrix_apply {R : Type*} [Zero R] {n : ℕ} (i : Fin n) (m : Fin n → R)
    (r c : Fin n) :
    singleRowMatrix i m r c = if r = i then m c else 0 :=
  rfl

@[simp, grind =]
theorem singleRowMatrix_row_self {R : Type*} [Zero R] {n : ℕ} (i : Fin n) (m : Fin n → R) :
    singleRowMatrix i m i = m := by
  ext c
  simp

theorem singleRowMatrix_row_of_ne {R : Type*} [Zero R] {n : ℕ} (i : Fin n) (m : Fin n → R)
    {r : Fin n} (hr : r ≠ i) :
    singleRowMatrix i m r = 0 := by
  ext c
  simp [hr]

@[simp]
theorem singleRowMatrix_zero {R : Type*} [Zero R] {n : ℕ} (i : Fin n) :
    singleRowMatrix i (0 : Fin n → R) = 0 := by
  ext r c
  simp

theorem singleRowMatrix_add {R : Type*} [AddZeroClass R] {n : ℕ} (i : Fin n)
    (m₁ m₂ : Fin n → R) :
    singleRowMatrix i (m₁ + m₂) = singleRowMatrix i m₁ + singleRowMatrix i m₂ := by
  ext r c
  by_cases hr : r = i <;> simp [hr]

theorem singleRowMatrix_sum {R : Type*} [AddCommMonoid R] {n : ℕ} {ι : Type*}
    (s : Finset ι) (i : Fin n) (f : ι → Fin n → R) :
    singleRowMatrix i (∑ j ∈ s, f j) = ∑ j ∈ s, singleRowMatrix i (f j) := by
  ext a b
  by_cases ha : a = i <;> simp [Matrix.sum_apply, singleRowMatrix_apply, ha]

theorem singleRowMatrix_smul {R : Type*} [Ring R] {n : ℕ} (i : Fin n) (r : R) (m : Fin n → R) :
    (r • (1 : Matrix (Fin n) (Fin n) R)) * singleRowMatrix i m = singleRowMatrix i (r • m) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    singleRowMatrix_apply, Pi.smul_apply]
  by_cases ha : a = i <;> simp [ha]

theorem single_mul_eq_singleRowMatrix {R : Type*} [Ring R] {n : ℕ} (k i : Fin n)
    (X : Matrix (Fin n) (Fin n) R) :
    Matrix.single k i (1 : R) * X = singleRowMatrix k (X i) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul,
    singleRowMatrix_apply]
  by_cases ha : a = k
  · subst ha
    simp
  · simp [ha, Ne.symm ha]

theorem sum_singleRowMatrix_eq {R : Type*} [AddCommMonoid R] {n : ℕ}
    (X : Matrix (Fin n) (Fin n) R) :
    ∑ i : Fin n, singleRowMatrix i (X i) = X := by
  ext a b
  simp [Matrix.sum_apply, singleRowMatrix_apply]

/-- The map $\Phi(I)$ sending a left ideal $I$ of $M_n(R)$ to the left $R$-submodule of $R^n$
consisting of all row vectors whose single-row lifts lie in $I$. -/
def leftIdealToRowSubmodule {R : Type*} [Ring R] {n : ℕ}
    (I : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)) :
    Submodule R (Fin n → R) where
  carrier := {m : Fin n → R | ∀ i : Fin n, singleRowMatrix i m ∈ I}
  zero_mem' i := by
    rw [singleRowMatrix_zero]
    exact I.zero_mem
  add_mem' {m₁ m₂} hm₁ hm₂ i := by
    rw [singleRowMatrix_add]
    exact I.add_mem (hm₁ i) (hm₂ i)
  smul_mem' r {m} hm i := by
    rw [← singleRowMatrix_smul]
    exact I.smul_mem (r • (1 : Matrix (Fin n) (Fin n) R)) (hm i)

@[simp, grind =]
theorem mem_leftIdealToRowSubmodule {R : Type*} [Ring R] {n : ℕ}
    {I : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)} {m : Fin n → R} :
    m ∈ leftIdealToRowSubmodule I ↔ ∀ i : Fin n, singleRowMatrix i m ∈ I :=
  Iff.rfl

/-- For nonempty index `Fin (n + 1)`, $\Phi(I)$ is characterized by the first-row lift
`singleRowMatrix 0 m ∈ I`, matching the explicit definition in Section 4 (``). -/
theorem mem_leftIdealToRowSubmodule_iff_firstRow {R : Type*} [Ring R] {n : ℕ}
    {I : Submodule (Matrix (Fin (n + 1)) (Fin (n + 1)) R)
      (Matrix (Fin (n + 1)) (Fin (n + 1)) R)}
    {m : Fin (n + 1) → R} :
    m ∈ leftIdealToRowSubmodule I ↔ singleRowMatrix 0 m ∈ I := by
  refine ⟨fun hm ↦ hm 0, fun h0 i ↦ ?_⟩
  have hmul : Matrix.single i (0 : Fin (n + 1)) (1 : R) * singleRowMatrix 0 m =
      singleRowMatrix i m := by
    rw [single_mul_eq_singleRowMatrix, singleRowMatrix_row_self]
  rw [← hmul]
  exact I.smul_mem _ h0

/-- The map $\Psi(N)$ sending a left submodule $N \le R^n$ to the left ideal of $M_n(R)$
consisting of all matrices whose rows belong to $N$. -/
def rowSubmoduleToLeftIdeal {R : Type*} [Ring R] {n : ℕ} (N : Submodule R (Fin n → R)) :
    Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R) where
  carrier := {X : Matrix (Fin n) (Fin n) R | ∀ i : Fin n, X i ∈ N}
  zero_mem' _ := N.zero_mem
  add_mem' {X Y} hX hY i := N.add_mem (hX i) (hY i)
  smul_mem' A {X} hX i := by
    have hrow : (A • X) i = ∑ k : Fin n, A i k • X k := by
      ext j
      simp [smul_eq_mul, Matrix.mul_apply]
    rw [hrow]
    exact N.sum_mem fun k _ ↦ N.smul_mem (A i k) (hX k)

@[simp, grind =]
theorem mem_rowSubmoduleToLeftIdeal {R : Type*} [Ring R] {n : ℕ}
    {N : Submodule R (Fin n → R)} {X : Matrix (Fin n) (Fin n) R} :
    X ∈ rowSubmoduleToLeftIdeal N ↔ ∀ i : Fin n, X i ∈ N :=
  Iff.rfl

/-- Identity $\Psi(\Phi(I)) = I$ for every left ideal $I$ of $M_n(R)$. -/
@[simp]
theorem rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule {R : Type*} [Ring R] {n : ℕ}
    (I : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)) :
    rowSubmoduleToLeftIdeal (leftIdealToRowSubmodule I) = I := by
  ext X
  rw [mem_rowSubmoduleToLeftIdeal]
  constructor
  · intro hX
    rw [← sum_singleRowMatrix_eq X]
    exact I.sum_mem fun i _ ↦ hX i i
  · intro hXI i k
    rw [← single_mul_eq_singleRowMatrix k i X]
    exact I.smul_mem (Matrix.single k i (1 : R)) hXI

/-- Identity $\Phi(\Psi(N)) = N$ for every left submodule $N$ of $R^n$. -/
@[simp]
theorem leftIdealToRowSubmodule_rowSubmoduleToLeftIdeal {R : Type*} [Ring R] {n : ℕ}
    (N : Submodule R (Fin n → R)) :
    leftIdealToRowSubmodule (rowSubmoduleToLeftIdeal N) = N := by
  ext m
  rw [mem_leftIdealToRowSubmodule]
  simp only [mem_rowSubmoduleToLeftIdeal]
  refine ⟨fun hm ↦ ?_, fun hm i r ↦ ?_⟩
  · by_cases hn : Nonempty (Fin n)
    · obtain ⟨i₀⟩ := hn
      simpa using hm i₀ i₀
    · have hm0 : m = 0 := funext fun i ↦ False.elim (hn ⟨i⟩)
      rw [hm0]
      exact N.zero_mem
  · by_cases hr : r = i
    · subst hr; simpa using hm
    · rw [singleRowMatrix_row_of_ne i m hr]; exact N.zero_mem

/-- Canonical order isomorphism $(\Phi, \Psi)$ between left ideals of $M_n(R)$ and left
submodules of $R^n$ over any associative unital ring $R$. -/
def leftIdealOrderIsoRowSubmodule (R : Type*) [Ring R] (n : ℕ) :
    Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R) ≃o
      Submodule R (Fin n → R) where
  toFun := leftIdealToRowSubmodule
  invFun := rowSubmoduleToLeftIdeal
  left_inv := rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule
  right_inv := leftIdealToRowSubmodule_rowSubmoduleToLeftIdeal
  map_rel_iff' {I J} := by
    change leftIdealToRowSubmodule I ≤ leftIdealToRowSubmodule J ↔ I ≤ J
    refine ⟨fun h X hXI ↦ ?_, fun h m hm i ↦ h (hm i)⟩
    rw [← rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule I] at hXI
    rw [← rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule J]
    exact fun i ↦ h (hXI i)

private theorem rowSubmoduleToLeftIdeal_mono {R : Type*} [Ring R] {n : ℕ}
    {N₁ N₂ : Submodule R (Fin n → R)} (h : N₁ ≤ N₂) :
    rowSubmoduleToLeftIdeal N₁ ≤ rowSubmoduleToLeftIdeal N₂ :=
  fun _ hX i ↦ h (hX i)

private theorem rowSubmoduleToLeftIdeal_isCoatom {R : Type*} [Ring R] {n : ℕ}
    {N : Submodule R (Fin n → R)} (h : IsCoatom N) :
    IsCoatom (rowSubmoduleToLeftIdeal N) :=
  ((leftIdealOrderIsoRowSubmodule R n).symm.isCoatom_iff N).mpr h

end RowLeftIdealCorrespondence

section Remarks1And2

/-- For a left ideal $\mathfrak{a} \le R$ and $\mathbf{u} \in R^n$, the left ideal
$D_{\mathfrak{a}, \mathbf{u}} = \{X \in M_n(R) \mid X \mathbf{u} \in \mathfrak{a}^n\}$. -/
def matrixHyperplaneLeftIdeal {R : Type*} [Ring R] {n : ℕ} (a : Ideal R) (u : Fin n → R) :
    Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R) :=
  rowSubmoduleToLeftIdeal (Submodule.rowHyperplane a u)

@[simp, grind =]
theorem mem_matrixHyperplaneLeftIdeal {R : Type*} [Ring R] {n : ℕ}
    {a : Ideal R} {u : Fin n → R} {X : Matrix (Fin n) (Fin n) R} :
    X ∈ matrixHyperplaneLeftIdeal a u ↔ ∀ i : Fin n, ∑ j : Fin n, X i j * u j ∈ a :=
  Iff.rfl

/-- Characterization of $D_{\mathfrak{a}, \mathbf{u}}$ in terms of matrix-vector multiplication:
$X \in D_{\mathfrak{a}, \mathbf{u}}$ if and only if $X \mathbf{u} \in \mathfrak{a}^n$. -/
theorem mem_matrixHyperplaneLeftIdeal_iff_mulVec {R : Type*} [Ring R] {n : ℕ}
    {a : Ideal R} {u : Fin n → R} {X : Matrix (Fin n) (Fin n) R} :
    X ∈ matrixHyperplaneLeftIdeal a u ↔
      X *ᵥ u ∈ Submodule.pi Set.univ (fun _ : Fin n ↦ a) := by
  simp only [mem_matrixHyperplaneLeftIdeal, Submodule.mem_pi, Set.mem_univ, forall_const,
    Matrix.mulVec, dotProduct]

/-- **Remark 1** (``): $C_{\mathfrak{a}, \mathbf{u}}$ corresponds under $\Psi$ to
$D_{\mathfrak{a}, \mathbf{u}} = \{X \in M_n(R) \mid X \mathbf{u} \in \mathfrak{a}^n\}$. -/
theorem rowSubmoduleToLeftIdeal_rowHyperplane {R : Type*} [Ring R] {n : ℕ}
    (a : Ideal R) (u : Fin n → R) :
    rowSubmoduleToLeftIdeal (Submodule.rowHyperplane a u) = matrixHyperplaneLeftIdeal a u :=
  rfl

/-- **Remark 2** (``): over any associative unital ring $R$, every maximal left
ideal of $M_n(R)$ is of the form $D_{\mathfrak{m}, \mathbf{u}}$ where $\mathfrak{m}$ is a
maximal left ideal of $R$ and $\mathbf{u} \in R^n \setminus \mathfrak{m}^n$. -/
theorem isCoatom_matrixLeftIdeal_iff {R : Type*} [Ring R] {n : ℕ}
    {I : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)} :
    IsCoatom I ↔
      ∃ (m : Ideal R) (u : Fin n → R),
        m.IsMaximal ∧
          u ∉ Submodule.pi Set.univ (fun _ : Fin n ↦ m) ∧ I = matrixHyperplaneLeftIdeal m u := by
  have hiff : IsCoatom I ↔ IsCoatom (leftIdealToRowSubmodule I) :=
    ((leftIdealOrderIsoRowSubmodule R n).isCoatom_iff I).symm
  rw [hiff, Submodule.isCoatom_iff_exists_rowHyperplane]
  constructor
  · rintro ⟨m, u, hm, hu, hEq⟩
    refine ⟨m, u, hm, hu, ?_⟩
    have hPsi := congr_arg rowSubmoduleToLeftIdeal hEq
    simpa [matrixHyperplaneLeftIdeal] using hPsi
  · rintro ⟨m, u, hm, hu, rfl⟩
    refine ⟨m, u, hm, hu, ?_⟩
    simp [matrixHyperplaneLeftIdeal]

end Remarks1And2

section NoncommutativePrimeAndProposition3

/-- A left submodule $N$ of a left $R$-module $M$ over an associative ring $R$ is *prime*
(in the noncommutative sense of Section 4) if $N \neq \top$ and for every $r \in R$ and
$\mathbf{m} \in M$, $r R \mathbf{m} \subseteq N \implies \mathbf{m} \in N \vee r M \subseteq N$. -/
def IsNoncommPrimeSubmodule {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) : Prop :=
  N ≠ ⊤ ∧ ∀ (r : R) (m : M), (∀ s : R, r • (s • m) ∈ N) → m ∈ N ∨ ∀ x : M, r • x ∈ N

/-- Definitional unfolding of `IsNoncommPrimeSubmodule`. -/
theorem isNoncommPrimeSubmodule_def {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (N : Submodule R M) :
    IsNoncommPrimeSubmodule N =
      (N ≠ ⊤ ∧ ∀ (r : R) (m : M), (∀ s : R, r • (s • m) ∈ N) → m ∈ N ∨ ∀ x : M, r • x ∈ N) :=
  rfl

@[simp, grind =]
theorem isNoncommPrimeSubmodule_iff {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {N : Submodule R M} :
    IsNoncommPrimeSubmodule N ↔
      N ≠ ⊤ ∧ ∀ (r : R) (m : M), (∀ s : R, r • (s • m) ∈ N) → m ∈ N ∨ ∀ x : M, r • x ∈ N :=
  Iff.rfl

/-- A left submodule $N$ of $R^n$ over an associative ring $R$ is *semiprime* (in the
noncommutative sense of Section 4) if for every $\mathbf{m} = (m_1, \ldots, m_n) \in R^n$
such that $m_i R \mathbf{m} \subseteq N$ for all $i$, we have $\mathbf{m} \in N$. -/
def IsNoncommFreeSemiprimeSubmodule {R : Type*} [Ring R] {n : ℕ}
    (N : Submodule R (Fin n → R)) : Prop :=
  ∀ m : Fin n → R, (∀ (i : Fin n) (s : R), m i • (s • m) ∈ N) → m ∈ N

/-- Definitional unfolding of `IsNoncommFreeSemiprimeSubmodule`. -/
theorem isNoncommFreeSemiprimeSubmodule_def {R : Type*} [Ring R] {n : ℕ}
    (N : Submodule R (Fin n → R)) :
    IsNoncommFreeSemiprimeSubmodule N =
      (∀ m : Fin n → R, (∀ (i : Fin n) (s : R), m i • (s • m) ∈ N) → m ∈ N) :=
  rfl

@[simp, grind =]
theorem isNoncommFreeSemiprimeSubmodule_iff {R : Type*} [Ring R] {n : ℕ}
    {N : Submodule R (Fin n → R)} :
    IsNoncommFreeSemiprimeSubmodule N ↔
      ∀ m : Fin n → R, (∀ (i : Fin n) (s : R), m i • (s • m) ∈ N) → m ∈ N :=
  Iff.rfl

/-- A left ideal $I$ of a ring $S$ is *prime* if $I \neq \top$ and for all $x, y \in S$,
$x S y \subseteq I \implies x S \subseteq I \vee y \in I$. -/
def IsPrimeLeftIdeal {S : Type*} [Ring S] (I : Submodule S S) : Prop :=
  I ≠ ⊤ ∧ ∀ x y : S, (∀ z : S, x * (z * y) ∈ I) → (∀ z : S, x * z ∈ I) ∨ y ∈ I

/-- Definitional unfolding of `IsPrimeLeftIdeal`. -/
theorem isPrimeLeftIdeal_def {S : Type*} [Ring S] (I : Submodule S S) :
    IsPrimeLeftIdeal I =
      (I ≠ ⊤ ∧ ∀ x y : S, (∀ z : S, x * (z * y) ∈ I) → (∀ z : S, x * z ∈ I) ∨ y ∈ I) :=
  rfl

@[simp, grind =]
theorem isPrimeLeftIdeal_iff {S : Type*} [Ring S] {I : Submodule S S} :
    IsPrimeLeftIdeal I ↔
      I ≠ ⊤ ∧ ∀ x y : S, (∀ z : S, x * (z * y) ∈ I) → (∀ z : S, x * z ∈ I) ∨ y ∈ I :=
  Iff.rfl

/-- A left ideal $I$ of a ring $S$ is *semiprime* if for every $x \in S$,
$x S x \subseteq I \implies x \in I$. -/
def IsSemiprimeLeftIdeal {S : Type*} [Ring S] (I : Submodule S S) : Prop :=
  ∀ x : S, (∀ z : S, x * (z * x) ∈ I) → x ∈ I

/-- Definitional unfolding of `IsSemiprimeLeftIdeal`. -/
theorem isSemiprimeLeftIdeal_def {S : Type*} [Ring S] (I : Submodule S S) :
    IsSemiprimeLeftIdeal I = (∀ x : S, (∀ z : S, x * (z * x) ∈ I) → x ∈ I) :=
  rfl

@[simp, grind =]
theorem isSemiprimeLeftIdeal_iff {S : Type*} [Ring S] {I : Submodule S S} :
    IsSemiprimeLeftIdeal I ↔ ∀ x : S, (∀ z : S, x * (z * x) ∈ I) → x ∈ I :=
  Iff.rfl

/-- Over a commutative ring $R$, `IsNoncommPrimeSubmodule` coincides with `Submodule.IsPrime`. -/
theorem isNoncommPrimeSubmodule_iff_isPrime {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {N : Submodule R M} :
    IsNoncommPrimeSubmodule N ↔ N.IsPrime := by
  refine ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun {r m} hrm ↦ ?_⟩, fun h ↦ ⟨h.ne_top, fun r m hrm ↦ ?_⟩⟩
  · have hall : ∀ s : R, r • (s • m) ∈ N := fun s ↦ by
      rw [smul_comm]
      exact N.smul_mem s hrm
    rcases h r m hall with hm | hr
    · exact Or.inl hm
    · exact Or.inr (Submodule.mem_colon_univ_iff.mpr hr)
  · have h1 : r • m ∈ N := by simpa using hrm 1
    rcases h.mem_or_mem h1 with hm | hr
    · exact Or.inl hm
    · exact Or.inr (Submodule.mem_colon_univ_iff.mp hr)

/-- Over a commutative ring $R$, `IsNoncommFreeSemiprimeSubmodule` coincides with
`IsFreeSemiprime`. -/
theorem isNoncommFreeSemiprimeSubmodule_iff_isFreeSemiprime {R : Type*} [CommRing R] {n : ℕ}
    {N : Submodule R (Fin n → R)} :
    IsNoncommFreeSemiprimeSubmodule N ↔ IsFreeSemiprime N := by
  refine ⟨fun h m hm ↦ h m fun i s ↦ ?_, fun h m hm ↦ h m fun i ↦ ?_⟩
  · rw [smul_comm]
    exact N.smul_mem s (hm i)
  · simpa using hm i 1

/-- **Proposition 3(1), $\Psi$-direction** (``): for any associative unital ring $R$,
if $N$ is a prime submodule of $R^n$, then $\Psi(N)$ is a prime left ideal of $M_n(R)$. -/
theorem IsNoncommPrimeSubmodule.isPrimeLeftIdeal_rowSubmoduleToLeftIdeal {R : Type*} [Ring R]
    {n : ℕ} {N : Submodule R (Fin n → R)} (hN : IsNoncommPrimeSubmodule N) :
    IsPrimeLeftIdeal (rowSubmoduleToLeftIdeal N) := by
  refine ⟨?_, fun X Y hXY ↦ ?_⟩
  · intro htop
    apply hN.1
    rw [← leftIdealToRowSubmodule_rowSubmoduleToLeftIdeal N, htop]
    ext m
    simp
  · by_cases hY : Y ∈ rowSubmoduleToLeftIdeal N
    · exact Or.inr hY
    · left
      rw [mem_rowSubmoduleToLeftIdeal, not_forall] at hY
      obtain ⟨j, hj⟩ := hY
      intro Z k
      have hrowZ : (X * Z) k = ∑ i : Fin n, X k i • Z i := by
        ext c
        simp [Matrix.mul_apply]
      rw [hrowZ]
      refine N.sum_mem fun i _ ↦ ?_
      have hall : ∀ s : R, X k i • (s • Y j) ∈ N := fun s ↦ by
        have hmem := hXY (Matrix.single i j s) k
        have hrow : (X * (Matrix.single i j s * Y)) k = X k i • (s • Y j) := by
          ext c
          simp only [Matrix.mul_apply, Matrix.single_apply, ite_mul, zero_mul,
            Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_single i]
          · simp
          · intro b _ hb
            simp [Ne.symm hb]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        rwa [hrow] at hmem
      exact (hN.2 (X k i) (Y j) hall).resolve_left hj (Z i)

/-- **Proposition 3(1), $\Phi$-direction** (``): for any associative unital ring $R$,
if $I$ is a prime left ideal of $M_n(R)$, then $\Phi(I)$ is a prime submodule of $R^n$. -/
theorem IsPrimeLeftIdeal.isNoncommPrimeSubmodule_leftIdealToRowSubmodule {R : Type*} [Ring R]
    {n : ℕ} {I : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)}
    (hI : IsPrimeLeftIdeal I) :
    IsNoncommPrimeSubmodule (leftIdealToRowSubmodule I) := by
  refine ⟨?_, fun x m hxm ↦ ?_⟩
  · intro htop
    apply hI.1
    rw [← rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule I, htop]
    ext X
    simp
  · by_cases hm : m ∈ leftIdealToRowSubmodule I
    · exact Or.inl hm
    · right
      rw [mem_leftIdealToRowSubmodule, not_forall] at hm
      obtain ⟨i₀, hi₀⟩ := hm
      have hleft : ∀ Z : Matrix (Fin n) (Fin n) R,
          (x • (1 : Matrix (Fin n) (Fin n) R)) * Z ∈ I := by
        refine (hI.2 (x • (1 : Matrix (Fin n) (Fin n) R)) (singleRowMatrix i₀ m)
          fun Z ↦ ?_).resolve_right hi₀
        have heq :
            (x • (1 : Matrix (Fin n) (Fin n) R)) * (Z * singleRowMatrix i₀ m) =
              ∑ k : Fin n, singleRowMatrix k ((x * Z k i₀) • m) := by
          ext r c
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            singleRowMatrix_apply, Matrix.sum_apply, Pi.smul_apply]
          rw [Finset.sum_eq_single r]
          · simp [mul_assoc]
          · intro k _ hk
            simp [Ne.symm hk]
          · intro hr
            exact absurd (Finset.mem_univ r) hr
        rw [heq]
        refine I.sum_mem fun k _ ↦ ?_
        have hstep : (x * Z k i₀) • m = x • (Z k i₀ • m) := mul_smul x (Z k i₀) m
        rw [hstep]
        exact hxm (Z k i₀) k
      intro v i
      have hmul : (x • (1 : Matrix (Fin n) (Fin n) R)) * singleRowMatrix i v =
          singleRowMatrix i (x • v) := singleRowMatrix_smul i x v
      rw [← hmul]
      exact hleft (singleRowMatrix i v)

/-- **Proposition 3(1) equivalence** (``): prime left ideals of $M_n(R)$ correspond
to prime submodules of $R^n$. -/
theorem isNoncommPrimeSubmodule_leftIdealToRowSubmodule_iff {R : Type*} [Ring R] {n : ℕ}
    {I : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)} :
    IsNoncommPrimeSubmodule (leftIdealToRowSubmodule I) ↔ IsPrimeLeftIdeal I :=
  ⟨fun h ↦ by
    simpa using h.isPrimeLeftIdeal_rowSubmoduleToLeftIdeal,
   fun h ↦ h.isNoncommPrimeSubmodule_leftIdealToRowSubmodule⟩

/-- **Proposition 3(1) equivalence, $\Psi$-form** (``): a submodule $N \le R^n$ is
prime if and only if $\Psi(N)$ is a prime left ideal of $M_n(R)$. -/
theorem isPrimeLeftIdeal_rowSubmoduleToLeftIdeal_iff {R : Type*} [Ring R] {n : ℕ}
    {N : Submodule R (Fin n → R)} :
    IsPrimeLeftIdeal (rowSubmoduleToLeftIdeal N) ↔ IsNoncommPrimeSubmodule N :=
  ⟨fun h ↦ by
    simpa using h.isNoncommPrimeSubmodule_leftIdealToRowSubmodule,
   fun h ↦ h.isPrimeLeftIdeal_rowSubmoduleToLeftIdeal⟩

/-- **Proposition 3(2), $\Psi$-direction** (``): for any associative unital ring $R$,
if $N$ is a semiprime submodule of $R^n$, then $\Psi(N)$ is a semiprime left ideal of $M_n(R)$. -/
theorem IsNoncommFreeSemiprimeSubmodule.isSemiprimeLeftIdeal_rowSubmoduleToLeftIdeal
    {R : Type*} [Ring R] {n : ℕ} {N : Submodule R (Fin n → R)}
    (hN : IsNoncommFreeSemiprimeSubmodule N) :
    IsSemiprimeLeftIdeal (rowSubmoduleToLeftIdeal N) := by
  intro X hX j
  refine hN (X j) fun i s ↦ ?_
  have hmem := hX (Matrix.single i j s) j
  have hrow : (X * (Matrix.single i j s * X)) j = X j i • (s • X j) := by
    ext c
    simp only [Matrix.mul_apply, Matrix.single_apply, ite_mul, zero_mul,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rwa [hrow] at hmem

/-- **Proposition 3(2), $\Phi$-direction** (``): for any associative unital ring $R$,
if $I$ is a semiprime left ideal of $M_n(R)$, then $\Phi(I)$ is a semiprime submodule of $R^n$. -/
theorem IsSemiprimeLeftIdeal.isNoncommFreeSemiprimeSubmodule_leftIdealToRowSubmodule
    {R : Type*} [Ring R] {n : ℕ}
    {I : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)}
    (hI : IsSemiprimeLeftIdeal I) :
    IsNoncommFreeSemiprimeSubmodule (leftIdealToRowSubmodule I) := by
  intro m hm r
  refine hI (singleRowMatrix r m) fun Z ↦ ?_
  have heq :
      singleRowMatrix r m * (Z * singleRowMatrix r m) =
        ∑ i : Fin n, singleRowMatrix r (m i • (Z i r • m)) := by
    ext a c
    simp only [Matrix.mul_apply, singleRowMatrix_apply, Matrix.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases ha : a = r
    · rw [ha]
      simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hk
        simp [hk]
      · intro h
        exact absurd (Finset.mem_univ r) h
    · simp [ha]
  rw [heq]
  exact I.sum_mem fun i _ ↦ hm i (Z i r) r

/-- **Proposition 3(2) equivalence** (``): semiprime left ideals of $M_n(R)$
correspond to semiprime submodules of $R^n$. -/
theorem isNoncommFreeSemiprimeSubmodule_leftIdealToRowSubmodule_iff {R : Type*} [Ring R] {n : ℕ}
    {I : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)} :
    IsNoncommFreeSemiprimeSubmodule (leftIdealToRowSubmodule I) ↔ IsSemiprimeLeftIdeal I :=
  ⟨fun h ↦ by
    simpa using h.isSemiprimeLeftIdeal_rowSubmoduleToLeftIdeal,
   fun h ↦ h.isNoncommFreeSemiprimeSubmodule_leftIdealToRowSubmodule⟩

/-- **Proposition 3(2) equivalence, $\Psi$-form** (``): a submodule $N \le R^n$ is
semiprime if and only if $\Psi(N)$ is a semiprime left ideal of $M_n(R)$. -/
theorem isSemiprimeLeftIdeal_rowSubmoduleToLeftIdeal_iff {R : Type*} [Ring R] {n : ℕ}
    {N : Submodule R (Fin n → R)} :
    IsSemiprimeLeftIdeal (rowSubmoduleToLeftIdeal N) ↔ IsNoncommFreeSemiprimeSubmodule N :=
  ⟨fun h ↦ by
    simpa using h.isNoncommFreeSemiprimeSubmodule_leftIdealToRowSubmodule,
   fun h ↦ h.isSemiprimeLeftIdeal_rowSubmoduleToLeftIdeal⟩

end NoncommutativePrimeAndProposition3

section Remark3AndMainMatrixTheorems

/-- **Remark 3(1)** (``): for a commutative ring $R$, a prime ideal $\mathfrak{p}$
of $R$, and a prime left ideal $I$ of $M_n(R)$, $\Phi(I)$ is $\mathfrak{p}$-prime if and only if
$\{x \in R \mid x M_n(R) \subseteq I\} = \mathfrak{p}$, if and only if
$\{X \in M_n(R) \mid X M_n(R) \subseteq I\} = M_n(\mathfrak{p})$. -/
theorem leftIdealToRowSubmodule_isPPrime_tfae {R : Type*} [CommRing R] {n : ℕ}
    {I : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)}
    (hI : IsPrimeLeftIdeal I) (p : Ideal R) :
    List.TFAE [
      IsPPrime (leftIdealToRowSubmodule I) p,
      {x : R | ∀ A : Matrix (Fin n) (Fin n) R, x • A ∈ I} = (p : Set R),
      {X : Matrix (Fin n) (Fin n) R | ∀ A : Matrix (Fin n) (Fin n) R, X * A ∈ I} =
        (p.matrix (Fin n) : Set (Matrix (Fin n) (Fin n) R))
    ] := by
  have hPhi_prime : (leftIdealToRowSubmodule I).IsPrime :=
    isNoncommPrimeSubmodule_iff_isPrime.mp
      (isNoncommPrimeSubmodule_leftIdealToRowSubmodule_iff.mpr hI)
  have hcol_iff : ∀ x : R,
      (∀ A : Matrix (Fin n) (Fin n) R, x • A ∈ I) ↔ x ∈ colonIdeal (leftIdealToRowSubmodule I) := by
    intro x
    rw [Submodule.mem_colon_univ_iff]
    constructor
    · intro hx m i
      rw [← singleRowMatrix_smul]
      have hsmul : (x • (1 : Matrix (Fin n) (Fin n) R)) * singleRowMatrix i m =
          x • singleRowMatrix i m := by
        ext a b
        simp [Matrix.mul_apply, Matrix.one_apply, ite_mul]
      rw [hsmul]
      exact hx (singleRowMatrix i m)
    · intro hx A
      rw [← sum_singleRowMatrix_eq A, Finset.smul_sum]
      refine I.sum_mem fun i _ ↦ ?_
      have hsmul : x • singleRowMatrix i (A i) =
          (x • (1 : Matrix (Fin n) (Fin n) R)) * singleRowMatrix i (A i) := by
        ext a b
        simp [Matrix.mul_apply, Matrix.one_apply, ite_mul]
      rw [hsmul, singleRowMatrix_smul]
      exact hx (A i) i
  have hmat_iff : ∀ X : Matrix (Fin n) (Fin n) R,
      (∀ A : Matrix (Fin n) (Fin n) R, X * A ∈ I) ↔
        ∀ i j : Fin n, X i j ∈ colonIdeal (leftIdealToRowSubmodule I) := by
    intro X
    constructor
    · intro hXA i j
      rw [Submodule.mem_colon_univ_iff]
      intro m k
      have hmul : X * singleRowMatrix j m =
          ∑ r : Fin n, singleRowMatrix r (X r j • m) := by
        ext a b
        simp only [Matrix.mul_apply, singleRowMatrix_apply, Matrix.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single j]
        · simp
        · intro c _ hc
          simp [hc]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      have hmem := hXA (singleRowMatrix j m)
      rw [hmul] at hmem
      have hrow := I.smul_mem (Matrix.single k i (1 : R)) hmem
      have hsing :
          Matrix.single k i (1 : R) • ∑ r : Fin n, singleRowMatrix r (X r j • m) =
            singleRowMatrix k (X i j • m) := by
        ext a b
        simp only [smul_eq_mul, Matrix.mul_apply, Matrix.single_apply, ite_mul, one_mul, zero_mul,
          Matrix.sum_apply, singleRowMatrix_apply, Pi.smul_apply]
        by_cases ha : a = k
        · subst ha
          simp
        · simp [ha, Ne.symm ha]
      rwa [hsing] at hrow
    · intro hX A
      rw [← sum_singleRowMatrix_eq (X * A)]
      refine I.sum_mem fun k _ ↦ ?_
      have hrow : (X * A) k = ∑ j : Fin n, X k j • A j := by
        ext b
        simp [Matrix.mul_apply]
      rw [hrow, singleRowMatrix_sum]
      exact I.sum_mem fun j _ ↦ Submodule.mem_colon_univ_iff.mp (hX k j) (A j) k
  tfae_have 1 ↔ 2 := by
    constructor
    · rintro ⟨_, hcol⟩
      ext x
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, hcol_iff, hcol]
    · intro hset
      refine ⟨hPhi_prime, ?_⟩
      ext x
      have hx := Set.ext_iff.mp hset x
      simpa only [Set.mem_ofPred_eq, SetLike.mem_coe, hcol_iff] using hx
  tfae_have 1 ↔ 3 := by
    constructor
    · rintro ⟨_, hcol⟩
      ext X
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Ideal.mem_matrix, hmat_iff, hcol]
    · intro hset
      refine ⟨hPhi_prime, ?_⟩
      ext x
      have hX := Set.ext_iff.mp hset (x • (1 : Matrix (Fin n) (Fin n) R))
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Ideal.mem_matrix, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, hmat_iff] at hX
      constructor
      · intro hx
        have hdiag : ∀ i j : Fin n,
            (if i = j then x else 0) ∈ colonIdeal (leftIdealToRowSubmodule I) := by
          intro i j
          by_cases hij : i = j
          · subst hij; simpa using hx
          · simp [hij, (colonIdeal (leftIdealToRowSubmodule I)).zero_mem]
        have hp_mem := hX.mp hdiag
        by_cases hn : Nonempty (Fin n)
        · obtain ⟨i₀⟩ := hn
          simpa using hp_mem i₀ i₀
        · exfalso
          apply hPhi_prime.ne_top
          rw [Submodule.eq_top_iff']
          intro m
          have hm0 : m = 0 := funext fun i ↦ False.elim (hn ⟨i⟩)
          rw [hm0]
          exact (leftIdealToRowSubmodule I).zero_mem
      · intro hxp
        have hp_mat : ∀ i j : Fin n, (if i = j then x else 0) ∈ p := by
          intro i j
          by_cases hij : i = j
          · subst hij; simpa using hxp
          · simp [hij, p.zero_mem]
        have hcol_mat := hX.mpr hp_mat
        by_cases hn : Nonempty (Fin n)
        · obtain ⟨i₀⟩ := hn
          simpa using hcol_mat i₀ i₀
        · exfalso
          apply hPhi_prime.ne_top
          rw [Submodule.eq_top_iff']
          intro m
          have hm0 : m = 0 := funext fun i ↦ False.elim (hn ⟨i⟩)
          rw [hm0]
          exact (leftIdealToRowSubmodule I).zero_mem
  tfae_finish

/-- **Counterexample to the unguarded Remark 3(1)** (``): without assuming that $I$ is
a prime left ideal of $M_n(R)$, the colon-ideal equalities
$\{x \in R \mid x M_n(R) \subseteq I\} = \mathfrak{p}$ and
$\{X \in M_n(R) \mid X M_n(R) \subseteq I\} = M_n(\mathfrak{p})$ can both hold even when $I$
is proper and $\Phi(I)$ is not prime (take $R = \mathbb{Z}$, $n = 2$, $\mathfrak{p} = (0)$, and
$I = \Psi(2\mathbb{Z} \times \{0\})$). -/
theorem rem5_counterexample :
    let p : Ideal ℤ := ⊥
    let I : Submodule (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ) :=
      rowSubmoduleToLeftIdeal (Submodule.span ℤ {![(2 : ℤ), 0]})
    p.IsPrime ∧ I ≠ ⊤ ∧
      {x : ℤ | ∀ A : Matrix (Fin 2) (Fin 2) ℤ, x • A ∈ I} = (p : Set ℤ) ∧
      {X : Matrix (Fin 2) (Fin 2) ℤ | ∀ A : Matrix (Fin 2) (Fin 2) ℤ, X * A ∈ I} =
        (p.matrix (Fin 2) : Set (Matrix (Fin 2) (Fin 2) ℤ)) ∧
      ¬ IsPPrime (leftIdealToRowSubmodule I) p := by
  intro p I
  refine ⟨⟨fun h ↦ by
      have h1 : (1 : ℤ) ∈ p := h ▸ Submodule.mem_top
      simp [p] at h1,
      fun h ↦ mul_eq_zero.mp h⟩, ?_, ?_, ?_, ?_⟩
  · intro htop
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℤ) ∈ I := htop ▸ Submodule.mem_top
    have hrow : (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 ∈ Submodule.span ℤ {![(2 : ℤ), 0]} := h1 0
    rw [Submodule.mem_span_singleton] at hrow
    obtain ⟨c, hc⟩ := hrow
    have h0 := congr_fun hc 0
    simp at h0
    omega
  · ext x
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · intro hx
      have hrow : (x • (1 : Matrix (Fin 2) (Fin 2) ℤ)) 1 ∈ Submodule.span ℤ {![(2 : ℤ), 0]} :=
        hx 1 1
      rw [Submodule.mem_span_singleton] at hrow
      obtain ⟨c, hc⟩ := hrow
      have h1 := congr_fun hc 1
      change c * 0 = (x • (1 : Matrix (Fin 2) (Fin 2) ℤ)) 1 1 at h1
      exact Ideal.mem_bot.mpr (by simpa using h1.symm)
    · intro hx A
      rw [Ideal.mem_bot] at hx
      subst hx
      simp [I.zero_mem]
  · ext X
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Ideal.mem_matrix]
    constructor
    · intro hXA i j
      have hrow :
          (X * Matrix.single j (1 : Fin 2) (1 : ℤ)) i ∈ Submodule.span ℤ {![(2 : ℤ), 0]} :=
        hXA (Matrix.single j (1 : Fin 2) (1 : ℤ)) i
      rw [Submodule.mem_span_singleton] at hrow
      obtain ⟨c, hc⟩ := hrow
      have h1 := congr_fun hc 1
      change c * 0 = (X * Matrix.single j (1 : Fin 2) (1 : ℤ)) i 1 at h1
      rw [mul_zero, Matrix.mul_apply, Fin.sum_univ_two] at h1
      fin_cases j
      · exact Ideal.mem_bot.mpr (by simpa [Matrix.single_apply] using h1.symm)
      · exact Ideal.mem_bot.mpr (by simpa [Matrix.single_apply] using h1.symm)
    · intro hX A
      have hX0 : X = 0 := by
        ext i j
        exact Ideal.mem_bot.mp (hX i j)
      subst hX0
      simp [I.zero_mem]
  · intro hP
    have hPhi_eq : leftIdealToRowSubmodule I = Submodule.span ℤ {![(2 : ℤ), 0]} :=
      leftIdealToRowSubmodule_rowSubmoduleToLeftIdeal _
    have hmem2 : (2 : ℤ) • ![(1 : ℤ), 0] ∈ leftIdealToRowSubmodule I := by
      rw [hPhi_eq]
      refine Submodule.mem_span_singleton.mpr ⟨1, ?_⟩
      ext i
      fin_cases i <;> simp
    rcases hP.1.mem_or_mem hmem2 with h1 | h2
    · rw [hPhi_eq, Submodule.mem_span_singleton] at h1
      obtain ⟨c, hc⟩ := h1
      have h0 := congr_fun hc 0
      simp at h0
      omega
    · have h02 : (2 : ℤ) • ![(0 : ℤ), 1] ∈ leftIdealToRowSubmodule I :=
        Submodule.mem_colon_univ_iff.mp h2 ![(0 : ℤ), 1]
      rw [hPhi_eq, Submodule.mem_span_singleton] at h02
      obtain ⟨c, hc⟩ := h02
      have h1 := congr_fun hc 1
      simp at h1

/-- **Dimension-zero counterexample to Remark 3(1)** (``): for $n = 0$ and $I = \top$,
without primality of $I$, $\{X \in M_0(\mathbb{Z}) \mid X M_0(\mathbb{Z}) \subseteq I\} =
M_0(\mathfrak{p})$ holds for $\mathfrak{p} = (0)$ while
$\{x \in \mathbb{Z} \mid x M_0(\mathbb{Z}) \subseteq I\} \neq \mathfrak{p}$. -/
theorem rem5_fin_zero_counterexample :
    let p : Ideal ℤ := ⊥
    let I : Submodule (Matrix (Fin 0) (Fin 0) ℤ) (Matrix (Fin 0) (Fin 0) ℤ) := ⊤
    p.IsPrime ∧
      {X : Matrix (Fin 0) (Fin 0) ℤ | ∀ A : Matrix (Fin 0) (Fin 0) ℤ, X * A ∈ I} =
        (p.matrix (Fin 0) : Set (Matrix (Fin 0) (Fin 0) ℤ)) ∧
      {x : ℤ | ∀ A : Matrix (Fin 0) (Fin 0) ℤ, x • A ∈ I} ≠ (p : Set ℤ) := by
  intro p I
  refine ⟨⟨fun h ↦ by
      have h1 : (1 : ℤ) ∈ p := h ▸ Submodule.mem_top
      simp [p] at h1,
      fun h ↦ mul_eq_zero.mp h⟩, ?_, ?_⟩
  · ext X
    simp [I, Ideal.mem_matrix]
  · intro heq
    have h1 : (1 : ℤ) ∈ (p : Set ℤ) := heq ▸ fun _ ↦ Submodule.mem_top
    simp [p] at h1

/-- **Remark 3(2)** (``): a left ideal $I$ of $M_n(R)$ corresponds to a maximal
$\mathfrak{p}$-prime submodule of $R^n$ if and only if $I = D_{\mathfrak{p}, \mathbf{u}}$ for
some $\mathbf{u} \in R^n \setminus \mathfrak{p}^n$. -/
theorem maximal_pPrime_leftIdeal_iff {R : Type*} [CommRing R] {n : ℕ}
    {p : Ideal R} (hp : p.IsPrime)
    {I : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)} :
    Maximal (fun J : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R) ↦
        IsPPrime (leftIdealToRowSubmodule J) p) I ↔
      ∃ u : Fin n → R,
        u ∉ Submodule.pi Set.univ (fun _ : Fin n ↦ p) ∧ I = matrixHyperplaneLeftIdeal p u := by
  have hiff :
      Maximal (fun J : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R) ↦
          IsPPrime (leftIdealToRowSubmodule J) p) I ↔
        Maximal (fun Q : Submodule R (Fin n → R) ↦ IsPPrime Q p) (leftIdealToRowSubmodule I) := by
    refine ⟨fun ⟨hIp, hmax⟩ ↦ ⟨hIp, fun Q hQp hle ↦ ?_⟩,
      fun ⟨hIp, hmax⟩ ↦ ⟨hIp, fun J hJp hle ↦ ?_⟩⟩
    · have hJle : I ≤ rowSubmoduleToLeftIdeal Q := by
        have hmono := rowSubmoduleToLeftIdeal_mono hle
        rwa [rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule I] at hmono
      have hEq := le_antisymm (hmax (by simpa using hQp) hJle) hJle
      have hPhi := congr_arg leftIdealToRowSubmodule hEq
      rw [leftIdealToRowSubmodule_rowSubmoduleToLeftIdeal] at hPhi
      exact hPhi.le
    · have hQle : leftIdealToRowSubmodule I ≤ leftIdealToRowSubmodule J :=
        (leftIdealOrderIsoRowSubmodule R n).monotone hle
      have hEq := le_antisymm (hmax hJp hQle) hQle
      have hPsi := congr_arg rowSubmoduleToLeftIdeal hEq
      rw [rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule,
        rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule] at hPsi
      exact hPsi.le
  rw [hiff, maximal_pPrimeSubmodule_iff_eq_hyperplane hp]
  constructor
  · rintro ⟨u, hu, hEq⟩
    refine ⟨u, hu, ?_⟩
    have hPsi := congr_arg rowSubmoduleToLeftIdeal hEq
    simpa [matrixHyperplaneLeftIdeal] using hPsi
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    simp [matrixHyperplaneLeftIdeal]

/-- **Theorem 3(1)** (``): for a commutative unital ring $R$ and $n \in \mathbb{N}$,
every semiprime left ideal of $M_n(R)$ is equal to the intersection of all prime left ideals
containing it. -/
theorem isSemiprimeLeftIdeal_eq_sInf_isPrimeLeftIdeal {R : Type*} [CommRing R] {n : ℕ}
    {I : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)}
    (hI : IsSemiprimeLeftIdeal I) :
    I = sInf {P : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R) |
      IsPrimeLeftIdeal P ∧ I ≤ P} := by
  have hPhi_sp : IsFreeSemiprime (leftIdealToRowSubmodule I) :=
    (isNoncommFreeSemiprimeSubmodule_iff_isFreeSemiprime).mp
      (isNoncommFreeSemiprimeSubmodule_leftIdealToRowSubmodule_iff.mpr hI)
  have hrad : submoduleRadical (leftIdealToRowSubmodule I) = leftIdealToRowSubmodule I :=
    hPhi_sp.isRadicalSubmodule
  refine le_antisymm (le_sInf fun P hP ↦ hP.2) fun X hX ↦ ?_
  rw [← rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule I, mem_rowSubmoduleToLeftIdeal]
  intro i
  rw [← hrad, submoduleRadical_def, Submodule.mem_sInf]
  rintro Q ⟨hQ_prime, hIQ⟩
  have hPsi_prime : IsPrimeLeftIdeal (rowSubmoduleToLeftIdeal Q) :=
    ((isNoncommPrimeSubmodule_iff_isPrime).mpr hQ_prime).isPrimeLeftIdeal_rowSubmoduleToLeftIdeal
  have hI_le : I ≤ rowSubmoduleToLeftIdeal Q := by
    have hmono := rowSubmoduleToLeftIdeal_mono hIQ
    rwa [rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule I] at hmono
  have hXP : X ∈ rowSubmoduleToLeftIdeal Q :=
    Submodule.mem_sInf.mp hX (rowSubmoduleToLeftIdeal Q) ⟨hPsi_prime, hI_le⟩
  exact hXP i

/-- **Theorem 3(2)** (``): if $R$ is a Jacobson ring, then every prime left ideal of
$M_n(R)$ is equal to the intersection of all maximal left ideals containing it. -/
theorem isPrimeLeftIdeal_eq_sInf_isCoatom_of_isJacobsonRing {R : Type*} [CommRing R]
    [IsJacobsonRing R] {n : ℕ}
    {I : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R)}
    (hI : IsPrimeLeftIdeal I) :
    I = sInf {M : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R) |
      IsCoatom M ∧ I ≤ M} := by
  have hPhi_prime : (leftIdealToRowSubmodule I).IsPrime :=
    isNoncommPrimeSubmodule_iff_isPrime.mp
      (isNoncommPrimeSubmodule_leftIdealToRowSubmodule_iff.mpr hI)
  have hjac := isPrime_eq_sInf_maximal_of_isJacobsonRing hPhi_prime
  refine le_antisymm (le_sInf fun M hM ↦ hM.2) fun X hX ↦ ?_
  rw [← rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule I, mem_rowSubmoduleToLeftIdeal]
  intro i
  rw [hjac, Submodule.mem_sInf]
  rintro N ⟨hN_coatom, hIN⟩
  have hPsi_coatom : IsCoatom (rowSubmoduleToLeftIdeal N) :=
    rowSubmoduleToLeftIdeal_isCoatom hN_coatom
  have hI_le : I ≤ rowSubmoduleToLeftIdeal N := by
    have hmono := rowSubmoduleToLeftIdeal_mono hIN
    rwa [rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule I] at hmono
  have hXM : X ∈ rowSubmoduleToLeftIdeal N :=
    Submodule.mem_sInf.mp hX (rowSubmoduleToLeftIdeal N) ⟨hPsi_coatom, hI_le⟩
  exact hXM i

/-- **Theorem 4 (Nullstellensatz for matrix polynomials)** (``): let
$R = k[x_1, \ldots, x_d]$ where $k$ is an algebraically closed field. For every
$\mathbf{G}_1, \ldots, \mathbf{G}_m, \mathbf{F} \in M_n(R)$, $\mathbf{F}$ belongs to the
smallest semiprime left ideal of $M_n(R)$ that contains $\mathbf{G}_1, \ldots, \mathbf{G}_m$ if
and only if for every $a \in k^d$ and every $\mathbf{v} \in k^n$ such that
$\mathbf{G}_1(a)\mathbf{v} = \ldots = \mathbf{G}_m(a)\mathbf{v} = 0$, we have
$\mathbf{F}(a)\mathbf{v} = 0$. -/
theorem mem_leastSemiprimeLeftIdeal_mvPolynomial_iff {k : Type*} [Field k] [IsAlgClosed k]
    {d n m : ℕ}
    (G : Fin m → Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) k))
    (F : Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) k)) :
    F ∈ sInf {I : Submodule (Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) k))
        (Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) k)) |
        IsSemiprimeLeftIdeal I ∧
          Set.range G ⊆ (I : Set (Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) k)))} ↔
      ∀ (a : Fin d → k) (v : Fin n → k),
        (∀ j : Fin m, (G j).map (MvPolynomial.eval a) *ᵥ v = 0) →
          F.map (MvPolynomial.eval a) *ᵥ v = 0 := by
  by_cases hn : Nonempty (Fin n)
  · obtain ⟨i₀⟩ := hn
    let R := MvPolynomial (Fin d) k
    let I₀ : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R) :=
      Submodule.span (Matrix (Fin n) (Fin n) R) (Set.range G)
    let ΦI₀ : Submodule R (Fin n → R) := leftIdealToRowSubmodule I₀
    let S_rad : Submodule R (Fin n → R) := submoduleRadical ΦI₀
    let J_rad : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R) :=
      rowSubmoduleToLeftIdeal S_rad
    have hleast_sub := isLeast_isFreeSemiprime_submoduleRadical ΦI₀
    have hJ_sp : IsSemiprimeLeftIdeal J_rad :=
      (isNoncommFreeSemiprimeSubmodule_leftIdealToRowSubmodule_iff (I := J_rad)).mp <| by
        rw [leftIdealToRowSubmodule_rowSubmoduleToLeftIdeal]
        exact (isNoncommFreeSemiprimeSubmodule_iff_isFreeSemiprime).mpr hleast_sub.1.1
    have hI₀_le_J : I₀ ≤ J_rad := by
      have hmono := rowSubmoduleToLeftIdeal_mono hleast_sub.1.2
      rwa [rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule I₀] at hmono
    have hsInf_eq :
        sInf {I : Submodule (Matrix (Fin n) (Fin n) R) (Matrix (Fin n) (Fin n) R) |
          IsSemiprimeLeftIdeal I ∧ Set.range G ⊆ (I : Set (Matrix (Fin n) (Fin n) R))} = J_rad := by
      refine le_antisymm (sInf_le ⟨hJ_sp, ?_⟩) (le_sInf fun I ⟨hI_sp, hGI⟩ ↦ ?_)
      · intro X hX
        exact hI₀_le_J (Submodule.subset_span hX)
      · have hI₀_le : I₀ ≤ I := Submodule.span_le.mpr hGI
        have hPhi_le : ΦI₀ ≤ leftIdealToRowSubmodule I :=
          (leftIdealOrderIsoRowSubmodule R n).monotone hI₀_le
        have hPhi_I_sp : IsFreeSemiprime (leftIdealToRowSubmodule I) :=
          isNoncommFreeSemiprimeSubmodule_iff_isFreeSemiprime.mp
            (isNoncommFreeSemiprimeSubmodule_leftIdealToRowSubmodule_iff.mpr hI_sp)
        have hS_le : S_rad ≤ leftIdealToRowSubmodule I :=
          hleast_sub.2 ⟨hPhi_I_sp, hPhi_le⟩
        have hmono := rowSubmoduleToLeftIdeal_mono hS_le
        rwa [rowSubmoduleToLeftIdeal_leftIdealToRowSubmodule I] at hmono
    rw [hsInf_eq]
    change F ∈ rowSubmoduleToLeftIdeal (submoduleRadical ΦI₀) ↔ _
    rw [mem_rowSubmoduleToLeftIdeal]
    have hgen_iff : ∀ (a : Fin d → k) (v : Fin n → k),
        (∀ r ∈ ΦI₀, ∑ i : Fin n, MvPolynomial.eval a (r i) * v i = 0) ↔
          ∀ j : Fin m, (G j).map (MvPolynomial.eval a) *ᵥ v = 0 := by
      intro a v
      constructor
      · intro hPhi a_j
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
        refine hPhi (G a_j i) fun k ↦ ?_
        rw [← single_mul_eq_singleRowMatrix k i (G a_j)]
        exact I₀.smul_mem _ (Submodule.subset_span ⟨a_j, rfl⟩)
      · intro hG r hr
        have hsr : singleRowMatrix i₀ r ∈ I₀ := hr i₀
        rw [Submodule.mem_span_range_iff_exists_fun] at hsr
        obtain ⟨c, hc⟩ := hsr
        have hrow0 : r = ∑ j : Fin m, (c j * G j) i₀ := by
          funext i
          have h0 := congr_fun (congr_fun hc i₀) i
          simpa [Matrix.sum_apply, singleRowMatrix_row_self] using h0.symm
        rw [hrow0]
        simp only [Finset.sum_apply, map_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hmul_row : ∑ i : Fin n, MvPolynomial.eval a ((c j * G j) i₀ i) * v i =
            ∑ k : Fin n, MvPolynomial.eval a (c j i₀ k) *
              ((G j).map (MvPolynomial.eval a) *ᵥ v) k := by
          simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Matrix.mulVec,
            dotProduct, Matrix.map_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hmul_row, hG j]
        simp
    constructor
    · intro hF a v hv
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      have hFi := hF i
      rw [submoduleRadical_def, Submodule.mem_sInf] at hFi
      by_cases hv0 : v = 0
      · simp [hv0]
      have hcoatom : IsCoatom (evalHyperplaneSubmodule a v) :=
        maximal_mvPolynomial_submodule_iff_eq_evalHyperplane.mpr ⟨a, v, hv0, rfl⟩
      have hP_prime : (evalHyperplaneSubmodule a v).IsPrime :=
        Submodule.IsPrime.of_isCoatom hcoatom
      have hPhi_le : ΦI₀ ≤ evalHyperplaneSubmodule a v := by
        intro r hr
        exact MvPolynomial.mem_rowEvaluationSubmodule.mpr ((hgen_iff a v).mpr hv r hr)
      exact MvPolynomial.mem_rowEvaluationSubmodule.mp (hFi _ ⟨hP_prime, hPhi_le⟩)
    · intro hF i
      rw [submoduleRadical_def, Submodule.mem_sInf]
      rintro P ⟨hP_prime, hPhi_le⟩
      rw [isPrime_mvPolynomial_eq_sInf_maximal hP_prime, Submodule.mem_sInf]
      rintro M ⟨hM_coatom, hPM⟩
      obtain ⟨a, v, _, rfl⟩ :=
        maximal_mvPolynomial_submodule_iff_eq_evalHyperplane.mp hM_coatom
      refine MvPolynomial.mem_rowEvaluationSubmodule.mpr ?_
      have hv_zero : ∀ j : Fin m, (G j).map (MvPolynomial.eval a) *ᵥ v = 0 :=
        (hgen_iff a v).mp fun r hr ↦
          MvPolynomial.mem_rowEvaluationSubmodule.mp (hPM (hPhi_le hr))
      have hFi_eval := congr_fun (hF a v hv_zero) i
      simpa [Matrix.mulVec, dotProduct, Matrix.map_apply] using hFi_eval
  · have hF0 : F = 0 := by
      ext i
      exact False.elim (hn ⟨i⟩)
    subst hF0
    refine ⟨fun _ _ v _ ↦ by ext i; exact False.elim (hn ⟨i⟩), fun _ ↦ ?_⟩
    rw [Submodule.mem_sInf]
    rintro I _
    exact I.zero_mem

end Remark3AndMainMatrixTheorems

end Papers.arxiv_2102_04786
