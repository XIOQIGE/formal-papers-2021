module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger, "On
   Invariance Properties of Entries of Matrix Powers", arXiv:2107.13092 (v1),
   https://arxiv.org/abs/2107.13092. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial

import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cayley–Hamilton Recurrences and Polynomial Relations Among Matrix Power Entries

This module formalizes the first section ("Peter Larcombe's Surprising Discovery") of Shalosh B.
Ekhad and Doron Zeilberger, *On Invariance Properties of Entries of Matrix Powers*
(`arXiv:2107.13092v1`), under standard Lean axioms.

For an $n \times n$ matrix $A$ over a commutative ring $R$, the Cayley–Hamilton theorem for
$P_A(x) = \det(A - x I) = \sum_{k=0}^n p_k x^k$ shows that every matrix-power entry sequence
$m \mapsto (A^m)_{ij}$ satisfies the same $n$-th order constant-coefficient linear recurrence.
Consequently, any $n + 1$ entry sequences are linearly dependent over the generic polynomial ring
$\mathbb{Z}[x_{ij}]$, and vanishing at the $n$ initial exponents $m = 1, \dots, n$ (or
$m = 0, \dots, n - 1$) propagates to all exponents. When a subset $S$ consists exclusively of
off-diagonal positions ($i \neq j$), every entry $(A^0)_{ij} = I_{ij} = 0$ vanishes at $m = 0$, so
all off-diagonal entry sequences lie in an $(n - 1)$-dimensional subspace determined by the $n - 1$
exponents $m = 1, \dots, n - 1$. In dimension $n = 2$, this yields an equation-free proof of
Larcombe's anti-diagonal invariance $A_{12} (A^m)_{21} = A_{21} (A^m)_{12}$ (which further extends
to arbitrary commutative semirings), while in dimension $n = 3$ it yields the explicit cubic
polynomial relation among $(A^m)_{12}$, $(A^m)_{13}$, and $(A^m)_{21}$.

## Main declarations

* `Papers.arxiv_2107_13092.secCharPoly`: the secular characteristic polynomial
  $P_A(x) = \det(A - x I)$ (`secCharPoly_eq_sign_mul_charpoly`, `secCharPoly_coeff_zero`,
  `secCharPoly_coeff_top`).
* `Papers.arxiv_2107_13092.aeval_self_secCharPoly`,
  `Papers.arxiv_2107_13092.sum_secCharPoly_coeff_smul_pow`,
  `Papers.arxiv_2107_13092.sum_secCharPoly_coeff_smul_pow_add`,
  `Papers.arxiv_2107_13092.sum_secCharPoly_coeff_mul_pow_apply`,
  `Papers.arxiv_2107_13092.isSolution_ofMonic_charpoly_pow_apply`: Cayley–Hamilton identities
  and entrywise linear recurrence properties of $m \mapsto (A^m)_{ij}$.
* `Papers.arxiv_2107_13092.exists_ne_zero_linear_combination_of_isSolution`,
  `Papers.arxiv_2107_13092.sum_mul_pow_apply_eq_zero_of_lt`,
  `Papers.arxiv_2107_13092.sum_mul_pow_apply_eq_zero_of_Icc_one`: linear dependence of more than
  `E.order` recurrence solutions over nontrivial commutative rings and $n$-term vanishing.
* `Papers.arxiv_2107_13092.exists_mvPolynomial_pow_relation_of_card_eq_succ`,
  `Papers.arxiv_2107_13092.generalEntryRelation`,
  `Papers.arxiv_2107_13092.eval_generalEntryRelation_sum_eq_zero`: universal polynomial entry
  relation for $|S| = n + 1$ matrix positions and specialization to arbitrary commutative rings.
* `Papers.arxiv_2107_13092.sum_Icc_one_secCharPoly_coeff_smul_pow`,
  `Papers.arxiv_2107_13092.offDiagCounterexampleMatrix`,
  `Papers.arxiv_2107_13092.offDiagCounterexample_shifted_diag_sum_ne_zero`,
  `Papers.arxiv_2107_13092.not_exists_order_one_recurrence_offDiagCounterexample`,
  `Papers.arxiv_2107_13092.not_exists_linearRecurrence_order_one_offDiagCounterexample`: the
  unshifted diagonal sum $\sum_{k=1}^n p_k A^k = -\det(A) I$ and $2 \times 2$ counterexample over
  $\mathbb{Q}$.
* `Papers.arxiv_2107_13092.offDiag_pow_apply_eq_sum_Icc_one`,
  `Papers.arxiv_2107_13092.sum_offDiag_mul_pow_apply_eq_zero_of_Icc_one`,
  `Papers.arxiv_2107_13092.exists_mvPolynomial_offDiag_pow_relation`,
  `Papers.arxiv_2107_13092.offDiagEntryRelation`,
  `Papers.arxiv_2107_13092.eval_offDiagEntryRelation_sum_eq_zero`: the $(n - 1)$-dimensional
  off-diagonal subspace expansion and universal polynomial relation for $n$ off-diagonal entries.
* `Papers.arxiv_2107_13092.larcombe_fin_two_antidiagonal_invariance_commRing`,
  `Papers.arxiv_2107_13092.larcombe_fin_two_antidiagonal_invariance`: Larcombe's $2 \times 2$
  anti-diagonal invariance over commutative rings and commutative semirings.
* `Papers.arxiv_2107_13092.threeByThreeCoeff12`,
  `Papers.arxiv_2107_13092.threeByThreeCoeff13`,
  `Papers.arxiv_2107_13092.threeByThreeCoeff21`,
  `Papers.arxiv_2107_13092.three_by_three_offDiag_pow_relation`,
  `Papers.arxiv_2107_13092.threeByThreeWitness_nonvacuous`: the explicit $3 \times 3$ cubic
  off-diagonal theorem and non-degenerate integer matrix witness.

## Source correspondence

* `main.tex` lines 48–54 & 99–100 (`arXiv:2107.13092v1`, Larcombe's $2 \times 2$ identity):
  `larcombe_fin_two_antidiagonal_invariance_commRing`, `larcombe_fin_two_antidiagonal_invariance`.
* `main.tex` lines 56–63 (`arXiv:2107.13092v1`, Eq. (1) for $|S| = n + 1$ entries):
  `exists_mvPolynomial_pow_relation_of_card_eq_succ`, `generalEntryRelation`,
  `generalEntryRelation_exists_ne_zero`, `eval_generalEntryRelation_sum_eq_zero`.
* `main.tex` lines 65–85 (`arXiv:2107.13092v1`, Cayley–Hamilton recurrence for $P_A(x)$):
  `secCharPoly`, `aeval_self_secCharPoly`, `sum_secCharPoly_coeff_smul_pow`,
  `sum_secCharPoly_coeff_smul_pow_add`, `sum_secCharPoly_coeff_mul_pow_apply`,
  `isSolution_ofMonic_charpoly_pow_apply`.
* `main.tex` lines 87–90 (`arXiv:2107.13092v1`, linear dependence and $n$-term vanishing):
  `exists_ne_zero_linear_combination_of_isSolution`, `sum_mul_pow_apply_eq_zero_of_lt`,
  `sum_mul_pow_apply_eq_zero_of_Icc_one`.
* `main.tex` lines 91–99 (`arXiv:2107.13092v1`, $n$-entry non-diagonal improvement):
  `sum_Icc_one_secCharPoly_coeff_smul_pow`, `offDiag_pow_apply_eq_sum_Icc_one`,
  `sum_offDiag_mul_pow_apply_eq_zero_of_Icc_one`, `exists_mvPolynomial_offDiag_pow_relation`,
  `offDiagEntryRelation`, `eval_offDiagEntryRelation_sum_eq_zero`.
* `main.tex` lines 105–114 (`arXiv:2107.13092v1`, explicit $3 \times 3$ theorem):
  `threeByThreeCoeff12`, `threeByThreeCoeff13`, `threeByThreeCoeff21`,
  `three_by_three_offDiag_pow_relation`.

## Formalization Notes

* `main.tex` lines 96–99 (`arXiv:2107.13092v1`): After noting correctly that
  $\sum_{k=1}^n p_k A^k = -\det(A) I$ is diagonal (`sum_Icc_one_secCharPoly_coeff_smul_pow`), the
  text remarks that for $i \neq j$ the sequence $(A^m)_{ij}$ therefore satisfies a fixed
  constant-coefficient linear recurrence of order $n - 1$. Multiplying by $A^m$ instead yields
  $\sum_{k=1}^n p_k A^{m+k} = -\det(A) A^m$ (`sum_Icc_one_secCharPoly_coeff_smul_pow_add`), whose
  $(i, j)$ entry is $-\det(A) (A^m)_{ij}$ rather than $0$ when $m \ge 1$. For
  $A = \bigl(\begin{smallmatrix} 1 & 2 \\ 3 & 4 \end{smallmatrix}\bigr)$ over $\mathbb{Q}$
  (`offDiagCounterexampleMatrix`), this shifted off-diagonal sum at $m = 1$ equals $4 \neq 0$
  (`offDiagCounterexample_shifted_diag_sum_ne_zero`), and $(A^m)_{12}$ for $m \ge 1$ satisfies no
  linear recurrence of order $n - 1 = 1$
  (`not_exists_order_one_recurrence_offDiagCounterexample`,
  `not_exists_linearRecurrence_order_one_offDiagCounterexample`). Because $(A^0)_{ij} = I_{ij} = 0$
  for $i \neq j$, all off-diagonal sequences lie in the $(n - 1)$-dimensional subspace of $n$-th
  order Cayley–Hamilton solutions spanned by $m = 1, \dots, n - 1$
  (`offDiag_pow_apply_eq_sum_Icc_one`, `sum_offDiag_mul_pow_apply_eq_zero_of_Icc_one`), so the
  $n$-entry off-diagonal linear-dependence claim (`exists_mvPolynomial_offDiag_pow_relation`) and
  Larcombe's $2 \times 2$ conclusion hold in full generality.
-/

@[expose] public section

namespace Papers.arxiv_2107_13092

/-! ### Secular characteristic polynomial and Cayley–Hamilton recurrences -/

section SecCharPoly

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The secular characteristic polynomial $P_A(x) = \det(A - x I)$ of an $n \times n$ matrix $A$,
which differs from the monic characteristic polynomial $\det(x I - A)$ (`Matrix.charpoly`) by the
sign $(-1)^n$. -/
noncomputable def secCharPoly (A : Matrix (Fin n) (Fin n) R) : Polynomial R :=
  (A.map Polynomial.C - Matrix.scalar (Fin n) Polynomial.X).det

/-- Explicit determinant formula for `secCharPoly`. -/
theorem secCharPoly_def (A : Matrix (Fin n) (Fin n) R) :
    secCharPoly A = (A.map Polynomial.C - Matrix.scalar (Fin n) Polynomial.X).det :=
  rfl

/-- The secular characteristic polynomial $\det(A - x I)$ equals $(-1)^n \det(x I - A)$. -/
theorem secCharPoly_eq_sign_mul_charpoly (A : Matrix (Fin n) (Fin n) R) :
    secCharPoly A = (-1 : Polynomial R) ^ n * A.charpoly := by
  have hneg : A.map Polynomial.C - Matrix.scalar (Fin n) Polynomial.X = -A.charmatrix := by
    rw [Matrix.charmatrix, RingHom.mapMatrix_apply, neg_sub]
  rw [secCharPoly_def, hneg, Matrix.det_neg, Fintype.card_fin, Matrix.charpoly]

/-- Each degree-$k$ coefficient of `secCharPoly A` is $(-1)^n$ times the corresponding coefficient
of `A.charpoly`. -/
theorem secCharPoly_coeff_eq_sign_mul_charpoly_coeff (A : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (secCharPoly A).coeff k = (-1 : R) ^ n * A.charpoly.coeff k := by
  have hC : (-1 : Polynomial R) ^ n = Polynomial.C ((-1 : R) ^ n) := by simp
  rw [secCharPoly_eq_sign_mul_charpoly, hC, Polynomial.coeff_C_mul]

/-- The constant coefficient $p_0$ of $P_A(x) = \det(A - x I)$ equals $\det(A)$. -/
@[simp, grind =]
theorem secCharPoly_coeff_zero (A : Matrix (Fin n) (Fin n) R) :
    (secCharPoly A).coeff 0 = A.det := by
  rw [secCharPoly_coeff_eq_sign_mul_charpoly_coeff, Matrix.det_eq_sign_charpoly_coeff,
    Fintype.card_fin]

/-- For every commutative ring $R$, the degree of `secCharPoly A` is at most $n$. -/
theorem secCharPoly_natDegree_le (A : Matrix (Fin n) (Fin n) R) :
    (secCharPoly A).natDegree ≤ n := by
  rcases subsingleton_or_nontrivial R with hsub | hnon
  · rw [Subsingleton.elim (secCharPoly A) 0, Polynomial.natDegree_zero]
    exact Nat.zero_le n
  · have hC : (-1 : Polynomial R) ^ n = Polynomial.C ((-1 : R) ^ n) := by simp
    rw [secCharPoly_eq_sign_mul_charpoly, hC]
    exact (Polynomial.natDegree_C_mul_le _ _).trans_eq
      (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])

/-- Over a nontrivial commutative ring, the degree-$n$ coefficient of `secCharPoly A` is
$(-1)^n$. -/
@[simp, grind =]
theorem secCharPoly_coeff_top [Nontrivial R] (A : Matrix (Fin n) (Fin n) R) :
    (secCharPoly A).coeff n = (-1 : R) ^ n := by
  have hmonic : A.charpoly.coeff n = 1 := by
    have hdeg : A.charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    simpa [hdeg] using (Matrix.charpoly_monic A).coeff_natDegree
  rw [secCharPoly_coeff_eq_sign_mul_charpoly_coeff, hmonic, mul_one]

/-- Over a nontrivial commutative ring, `secCharPoly A` has degree $n$. -/
@[simp]
theorem secCharPoly_natDegree [Nontrivial R] (A : Matrix (Fin n) (Fin n) R) :
    (secCharPoly A).natDegree = n := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (secCharPoly_natDegree_le A)
  rw [secCharPoly_coeff_top]
  exact (IsUnit.pow n isUnit_neg_one).ne_zero

/-- For $n > 0$, the degree-$(n - 1)$ coefficient of `secCharPoly A` is
$(-1)^{n - 1} \mathrm{tr}(A)$. -/
theorem secCharPoly_coeff_pred (A : Matrix (Fin n) (Fin n) R) (hn : 0 < n) :
    (secCharPoly A).coeff (n - 1) = (-1 : R) ^ (n - 1) * A.trace := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have htr : A.charpoly.coeff (n - 1) = -A.trace := by
    have h := Matrix.trace_eq_neg_charpoly_coeff A
    rw [Fintype.card_fin] at h
    rw [h, neg_neg]
  have hpow : (-1 : R) ^ n = (-1 : R) ^ (n - 1) * (-1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]
    rw [pow_succ]
  rw [secCharPoly_coeff_eq_sign_mul_charpoly_coeff, htr, hpow]
  ring

/-- The Cayley–Hamilton identity $P_A(A) = 0$ for the secular characteristic polynomial
$P_A(x) = \det(A - x I)$. -/
theorem aeval_self_secCharPoly (A : Matrix (Fin n) (Fin n) R) :
    Polynomial.aeval A (secCharPoly A) = 0 := by
  rw [secCharPoly_eq_sign_mul_charpoly, map_mul, Matrix.aeval_self_charpoly, mul_zero]

/-- Coefficient expansion of Cayley–Hamilton: $\sum_{k=0}^n p_k A^k = 0$, where $p_k$ is the
degree-$k$ coefficient of $P_A(x) = \det(A - x I)$. -/
theorem sum_secCharPoly_coeff_smul_pow (A : Matrix (Fin n) (Fin n) R) :
    ∑ k ∈ Finset.range (n + 1), (secCharPoly A).coeff k • A ^ k = 0 := by
  have hdeg : (secCharPoly A).natDegree < n + 1 :=
    Nat.lt_succ_of_le (secCharPoly_natDegree_le A)
  rw [← Polynomial.aeval_eq_sum_range' hdeg, aeval_self_secCharPoly]

/-- Shifted Cayley–Hamilton identity: $\sum_{k=0}^n p_k A^{m + k} = 0$ for all $m \in \mathbb{N}$.
-/
theorem sum_secCharPoly_coeff_smul_pow_add (A : Matrix (Fin n) (Fin n) R) (m : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (secCharPoly A).coeff k • A ^ (m + k) = 0 := by
  calc
    ∑ k ∈ Finset.range (n + 1), (secCharPoly A).coeff k • A ^ (m + k)
      = ∑ k ∈ Finset.range (n + 1), A ^ m * ((secCharPoly A).coeff k • A ^ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_smul_comm, ← pow_add]
    _ = A ^ m * ∑ k ∈ Finset.range (n + 1), (secCharPoly A).coeff k • A ^ k := by
          rw [Finset.mul_sum]
    _ = 0 := by rw [sum_secCharPoly_coeff_smul_pow, mul_zero]

/-- Entrywise Cayley–Hamilton recurrence: for every matrix entry $(i, j)$ and every exponent
$m \in \mathbb{N}$, $\sum_{k=0}^n p_k (A^{m + k})_{ij} = 0$. -/
theorem sum_secCharPoly_coeff_mul_pow_apply (A : Matrix (Fin n) (Fin n) R) (m : ℕ)
    (i j : Fin n) :
    ∑ k ∈ Finset.range (n + 1), (secCharPoly A).coeff k * (A ^ (m + k)) i j = 0 := by
  have h := congrFun (congrFun (sum_secCharPoly_coeff_smul_pow_add A m) i) j
  simpa [Matrix.sum_apply, smul_eq_mul] using h

/-- Over a nontrivial commutative ring, the monic linear recurrence associated to `A.charpoly` has
order $n$. -/
@[grind =]
theorem order_ofMonic_charpoly [Nontrivial R] (A : Matrix (Fin n) (Fin n) R) :
    (LinearRecurrence.ofMonic A.charpoly).order = n := by
  rw [LinearRecurrence.ofMonic_order, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- Every entry sequence $m \mapsto (A^m)_{ij}$ solves the linear recurrence
`LinearRecurrence.ofMonic A.charpoly` associated to the monic characteristic polynomial of $A$. -/
theorem isSolution_ofMonic_charpoly_pow_apply (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (LinearRecurrence.ofMonic A.charpoly).IsSolution (fun m ↦ (A ^ m) i j) := by
  intro m
  set d := A.charpoly.natDegree
  have hzero : A ^ m * Polynomial.aeval A A.charpoly = 0 := by
    rw [Matrix.aeval_self_charpoly, mul_zero]
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d), Finset.mul_sum] at hzero
  have hentry := congrFun (congrFun hzero i) j
  simp only [Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← pow_add,
    Matrix.zero_apply] at hentry
  rw [Finset.sum_range_succ, (Matrix.charpoly_monic A).coeff_natDegree, one_mul,
    ← Fin.sum_univ_eq_sum_range] at hentry
  change (A ^ (m + d)) i j = ∑ k : Fin d, (-A.charpoly.coeff k) * (A ^ (m + k)) i j
  have hneg :
      ∑ k : Fin d, (-A.charpoly.coeff k) * (A ^ (m + k)) i j =
        -(∑ k : Fin d, A.charpoly.coeff k * (A ^ (m + k)) i j) := by
    simp [neg_mul, Finset.sum_neg_distrib]
  rw [hneg]
  exact eq_neg_of_add_eq_zero_right hentry

/-- Every matrix-power entry sequence $m \mapsto (A^m)_{ij}$ over a commutative ring is C-finite. -/
theorem pow_apply_isCFinite (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    LinearRecurrence.IsCFinite (fun m ↦ (A ^ m) i j) :=
  (isSolution_ofMonic_charpoly_pow_apply A i j).isCFinite

end SecCharPoly

/-! ### Linear dependence of recurrence solutions and initial-condition vanishing -/

section LinearDependence

private lemma exists_ne_zero_solution_of_lt_card {R : Type*} [CommRing R] [Nontrivial R]
    {ι : Type*} (S : Finset ι) {d : ℕ} (hd : d < S.card) (M : Fin d → ι → R) :
    ∃ q : ι → R, (∃ s ∈ S, q s ≠ 0) ∧ ∀ k : Fin d, ∑ s ∈ S, q s * M k s = 0 := by
  classical
  let L : (S → R) →ₗ[R] (Fin d → R) :=
    { toFun := fun c k ↦ ∑ s : S, c s * M k s.1
      map_add' := fun c₁ c₂ ↦ by
        ext k
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        ext k
        simp [mul_assoc, Finset.mul_sum] }
  have hnot_inj : ¬ Function.Injective L := by
    intro hinj
    have hle := card_le_of_injective R L hinj
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    omega
  obtain ⟨c₁, c₂, hL_eq, hc_ne⟩ := Function.not_injective_iff.mp hnot_inj
  let c : S → R := c₁ - c₂
  have hc_nz : c ≠ 0 := sub_ne_zero.mpr hc_ne
  have hLc : L c = 0 := by rw [map_sub, hL_eq, sub_self]
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hc_nz
  let q : ι → R := fun i ↦ if hi : i ∈ S then c ⟨i, hi⟩ else 0
  refine ⟨q, ⟨s₀.1, s₀.2, ?_⟩, fun k ↦ ?_⟩
  · simpa [q, s₀.2] using hs₀
  · rw [← Finset.sum_coe_sort S]
    have hq_eq : (∑ s : S, q s.1 * M k s.1) = L c k := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp [q, s.2]
    rw [hq_eq, hLc, Pi.zero_apply]

private lemma linear_combination_isSolution {R : Type*} [CommSemiring R] {ι : Type*}
    (E : LinearRecurrence R) (S : Finset ι) (q : ι → R) {u : ι → ℕ → R}
    (hu : ∀ s ∈ S, E.IsSolution (u s)) :
    E.IsSolution (fun m ↦ ∑ s ∈ S, q s * u s m) := by
  have hfun : (fun m ↦ ∑ s ∈ S, q s * u s m) = ∑ s ∈ S, q s • u s := by
    ext m
    simp [Finset.sum_apply, smul_eq_mul]
  rw [E.is_sol_iff_mem_solSpace, hfun]
  exact Submodule.sum_mem E.solSpace fun s hs ↦
    Submodule.smul_mem E.solSpace (q s) ((E.is_sol_iff_mem_solSpace (u s)).mp (hu s hs))

/-- Any finite family of solutions to a linear recurrence `E` over a nontrivial commutative ring
whose cardinality strictly exceeds `E.order` is linearly dependent over `R`. -/
theorem exists_ne_zero_linear_combination_of_isSolution {R : Type*} [CommRing R] [Nontrivial R]
    {ι : Type*} (E : LinearRecurrence R) (S : Finset ι) (hS : E.order < S.card)
    {u : ι → ℕ → R} (hu : ∀ s ∈ S, E.IsSolution (u s)) :
    ∃ q : ι → R, (∃ s ∈ S, q s ≠ 0) ∧ ∀ m : ℕ, ∑ s ∈ S, q s * u s m = 0 := by
  obtain ⟨q, hq_ne, hq_init⟩ :=
    exists_ne_zero_solution_of_lt_card S hS (fun k s ↦ u s k.1)
  refine ⟨q, hq_ne, ?_⟩
  let v : ℕ → R := fun m ↦ ∑ s ∈ S, q s * u s m
  have hv_sol : E.IsSolution v := linear_combination_isSolution E S q hu
  have hv_zero : v = 0 := by
    rw [E.eq_iff_eqOn_range_order v 0 hv_sol E.solSpace.zero_mem]
    intro k hk
    exact hq_init ⟨k, Finset.mem_range.mp hk⟩
  intro m
  exact congrFun hv_zero m

private lemma linear_combination_isSolution_eq_zero_of_lt {R : Type*} [CommSemiring R]
    {ι : Type*} (E : LinearRecurrence R) (S : Finset ι) (q : ι → R) {u : ι → ℕ → R}
    (hu : ∀ s ∈ S, E.IsSolution (u s))
    (hinit : ∀ m < E.order, ∑ s ∈ S, q s * u s m = 0) :
    ∀ m : ℕ, ∑ s ∈ S, q s * u s m = 0 := by
  let v : ℕ → R := fun m ↦ ∑ s ∈ S, q s * u s m
  have hv_sol : E.IsSolution v := linear_combination_isSolution E S q hu
  have hv_zero : v = 0 := by
    rw [E.eq_iff_eqOn_range_order v 0 hv_sol E.solSpace.zero_mem]
    intro m hm
    exact hinit m (Finset.mem_range.mp hm)
  intro m
  exact congrFun hv_zero m

private lemma linear_combination_isSolution_eq_zero_of_Icc_one {R : Type*} [CommSemiring R]
    {ι : Type*} (E : LinearRecurrence R) (S : Finset ι) (q : ι → R) {u : ι → ℕ → R}
    (hu : ∀ s ∈ S, E.IsSolution (u s))
    (hinit : ∀ m ∈ Finset.Icc 1 E.order, ∑ s ∈ S, q s * u s m = 0) :
    ∀ m : ℕ, 1 ≤ m → ∑ s ∈ S, q s * u s m = 0 := by
  have hshift : ∀ k : ℕ, ∑ s ∈ S, q s * u s (k + 1) = 0 := by
    refine linear_combination_isSolution_eq_zero_of_lt E S q
      (u := fun s k ↦ u s (k + 1)) (fun s hs ↦ (hu s hs).shift 1) ?_
    intro k hk
    exact hinit (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  intro m hm
  simpa [Nat.sub_add_cancel hm] using hshift (m - 1)

/-- If a linear combination of matrix-power entries $\sum_{s \in S} q_s (A^m)_s$ vanishes for all
$m < n$, then it vanishes for all $m \in \mathbb{N}$. -/
theorem sum_mul_pow_apply_eq_zero_of_lt {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n × Fin n)) (q : Fin n × Fin n → R)
    (hinit : ∀ m < n, ∑ s ∈ S, q s * (A ^ m) s.1 s.2 = 0) :
    ∀ m : ℕ, ∑ s ∈ S, q s * (A ^ m) s.1 s.2 = 0 := by
  intro m
  nontriviality R
  refine linear_combination_isSolution_eq_zero_of_lt
    (LinearRecurrence.ofMonic A.charpoly) S q
    (fun s _ ↦ isSolution_ofMonic_charpoly_pow_apply A s.1 s.2) ?_ m
  simpa [order_ofMonic_charpoly A] using hinit

/-- Initial-condition vanishing principle for matrix powers: if a linear combination
$\sum_{s \in S} q_s (A^m)_s$ of entries of $n \times n$ matrix powers vanishes for
$m \in \{1, \dots, n\}$, then it vanishes for all $m \ge 1$. -/
theorem sum_mul_pow_apply_eq_zero_of_Icc_one {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n × Fin n)) (q : Fin n × Fin n → R)
    (hinit : ∀ m ∈ Finset.Icc 1 n, ∑ s ∈ S, q s * (A ^ m) s.1 s.2 = 0) :
    ∀ m : ℕ, 1 ≤ m → ∑ s ∈ S, q s * (A ^ m) s.1 s.2 = 0 := by
  intro m hm
  nontriviality R
  refine linear_combination_isSolution_eq_zero_of_Icc_one
    (LinearRecurrence.ofMonic A.charpoly) S q
    (fun s _ ↦ isSolution_ofMonic_charpoly_pow_apply A s.1 s.2) ?_ m hm
  simpa [order_ofMonic_charpoly A] using hinit

end LinearDependence

/-! ### Universal polynomial entry relations for $|S| = n + 1$ positions -/

section GeneralEntryRelation

private lemma aeval_sum_mvPolynomial_pow_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (S : Finset (Fin n × Fin n)) (q : Fin n × Fin n → MvPolynomial (Fin n × Fin n) ℤ)
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ)
    (hq : ∑ s ∈ S, q s * ((Matrix.mvPolynomialX (Fin n) (Fin n) ℤ) ^ m) s.1 s.2 = 0) :
    ∑ s ∈ S,
      MvPolynomial.aeval (fun p : Fin n × Fin n ↦ A p.1 p.2) (q s) * (A ^ m) s.1 s.2 = 0 := by
  let φ : MvPolynomial (Fin n × Fin n) ℤ →ₐ[ℤ] R :=
    MvPolynomial.aeval (fun p : Fin n × Fin n ↦ A p.1 p.2)
  have hpow : φ.mapMatrix ((Matrix.mvPolynomialX (Fin n) (Fin n) ℤ) ^ m) = A ^ m := by
    rw [map_pow, Matrix.mvPolynomialX_mapMatrix_aeval ℤ A]
  have hgen := congrArg φ hq
  rw [map_sum, map_zero] at hgen
  rw [← hgen]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hentry : φ ((Matrix.mvPolynomialX (Fin n) (Fin n) ℤ ^ m) s.1 s.2) = (A ^ m) s.1 s.2 :=
    congrFun (congrFun hpow s.1) s.2
  rw [map_mul, hentry]

/-- For every subset $S$ of cardinality $n + 1$ of the $n^2$ entry positions of an $n \times n$
matrix, there exist integer multivariate polynomials $q_s \in \mathbb{Z}[x_{ij}]$, not all zero on
$S$, such that $\sum_{s \in S} q_s (X^m)_s = 0$ for all $m \in \mathbb{N}$, where $X$ is the
generic $n \times n$ matrix of commuting indeterminates. -/
theorem exists_mvPolynomial_pow_relation_of_card_eq_succ {n : ℕ}
    (S : Finset (Fin n × Fin n)) (hS : S.card = n + 1) :
    ∃ q : Fin n × Fin n → MvPolynomial (Fin n × Fin n) ℤ,
      (∃ s ∈ S, q s ≠ 0) ∧
        ∀ m : ℕ, ∑ s ∈ S, q s * ((Matrix.mvPolynomialX (Fin n) (Fin n) ℤ) ^ m) s.1 s.2 = 0 := by
  let X_mat := Matrix.mvPolynomialX (Fin n) (Fin n) ℤ
  let E := LinearRecurrence.ofMonic X_mat.charpoly
  have hord : E.order < S.card := by
    rw [order_ofMonic_charpoly X_mat, hS]
    exact Nat.lt_succ_self n
  exact exists_ne_zero_linear_combination_of_isSolution E S hord
    (fun s _ ↦ isSolution_ofMonic_charpoly_pow_apply X_mat s.1 s.2)

/-- Canonical witness family of integer multivariate polynomials $q_s \in \mathbb{Z}[x_{ij}]$
satisfying $\sum_{s \in S} q_s (X^m)_s = 0$ for a subset $S$ of $n + 1$ matrix positions. -/
noncomputable def generalEntryRelation {n : ℕ} (S : Finset (Fin n × Fin n))
    (hS : S.card = n + 1) : Fin n × Fin n → MvPolynomial (Fin n × Fin n) ℤ :=
  (exists_mvPolynomial_pow_relation_of_card_eq_succ S hS).choose

/-- Defining choice equation for `generalEntryRelation`. -/
theorem generalEntryRelation_def {n : ℕ} (S : Finset (Fin n × Fin n)) (hS : S.card = n + 1) :
    generalEntryRelation S hS =
      (exists_mvPolynomial_pow_relation_of_card_eq_succ S hS).choose :=
  rfl

/-- At least one polynomial in `generalEntryRelation S hS` on $S$ is non-zero. -/
theorem generalEntryRelation_exists_ne_zero {n : ℕ} (S : Finset (Fin n × Fin n))
    (hS : S.card = n + 1) :
    ∃ s ∈ S, generalEntryRelation S hS s ≠ 0 :=
  (exists_mvPolynomial_pow_relation_of_card_eq_succ S hS).choose_spec.1

/-- On the generic matrix `Matrix.mvPolynomialX (Fin n) (Fin n) ℤ`, `generalEntryRelation S hS`
annihilates the $m$-th power entries for all $m \in \mathbb{N}$. -/
theorem generalEntryRelation_sum_mvPolynomialX_eq_zero {n : ℕ} (S : Finset (Fin n × Fin n))
    (hS : S.card = n + 1) (m : ℕ) :
    ∑ s ∈ S,
      generalEntryRelation S hS s *
        ((Matrix.mvPolynomialX (Fin n) (Fin n) ℤ) ^ m) s.1 s.2 = 0 :=
  (exists_mvPolynomial_pow_relation_of_card_eq_succ S hS).choose_spec.2 m

/-- Universal specialization of `generalEntryRelation`: for any $n \times n$ matrix $A$ over any
commutative ring $R$ and any $m \in \mathbb{N}$, evaluating the universal integer polynomials at
the entries of $A$ yields $\sum_{s \in S} q_s(A) (A^m)_s = 0$. -/
theorem eval_generalEntryRelation_sum_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (S : Finset (Fin n × Fin n)) (hS : S.card = n + 1) (A : Matrix (Fin n) (Fin n) R)
    (m : ℕ) :
    ∑ s ∈ S,
      MvPolynomial.aeval (fun p : Fin n × Fin n ↦ A p.1 p.2) (generalEntryRelation S hS s) *
        (A ^ m) s.1 s.2 = 0 :=
  aeval_sum_mvPolynomial_pow_eq_zero S (generalEntryRelation S hS) A m
    (generalEntryRelation_sum_mvPolynomialX_eq_zero S hS m)

end GeneralEntryRelation

/-! ### Diagonal sum, erratum counterexample, and non-diagonal $n$-entry improvement -/

section OffDiagonal

/-- Separating the $k = 0$ term $p_0 I = \det(A) I$ in Cayley–Hamilton gives
$\sum_{k=1}^n p_k A^k = -\det(A) I$. -/
theorem sum_Icc_one_secCharPoly_coeff_smul_pow {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    ∑ k ∈ Finset.Icc 1 n, (secCharPoly A).coeff k • A ^ k =
      Matrix.diagonal (fun _ ↦ -A.det) := by
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  have hch := sum_secCharPoly_coeff_smul_pow A
  rw [hsplit, Finset.sum_insert h0, secCharPoly_coeff_zero, pow_zero] at hch
  have heq : ∑ k ∈ Finset.Icc 1 n, (secCharPoly A).coeff k • A ^ k = -(A.det • 1) :=
    eq_neg_of_add_eq_zero_right hch
  rw [heq]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Multiplying $\sum_{k=1}^n p_k A^k = -\det(A) I$ by $A^m$ yields $-\det(A) A^m$ (which is not
diagonal in general for $m \ge 1$). -/
theorem sum_Icc_one_secCharPoly_coeff_smul_pow_add {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (secCharPoly A).coeff k • A ^ (m + k) = (-A.det) • A ^ m := by
  calc
    ∑ k ∈ Finset.Icc 1 n, (secCharPoly A).coeff k • A ^ (m + k)
      = ∑ k ∈ Finset.Icc 1 n, A ^ m * ((secCharPoly A).coeff k • A ^ k) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_smul_comm, ← pow_add]
    _ = A ^ m * ∑ k ∈ Finset.Icc 1 n, (secCharPoly A).coeff k • A ^ k := by
          rw [Finset.mul_sum]
    _ = A ^ m * Matrix.diagonal (fun _ ↦ -A.det) := by
          rw [sum_Icc_one_secCharPoly_coeff_smul_pow]
    _ = (-A.det) • A ^ m := by
          ext i j
          simp [Matrix.mul_diagonal, mul_comm]

/-- Concrete $2 \times 2$ rational matrix $\bigl(\begin{smallmatrix} 1 & 2 \\ 3 & 4
\end{smallmatrix}\bigr)$ witnessing that individual off-diagonal entry sequences $(A^m)_{ij}$ need
not satisfy a constant-coefficient linear recurrence of order $n - 1$. -/
def offDiagCounterexampleMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 2
    | 1, 0 => 3
    | 1, 1 => 4

@[simp, grind =] theorem offDiagCounterexampleMatrix_00 : offDiagCounterexampleMatrix 0 0 = 1 := rfl
@[simp, grind =] theorem offDiagCounterexampleMatrix_01 : offDiagCounterexampleMatrix 0 1 = 2 := rfl
@[simp, grind =] theorem offDiagCounterexampleMatrix_10 : offDiagCounterexampleMatrix 1 0 = 3 := rfl
@[simp, grind =] theorem offDiagCounterexampleMatrix_11 : offDiagCounterexampleMatrix 1 1 = 4 := rfl

private lemma offDiagCounterexampleMatrix_det : offDiagCounterexampleMatrix.det = -2 := by
  rw [Matrix.det_fin_two]
  norm_num

private lemma offDiagCounterexampleMatrix_pow_one_01 :
    (offDiagCounterexampleMatrix ^ 1) 0 1 = 2 := by simp

private lemma offDiagCounterexampleMatrix_pow_two_01 :
    (offDiagCounterexampleMatrix ^ 2) 0 1 = 10 := by
  rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
  norm_num

private lemma offDiagCounterexampleMatrix_pow_three_01 :
    (offDiagCounterexampleMatrix ^ 3) 0 1 = 54 := by
  have h20 : (offDiagCounterexampleMatrix ^ 2) 0 0 = 7 := by
    rw [sq, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hp3 := congrFun (congrFun (pow_succ offDiagCounterexampleMatrix 2) 0) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two, h20, offDiagCounterexampleMatrix_pow_two_01,
    offDiagCounterexampleMatrix_01, offDiagCounterexampleMatrix_11] at hp3
  norm_num at hp3
  exact hp3

/-- At $m = 1$, the shifted sum $\sum_{k=1}^2 p_k A^{1+k}$ for `offDiagCounterexampleMatrix` has
$(0, 1)$-entry $4 \neq 0$, showing that multiplying $\sum_{k=1}^n p_k A^k$ by $A^m$ does not
preserve vanishing off the diagonal. -/
theorem offDiagCounterexample_shifted_diag_sum_ne_zero :
    (∑ k ∈ Finset.Icc 1 2,
      (secCharPoly offDiagCounterexampleMatrix).coeff k •
        offDiagCounterexampleMatrix ^ (1 + k)) 0 1 ≠ 0 := by
  rw [sum_Icc_one_secCharPoly_coeff_smul_pow_add, Matrix.smul_apply,
    offDiagCounterexampleMatrix_det, pow_one, offDiagCounterexampleMatrix_01]
  norm_num

/-- For $A = \bigl(\begin{smallmatrix} 1 & 2 \\ 3 & 4 \end{smallmatrix}\bigr)$, there are no
not-both-zero constants $c_0, c_1 \in \mathbb{Q}$ satisfying
$c_0 (A^m)_{12} + c_1 (A^{m+1})_{12} = 0$ for all $m \ge 1$. -/
theorem not_exists_order_one_recurrence_offDiagCounterexample :
    ¬ ∃ c₀ c₁ : ℚ,
      (c₀ ≠ 0 ∨ c₁ ≠ 0) ∧
        ∀ m : ℕ, 1 ≤ m →
          c₀ * (offDiagCounterexampleMatrix ^ m) 0 1 +
            c₁ * (offDiagCounterexampleMatrix ^ (m + 1)) 0 1 = 0 := by
  rintro ⟨c₀, c₁, hne, hrec⟩
  have h1 := hrec 1 le_rfl
  have h2 := hrec 2 (by omega)
  rw [offDiagCounterexampleMatrix_pow_one_01, offDiagCounterexampleMatrix_pow_two_01] at h1
  rw [offDiagCounterexampleMatrix_pow_two_01, offDiagCounterexampleMatrix_pow_three_01] at h2
  have hc₀ : c₀ = 0 := by linarith
  have hc₁ : c₁ = 0 := by linarith
  rcases hne with h0 | h1'
  · exact h0 hc₀
  · exact h1' hc₁

/-- For $A = \bigl(\begin{smallmatrix} 1 & 2 \\ 3 & 4 \end{smallmatrix}\bigr)$, the off-diagonal
sequence $m \mapsto (A^{m+1})_{12}$ solves no `LinearRecurrence ℚ` of order $1$. -/
theorem not_exists_linearRecurrence_order_one_offDiagCounterexample :
    ¬ ∃ E : LinearRecurrence ℚ,
      E.order = 1 ∧ E.IsSolution (fun m ↦ (offDiagCounterexampleMatrix ^ (m + 1)) 0 1) := by
  rintro ⟨⟨d, coeffs⟩, hd, hsol⟩
  subst hd
  apply not_exists_order_one_recurrence_offDiagCounterexample
  refine ⟨-coeffs 0, 1, Or.inr one_ne_zero, fun m hm ↦ ?_⟩
  have hstep := hsol (m - 1)
  rw [Fin.sum_univ_one] at hstep
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hm0 : m - 1 + (0 : Fin 1) + 1 = m := by simp [hm1]
  have hm2 : m - 1 + 1 + 1 = m + 1 := by omega
  change (offDiagCounterexampleMatrix ^ (m - 1 + 1 + 1)) 0 1 =
    coeffs 0 * (offDiagCounterexampleMatrix ^ (m - 1 + (0 : Fin 1) + 1)) 0 1 at hstep
  rw [hm0, hm2] at hstep
  linarith

/-- Repaired $(n - 1)$-dimensional subspace representation for off-diagonal entries: for $i \neq j$
and any $m \in \mathbb{N}$, reducing $X^m$ modulo `A.charpoly` expresses $(A^m)_{ij}$ as a linear
combination of the $n - 1$ powers $(A^k)_{ij}$ for $1 \le k \le n - 1$, because $(A^0)_{ij} = 0$.
-/
theorem offDiag_pow_apply_eq_sum_Icc_one {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) {i j : Fin n} (hij : i ≠ j) (m : ℕ) :
    (A ^ m) i j =
      ∑ k ∈ Finset.Icc 1 (n - 1), (Polynomial.X ^ m %ₘ A.charpoly).coeff k * (A ^ k) i j := by
  nontriviality R
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  · set r := Polynomial.X ^ m %ₘ A.charpoly
    have hdeg_char : A.charpoly.natDegree = n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hdeg_r : r.natDegree < n := by
      by_cases hr0 : r = 0
      · rw [hr0, Polynomial.natDegree_zero]
        exact hn
      · rw [← hdeg_char]
        exact Polynomial.natDegree_lt_natDegree hr0
          (Polynomial.degree_modByMonic_lt (Polynomial.X ^ m) (Matrix.charpoly_monic A))
    have hpow := congrFun (congrFun (Matrix.pow_eq_aeval_mod_charpoly A m) i) j
    rw [Polynomial.aeval_eq_sum_range' hdeg_r] at hpow
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hpow
    have hrange : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0_not : (0 : ℕ) ∉ Finset.Icc 1 (n - 1) := by simp
    rw [hpow, hrange, Finset.sum_insert h0_not, pow_zero, Matrix.one_apply_ne hij, mul_zero,
      zero_add]

/-- Off-diagonal initial-condition vanishing principle: if $S$ consists exclusively of off-diagonal
positions ($i \neq j$) and $\sum_{s \in S} q_s (A^m)_s = 0$ for the $n - 1$ exponents
$m \in \{1, \dots, n - 1\}$, then $\sum_{s \in S} q_s (A^m)_s = 0$ for every $m \in \mathbb{N}$
(including $m = 0$ and $m = n$). -/
theorem sum_offDiag_mul_pow_apply_eq_zero_of_Icc_one {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (S : Finset (Fin n × Fin n))
    (hS_off : ∀ s ∈ S, s.1 ≠ s.2) (q : Fin n × Fin n → R)
    (hinit : ∀ m ∈ Finset.Icc 1 (n - 1), ∑ s ∈ S, q s * (A ^ m) s.1 s.2 = 0) :
    ∀ m : ℕ, ∑ s ∈ S, q s * (A ^ m) s.1 s.2 = 0 := by
  intro m
  set r := Polynomial.X ^ m %ₘ A.charpoly
  have hexpand :
      ∑ s ∈ S, q s * (A ^ m) s.1 s.2 =
        ∑ s ∈ S, ∑ k ∈ Finset.Icc 1 (n - 1), q s * (r.coeff k * (A ^ k) s.1 s.2) := by
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [offDiag_pow_apply_eq_sum_Icc_one A (hS_off s hs) m, Finset.mul_sum]
  rw [hexpand, Finset.sum_comm]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hfactor :
      ∑ s ∈ S, q s * (r.coeff k * (A ^ k) s.1 s.2) =
        r.coeff k * ∑ s ∈ S, q s * (A ^ k) s.1 s.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [hfactor, hinit k hk, mul_zero]

/-- Universal polynomial relation for $n$ off-diagonal entries: for $n > 0$ and any subset $S$ of
$n$ off-diagonal positions ($i \neq j$), there exist integer multivariate polynomials
$q_s \in \mathbb{Z}[x_{ij}]$, not all zero on $S$, such that $\sum_{s \in S} q_s (X^m)_s = 0$ for
all $m \in \mathbb{N}$. -/
theorem exists_mvPolynomial_offDiag_pow_relation {n : ℕ} (hn : 0 < n)
    (S : Finset (Fin n × Fin n)) (hS_off : ∀ s ∈ S, s.1 ≠ s.2) (hS_card : S.card = n) :
    ∃ q : Fin n × Fin n → MvPolynomial (Fin n × Fin n) ℤ,
      (∃ s ∈ S, q s ≠ 0) ∧
        ∀ m : ℕ, ∑ s ∈ S, q s * ((Matrix.mvPolynomialX (Fin n) (Fin n) ℤ) ^ m) s.1 s.2 = 0 := by
  let X_mat := Matrix.mvPolynomialX (Fin n) (Fin n) ℤ
  have hd : n - 1 < S.card := by omega
  obtain ⟨q, hq_ne, hq_init⟩ :=
    exists_ne_zero_solution_of_lt_card S hd (fun (k : Fin (n - 1)) s ↦ (X_mat ^ (k.1 + 1)) s.1 s.2)
  refine ⟨q, hq_ne, sum_offDiag_mul_pow_apply_eq_zero_of_Icc_one X_mat S hS_off q ?_⟩
  intro m hm
  rcases Finset.mem_Icc.mp hm with ⟨hm1, hmn⟩
  have hk_lt : m - 1 < n - 1 := by omega
  simpa [Nat.sub_add_cancel hm1] using hq_init ⟨m - 1, hk_lt⟩

/-- Canonical witness family of integer multivariate polynomials $q_s \in \mathbb{Z}[x_{ij}]$
satisfying $\sum_{s \in S} q_s (X^m)_s = 0$ for a set $S$ of $n$ off-diagonal positions ($n > 0$).
-/
noncomputable def offDiagEntryRelation {n : ℕ} (hn : 0 < n) (S : Finset (Fin n × Fin n))
    (hS_off : ∀ s ∈ S, s.1 ≠ s.2) (hS_card : S.card = n) :
    Fin n × Fin n → MvPolynomial (Fin n × Fin n) ℤ :=
  (exists_mvPolynomial_offDiag_pow_relation hn S hS_off hS_card).choose

/-- Defining choice equation for `offDiagEntryRelation`. -/
theorem offDiagEntryRelation_def {n : ℕ} (hn : 0 < n) (S : Finset (Fin n × Fin n))
    (hS_off : ∀ s ∈ S, s.1 ≠ s.2) (hS_card : S.card = n) :
    offDiagEntryRelation hn S hS_off hS_card =
      (exists_mvPolynomial_offDiag_pow_relation hn S hS_off hS_card).choose :=
  rfl

/-- At least one polynomial in `offDiagEntryRelation hn S hS_off hS_card` on $S$ is non-zero. -/
theorem offDiagEntryRelation_exists_ne_zero {n : ℕ} (hn : 0 < n) (S : Finset (Fin n × Fin n))
    (hS_off : ∀ s ∈ S, s.1 ≠ s.2) (hS_card : S.card = n) :
    ∃ s ∈ S, offDiagEntryRelation hn S hS_off hS_card s ≠ 0 :=
  (exists_mvPolynomial_offDiag_pow_relation hn S hS_off hS_card).choose_spec.1

/-- On the generic matrix `Matrix.mvPolynomialX (Fin n) (Fin n) ℤ`, `offDiagEntryRelation`
annihilates all powers $m \in \mathbb{N}$. -/
theorem offDiagEntryRelation_sum_mvPolynomialX_eq_zero {n : ℕ} (hn : 0 < n)
    (S : Finset (Fin n × Fin n)) (hS_off : ∀ s ∈ S, s.1 ≠ s.2) (hS_card : S.card = n)
    (m : ℕ) :
    ∑ s ∈ S,
      offDiagEntryRelation hn S hS_off hS_card s *
        ((Matrix.mvPolynomialX (Fin n) (Fin n) ℤ) ^ m) s.1 s.2 = 0 :=
  (exists_mvPolynomial_offDiag_pow_relation hn S hS_off hS_card).choose_spec.2 m

/-- Universal specialization of `offDiagEntryRelation`: for any $n \times n$ matrix $A$ over any
commutative ring $R$ and any $m \in \mathbb{N}$, evaluating the universal integer polynomials at
the entries of $A$ yields $\sum_{s \in S} q_s(A) (A^m)_s = 0$. -/
theorem eval_offDiagEntryRelation_sum_eq_zero {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    (S : Finset (Fin n × Fin n)) (hS_off : ∀ s ∈ S, s.1 ≠ s.2) (hS_card : S.card = n)
    (A : Matrix (Fin n) (Fin n) R) (m : ℕ) :
    ∑ s ∈ S,
      MvPolynomial.aeval (fun p : Fin n × Fin n ↦ A p.1 p.2)
          (offDiagEntryRelation hn S hS_off hS_card s) *
        (A ^ m) s.1 s.2 = 0 :=
  aeval_sum_mvPolynomial_pow_eq_zero S (offDiagEntryRelation hn S hS_off hS_card) A m
    (offDiagEntryRelation_sum_mvPolynomialX_eq_zero hn S hS_off hS_card m)

end OffDiagonal

/-! ### Larcombe's $2 \times 2$ anti-diagonal invariance -/

section LarcombeTwoByTwo

/-- Equation-free proof of Larcombe's $2 \times 2$ anti-diagonal invariance over any commutative
ring via the $(n - 1)$-initial-condition vanishing principle ($n = 2$, checking only $m = 1$). -/
theorem larcombe_fin_two_antidiagonal_invariance_commRing {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (m : ℕ) :
    A 0 1 * (A ^ m) 1 0 = A 1 0 * (A ^ m) 0 1 := by
  let S : Finset (Fin 2 × Fin 2) := {(0, 1), (1, 0)}
  let q : Fin 2 × Fin 2 → R := fun s ↦
    if s = (0, 1) then -A 1 0 else if s = (1, 0) then A 0 1 else 0
  have hS_off : ∀ s ∈ S, s.1 ≠ s.2 := by
    intro s hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> decide
  have hne : ((0 : Fin 2), (1 : Fin 2)) ≠ ((1 : Fin 2), (0 : Fin 2)) := by decide
  have hsum (k : ℕ) :
      ∑ s ∈ S, q s * (A ^ k) s.1 s.2 = -A 1 0 * (A ^ k) 0 1 + A 0 1 * (A ^ k) 1 0 := by
    rw [Finset.sum_pair hne]
    simp [q, hne.symm]
  have hzero := sum_offDiag_mul_pow_apply_eq_zero_of_Icc_one A S hS_off q ?_ m
  · rw [hsum m, neg_mul, ← sub_eq_neg_add] at hzero
    exact sub_eq_zero.mp hzero
  · intro k hk
    have hk1 : k = 1 := by
      simp only [Finset.mem_Icc] at hk
      omega
    subst hk1
    rw [hsum 1, pow_one]
    ring

/-- Larcombe's $2 \times 2$ anti-diagonal invariance over any commutative semiring $R$: for every
$2 \times 2$ matrix $A$ and every $m \in \mathbb{N}$ (including all positive integers $m \ge 1$),
$A_{12} (A^m)_{21} = A_{21} (A^m)_{12}$. -/
theorem larcombe_fin_two_antidiagonal_invariance {R : Type*} [CommSemiring R]
    (A : Matrix (Fin 2) (Fin 2) R) (m : ℕ) :
    A 0 1 * (A ^ m) 1 0 = A 1 0 * (A ^ m) 0 1 := by
  let X_nat := Matrix.mvPolynomialX (Fin 2) (Fin 2) ℕ
  let ι : MvPolynomial (Fin 2 × Fin 2) ℕ →+* MvPolynomial (Fin 2 × Fin 2) ℤ :=
    MvPolynomial.map (Nat.castRingHom ℤ)
  have hmap : ι.mapMatrix X_nat = Matrix.mvPolynomialX (Fin 2) (Fin 2) ℤ := by
    ext i j; simp [X_nat, ι]
  have hpow : ι.mapMatrix (X_nat ^ m) = (Matrix.mvPolynomialX (Fin 2) (Fin 2) ℤ) ^ m := by
    rw [map_pow, hmap]
  have huniv_nat : X_nat 0 1 * (X_nat ^ m) 1 0 = X_nat 1 0 * (X_nat ^ m) 0 1 := by
    apply MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    have h01 : ι (X_nat 0 1) = Matrix.mvPolynomialX (Fin 2) (Fin 2) ℤ 0 1 :=
      congrFun (congrFun hmap 0) 1
    have h10 : ι (X_nat 1 0) = Matrix.mvPolynomialX (Fin 2) (Fin 2) ℤ 1 0 :=
      congrFun (congrFun hmap 1) 0
    have hp01 : ι ((X_nat ^ m) 0 1) = ((Matrix.mvPolynomialX (Fin 2) (Fin 2) ℤ) ^ m) 0 1 :=
      congrFun (congrFun hpow 0) 1
    have hp10 : ι ((X_nat ^ m) 1 0) = ((Matrix.mvPolynomialX (Fin 2) (Fin 2) ℤ) ^ m) 1 0 :=
      congrFun (congrFun hpow 1) 0
    change ι (X_nat 0 1 * (X_nat ^ m) 1 0) = ι (X_nat 1 0 * (X_nat ^ m) 0 1)
    rw [map_mul, map_mul, h01, h10, hp01, hp10]
    exact larcombe_fin_two_antidiagonal_invariance_commRing
      (Matrix.mvPolynomialX (Fin 2) (Fin 2) ℤ) m
  let ev : MvPolynomial (Fin 2 × Fin 2) ℕ →ₐ[ℕ] R :=
    MvPolynomial.aeval (fun p : Fin 2 × Fin 2 ↦ A p.1 p.2)
  have hev_mat : ev.mapMatrix X_nat = A := Matrix.mvPolynomialX_mapMatrix_aeval ℕ A
  have hev_pow : ev.mapMatrix (X_nat ^ m) = A ^ m := by rw [map_pow, hev_mat]
  have he01 : ev (X_nat 0 1) = A 0 1 := congrFun (congrFun hev_mat 0) 1
  have he10 : ev (X_nat 1 0) = A 1 0 := congrFun (congrFun hev_mat 1) 0
  have hep01 : ev ((X_nat ^ m) 0 1) = (A ^ m) 0 1 := congrFun (congrFun hev_pow 0) 1
  have hep10 : ev ((X_nat ^ m) 1 0) = (A ^ m) 1 0 := congrFun (congrFun hev_pow 1) 0
  simpa only [map_mul, he01, he10, hep01, hep10] using congrArg ev huniv_nat

end LarcombeTwoByTwo

/-! ### Explicit $3 \times 3$ cubic off-diagonal relation and non-vacuity witness -/

section ThreeByThree

/-- The cubic coefficient of $(A^m)_{12}$ (i.e. entry $(0, 1)$) in the explicit $3 \times 3$
off-diagonal relation:
$a_{1,2} a_{2,1} a_{2,3} - a_{1,3} a_{2,1} a_{2,2} + a_{1,3} a_{2,1} a_{3,3}
  - a_{1,3} a_{2,3} a_{3,1}$. -/
def threeByThreeCoeff12 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) : R :=
  A 0 1 * A 1 0 * A 1 2 - A 0 2 * A 1 0 * A 1 1 + A 0 2 * A 1 0 * A 2 2 - A 0 2 * A 1 2 * A 2 0

/-- Explicit formula for `threeByThreeCoeff12`. -/
theorem threeByThreeCoeff12_def {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    threeByThreeCoeff12 A =
      A 0 1 * A 1 0 * A 1 2 - A 0 2 * A 1 0 * A 1 1 +
        A 0 2 * A 1 0 * A 2 2 - A 0 2 * A 1 2 * A 2 0 :=
  rfl

/-- The cubic coefficient of $(A^m)_{13}$ (i.e. entry $(0, 2)$) in the explicit $3 \times 3$
off-diagonal relation: $a_{1,2} a_{2,3} a_{3,1} - a_{1,3} a_{2,1} a_{3,2}$. -/
def threeByThreeCoeff13 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) : R :=
  A 0 1 * A 1 2 * A 2 0 - A 0 2 * A 1 0 * A 2 1

/-- Explicit formula for `threeByThreeCoeff13`. -/
theorem threeByThreeCoeff13_def {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    threeByThreeCoeff13 A = A 0 1 * A 1 2 * A 2 0 - A 0 2 * A 1 0 * A 2 1 :=
  rfl

/-- The cubic coefficient of $(A^m)_{21}$ (i.e. entry $(1, 0)$) in the explicit $3 \times 3$
off-diagonal relation:
$-a_{1,2}^2 a_{2,3} + a_{1,2} a_{1,3} a_{2,2} - a_{1,2} a_{1,3} a_{3,3} + a_{1,3}^2 a_{3,2}$. -/
def threeByThreeCoeff21 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) : R :=
  -(A 0 1 ^ 2 * A 1 2) + A 0 1 * A 0 2 * A 1 1 - A 0 1 * A 0 2 * A 2 2 + A 0 2 ^ 2 * A 2 1

/-- Explicit formula for `threeByThreeCoeff21`. -/
theorem threeByThreeCoeff21_def {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    threeByThreeCoeff21 A =
      -(A 0 1 ^ 2 * A 1 2) + A 0 1 * A 0 2 * A 1 1 -
        A 0 1 * A 0 2 * A 2 2 + A 0 2 ^ 2 * A 2 1 :=
  rfl

/-- Explicit $3 \times 3$ off-diagonal matrix-power relation: for every $3 \times 3$ matrix $A$
over a commutative ring $R$ and every $m \in \mathbb{N}$ (including all $m \ge 1$), the cubic
polynomial combination of $(A^m)_{12}$, $(A^m)_{13}$, and $(A^m)_{21}$ vanishes identically. -/
theorem three_by_three_offDiag_pow_relation {R : Type*} [CommRing R]
    (A : Matrix (Fin 3) (Fin 3) R) (m : ℕ) :
    threeByThreeCoeff12 A * (A ^ m) 0 1 +
      threeByThreeCoeff13 A * (A ^ m) 0 2 +
      threeByThreeCoeff21 A * (A ^ m) 1 0 = 0 := by
  let S : Finset (Fin 3 × Fin 3) := {(0, 1), (0, 2), (1, 0)}
  let q : Fin 3 × Fin 3 → R := fun s ↦
    if s = (0, 1) then threeByThreeCoeff12 A
    else if s = (0, 2) then threeByThreeCoeff13 A
    else if s = (1, 0) then threeByThreeCoeff21 A
    else 0
  have hS_off : ∀ s ∈ S, s.1 ≠ s.2 := by
    intro s hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> decide
  have h01_not : ((0 : Fin 3), (1 : Fin 3)) ∉ ({(0, 2), (1, 0)} : Finset (Fin 3 × Fin 3)) := by
    decide
  have h02_ne_10 : ((0 : Fin 3), (2 : Fin 3)) ≠ ((1 : Fin 3), (0 : Fin 3)) := by decide
  have hsum (k : ℕ) :
      ∑ s ∈ S, q s * (A ^ k) s.1 s.2 =
        threeByThreeCoeff12 A * (A ^ k) 0 1 +
          threeByThreeCoeff13 A * (A ^ k) 0 2 +
          threeByThreeCoeff21 A * (A ^ k) 1 0 := by
    change ∑ s ∈ insert (0, 1) ({(0, 2), (1, 0)} : Finset (Fin 3 × Fin 3)),
        q s * (A ^ k) s.1 s.2 = _
    rw [Finset.sum_insert h01_not, Finset.sum_pair h02_ne_10]
    have h1 : ((0 : Fin 3), (2 : Fin 3)) ≠ ((0 : Fin 3), (1 : Fin 3)) := by decide
    have h2 : ((1 : Fin 3), (0 : Fin 3)) ≠ ((0 : Fin 3), (1 : Fin 3)) := by decide
    simp only [q, ↓reduceIte, h1, h2, h02_ne_10.symm]
    ring
  rw [← hsum m]
  refine sum_offDiag_mul_pow_apply_eq_zero_of_Icc_one A S hS_off q ?_ m
  intro k hk
  simp only [Finset.mem_Icc] at hk
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · rw [hsum 1, pow_one, threeByThreeCoeff12_def, threeByThreeCoeff13_def,
      threeByThreeCoeff21_def]
    ring
  · rw [hsum 2, sq, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      threeByThreeCoeff12_def, threeByThreeCoeff13_def, threeByThreeCoeff21_def]
    ring

/-- Concrete $3 \times 3$ integer matrix
$\bigl(\begin{smallmatrix} 1 & 1 & 2 \\ 3 & 0 & 1 \\ 1 & 2 & 1 \end{smallmatrix}\bigr)$ serving
as a non-degenerate witness for `three_by_three_offDiag_pow_relation`. -/
def threeByThreeWitnessMatrix : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 2
    | 1, 0 => 3 | 1, 1 => 0 | 1, 2 => 1
    | 2, 0 => 1 | 2, 1 => 2 | 2, 2 => 1

@[simp, grind =] theorem threeByThreeWitnessMatrix_00 : threeByThreeWitnessMatrix 0 0 = 1 := rfl
@[simp, grind =] theorem threeByThreeWitnessMatrix_01 : threeByThreeWitnessMatrix 0 1 = 1 := rfl
@[simp, grind =] theorem threeByThreeWitnessMatrix_02 : threeByThreeWitnessMatrix 0 2 = 2 := rfl
@[simp, grind =] theorem threeByThreeWitnessMatrix_10 : threeByThreeWitnessMatrix 1 0 = 3 := rfl
@[simp, grind =] theorem threeByThreeWitnessMatrix_11 : threeByThreeWitnessMatrix 1 1 = 0 := rfl
@[simp, grind =] theorem threeByThreeWitnessMatrix_12 : threeByThreeWitnessMatrix 1 2 = 1 := rfl
@[simp, grind =] theorem threeByThreeWitnessMatrix_20 : threeByThreeWitnessMatrix 2 0 = 1 := rfl
@[simp, grind =] theorem threeByThreeWitnessMatrix_21 : threeByThreeWitnessMatrix 2 1 = 2 := rfl
@[simp, grind =] theorem threeByThreeWitnessMatrix_22 : threeByThreeWitnessMatrix 2 2 = 1 := rfl

/-- Non-vacuity of `three_by_three_offDiag_pow_relation`: on `threeByThreeWitnessMatrix`, all three
cubic coefficients ($7$, $-11$, and $5$) and all three cubed entries $(A^3)_{12} = 16$,
$(A^3)_{13} = 22$, and $(A^3)_{21} = 26$ are strictly non-zero, while their weighted sum vanishes
($7 \cdot 16 - 11 \cdot 22 + 5 \cdot 26 = 0$). -/
theorem threeByThreeWitness_nonvacuous :
    threeByThreeCoeff12 threeByThreeWitnessMatrix ≠ 0 ∧
      threeByThreeCoeff13 threeByThreeWitnessMatrix ≠ 0 ∧
      threeByThreeCoeff21 threeByThreeWitnessMatrix ≠ 0 ∧
      (threeByThreeWitnessMatrix ^ 3) 0 1 ≠ 0 ∧
      (threeByThreeWitnessMatrix ^ 3) 0 2 ≠ 0 ∧
      (threeByThreeWitnessMatrix ^ 3) 1 0 ≠ 0 ∧
      threeByThreeCoeff12 threeByThreeWitnessMatrix * (threeByThreeWitnessMatrix ^ 3) 0 1 +
        threeByThreeCoeff13 threeByThreeWitnessMatrix * (threeByThreeWitnessMatrix ^ 3) 0 2 +
        threeByThreeCoeff21 threeByThreeWitnessMatrix * (threeByThreeWitnessMatrix ^ 3) 1 0 =
        0 := by
  have hsq (i j : Fin 3) : (threeByThreeWitnessMatrix ^ 2) i j =
      ∑ k : Fin 3, threeByThreeWitnessMatrix i k * threeByThreeWitnessMatrix k j := by
    rw [sq, Matrix.mul_apply]
  have hcube (i j : Fin 3) : (threeByThreeWitnessMatrix ^ 3) i j =
      ∑ k : Fin 3, (threeByThreeWitnessMatrix ^ 2) i k * threeByThreeWitnessMatrix k j := by
    have hp := congrFun (congrFun (pow_succ threeByThreeWitnessMatrix 2) i) j
    rwa [Matrix.mul_apply] at hp
  have hc12 : threeByThreeCoeff12 threeByThreeWitnessMatrix = 7 := by simp [threeByThreeCoeff12_def]
  have hc13 : threeByThreeCoeff13 threeByThreeWitnessMatrix = -11 := by
    simp [threeByThreeCoeff13_def]
  have hc21 : threeByThreeCoeff21 threeByThreeWitnessMatrix = 5 := by simp [threeByThreeCoeff21_def]
  have h3_01 : (threeByThreeWitnessMatrix ^ 3) 0 1 = 16 := by simp [hcube, hsq, Fin.sum_univ_three]
  have h3_02 : (threeByThreeWitnessMatrix ^ 3) 0 2 = 22 := by simp [hcube, hsq, Fin.sum_univ_three]
  have h3_10 : (threeByThreeWitnessMatrix ^ 3) 1 0 = 26 := by simp [hcube, hsq, Fin.sum_univ_three]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  exact three_by_three_offDiag_pow_relation threeByThreeWitnessMatrix 3

end ThreeByThree

end Papers.arxiv_2107_13092
