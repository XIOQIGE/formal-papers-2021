module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Dolžan, "The Metric Dimension of the
   Zero-Divisor Graph of a Matrix Semiring", arXiv:2111.07717 (v1),
   https://arxiv.org/abs/2111.07717. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_07717.BooleanMatrices

/-!
# Metric Dimension of Zero-Divisor Graphs of Matrices over General Entire Antirings

This module formalizes Section 4 of Dolžan's paper on the metric dimension of the zero-divisor
graph $\Gamma(M_n(S))$ of a matrix semiring over an entire zero-sum-free semiring (antiring) $S$,
under standard Lean axioms.

It introduces the $\{0, 1\}$-valued pattern matrix $\mathrm{patt}(A)$ and the canonical Boolean
matrix character $M_n(S) \to M_n(\mathbb{B})$, proves twin equivalence of a nonzero zero-divisor
matrix with its pattern and of support-prescribed matrix sums, establishes the absence of finite
metric generators over infinite entire antirings and the semiring isomorphism $S \cong \mathbb{B}$
when $|S| = 2$, derives the alternating inclusion-exclusion count for $|Z(M_n(S))|$ and the exact
formulas for $\mathrm{dim}_M(\Gamma(M_n(S)))$ when $|S| \ge 3$ and $n \ge 2$ (both in closed form
and in terms of $\mathrm{dim}_M(\Gamma(M_n(\mathbb{B})))$), and verifies concrete intended-domain
witnesses on the three-element truncated natural-number semiring. Because $\{0, 1\} \subseteq S$
need not be closed under addition when $1 + 1 \neq 1$ (as in `TruncNat3`), the metric dimension of
$\Gamma(M_n(S))$ is established directly by partitioning $Z(M_n(S)) \setminus \{0\}$ into zero-row
and zero-column strata without assuming $\mathbb{B}$ embeds as a subsemiring of $S$, and then
bridged to $\mathrm{dim}_M(\Gamma(M_n(\mathbb{B})))$ via
`card_zeroDivisorsFinset_boolMatrix_sub_metricDim`.

## Main declarations

* `Papers.arxiv_2111_07717.pattMatrix`, `Papers.arxiv_2111_07717.pattVertex`,
  `Papers.arxiv_2111_07717.boolPatternHom`: the $\{0, 1\}$-pattern of a matrix in $M_n(S)$, its
  restriction to $Z(M_n(S)) \setminus \{0\}$, and the induced matrix semiring homomorphism into
  `Matrix (Fin n) (Fin n) BoolSemifield`.
* `Papers.arxiv_2111_07717.twinSetoid_pattVertex`,
  `Papers.arxiv_2111_07717.isTwin_pattVertex_of_ne`: pattern twin equivalence on $\Gamma(M_n(S))$
  and genuine twinness whenever $A \neq \mathrm{patt}(A)$.
* `Papers.arxiv_2111_07717.supportSumMatrix`,
  `Papers.arxiv_2111_07717.twinSetoid_supportSumMatrix`,
  `Papers.arxiv_2111_07717.isTwin_supportSumMatrix_of_ne`: linear combinations
  $\sum_{(i,j) \in \Lambda} \alpha_{ij} E_{ij}$ with prescribed nonzero support $\Lambda$ and their
  twin equivalence in $\Gamma(M_n(S))$.
* `Papers.arxiv_2111_07717.not_isMetricGenerator_finset_of_infinite`,
  `Papers.arxiv_2111_07717.ringEquivBoolSemifieldOfCardTwo`: nonexistence of finite resolving
  sets when $S$ is infinite ($n \ge 2$) and the unique semiring isomorphism
  $S \simeq_{+\ast} \mathbb{B}$ when $|S| = 2$.
* `Papers.arxiv_2111_07717.card_zeroDivisorsFinset_matrix_int`,
  `Papers.arxiv_2111_07717.metricDim_zeroDivisorGraph_antiring_eq_card_sub`,
  `Papers.arxiv_2111_07717.metricDim_zeroDivisorGraph_antiring_closed_form`,
  `Papers.arxiv_2111_07717.metricDim_zeroDivisorGraph_antiring_eq_diff_add`,
  `Papers.arxiv_2111_07717.metricDim_zeroDivisorGraph_antiring_matrix`: exact count of
  $|Z(M_n(S))|$, the closed-form identity $\mathrm{dim}_M(\Gamma(M_n(S))) = |Z(M_n(S))| -
  (2^n - 1)^2$, and the Boolean-comparison formulas expressing $\mathrm{dim}_M(\Gamma(M_n(S)))$ in
  terms of $\mathrm{dim}_M(\Gamma(M_n(\mathbb{B})))$ for finite entire antirings with $|S| \ge 3$
  and $n \ge 2$.
* `Papers.arxiv_2111_07717.TruncNat3`,
  `Papers.arxiv_2111_07717.not_isTwin_pattVertex_stdMatrix_truncNat3`,
  `Papers.arxiv_2111_07717.isTwin_pattVertex_two_smul_stdMatrix_truncNat3`,
  `Papers.arxiv_2111_07717.metricDim_zeroDivisorGraph_truncNat3_two`: the three-element
  commutative entire antiring $\{0, 1, 2\}$ with truncated addition and multiplication, exhibiting
  $1 + 1 \neq 1$, the distinctness boundary case $\mathrm{patt}(E_{00}) = E_{00}$, a positive
  pattern-twin pair, and $\mathrm{dim}_M(\Gamma(M_2(\mathrm{TruncNat3}))) = 16$.

## Source correspondence

* Section 4 (`main.tex`, lines 374–430):
  * Definition 4.1 (lines 382–385): `pattMatrix`, `pattVertex`, `boolPatternHom`.
  * Lemma 4.2 (``, lines 389–395): `twinSetoid_pattVertex`,
    `isTwin_pattVertex_of_ne`, `not_isTwin_pattVertex_stdMatrix_truncNat3`.
  * Lemma 4.3 (``, lines 399–405): `supportSumMatrix`,
    `pattMatrix_supportSumMatrix_eq`, `twinSetoid_supportSumMatrix`,
    `isTwin_supportSumMatrix_of_ne`.
  * Infinite and two-element antiring remarks (line 410):
    `not_isMetricGenerator_finset_of_infinite`, `ringEquivBoolSemifieldOfCardTwo`.
  * Theorem 4.4 (``, lines 414–428): `card_zeroDivisorsFinset_matrix_int`,
    `metricDim_zeroDivisorGraph_antiring_eq_card_sub`,
    `metricDim_zeroDivisorGraph_antiring_closed_form`,
    `metricDim_zeroDivisorGraph_antiring_eq_diff_add`,
    `metricDim_zeroDivisorGraph_antiring_matrix`,
    `metricDim_zeroDivisorGraph_truncNat3_two`.

## Formalization Notes

* In Lemma 4.2 (``, lines 389–392) of `arXiv:2111.07717v1`, $A$ and
  $\mathrm{patt}(A)$ are claimed to be twins in $\Gamma(M_n(S))$ for every nonzero
  $A \in Z(M_n(S))$. Because Definition 2.1 requires twin vertices to be distinct, this fails when
  all entries of $A$ belong to $\{0, 1\}$ ($\mathrm{patt}(A) = A$), as shown on `TruncNat3` by
  `not_isTwin_pattVertex_stdMatrix_truncNat3` for $A = E_{00}$ (and similarly in Lemma 4.3 when
  $\alpha_{ij} = \beta_{ij}$ on $\Lambda$). Both lemmas hold unconditionally for
  `SimpleGraph.twinSetoid` and for `SimpleGraph.IsTwin` under explicit distinctness.
-/

public section

namespace Papers.arxiv_2111_07717

/-! ### 1. Matrix patterns and the Boolean character projection -/

section PatternMatrix

/-- The $\{0, 1\}$-valued pattern matrix $\mathrm{patt}(A) \in M_n(S)$ of $A \in M_n(S)$, with
entry `1` where $A_{ij} \neq 0$ and `0` where $A_{ij} = 0$. -/
noncomputable def pattMatrix {n : ℕ} {S : Type*} [Zero S] [One S]
    (A : Matrix (Fin n) (Fin n) S) : Matrix (Fin n) (Fin n) S := by
  classical exact Matrix.of fun i j ↦ if A i j ≠ 0 then 1 else 0

/-- Definitional expansion of `pattMatrix`. -/
theorem pattMatrix_def {n : ℕ} {S : Type*} [Zero S] [One S]
    (A : Matrix (Fin n) (Fin n) S) :
    pattMatrix A = (by classical exact Matrix.of fun i j ↦ if A i j ≠ 0 then 1 else 0) := by
  rfl

/-- Entrywise evaluation of `pattMatrix A`. -/
@[simp, grind =]
theorem pattMatrix_apply {n : ℕ} {S : Type*} [Zero S] [One S]
    (A : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    pattMatrix A i j = (by classical exact if A i j ≠ 0 then 1 else 0) := by
  classical simp [pattMatrix]

/-- The pattern of the zero matrix is the zero matrix. -/
@[simp]
theorem pattMatrix_zero {n : ℕ} {S : Type*} [Zero S] [One S] :
    pattMatrix (0 : Matrix (Fin n) (Fin n) S) = 0 := by
  ext i j
  simp

/-- Over a nontrivial `MulZeroOneClass`, the pattern of any elementary matrix unit $E_{ij}$ is
$E_{ij}$ itself. -/
@[simp]
theorem pattMatrix_stdMatrix {n : ℕ} (S : Type*) [MulZeroOneClass S] [Nontrivial S]
    (i j : Fin n) :
    pattMatrix (stdMatrix S i j) = stdMatrix S i j := by
  ext r c
  rw [pattMatrix_apply, stdMatrix_apply]
  by_cases h : i = r ∧ j = c <;> simp [h]

/-- Over a nontrivial `MulZeroOneClass`, `pattMatrix A` has the exact same zero rows as `A`. -/
@[simp]
theorem zeroRows_pattMatrix {n : ℕ} {S : Type*} [MulZeroOneClass S] [Nontrivial S]
    (A : Matrix (Fin n) (Fin n) S) :
    zeroRows (pattMatrix A) = zeroRows A := by
  ext i
  simp [mem_zeroRows_iff]

/-- Over a nontrivial `MulZeroOneClass`, `pattMatrix A` has the exact same zero columns as `A`. -/
@[simp]
theorem zeroCols_pattMatrix {n : ℕ} {S : Type*} [MulZeroOneClass S] [Nontrivial S]
    (A : Matrix (Fin n) (Fin n) S) :
    zeroCols (pattMatrix A) = zeroCols A := by
  ext j
  simp [mem_zeroCols_iff]

/-- Over a nontrivial `MulZeroOneClass`, `pattMatrix A = 0` if and only if `A = 0`. -/
@[simp]
theorem pattMatrix_eq_zero_iff {n : ℕ} {S : Type*} [MulZeroOneClass S] [Nontrivial S]
    {A : Matrix (Fin n) (Fin n) S} :
    pattMatrix A = 0 ↔ A = 0 := by
  rw [← zeroRows_eq_univ_iff, zeroRows_pattMatrix, zeroRows_eq_univ_iff]

/-- Over a nontrivial `MulZeroOneClass`, taking the pattern matrix is idempotent. -/
@[simp]
theorem pattMatrix_idem {n : ℕ} {S : Type*} [MulZeroOneClass S] [Nontrivial S]
    (A : Matrix (Fin n) (Fin n) S) :
    pattMatrix (pattMatrix A) = pattMatrix A := by
  ext i j
  by_cases h : A i j = 0 <;> simp [pattMatrix_apply, h]

private lemma nontrivial_of_nonZeroZeroDivisors_matrix {n : ℕ} {S : Type*} [Semiring S]
    (a : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)) : Nontrivial S := by
  have ha0 : (a : Matrix (Fin n) (Fin n) S) ≠ 0 := coe_ne_zero a
  have hex : ∃ i j : Fin n, (a : Matrix (Fin n) (Fin n) S) i j ≠ 0 := by
    by_contra! hall
    exact ha0 (Matrix.ext fun i j ↦ hall i j)
  obtain ⟨i, j, hij⟩ := hex
  exact ⟨⟨(a : Matrix (Fin n) (Fin n) S) i j, 0, hij⟩⟩

private lemma pattMatrix_mem_nonZeroZeroDivisors {n : ℕ} {S : Type*} [Semiring S]
    [NoZeroDivisors S] [IsZeroSumFree S] (a : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)) :
    pattMatrix (a : Matrix (Fin n) (Fin n) S) ∈
      nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S) := by
  have : Nontrivial S := nontrivial_of_nonZeroZeroDivisors_matrix a
  obtain ⟨ha0, hrc⟩ := (mem_nonZeroZeroDivisors_matrix_iff (a : Matrix (Fin n) (Fin n) S)).mp a.2
  refine (mem_nonZeroZeroDivisors_matrix_iff _).mpr ⟨?_, ?_⟩
  · rwa [Ne, pattMatrix_eq_zero_iff]
  · rwa [zeroRows_pattMatrix, zeroCols_pattMatrix]

/-- The pattern vertex $\mathrm{patt}(A) \in Z(M_n(S)) \setminus \{0\}$ associated to a nonzero
zero-divisor matrix $A \in Z(M_n(S)) \setminus \{0\}$ over an entire zero-sum-free semiring $S$. -/
noncomputable def pattVertex {n : ℕ} {S : Type*} [Semiring S] [NoZeroDivisors S]
    [IsZeroSumFree S] (a : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)) :
    nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S) :=
  ⟨pattMatrix (a : Matrix (Fin n) (Fin n) S), pattMatrix_mem_nonZeroZeroDivisors a⟩

/-- The underlying matrix of `pattVertex a` is `pattMatrix a`. -/
@[simp, grind =]
theorem coe_pattVertex {n : ℕ} {S : Type*} [Semiring S] [NoZeroDivisors S] [IsZeroSumFree S]
    (a : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)) :
    (pattVertex a : Matrix (Fin n) (Fin n) S) = pattMatrix (a : Matrix (Fin n) (Fin n) S) := by
  rfl

/-- Applying `pattVertex` twice is idempotent on $Z(M_n(S)) \setminus \{0\}$. -/
@[simp]
theorem pattVertex_idem {n : ℕ} {S : Type*} [Semiring S] [NoZeroDivisors S] [IsZeroSumFree S]
    (a : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)) :
    pattVertex (pattVertex a) = pattVertex a := by
  have : Nontrivial S := nontrivial_of_nonZeroZeroDivisors_matrix a
  exact Subtype.ext (pattMatrix_idem (a : Matrix (Fin n) (Fin n) S))

/-- The canonical Boolean pattern semiring homomorphism $M_n(S) \to_{+\ast} M_n(\mathbb{B})$
induced entrywise by `BoolSemifield.ofZeroSumFreeDomain` over a nontrivial entire zero-sum-free
semiring $S$. -/
noncomputable def boolPatternHom (n : ℕ) (S : Type*) [Semiring S] [Nontrivial S]
    [NoZeroDivisors S] [IsZeroSumFree S] :
    Matrix (Fin n) (Fin n) S →+* Matrix (Fin n) (Fin n) BoolSemifield :=
  RingHom.mapMatrix BoolSemifield.ofZeroSumFreeDomain

/-- Definitional expansion of `boolPatternHom`. -/
theorem boolPatternHom_def (n : ℕ) (S : Type*) [Semiring S] [Nontrivial S] [NoZeroDivisors S]
    [IsZeroSumFree S] :
    boolPatternHom n S = RingHom.mapMatrix (BoolSemifield.ofZeroSumFreeDomain (R := S)) := by
  rfl

/-- Entrywise evaluation of `boolPatternHom n S`. -/
@[simp, grind =]
theorem boolPatternHom_apply {n : ℕ} {S : Type*} [Semiring S] [Nontrivial S] [NoZeroDivisors S]
    [IsZeroSumFree S] (A : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    boolPatternHom n S A i j = BoolSemifield.ofZeroSumFreeDomain (A i j) := by
  simp [boolPatternHom_def]

/-- `boolPatternHom` preserves the set of zero rows of any matrix. -/
@[simp]
theorem zeroRows_boolPatternHom {n : ℕ} {S : Type*} [Semiring S] [Nontrivial S]
    [NoZeroDivisors S] [IsZeroSumFree S] (A : Matrix (Fin n) (Fin n) S) :
    zeroRows (boolPatternHom n S A) = zeroRows A := by
  ext i
  simp [mem_zeroRows_iff]

/-- `boolPatternHom` preserves the set of zero columns of any matrix. -/
@[simp]
theorem zeroCols_boolPatternHom {n : ℕ} {S : Type*} [Semiring S] [Nontrivial S]
    [NoZeroDivisors S] [IsZeroSumFree S] (A : Matrix (Fin n) (Fin n) S) :
    zeroCols (boolPatternHom n S A) = zeroCols A := by
  ext j
  simp [mem_zeroCols_iff]

/-- Applying `boolPatternHom` to `pattMatrix A` recovers `boolPatternHom n S A`. -/
@[simp]
theorem boolPatternHom_pattMatrix {n : ℕ} {S : Type*} [Semiring S] [Nontrivial S]
    [NoZeroDivisors S] [IsZeroSumFree S] (A : Matrix (Fin n) (Fin n) S) :
    boolPatternHom n S (pattMatrix A) = boolPatternHom n S A := by
  ext i j
  by_cases h : A i j = 0
  · simp [h]
  · simp [h, BoolSemifield.ofZeroSumFreeDomain_eq_one_iff.mpr h]

end PatternMatrix

/-! ### 2. Pattern twins and prescribed-support sum twins -/

section PatternAndSupportTwins

private lemma isTwin_of_zeroRows_eq_of_zeroCols_eq {n : ℕ} {S : Type*} [Semiring S]
    [NoZeroDivisors S] [IsZeroSumFree S]
    {u v : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)}
    (hr : zeroRows (u : Matrix (Fin n) (Fin n) S) = zeroRows (v : Matrix (Fin n) (Fin n) S))
    (hc : zeroCols (u : Matrix (Fin n) (Fin n) S) = zeroCols (v : Matrix (Fin n) (Fin n) S))
    (hne : u ≠ v) :
    (zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).IsTwin u v := by
  rw [SimpleGraph.isTwin_iff_forall_adj_of_ne]
  refine ⟨hne, fun w hwu hwv ↦ ?_⟩
  rw [zeroDivisorGraph_adj, zeroDivisorGraph_adj, and_iff_right hwu.symm, and_iff_right hwv.symm]
  simp only [matrix_mul_eq_zero_iff, hr, hc]

private lemma twinSetoid_of_zeroRows_eq_of_zeroCols_eq {n : ℕ} {S : Type*} [Semiring S]
    [NoZeroDivisors S] [IsZeroSumFree S]
    {u v : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)}
    (hr : zeroRows (u : Matrix (Fin n) (Fin n) S) = zeroRows (v : Matrix (Fin n) (Fin n) S))
    (hc : zeroCols (u : Matrix (Fin n) (Fin n) S) = zeroCols (v : Matrix (Fin n) (Fin n) S)) :
    (zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).twinSetoid.r u v := by
  rcases eq_or_ne u v with rfl | hne
  · exact Or.inl rfl
  · exact Or.inr (isTwin_of_zeroRows_eq_of_zeroCols_eq hr hc hne)

/-- Every nonzero zero-divisor matrix $A \in Z(M_n(S)) \setminus \{0\}$ over an entire
zero-sum-free semiring $S$ is `twinSetoid`-equivalent to its pattern $\mathrm{patt}(A)$ in
$\Gamma(M_n(S))$. -/
theorem twinSetoid_pattVertex {n : ℕ} {S : Type*} [Semiring S] [NoZeroDivisors S]
    [IsZeroSumFree S] (a : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)) :
    (zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).twinSetoid.r a (pattVertex a) := by
  have : Nontrivial S := nontrivial_of_nonZeroZeroDivisors_matrix a
  exact twinSetoid_of_zeroRows_eq_of_zeroCols_eq
    (zeroRows_pattMatrix (a : Matrix (Fin n) (Fin n) S)).symm
    (zeroCols_pattMatrix (a : Matrix (Fin n) (Fin n) S)).symm

/-- Whenever $A \in Z(M_n(S)) \setminus \{0\}$ is distinct from $\mathrm{patt}(A)$, the vertices
$A$ and $\mathrm{patt}(A)$ are twins in $\Gamma(M_n(S))$. -/
theorem isTwin_pattVertex_of_ne {n : ℕ} {S : Type*} [Semiring S] [NoZeroDivisors S]
    [IsZeroSumFree S] {a : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)}
    (hne : a ≠ pattVertex a) :
    (zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).IsTwin a (pattVertex a) :=
  (twinSetoid_pattVertex a).resolve_left hne

/-- The matrix $\sum_{(i,j) \in \Lambda} \alpha(i, j) E_{ij} \in M_n(S)$ supported on a finite set
of index pairs $\Lambda \subseteq \mathrm{Fin}\,n \times \mathrm{Fin}\,n$. -/
noncomputable def supportSumMatrix {n : ℕ} {S : Type*} [Semiring S]
    (Λ : Finset (Fin n × Fin n)) (α : Fin n × Fin n → S) : Matrix (Fin n) (Fin n) S :=
  ∑ p ∈ Λ, α p • stdMatrix S p.1 p.2

/-- Definitional expansion of `supportSumMatrix`. -/
theorem supportSumMatrix_def {n : ℕ} {S : Type*} [Semiring S]
    (Λ : Finset (Fin n × Fin n)) (α : Fin n × Fin n → S) :
    supportSumMatrix Λ α = ∑ p ∈ Λ, α p • stdMatrix S p.1 p.2 := by
  rfl

/-- Entrywise evaluation of `supportSumMatrix Λ α`: entry `(i, j)` equals `α (i, j)` for
`(i, j) ∈ Λ` and `0` otherwise. -/
@[simp, grind =]
theorem supportSumMatrix_apply {n : ℕ} {S : Type*} [Semiring S]
    (Λ : Finset (Fin n × Fin n)) (α : Fin n × Fin n → S) (i j : Fin n) :
    supportSumMatrix Λ α i j = if (i, j) ∈ Λ then α (i, j) else 0 := by
  rw [supportSumMatrix_def, Matrix.sum_apply]
  split_ifs with hij
  · rw [Finset.sum_eq_single (i, j)]
    · simp [stdMatrix_apply]
    · intro p _ hp
      have hne : ¬ (p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)
      simp [stdMatrix_apply, hne]
    · exact fun hnot ↦ absurd hij hnot
  · refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hne : ¬ (p.1 = i ∧ p.2 = j) := fun ⟨h1, h2⟩ ↦ hij ((Prod.ext h1 h2 : p = (i, j)) ▸ hp)
    simp [stdMatrix_apply, hne]

/-- Two `supportSumMatrix` combinations over the same support `Λ` with coefficients nonzero on `Λ`
have identical pattern matrices. -/
theorem pattMatrix_supportSumMatrix_eq {n : ℕ} {S : Type*} [Semiring S]
    {Λ : Finset (Fin n × Fin n)} {α β : Fin n × Fin n → S}
    (hα : ∀ p ∈ Λ, α p ≠ 0) (hβ : ∀ p ∈ Λ, β p ≠ 0) :
    pattMatrix (supportSumMatrix Λ α) = pattMatrix (supportSumMatrix Λ β) := by
  ext i j
  rw [pattMatrix_apply, pattMatrix_apply, supportSumMatrix_apply, supportSumMatrix_apply]
  by_cases hij : (i, j) ∈ Λ <;> simp [hij, hα (i, j), hβ (i, j)]

/-- Two nonzero zero-divisor matrices $\sum_{(i,j) \in \Lambda} \alpha_{ij} E_{ij}$ and
$\sum_{(i,j) \in \Lambda} \beta_{ij} E_{ij}$ with $\alpha_{ij}, \beta_{ij} \neq 0$ for all
$(i, j) \in \Lambda$ are `twinSetoid`-equivalent in $\Gamma(M_n(S))$. -/
theorem twinSetoid_supportSumMatrix {n : ℕ} {S : Type*} [Semiring S] [NoZeroDivisors S]
    [IsZeroSumFree S] {Λ : Finset (Fin n × Fin n)} {α β : Fin n × Fin n → S}
    (hα : ∀ p ∈ Λ, α p ≠ 0) (hβ : ∀ p ∈ Λ, β p ≠ 0)
    (ha : supportSumMatrix Λ α ∈ nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S))
    (hb : supportSumMatrix Λ β ∈ nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)) :
    (zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).twinSetoid.r
      ⟨supportSumMatrix Λ α, ha⟩ ⟨supportSumMatrix Λ β, hb⟩ := by
  let a : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S) := ⟨supportSumMatrix Λ α, ha⟩
  let b : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S) := ⟨supportSumMatrix Λ β, hb⟩
  have hpatt : pattVertex a = pattVertex b := Subtype.ext (pattMatrix_supportSumMatrix_eq hα hβ)
  exact (zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).twinSetoid.trans
    (hpatt ▸ twinSetoid_pattVertex a)
    ((zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).twinSetoid.symm (twinSetoid_pattVertex b))

/-- Distinct nonzero zero-divisor matrices $\sum_{(i,j) \in \Lambda} \alpha_{ij} E_{ij}$ and
$\sum_{(i,j) \in \Lambda} \beta_{ij} E_{ij}$ with $\alpha_{ij}, \beta_{ij} \neq 0$ on $\Lambda$
are twins in $\Gamma(M_n(S))$. -/
theorem isTwin_supportSumMatrix_of_ne {n : ℕ} {S : Type*} [Semiring S] [NoZeroDivisors S]
    [IsZeroSumFree S] {Λ : Finset (Fin n × Fin n)} {α β : Fin n × Fin n → S}
    (hα : ∀ p ∈ Λ, α p ≠ 0) (hβ : ∀ p ∈ Λ, β p ≠ 0)
    (ha : supportSumMatrix Λ α ∈ nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S))
    (hb : supportSumMatrix Λ β ∈ nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S))
    (hne : supportSumMatrix Λ α ≠ supportSumMatrix Λ β) :
    (zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).IsTwin
      ⟨supportSumMatrix Λ α, ha⟩ ⟨supportSumMatrix Λ β, hb⟩ :=
  (twinSetoid_supportSumMatrix hα hβ ha hb).resolve_left fun h ↦ hne (congrArg Subtype.val h)

end PatternAndSupportTwins

/-! ### 3. Infinite antirings and two-element entire antirings -/

section InfiniteAndTwoElement

/-- For `2 ≤ n` over a nontrivial entire zero-sum-free semiring `S`, every elementary matrix unit
$E_{ij}$ belongs to `nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)`. -/
theorem stdMatrix_mem_nonZeroZeroDivisors {n : ℕ} {S : Type*} [Semiring S] [Nontrivial S]
    [NoZeroDivisors S] [IsZeroSumFree S] (hn : 2 ≤ n) (i j : Fin n) :
    stdMatrix S i j ∈ nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S) := by
  let k : Fin n := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hki : k ≠ i := by
    dsimp only [k]
    split_ifs with hi <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp at hv <;> omega
  refine (mem_nonZeroZeroDivisors_matrix_iff _).mpr ⟨stdMatrix_ne_zero i j, Or.inl ⟨k, ?_⟩⟩
  rw [zeroRows_stdMatrix]
  exact Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩

/-- Over an infinite entire zero-sum-free semiring `S` with `2 ≤ n`, no finite vertex set `W` is a
metric generator of $\Gamma(M_n(S))$. -/
theorem not_isMetricGenerator_finset_of_infinite {n : ℕ} {S : Type*} [Semiring S]
    [NoZeroDivisors S] [IsZeroSumFree S] [Infinite S] (hn : 2 ≤ n)
    (W : Finset (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S))) :
    ¬ (zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).IsMetricGenerator (W : Set _) := by
  intro hW
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi₁₀ : i₁ ≠ i₀ := by simp [i₀, i₁]
  have hmem : ∀ x : {s : S // s ≠ 0},
      supportSumMatrix {(i₀, i₀)} (fun _ ↦ x.1) ∈
        nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S) := fun x ↦ by
    refine (mem_nonZeroZeroDivisors_matrix_iff _).mpr ⟨fun h0 ↦ ?_, Or.inl ⟨i₁, ?_⟩⟩
    · exact x.2 (by simpa [supportSumMatrix_apply] using congr_fun₂ h0 i₀ i₀)
    · rw [mem_zeroRows_iff]
      exact fun j ↦ by simp [supportSumMatrix_apply, hi₁₀]
  let φ : {s : S // s ≠ 0} → nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S) :=
    fun x ↦ ⟨supportSumMatrix {(i₀, i₀)} (fun _ ↦ x.1), hmem x⟩
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ Subtype.ext <| by
    simpa [φ, supportSumMatrix_apply] using congr_fun₂ (congrArg Subtype.val hxy) i₀ i₀
  have hinf_nz : ((Set.univ : Set S) \ {0}).Infinite :=
    (Set.infinite_univ (α := S)).sdiff (Set.finite_singleton (0 : S))
  have hsub_eq : ((Set.univ : Set S) \ {0}) = {s : S | s ≠ 0} := by ext s; simp
  have : Infinite {s : S // s ≠ 0} := (hsub_eq ▸ hinf_nz).to_subtype
  have hpre_fin : (φ ⁻¹' (W : Set _)).Finite := W.finite_toSet.preimage hφ_inj.injOn
  have hcompl_inf : ((Set.univ : Set {s : S // s ≠ 0}) \ (φ ⁻¹' (W : Set _))).Infinite :=
    (Set.infinite_univ (α := {s : S // s ≠ 0})).sdiff hpre_fin
  obtain ⟨x₁, hx₁, x₂, hx₂, hxne⟩ := hcompl_inf.nontrivial
  have hne_mat : (φ x₁).1 ≠ (φ x₂).1 := fun hEq ↦ hxne (hφ_inj (Subtype.ext hEq))
  have htwin : (zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).IsTwin (φ x₁) (φ x₂) :=
    isTwin_supportSumMatrix_of_ne (fun _ _ ↦ x₁.2) (fun _ _ ↦ x₂.2) (hmem x₁) (hmem x₂) hne_mat
  exact (mem_or_mem_of_isTwin_of_isMetricGenerator htwin hW).elim hx₁.2 hx₂.2

private lemma eq_zero_or_eq_one_of_card_two {S : Type*} [MulZeroOneClass S] [Fintype S]
    (hS : Fintype.card S = 2) (x : S) : x = 0 ∨ x = 1 := by
  classical
  have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let U : Finset S := {0, 1}
  have hU_univ : U = Finset.univ :=
    Finset.eq_univ_of_card U ((Finset.card_pair zero_ne_one).trans hS.symm)
  have hx : x ∈ U := hU_univ ▸ Finset.mem_univ x
  simpa [U] using hx

/-- Every entire zero-sum-free semiring of cardinality `2` is canonically isomorphic as a semiring
to `BoolSemifield`. -/
noncomputable def ringEquivBoolSemifieldOfCardTwo {S : Type*} [Semiring S] [Fintype S]
    [NoZeroDivisors S] [IsZeroSumFree S] (hS : Fintype.card S = 2) :
    S ≃+* BoolSemifield := by
  have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine RingEquiv.ofBijective (BoolSemifield.ofZeroSumFreeDomain (R := S)) ⟨?_, ?_⟩
  · intro x y hxy
    rcases eq_zero_or_eq_one_of_card_two hS x with rfl | rfl <;>
      rcases eq_zero_or_eq_one_of_card_two hS y with rfl | rfl <;> simp_all
  · intro b
    rcases BoolSemifield.eq_zero_or_eq_one b with rfl | rfl
    · exact ⟨0, map_zero _⟩
    · exact ⟨1, map_one _⟩

/-- `ringEquivBoolSemifieldOfCardTwo hS` maps an element to `0` if and only if that element is `0`.
-/
theorem ringEquivBoolSemifieldOfCardTwo_eq_zero_iff {S : Type*} [Semiring S] [Fintype S]
    [NoZeroDivisors S] [IsZeroSumFree S] (hS : Fintype.card S = 2) {x : S} :
    ringEquivBoolSemifieldOfCardTwo hS x = 0 ↔ x = 0 :=
  EmbeddingLike.map_eq_zero_iff

end InfiniteAndTwoElement

/-! ### 4. Zero-divisor count and metric dimension over finite entire antirings -/

section GeneralFiniteAntiring

/-- **Inclusion-exclusion count of matrix zero-divisors**: over a finite nontrivial entire
zero-sum-free semiring `S` with `1 ≤ n`,
$$|Z(M_n(S))| = |S|^{n^2} - \sum_{k=0}^{n} (-1)^k \binom{n}{k} \bigl(|S|^{n - k} - 1\bigr)^n.$$ -/
theorem card_zeroDivisorsFinset_matrix_int {n : ℕ} (S : Type*) [Semiring S] [Fintype S]
    [Nontrivial S] [NoZeroDivisors S] [IsZeroSumFree S] (hn : 1 ≤ n) :
    ((zeroDivisorsFinset (Matrix (Fin n) (Fin n) S)).card : ℤ) =
      (Fintype.card S : ℤ) ^ (n ^ 2) -
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ k * (n.choose k : ℤ) * ((Fintype.card S : ℤ) ^ (n - k) - 1) ^ n := by
  classical
  have hsdiff :
      zeroDivisorsFinset (Matrix (Fin n) (Fin n) S) =
        Finset.univ \ noZeroRowColFinset n n S := by
    ext A
    rw [Finset.mem_sdiff, ← Finset.mem_coe, coe_zeroDivisorsFinset,
      mem_zeroDivisors_matrix_iff hn, mem_noZeroRowColFinset_iff]
    simp only [Finset.mem_univ, true_and, Finset.nonempty_iff_ne_empty]
    tauto
  have hsum_nat :
      (zeroDivisorsFinset (Matrix (Fin n) (Fin n) S)).card + (noZeroRowColFinset n n S).card =
        Fintype.card S ^ (n ^ 2) := by
    rw [hsdiff, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_congr Matrix.of.symm, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      ← pow_mul, ← sq]
  have hsum_int :
      ((zeroDivisorsFinset (Matrix (Fin n) (Fin n) S)).card : ℤ) +
          ((noZeroRowColFinset n n S).card : ℤ) =
        (Fintype.card S : ℤ) ^ (n ^ 2) := by
    exact_mod_cast hsum_nat
  linarith [card_noZeroRowColFinset_int n n S]

private def properSubsets (n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.erase Finset.univ

private lemma mem_properSubsets_iff {n : ℕ} {I : Finset (Fin n)} :
    I ∈ properSubsets n ↔ I ≠ Finset.univ := by
  simp [properSubsets]

private lemma exists_notMem_of_mem_properSubsets {n : ℕ} {I : Finset (Fin n)}
    (hI : I ∈ properSubsets n) : ∃ i : Fin n, i ∉ I := by
  by_contra! hall
  exact mem_properSubsets_iff.mp hI (Finset.eq_univ_iff_forall.mpr hall)

private def strataIndices (n : ℕ) : Finset (Finset (Fin n) × Finset (Fin n)) :=
  (properSubsets n ×ˢ properSubsets n).erase (∅, ∅)

private lemma mem_strataIndices_iff {n : ℕ} {p : Finset (Fin n) × Finset (Fin n)} :
    p ∈ strataIndices n ↔ p.1 ≠ Finset.univ ∧ p.2 ≠ Finset.univ ∧ p ≠ (∅, ∅) := by
  rw [strataIndices, Finset.mem_erase, Finset.mem_product, mem_properSubsets_iff,
    mem_properSubsets_iff]
  tauto

private lemma zeroRows_zeroCols_mem_strataIndices {n : ℕ} {S : Type*} [Semiring S] [Nontrivial S]
    [NoZeroDivisors S] [IsZeroSumFree S]
    (u : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)) :
    (zeroRows (u : Matrix (Fin n) (Fin n) S), zeroCols (u : Matrix (Fin n) (Fin n) S)) ∈
      strataIndices n := by
  obtain ⟨hu0, hrc⟩ := (mem_nonZeroZeroDivisors_matrix_iff (u : Matrix (Fin n) (Fin n) S)).mp u.2
  rw [mem_strataIndices_iff]
  refine ⟨by rwa [Ne, zeroRows_eq_univ_iff], by rwa [Ne, zeroCols_eq_univ_iff], fun hEq ↦ ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
  rcases hrc with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact Finset.notMem_empty i (h1 ▸ hi)
  · exact Finset.notMem_empty j (h2 ▸ hj)

private lemma card_strataIndices_add_one {n : ℕ} (hn : 1 ≤ n) :
    (strataIndices n).card + 1 = (2 ^ n - 1) ^ 2 := by
  have hemp_ne : (∅ : Finset (Fin n)) ≠ Finset.univ := fun h ↦
    Finset.notMem_empty (⟨0, hn⟩ : Fin n) (h.symm ▸ Finset.mem_univ _)
  have hemp_mem : ((∅ : Finset (Fin n)), (∅ : Finset (Fin n))) ∈
      properSubsets n ×ˢ properSubsets n :=
    Finset.mem_product.mpr ⟨mem_properSubsets_iff.mpr hemp_ne, mem_properSubsets_iff.mpr hemp_ne⟩
  have hcard_prop : (properSubsets n).card = 2 ^ n - 1 := by
    rw [properSubsets, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_finset, Fintype.card_fin]
  rw [strataIndices, Finset.card_erase_add_one hemp_mem, Finset.card_product, hcard_prop, sq]

private def blockConstMatrix {n : ℕ} (S : Type*) [Zero S] (I J : Finset (Fin n)) (s : S) :
    Matrix (Fin n) (Fin n) S :=
  Matrix.of fun i j ↦ if i ∉ I ∧ j ∉ J then s else 0

private lemma blockConstMatrix_apply {n : ℕ} {S : Type*} [Zero S] (I J : Finset (Fin n)) (s : S)
    (i j : Fin n) :
    blockConstMatrix S I J s i j = if i ∉ I ∧ j ∉ J then s else 0 :=
  rfl

private lemma blockConstMatrix_injective {n : ℕ} {S : Type*} [Zero S] {I J : Finset (Fin n)}
    (hI : I ∈ properSubsets n) (hJ : J ∈ properSubsets n) :
    Function.Injective (blockConstMatrix S I J) := by
  obtain ⟨i₀, hi₀⟩ := exists_notMem_of_mem_properSubsets hI
  obtain ⟨j₀, hj₀⟩ := exists_notMem_of_mem_properSubsets hJ
  exact fun _ _ hEq ↦ by simpa [blockConstMatrix_apply, hi₀, hj₀] using congr_fun₂ hEq i₀ j₀

private lemma zeroRows_blockConstMatrix {n : ℕ} {S : Type*} [Zero S] {I J : Finset (Fin n)}
    (hJ : J ∈ properSubsets n) {s : S} (hs : s ≠ 0) :
    zeroRows (blockConstMatrix S I J s) = I := by
  obtain ⟨j₀, hj₀⟩ := exists_notMem_of_mem_properSubsets hJ
  ext i
  rw [mem_zeroRows_iff]
  refine ⟨fun hall ↦ by_contra fun hi ↦ ?_, fun hi j ↦ ?_⟩
  · have h0 := hall j₀
    rw [blockConstMatrix_apply, ite_eq_left (And.intro hi hj₀)] at h0
    exact hs h0
  · rw [blockConstMatrix_apply]
    exact ite_eq_right_iff.mpr fun ⟨hni, _⟩ ↦ absurd hi hni

private lemma zeroCols_blockConstMatrix {n : ℕ} {S : Type*} [Zero S] {I J : Finset (Fin n)}
    (hI : I ∈ properSubsets n) {s : S} (hs : s ≠ 0) :
    zeroCols (blockConstMatrix S I J s) = J := by
  obtain ⟨i₀, hi₀⟩ := exists_notMem_of_mem_properSubsets hI
  ext j
  rw [mem_zeroCols_iff]
  refine ⟨fun hall ↦ by_contra fun hj ↦ ?_, fun hj i ↦ ?_⟩
  · have h0 := hall i₀
    rw [blockConstMatrix_apply, ite_eq_left (And.intro hi₀ hj)] at h0
    exact hs h0
  · rw [blockConstMatrix_apply]
    exact ite_eq_right_iff.mpr fun ⟨_, hnj⟩ ↦ absurd hj hnj

private def blockVertex {n : ℕ} {S : Type*} [Semiring S] [Nontrivial S] [NoZeroDivisors S]
    [IsZeroSumFree S] (p : Finset (Fin n) × Finset (Fin n)) (hp : p ∈ strataIndices n)
    (s : S) (hs : s ≠ 0) : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S) :=
  ⟨blockConstMatrix S p.1 p.2 s, by
    obtain ⟨hp1, hp2, hpne⟩ := mem_strataIndices_iff.mp hp
    have hzr : zeroRows (blockConstMatrix S p.1 p.2 s) = p.1 :=
      zeroRows_blockConstMatrix (mem_properSubsets_iff.mpr hp2) hs
    have hzc : zeroCols (blockConstMatrix S p.1 p.2 s) = p.2 :=
      zeroCols_blockConstMatrix (mem_properSubsets_iff.mpr hp1) hs
    refine (mem_nonZeroZeroDivisors_matrix_iff _).mpr
      ⟨by rwa [Ne, ← zeroRows_eq_univ_iff, hzr], ?_⟩
    rw [hzr, hzc]
    by_contra! hboth
    exact hpne (Prod.ext hboth.1 hboth.2)⟩

private lemma zeroRows_blockVertex {n : ℕ} {S : Type*} [Semiring S] [Nontrivial S]
    [NoZeroDivisors S] [IsZeroSumFree S] (p : Finset (Fin n) × Finset (Fin n))
    (hp : p ∈ strataIndices n) (s : S) (hs : s ≠ 0) :
    zeroRows (blockVertex p hp s hs : Matrix (Fin n) (Fin n) S) = p.1 :=
  zeroRows_blockConstMatrix (mem_properSubsets_iff.mpr (mem_strataIndices_iff.mp hp).2.1) hs

private lemma zeroCols_blockVertex {n : ℕ} {S : Type*} [Semiring S] [Nontrivial S]
    [NoZeroDivisors S] [IsZeroSumFree S] (p : Finset (Fin n) × Finset (Fin n))
    (hp : p ∈ strataIndices n) (s : S) (hs : s ≠ 0) :
    zeroCols (blockVertex p hp s hs : Matrix (Fin n) (Fin n) S) = p.2 :=
  zeroCols_blockConstMatrix (mem_properSubsets_iff.mpr (mem_strataIndices_iff.mp hp).1) hs

private lemma exists_ne_zero_ne_one {S : Type*} [Zero S] [One S] [Fintype S]
    (hS : 3 ≤ Fintype.card S) : ∃ s : S, s ≠ 0 ∧ s ≠ 1 := by
  classical
  have hle2 : ({0, 1} : Finset S).card ≤ 2 := Finset.card_le_two
  have hpos : 0 < ((Finset.univ : Finset S) \ {0, 1}).card := by
    have h := Finset.le_card_sdiff ({0, 1} : Finset S) Finset.univ
    rw [Finset.card_univ] at h
    omega
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_sdiff] at hs
  exact ⟨s, fun h0 ↦ hs.2 (by simp [h0]), fun h1 ↦ hs.2 (by simp [h1])⟩

private lemma exists_adj_not_adj_of_not_subset_zeroRows {n : ℕ} {S : Type*} [Semiring S]
    [Nontrivial S] [NoZeroDivisors S] [IsZeroSumFree S] (hn : 2 ≤ n) {s₀ : S} (hs₀0 : s₀ ≠ 0)
    {u v : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)}
    (hsub : ¬ zeroRows (v : Matrix (Fin n) (Fin n) S) ⊆
      zeroRows (u : Matrix (Fin n) (Fin n) S)) :
    ∃ (p : Finset (Fin n) × Finset (Fin n)) (hp : p ∈ strataIndices n),
      (zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).Adj (blockVertex p hp s₀ hs₀0) v ∧
        ¬ (zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).Adj (blockVertex p hp s₀ hs₀0) u := by
  obtain ⟨i₁, hi₁v, hi₁u⟩ := Finset.not_subset.mp hsub
  let Iv : Finset (Fin n) := zeroRows (v : Matrix (Fin n) (Fin n) S)
  have hIv_ne : Iv ≠ Finset.univ := by rw [Ne, zeroRows_eq_univ_iff]; exact coe_ne_zero v
  have hemp_ne : (∅ : Finset (Fin n)) ≠ Finset.univ := fun h ↦
    Finset.notMem_empty (⟨0, by omega⟩ : Fin n) (h.symm ▸ Finset.mem_univ _)
  have hc_ne_univ : Finset.univ \ Iv ≠ Finset.univ := fun h ↦
    (Finset.mem_sdiff.mp (h.symm ▸ Finset.mem_univ i₁)).2 hi₁v
  have hc_ne_emp : Finset.univ \ Iv ≠ ∅ := by
    obtain ⟨i₂, hi₂⟩ := exists_notMem_of_mem_properSubsets (mem_properSubsets_iff.mpr hIv_ne)
    exact Finset.nonempty_iff_ne_empty.mp ⟨i₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₂, hi₂⟩⟩
  have hp : ((∅ : Finset (Fin n)), Finset.univ \ Iv) ∈ strataIndices n :=
    mem_strataIndices_iff.mpr
      ⟨hemp_ne, hc_ne_univ, fun h ↦ hc_ne_emp (Prod.mk.inj h).2⟩
  let c := blockVertex (∅, Finset.univ \ Iv) hp s₀ hs₀0
  have hzr_c : zeroRows (c : Matrix (Fin n) (Fin n) S) = ∅ :=
    zeroRows_blockVertex (∅, Finset.univ \ Iv) hp s₀ hs₀0
  have hzc_c : zeroCols (c : Matrix (Fin n) (Fin n) S) = Finset.univ \ Iv :=
    zeroCols_blockVertex (∅, Finset.univ \ Iv) hp s₀ hs₀0
  have hsdiff_eq : Finset.univ \ (Finset.univ \ Iv) = Iv :=
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ Iv)
  refine ⟨(∅, Finset.univ \ Iv), hp,
    zeroDivisorGraph_adj.mpr ⟨fun hcv ↦ ?_, Or.inl ?_⟩, fun hadj ↦ ?_⟩
  · have hi₁c : i₁ ∈ zeroRows (c : Matrix (Fin n) (Fin n) S) := by simpa [c, hcv] using hi₁v
    exact Finset.notMem_empty i₁ (hzr_c ▸ hi₁c)
  · rw [matrix_mul_eq_zero_iff, hzc_c, hsdiff_eq]
  · rcases (zeroDivisorGraph_adj.mp hadj).2 with hcu | huc
    · rw [matrix_mul_eq_zero_iff, hzc_c, hsdiff_eq] at hcu
      exact hi₁u (hcu hi₁v)
    · rw [matrix_mul_eq_zero_iff, hzr_c, Finset.subset_empty,
        Finset.sdiff_eq_empty_iff_subset] at huc
      exact coe_ne_zero u
        (zeroCols_eq_univ_iff.mp (Finset.Subset.antisymm (Finset.subset_univ _) huc))

private lemma exists_adj_not_adj_of_not_subset_zeroCols {n : ℕ} {S : Type*} [Semiring S]
    [Nontrivial S] [NoZeroDivisors S] [IsZeroSumFree S] (hn : 2 ≤ n) {s₀ : S} (hs₀0 : s₀ ≠ 0)
    {u v : nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)}
    (hsub : ¬ zeroCols (v : Matrix (Fin n) (Fin n) S) ⊆
      zeroCols (u : Matrix (Fin n) (Fin n) S)) :
    ∃ (p : Finset (Fin n) × Finset (Fin n)) (hp : p ∈ strataIndices n),
      (zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).Adj (blockVertex p hp s₀ hs₀0) v ∧
        ¬ (zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).Adj (blockVertex p hp s₀ hs₀0) u := by
  obtain ⟨j₁, hj₁v, hj₁u⟩ := Finset.not_subset.mp hsub
  let Jv : Finset (Fin n) := zeroCols (v : Matrix (Fin n) (Fin n) S)
  have hJv_ne : Jv ≠ Finset.univ := by rw [Ne, zeroCols_eq_univ_iff]; exact coe_ne_zero v
  have hemp_ne : (∅ : Finset (Fin n)) ≠ Finset.univ := fun h ↦
    Finset.notMem_empty (⟨0, by omega⟩ : Fin n) (h.symm ▸ Finset.mem_univ _)
  have hc_ne_univ : Finset.univ \ Jv ≠ Finset.univ := fun h ↦
    (Finset.mem_sdiff.mp (h.symm ▸ Finset.mem_univ j₁)).2 hj₁v
  have hc_ne_emp : Finset.univ \ Jv ≠ ∅ := by
    obtain ⟨j₂, hj₂⟩ := exists_notMem_of_mem_properSubsets (mem_properSubsets_iff.mpr hJv_ne)
    exact Finset.nonempty_iff_ne_empty.mp ⟨j₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₂, hj₂⟩⟩
  have hp : (Finset.univ \ Jv, (∅ : Finset (Fin n))) ∈ strataIndices n :=
    mem_strataIndices_iff.mpr
      ⟨hc_ne_univ, hemp_ne, fun h ↦ hc_ne_emp (Prod.mk.inj h).1⟩
  let c := blockVertex (Finset.univ \ Jv, ∅) hp s₀ hs₀0
  have hzr_c : zeroRows (c : Matrix (Fin n) (Fin n) S) = Finset.univ \ Jv :=
    zeroRows_blockVertex (Finset.univ \ Jv, ∅) hp s₀ hs₀0
  have hzc_c : zeroCols (c : Matrix (Fin n) (Fin n) S) = ∅ :=
    zeroCols_blockVertex (Finset.univ \ Jv, ∅) hp s₀ hs₀0
  refine ⟨(Finset.univ \ Jv, ∅), hp,
    zeroDivisorGraph_adj.mpr ⟨fun hcv ↦ ?_, Or.inr ?_⟩, fun hadj ↦ ?_⟩
  · have hj₁c : j₁ ∈ zeroCols (c : Matrix (Fin n) (Fin n) S) := by simpa [c, hcv] using hj₁v
    exact Finset.notMem_empty j₁ (hzc_c ▸ hj₁c)
  · rw [matrix_mul_eq_zero_iff, hzr_c]
  · rcases (zeroDivisorGraph_adj.mp hadj).2 with hcu | huc
    · rw [matrix_mul_eq_zero_iff, hzc_c, Finset.sdiff_empty] at hcu
      exact coe_ne_zero u
        (zeroRows_eq_univ_iff.mp (Finset.Subset.antisymm (Finset.subset_univ _) hcu))
    · rw [matrix_mul_eq_zero_iff, hzr_c] at huc
      exact (Finset.mem_sdiff.mp (huc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j₁, hj₁u⟩))).2 hj₁v

private lemma metricDim_add_strataIndices_eq_card_univ {n : ℕ} {S : Type*} [Semiring S]
    [Fintype S] [NoZeroDivisors S] [IsZeroSumFree S] (hS : 3 ≤ Fintype.card S) (hn : 2 ≤ n) :
    (zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).metricDim + (strataIndices n).card =
      Nat.card (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)) := by
  classical
  have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨s₀, hs₀0, hs₀1⟩ := exists_ne_zero_ne_one hS
  let V := nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)
  let G := zeroDivisorGraph (Matrix (Fin n) (Fin n) S)
  let stratum : Finset (Fin n) × Finset (Fin n) → Finset V := fun p ↦
    Finset.univ.filter fun u : V ↦
      zeroRows (u : Matrix (Fin n) (Fin n) S) = p.1 ∧
        zeroCols (u : Matrix (Fin n) (Fin n) S) = p.2
  have hdisj : ((strataIndices n : Set _)).PairwiseDisjoint stratum := fun p₁ _ p₂ _ hne ↦
    Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ by
      obtain ⟨hr₁, hc₁⟩ := (Finset.mem_filter.mp hu₁).2
      obtain ⟨hr₂, hc₂⟩ := (Finset.mem_filter.mp hu₂).2
      exact hne (Prod.ext (hr₁.symm.trans hr₂) (hc₁.symm.trans hc₂))
  have hbi_univ : (strataIndices n).biUnion stratum = Finset.univ := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, stratum, Finset.mem_filter,
      true_and]
    exact ⟨(zeroRows u.1, zeroCols u.1), zeroRows_zeroCols_mem_strataIndices u, rfl, rfl⟩
  have hsum_univ : ∑ p ∈ strataIndices n, (stratum p).card = (Finset.univ : Finset V).card := by
    rw [← Finset.card_biUnion hdisj, hbi_univ]
  have hstratum_pos : ∀ p ∈ strataIndices n, 1 ≤ (stratum p).card := fun p hp ↦
    Finset.card_pos.mpr ⟨blockVertex p hp 1 one_ne_zero,
      by simp [stratum, zeroRows_blockVertex, zeroCols_blockVertex]⟩
  have hlower : (Finset.univ : Finset V).card ≤ G.metricDim + (strataIndices n).card := by
    obtain ⟨W, hWcard, hWgen⟩ := G.exists_finset_card_eq_metricDim
    have hdisjW : ((strataIndices n : Set _)).PairwiseDisjoint (fun p ↦ stratum p ∩ W) :=
      fun p₁ hp₁ p₂ hp₂ hne ↦
        (hdisj hp₁ hp₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hbiW : (strataIndices n).biUnion (fun p ↦ stratum p ∩ W) = W := by
      ext u
      simp only [Finset.mem_biUnion, Finset.mem_inter, stratum, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, _, _, huW⟩ ↦ huW, fun huW ↦
        ⟨(zeroRows u.1, zeroCols u.1), zeroRows_zeroCols_mem_strataIndices u, ⟨rfl, rfl⟩, huW⟩⟩
    have hsumW : ∑ p ∈ strataIndices n, (stratum p ∩ W).card = W.card := by
      rw [← Finset.card_biUnion hdisjW, hbiW]
    have hpair : ∀ p ∈ strataIndices n, (stratum p).card - 1 ≤ (stratum p ∩ W).card :=
      fun p _ ↦ card_sub_one_le_card_inter_of_pairwise_isTwin
        (fun u hu v hv huv ↦ by
          obtain ⟨hru, hcu⟩ := (Finset.mem_filter.mp hu).2
          obtain ⟨hrv, hcv⟩ := (Finset.mem_filter.mp hv).2
          exact isTwin_of_zeroRows_eq_of_zeroCols_eq (hru.trans hrv.symm) (hcu.trans hcv.symm) huv)
        hWgen
    have hle_sum := Finset.sum_le_sum hpair
    have hadd_one :
        ∑ p ∈ strataIndices n, ((stratum p).card - 1) + (strataIndices n).card =
          ∑ p ∈ strataIndices n, (stratum p).card := by
      have hconst : (strataIndices n).card = ∑ _p ∈ strataIndices n, 1 := by simp
      rw [hconst, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have h1 := hstratum_pos p hp
      omega
    rw [hsumW, hWcard] at hle_sum
    omega
  have hupper : G.metricDim + (strataIndices n).card ≤ (Finset.univ : Finset V).card := by
    let rep : {p // p ∈ strataIndices n} → V := fun p ↦ blockVertex p.1 p.2 1 one_ne_zero
    have hrep_inj : Function.Injective rep := fun p₁ p₂ hEq ↦ Subtype.ext <| Prod.ext
      (by simpa [rep, zeroRows_blockVertex] using
        congrArg (fun u : V ↦ zeroRows (u : Matrix (Fin n) (Fin n) S)) hEq)
      (by simpa [rep, zeroCols_blockVertex] using
        congrArg (fun u : V ↦ zeroCols (u : Matrix (Fin n) (Fin n) S)) hEq)
    let R : Finset V := (strataIndices n).attach.image rep
    have hR_card : R.card = (strataIndices n).card := by
      rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_attach]
    let W₀ : Finset V := Finset.univ \ R
    have hW₀_card : W₀.card + (strataIndices n).card = (Finset.univ : Finset V).card := by
      rw [← hR_card]
      exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ R)
    have hc_mem : ∀ (p : Finset (Fin n) × Finset (Fin n)) (hp : p ∈ strataIndices n),
        blockVertex p hp s₀ hs₀0 ∈ W₀ := fun p hp ↦ by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.mem_image]
      rintro ⟨q, _, hEq⟩
      have hzr : p.1 = q.1.1 := by
        simpa [rep, zeroRows_blockVertex] using
          (congrArg (fun u : V ↦ zeroRows (u : Matrix (Fin n) (Fin n) S)) hEq).symm
      have hzc : p.2 = q.1.2 := by
        simpa [rep, zeroCols_blockVertex] using
          (congrArg (fun u : V ↦ zeroCols (u : Matrix (Fin n) (Fin n) S)) hEq).symm
      have hqp : q.1 = p := Prod.ext hzr.symm hzc.symm
      subst hqp
      have hI := mem_properSubsets_iff.mpr (mem_strataIndices_iff.mp q.2).1
      have hJ := mem_properSubsets_iff.mpr (mem_strataIndices_iff.mp q.2).2.1
      exact hs₀1 (blockConstMatrix_injective hI hJ (congrArg Subtype.val hEq)).symm
    have hW₀_gen : G.IsMetricGenerator (W₀ : Set V) := by
      intro a b hab
      by_cases haW : a ∈ W₀
      · exact ⟨a, haW, by rw [SimpleGraph.edist_self]; exact (SimpleGraph.edist_pos_of_ne hab).ne⟩
      by_cases hbW : b ∈ W₀
      · exact ⟨b, hbW, by
          rw [SimpleGraph.edist_self]; exact (SimpleGraph.edist_pos_of_ne hab.symm).ne.symm⟩
      have haR : a ∈ R := by_contra fun h ↦ haW (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, h⟩)
      have hbR : b ∈ R := by_contra fun h ↦ hbW (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, h⟩)
      obtain ⟨pa, _, rfl⟩ := Finset.mem_image.mp haR
      obtain ⟨pb, _, rfl⟩ := Finset.mem_image.mp hbR
      have hpne : pa.1 ≠ pb.1 := fun hEq ↦ hab (congrArg rep (Subtype.ext hEq))
      have hrc_ne :
          zeroRows (rep pa).1 ≠ zeroRows (rep pb).1 ∨
            zeroCols (rep pa).1 ≠ zeroCols (rep pb).1 := by
        rw [zeroRows_blockVertex, zeroRows_blockVertex, zeroCols_blockVertex, zeroCols_blockVertex]
        by_contra! hboth
        exact hpne (Prod.ext hboth.1 hboth.2)
      have hdist_of_adj : ∀ {c u v : V}, c ∈ W₀ → G.Adj c v → ¬ G.Adj c u →
          ∃ w ∈ (W₀ : Set V), G.edist w u ≠ G.edist w v := fun hcW hadj hnadj ↦
        ⟨_, hcW, by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
          exact fun h1 ↦ hnadj (SimpleGraph.edist_eq_one_iff_adj.mp h1)⟩
      have hdist_symm : ∀ {c u v : V}, c ∈ W₀ → G.Adj c u → ¬ G.Adj c v →
          ∃ w ∈ (W₀ : Set V), G.edist w u ≠ G.edist w v := fun hcW hadj hnadj ↦
        ⟨_, hcW, by
          rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
          exact fun h1 ↦ hnadj (SimpleGraph.edist_eq_one_iff_adj.mp h1.symm)⟩
      rcases hrc_ne with hrow_ne | hcol_ne
      · by_cases hsub : zeroRows (rep pb).1 ⊆ zeroRows (rep pa).1
        · obtain ⟨p, hp, hadj, hnadj⟩ := exists_adj_not_adj_of_not_subset_zeroRows hn hs₀0
            (fun hsub' ↦ hrow_ne (Finset.Subset.antisymm hsub' hsub))
          exact hdist_symm (hc_mem p hp) hadj hnadj
        · obtain ⟨p, hp, hadj, hnadj⟩ := exists_adj_not_adj_of_not_subset_zeroRows hn hs₀0 hsub
          exact hdist_of_adj (hc_mem p hp) hadj hnadj
      · by_cases hsub : zeroCols (rep pb).1 ⊆ zeroCols (rep pa).1
        · obtain ⟨p, hp, hadj, hnadj⟩ := exists_adj_not_adj_of_not_subset_zeroCols hn hs₀0
            (fun hsub' ↦ hcol_ne (Finset.Subset.antisymm hsub' hsub))
          exact hdist_symm (hc_mem p hp) hadj hnadj
        · obtain ⟨p, hp, hadj, hnadj⟩ := exists_adj_not_adj_of_not_subset_zeroCols hn hs₀0 hsub
          exact hdist_of_adj (hc_mem p hp) hadj hnadj
    have hle := SimpleGraph.metricDim_le_of_isMetricGenerator hW₀_gen
    omega
  have hcard_univ :
      (Finset.univ : Finset V).card =
        Nat.card (nonZeroZeroDivisors (Matrix (Fin n) (Fin n) S)) := by
    rw [Finset.card_univ, Nat.card_eq_fintype_card]
  exact le_antisymm (hcard_univ ▸ hupper) (hcard_univ ▸ hlower)

/-- Over any finite entire zero-sum-free semiring `S` with `3 ≤ Fintype.card S` and `2 ≤ n`,
$$\mathrm{dim}_M(\Gamma(M_n(S))) = |Z(M_n(S))| - (2^n - 1)^2.$$ -/
theorem metricDim_zeroDivisorGraph_antiring_eq_card_sub {n : ℕ} {S : Type*} [Semiring S]
    [Fintype S] [NoZeroDivisors S] [IsZeroSumFree S] (hS : 3 ≤ Fintype.card S) (hn : 2 ≤ n) :
    ((zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).metricDim : ℤ) =
      ((zeroDivisorsFinset (Matrix (Fin n) (Fin n) S)).card : ℤ) - ((2 : ℤ) ^ n - 1) ^ 2 := by
  have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial (Matrix (Fin n) (Fin n) S) :=
    ⟨⟨stdMatrix S ⟨0, by omega⟩ ⟨0, by omega⟩, 0, stdMatrix_ne_zero _ _⟩⟩
  have hdim := metricDim_add_strataIndices_eq_card_univ hS hn
  rw [natCard_nonZeroZeroDivisors_eq_card_nonZeroZeroDivisorsFinset] at hdim
  have hzd :=
    card_zeroDivisorsFinset_eq_card_nonZeroZeroDivisorsFinset_add_one (Matrix (Fin n) (Fin n) S)
  have hstrata := card_strataIndices_add_one (n := n) (by omega)
  have h2pow : (1 : ℕ) ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hstrata_int : ((strataIndices n).card : ℤ) + 1 = ((2 : ℤ) ^ n - 1) ^ 2 := by
    have hcast : (((strataIndices n).card + 1 : ℕ) : ℤ) = (((2 ^ n - 1) ^ 2 : ℕ) : ℤ) :=
      congrArg Nat.cast hstrata
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_sub h2pow, Nat.cast_pow,
      Nat.cast_ofNat] at hcast
    exact hcast
  have hdim_int :
      ((zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).metricDim : ℤ) +
          ((strataIndices n).card : ℤ) =
        ((nonZeroZeroDivisorsFinset (Matrix (Fin n) (Fin n) S)).card : ℤ) := by
    exact_mod_cast hdim
  have hzd_int :
      ((zeroDivisorsFinset (Matrix (Fin n) (Fin n) S)).card : ℤ) =
        ((nonZeroZeroDivisorsFinset (Matrix (Fin n) (Fin n) S)).card : ℤ) + 1 := by
    exact_mod_cast hzd
  linarith

/-- **Metric dimension of $\Gamma(M_n(S))$ over finite entire antirings**: for any finite entire
zero-sum-free semiring `S` with `3 ≤ Fintype.card S` and `2 ≤ n`,
$$\mathrm{dim}_M(\Gamma(M_n(S))) = |S|^{n^2} - (2^n - 1)^2 -
  \sum_{k=0}^{n} (-1)^k \binom{n}{k} \bigl(|S|^{n - k} - 1\bigr)^n.$$ -/
theorem metricDim_zeroDivisorGraph_antiring_closed_form {n : ℕ} {S : Type*} [Semiring S]
    [Fintype S] [NoZeroDivisors S] [IsZeroSumFree S] (hS : 3 ≤ Fintype.card S) (hn : 2 ≤ n) :
    ((zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).metricDim : ℤ) =
      (Fintype.card S : ℤ) ^ (n ^ 2) - ((2 : ℤ) ^ n - 1) ^ 2 -
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ k * (n.choose k : ℤ) * ((Fintype.card S : ℤ) ^ (n - k) - 1) ^ n := by
  have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [metricDim_zeroDivisorGraph_antiring_eq_card_sub hS hn,
    card_zeroDivisorsFinset_matrix_int S (by omega)]
  ring

/-- Over any finite entire zero-sum-free semiring `S` with `3 ≤ Fintype.card S` and `2 ≤ n`,
$$\mathrm{dim}_M(\Gamma(M_n(S))) = |Z(M_n(S))| - |Z(M_n(\mathbb{B}))| +
  \mathrm{dim}_M(\Gamma(M_n(\mathbb{B}))) - 2(n - 1).$$ -/
theorem metricDim_zeroDivisorGraph_antiring_eq_diff_add {n : ℕ} {S : Type*} [Semiring S]
    [Fintype S] [NoZeroDivisors S] [IsZeroSumFree S] (hS : 3 ≤ Fintype.card S) (hn : 2 ≤ n) :
    ((zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).metricDim : ℤ) =
      ((zeroDivisorsFinset (Matrix (Fin n) (Fin n) S)).card : ℤ) -
        ((zeroDivisorsFinset (Matrix (Fin n) (Fin n) BoolSemifield)).card : ℤ) +
        ((zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).metricDim : ℤ) -
        2 * ((n : ℤ) - 1) := by
  have hS_dim := metricDim_zeroDivisorGraph_antiring_eq_card_sub hS hn
  have hB_diff := card_zeroDivisorsFinset_boolMatrix_sub_metricDim hn
  have hpow : ((2 : ℤ) ^ n - 1) ^ 2 = (2 : ℤ) ^ (2 * n) - (2 : ℤ) ^ (n + 1) + 1 := by
    rw [two_mul, pow_add, pow_succ]
    ring
  linarith

/-- **Boolean-comparison formula for $\mathrm{dim}_M(\Gamma(M_n(S)))$**: over any finite entire
zero-sum-free semiring `S` with `3 ≤ Fintype.card S` and `2 ≤ n`,
$$\mathrm{dim}_M(\Gamma(M_n(S))) = |S|^{n^2} - 2^{n^2} -
  \sum_{k=0}^{n} (-1)^k \binom{n}{k} \bigl((|S|^{n - k} - 1)^n - (2^{n - k} - 1)^n\bigr) +
  \mathrm{dim}_M(\Gamma(M_n(\mathbb{B}))) - 2(n - 1).$$ -/
theorem metricDim_zeroDivisorGraph_antiring_matrix {n : ℕ} {S : Type*} [Semiring S]
    [Fintype S] [NoZeroDivisors S] [IsZeroSumFree S] (hS : 3 ≤ Fintype.card S) (hn : 2 ≤ n) :
    ((zeroDivisorGraph (Matrix (Fin n) (Fin n) S)).metricDim : ℤ) =
      (Fintype.card S : ℤ) ^ (n ^ 2) - (2 : ℤ) ^ (n ^ 2) -
        (∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ k * (n.choose k : ℤ) *
            (((Fintype.card S : ℤ) ^ (n - k) - 1) ^ n - ((2 : ℤ) ^ (n - k) - 1) ^ n)) +
        ((zeroDivisorGraph (Matrix (Fin n) (Fin n) BoolSemifield)).metricDim : ℤ) -
        2 * ((n : ℤ) - 1) := by
  have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdiff := metricDim_zeroDivisorGraph_antiring_eq_diff_add hS hn
  have hS_zd := card_zeroDivisorsFinset_matrix_int S (n := n) (by omega)
  have hB_zd := card_zeroDivisorsFinset_boolMatrix_int (n := n) (by omega)
  rw [← sq] at hB_zd
  have hsum :
      (∑ k ∈ Finset.range (n + 1),
          (-1 : ℤ) ^ k * (n.choose k : ℤ) *
            (((Fintype.card S : ℤ) ^ (n - k) - 1) ^ n - ((2 : ℤ) ^ (n - k) - 1) ^ n)) =
        (∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ k * (n.choose k : ℤ) * ((Fintype.card S : ℤ) ^ (n - k) - 1) ^ n) -
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℤ) ^ k * (n.choose k : ℤ) * ((2 : ℤ) ^ (n - k) - 1) ^ n := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

end GeneralFiniteAntiring

/-! ### 5. Intended-domain witnesses on the three-element entire antiring `TruncNat3` -/

section TruncNat3Witness

/-- The three-element truncated natural-number semiring $\{0, 1, 2\}$ with truncated operations
$a \oplus b = \min(a + b, 2)$ and $a \odot b = \min(a b, 2)$, forming a finite commutative entire
zero-sum-free semiring in which $1 + 1 = 2 \neq 1$. -/
@[ext]
structure TruncNat3 : Type where
  /-- Underlying element of `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

namespace TruncNat3

instance : Zero TruncNat3 := ⟨⟨0⟩⟩
instance : One TruncNat3 := ⟨⟨1⟩⟩
instance : Add TruncNat3 := ⟨fun a b ↦ ⟨⟨min (a.val.val + b.val.val) 2, by omega⟩⟩⟩
instance : Mul TruncNat3 := ⟨fun a b ↦ ⟨⟨min (a.val.val * b.val.val) 2, by omega⟩⟩⟩

instance : Fintype TruncNat3 where
  elems := (Finset.univ : Finset (Fin 3)).map ⟨TruncNat3.mk, fun _ _ h ↦ congrArg TruncNat3.val h⟩
  complete x := Finset.mem_map.mpr ⟨x.val, Finset.mem_univ _, rfl⟩

/-- `TruncNat3` has exactly `3` elements. -/
@[simp]
theorem card_eq_three : Fintype.card TruncNat3 = 3 := by
  rfl

instance : Nontrivial TruncNat3 := ⟨⟨0, 1, by decide⟩⟩

instance : CommSemiring TruncNat3 where
  add := (· + ·); zero := 0; mul := (· * ·); one := 1; nsmul := nsmulRec; npow := npowRec
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide

instance : NoZeroDivisors TruncNat3 := ⟨by decide⟩

instance : IsZeroSumFree TruncNat3 where
  eq_zero_of_add_eq_zero_left := by decide
  eq_zero_of_add_eq_zero_right := by decide

/-- In `TruncNat3`, `1 + 1 ≠ 1`, so `{0, 1}` is not closed under addition. -/
theorem one_add_one_ne_one : (1 : TruncNat3) + 1 ≠ 1 := by decide

end TruncNat3

/-- Distinctness counterexample on `TruncNat3` ($|S| = 3$, commutative, entire, zero-sum-free):
for $A = E_{00} \in Z(M_2(\mathrm{TruncNat3})) \setminus \{0\}$, the pattern vertex satisfies
`pattVertex a = a` and therefore `a` and `pattVertex a` are not distinct twins in
$\Gamma(M_2(\mathrm{TruncNat3}))$. -/
theorem not_isTwin_pattVertex_stdMatrix_truncNat3 :
    let a : nonZeroZeroDivisors (Matrix (Fin 2) (Fin 2) TruncNat3) :=
      ⟨stdMatrix TruncNat3 0 0, stdMatrix_mem_nonZeroZeroDivisors (by decide) 0 0⟩
    pattVertex a = a ∧
      ¬ (zeroDivisorGraph (Matrix (Fin 2) (Fin 2) TruncNat3)).IsTwin a (pattVertex a) := by
  intro a
  have hpatt : pattVertex a = a := Subtype.ext (pattMatrix_stdMatrix TruncNat3 0 0)
  exact ⟨hpatt, fun htwin ↦ htwin.ne hpatt.symm⟩

/-- Positive pattern-twin witness on `TruncNat3`: scaling $E_{00}$ by $1 + 1 = 2 \neq 1$ yields a
nonzero zero-divisor distinct from its pattern $E_{00}$, hence a genuine twin pair in
$\Gamma(M_2(\mathrm{TruncNat3}))$. -/
theorem isTwin_pattVertex_two_smul_stdMatrix_truncNat3 :
    ∃ a : nonZeroZeroDivisors (Matrix (Fin 2) (Fin 2) TruncNat3),
      (a : Matrix (Fin 2) (Fin 2) TruncNat3) =
          ((1 : TruncNat3) + 1) • stdMatrix TruncNat3 0 0 ∧
        a ≠ pattVertex a ∧
        (zeroDivisorGraph (Matrix (Fin 2) (Fin 2) TruncNat3)).IsTwin a (pattVertex a) := by
  let A : Matrix (Fin 2) (Fin 2) TruncNat3 := ((1 : TruncNat3) + 1) • stdMatrix TruncNat3 0 0
  have hA00 : A 0 0 = (1 : TruncNat3) + 1 := by simp [A, stdMatrix_apply]
  have h2_ne_0 : (1 : TruncNat3) + 1 ≠ 0 := by decide
  have hA0 : A ≠ 0 := fun h0 ↦ h2_ne_0 (hA00.symm.trans (congr_fun₂ h0 0 0))
  have hrow1 : (1 : Fin 2) ∈ zeroRows A := mem_zeroRows_iff.mpr fun j ↦ by
    simp only [A, Matrix.smul_apply, stdMatrix_apply]; fin_cases j <;> decide
  let a : nonZeroZeroDivisors (Matrix (Fin 2) (Fin 2) TruncNat3) :=
    ⟨A, (mem_nonZeroZeroDivisors_matrix_iff A).mpr ⟨hA0, Or.inl ⟨1, hrow1⟩⟩⟩
  have hne : a ≠ pattVertex a := fun hEq ↦ by
    have h00 : A 0 0 = pattMatrix A 0 0 := congr_fun₂ (congrArg Subtype.val hEq) 0 0
    rw [pattMatrix_apply, hA00, ite_eq_left h2_ne_0] at h00
    exact TruncNat3.one_add_one_ne_one h00
  exact ⟨a, rfl, hne, isTwin_pattVertex_of_ne hne⟩

/-- Concrete evaluation on `TruncNat3` at $n = 2$:
$\mathrm{dim}_M(\Gamma(M_2(\mathrm{TruncNat3}))) = 16$. -/
theorem metricDim_zeroDivisorGraph_truncNat3_two :
    (zeroDivisorGraph (Matrix (Fin 2) (Fin 2) TruncNat3)).metricDim = 16 := by
  have h := metricDim_zeroDivisorGraph_antiring_closed_form (S := TruncNat3) (n := 2)
    (by rw [TruncNat3.card_eq_three]) (by decide)
  rw [TruncNat3.card_eq_three] at h
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at h
  norm_num at h
  exact_mod_cast h

end TruncNat3Witness

end Papers.arxiv_2111_07717
