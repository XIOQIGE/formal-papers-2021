module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohdan Kivva, "Improved upper bounds for
   the rigidity of Kronecker products", arXiv:2103.05631, https://arxiv.org/abs/2103.05631, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2021.68. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Rigidity

/-!
# Matrix Rigidity, Row–Column Rigidity, and Monomial Matrices

This module recalls and specializes the foundational definitions and structural lemmas on Valiant's
matrix rigidity, row–column rigidity, algebraic-closure rigidity invariance, and permutation and
monomial matrices from `CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity` and
`PaperLib.LinearAlgebra.Matrix.Rigidity` for Sections 1 and 6 of Bohdan Kivva, *"Improved upper
bounds for the rigidity of Kronecker products"* (`arXiv:2103.05631`), under standard Lean axioms.

## Main definitions

* `supportCard`, `rowSupportCard`, `colSupportCard`, `maxRowSupport`, `maxColSupport`,
  `maxRowColSupport`: entrywise and row/column nonzero support counts.
* `rigidity`: Valiant's matrix rigidity $R_{\mathbb{F}}(A, r)$ (Definition 1.1), directly recalling
  canonical `Matrix.rigidity`.
* `rowColumnRigidity`: row–column rigidity $R_{\mathbb{F}}^{rc}(A, r)$ (Definition 1.5), directly
  recalling `PaperLib.Matrix.rowColumnRigidity`.
* `IsValiantRigidSeq`, `IsNotValiantRigidFamily`, `IsNotAbsolutelyValiantRigidFamily`:
  Valiant-rigidity (Eq. (1)) and strict versus absolute non-rigidity of matrix families
  (Section 1.3).
* `IsPermMatrix`, `IsMonomialMatrix`: permutation and monomial matrices (Section 1.5).

## Main results

* `rigidity_le_card_mul_rowColumnRigidity`: $R_{\mathbb{F}}(A, r) \le |m| R_{\mathbb{F}}^{rc}(A, r)$
  (Section 1.2).
* `rigidity_map_le`, `rigidity_map_eq_of_isAlgClosed`: monotonicity of matrix rigidity under field
  homomorphisms and invariance over algebraically closed fields (Section 1.3).
* `rowColumnRigidity_mul_le`: submultiplicativity of row–column rigidity under matrix products
  (Lemma 1.10, `\label{lem:rigidity-prod}`).
* `rowColumnRigidity_kronecker_le`: row–column rigidity bound for binary Kronecker products
  (Lemma 6.4, `\label{lem:ten-prod-bound}`).
* `rowColumnRigidity_zero_le_one_of_isMonomialMatrix`,
  `rowColumnRigidity_mul_monomial_left`, `rowColumnRigidity_mul_monomial_right`,
  `rowColumnRigidity_mul_perm_left`, `rowColumnRigidity_mul_perm_right`: monomial monotonicity and
  permutation invariance of row–column rigidity (Section 1.5).
-/

public section

namespace Papers.arxiv_2103_05631

open PaperLib
open scoped Kronecker Matrix

/-! ### 1. Matrix support and row/column support counts -/

section Support

/-- Total number of nonzero entries of a matrix `A : Matrix m n R`. -/
noncomputable abbrev supportCard {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) : ℕ :=
  PaperLib.Matrix.supportCard A

/-- Number of nonzero entries in row `i` of `A : Matrix m n R`. -/
noncomputable abbrev rowSupportCard {m n R : Type*} [Fintype n] [Zero R]
    (A : Matrix m n R) (i : m) : ℕ :=
  PaperLib.Matrix.rowSupportCount A i

/-- Number of nonzero entries in column `j` of `A : Matrix m n R`. -/
noncomputable abbrev colSupportCard {m n R : Type*} [Fintype m] [Zero R]
    (A : Matrix m n R) (j : n) : ℕ :=
  PaperLib.Matrix.colSupportCount A j

/-- Maximum number of nonzero entries in any row of `A : Matrix m n R`. -/
noncomputable abbrev maxRowSupport {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) : ℕ :=
  PaperLib.Matrix.maxRowSupport A

/-- Maximum number of nonzero entries in any column of `A : Matrix m n R`. -/
noncomputable abbrev maxColSupport {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) : ℕ :=
  PaperLib.Matrix.maxColSupport A

/-- Maximum number of nonzero entries in any row or column of `A : Matrix m n R`. -/
noncomputable abbrev maxRowColSupport {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) : ℕ :=
  PaperLib.Matrix.maxRowColSupport A

/-- Rewrites `supportCard A` using any `DecidablePred` on `A p.1 p.2 ≠ 0`. -/
theorem supportCard_eq_card_filter {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) [DecidablePred fun p : m × n ↦ A p.1 p.2 ≠ 0] :
    supportCard A = (Finset.univ.filter fun p : m × n ↦ A p.1 p.2 ≠ 0).card :=
  PaperLib.Matrix.supportCard_eq_card_filter A

/-- Rewrites `rowSupportCard A i` using any `DecidablePred` on `A i j ≠ 0`. -/
theorem rowSupportCard_eq_card_filter {m n R : Type*} [Fintype n] [Zero R]
    (A : Matrix m n R) (i : m) [DecidablePred fun j : n ↦ A i j ≠ 0] :
    rowSupportCard A i = (Finset.univ.filter fun j : n ↦ A i j ≠ 0).card :=
  PaperLib.Matrix.rowSupportCount_eq_card_filter A i

/-- Rewrites `colSupportCard A j` using any `DecidablePred` on `A i j ≠ 0`. -/
theorem colSupportCard_eq_card_filter {m n R : Type*} [Fintype m] [Zero R]
    (A : Matrix m n R) (j : n) [DecidablePred fun i : m ↦ A i j ≠ 0] :
    colSupportCard A j = (Finset.univ.filter fun i : m ↦ A i j ≠ 0).card :=
  PaperLib.Matrix.colSupportCount_eq_card_filter A j

/-- Every row support count is bounded by `maxRowColSupport`. -/
theorem rowSupportCard_le_maxRowColSupport {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) (i : m) : rowSupportCard A i ≤ maxRowColSupport A :=
  PaperLib.Matrix.rowSupportCount_le_maxRowColSupport A i

/-- Every column support count is bounded by `maxRowColSupport`. -/
theorem colSupportCard_le_maxRowColSupport {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) (j : n) : colSupportCard A j ≤ maxRowColSupport A :=
  PaperLib.Matrix.colSupportCount_le_maxRowColSupport A j

/-- Characterization of `maxRowColSupport A ≤ t` via row and column support counts. -/
theorem maxRowColSupport_le_iff {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    {A : Matrix m n R} {t : ℕ} :
    maxRowColSupport A ≤ t ↔
      (∀ i : m, rowSupportCard A i ≤ t) ∧ (∀ j : n, colSupportCard A j ≤ t) :=
  PaperLib.Matrix.maxRowColSupport_le_iff

/-- Upper bound `maxRowColSupport A ≤ max (Fintype.card n) (Fintype.card m)`. -/
theorem maxRowColSupport_le_card {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) : maxRowColSupport A ≤ max (Fintype.card n) (Fintype.card m) :=
  PaperLib.Matrix.maxRowColSupport_le_card A

/-- Total nonzero entries of `A` are bounded by `Fintype.card m * maxRowColSupport A`. -/
theorem supportCard_le_card_mul_maxRowColSupport {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (A : Matrix m n R) : supportCard A ≤ Fintype.card m * maxRowColSupport A :=
  PaperLib.Matrix.supportCard_le_card_mul_maxRowColSupport A

/-- Subadditivity of `maxRowColSupport` under matrix addition. -/
theorem maxRowColSupport_add_le {m n R : Type*} [Fintype m] [Fintype n] [AddZeroClass R]
    (A B : Matrix m n R) :
    maxRowColSupport (A + B) ≤ maxRowColSupport A + maxRowColSupport B :=
  PaperLib.Matrix.maxRowColSupport_add_le A B

/-- Subadditivity of `maxRowColSupport` under matrix subtraction. -/
theorem maxRowColSupport_sub_le {m n R : Type*} [Fintype m] [Fintype n] [AddGroup R]
    (A B : Matrix m n R) :
    maxRowColSupport (A - B) ≤ maxRowColSupport A + maxRowColSupport B :=
  PaperLib.Matrix.maxRowColSupport_sub_le A B

/-- Submultiplicativity of `maxRowColSupport` under matrix multiplication. -/
theorem maxRowColSupport_mul_le {m n p R : Type*} [Fintype m] [Fintype n] [Fintype p]
    [NonUnitalNonAssocSemiring R] (A : Matrix m n R) (B : Matrix n p R) :
    maxRowColSupport (A * B) ≤ maxRowColSupport A * maxRowColSupport B :=
  PaperLib.Matrix.maxRowColSupport_mul_le A B

/-- Submultiplicativity of `maxRowColSupport` under Kronecker products. -/
theorem maxRowColSupport_kronecker_le {m n p q R : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q] [MulZeroClass R]
    (A : Matrix m n R) (B : Matrix p q R) :
    maxRowColSupport (A ⊗ₖ B) ≤ maxRowColSupport A * maxRowColSupport B :=
  PaperLib.Matrix.maxRowColSupport_kronecker_le A B

/-- Reindexing invariance of `supportCard`. -/
theorem supportCard_reindex {m n m' n' R : Type*} [Fintype m] [Fintype n] [Fintype m'] [Fintype n']
    [Zero R] (em : m ≃ m') (en : n ≃ n') (A : Matrix m n R) :
    supportCard (_root_.Matrix.reindex em en A) = supportCard A :=
  PaperLib.Matrix.supportCard_reindex em en A

/-- Reindexing invariance of `maxRowColSupport`. -/
theorem maxRowColSupport_reindex {m n m' n' R : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [Zero R] (em : m ≃ m') (en : n ≃ n') (A : Matrix m n R) :
    maxRowColSupport (_root_.Matrix.reindex em en A) = maxRowColSupport A :=
  PaperLib.Matrix.maxRowColSupport_reindex em en A

end Support

/-! ### 2. Matrix rigidity and row–column rigidity (Definitions 1.1 and 1.5) -/

section RigidityDefs

/-- **Definition 1.1 (Matrix rigidity)**: $R_{\mathbb{F}}(A, r)$ is the minimum number of entries
of `A` that must be changed to bring its rank down to at most `r` (`_root_.Matrix.rigidity`). -/
noncomputable abbrev rigidity {m n F : Type*} [Finite m] [Fintype n] [Field F]
    (A : Matrix m n F) (r : ℕ) : ℕ :=
  _root_.Matrix.rigidity A r

/-- Perturbation characterization of Definition 1.1:
$R_{\mathbb{F}}(A, r) = \min\{|Z|_0 : \mathrm{rank}(A - Z) \le r\}$. -/
theorem rigidity_eq_sInf_supportCard {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    (A : Matrix m n F) (r : ℕ) :
    rigidity A r = sInf { k : ℕ | ∃ Z : Matrix m n F, (A - Z).rank ≤ r ∧ supportCard Z = k } :=
  PaperLib.Matrix.rigidity_eq_sInf_supportCard A r

/-- Existence of a perturbation `Z` realizing `rigidity A r`. -/
theorem exists_rigidity_witness {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    (A : Matrix m n F) (r : ℕ) :
    ∃ Z : Matrix m n F, (A - Z).rank ≤ r ∧ supportCard Z = rigidity A r :=
  PaperLib.Matrix.exists_supportCard_eq_rigidity A r

/-- Upper bound on `rigidity A r` from any matrix `Z` with `(A - Z).rank ≤ r`. -/
theorem rigidity_le_of_rank_le {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    {A : Matrix m n F} {r : ℕ} {Z : Matrix m n F} (hZ : (A - Z).rank ≤ r) :
    rigidity A r ≤ supportCard Z :=
  PaperLib.Matrix.rigidity_le_supportCard_of_rank_le hZ

/-- `rigidity A` is antitone in the target rank `r`. -/
theorem rigidity_anti {m n F : Type*} [Finite m] [Fintype n] [Field F]
    (A : Matrix m n F) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    rigidity A r₂ ≤ rigidity A r₁ :=
  _root_.Matrix.rigidity_antitone A hr

/-- If `A.rank ≤ r`, then `rigidity A r = 0`. -/
theorem rigidity_eq_zero_of_rank_le {m n F : Type*} [Finite m] [Fintype n] [Field F]
    {A : Matrix m n F} {r : ℕ} (hA : A.rank ≤ r) : rigidity A r = 0 :=
  _root_.Matrix.rigidity_eq_zero_iff.mpr hA

/-- Reindexing invariance of `rigidity`. -/
theorem rigidity_reindex {m n m' n' F : Type*} [Finite m] [Fintype n] [Finite m'] [Fintype n']
    [Field F] (em : m ≃ m') (en : n ≃ n') (A : Matrix m n F) (r : ℕ) :
    rigidity (_root_.Matrix.reindex em en A) r = rigidity A r :=
  PaperLib.Matrix.rigidity_reindex em en A r

/-- Scalar multiplication does not increase `rigidity`. -/
theorem rigidity_smul_le {m n F : Type*} [Finite m] [Fintype n] [Field F]
    (c : F) (A : Matrix m n F) (r : ℕ) : rigidity (c • A) r ≤ rigidity A r :=
  PaperLib.Matrix.rigidity_smul_le c A r

/-- Rigidity can only decrease under a field homomorphism (Section 1.3). -/
theorem rigidity_map_le {m n F L : Type*} [Finite m] [Fintype n] [Field F] [Field L]
    (φ : F →+* L) (A : Matrix m n F) (r : ℕ) :
    rigidity (A.map φ) r ≤ rigidity A r :=
  PaperLib.Matrix.rigidity_map_le φ A r

/-- Invariance of matrix rigidity under field extensions of an algebraically closed field
(Section 1.3). -/
theorem rigidity_map_eq_of_isAlgClosed {m n K L : Type*} [Finite m] [Fintype n]
    [Field K] [IsAlgClosed K] [Field L] (φ : K →+* L) (A : Matrix m n K) (r : ℕ) :
    rigidity (A.map φ) r = rigidity A r :=
  PaperLib.Matrix.rigidity_map_eq_of_isAlgClosed φ A r

/-- **Definition 1.5 (Row–column rigidity)**: $R_{\mathbb{F}}^{rc}(A, r)$ is the minimal $t \in
\mathbb{N}$ for which there exists a matrix $Z$ with $\mathrm{rank}(A - Z) \le r$ and at most $t$
nonzero entries in every row and every column. -/
noncomputable abbrev rowColumnRigidity {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    (A : Matrix m n F) (r : ℕ) : ℕ :=
  PaperLib.Matrix.rowColumnRigidity A r

/-- Existence of a perturbation `Z` realizing `rowColumnRigidity A r`. -/
theorem exists_rowColumnRigidity_witness {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    (A : Matrix m n F) (r : ℕ) :
    ∃ Z : Matrix m n F, (A - Z).rank ≤ r ∧ maxRowColSupport Z ≤ rowColumnRigidity A r :=
  PaperLib.Matrix.exists_maxRowColSupport_le_rowColumnRigidity A r

/-- Upper bound on `rowColumnRigidity A r` from any matrix `Z` with `(A - Z).rank ≤ r`. -/
theorem rowColumnRigidity_le_of_rank_le {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    {A : Matrix m n F} {r : ℕ} {Z : Matrix m n F} (hZ : (A - Z).rank ≤ r) :
    rowColumnRigidity A r ≤ maxRowColSupport Z :=
  PaperLib.Matrix.rowColumnRigidity_le_of_rank_le hZ

/-- `rowColumnRigidity A` is antitone in the target rank `r`. -/
theorem rowColumnRigidity_anti {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    (A : Matrix m n F) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    rowColumnRigidity A r₂ ≤ rowColumnRigidity A r₁ :=
  PaperLib.Matrix.rowColumnRigidity_anti A hr

/-- If `A.rank ≤ r`, then `rowColumnRigidity A r = 0`. -/
theorem rowColumnRigidity_eq_zero_of_rank_le {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    {A : Matrix m n F} {r : ℕ} (hA : A.rank ≤ r) : rowColumnRigidity A r = 0 :=
  PaperLib.Matrix.rowColumnRigidity_eq_zero_of_rank_le hA

/-- Trivial upper bound `rowColumnRigidity A r ≤ max (Fintype.card n) (Fintype.card m)`. -/
theorem rowColumnRigidity_le_card {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    (A : Matrix m n F) (r : ℕ) :
    rowColumnRigidity A r ≤ max (Fintype.card n) (Fintype.card m) :=
  PaperLib.Matrix.rowColumnRigidity_le_card A r

/-- Transposition invariance of `rowColumnRigidity`. -/
theorem rowColumnRigidity_transpose {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    (A : Matrix m n F) (r : ℕ) : rowColumnRigidity Aᵀ r = rowColumnRigidity A r :=
  PaperLib.Matrix.rowColumnRigidity_transpose A r

/-- Reindexing invariance of `rowColumnRigidity`. -/
theorem rowColumnRigidity_reindex {m n m' n' F : Type*} [Fintype m] [Fintype n]
    [Fintype m'] [Fintype n'] [Field F] (em : m ≃ m') (en : n ≃ n')
    (A : Matrix m n F) (r : ℕ) :
    rowColumnRigidity (_root_.Matrix.reindex em en A) r = rowColumnRigidity A r :=
  PaperLib.Matrix.rowColumnRigidity_reindex em en A r

/-- Scalar multiplication does not increase `rowColumnRigidity`. -/
theorem rowColumnRigidity_smul_le {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    (c : F) (A : Matrix m n F) (r : ℕ) :
    rowColumnRigidity (c • A) r ≤ rowColumnRigidity A r :=
  PaperLib.Matrix.rowColumnRigidity_smul_le c A r

/-- Comparison between Valiant rigidity and row–column rigidity (Section 1.2):
$R_{\mathbb{F}}(A, r) \le |m| \cdot R_{\mathbb{F}}^{rc}(A, r)$. -/
theorem rigidity_le_card_mul_rowColumnRigidity {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    (A : Matrix m n F) (r : ℕ) :
    rigidity A r ≤ Fintype.card m * rowColumnRigidity A r :=
  PaperLib.Matrix.rigidity_le_card_mul_rowColumnRigidity A r

end RigidityDefs

/-! ### 3. Valiant-rigidity and strict versus absolute non-rigidity (Eq. (1) and Section 1.3) -/

section ValiantRigid

/-- **Valiant-rigid sequence** (Eq. (1)): a sequence $A_k \in \mathbb{F}^{d_k \times d_k}$ is
Valiant-rigid over $\mathbb{F}$ if there exists $\varepsilon > 0$ such that for all sufficiently
large $k$, $R_{\mathbb{F}}(A_k, \lfloor d_k / \log\log d_k \rfloor) \ge d_k^{1 + \varepsilon}$. -/
abbrev IsValiantRigidSeq {F : Type*} [Field F] (d : ℕ → ℕ)
    (A : ∀ k : ℕ, Matrix (Fin (d k)) (Fin (d k)) F) : Prop :=
  PaperLib.Matrix.IsValiantRigidSeq d A

/-- A family $\mathcal{F}$ of square matrices over $\mathbb{F}$ is **not Valiant-rigid** (strictly
over $\mathbb{F}$) if no subsequence of matrices in $\mathcal{F}$ of strictly increasing order is
Valiant-rigid over $\mathbb{F}$. -/
abbrev IsNotValiantRigidFamily {F : Type*} [Field F]
    (𝓕 : Set (Σ n : ℕ, Matrix (Fin n) (Fin n) F)) : Prop :=
  PaperLib.Matrix.IsNotValiantRigidFamily 𝓕

/-- A family $\mathcal{F}$ of square matrices over $\mathbb{F}$ is **not absolutely Valiant-rigid**
(Section 1.3) if it is not Valiant-rigid after base change to `AlgebraicClosure F`. -/
abbrev IsNotAbsolutelyValiantRigidFamily {F : Type*} [Field F]
    (𝓕 : Set (Σ n : ℕ, Matrix (Fin n) (Fin n) F)) : Prop :=
  PaperLib.Matrix.IsNotAbsolutelyValiantRigidFamily 𝓕

/-- Strict Valiant non-rigidity implies absolute Valiant non-rigidity (Section 1.3). -/
theorem isNotAbsolutelyValiantRigidFamily_of_strict {F : Type*} [Field F]
    {𝓕 : Set (Σ n : ℕ, Matrix (Fin n) (Fin n) F)} (h : IsNotValiantRigidFamily 𝓕) :
    IsNotAbsolutelyValiantRigidFamily 𝓕 :=
  PaperLib.Matrix.IsNotValiantRigidFamily.isNotAbsolutelyValiantRigidFamily h

end ValiantRigid

/-! ### 4. Product and Kronecker product rigidity bounds (Lemmas 1.10 and 6.4) -/

section ProductBounds

/-- **Lemma 1.10** (`\label{lem:rigidity-prod}`): Row–column rigidity is submultiplicative under
matrix products:
$R_{\mathbb{F}}^{rc}(A \cdot B, r +
  s) \le R_{\mathbb{F}}^{rc}(A, r) \cdot R_{\mathbb{F}}^{rc}(B, s)$. -/
theorem rowColumnRigidity_mul_le {m n p F : Type*} [Fintype m] [Fintype n] [Fintype p] [Field F]
    (A : Matrix m n F) (B : Matrix n p F) (r s : ℕ) :
    rowColumnRigidity (A * B) (r + s) ≤ rowColumnRigidity A r * rowColumnRigidity B s :=
  PaperLib.Matrix.rowColumnRigidity_mul_le A B r s

/-- **Lemma 6.4** (`\label{lem:ten-prod-bound}`, Dvir–Liu Lemma 4.9): Row–column rigidity bound
for binary Kronecker products:
$R_{\mathbb{F}}^{rc}(A \otimes B, r_a |p| + r_b |m|)
\le R_{\mathbb{F}}^{rc}(A, r_a) \cdot R_{\mathbb{F}}^{rc}(B, r_b)$. -/
theorem rowColumnRigidity_kronecker_le {m n p q F : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Field F]
    (A : Matrix m n F) (B : Matrix p q F) (ra rb : ℕ) :
    rowColumnRigidity (A ⊗ₖ B) (ra * Fintype.card p + rb * Fintype.card m) ≤
      rowColumnRigidity A ra * rowColumnRigidity B rb :=
  PaperLib.Matrix.rowColumnRigidity_kronecker_le A B ra rb

end ProductBounds

/-! ### 5. Permutation and monomial matrices (Section 1.5) -/

section Monomial

/-- A square matrix `P : Matrix n n R` is a **permutation matrix** (Section 1.5) if there exists a
permutation `σ : Equiv.Perm n` with `P i j = 1` when `i = σ j` and `0` otherwise. -/
abbrev IsPermMatrix {n R : Type*} [Zero R] [One R] (P : Matrix n n R) : Prop :=
  PaperLib.Matrix.IsPermMatrix P

/-- A matrix `P : Matrix m n R` is a **monomial matrix** (Section 1.5) if every row and every column
has at most one nonzero entry. -/
abbrev IsMonomialMatrix {m n R : Type*} [Fintype m] [Fintype n] [Zero R]
    (P : Matrix m n R) : Prop :=
  PaperLib.Matrix.IsMonomialMatrix P

/-- The identity matrix is a permutation matrix. -/
theorem isPermMatrix_one {n R : Type*} [DecidableEq n] [Zero R] [One R] :
    IsPermMatrix (1 : Matrix n n R) :=
  PaperLib.Matrix.isPermMatrix_one

/-- The identity matrix is a monomial matrix. -/
theorem isMonomialMatrix_one {n R : Type*} [Fintype n] [DecidableEq n] [Zero R] [One R] :
    IsMonomialMatrix (1 : Matrix n n R) :=
  PaperLib.Matrix.isMonomialMatrix_one

/-- Every monomial matrix has zero-rank row–column rigidity at most `1` (Section 1.5). -/
theorem rowColumnRigidity_zero_le_one_of_isMonomialMatrix {m n F : Type*} [Fintype m] [Fintype n]
    [Field F] {P : Matrix m n F} (hP : IsMonomialMatrix P) :
    rowColumnRigidity P 0 ≤ 1 :=
  PaperLib.Matrix.rowColumnRigidity_zero_le_one_of_isMonomialMatrix hP

/-- Left multiplication by a monomial matrix does not increase row–column rigidity (Section 1.5). -/
theorem rowColumnRigidity_mul_monomial_left {m n p F : Type*} [Fintype m] [Fintype n] [Fintype p]
    [Field F] {P : Matrix m n F} (hP : IsMonomialMatrix P) (A : Matrix n p F) (r : ℕ) :
    rowColumnRigidity (P * A) r ≤ rowColumnRigidity A r :=
  PaperLib.Matrix.rowColumnRigidity_mul_monomial_left hP A r

/-- Right multiplication by a monomial matrix does not increase row–column rigidity
(Section 1.5). -/
theorem rowColumnRigidity_mul_monomial_right {m n p F : Type*} [Fintype m] [Fintype n] [Fintype p]
    [Field F] (A : Matrix m n F) {P : Matrix n p F} (hP : IsMonomialMatrix P) (r : ℕ) :
    rowColumnRigidity (A * P) r ≤ rowColumnRigidity A r :=
  PaperLib.Matrix.rowColumnRigidity_mul_monomial_right A hP r

/-- Left multiplication by a permutation matrix preserves row–column rigidity (Section 1.5). -/
theorem rowColumnRigidity_mul_perm_left {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    {P : Matrix m m F} (hP : IsPermMatrix P) (A : Matrix m n F) (r : ℕ) :
    rowColumnRigidity (P * A) r = rowColumnRigidity A r :=
  PaperLib.Matrix.rowColumnRigidity_mul_perm_left hP A r

/-- Right multiplication by a permutation matrix preserves row–column rigidity (Section 1.5). -/
theorem rowColumnRigidity_mul_perm_right {m n F : Type*} [Fintype m] [Fintype n] [Field F]
    (A : Matrix m n F) {P : Matrix n n F} (hP : IsPermMatrix P) (r : ℕ) :
    rowColumnRigidity (A * P) r = rowColumnRigidity A r :=
  PaperLib.Matrix.rowColumnRigidity_mul_perm_right A hP r

end Monomial

end Papers.arxiv_2103_05631
