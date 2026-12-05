module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabien Le Floc'h, "Entropy of
   Mersenne-Twisters", arXiv:2101.11350, https://arxiv.org/abs/2101.11350. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Core Definitions for "Entropy of Mersenne-Twisters"

This module defines the core mathematical objects studied in Fabien Le Floc'h,
*"Entropy of Mersenne-Twisters"* (`arXiv:2101.11350`):

## Main definitions

- `Papers.arxiv_2101_11350.F2LinearGenerator`: an $\mathbb{F}_2$-linear pseudo-random number
  generator with $k$-bit state transition matrix $B$ and $w \times k$ output matrix $C$
  (Section 2, `main.tex:85-93`).
- `Papers.arxiv_2101_11350.kolmogorovEntropy`: the Kolmogorov entropy
  $h = -\sum_{|\lambda_k| < 1} \ln |\lambda_k|$ of a complex transition matrix
  (Section 2, Eq. (1), `main.tex:76-78`), together with `kolmogorovEntropyPerBit`
  (Section 3, `main.tex:225`).
- `Papers.arxiv_2101_11350.twistedGFSRMatrix`: the $nw \times nw$ block state transition matrix
  of a twisted GFSR generator (Appendix A, `main.tex:309-319`).
- `Papers.arxiv_2101_11350.mtMatrixA`, `mtSwapMatrix`, `mtMatrixS`, `mtMatrixB`: the companion
  twist matrix $A$, block-swap permutation matrix, rotated twist block $S$, and
  $(nw - r) \times (nw - r)$ state transition matrix $B$ of a Mersenne-Twister generator
  (Section 2, `main.tex:103-128`; Appendix B, `main.tex:405-432`).
- `Papers.arxiv_2101_11350.mt19937ParamA`, `mt19937MatrixB`: the concrete MT19937 parameters
  $(n, m, w, r) = (624, 397, 32, 31)$ and twist vector $\texttt{0x9908B0DF}$
  (Section 2, `main.tex:111, 128`; Appendix B, `main.tex:415, 432`).
- `Papers.arxiv_2101_11350.hammingMovingAverage`: the moving average $\gamma_{n,p}$ of output
  Hamming weights over $p$ steps starting at step $n$ (Section 4, Eq. (4), `main.tex:261-263`).
-/

public section

namespace Papers.arxiv_2101_11350

open Matrix Polynomial

/-! ### $\mathbb{F}_2$-linear generators -/

/-- An $\mathbb{F}_2$-linear pseudo-random number generator with $k$-bit internal state,
$w$-bit output words, state transition matrix $B \in M_k(\mathbb{F}_2)$, and output
transformation matrix $C \in M_{w \times k}(\mathbb{F}_2)$ (Section 2, `main.tex:85-93`). -/
@[ext]
structure F2LinearGenerator (k w : ℕ) where
  /-- State transition matrix $B \in M_k(\mathbb{F}_2)$ updating
  $\mathbf{x}_i = B \mathbf{x}_{i-1}$. -/
  transition : Matrix (Fin k) (Fin k) (ZMod 2)
  /-- Output transformation matrix $C \in M_{w \times k}(\mathbb{F}_2)$ producing
  $\mathbf{y}_i = C \mathbf{x}_i$. -/
  output : Matrix (Fin w) (Fin k) (ZMod 2)

namespace F2LinearGenerator

variable {k w : ℕ}

/-- The $i$-th internal state vector $\mathbf{x}_i = B^i \mathbf{x}_0 \in \mathbb{F}_2^k$
starting from initial state `x₀`. -/
def stateSeq (G : F2LinearGenerator k w) (x₀ : Fin k → ZMod 2) (i : ℕ) : Fin k → ZMod 2 :=
  (G.transition ^ i).mulVec x₀

/-- The $i$-th output vector $\mathbf{y}_i = C \mathbf{x}_i \in \mathbb{F}_2^w$ starting from
initial state `x₀`. -/
def outputSeq (G : F2LinearGenerator k w) (x₀ : Fin k → ZMod 2) (i : ℕ) : Fin w → ZMod 2 :=
  G.output.mulVec (G.stateSeq x₀ i)

@[simp]
theorem stateSeq_zero (G : F2LinearGenerator k w) (x₀ : Fin k → ZMod 2) :
    G.stateSeq x₀ 0 = x₀ := by
  simp [stateSeq]

@[simp]
theorem stateSeq_succ (G : F2LinearGenerator k w) (x₀ : Fin k → ZMod 2) (i : ℕ) :
    G.stateSeq x₀ (i + 1) = G.transition.mulVec (G.stateSeq x₀ i) := by
  simp [stateSeq, pow_succ', Matrix.mulVec_mulVec]

/-- One step of `stateSeq` applies `G.transition` directly. -/
theorem stateSeq_one (G : F2LinearGenerator k w) (x₀ : Fin k → ZMod 2) :
    G.stateSeq x₀ 1 = G.transition.mulVec x₀ := by
  simp

/-- The $i$-th output equals `G.output` applied to the $i$-th state vector. -/
theorem outputSeq_eq (G : F2LinearGenerator k w) (x₀ : Fin k → ZMod 2) (i : ℕ) :
    G.outputSeq x₀ i = G.output.mulVec (G.stateSeq x₀ i) := by
  rfl

/-- Applying one transition step to the $j$-th standard basis state recovers the $j$-th column
of the transition matrix (Section 2, `main.tex:139`; Algorithms 1–2). -/
theorem stateSeq_one_single (G : F2LinearGenerator k w) (j i : Fin k) :
    G.stateSeq (Pi.single j 1) 1 i = G.transition i j := by
  simp [Matrix.mulVec_single]

end F2LinearGenerator

/-! ### Kolmogorov entropy of a transition matrix -/

/-- The Kolmogorov entropy $h(B) = -\sum_{k : |\lambda_k| < 1} \ln |\lambda_k|$ of a complex
state transition matrix $B$, summed over eigenvalues counted with algebraic multiplicity as roots
of the characteristic polynomial (Section 2, Eq. (1), `main.tex:76-78`). -/
noncomputable def kolmogorovEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) : ℝ :=
  -((B.charpoly.roots.map (fun z : ℂ ↦ Real.log (min 1 ‖z‖))).sum)

/-- Entropy per output bit $h(B) / w$ for a generator producing $w$-bit words per state update
(Section 3, `main.tex:225`, Table 1). -/
noncomputable def kolmogorovEntropyPerBit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (w : ℕ) : ℝ :=
  kolmogorovEntropy B / (w : ℝ)

/-- Expression of `kolmogorovEntropy` as a sum over all characteristic polynomial roots using
`min 1 ‖z‖`. -/
theorem kolmogorovEntropy_eq_neg_sum_log_min {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) :
    kolmogorovEntropy B =
      -((B.charpoly.roots.map (fun z : ℂ ↦ Real.log (min 1 ‖z‖))).sum) := by
  rfl

/-- Equivalent filtered-sum form matching Equation (1) (`main.tex:77`) literally:
$h(B) = -\sum_{\lambda : |\lambda| < 1} \ln |\lambda|$. -/
theorem kolmogorovEntropy_eq_neg_sum_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) [DecidablePred (fun z : ℂ ↦ ‖z‖ < 1)] :
    kolmogorovEntropy B =
      -((B.charpoly.roots.filter (fun z : ℂ ↦ ‖z‖ < 1)).map
        (fun z : ℂ ↦ Real.log ‖z‖)).sum := by
  unfold kolmogorovEntropy
  congr 1
  induction B.charpoly.roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : ‖a‖ < 1
    · rw [Multiset.filter_cons_of_pos s ha, Multiset.map_cons, Multiset.map_cons,
        Multiset.sum_cons, Multiset.sum_cons, ih, min_eq_right ha.le]
    · rw [Multiset.filter_cons_of_neg s ha, Multiset.map_cons, Multiset.sum_cons, ih,
        min_eq_left (not_lt.mp ha), Real.log_one, zero_add]

/-- Relation between `kolmogorovEntropyPerBit` and `kolmogorovEntropy`. -/
theorem kolmogorovEntropyPerBit_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (w : ℕ) :
    kolmogorovEntropyPerBit B w = kolmogorovEntropy B / (w : ℝ) := by
  rfl

/-! ### Block-swap permutation -/

/-- The permutation of `Fin (a + b)` swapping the initial block of size `a` with the trailing
block of size `b`: indices `i < a` map to `b + i`, and `a ≤ i` map to `i - a`. -/
def blockSwapPerm (a b : ℕ) : Equiv.Perm (Fin (a + b)) where
  toFun i :=
    if h : i.val < a then ⟨b + i.val, by omega⟩ else ⟨i.val - a, by omega⟩
  invFun j :=
    if h : j.val < b then ⟨a + j.val, by omega⟩ else ⟨j.val - b, by omega⟩
  left_inv i := by
    ext
    by_cases h : i.val < a
    · simp only [dite_eq_left h, show ¬(b + i.val < b) by omega, ↓reduceDIte]
      omega
    · simp only [dite_eq_right h, show i.val - a < b by omega, ↓reduceDIte]
      omega
  right_inv j := by
    ext
    by_cases h : j.val < b
    · simp only [dite_eq_left h, show ¬(a + j.val < a) by omega, ↓reduceDIte]
      omega
    · simp only [dite_eq_right h, show j.val - b < a by omega, ↓reduceDIte]
      omega

/-- Action of `blockSwapPerm` on indices in the initial block `i < a`. -/
theorem blockSwapPerm_apply_of_lt {a b : ℕ} {i : Fin (a + b)} (hi : i.val < a) :
    (blockSwapPerm a b i).val = b + i.val := by
  simp [blockSwapPerm, hi]

/-- Action of `blockSwapPerm` on indices in the trailing block `a ≤ i`. -/
theorem blockSwapPerm_apply_of_le {a b : ℕ} {i : Fin (a + b)} (hi : a ≤ i.val) :
    (blockSwapPerm a b i).val = i.val - a := by
  simp [blockSwapPerm, not_lt.mpr hi]

/-- The permutation of `Fin w` swapping the first `r` indices with the last `w - r` indices,
representing the block matrix $\begin{pmatrix} 0 & I_r \\ I_{w-r} & 0 \end{pmatrix}$. -/
def mtSwapPerm (w r : ℕ) (hr : r ≤ w) : Equiv.Perm (Fin w) :=
  (finCongr (Nat.add_sub_of_le hr)).symm.trans
    ((blockSwapPerm r (w - r)).trans (finCongr (Nat.add_sub_of_le hr)))

/-- Action of `mtSwapPerm` on indices `i < r`. -/
theorem mtSwapPerm_apply_of_lt {w r : ℕ} (hr : r ≤ w) {i : Fin w} (hi : i.val < r) :
    (mtSwapPerm w r hr i).val = w - r + i.val := by
  simp [mtSwapPerm, blockSwapPerm, hi]

/-- Action of `mtSwapPerm` on indices `r ≤ i`. -/
theorem mtSwapPerm_apply_of_le {w r : ℕ} (hr : r ≤ w) {i : Fin w} (hi : r ≤ i.val) :
    (mtSwapPerm w r hr i).val = i.val - r := by
  simp [mtSwapPerm, blockSwapPerm, not_lt.mpr hi]

/-! ### Twisted GFSR and Mersenne-Twister transition matrices -/

private lemma sub_mul_lt_of_lt_mul {n w i : ℕ} (hi : i < n * w) (h1 : (n - 1) * w ≤ i) :
    i - (n - 1) * w < w := by
  have hn : 1 ≤ n := by
    by_contra hn0
    have : n = 0 := by omega
    subst this
    simp at hi
  have hmul : (n - 1) * w + w = n * w := by
    calc (n - 1) * w + w = (n - 1 + 1) * w := by rw [Nat.add_one_mul]
      _ = n * w := by rw [Nat.sub_add_cancel hn]
  omega

/-- The $(nw \times nw)$ state transition matrix $B$ of a twisted GFSR generator with block count
`n`, middle offset `m`, word size `w`, and twist block $S \in M_w(R)$
(Appendix A, `main.tex:309-319`). -/
def twistedGFSRMatrix {R : Type*} [Semiring R] {w : ℕ} (n m : ℕ)
    (S : Matrix (Fin w) (Fin w) R) : Matrix (Fin (n * w)) (Fin (n * w)) R :=
  Matrix.of fun i j ↦
    (if i.val + w = j.val then 1 else 0) +
    (if j.val < w ∧ i.val = (n - 1 - m) * w + j.val then 1 else 0) +
    (if h1 : (n - 1) * w ≤ i.val then
      if h2 : j.val < w then
        S ⟨i.val - (n - 1) * w, sub_mul_lt_of_lt_mul i.isLt h1⟩ ⟨j.val, h2⟩
      else 0
    else 0)

/-- Entry of `twistedGFSRMatrix` in columns `w ≤ j`: strictly the superdiagonal shift block. -/
theorem twistedGFSRMatrix_apply_col_ge {R : Type*} [Semiring R] {w : ℕ} (n m : ℕ)
    (S : Matrix (Fin w) (Fin w) R) {i j : Fin (n * w)} (hj : w ≤ j.val) :
    twistedGFSRMatrix n m S i j = if i.val + w = j.val then 1 else 0 := by
  have hj' : ¬(j.val < w) := not_lt.mpr hj
  simp [twistedGFSRMatrix, hj']

/-- Entry of `twistedGFSRMatrix` in the first `w` columns and first `(n - 1) * w` rows. -/
theorem twistedGFSRMatrix_apply_top_left {R : Type*} [Semiring R] {w : ℕ} (n m : ℕ)
    (S : Matrix (Fin w) (Fin w) R) {i j : Fin (n * w)}
    (hi : i.val < (n - 1) * w) (hj : j.val < w) :
    twistedGFSRMatrix n m S i j = if i.val = (n - 1 - m) * w + j.val then 1 else 0 := by
  have h1 : ¬((n - 1) * w ≤ i.val) := not_le.mpr hi
  have h2 : i.val + w ≠ j.val := by omega
  simp [twistedGFSRMatrix, h1, h2, hj]

/-- Entry of `twistedGFSRMatrix` in the first `w` columns and last `w` rows. -/
theorem twistedGFSRMatrix_apply_bot_left {R : Type*} [Semiring R] {w : ℕ} (n m : ℕ)
    (S : Matrix (Fin w) (Fin w) R) {i j : Fin (n * w)} {p q : Fin w}
    (hi : i.val = (n - 1) * w + p.val) (hj : j.val = q.val) :
    twistedGFSRMatrix n m S i j =
      (if i.val = (n - 1 - m) * w + j.val then 1 else 0) + S p q := by
  have h1 : (n - 1) * w ≤ i.val := by omega
  have h2 : j.val < w := by omega
  have h3 : i.val + w ≠ j.val := by omega
  have hp : (⟨i.val - (n - 1) * w, sub_mul_lt_of_lt_mul i.isLt h1⟩ : Fin w) = p := by
    apply Fin.ext; dsimp; omega
  have hq : (⟨j.val, h2⟩ : Fin w) = q := by
    apply Fin.ext; dsimp; omega
  simp [twistedGFSRMatrix, h1, h2, h3, hp, hq]

/-- The companion matrix $A \in M_w(R)$ of the Mersenne-Twister twist transformation for vector
`a : Fin w → R` representing $(a_0, \dots, a_{w-1})$, with superdiagonal $1$'s and bottom row
$(a_{w-1}, a_{w-2}, \dots, a_0)$ (Section 2, `main.tex:120-127`; Appendix B, `main.tex:424-431`).
-/
def mtMatrixA {R : Type*} [Semiring R] {w : ℕ} (a : Fin w → R) :
    Matrix (Fin w) (Fin w) R :=
  Matrix.of fun i j ↦
    if i.val + 1 < w then
      if i.val + 1 = j.val then 1 else 0
    else
      a ⟨w - 1 - j.val, by omega⟩

/-- Entry of `mtMatrixA` on any row `i < w - 1`. -/
theorem mtMatrixA_apply_of_lt {R : Type*} [Semiring R] {w : ℕ} (a : Fin w → R)
    {i : Fin w} (hi : i.val + 1 < w) (j : Fin w) :
    mtMatrixA a i j = if i.val + 1 = j.val then 1 else 0 := by
  simp [mtMatrixA, hi]

/-- Entry of `mtMatrixA` on the bottom row `i = w - 1`. -/
theorem mtMatrixA_apply_last {R : Type*} [Semiring R] {w : ℕ} (a : Fin w → R)
    {i : Fin w} (hi : i.val + 1 = w) (j : Fin w) :
    mtMatrixA a i j = a ⟨w - 1 - j.val, by omega⟩ := by
  simp [mtMatrixA, hi]

/-- The $w \times w$ block-swap permutation matrix
$\begin{pmatrix} 0 & I_r \\ I_{w-r} & 0 \end{pmatrix}$ over a semiring `R`
(Section 2, `main.tex:113-116`; Appendix B, `main.tex:417-420`). -/
def mtSwapMatrix (R : Type*) [Semiring R] (w r : ℕ) : Matrix (Fin w) (Fin w) R :=
  Matrix.of fun i j ↦
    if (i.val < r ∧ j.val = w - r + i.val) ∨ (r ≤ i.val ∧ j.val = i.val - r) then 1 else 0

/-- The block-swap matrix `mtSwapMatrix` equals the row-permutation matrix of `mtSwapPerm`. -/
theorem mtSwapMatrix_eq_submatrix_one {R : Type*} [Semiring R] {w r : ℕ} (hr : r ≤ w) :
    mtSwapMatrix R w r = (1 : Matrix (Fin w) (Fin w) R).submatrix (mtSwapPerm w r hr) id := by
  ext i j
  simp only [mtSwapMatrix, Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  by_cases hi : i.val < r
  · have hval : (mtSwapPerm w r hr i).val = w - r + i.val := mtSwapPerm_apply_of_lt hr hi
    have hiff : mtSwapPerm w r hr i = j ↔ j.val = w - r + i.val := by
      rw [Fin.ext_iff, hval, eq_comm]
    simp [hi, not_le.mpr hi, hiff]
  · have hle : r ≤ i.val := not_lt.mp hi
    have hval : (mtSwapPerm w r hr i).val = i.val - r := mtSwapPerm_apply_of_le hr hle
    have hiff : mtSwapPerm w r hr i = j ↔ j.val = i.val - r := by
      rw [Fin.ext_iff, hval, eq_comm]
    simp [hi, hle, hiff]

/-- The rotated twist matrix $S = \begin{pmatrix} 0 & I_r \\ I_{w-r} & 0 \end{pmatrix} A$
(Section 2, `main.tex:113-116`; Appendix B, `main.tex:417-420`). -/
def mtMatrixS {R : Type*} [Semiring R] {w : ℕ} (r : ℕ) (a : Fin w → R) :
    Matrix (Fin w) (Fin w) R :=
  mtSwapMatrix R w r * mtMatrixA a

/-- Factorization $S = P_{w,r} A$ of `mtMatrixS`. -/
theorem mtMatrixS_eq_mul {R : Type*} [Semiring R] {w : ℕ} (r : ℕ) (a : Fin w → R) :
    mtMatrixS r a = mtSwapMatrix R w r * mtMatrixA a := by
  rfl

/-- Entry evaluation of `mtMatrixS` in terms of `mtMatrixA` and `mtSwapPerm`. -/
theorem mtMatrixS_apply {R : Type*} [Semiring R] {w r : ℕ} (hr : r ≤ w) (a : Fin w → R)
    (i j : Fin w) :
    mtMatrixS r a i j = mtMatrixA a (mtSwapPerm w r hr i) j := by
  rw [mtMatrixS_eq_mul, mtSwapMatrix_eq_submatrix_one hr]
  simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]

/-- The $(nw - r) \times (nw - r)$ Mersenne-Twister state transition matrix $B$ (written as
$B^T$ in Section 2, `main.tex:103-109` and as $B$ in Appendix B, `main.tex:407-413`), with
superdiagonal identity block $I_{(n-1)w - r}$, feedback block $I_w$ starting at row
$(n - 1 - m)w$, and twist block $S$ in the last $w$ rows and first $w$ columns. -/
def mtMatrixB {R : Type*} [Semiring R] {w : ℕ} (n m r : ℕ) (a : Fin w → R) :
    Matrix (Fin (n * w - r)) (Fin (n * w - r)) R :=
  Matrix.of fun i j ↦
    (if i.val + w = j.val then 1 else 0) +
    (if j.val < w ∧ i.val = (n - 1 - m) * w + j.val then 1 else 0) +
    (if h1 : n * w - r - w ≤ i.val then
      if h2 : j.val < w then
        mtMatrixS r a ⟨i.val - (n * w - r - w), by omega⟩ ⟨j.val, h2⟩
      else 0
    else 0)

/-- Entry of `mtMatrixB` in columns `w ≤ j`: strictly the superdiagonal shift block. -/
theorem mtMatrixB_apply_col_ge {R : Type*} [Semiring R] {w : ℕ} (n m r : ℕ) (a : Fin w → R)
    {i j : Fin (n * w - r)} (hj : w ≤ j.val) :
    mtMatrixB n m r a i j = if i.val + w = j.val then 1 else 0 := by
  have hj' : ¬(j.val < w) := not_lt.mpr hj
  simp [mtMatrixB, hj']

/-- Entry of `mtMatrixB` in the first `w` columns and first `n * w - r - w` rows. -/
theorem mtMatrixB_apply_top_left {R : Type*} [Semiring R] {w : ℕ} (n m r : ℕ) (a : Fin w → R)
    {i j : Fin (n * w - r)} (hi : i.val < n * w - r - w) (hj : j.val < w) :
    mtMatrixB n m r a i j = if i.val = (n - 1 - m) * w + j.val then 1 else 0 := by
  have h1 : ¬(n * w ≤ i.val + w + r) := by omega
  have h2 : i.val + w ≠ j.val := by omega
  simp [mtMatrixB, h1, h2, hj]

/-- Entry of `mtMatrixB` in the first `w` columns and last `w` rows. -/
theorem mtMatrixB_apply_bot_left {R : Type*} [Semiring R] {w : ℕ} (n m r : ℕ) (a : Fin w → R)
    {i j : Fin (n * w - r)} {p q : Fin w}
    (hi : i.val = n * w - r - w + p.val) (hj : j.val = q.val) :
    mtMatrixB n m r a i j =
      (if i.val = (n - 1 - m) * w + j.val then 1 else 0) + mtMatrixS r a p q := by
  have h1 : n * w ≤ i.val + w + r := by omega
  have h2 : j.val < w := by omega
  have h3 : i.val + w ≠ j.val := by omega
  have hp : (⟨i.val - (n * w - r - w), by omega⟩ : Fin w) = p := by
    apply Fin.ext; dsimp; omega
  have hq : (⟨j.val, h2⟩ : Fin w) = q := by
    apply Fin.ext; dsimp; omega
  simp [mtMatrixB, h1, h2, h3, hp, hq]

/-! ### Concrete MT19937 parameters -/

/-- The 32-bit MT19937 twist vector $a = (a_{31}, \dots, a_0) = \texttt{0x9908B0DF}$
(Section 2, `main.tex:128`; Appendix B, `main.tex:432`), with `mt19937ParamA i` equal to bit $i$
of `0x9908B0DF`. -/
def mt19937ParamA (R : Type*) [Semiring R] : Fin 32 → R :=
  fun i ↦ if Nat.testBit 0x9908B0DF i.val then 1 else 0

/-- Bit evaluation of the MT19937 twist vector `0x9908B0DF`. -/
theorem mt19937ParamA_apply (R : Type*) [Semiring R] (i : Fin 32) :
    mt19937ParamA R i = if Nat.testBit 0x9908B0DF i.val then 1 else 0 := by
  rfl

/-- The $19937 \times 19937$ state transition matrix of the original 32-bit Mersenne-Twister
MT19937 with parameters $n = 624$, $m = 397$, $w = 32$, $r = 31$, and $a = \texttt{0x9908B0DF}$
(Section 2, `main.tex:103-128`; Appendix B, `main.tex:405-432`). -/
def mt19937MatrixB (R : Type*) [CommRing R] :
    Matrix (Fin (624 * 32 - 31)) (Fin (624 * 32 - 31)) R :=
  mtMatrixB 624 397 31 (mt19937ParamA R)

/-- Identification of `mt19937MatrixB` as `mtMatrixB 624 397 31 (mt19937ParamA R)`. -/
theorem mt19937MatrixB_eq (R : Type*) [CommRing R] :
    mt19937MatrixB R = mtMatrixB 624 397 31 (mt19937ParamA R) := by
  rfl

/-! ### Zeroland Hamming-weight moving average -/

/-- The moving average $\gamma_{n,p} = \frac{1}{pkw} \sum_{i=n}^{n+p-1} \sum_{j=1}^k
H(\mathbf{y}_i^{(j)})$ of output Hamming weights over $p$ iterations starting from iteration $n$
across $k$ initial states producing $w$-bit words (Section 4, Eq. (4), `main.tex:261-263`). -/
noncomputable def hammingMovingAverage {k w : ℕ}
    (y : ℕ → Fin k → (Fin w → ZMod 2)) (n p : ℕ) : ℝ :=
  (∑ i ∈ Finset.Ico n (n + p), ∑ j : Fin k, (hammingNorm (y i j) : ℝ)) /
    ((p : ℝ) * (k : ℝ) * (w : ℝ))

/-- Evaluation of `hammingMovingAverage` as a normalized double sum of Hamming weights. -/
theorem hammingMovingAverage_eq {k w : ℕ}
    (y : ℕ → Fin k → (Fin w → ZMod 2)) (n p : ℕ) :
    hammingMovingAverage y n p =
      (∑ i ∈ Finset.Ico n (n + p), ∑ j : Fin k, (hammingNorm (y i j) : ℝ)) /
        ((p : ℝ) * (k : ℝ) * (w : ℝ)) := by
  rfl

end Papers.arxiv_2101_11350
