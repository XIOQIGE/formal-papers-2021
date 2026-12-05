module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Verma, Mark Lewis, Gary Kochenberger,
   "Efficient QUBO transformation for Higher Degree Pseudo Boolean Functions", arXiv:2107.11695,
   https://arxiv.org/abs/2107.11695. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# QUBO Matrices and Rosenberg Cubic-to-Quadratic Quadratization

Formalization of the QUBO maximization framework and Rosenberg's cubic-to-quadratic
quadratization penalty theory from Section 1 and Section 2 of Verma, Lewis, and Kochenberger,
*Efficient QUBO transformation for Higher Degree Pseudo Boolean Functions* (`arXiv:2107.11695`).

## Main declarations

- `Papers.arxiv_2107_11695.quboMaxObj`, `Papers.arxiv_2107_11695.IsQUBOMaxSol`:
  QUBO maximization objective $c + x^T Q x$ built on `Optimization.Qubo.quboObj` and
  `UnitCommitment.IsBinaryVec`, upper-triangularization `upperTriangularize`, and existence of
  binary maximizers.
- `Papers.arxiv_2107_11695.rosenbergPenalty`: the Rosenberg quadratization penalty
  $p(x, y, z) = xy - 2xz - 2yz + 3z$, its exact $\{0, 1, 3\}$ value set on $\{0, 1\}^3$,
  nonnegativity, vanishing characterization $p(x, y, z) = 0 \iff z = xy$, and discrepancy bound
  $|xy - z| \le p(x, y, z)$.
- `Papers.arxiv_2107_11695.CubicTerm`, `Papers.arxiv_2107_11695.PairCoverAssignment`,
  `Papers.arxiv_2107_11695.exactPenaltyBound`, `Papers.arxiv_2107_11695.rosenbergObj`:
  cubic pseudo-Boolean polynomials, pair-cover assignments on `Sym2 ι`, the exact penalty
  threshold $M_{\mathrm{true}}$, and the Rosenberg quadratization optimality theorem.

## Source correspondence

- Section 1 (``): QUBO maximization $\max x^T Q x$ and Rosenberg penalty term
  $-M(x_i x_j - 2 x_i y_{ij} - 2 x_j y_{ij} + 3 y_{ij})$.
- Section 2 (``, Eq. `\eqref{uqp}`): cubic-to-quadratic transformation using
  auxiliary variables $Y$ and Rosenberg quadratization.

## Formalization Notes

None in this module; see `PenaltyBound.lean` and `README.md#formalization-notes` for
discrepancies in Section 3 (Lemma 1 and Equation (3)).
-/

@[expose] public section

namespace Papers.arxiv_2107_11695

open scoped Matrix
open PaperLib

/-! ### QUBO Maximization and Upper-Triangular Matrix Representation -/

section QuboMax

variable {ι : Type*} [Fintype ι]

/-- QUBO maximization objective `x ↦ c + xᵀ Q x` on `ℝ^ι`, defined via
`Optimization.Qubo.quboObj`. -/
def quboMaxObj (Q : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) : ℝ :=
  c + Optimization.Qubo.quboObj Q 0 0 x

/-- Definitional unfolding of `quboMaxObj`. -/
lemma quboMaxObj_def (Q : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    quboMaxObj Q c x = c + Optimization.Qubo.quboObj Q 0 0 x := rfl

/-- Evaluation lemma for `quboMaxObj`. -/
@[simp, grind =]
lemma quboMaxObj_apply (Q : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    quboMaxObj Q c x = c + x ⬝ᵥ Q *ᵥ x := by
  simp [quboMaxObj]

/-- Double-sum coordinate expansion `c + ∑ i, ∑ j, Q i j * x i * x j` of `quboMaxObj`. -/
theorem quboMaxObj_eq_sum (Q : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    quboMaxObj Q c x = c + ∑ i, ∑ j, Q i j * x i * x j := by
  rw [quboMaxObj_def, Optimization.Qubo.quboObj_eq_sum]
  simp

/-- Predicate asserting that `x` is a global binary maximizer of `c + xᵀ Q x` over `{0, 1}^ι`. -/
def IsQUBOMaxSol (Q : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) : Prop :=
  UnitCommitment.IsBinaryVec x ∧
    ∀ x', UnitCommitment.IsBinaryVec x' → quboMaxObj Q c x' ≤ quboMaxObj Q c x

/-- Definitional unfolding of `IsQUBOMaxSol`. -/
lemma isQUBOMaxSol_def (Q : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    IsQUBOMaxSol Q c x = (UnitCommitment.IsBinaryVec x ∧
      ∀ x', UnitCommitment.IsBinaryVec x' → quboMaxObj Q c x' ≤ quboMaxObj Q c x) := rfl

/-- Characterization of `IsQUBOMaxSol`. -/
@[simp, grind =]
lemma isQUBOMaxSol_iff (Q : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    IsQUBOMaxSol Q c x ↔ UnitCommitment.IsBinaryVec x ∧
      ∀ x', UnitCommitment.IsBinaryVec x' → quboMaxObj Q c x' ≤ quboMaxObj Q c x := Iff.rfl

/-- Maximizing `c + xᵀ Q x` over `{0, 1}^ι` is equivalent to minimizing `xᵀ (-Q) x - c` via
`Optimization.Qubo.IsQUBOMinSol`. -/
theorem isQUBOMaxSol_iff_isQUBOMinSol_neg (Q : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    IsQUBOMaxSol Q c x ↔ Optimization.Qubo.IsQUBOMinSol (-Q) 0 (-c) x := by
  rw [isQUBOMaxSol_iff, Optimization.Qubo.isQUBOMinSol_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun x' ↦ forall_congr' fun _ ↦ ?_
  simp only [quboMaxObj_apply, Optimization.Qubo.quboObj_apply, Matrix.neg_mulVec, dotProduct_neg,
    zero_dotProduct, add_zero]
  rw [← neg_le_neg_iff]
  constructor <;> intro h <;> linarith

/-- Every finite-dimensional QUBO maximization problem admits a binary global maximizer. -/
theorem exists_isQUBOMaxSol (Q : Matrix ι ι ℝ) (c : ℝ) : ∃ x, IsQUBOMaxSol Q c x := by
  obtain ⟨x, hx⟩ := Optimization.Qubo.exists_isQUBOMinSol (-Q) 0 (-c)
  exact ⟨x, (isQUBOMaxSol_iff_isQUBOMinSol_neg Q c x).mpr hx⟩

/-- Fold any `n × n` matrix `M` into its equivalent upper-triangular QUBO matrix by combining
off-diagonal pairs `(i, j)` and `(j, i)` into entry `(i, j)` for `i < j`. -/
def upperTriangularize {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i < j then M i j + M j i else if i = j then M i i else 0

/-- Entries strictly below the main diagonal of `upperTriangularize M` are zero. -/
theorem upperTriangularize_eq_zero_of_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {i j : Fin n} (hij : j < i) : upperTriangularize M i j = 0 := by
  simp [upperTriangularize, not_lt_of_gt hij, ne_of_gt hij]

/-- On binary vectors `x ∈ {0, 1}^n`, `upperTriangularize M` defines the exact same QUBO
objective as `M`. -/
theorem quboMaxObj_upperTriangularize_eq_of_isBinaryVec {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) {x : Fin n → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) :
    quboMaxObj (upperTriangularize M) c x = quboMaxObj M c x := by
  rw [quboMaxObj_eq_sum, quboMaxObj_eq_sum]
  congr 1
  have hdiag : ∀ i : Fin n, M i i * x i * x i = M i i * x i := fun i ↦ by
    have hsq := hx.sq_eq i
    calc
      M i i * x i * x i = M i i * (x i ^ 2) := by ring
      _ = M i i * x i := by rw [hsq]
  have h1 : (∑ i : Fin n, ∑ j : Fin n, upperTriangularize M i j * x i * x j) =
      (∑ i : Fin n, M i i * x i) +
        ∑ i : Fin n, ∑ j : Fin n, if i < j then (M i j + M j i) * x i * x j else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hself : upperTriangularize M i i * x i * x i = M i i * x i := by
      simp [upperTriangularize, hdiag i]
    rw [hself]
    congr 1
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hlt_self : (if i < i then (M i i + M i i) * x i * x i else 0) = 0 := by simp
    rw [hlt_self, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    by_cases hlt : i < j
    · simp [upperTriangularize, hlt]
    · simp [upperTriangularize, hlt, hne]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, M i j * x i * x j) =
      (∑ i : Fin n, M i i * x i) +
        ∑ i : Fin n, ∑ j : Fin n, if i < j then (M i j + M j i) * x i * x j else 0 := by
    have hsplit : ∀ i : Fin n, (∑ j : Fin n, M i j * x i * x j) =
        M i i * x i +
          ((∑ j : Fin n, if i < j then M i j * x i * x j else 0) +
          (∑ j : Fin n, if j < i then M i j * x i * x j else 0)) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i]
      congr 1
      have hlt1 : (∑ j : Fin n, if i < j then M i j * x i * x j else 0) =
          ∑ j ∈ Finset.univ.erase i, if i < j then M i j * x i * x j else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp
      have hlt2 : (∑ j : Fin n, if j < i then M i j * x i * x j else 0) =
          ∑ j ∈ Finset.univ.erase i, if j < i then M i j * x i * x j else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp
      rw [hlt1, hlt2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · simp [hlt, lt_asymm hlt]
      · exact False.elim (hne rfl)
      · simp [hgt, lt_asymm hgt]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then M i j * x i * x j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then M j i * x i * x j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> ring
    rw [hswap]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [h1, h2]

end QuboMax

/-! ### Rosenberg Quadratization Penalty Function -/

section RosenbergPenalty

/-- The Rosenberg quadratization penalty `p(x, y, z) = x * y - 2 * x * z - 2 * y * z + 3 * z`
enforcing the quadratic substitution `z = x * y` on binary variables. -/
def rosenbergPenalty (x y z : ℝ) : ℝ :=
  x * y - 2 * x * z - 2 * y * z + 3 * z

/-- Definitional unfolding of `rosenbergPenalty`. -/
lemma rosenbergPenalty_def (x y z : ℝ) :
    rosenbergPenalty x y z = x * y - 2 * x * z - 2 * y * z + 3 * z := rfl

/-- Evaluation lemma for `rosenbergPenalty`. -/
@[simp, grind =]
lemma rosenbergPenalty_apply (x y z : ℝ) :
    rosenbergPenalty x y z = x * y - 2 * x * z - 2 * y * z + 3 * z := rfl

/-- Symmetry of `rosenbergPenalty` in its first two arguments. -/
lemma rosenbergPenalty_comm (x y z : ℝ) :
    rosenbergPenalty y x z = rosenbergPenalty x y z := by
  simp only [rosenbergPenalty_def]; ring

/-- Truth-table value `rosenbergPenalty 0 0 0 = 0`. -/
lemma rosenbergPenalty_zero_zero_zero : rosenbergPenalty 0 0 0 = 0 := by norm_num
/-- Truth-table value `rosenbergPenalty 0 0 1 = 3`. -/
lemma rosenbergPenalty_zero_zero_one : rosenbergPenalty 0 0 1 = 3 := by norm_num
/-- Truth-table value `rosenbergPenalty 0 1 0 = 0`. -/
lemma rosenbergPenalty_zero_one_zero : rosenbergPenalty 0 1 0 = 0 := by norm_num
/-- Truth-table value `rosenbergPenalty 0 1 1 = 1`. -/
lemma rosenbergPenalty_zero_one_one : rosenbergPenalty 0 1 1 = 1 := by norm_num
/-- Truth-table value `rosenbergPenalty 1 0 0 = 0`. -/
lemma rosenbergPenalty_one_zero_zero : rosenbergPenalty 1 0 0 = 0 := by norm_num
/-- Truth-table value `rosenbergPenalty 1 0 1 = 1`. -/
lemma rosenbergPenalty_one_zero_one : rosenbergPenalty 1 0 1 = 1 := by norm_num
/-- Truth-table value `rosenbergPenalty 1 1 0 = 1`. -/
lemma rosenbergPenalty_one_one_zero : rosenbergPenalty 1 1 0 = 1 := by norm_num
/-- Truth-table value `rosenbergPenalty 1 1 1 = 0`. -/
lemma rosenbergPenalty_one_one_one : rosenbergPenalty 1 1 1 = 0 := by norm_num

/-- On `{0, 1}^3`, `rosenbergPenalty x y z` only takes values in `{0, 1, 3}`. -/
theorem rosenbergPenalty_mem_values {x y z : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1) :
    rosenbergPenalty x y z ∈ ({0, 1, 3} : Set ℝ) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, rosenbergPenalty_apply] <;> norm_num

/-- On `{0, 1}^3`, `rosenbergPenalty x y z` is always nonnegative. -/
theorem rosenbergPenalty_nonneg {x y z : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1) :
    0 ≤ rosenbergPenalty x y z := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num

/-- On `{0, 1}^3`, `rosenbergPenalty x y z = 0` if and only if `z = x * y`. -/
theorem rosenbergPenalty_eq_zero_iff {x y z : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1) :
    rosenbergPenalty x y z = 0 ↔ z = x * y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num

/-- Whenever `z ≠ x * y` on `{0, 1}^3`, `rosenbergPenalty x y z` is at least `1`. -/
theorem one_le_rosenbergPenalty_of_ne {x y z : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1) (hne : z ≠ x * y) :
    1 ≤ rosenbergPenalty x y z := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
    simp_all <;> norm_num

/-- On `{0, 1}^3`, the absolute substitution error `|x * y - z|` never exceeds
`rosenbergPenalty x y z`. -/
theorem abs_sub_mul_le_rosenbergPenalty {x y z : ℝ}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1) :
    |x * y - z| ≤ rosenbergPenalty x y z := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num

end RosenbergPenalty

/-! ### Cubic Pseudo-Boolean Polynomials and Pair-Cover Quadratization -/

section CubicQuadratization

/-- A multilinear cubic monomial `x_i * x_j * x_k` on three distinct variables in `ι`. -/
@[ext]
structure CubicTerm (ι : Type*) where
  /-- First variable index. -/
  i : ι
  /-- Second variable index. -/
  j : ι
  /-- Third variable index. -/
  k : ι
  /-- Distinctness of the first and second variables. -/
  hij : i ≠ j
  /-- Distinctness of the first and third variables. -/
  hik : i ≠ k
  /-- Distinctness of the second and third variables. -/
  hjk : j ≠ k

/-- Evaluate a cubic monomial `x_i * x_j * x_k` at `x : ι → ℝ`. -/
def CubicTerm.eval {ι : Type*} (t : CubicTerm ι) (x : ι → ℝ) : ℝ :=
  x t.i * x t.j * x t.k

/-- Definitional unfolding of `CubicTerm.eval`. -/
lemma CubicTerm.eval_def {ι : Type*} (t : CubicTerm ι) (x : ι → ℝ) :
    t.eval x = x t.i * x t.j * x t.k := rfl

/-- Evaluation lemma for `CubicTerm.eval`. -/
@[simp, grind =]
lemma CubicTerm.eval_apply {ι : Type*} (t : CubicTerm ι) (x : ι → ℝ) :
    t.eval x = x t.i * x t.j * x t.k := rfl

/-- Product `x u * x v` of the two variables in an unordered pair `p = s(u, v) : Sym2 ι`. -/
def pairProd {ι : Type*} (p : Sym2 ι) (x : ι → ℝ) : ℝ :=
  Sym2.lift ⟨fun u v ↦ x u * x v, fun u v ↦ mul_comm (x u) (x v)⟩ p

/-- Evaluation of `pairProd` on `s(u, v)`. -/
@[simp, grind =]
lemma pairProd_mk {ι : Type*} (u v : ι) (x : ι → ℝ) :
    pairProd s(u, v) x = x u * x v := rfl

/-- Rosenberg penalty `rosenbergPenalty (x u) (x v) z` on an unordered pair `p = s(u, v)`. -/
def pairRosenbergPenalty {ι : Type*} (p : Sym2 ι) (x : ι → ℝ) (z : ℝ) : ℝ :=
  Sym2.lift ⟨fun u v ↦ rosenbergPenalty (x u) (x v) z,
    fun u v ↦ (rosenbergPenalty_comm (x u) (x v) z).symm⟩ p

/-- Evaluation of `pairRosenbergPenalty` on `s(u, v)`. -/
@[simp, grind =]
lemma pairRosenbergPenalty_mk {ι : Type*} (u v : ι) (x : ι → ℝ) (z : ℝ) :
    pairRosenbergPenalty s(u, v) x z = rosenbergPenalty (x u) (x v) z := rfl

/-- On binary vectors `(x, y)`, `pairRosenbergPenalty p x (y p)` is nonnegative. -/
theorem pairRosenbergPenalty_nonneg {ι : Type*} (p : Sym2 ι) {x : ι → ℝ} {z : ℝ}
    (hx : UnitCommitment.IsBinaryVec x) (hz : z = 0 ∨ z = 1) :
    0 ≤ pairRosenbergPenalty p x z := by
  induction p using Sym2.ind with
  | _ u v =>
    exact rosenbergPenalty_nonneg
      ((UnitCommitment.isBinaryVec_iff x).mp hx u)
      ((UnitCommitment.isBinaryVec_iff x).mp hx v) hz

/-- On binary vectors `(x, y)`, `pairRosenbergPenalty p x (y p) = 0 ↔ y p = pairProd p x`. -/
theorem pairRosenbergPenalty_eq_zero_iff {ι : Type*} (p : Sym2 ι) {x : ι → ℝ} {z : ℝ}
    (hx : UnitCommitment.IsBinaryVec x) (hz : z = 0 ∨ z = 1) :
    pairRosenbergPenalty p x z = 0 ↔ z = pairProd p x := by
  induction p using Sym2.ind with
  | _ u v =>
    exact rosenbergPenalty_eq_zero_iff
      ((UnitCommitment.isBinaryVec_iff x).mp hx u)
      ((UnitCommitment.isBinaryVec_iff x).mp hx v) hz

/-- On binary vectors `(x, y)`, `|pairProd p x - z| ≤ pairRosenbergPenalty p x z`. -/
theorem abs_sub_pairProd_le_pairRosenbergPenalty {ι : Type*} (p : Sym2 ι) {x : ι → ℝ} {z : ℝ}
    (hx : UnitCommitment.IsBinaryVec x) (hz : z = 0 ∨ z = 1) :
    |pairProd p x - z| ≤ pairRosenbergPenalty p x z := by
  induction p using Sym2.ind with
  | _ u v =>
    exact abs_sub_mul_le_rosenbergPenalty
      ((UnitCommitment.isBinaryVec_iff x).mp hx u)
      ((UnitCommitment.isBinaryVec_iff x).mp hx v) hz

/-- A valid pair-cover assignment for a family of cubic terms `terms : τ → CubicTerm ι`,
selecting a finite set of auxiliary variable pairs `pairs : Finset (Sym2 ι)` and decomposing
each cubic term `terms t` as `pairProd (assign t) x * x (thirdVar t)`. -/
structure PairCoverAssignment (ι τ : Type*) (terms : τ → CubicTerm ι) where
  /-- Set of auxiliary variable pairs introduced for quadratization. -/
  pairs : Finset (Sym2 ι)
  /-- Every auxiliary pair consists of two distinct variables. -/
  nonDiag : ∀ p ∈ pairs, ¬ p.IsDiag
  /-- Chosen auxiliary pair covering each cubic term. -/
  assign : τ → Sym2 ι
  /-- Each assigned pair belongs to `pairs`. -/
  assign_mem : ∀ t, assign t ∈ pairs
  /-- Remaining linear variable in each cubic term after substituting `assign t`. -/
  thirdVar : τ → ι
  /-- The remaining variable is disjoint from the assigned pair. -/
  thirdVar_notMem : ∀ t, thirdVar t ∉ assign t
  /-- Exact algebraic factorization of `terms t` into `pairProd (assign t) x * x (thirdVar t)`. -/
  eval_eq : ∀ (t : τ) (x : ι → ℝ), (terms t).eval x = pairProd (assign t) x * x (thirdVar t)

/-- Cubic pseudo-Boolean objective `quadPart x + ∑ t, coeff t * (terms t).eval x`. -/
def cubicObj {ι τ : Type*} [Fintype τ] (quadPart : (ι → ℝ) → ℝ)
    (terms : τ → CubicTerm ι) (coeff : τ → ℝ) (x : ι → ℝ) : ℝ :=
  quadPart x + ∑ t, coeff t * (terms t).eval x

/-- Definitional unfolding of `cubicObj`. -/
lemma cubicObj_def {ι τ : Type*} [Fintype τ] (quadPart : (ι → ℝ) → ℝ)
    (terms : τ → CubicTerm ι) (coeff : τ → ℝ) (x : ι → ℝ) :
    cubicObj quadPart terms coeff x = quadPart x + ∑ t, coeff t * (terms t).eval x := rfl

/-- Rosenberg-quadratized objective with auxiliary variables `y : Sym2 ι → ℝ` and penalty
coefficient `M : ℝ`, corresponding to Equation `(1)` of `arXiv:2107.11695`. -/
def rosenbergObj {ι τ : Type*} [Fintype τ] (quadPart : (ι → ℝ) → ℝ)
    (terms : τ → CubicTerm ι) (coeff : τ → ℝ)
    (C : PairCoverAssignment ι τ terms) (M : ℝ) (x : ι → ℝ) (y : Sym2 ι → ℝ) : ℝ :=
  quadPart x + ∑ t, coeff t * (y (C.assign t) * x (C.thirdVar t)) -
    M * ∑ p ∈ C.pairs, pairRosenbergPenalty p x (y p)

/-- Definitional unfolding of `rosenbergObj`. -/
lemma rosenbergObj_def {ι τ : Type*} [Fintype τ] (quadPart : (ι → ℝ) → ℝ)
    (terms : τ → CubicTerm ι) (coeff : τ → ℝ)
    (C : PairCoverAssignment ι τ terms) (M : ℝ) (x : ι → ℝ) (y : Sym2 ι → ℝ) :
    rosenbergObj quadPart terms coeff C M x y =
      quadPart x + ∑ t, coeff t * (y (C.assign t) * x (C.thirdVar t)) -
        M * ∑ p ∈ C.pairs, pairRosenbergPenalty p x (y p) := rfl

/-- Total positive coefficient weight of cubic terms assigned to pair `p`. -/
noncomputable def posPairWeight {ι τ : Type*} [Fintype τ] {terms : τ → CubicTerm ι}
    (C : PairCoverAssignment ι τ terms) (coeff : τ → ℝ) (p : Sym2 ι) : ℝ := by
  classical exact ∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), max (coeff t) 0

/-- Definitional unfolding of `posPairWeight`. -/
lemma posPairWeight_def {ι τ : Type*} [Fintype τ] {terms : τ → CubicTerm ι}
    (C : PairCoverAssignment ι τ terms) (coeff : τ → ℝ) (p : Sym2 ι) :
    posPairWeight C coeff p =
      by classical exact ∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), max (coeff t) 0 := rfl

/-- Total negative coefficient magnitude of cubic terms assigned to pair `p`. -/
noncomputable def negPairWeight {ι τ : Type*} [Fintype τ] {terms : τ → CubicTerm ι}
    (C : PairCoverAssignment ι τ terms) (coeff : τ → ℝ) (p : Sym2 ι) : ℝ := by
  classical exact ∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), max (-coeff t) 0

/-- Definitional unfolding of `negPairWeight`. -/
lemma negPairWeight_def {ι τ : Type*} [Fintype τ] {terms : τ → CubicTerm ι}
    (C : PairCoverAssignment ι τ terms) (coeff : τ → ℝ) (p : Sym2 ι) :
    negPairWeight C coeff p =
      by classical exact ∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), max (-coeff t) 0 := rfl

/-- Per-pair penalty threshold `max (posPairWeight p) (negPairWeight p)`. -/
noncomputable def pairPenaltyThreshold {ι τ : Type*} [Fintype τ] {terms : τ → CubicTerm ι}
    (C : PairCoverAssignment ι τ terms) (coeff : τ → ℝ) (p : Sym2 ι) : ℝ :=
  max (posPairWeight C coeff p) (negPairWeight C coeff p)

/-- Definitional unfolding of `pairPenaltyThreshold`. -/
lemma pairPenaltyThreshold_def {ι τ : Type*} [Fintype τ] {terms : τ → CubicTerm ι}
    (C : PairCoverAssignment ι τ terms) (coeff : τ → ℝ) (p : Sym2 ι) :
    pairPenaltyThreshold C coeff p =
      max (posPairWeight C coeff p) (negPairWeight C coeff p) := rfl

/-- `pairPenaltyThreshold` is always nonnegative. -/
theorem pairPenaltyThreshold_nonneg {ι τ : Type*} [Fintype τ] {terms : τ → CubicTerm ι}
    (C : PairCoverAssignment ι τ terms) (coeff : τ → ℝ) (p : Sym2 ι) :
    0 ≤ pairPenaltyThreshold C coeff p := by
  unfold pairPenaltyThreshold posPairWeight
  exact le_max_of_le_left (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)

/-- Exact minimum valid Rosenberg penalty coefficient
`M_true = max_{p ∈ C.pairs} pairPenaltyThreshold C coeff p` (`0` when `C.pairs = ∅`). -/
noncomputable def exactPenaltyBound {ι τ : Type*} [Fintype τ] {terms : τ → CubicTerm ι}
    (C : PairCoverAssignment ι τ terms) (coeff : τ → ℝ) : ℝ :=
  C.pairs.fold max 0 (pairPenaltyThreshold C coeff)

/-- Definitional unfolding of `exactPenaltyBound`. -/
lemma exactPenaltyBound_def {ι τ : Type*} [Fintype τ] {terms : τ → CubicTerm ι}
    (C : PairCoverAssignment ι τ terms) (coeff : τ → ℝ) :
    exactPenaltyBound C coeff = C.pairs.fold max 0 (pairPenaltyThreshold C coeff) := rfl

/-- `exactPenaltyBound` is always nonnegative. -/
theorem exactPenaltyBound_nonneg {ι τ : Type*} [Fintype τ] {terms : τ → CubicTerm ι}
    (C : PairCoverAssignment ι τ terms) (coeff : τ → ℝ) :
    0 ≤ exactPenaltyBound C coeff := by
  classical
  unfold exactPenaltyBound
  generalize C.pairs = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

/-- For every `p ∈ C.pairs`, `pairPenaltyThreshold C coeff p ≤ exactPenaltyBound C coeff`. -/
theorem pairPenaltyThreshold_le_exactPenaltyBound {ι τ : Type*} [Fintype τ]
    {terms : τ → CubicTerm ι} (C : PairCoverAssignment ι τ terms) (coeff : τ → ℝ)
    {p : Sym2 ι} (hp : p ∈ C.pairs) :
    pairPenaltyThreshold C coeff p ≤ exactPenaltyBound C coeff := by
  classical
  unfold exactPenaltyBound
  generalize C.pairs = S at hp ⊢
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty p hp)
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hp with rfl | hps
    · exact le_max_left _ _
    · exact (ih hps).trans (le_max_right _ _)

/-- Exact difference identity between `rosenbergObj` and `cubicObj`, decomposed fiberwise over
auxiliary pairs `p ∈ C.pairs`. -/
theorem rosenbergObj_sub_cubicObj_eq {ι τ : Type*} [Fintype τ] (quadPart : (ι → ℝ) → ℝ)
    (terms : τ → CubicTerm ι) (coeff : τ → ℝ)
    (C : PairCoverAssignment ι τ terms) (M : ℝ) (x : ι → ℝ) (y : Sym2 ι → ℝ) :
    rosenbergObj quadPart terms coeff C M x y - cubicObj quadPart terms coeff x =
      ∑ p ∈ C.pairs,
        ((y p - pairProd p x) *
            (by
              classical
              exact ∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p),
                coeff t * x (C.thirdVar t)) -
          M * pairRosenbergPenalty p x (y p)) := by
  classical
  rw [rosenbergObj_def, cubicObj_def]
  have hdiff : (∑ t : τ, coeff t * (y (C.assign t) * x (C.thirdVar t))) -
      (∑ t : τ, coeff t * (terms t).eval x) =
      ∑ p ∈ C.pairs, (y p - pairProd p x) *
        ∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), coeff t * x (C.thirdVar t) := by
    rw [← Finset.sum_sub_distrib]
    have hfiber : ∀ f : τ → ℝ, (∑ t : τ, f t) =
        ∑ p ∈ C.pairs, ∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), f t := by
      intro f
      rw [← Finset.sum_biUnion]
      · congr 1
        ext t
        simp [C.assign_mem t]
      · intro p _ q _ hpq
        dsimp only [Function.onFun]
        rw [Finset.disjoint_filter]
        intro t _ hp hq
        exact hpq (hp.symm.trans hq)
    rw [hfiber]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hass : C.assign t = p := (Finset.mem_filter.mp ht).2
    rw [C.eval_eq t x, hass]
    ring
  calc
    (quadPart x + ∑ t, coeff t * (y (C.assign t) * x (C.thirdVar t)) -
        M * ∑ p ∈ C.pairs, pairRosenbergPenalty p x (y p)) -
      (quadPart x + ∑ t, coeff t * (terms t).eval x)
        = ((∑ t, coeff t * (y (C.assign t) * x (C.thirdVar t))) -
            (∑ t, coeff t * (terms t).eval x)) -
          M * ∑ p ∈ C.pairs, pairRosenbergPenalty p x (y p) := by ring
    _ = (∑ p ∈ C.pairs, (y p - pairProd p x) *
          ∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), coeff t * x (C.thirdVar t)) -
        ∑ p ∈ C.pairs, M * pairRosenbergPenalty p x (y p) := by
          rw [hdiff, Finset.mul_sum]
    _ = ∑ p ∈ C.pairs,
          ((y p - pairProd p x) *
              ∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), coeff t * x (C.thirdVar t) -
            M * pairRosenbergPenalty p x (y p)) := by
          rw [← Finset.sum_sub_distrib]

/-- When `x` is binary and every auxiliary variable satisfies `y p = pairProd p x`,
`rosenbergObj` equals `cubicObj` for any penalty `M`. -/
theorem rosenbergObj_eq_cubicObj_of_eq {ι τ : Type*} [Fintype τ] (quadPart : (ι → ℝ) → ℝ)
    (terms : τ → CubicTerm ι) (coeff : τ → ℝ)
    (C : PairCoverAssignment ι τ terms) (M : ℝ) {x : ι → ℝ} {y : Sym2 ι → ℝ}
    (hx : UnitCommitment.IsBinaryVec x)
    (hy : ∀ p ∈ C.pairs, y p = pairProd p x) :
    rosenbergObj quadPart terms coeff C M x y = cubicObj quadPart terms coeff x := by
  rw [rosenbergObj_def, cubicObj_def]
  have hpen : ∑ p ∈ C.pairs, pairRosenbergPenalty p x (y p) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [hy p hp]
    induction p using Sym2.ind with
    | _ u v =>
      simp only [pairRosenbergPenalty_mk, pairProd_mk, rosenbergPenalty_apply]
      have hu : x u ^ 2 = x u := hx.sq_eq u
      have hv : x v ^ 2 = x v := hx.sq_eq v
      calc
        x u * x v - 2 * x u * (x u * x v) - 2 * x v * (x u * x v) + 3 * (x u * x v)
            = 4 * (x u * x v) - 2 * (x u ^ 2) * x v - 2 * x u * (x v ^ 2) := by ring
        _ = 4 * (x u * x v) - 2 * x u * x v - 2 * x u * x v := by rw [hu, hv]
        _ = 0 := by ring
  have hsum : (∑ t : τ, coeff t * (y (C.assign t) * x (C.thirdVar t))) =
      ∑ t : τ, coeff t * (terms t).eval x := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hy (C.assign t) (C.assign_mem t), C.eval_eq t x]
  rw [hpen, hsum]
  ring

/-- **Rosenberg Quadratization Upper-Bound Theorem**: whenever `M ≥ exactPenaltyBound C coeff`
and `(x, y)` are binary vectors, `rosenbergObj` is bounded above by `cubicObj`. -/
theorem rosenbergObj_le_cubicObj_of_ge {ι τ : Type*} [Fintype τ] (quadPart : (ι → ℝ) → ℝ)
    (terms : τ → CubicTerm ι) (coeff : τ → ℝ)
    (C : PairCoverAssignment ι τ terms) {M : ℝ} (hM : exactPenaltyBound C coeff ≤ M)
    {x : ι → ℝ} {y : Sym2 ι → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) (hy : UnitCommitment.IsBinaryVec y) :
    rosenbergObj quadPart terms coeff C M x y ≤ cubicObj quadPart terms coeff x := by
  classical
  rw [← sub_nonpos, rosenbergObj_sub_cubicObj_eq]
  refine Finset.sum_nonpos fun p hp ↦ ?_
  rw [sub_nonpos]
  have hyp : y p = 0 ∨ y p = 1 := (UnitCommitment.isBinaryVec_iff y).mp hy p
  have hpen_nonneg : 0 ≤ pairRosenbergPenalty p x (y p) :=
    pairRosenbergPenalty_nonneg p hx hyp
  have hthresh : pairPenaltyThreshold C coeff p ≤ M :=
    (pairPenaltyThreshold_le_exactPenaltyBound C coeff hp).trans hM
  by_cases heq : y p = pairProd p x
  · rw [heq, sub_self, zero_mul]
    exact mul_nonneg ((exactPenaltyBound_nonneg C coeff).trans hM) (heq ▸ hpen_nonneg)
  · have habs : |pairProd p x - y p| ≤ pairRosenbergPenalty p x (y p) :=
      abs_sub_pairProd_le_pairRosenbergPenalty p hx hyp
    have hsum_abs :
        |∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), coeff t * x (C.thirdVar t)| ≤
          pairPenaltyThreshold C coeff p := by
      have hx_bounds : ∀ t : τ, 0 ≤ x (C.thirdVar t) ∧ x (C.thirdVar t) ≤ 1 := fun t ↦
        ⟨hx.nonneg (C.thirdVar t), hx.le_one (C.thirdVar t)⟩
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have hneg : -(∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p),
            coeff t * x (C.thirdVar t)) ≤ negPairWeight C coeff p := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun t _ ↦ ?_
          have h1 : -(coeff t * x (C.thirdVar t)) = (-coeff t) * x (C.thirdVar t) := by ring
          rw [h1]
          calc
            (-coeff t) * x (C.thirdVar t) ≤ max (-coeff t) 0 * x (C.thirdVar t) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (hx_bounds t).1
            _ ≤ max (-coeff t) 0 * 1 :=
              mul_le_mul_of_nonneg_left (hx_bounds t).2 (le_max_right _ _)
            _ = max (-coeff t) 0 := mul_one _
        have hle_max : negPairWeight C coeff p ≤ pairPenaltyThreshold C coeff p :=
          le_max_right _ _
        linarith
      · have hpos : (∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p),
            coeff t * x (C.thirdVar t)) ≤ posPairWeight C coeff p := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          calc
            coeff t * x (C.thirdVar t) ≤ max (coeff t) 0 * x (C.thirdVar t) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (hx_bounds t).1
            _ ≤ max (coeff t) 0 * 1 :=
              mul_le_mul_of_nonneg_left (hx_bounds t).2 (le_max_right _ _)
            _ = max (coeff t) 0 := mul_one _
        exact hpos.trans (le_max_left _ _)
    have hprod_le :
        (y p - pairProd p x) *
            (∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), coeff t * x (C.thirdVar t)) ≤
          pairRosenbergPenalty p x (y p) * pairPenaltyThreshold C coeff p := by
      calc
        (y p - pairProd p x) *
            (∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), coeff t * x (C.thirdVar t))
            ≤ |(y p - pairProd p x) *
                (∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p),
                  coeff t * x (C.thirdVar t))| := le_abs_self _
        _ = |pairProd p x - y p| *
              |∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p),
                coeff t * x (C.thirdVar t)| := by rw [abs_mul, abs_sub_comm]
        _ ≤ pairRosenbergPenalty p x (y p) * pairPenaltyThreshold C coeff p :=
              mul_le_mul habs hsum_abs (abs_nonneg _) hpen_nonneg
    calc
      (y p - pairProd p x) *
          (∑ t ∈ Finset.univ.filter (fun t ↦ C.assign t = p), coeff t * x (C.thirdVar t))
          ≤ pairRosenbergPenalty p x (y p) * pairPenaltyThreshold C coeff p := hprod_le
      _ ≤ pairRosenbergPenalty p x (y p) * M :=
          mul_le_mul_of_nonneg_left hthresh hpen_nonneg
      _ = M * pairRosenbergPenalty p x (y p) := mul_comm _ _

/-- **Strict Penalty Optimality Equivalence**: when `M > exactPenaltyBound C coeff`, `(x, y)`
is a binary global maximizer of `rosenbergObj` if and only if `y p = pairProd p x` on `C.pairs`
and `x` is a binary global maximizer of `cubicObj`. -/
theorem isMax_rosenbergObj_iff_of_gt {ι τ : Type*} [Fintype τ] (quadPart : (ι → ℝ) → ℝ)
    (terms : τ → CubicTerm ι) (coeff : τ → ℝ)
    (C : PairCoverAssignment ι τ terms) {M : ℝ} (hM : exactPenaltyBound C coeff < M)
    {x : ι → ℝ} {y : Sym2 ι → ℝ}
    (hx : UnitCommitment.IsBinaryVec x) (hy : UnitCommitment.IsBinaryVec y) :
    (∀ x' y', UnitCommitment.IsBinaryVec x' → UnitCommitment.IsBinaryVec y' →
        rosenbergObj quadPart terms coeff C M x' y' ≤
          rosenbergObj quadPart terms coeff C M x y) ↔
      (∀ p ∈ C.pairs, y p = pairProd p x) ∧
        (∀ x', UnitCommitment.IsBinaryVec x' →
          cubicObj quadPart terms coeff x' ≤ cubicObj quadPart terms coeff x) := by
  let yCan : Sym2 ι → ℝ := fun p ↦ pairProd p x
  have hyCan : UnitCommitment.IsBinaryVec yCan := by
    rw [UnitCommitment.isBinaryVec_iff]
    intro p
    induction p using Sym2.ind with
    | _ u v =>
      rcases (UnitCommitment.isBinaryVec_iff x).mp hx u with hu | hu <;>
        rcases (UnitCommitment.isBinaryVec_iff x).mp hx v with hv | hv <;>
        simp [yCan, hu, hv]
  constructor
  · intro hmax
    have hge_can : rosenbergObj quadPart terms coeff C M x yCan ≤
        rosenbergObj quadPart terms coeff C M x y :=
      hmax x yCan hx hyCan
    have hcan_eq : rosenbergObj quadPart terms coeff C M x yCan =
        cubicObj quadPart terms coeff x :=
      rosenbergObj_eq_cubicObj_of_eq quadPart terms coeff C M hx fun _ _ ↦ rfl
    have hle_M' : rosenbergObj quadPart terms coeff C (exactPenaltyBound C coeff) x y ≤
        cubicObj quadPart terms coeff x :=
      rosenbergObj_le_cubicObj_of_ge quadPart terms coeff C le_rfl hx hy
    have hpen_eq : (M - exactPenaltyBound C coeff) *
        ∑ p ∈ C.pairs, pairRosenbergPenalty p x (y p) ≤ 0 := by
      have hdiff : rosenbergObj quadPart terms coeff C (exactPenaltyBound C coeff) x y -
          rosenbergObj quadPart terms coeff C M x y =
          (M - exactPenaltyBound C coeff) * ∑ p ∈ C.pairs, pairRosenbergPenalty p x (y p) := by
        simp only [rosenbergObj_def]; ring
      linarith
    have hsum_nonpos : ∑ p ∈ C.pairs, pairRosenbergPenalty p x (y p) ≤ 0 :=
      nonpos_of_mul_nonpos_right hpen_eq (sub_pos.mpr hM)
    have hsum_nonneg : 0 ≤ ∑ p ∈ C.pairs, pairRosenbergPenalty p x (y p) :=
      Finset.sum_nonneg fun p _ ↦
        pairRosenbergPenalty_nonneg p hx ((UnitCommitment.isBinaryVec_iff y).mp hy p)
    have hsum_zero : ∑ p ∈ C.pairs, pairRosenbergPenalty p x (y p) = 0 :=
      le_antisymm hsum_nonpos hsum_nonneg
    have hfeq : ∀ p ∈ C.pairs, y p = pairProd p x := by
      intro p hp
      have hp_zero : pairRosenbergPenalty p x (y p) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦
          pairRosenbergPenalty_nonneg q hx ((UnitCommitment.isBinaryVec_iff y).mp hy q)).mp
          hsum_zero p hp
      exact (pairRosenbergPenalty_eq_zero_iff p hx
        ((UnitCommitment.isBinaryVec_iff y).mp hy p)).mp hp_zero
    refine ⟨hfeq, fun x' hx' ↦ ?_⟩
    let y' : Sym2 ι → ℝ := fun p ↦ pairProd p x'
    have hy' : UnitCommitment.IsBinaryVec y' := by
      rw [UnitCommitment.isBinaryVec_iff]
      intro p
      induction p using Sym2.ind with
      | _ u v =>
        rcases (UnitCommitment.isBinaryVec_iff x').mp hx' u with hu | hu <;>
          rcases (UnitCommitment.isBinaryVec_iff x').mp hx' v with hv | hv <;>
          simp [y', hu, hv]
    have h1 := hmax x' y' hx' hy'
    rw [rosenbergObj_eq_cubicObj_of_eq quadPart terms coeff C M hx' fun _ _ ↦ rfl,
      rosenbergObj_eq_cubicObj_of_eq quadPart terms coeff C M hx hfeq] at h1
    exact h1
  · rintro ⟨hfeq, hxmax⟩ x' y' hx' hy'
    calc
      rosenbergObj quadPart terms coeff C M x' y' ≤ cubicObj quadPart terms coeff x' :=
        rosenbergObj_le_cubicObj_of_ge quadPart terms coeff C (le_of_lt hM) hx' hy'
      _ ≤ cubicObj quadPart terms coeff x := hxmax x' hx'
      _ = rosenbergObj quadPart terms coeff C M x y :=
        (rosenbergObj_eq_cubicObj_of_eq quadPart terms coeff C M hx hfeq).symm

end CubicQuadratization

end Papers.arxiv_2107_11695
