module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mario DeFranco, "Verification of the Jacobian Conjecture for d-linear maps in two variables",
arXiv:2111.10739 (v1), https://arxiv.org/abs/2111.10739. Original paper copyright (c) 2021 Mario
DeFranco, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.RingTheory.Jacobian.Birational
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Definitions, Universal Jacobian Expansion, and Fern Weights for $d$-Linear Maps

This module formalizes the foundational objects and combinatorial Jacobian determinant expansion of
Mario DeFranco, *Verification of the Jacobian Conjecture for $d$-linear maps in two variables*
(`arXiv:2111.10739v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_10739.dLinearPoly`, `Papers.arxiv_2111_10739.dLinearMap`,
  `Papers.arxiv_2111_10739.IsDLinearPoly`, `Papers.arxiv_2111_10739.IsDLinearMap`,
  `Papers.arxiv_2111_10739.jacobianMatrix_dLinearPoly_apply`,
  `Papers.arxiv_2111_10739.jacobiMatrixAt_dLinearPoly_apply`: $d$-linear maps and differential
  matrices.
- `Papers.arxiv_2111_10739.CoeffRing`, `Papers.arxiv_2111_10739.aVar`,
  `Papers.arxiv_2111_10739.univMatrix`, `Papers.arxiv_2111_10739.univDLinearPoly`,
  `Papers.arxiv_2111_10739.univDiffMatrix`, `Papers.arxiv_2111_10739.univJacobian`,
  `Papers.arxiv_2111_10739.jacobianIdeal`: universal ring $R = \mathbb{Q}[a_{i,j}]$, universal
  map, and Jacobian ideal $J_{d,n} \trianglelefteq R$.
- `Papers.arxiv_2111_10739.compositions`, `Papers.arxiv_2111_10739.xMonomial`,
  `Papers.arxiv_2111_10739.txExp`, `Papers.arxiv_2111_10739.LevelLabeling`,
  `Papers.arxiv_2111_10739.levelCount`, `Papers.arxiv_2111_10739.levelLabelingsOfComp`,
  `Papers.arxiv_2111_10739.numCycles`, `Papers.arxiv_2111_10739.permLabelWeight`,
  `Papers.arxiv_2111_10739.jacCoeff`, `Papers.arxiv_2111_10739.jacCompCoeff`: weak
  compositions $C(m, n)$, labelings $I(\alpha, k)$, cycle counts, and $J_\alpha$.
- `Papers.arxiv_2111_10739.univJacobian_eq_sum_jacCoeff`,
  `Papers.arxiv_2111_10739.coeff_txExp_univJacobian`,
  `Papers.arxiv_2111_10739.jacCoeff_mem_jacobianIdeal`,
  `Papers.arxiv_2111_10739.jacobianIdeal_eq_span_jacCoeff`,
  `Papers.arxiv_2111_10739.evalMatrix`,
  `Papers.arxiv_2111_10739.det_jacobianMatrix_dLinearPoly_eq_sum`,
  `Papers.arxiv_2111_10739.evalMatrix_eq_zero_of_mem_jacobianIdeal`: Lemma 1 expansion and
  specialization.
- `Papers.arxiv_2111_10739.DRegPlaneTree`, `Papers.arxiv_2111_10739.fernTree`,
  `Papers.arxiv_2111_10739.fernWeight`: rooted $d$-regular plane trees, $\mathrm{fern}_{d,m}$,
  and fern weights.

## Source correspondence

- `arXiv:2111.10739v1`, Section 1 (``), Eq. ``, Definition 1:
  `Papers.arxiv_2111_10739.dLinearPoly`, `Papers.arxiv_2111_10739.dLinearMap`,
  `Papers.arxiv_2111_10739.IsDLinearPoly`, `Papers.arxiv_2111_10739.IsDLinearMap`,
  `Papers.arxiv_2111_10739.univJacobian`, `Papers.arxiv_2111_10739.jacobianIdeal`.
- `arXiv:2111.10739v1`, Section 2 (``), Definition 2, Eqs. ``,
  ``, Lemma ``, and fern weights:
  `Papers.arxiv_2111_10739.compositions`, `Papers.arxiv_2111_10739.levelLabelingsOfComp`,
  `Papers.arxiv_2111_10739.numCycles`, `Papers.arxiv_2111_10739.permLabelWeight`,
  `Papers.arxiv_2111_10739.jacCoeff`, `Papers.arxiv_2111_10739.univJacobian_eq_sum_jacCoeff`,
  `Papers.arxiv_2111_10739.jacobianIdeal_eq_span_jacCoeff`,
  `Papers.arxiv_2111_10739.evalMatrix_eq_zero_of_mem_jacobianIdeal`,
  `Papers.arxiv_2111_10739.DRegPlaneTree`, `Papers.arxiv_2111_10739.fernTree`,
  `Papers.arxiv_2111_10739.fernWeight`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_10739

/-! ### 1. $d$-Linear Polynomial Maps and Their Differential Matrices -/

section DLinearMaps

/-- The $d$-linear polynomial family $f : \mathrm{Fin}\,n \to K[x_0, \dots, x_{n-1}]$ with $i$-th
coordinate $x_i - \left(t \sum_{j} A_{i,j} x_j\right)^d$. -/
noncomputable def dLinearPoly {K : Type*} [CommRing K] (d : ℕ) {n : ℕ} (t : K)
    (A : Matrix (Fin n) (Fin n) K) : Fin n → MvPolynomial (Fin n) K :=
  fun i ↦ MvPolynomial.X i -
    (MvPolynomial.C t * ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ d
/-- Definitional expansion of `Papers.arxiv_2111_10739.dLinearPoly`. -/
theorem dLinearPoly_def {K : Type*} [CommRing K] (d : ℕ) {n : ℕ} (t : K)
    (A : Matrix (Fin n) (Fin n) K) :
    dLinearPoly d t A = fun i ↦ MvPolynomial.X i -
      (MvPolynomial.C t * ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ d := rfl
@[simp, grind =] theorem dLinearPoly_apply {K : Type*} [CommRing K] (d : ℕ) {n : ℕ} (t : K)
    (A : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    dLinearPoly d t A i = MvPolynomial.X i -
      (MvPolynomial.C t * ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ d := rfl
/-- Pointwise $d$-linear map $K^n \to K^n$ induced by evaluating `dLinearPoly d t A`. -/
noncomputable def dLinearMap {K : Type*} [CommRing K] (d : ℕ) {n : ℕ} (t : K)
    (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) : Fin n → K :=
  fun i ↦ MvPolynomial.eval x (dLinearPoly d t A i)
/-- Definitional expansion of `Papers.arxiv_2111_10739.dLinearMap`. -/
theorem dLinearMap_def {K : Type*} [CommRing K] (d : ℕ) {n : ℕ} (t : K)
    (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    dLinearMap d t A x = fun i ↦ MvPolynomial.eval x (dLinearPoly d t A i) := rfl
@[simp, grind =] theorem dLinearMap_apply {K : Type*} [CommRing K] (d : ℕ) {n : ℕ} (t : K)
    (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) (i : Fin n) :
    dLinearMap d t A x i = x i - (t * ∑ j : Fin n, A i j * x j) ^ d := by simp [dLinearMap_def]
/-- Complex $d$-linear polynomial family predicate: $\exists t \neq 0, A$,
$f = \mathrm{dLinearPoly}\,d\,t\,A$. -/
def IsDLinearPoly (d n : ℕ) (f : Fin n → MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ (t : ℂ) (A : Matrix (Fin n) (Fin n) ℂ), t ≠ 0 ∧ f = dLinearPoly d t A
/-- Definitional expansion of `Papers.arxiv_2111_10739.IsDLinearPoly`. -/
theorem isDLinearPoly_def (d n : ℕ) (f : Fin n → MvPolynomial (Fin n) ℂ) :
    IsDLinearPoly d n f ↔
      ∃ (t : ℂ) (A : Matrix (Fin n) (Fin n) ℂ), t ≠ 0 ∧ f = dLinearPoly d t A := Iff.rfl
@[simp, grind =] theorem isDLinearPoly_iff {d n : ℕ} {f : Fin n → MvPolynomial (Fin n) ℂ} :
    IsDLinearPoly d n f ↔
      ∃ (t : ℂ) (A : Matrix (Fin n) (Fin n) ℂ), t ≠ 0 ∧ f = dLinearPoly d t A := Iff.rfl
/-- Complex $d$-linear map predicate: $\exists t \neq 0, A$,
$F = \mathrm{dLinearMap}\,d\,t\,A$. -/
def IsDLinearMap (d n : ℕ) (F : (Fin n → ℂ) → (Fin n → ℂ)) : Prop :=
  ∃ (t : ℂ) (A : Matrix (Fin n) (Fin n) ℂ), t ≠ 0 ∧ F = dLinearMap d t A
/-- Definitional expansion of `Papers.arxiv_2111_10739.IsDLinearMap`. -/
theorem isDLinearMap_def (d n : ℕ) (F : (Fin n → ℂ) → (Fin n → ℂ)) :
    IsDLinearMap d n F ↔
      ∃ (t : ℂ) (A : Matrix (Fin n) (Fin n) ℂ), t ≠ 0 ∧ F = dLinearMap d t A := Iff.rfl
@[simp, grind =] theorem isDLinearMap_iff {d n : ℕ} {F : (Fin n → ℂ) → (Fin n → ℂ)} :
    IsDLinearMap d n F ↔
      ∃ (t : ℂ) (A : Matrix (Fin n) (Fin n) ℂ), t ≠ 0 ∧ F = dLinearMap d t A := Iff.rfl
private lemma pderiv_pow_of_one_le {R σ : Type*} [CommSemiring R] {d : ℕ} (hd : 1 ≤ d)
    (j : σ) (u : MvPolynomial σ R) :
    MvPolynomial.pderiv j (u ^ d) =
      (d : MvPolynomial σ R) * u ^ (d - 1) * MvPolynomial.pderiv j u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd; simp only [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 1 + (m + 1) = (1 + m) + 1 by omega, pow_succ, Derivation.leibniz, ih]
    push_cast; ring
/-- Formal partial-derivative formula for the $(i, j)$-entry of the Jacobian matrix of a $d$-linear
polynomial family (`1 ≤ d`):
$(D(f))_{i,j} = \delta_{i,j} - t d A_{i,j} \left(t \sum_r A_{i,r} x_r\right)^{d-1}$. -/
theorem jacobianMatrix_dLinearPoly_apply {K : Type*} [CommRing K] {d : ℕ} (hd : 1 ≤ d)
    {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    MvPolynomial.jacobianMatrix (dLinearPoly d t A) i j =
      (if i = j then 1 else 0) -
        MvPolynomial.C (t * (d : K) * A i j) *
          (MvPolynomial.C t *
            ∑ r : Fin n, MvPolynomial.C (A i r) * MvPolynomial.X r) ^ (d - 1) := by
  classical
  rw [MvPolynomial.jacobianMatrix_apply, dLinearPoly_apply, map_sub, pderiv_pow_of_one_le hd j]
  have hpX : MvPolynomial.pderiv j (MvPolynomial.X i : MvPolynomial (Fin n) K) =
      if i = j then 1 else 0 := by simp [MvPolynomial.pderiv_X, Pi.single_apply]
  have hpL : MvPolynomial.pderiv j
      (MvPolynomial.C t * ∑ r : Fin n, MvPolynomial.C (A i r) * MvPolynomial.X r) =
      MvPolynomial.C t * MvPolynomial.C (A i j) := by
    simp [map_sum, MvPolynomial.pderiv_X, Pi.single_apply]
  rw [hpX, hpL]; simp only [map_mul, map_natCast]; ring
/-- Pointwise differential formula for `TauCeti.jacobiMatrixAt (dLinearPoly d t A) x` (`1 ≤ d`):
$(D(f)(x))_{i,j} = \delta_{i,j} - t d A_{i,j} \left(t \sum_r A_{i,r} x_r\right)^{d-1}$. -/
theorem jacobiMatrixAt_dLinearPoly_apply {K : Type*} [CommRing K] {d : ℕ} (hd : 1 ≤ d)
    {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) (i j : Fin n) :
    TauCeti.jacobiMatrixAt (dLinearPoly d t A) x i j =
      (if i = j then 1 else 0) -
        t * (d : K) * A i j * (t * ∑ r : Fin n, A i r * x r) ^ (d - 1) := by
  rw [← MvPolynomial.map_eval_jacobianMatrix, Matrix.map_apply,
    jacobianMatrix_dLinearPoly_apply hd]
  split_ifs <;> simp

end DLinearMaps

/-! ### 2. Universal Coefficient Ring $R = \mathbb{Q}[a_{i,j}]$, Universal Map, and $J_{d,n}$ -/

section UniversalJacobian

/-- The universal polynomial coefficient ring $R = \mathbb{Q}[a_{i,j} : 0 \le i, j < n]$. -/
abbrev CoeffRing (n : ℕ) : Type := MvPolynomial (Fin n × Fin n) ℚ
/-- The $(i, j)$-th universal matrix indeterminate $a_{i,j} \in \mathbb{Q}[a_{r,s}]$. -/
noncomputable def aVar {n : ℕ} (i j : Fin n) : CoeffRing n := MvPolynomial.X (i, j)
/-- Definitional expansion of `Papers.arxiv_2111_10739.aVar`. -/
theorem aVar_def {n : ℕ} (i j : Fin n) :
    aVar i j = (MvPolynomial.X (i, j) : CoeffRing n) := rfl
/-- The universal $n \times n$ matrix $(a_{i,j})_{i,j}$ over `CoeffRing n`. -/
noncomputable def univMatrix (n : ℕ) : Matrix (Fin n) (Fin n) (CoeffRing n) := Matrix.of aVar
/-- Definitional expansion of `Papers.arxiv_2111_10739.univMatrix`. -/
theorem univMatrix_def (n : ℕ) : univMatrix n = Matrix.of aVar := rfl
@[simp, grind =] theorem univMatrix_apply (n : ℕ) (i j : Fin n) : univMatrix n i j = aVar i j := rfl

/-- The universal $d$-linear polynomial map in $R[t, x_0, \dots, x_{n-1}]$, where `Option (Fin n)`
indexes $t$ by `none` and $x_i$ by `some i`. -/
noncomputable def univDLinearPoly (d n : ℕ) :
    Fin n → MvPolynomial (Option (Fin n)) (CoeffRing n) :=
  fun i ↦ MvPolynomial.X (some i) -
    (MvPolynomial.X none * ∑ j : Fin n, MvPolynomial.C (aVar i j) * MvPolynomial.X (some j)) ^ d
/-- Definitional expansion of `Papers.arxiv_2111_10739.univDLinearPoly`. -/
theorem univDLinearPoly_def (d n : ℕ) :
    univDLinearPoly d n = fun i ↦ MvPolynomial.X (some i) -
      (MvPolynomial.X none *
        ∑ j : Fin n, MvPolynomial.C (aVar i j) * MvPolynomial.X (some j)) ^ d := rfl
@[simp, grind =] theorem univDLinearPoly_apply (d n : ℕ) (i : Fin n) :
    univDLinearPoly d n i = MvPolynomial.X (some i) -
      (MvPolynomial.X none *
        ∑ j : Fin n, MvPolynomial.C (aVar i j) * MvPolynomial.X (some j)) ^ d := rfl

/-- The universal $n \times n$ differential matrix $D(f)$ with $(i, j)$-entry
$\frac{\partial f_i}{\partial x_j} \in R[t, x_0, \dots, x_{n-1}]$. -/
noncomputable def univDiffMatrix (d n : ℕ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Option (Fin n)) (CoeffRing n)) :=
  Matrix.of fun i j ↦ MvPolynomial.pderiv (some j) (univDLinearPoly d n i)
/-- Definitional expansion of `Papers.arxiv_2111_10739.univDiffMatrix`. -/
theorem univDiffMatrix_def (d n : ℕ) :
    univDiffMatrix d n =
      Matrix.of fun i j ↦ MvPolynomial.pderiv (some j) (univDLinearPoly d n i) := rfl
/-- Entrywise partial-derivative characterization of `Papers.arxiv_2111_10739.univDiffMatrix`. -/
theorem univDiffMatrix_pderiv (d n : ℕ) (i j : Fin n) :
    univDiffMatrix d n i j = MvPolynomial.pderiv (some j) (univDLinearPoly d n i) := rfl

/-- Explicit entry formula for `univDiffMatrix d n` when `1 ≤ d`:
$(D(f))_{i,j} = \delta_{i,j} - t d a_{i,j} \left(t \sum_r a_{i,r} x_r\right)^{d-1}$. -/
theorem univDiffMatrix_apply {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (i j : Fin n) :
    univDiffMatrix d n i j =
      (if i = j then 1 else 0) -
        MvPolynomial.X none * MvPolynomial.C ((d : CoeffRing n) * aVar i j) *
          (MvPolynomial.X none *
            ∑ r : Fin n, MvPolynomial.C (aVar i r) * MvPolynomial.X (some r)) ^ (d - 1) := by
  classical
  rw [univDiffMatrix_pderiv, univDLinearPoly_apply, map_sub, pderiv_pow_of_one_le hd (some j)]
  have hpX : MvPolynomial.pderiv (some j)
      (MvPolynomial.X (some i) : MvPolynomial (Option (Fin n)) (CoeffRing n)) =
      if i = j then 1 else 0 := by simp [MvPolynomial.pderiv_X, Pi.single_apply]
  have hpL : MvPolynomial.pderiv (some j)
      (MvPolynomial.X none *
        ∑ r : Fin n, MvPolynomial.C (aVar i r) * MvPolynomial.X (some r)) =
      MvPolynomial.X none * MvPolynomial.C (aVar i j) := by
    rw [Derivation.leibniz, MvPolynomial.pderiv_X_of_ne (by simp)]
    simp [map_sum, MvPolynomial.pderiv_X, Pi.single_apply]
  rw [hpX, hpL]; simp only [map_mul, map_natCast]; ring

/-- The universal Jacobian determinant $\mathrm{Jac}(f) = \det(D(f))$ over `CoeffRing n`. -/
noncomputable def univJacobian (d n : ℕ) : MvPolynomial (Option (Fin n)) (CoeffRing n) :=
  (univDiffMatrix d n).det
/-- Definitional expansion of `Papers.arxiv_2111_10739.univJacobian`. -/
theorem univJacobian_def (d n : ℕ) : univJacobian d n = (univDiffMatrix d n).det := rfl
/-- For `1 ≤ d`, the constant term (in $t$ and $x$) of `univJacobian d n` equals $1$. -/
theorem coeff_zero_univJacobian {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (univJacobian d n).coeff 0 = 1 := by
  rw [← MvPolynomial.constantCoeff_eq, univJacobian_def, RingHom.map_det]
  have hmat : MvPolynomial.constantCoeff.mapMatrix (univDiffMatrix d n) = 1 :=
    Matrix.ext fun i j ↦ by
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, univDiffMatrix_apply hd, map_sub,
        map_mul, MvPolynomial.constantCoeff_X, zero_mul, sub_zero, Matrix.one_apply]
      split_ifs <;> simp
  rw [hmat, Matrix.det_one]
/-- The Jacobian ideal $J_{d,n} \trianglelefteq R$ generated by all nonconstant $(t, x)$-monomial
coefficients of `univJacobian d n`. -/
noncomputable def jacobianIdeal (d n : ℕ) : Ideal (CoeffRing n) :=
  Ideal.span { c : CoeffRing n |
    ∃ m : Option (Fin n) →₀ ℕ, m ≠ 0 ∧ c = (univJacobian d n).coeff m }
/-- Definitional expansion of `Papers.arxiv_2111_10739.jacobianIdeal`. -/
theorem jacobianIdeal_def (d n : ℕ) :
    jacobianIdeal d n = Ideal.span { c : CoeffRing n |
      ∃ m : Option (Fin n) →₀ ℕ, m ≠ 0 ∧ c = (univJacobian d n).coeff m } := rfl
/-- Every coefficient of a nonzero $(t, x)$-exponent in `univJacobian d n` belongs to
`jacobianIdeal d n`. -/
theorem coeff_univJacobian_mem_jacobianIdeal {d n : ℕ} {m : Option (Fin n) →₀ ℕ} (hm : m ≠ 0) :
    (univJacobian d n).coeff m ∈ jacobianIdeal d n := Ideal.subset_span ⟨m, hm, rfl⟩
end UniversalJacobian

/-! ### 3. Weak Compositions, Level Labelings, Cycle Counts, and Lemma 1 -/
section CombinatorialExpansion
/-- The finite set $C(m, n)$ of weak compositions of $m$ into $n$ nonnegative integer parts. -/
def compositions (m n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1)).filter fun α ↦ ∑ i : Fin n, α i = m
/-- Definitional expansion of `Papers.arxiv_2111_10739.compositions`. -/
theorem compositions_def (m n : ℕ) :
    compositions m n = (Fintype.piFinset fun _ : Fin n ↦ Finset.range (m + 1)).filter
      fun α ↦ ∑ i : Fin n, α i = m := rfl
@[simp, grind =] theorem mem_compositions_iff {m n : ℕ} {α : Fin n → ℕ} :
    α ∈ compositions m n ↔ ∑ i : Fin n, α i = m := by
  rw [compositions_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ ?_, h⟩⟩
  rw [Finset.mem_range, Nat.lt_succ_iff, ← h]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
@[simp] theorem compositions_zero (n : ℕ) : compositions 0 n = {0} := by
  ext α
  simp only [mem_compositions_iff, Finset.sum_eq_zero_iff, Finset.mem_univ, forall_true_left,
    Finset.mem_singleton]
  exact ⟨fun h ↦ funext h, fun h i ↦ by simp [h]⟩
/-- Pointwise addition of weak compositions adds their total weights. -/
theorem add_mem_compositions {m₁ m₂ n : ℕ} {α₁ α₂ : Fin n → ℕ}
    (h₁ : α₁ ∈ compositions m₁ n) (h₂ : α₂ ∈ compositions m₂ n) :
    α₁ + α₂ ∈ compositions (m₁ + m₂) n := by
  rw [mem_compositions_iff] at h₁ h₂ ⊢; simp [Pi.add_apply, Finset.sum_add_distrib, h₁, h₂]
/-- Guarded pointwise subtraction of weak compositions: if $\alpha \in C(m, n)$,
$\alpha_2 \in C(m_2, n)$, and $\alpha_2 \le \alpha$, then $\alpha - \alpha_2 \in C(m - m_2, n)$. -/
theorem sub_mem_compositions_of_le {m m₂ n : ℕ} {α α₂ : Fin n → ℕ}
    (hα : α ∈ compositions m n) (hα₂ : α₂ ∈ compositions m₂ n) (hle : α₂ ≤ α) :
    α - α₂ ∈ compositions (m - m₂) n := by
  rw [mem_compositions_iff] at hα hα₂ ⊢
  have hadd : (∑ i : Fin n, (α i - α₂ i)) + ∑ i : Fin n, α₂ i = ∑ i : Fin n, α i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hle i)
  change ∑ i : Fin n, (α i - α₂ i) = m - m₂; omega
/-- Guarded equivalence between composition addition $\alpha_1 + \alpha_2 = \alpha$ and pointwise
subtraction $\alpha_2 \le \alpha \wedge \alpha - \alpha_2 = \alpha_1$. -/
theorem add_eq_iff_le_and_sub_eq {n : ℕ} (α₁ α₂ α : Fin n → ℕ) :
    α₁ + α₂ = α ↔ α₂ ≤ α ∧ α - α₂ = α₁ :=
  ⟨by rintro rfl; exact ⟨fun i ↦ Nat.le_add_left _ _, funext fun i ↦ Nat.add_sub_cancel_right _ _⟩,
   by rintro ⟨hle, rfl⟩; exact funext fun i ↦ Nat.sub_add_cancel (hle i)⟩

/-- Multivariate monomial $x^\alpha = \prod_{i} x_i^{\alpha(i)}$ in `MvPolynomial (Fin n) R`. -/
noncomputable def xMonomial {R : Type*} [CommSemiring R] {n : ℕ} (α : Fin n → ℕ) :
    MvPolynomial (Fin n) R := ∏ i : Fin n, MvPolynomial.X i ^ α i
/-- Definitional expansion of `Papers.arxiv_2111_10739.xMonomial`. -/
theorem xMonomial_def {R : Type*} [CommSemiring R] {n : ℕ} (α : Fin n → ℕ) :
    (xMonomial α : MvPolynomial (Fin n) R) = ∏ i : Fin n, MvPolynomial.X i ^ α i := rfl
/-- Representation of `xMonomial α` via `MvPolynomial.monomial` and `Finsupp.equivFunOnFinite`. -/
theorem xMonomial_eq_monomial {R : Type*} [CommSemiring R] {n : ℕ} (α : Fin n → ℕ) :
    (xMonomial α : MvPolynomial (Fin n) R) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]; rfl
@[simp, grind =] theorem eval_xMonomial {R : Type*} [CommSemiring R] {n : ℕ} (α : Fin n → ℕ)
    (x : Fin n → R) : MvPolynomial.eval x (xMonomial α) = ∏ i : Fin n, x i ^ α i := by
  simp [xMonomial_def]

/-- Combined $(t, x)$-exponent `Option (Fin n) →₀ ℕ` assigning `none ↦ N` and `some i ↦ α i`. -/
noncomputable def txExp {n : ℕ} (N : ℕ) (α : Fin n → ℕ) : Option (Fin n) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun o ↦ Option.elim o N α
/-- Definitional expansion of `Papers.arxiv_2111_10739.txExp`. -/
theorem txExp_def {n : ℕ} (N : ℕ) (α : Fin n → ℕ) :
    txExp N α = Finsupp.equivFunOnFinite.symm fun o ↦ Option.elim o N α := rfl
@[simp, grind =] theorem txExp_none {n : ℕ} (N : ℕ) (α : Fin n → ℕ) : txExp N α none = N := rfl
@[simp, grind =] theorem txExp_some {n : ℕ} (N : ℕ) (α : Fin n → ℕ) (i : Fin n) :
    txExp N α (some i) = α i := rfl
/-- Joint injectivity of `Papers.arxiv_2111_10739.txExp` in both `N` and `α`. -/
theorem txExp_injective {n : ℕ} : Function.Injective2 (txExp (n := n)) := fun _ _ _ _ h ↦
  ⟨by simpa using congrArg (fun m ↦ m none) h,
   funext fun i ↦ by simpa using congrArg (fun m ↦ m (some i)) h⟩
@[simp] theorem txExp_inj {n N₁ N₂ : ℕ} {α₁ α₂ : Fin n → ℕ} :
    txExp N₁ α₁ = txExp N₂ α₂ ↔ N₁ = N₂ ∧ α₁ = α₂ := txExp_injective.eq_iff
@[simp] theorem txExp_zero {n : ℕ} : txExp 0 (0 : Fin n → ℕ) = 0 := by ext (_ | i) <;> rfl
@[simp] theorem txExp_eq_zero_iff {n N : ℕ} {α : Fin n → ℕ} :
    txExp N α = 0 ↔ N = 0 ∧ α = 0 := by rw [← txExp_zero, txExp_inj]
/-- Product decomposition of `MvPolynomial.monomial (txExp N α) 1` into $t^N x^\alpha$. -/
theorem monomial_txExp_one {R : Type*} [CommSemiring R] {n : ℕ} (N : ℕ) (α : Fin n → ℕ) :
    (MvPolynomial.monomial (txExp N α) 1 : MvPolynomial (Option (Fin n)) R) =
      MvPolynomial.X none ^ N * ∏ i : Fin n, MvPolynomial.X (some i) ^ α i := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
    Fintype.prod_option]; rfl
/-- Scalar-multiplied product decomposition of `MvPolynomial.monomial (txExp N α) c`. -/
theorem monomial_txExp {R : Type*} [CommSemiring R] {n : ℕ} (N : ℕ) (α : Fin n → ℕ) (c : R) :
    MvPolynomial.monomial (txExp N α) c =
      MvPolynomial.C c * MvPolynomial.X none ^ N * ∏ i : Fin n, MvPolynomial.X (some i) ^ α i := by
  conv_lhs => rw [← mul_one c, ← MvPolynomial.C_mul_monomial]
  rw [monomial_txExp_one, mul_assoc]

/-- A $k$-level labeling for degree $d$ in $n$ variables is a $k$-tuple of $(d - 1)$-tuples in
$\mathrm{Fin}\,n$. -/
abbrev LevelLabeling (d n k : ℕ) : Type := Fin k → Fin (d - 1) → Fin n
/-- Number of occurrences $\#\{(i, j) : \nu(i, j) = r\}$ of coordinate $r$ in $\nu$. -/
def levelCount {d n k : ℕ} (ν : LevelLabeling d n k) (r : Fin n) : ℕ :=
  (Finset.univ.filter fun p : Fin k × Fin (d - 1) ↦ ν p.1 p.2 = r).card
/-- Definitional expansion of `Papers.arxiv_2111_10739.levelCount`. -/
theorem levelCount_def {d n k : ℕ} (ν : LevelLabeling d n k) (r : Fin n) :
    levelCount ν r = (Finset.univ.filter fun p : Fin k × Fin (d - 1) ↦ ν p.1 p.2 = r).card := rfl
/-- The sum of label multiplicities across all $r \in \mathrm{Fin}\,n$ equals $k (d - 1)$. -/
theorem sum_levelCount {d n k : ℕ} (ν : LevelLabeling d n k) :
    ∑ r : Fin n, levelCount ν r = k * (d - 1) := by
  simp only [levelCount_def]
  simpa using (Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin k × Fin (d - 1)))) (t := (Finset.univ : Finset (Fin n)))
    (f := fun p ↦ ν p.1 p.2) (fun _ _ ↦ Finset.mem_univ _)).symm
/-- The finite set $I(\alpha, k)$ of $k$-level labelings $\nu$ with multiplicity vector $\alpha$. -/
def levelLabelingsOfComp (d : ℕ) {n : ℕ} (α : Fin n → ℕ) (k : ℕ) :
    Finset (LevelLabeling d n k) :=
  Finset.univ.filter fun ν ↦ ∀ r : Fin n, levelCount ν r = α r
/-- Definitional expansion of `Papers.arxiv_2111_10739.levelLabelingsOfComp`. -/
theorem levelLabelingsOfComp_def (d : ℕ) {n : ℕ} (α : Fin n → ℕ) (k : ℕ) :
    levelLabelingsOfComp d α k =
      Finset.univ.filter fun ν ↦ ∀ r : Fin n, levelCount ν r = α r := rfl
@[simp, grind =] theorem mem_levelLabelingsOfComp_iff {d n k : ℕ} {α : Fin n → ℕ}
    {ν : LevelLabeling d n k} :
    ν ∈ levelLabelingsOfComp d α k ↔ ∀ r : Fin n, levelCount ν r = α r := by
  simp [levelLabelingsOfComp_def]
/-- If $\nu \in I(\alpha, k)$, then $\alpha \in C(k(d - 1), n)$. -/
theorem mem_compositions_of_mem_levelLabelingsOfComp {d n k : ℕ} {α : Fin n → ℕ}
    {ν : LevelLabeling d n k} (hν : ν ∈ levelLabelingsOfComp d α k) :
    α ∈ compositions (k * (d - 1)) n := by
  rw [mem_compositions_iff]; simp_rw [← mem_levelLabelingsOfComp_iff.mp hν]; exact sum_levelCount ν

/-- Totalization-guard lemma for subtracted compositions in level-labeling sums: if
$\alpha \in C(n(d-1), n)$, $\alpha_1 \in C(k(d-1), n)$, $k \le n$, and
$\nu \in I(\alpha - \alpha_1, n - k)$ (using pointwise truncated subtraction on $\mathbb{N}$), then
automatically $\alpha_1 \le \alpha$ and $\alpha - \alpha_1 \in C((n - k)(d - 1), n)$. -/
theorem le_of_mem_levelLabelingsOfComp_sub {d n k : ℕ} {α α₁ : Fin n → ℕ}
    {ν : LevelLabeling d n (n - k)}
    (hα : α ∈ compositions (n * (d - 1)) n) (hα₁ : α₁ ∈ compositions (k * (d - 1)) n)
    (hk : k ≤ n) (hν : ν ∈ levelLabelingsOfComp d (α - α₁) (n - k)) :
    α₁ ≤ α ∧ α - α₁ ∈ compositions ((n - k) * (d - 1)) n := by
  have hsub := mem_compositions_of_mem_levelLabelingsOfComp hν
  refine ⟨Pi.le_def.mpr fun r ↦ ?_, hsub⟩
  have hα_s := mem_compositions_iff.mp hα
  have hα₁_s := mem_compositions_iff.mp hα₁
  have hsub_s := mem_compositions_iff.mp hsub
  simp only [Pi.sub_apply] at hsub_s
  have hsum_eq : ∑ i : Fin n, ((α i - α₁ i) + α₁ i - α i) = 0 := by
    have h2 : (∑ i : Fin n, ((α i - α₁ i) + α₁ i - α i)) + ∑ i : Fin n, α i =
        ∑ i : Fin n, (α i - α₁ i) + ∑ i : Fin n, α₁ i := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (by omega)
    rw [hα_s, hsub_s, hα₁_s, ← Nat.add_mul, Nat.sub_add_cancel hk] at h2
    exact Nat.add_right_cancel (h2.trans (zero_add _).symm)
  have hr0 : (α r - α₁ r) + α₁ r - α r = 0 :=
    Finset.sum_eq_zero_iff.mp hsum_eq r (Finset.mem_univ r)
  exact (Nat.le_add_left _ _).trans (Nat.le_of_sub_eq_zero hr0)

/-- Total number of cycles of a permutation $\sigma \in \mathrm{Perm}(\alpha)$ on a finite type,
counting fixed points as $1$-cycles. -/
def numCycles {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : ℕ :=
  σ.partition.parts.card
/-- Definitional expansion of `Papers.arxiv_2111_10739.numCycles`. -/
theorem numCycles_def {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    numCycles σ = σ.partition.parts.card := rfl
/-- Decomposition of `numCycles σ` into nontrivial cycles (`σ.cycleType.card`) plus fixed points
(`Fintype.card α - σ.support.card`). -/
theorem numCycles_eq_card_cycleType_add {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    numCycles σ = σ.cycleType.card + (Fintype.card α - σ.support.card) := by
  rw [numCycles_def, Equiv.Perm.parts_partition, Multiset.card_add, Multiset.card_replicate]
@[simp] theorem numCycles_one {α : Type*} [Fintype α] [DecidableEq α] :
    numCycles (1 : Equiv.Perm α) = Fintype.card α := by simp [numCycles_eq_card_cycleType_add]
@[simp] theorem numCycles_inv {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    numCycles σ⁻¹ = numCycles σ := by simp [numCycles_eq_card_cycleType_add]
/-- Sign-cycle identity $(-1)^{\#\mathrm{cycles}(\sigma)} = (-1)^{|\alpha|} \mathrm{sgn}(\sigma)$
for any permutation $\sigma$ of a finite type $\alpha$. -/
theorem neg_one_pow_numCycles {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    ((-1 : ℤ) ^ numCycles σ) = (-1 : ℤ) ^ Fintype.card α * (Equiv.Perm.sign σ : ℤ) := by
  have hle : σ.support.card ≤ Fintype.card α := Finset.card_le_univ σ.support
  have hsign : (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ (σ.support.card + σ.cycleType.card) := by
    rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType, Units.val_pow_eq_pow_val,
      Units.val_neg, Units.val_one]
  rw [hsign, numCycles_eq_card_cycleType_add]
  conv_rhs => rw [show Fintype.card α = (Fintype.card α - σ.support.card) + σ.support.card by omega]
  calc (-1 : ℤ) ^ (σ.cycleType.card + (Fintype.card α - σ.support.card))
      = (-1 : ℤ) ^ (σ.cycleType.card + (Fintype.card α - σ.support.card)) *
          ((-1 * -1 : ℤ) ^ σ.support.card) := by simp
    _ = (-1 : ℤ) ^ (Fintype.card α - σ.support.card + σ.support.card) *
          (-1 : ℤ) ^ (σ.support.card + σ.cycleType.card) := by
        rw [mul_pow]; simp only [pow_add]; ring

/-- Signed monomial weight $w(\sigma, \nu) \in R$ associated to $S \subseteq \mathrm{Fin}\,n$ with
$|S| = k$, $\sigma \in \mathrm{Perm}(S)$, and a $k$-level labeling $\nu$. -/
noncomputable def permLabelWeight (d : ℕ) {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (σ : Equiv.Perm S) (ν : LevelLabeling d n k) : CoeffRing n :=
  (-1 : CoeffRing n) ^ numCycles σ *
    ∏ i : Fin k, (aVar (S.orderEmbOfFin hS i)
      (σ ⟨S.orderEmbOfFin hS i, S.orderEmbOfFin_mem hS i⟩).1 *
        ∏ j : Fin (d - 1), aVar (S.orderEmbOfFin hS i) (ν i j))
/-- Definitional expansion of `Papers.arxiv_2111_10739.permLabelWeight`. -/
theorem permLabelWeight_def (d : ℕ) {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (σ : Equiv.Perm S) (ν : LevelLabeling d n k) :
    permLabelWeight d S hS σ ν = (-1 : CoeffRing n) ^ numCycles σ *
      ∏ i : Fin k, (aVar (S.orderEmbOfFin hS i)
        (σ ⟨S.orderEmbOfFin hS i, S.orderEmbOfFin_mem hS i⟩).1 *
          ∏ j : Fin (d - 1), aVar (S.orderEmbOfFin hS i) (ν i j)) := rfl
/-- Combinatorial Jacobian coefficient
$J_{k, \alpha} = \sum_{|S| = k} \sum_{\sigma \in \mathrm{Perm}(S)} \sum_{\nu \in I(\alpha, k)}
w(\sigma, \nu) \in R$. -/
noncomputable def jacCoeff (d : ℕ) {n : ℕ} (k : ℕ) (α : Fin n → ℕ) : CoeffRing n :=
  ∑ S : {S : Finset (Fin n) // S.card = k},
    ∑ σ : Equiv.Perm S.1, ∑ ν ∈ levelLabelingsOfComp d α k, permLabelWeight d S.1 S.2 σ ν
/-- Definitional expansion of `Papers.arxiv_2111_10739.jacCoeff`. -/
theorem jacCoeff_def (d : ℕ) {n : ℕ} (k : ℕ) (α : Fin n → ℕ) :
    jacCoeff d k α = ∑ S : {S : Finset (Fin n) // S.card = k},
      ∑ σ : Equiv.Perm S.1, ∑ ν ∈ levelLabelingsOfComp d α k, permLabelWeight d S.1 S.2 σ ν := rfl
/-- If $\alpha \notin C(k(d - 1), n)$, then `jacCoeff d k α = 0`. -/
theorem jacCoeff_eq_zero_of_notMem_compositions {d n k : ℕ} {α : Fin n → ℕ}
    (hα : α ∉ compositions (k * (d - 1)) n) : jacCoeff d k α = 0 := by
  rw [jacCoeff_def]
  exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ hν ↦
    (hα (mem_compositions_of_mem_levelLabelingsOfComp hν)).elim
@[simp] theorem jacCoeff_zero (d : ℕ) {n : ℕ} (α : Fin n → ℕ) :
    jacCoeff d 0 α = if α = 0 then 1 else 0 := by
  classical
  by_cases hα : α = 0
  · subst hα
    rw [ite_eq_left rfl, jacCoeff_def]
    have hS_set : (Finset.univ : Finset {S : Finset (Fin n) // S.card = 0}) =
        {⟨∅, Finset.card_empty⟩} := by
      ext ⟨S, hS⟩; simp [Finset.card_eq_zero.mp hS]
    have hσ_set : (Finset.univ : Finset (Equiv.Perm (∅ : Finset (Fin n)))) = {1} := by
      ext σ; simp
    have hν_set : levelLabelingsOfComp d (0 : Fin n → ℕ) 0 = {Fin.elim0} := by
      ext ν
      simp only [mem_levelLabelingsOfComp_iff, levelCount_def, Pi.zero_apply, Finset.mem_singleton]
      refine ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ _ ↦ ?_⟩
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun p _ ↦ Fin.elim0 p.1
    rw [hS_set, Finset.sum_singleton, hσ_set, Finset.sum_singleton, hν_set, Finset.sum_singleton,
      permLabelWeight_def, numCycles_one]
    simp
  · rw [ite_eq_right hα]; exact jacCoeff_eq_zero_of_notMem_compositions (by simp [hα])
/-- Degree-indexed Jacobian coefficient $J_\alpha = J_{(\sum_i \alpha_i)/(d-1), \alpha}$ recovering
$J_{k, \alpha}$ from $\alpha \in C(k(d - 1), n)$ when $d \ge 2$. -/
noncomputable def jacCompCoeff (d : ℕ) {n : ℕ} (α : Fin n → ℕ) : CoeffRing n :=
  jacCoeff d ((∑ i : Fin n, α i) / (d - 1)) α
/-- Definitional expansion of `Papers.arxiv_2111_10739.jacCompCoeff`. -/
theorem jacCompCoeff_def (d : ℕ) {n : ℕ} (α : Fin n → ℕ) :
    jacCompCoeff d α = jacCoeff d ((∑ i : Fin n, α i) / (d - 1)) α := rfl
/-- For `2 ≤ d` and $\alpha \in C(k(d - 1), n)$, `jacCompCoeff d α = jacCoeff d k α`. -/
theorem jacCompCoeff_eq_jacCoeff {d n k : ℕ} (hd : 2 ≤ d)
    {α : Fin n → ℕ} (hα : α ∈ compositions (k * (d - 1)) n) :
    jacCompCoeff d α = jacCoeff d k α := by
  rw [jacCompCoeff_def, mem_compositions_iff.mp hα, Nat.mul_div_cancel _ (by omega : 0 < d - 1)]

private lemma det_one_sub_eq_sum_powerset {P : Type*} [CommRing P] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) P) :
    (1 - M).det = ∑ k ∈ Finset.range (n + 1),
      (-1 : P) ^ k * ∑ S : {S : Finset (Fin n) // S.card = k},
        (M.submatrix (↑) (↑) : Matrix S.1 S.1 P).det := by
  classical
  let D := (Matrix.detRowAlternating : (Fin n → P) [⋀^Fin n]→ₗ[P] P)
  have hdet : (1 - M).det = ∑ s : Finset (Fin n),
      (Matrix.of (s.piecewise (-M).row (1 : Matrix (Fin n) (Fin n) P).row)).det := by
    rw [sub_eq_add_neg, add_comm]
    change D (fun i ↦ (-M) i + (1 : Matrix (Fin n) (Fin n) P) i) = _
    rw [show (fun i ↦ (-M) i + (1 : Matrix (Fin n) (Fin n) P) i) =
      (fun i ↦ (-M) i) + (fun i ↦ (1 : Matrix (Fin n) (Fin n) P) i) from rfl, D.map_add_univ]; rfl
  rw [hdet]
  have hpiece : ∀ s : Finset (Fin n),
      (Matrix.of (s.piecewise (-M).row (1 : Matrix (Fin n) (Fin n) P).row)).det =
        (-1 : P) ^ s.card * (M.submatrix (↑) (↑) : Matrix s s P).det := fun s ↦ by
    rw [Matrix.det_piecewise_one_eq_submatrix_det (-M) s,
      show ((-M).submatrix (↑) (↑) : Matrix s s P) = -(M.submatrix (↑) (↑) : Matrix s s P) from rfl,
      Matrix.det_neg, Fintype.card_coe]
  simp_rw [hpiece]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
    (fun s _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_le_univ s).trans_eq (Fintype.card_fin n))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_bij (fun s hs ↦ ⟨s, (Finset.mem_filter.mp hs).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨s, hs⟩ _ ↦ ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
    (fun s hs ↦ by congr 2; exact (Finset.mem_filter.mp hs).2)

private lemma prod_linear_pow_eq_sum_levelLabeling (d : ℕ) {n k : ℕ} (s : Fin k → Fin n) :
    (∏ i : Fin k, (∑ r : Fin n, MvPolynomial.C (aVar (s i) r) *
      (MvPolynomial.X (some r) : MvPolynomial (Option (Fin n)) (CoeffRing n))) ^ (d - 1)) =
      ∑ ν : LevelLabeling d n k, (∏ i : Fin k, ∏ j : Fin (d - 1),
        MvPolynomial.C (aVar (s i) (ν i j))) * ∏ r, MvPolynomial.X (some r) ^ levelCount ν r := by
  classical
  have hpow : ∀ i : Fin k, (∑ r : Fin n, MvPolynomial.C (aVar (s i) r) *
      (MvPolynomial.X (some r) : MvPolynomial (Option (Fin n)) (CoeffRing n))) ^ (d - 1) =
      ∑ μ : Fin (d - 1) → Fin n, ∏ j : Fin (d - 1),
        (MvPolynomial.C (aVar (s i) (μ j)) * MvPolynomial.X (some (μ j))) := fun i ↦ by
    rw [show (∑ r : Fin n, MvPolynomial.C (aVar (s i) r) *
          (MvPolynomial.X (some r) : MvPolynomial (Option (Fin n)) (CoeffRing n))) ^ (d - 1) =
        ∏ _j : Fin (d - 1), ∑ r : Fin n, MvPolynomial.C (aVar (s i) r) *
          MvPolynomial.X (some r) by simp, Fintype.prod_sum]
  simp_rw [hpow]; rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp_rw [Finset.prod_mul_distrib]; congr 1
  rw [← Fintype.prod_prod_type' (fun i j ↦
    (MvPolynomial.X (some (ν i j)) : MvPolynomial (Option (Fin n)) (CoeffRing n))),
    ← Finset.prod_fiberwise_of_maps_to (g := fun p : Fin k × Fin (d - 1) ↦ ν p.1 p.2)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun r _ ↦ (Finset.prod_congr rfl fun p hp ↦ ?_).trans
    (by rw [Finset.prod_const, levelCount_def])
  rw [(Finset.mem_filter.mp hp).2]

/-- **Combinatorial Expansion of the Universal Jacobian Determinant** (`arXiv:2111.10739v1`,
Eq. (3) and Lemma 1): for all `1 ≤ d` and `n : ℕ`,
$\det(D(f)) = \sum_{k=0}^n d^k t^{dk} \sum_{\alpha \in C(k(d-1), n)} J_{k,\alpha} x^\alpha$. -/
theorem univJacobian_eq_sum_jacCoeff {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    univJacobian d n =
      ∑ k ∈ Finset.range (n + 1),
        MvPolynomial.C ((d : CoeffRing n) ^ k) * MvPolynomial.X none ^ (d * k) *
          ∑ α ∈ compositions (k * (d - 1)) n,
            MvPolynomial.C (jacCoeff d k α) * ∏ i : Fin n, MvPolynomial.X (some i) ^ α i := by
  classical
  let P := MvPolynomial (Option (Fin n)) (CoeffRing n)
  let L : Fin n → P := fun i ↦ ∑ r : Fin n, MvPolynomial.C (aVar i r) * MvPolynomial.X (some r)
  let c : P := MvPolynomial.C (d : CoeffRing n) * MvPolynomial.X none ^ d
  let B : Matrix (Fin n) (Fin n) P := Matrix.of fun i j ↦ MvPolynomial.C (aVar i j) * L i ^ (d - 1)
  have hdiff : univDiffMatrix d n = 1 - c • B := Matrix.ext fun i j ↦ by
    rw [univDiffMatrix_apply hd, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      show B i j = MvPolynomial.C (aVar i j) * L i ^ (d - 1) from rfl, smul_eq_mul, mul_pow]
    congr 1
    have hpow_t : (MvPolynomial.X none : P) * MvPolynomial.X none ^ (d - 1) =
        MvPolynomial.X none ^ d := by rw [← pow_succ', Nat.sub_add_cancel hd]
    calc (MvPolynomial.X none : P) * MvPolynomial.C ((d : CoeffRing n) * aVar i j) *
            (MvPolynomial.X none ^ (d - 1) * L i ^ (d - 1))
        = ((MvPolynomial.X none : P) * MvPolynomial.X none ^ (d - 1)) *
            MvPolynomial.C ((d : CoeffRing n) * aVar i j) * L i ^ (d - 1) := by ring
      _ = c * (MvPolynomial.C (aVar i j) * L i ^ (d - 1)) := by
            rw [hpow_t, map_mul]; simp only [c]; ring
  rw [univJacobian_def, hdiff, det_one_sub_eq_sum_powerset]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc_pow : c ^ k = MvPolynomial.C ((d : CoeffRing n) ^ k) * MvPolynomial.X none ^ (d * k) := by
    simp only [c, mul_pow, map_pow, ← pow_mul]
  have hminor : ∀ S : {S : Finset (Fin n) // S.card = k},
      (-1 : P) ^ k * ((c • B).submatrix (↑) (↑) : Matrix S.1 S.1 P).det =
        c ^ k * ∑ α ∈ compositions (k * (d - 1)) n,
          ∑ σ : Equiv.Perm S.1, ∑ ν ∈ levelLabelingsOfComp d α k,
            MvPolynomial.C (permLabelWeight d S.1 S.2 σ ν) *
              ∏ r : Fin n, MvPolynomial.X (some r) ^ α r := fun ⟨S, hS⟩ ↦ by
    have hsub_smul : ((c • B).submatrix (↑) (↑) : Matrix S S P) =
        c • (B.submatrix (↑) (↑) : Matrix S S P) := rfl
    rw [hsub_smul, Matrix.det_smul, Fintype.card_coe, hS, mul_left_comm, Matrix.det_apply,
      Finset.mul_sum]
    congr 1; rw [← Equiv.sum_comp (Equiv.inv (Equiv.Perm S))]
    simp only [Equiv.inv_apply, Matrix.submatrix_apply]
    have hperm_step : ∀ σ : Equiv.Perm S,
        (-1 : P) ^ k * ((Equiv.Perm.sign σ⁻¹) • ∏ x : S, B (σ⁻¹ x).1 x.1) =
          ∑ α ∈ compositions (k * (d - 1)) n, ∑ ν ∈ levelLabelingsOfComp d α k,
            MvPolynomial.C (permLabelWeight d S hS σ ν) *
              ∏ r : Fin n, MvPolynomial.X (some r) ^ α r := fun σ ↦ by
      have hsign_int : (-1 : ℤ) ^ k * (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ numCycles σ := by
        simpa [Fintype.card_coe, hS] using (neg_one_pow_numCycles σ).symm
      have hsign_P : (-1 : P) ^ k * ((Equiv.Perm.sign σ : ℤ) : P) =
          MvPolynomial.C ((-1 : CoeffRing n) ^ numCycles σ) := by
        simpa [map_pow, map_mul] using congrArg (Int.castRingHom P) hsign_int
      rw [Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul, ← mul_assoc, hsign_P]
      have hreidx_S : (∏ x : S, B (σ⁻¹ x).1 x.1) = ∏ y : S, B y.1 (σ y).1 := by
        simpa using (Equiv.prod_comp σ fun x : S ↦ B (σ⁻¹ x).1 x.1).symm
      let iso : Fin k ≃ S := (S.orderIsoOfFin hS).toEquiv
      have hreidx_fin : (∏ y : S, B y.1 (σ y).1) =
          (∏ i : Fin k, MvPolynomial.C (aVar (S.orderEmbOfFin hS i)
            (σ ⟨S.orderEmbOfFin hS i, S.orderEmbOfFin_mem hS i⟩).1)) *
            ∏ i : Fin k, L (S.orderEmbOfFin hS i) ^ (d - 1) := by
        rw [← Equiv.prod_comp iso (fun y : S ↦ B y.1 (σ y).1), ← Finset.prod_mul_distrib]; rfl
      rw [hreidx_S, hreidx_fin, prod_linear_pow_eq_sum_levelLabeling, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to
          (g := fun ν : LevelLabeling d n k ↦ levelCount ν) (t := compositions (k * (d - 1)) n)
          (fun ν _ ↦ mem_compositions_iff.mpr (sum_levelCount ν))]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hfilt : Finset.univ.filter (fun ν : LevelLabeling d n k ↦ levelCount ν = α) =
          levelLabelingsOfComp d α k := by ext ν; simp [funext_iff]
      rw [hfilt]; refine Finset.sum_congr rfl fun ν hν ↦ ?_
      rw [funext (mem_levelLabelingsOfComp_iff.mp hν), permLabelWeight_def, map_mul, map_prod]
      simp_rw [map_mul, map_prod, Finset.prod_mul_distrib]; ring
    simp_rw [hperm_step]; exact Finset.sum_comm
  rw [Finset.mul_sum]; simp_rw [hminor, ← Finset.mul_sum, hc_pow]; congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [jacCoeff_def, map_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_sum, Finset.sum_mul]

private lemma univJacobian_eq_sum_monomial_txExp {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    univJacobian d n = ∑ k ∈ Finset.range (n + 1), ∑ α ∈ compositions (k * (d - 1)) n,
      MvPolynomial.monomial (txExp (d * k) α) ((d : CoeffRing n) ^ k * jacCoeff d k α) := by
  rw [univJacobian_eq_sum_jacCoeff hd n]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ ↦ by rw [monomial_txExp, map_mul]; ring
/-- Explicit coefficient formula for `univJacobian d n` at `(t, x)`-exponent `txExp (d * k) α` when
`1 ≤ d`, `k ≤ n`, and `α ∈ compositions (k * (d - 1)) n`. -/
theorem coeff_txExp_univJacobian {d n k : ℕ} (hd : 1 ≤ d) (hk : k ≤ n)
    {α : Fin n → ℕ} (hα : α ∈ compositions (k * (d - 1)) n) :
    (univJacobian d n).coeff (txExp (d * k) α) = (d : CoeffRing n) ^ k * jacCoeff d k α := by
  classical
  rw [univJacobian_eq_sum_monomial_txExp hd n, MvPolynomial.coeff_sum, Finset.sum_eq_single k]
  · rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α]
    · simp
    · intro α' _ hα'; rw [MvPolynomial.coeff_monomial, ite_eq_right]; simp [hα']
    · exact fun hnot ↦ (hnot hα).elim
  · intro k' _ hk'; rw [MvPolynomial.coeff_sum]; refine Finset.sum_eq_zero fun α' _ ↦ ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right fun h ↦
      hk' (Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (txExp_injective h).1)]
  · exact fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
/-- Every combinatorial Jacobian coefficient `jacCoeff d k α` with `1 ≤ d` and `1 ≤ k ≤ n` lies in
`jacobianIdeal d n`. -/
theorem jacCoeff_mem_jacobianIdeal {d n k : ℕ} (hd : 1 ≤ d) (hk₁ : 1 ≤ k) (hk₂ : k ≤ n)
    (α : Fin n → ℕ) : jacCoeff d k α ∈ jacobianIdeal d n := by
  by_cases hα : α ∈ compositions (k * (d - 1)) n
  · have hdk_ne : d * k ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hmem := coeff_univJacobian_mem_jacobianIdeal (d := d) (n := n)
      (m := txExp (d * k) α) (by simp [hdk_ne])
    rw [coeff_txExp_univJacobian hd hk₂ hα] at hmem
    have hd_q_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hinv : MvPolynomial.C ((d : ℚ)⁻¹ ^ k) * (d : CoeffRing n) ^ k = 1 := by
      rw [show (d : CoeffRing n) = MvPolynomial.C (d : ℚ) by simp, ← map_pow, ← map_mul,
        inv_pow, inv_mul_cancel₀ (pow_ne_zero k hd_q_ne), map_one]
    have hmul := Ideal.mul_mem_left (jacobianIdeal d n) (MvPolynomial.C ((d : ℚ)⁻¹ ^ k)) hmem
    rwa [← mul_assoc, hinv, one_mul] at hmul
  · rw [jacCoeff_eq_zero_of_notMem_compositions hα]; exact Ideal.zero_mem _
/-- For `1 ≤ d`, $J_{d,n}$ is generated by $J_{k, \alpha}$ for $1 \le k \le n$ and
$\alpha \in C(k(d-1), n)$. -/
theorem jacobianIdeal_eq_span_jacCoeff {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    jacobianIdeal d n = Ideal.span { c : CoeffRing n |
      ∃ k ∈ Finset.Icc 1 n, ∃ α ∈ compositions (k * (d - 1)) n, c = jacCoeff d k α } := by
  classical
  set S_gen : Set (CoeffRing n) :=
    { c | ∃ k ∈ Finset.Icc 1 n, ∃ α ∈ compositions (k * (d - 1)) n, c = jacCoeff d k α }
  apply le_antisymm
  · rw [jacobianIdeal_def, Ideal.span_le]; rintro _ ⟨m, hm, rfl⟩
    rw [univJacobian_eq_sum_monomial_txExp hd n, MvPolynomial.coeff_sum]
    refine Submodule.sum_mem (Ideal.span S_gen) fun k hk ↦ ?_
    rw [MvPolynomial.coeff_sum]; refine Submodule.sum_mem (Ideal.span S_gen) fun α hα ↦ ?_
    rw [MvPolynomial.coeff_monomial]
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.zero_mul, compositions_zero, Finset.mem_singleton] at hα
      subst hα; rw [Nat.mul_zero, txExp_zero, ite_eq_right hm.symm]; exact Submodule.zero_mem _
    · split_ifs
      · refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, Finset.mem_Icc.mpr
          ⟨Nat.pos_of_ne_zero hk0, Nat.le_of_lt_succ (Finset.mem_range.mp hk)⟩, α, hα, rfl⟩)
      · exact Submodule.zero_mem _
  · rw [Ideal.span_le]; rintro _ ⟨k, hk, α, -, rfl⟩; rw [Finset.mem_Icc] at hk
    exact jacCoeff_mem_jacobianIdeal hd hk.1 hk.2 α

/-! ### 4. Specialization of Universal Identities to Matrices Over $\mathbb{Q}$-Algebras -/

/-- Canonical $\mathbb{Q}$-algebra specialization homomorphism $R = \mathbb{Q}[a_{i,j}] \to K$
sending $a_{i,j} \mapsto A_{i,j}$. -/
noncomputable def evalMatrix {K : Type*} [CommRing K] [Algebra ℚ K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : CoeffRing n →ₐ[ℚ] K :=
  MvPolynomial.aeval fun p : Fin n × Fin n ↦ A p.1 p.2
/-- Definitional expansion of `Papers.arxiv_2111_10739.evalMatrix`. -/
theorem evalMatrix_def {K : Type*} [CommRing K] [Algebra ℚ K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    evalMatrix A = MvPolynomial.aeval fun p : Fin n × Fin n ↦ A p.1 p.2 := rfl
@[simp, grind =] theorem evalMatrix_aVar {K : Type*} [CommRing K] [Algebra ℚ K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    evalMatrix A (aVar i j) = A i j := by simp [evalMatrix_def, aVar_def]
/-- Specializing `univJacobian d n` at `(t, A)` over a $\mathbb{Q}$-algebra `K` (`1 ≤ d`) recovers
`(MvPolynomial.jacobianMatrix (dLinearPoly d t A)).det`. -/
theorem det_jacobianMatrix_dLinearPoly_eq_eval₂ {K : Type*} [CommRing K] [Algebra ℚ K]
    {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K) :
    (MvPolynomial.jacobianMatrix (dLinearPoly d t A)).det =
      MvPolynomial.eval₂Hom (MvPolynomial.C.comp (evalMatrix A).toRingHom)
        (fun o ↦ Option.elim o (MvPolynomial.C t) MvPolynomial.X) (univJacobian d n) := by
  let φ : MvPolynomial (Option (Fin n)) (CoeffRing n) →+* MvPolynomial (Fin n) K :=
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (evalMatrix A).toRingHom)
      (fun o ↦ Option.elim o (MvPolynomial.C t) MvPolynomial.X)
  change (MvPolynomial.jacobianMatrix (dLinearPoly d t A)).det = φ (univJacobian d n)
  rw [univJacobian_def, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, univDiffMatrix_apply hd,
    jacobianMatrix_dLinearPoly_apply hd]
  simp only [φ, map_sub, map_mul, map_pow, map_sum, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_natCast, evalMatrix_aVar, Option.elim_none, Option.elim_some]
  split_ifs <;> simp [mul_assoc]
/-- Expansion of `(MvPolynomial.jacobianMatrix (dLinearPoly d t A)).det` (`1 ≤ d`) into specialized
Jacobian coefficients. -/
theorem det_jacobianMatrix_dLinearPoly_eq_sum {K : Type*} [CommRing K] [Algebra ℚ K]
    {d : ℕ} (hd : 1 ≤ d) {n : ℕ} (t : K) (A : Matrix (Fin n) (Fin n) K) :
    (MvPolynomial.jacobianMatrix (dLinearPoly d t A)).det = ∑ k ∈ Finset.range (n + 1),
      MvPolynomial.C ((d : K) ^ k * t ^ (d * k)) * ∑ α ∈ compositions (k * (d - 1)) n,
        MvPolynomial.C (evalMatrix A (jacCoeff d k α)) * ∏ i : Fin n, MvPolynomial.X i ^ α i := by
  rw [det_jacobianMatrix_dLinearPoly_eq_eval₂ hd t A, univJacobian_eq_sum_jacCoeff hd n]
  simp only [map_sum, map_mul, map_pow, map_prod, MvPolynomial.eval₂Hom_C,
    MvPolynomial.eval₂Hom_X', RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    map_natCast, Option.elim_none, Option.elim_some]
/-- Pointwise Jacobian condition $\det(D(f)(x)) = 1$ on $\mathbb{C}^n$ implies the formal identity
`(MvPolynomial.jacobianMatrix (dLinearPoly d t A)).det = 1`. -/
theorem det_jacobianMatrix_dLinearPoly_eq_one {d n : ℕ} {t : ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hdet : ∀ x : Fin n → ℂ, (TauCeti.jacobiMatrixAt (dLinearPoly d t A) x).det = 1) :
    (MvPolynomial.jacobianMatrix (dLinearPoly d t A)).det = 1 :=
  MvPolynomial.funext fun x ↦ by
    rw [map_one, RingHom.map_det, show (MvPolynomial.eval x).mapMatrix
      (MvPolynomial.jacobianMatrix (dLinearPoly d t A)) =
      TauCeti.jacobiMatrixAt (dLinearPoly d t A) x by
        rw [← MvPolynomial.map_eval_jacobianMatrix]; rfl, hdet x]
/-- For `2 ≤ d` and `t ≠ 0` in $\mathbb{C}$, if $\det(D(f)(x)) = 1$ for all $x \in \mathbb{C}^n$,
then every $p \in J_{d,n}$ vanishes under `evalMatrix A`. -/
theorem evalMatrix_eq_zero_of_mem_jacobianIdeal {d n : ℕ} (hd : 2 ≤ d) {t : ℂ} (ht : t ≠ 0)
    {A : Matrix (Fin n) (Fin n) ℂ}
    (hdet : ∀ x : Fin n → ℂ, (TauCeti.jacobiMatrixAt (dLinearPoly d t A) x).det = 1)
    {p : CoeffRing n} (hp : p ∈ jacobianIdeal d n) : evalMatrix A p = 0 := by
  classical
  have hform := det_jacobianMatrix_dLinearPoly_eq_one hdet
  have hker : jacobianIdeal d n ≤ RingHom.ker (evalMatrix A).toRingHom := by
    rw [jacobianIdeal_eq_span_jacCoeff (by omega : 1 ≤ d) n, Ideal.span_le]
    rintro _ ⟨k, hk, α, hα, rfl⟩; rw [Finset.mem_Icc] at hk
    change evalMatrix A (jacCoeff d k α) = 0
    let m₀ : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm α
    have hm₀_ne : m₀ ≠ 0 := fun hm0 ↦ by
      have hα0 : α = 0 := funext fun i ↦ by simpa [m₀] using congrArg (fun g : _ →₀ ℕ ↦ g i) hm0
      have hsum := mem_compositions_iff.mp hα; rw [hα0] at hsum
      simp only [Pi.zero_apply, Finset.sum_const_zero] at hsum
      exact absurd hsum.symm (Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega)))
    have hcoeff_sum := congrArg (fun q : MvPolynomial (Fin n) ℂ ↦ q.coeff m₀)
      (hform.symm.trans (det_jacobianMatrix_dLinearPoly_eq_sum (by omega : 1 ≤ d) t A))
    rw [MvPolynomial.coeff_one, ite_eq_right hm₀_ne.symm, MvPolynomial.coeff_sum,
      Finset.sum_eq_single k] at hcoeff_sum
    · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single α] at hcoeff_sum
      · rw [← xMonomial_def, xMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.coeff_monomial, ite_eq_left rfl] at hcoeff_sum
        have hd_ne : (d : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
        exact (mul_eq_zero.mp hcoeff_sum.symm).resolve_left (mul_ne_zero hd_ne (pow_ne_zero _ ht))
      · intro α' _ hα'
        rw [← xMonomial_def, xMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.coeff_monomial, ite_eq_right fun heq ↦
            hα' (Finsupp.equivFunOnFinite.symm.injective heq)]
      · exact fun hnot ↦ (hnot hα).elim
    · intro k' _ hk'
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum, Finset.sum_eq_zero, mul_zero]
      intro α' hα'
      rw [← xMonomial_def, xMonomial_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq; have hα_eq : α' = α := Finsupp.equivFunOnFinite.symm.injective heq
      have hmul : k' * (d - 1) = k * (d - 1) := by
        rw [← mem_compositions_iff.mp hα', hα_eq, mem_compositions_iff.mp hα]
      exact hk' (Nat.eq_of_mul_eq_mul_right (by omega : 0 < d - 1) hmul)
    · exact fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk.2))).elim
  exact hker hp

end CombinatorialExpansion

/-! ### 5. Rooted $d$-Regular Plane Trees, $\mathrm{fern}_{d,m}$, and Fern Weights -/

section TreesAndFern

/-- A rooted $d$-regular plane tree: either a single leaf or an internal node with an ordered
$d$-tuple of child subtrees. -/
inductive DRegPlaneTree (d : ℕ) : Type
  | leaf : DRegPlaneTree d
  | node : (Fin d → DRegPlaneTree d) → DRegPlaneTree d

namespace DRegPlaneTree

/-- Number of internal vertices of a rooted $d$-regular plane tree. -/
def numInternal {d : ℕ} : DRegPlaneTree d → ℕ
  | .leaf => 0
  | .node ch => 1 + ∑ r : Fin d, (ch r).numInternal
@[simp, grind =] theorem numInternal_leaf {d : ℕ} : (leaf : DRegPlaneTree d).numInternal = 0 := rfl
@[simp, grind =] theorem numInternal_node {d : ℕ} (ch : Fin d → DRegPlaneTree d) :
    (node ch).numInternal = 1 + ∑ r : Fin d, (ch r).numInternal := rfl
/-- Number of edges of a rooted $d$-regular plane tree. -/
def numEdges {d : ℕ} : DRegPlaneTree d → ℕ
  | .leaf => 0
  | .node ch => d + ∑ r : Fin d, (ch r).numEdges
@[simp, grind =] theorem numEdges_leaf {d : ℕ} : (leaf : DRegPlaneTree d).numEdges = 0 := rfl
@[simp, grind =] theorem numEdges_node {d : ℕ} (ch : Fin d → DRegPlaneTree d) :
    (node ch).numEdges = d + ∑ r : Fin d, (ch r).numEdges := rfl
/-- Number of leaf vertices of a rooted $d$-regular plane tree. -/
def numLeaves {d : ℕ} : DRegPlaneTree d → ℕ
  | .leaf => 1
  | .node ch => ∑ r : Fin d, (ch r).numLeaves
@[simp, grind =] theorem numLeaves_leaf {d : ℕ} : (leaf : DRegPlaneTree d).numLeaves = 1 := rfl
@[simp, grind =] theorem numLeaves_node {d : ℕ} (ch : Fin d → DRegPlaneTree d) :
    (node ch).numLeaves = ∑ r : Fin d, (ch r).numLeaves := rfl
/-- Height (maximum root-to-leaf path length) of a rooted $d$-regular plane tree. -/
def height {d : ℕ} : DRegPlaneTree d → ℕ
  | .leaf => 0
  | .node ch => 1 + Finset.univ.sup fun r : Fin d ↦ (ch r).height
@[simp, grind =] theorem height_leaf {d : ℕ} : (leaf : DRegPlaneTree d).height = 0 := rfl
@[simp, grind =] theorem height_node {d : ℕ} (ch : Fin d → DRegPlaneTree d) :
    (node ch).height = 1 + Finset.univ.sup fun r : Fin d ↦ (ch r).height := rfl

/-- Every rooted $d$-regular plane tree satisfies `T.numEdges = d * T.numInternal`. -/
theorem numEdges_eq_mul_numInternal {d : ℕ} (T : DRegPlaneTree d) :
    T.numEdges = d * T.numInternal := by
  induction T with
  | leaf => simp
  | node ch ih =>
    simp only [numEdges_node, numInternal_node, ih, ← Finset.mul_sum, Nat.mul_add, Nat.mul_one]

/-- For `1 ≤ d`, the leaf count of `T` is `1 + (d - 1) * T.numInternal`. -/
theorem numLeaves_eq_one_add_mul_numInternal {d : ℕ} (hd : 1 ≤ d) (T : DRegPlaneTree d) :
    T.numLeaves = 1 + (d - 1) * T.numInternal := by
  induction T with
  | leaf => simp
  | node ch ih =>
    simp only [numLeaves_node, numInternal_node, ih, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_fin, smul_eq_mul, mul_one, ← Finset.mul_sum, Nat.mul_add]
    omega
/-- A rooted $d$-regular plane tree has height $0$ if and only if it is `.leaf`. -/
@[simp] theorem height_eq_zero_iff {d : ℕ} {T : DRegPlaneTree d} : T.height = 0 ↔ T = .leaf := by
  cases T <;> simp
/-- Any rooted $d$-regular plane tree of height at most $1$ has at most $1$ internal vertex. -/
theorem numInternal_le_one_of_height_le_one {d : ℕ} {T : DRegPlaneTree d} (hT : T.height ≤ 1) :
    T.numInternal ≤ 1 := by
  cases T with
  | leaf => simp
  | node ch =>
    simp only [height_node] at hT
    have hsup : (Finset.univ.sup fun r : Fin d ↦ (ch r).height) = 0 := by omega
    have hch : ∀ r : Fin d, (ch r).numInternal = 0 := fun r ↦ by
      have hr0 : (ch r).height ≤ 0 :=
        hsup ▸ Finset.le_sup (f := fun s : Fin d ↦ (ch s).height) (Finset.mem_univ r)
      rw [height_eq_zero_iff.mp (Nat.le_zero.mp hr0)]; rfl
    simp [hch]
/-- Any rooted $d$-regular plane tree of height at most $1$ has at most $d$ edges. -/
theorem numEdges_le_of_height_le_one {d : ℕ} {T : DRegPlaneTree d} (hT : T.height ≤ 1) :
    T.numEdges ≤ d := by
  rw [numEdges_eq_mul_numInternal]
  exact (Nat.mul_le_mul_left d (numInternal_le_one_of_height_le_one hT)).trans (by simp)

end DRegPlaneTree

/-- The left-leaning fern tree $\mathrm{fern}_{d,m}$ of height $m$ (for $d \ge 1$). -/
def fernTree (d : ℕ) : ℕ → DRegPlaneTree d
  | 0 => .leaf
  | m + 1 => .node fun r ↦ if r.1 = 0 then fernTree d m else .leaf
@[simp, grind =] theorem fernTree_zero (d : ℕ) : fernTree d 0 = .leaf := rfl
@[simp, grind =] theorem fernTree_succ (d m : ℕ) :
    fernTree d (m + 1) = .node fun r ↦ if r.1 = 0 then fernTree d m else .leaf := rfl
/-- For `1 ≤ d`, `fernTree d m` has `m` internal vertices. -/
theorem numInternal_fernTree {d : ℕ} (hd : 1 ≤ d) (m : ℕ) : (fernTree d m).numInternal = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [fernTree_succ, DRegPlaneTree.numInternal_node]
    let r₀ : Fin d := ⟨0, hd⟩
    rw [Finset.sum_eq_single r₀]
    · simp [r₀, ih, Nat.add_comm]
    · intro r _ hr; simp [show r.1 ≠ 0 from fun h ↦ hr (Fin.ext h)]
    · exact fun hnot ↦ (hnot (Finset.mem_univ r₀)).elim
/-- For `1 ≤ d`, `fernTree d m` has height `m`. -/
theorem height_fernTree {d : ℕ} (hd : 1 ≤ d) (m : ℕ) : (fernTree d m).height = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [fernTree_succ, DRegPlaneTree.height_node]
    let r₀ : Fin d := ⟨0, hd⟩
    have hsup : (Finset.univ.sup fun r : Fin d ↦
        (if r.1 = 0 then fernTree d m else .leaf).height) = m := le_antisymm
      (Finset.sup_le fun r _ ↦ by split_ifs <;> simp [ih])
      (by simpa [r₀, ih] using Finset.le_sup (f := fun r : Fin d ↦
        (if r.1 = 0 then fernTree d m else .leaf).height) (Finset.mem_univ r₀))
    omega
/-- Root-leaf-labeled fern weight $z(\mathrm{fern}_{d,m}, (u_0, u_m; \nu)) \in R$. -/
noncomputable def fernWeight (d : ℕ) {n m : ℕ} (u₀ uₘ : Fin n)
    (ν : LevelLabeling d n m) : CoeffRing n :=
  ∑ lam ∈ Finset.univ.filter
      (fun lam : Fin (m + 1) → Fin n ↦ lam 0 = u₀ ∧ lam (Fin.last m) = uₘ),
    ∏ h : Fin m, (aVar (lam h.castSucc) (lam h.succ) *
      ∏ j : Fin (d - 1), aVar (lam h.castSucc) (ν h j))
/-- Definitional expansion of `Papers.arxiv_2111_10739.fernWeight`. -/
theorem fernWeight_def (d : ℕ) {n m : ℕ} (u₀ uₘ : Fin n) (ν : LevelLabeling d n m) :
    fernWeight d u₀ uₘ ν = ∑ lam ∈ Finset.univ.filter
        (fun lam : Fin (m + 1) → Fin n ↦ lam 0 = u₀ ∧ lam (Fin.last m) = uₘ),
      ∏ h : Fin m, (aVar (lam h.castSucc) (lam h.succ) *
        ∏ j : Fin (d - 1), aVar (lam h.castSucc) (ν h j)) := rfl
@[simp] theorem fernWeight_zero (d : ℕ) {n : ℕ} (u₀ uₘ : Fin n) (ν : LevelLabeling d n 0) :
    fernWeight d u₀ uₘ ν = if u₀ = uₘ then 1 else 0 := by
  classical
  rw [fernWeight_def]
  by_cases h : u₀ = uₘ
  · subst h
    have hfilt : Finset.univ.filter
        (fun lam : Fin 1 → Fin n ↦ lam 0 = u₀ ∧ lam (Fin.last 0) = u₀) = {fun _ ↦ u₀} := by
      ext lam; simp only [Fin.last_zero, and_self, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun h0 ↦ funext fun i ↦ by rw [Fin.eq_zero i, h0], fun h0 ↦ congrFun h0 0⟩
    rw [ite_eq_left rfl, hfilt, Finset.sum_singleton]; simp
  · rw [ite_eq_right h]; exact Finset.sum_eq_zero fun lam hlam ↦
      (h ((Finset.mem_filter.mp hlam).2.1.symm.trans (Finset.mem_filter.mp hlam).2.2)).elim
/-- Recursive step decomposition of `fernWeight` along the root edge $(u_0, u_1)$. -/
theorem fernWeight_succ (d : ℕ) {n m : ℕ} (u₀ uₘ : Fin n)
    (ν : LevelLabeling d n (m + 1)) :
    fernWeight d u₀ uₘ ν = ∑ u₁ : Fin n, (aVar u₀ u₁ * ∏ j : Fin (d - 1), aVar u₀ (ν 0 j)) *
      fernWeight d u₁ uₘ (fun h ↦ ν h.succ) := by
  classical
  rw [fernWeight_def]
  let emb : (Fin (m + 1) → Fin n) ↪ (Fin (m + 2) → Fin n) :=
    ⟨fun tail ↦ Fin.cons (α := fun _ ↦ Fin n) u₀ tail,
     fun f g h ↦ funext fun i ↦ by simpa using congrFun h i.succ⟩
  have hfilt : Finset.univ.filter
      (fun lam : Fin (m + 2) → Fin n ↦ lam 0 = u₀ ∧ lam (Fin.last (m + 1)) = uₘ) =
      (Finset.univ.filter fun tail : Fin (m + 1) → Fin n ↦ tail (Fin.last m) = uₘ).map emb := by
    ext lam; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    refine ⟨fun ⟨h0, hlast⟩ ↦ ⟨Fin.tail lam, by simpa [Fin.tail, Fin.last] using hlast,
      funext fun i ↦ Fin.cases h0.symm (fun _ ↦ rfl) i⟩, ?_⟩
    rintro ⟨tail, hlast, rfl⟩; refine ⟨rfl, ?_⟩
    change Fin.cons (α := fun _ ↦ Fin n) u₀ tail (Fin.last m).succ = uₘ
    rw [Fin.cons_succ]; exact hlast
  rw [hfilt, Finset.sum_map]
  have hterm : ∀ tail : Fin (m + 1) → Fin n,
      (∏ h : Fin (m + 1), (aVar (emb tail h.castSucc) (emb tail h.succ) *
        ∏ j : Fin (d - 1), aVar (emb tail h.castSucc) (ν h j))) =
        (aVar u₀ (tail 0) * ∏ j : Fin (d - 1), aVar u₀ (ν 0 j)) *
          ∏ h : Fin m, (aVar (tail h.castSucc) (tail h.succ) *
            ∏ j : Fin (d - 1), aVar (tail h.castSucc) (ν h.succ j)) := fun tail ↦ by
    rw [Fin.prod_univ_succ]; refine congrArg _ (Finset.prod_congr rfl fun h _ ↦ ?_)
    have hcs : emb tail h.succ.castSucc = tail h.castSucc := by
      rw [← Fin.succ_castSucc]; rfl
    have hs : emb tail h.succ.succ = tail h.succ := rfl
    rw [hcs, hs]
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun tail : Fin (m + 1) → Fin n ↦ tail 0)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
  have hfib : (Finset.univ.filter fun tail : Fin (m + 1) → Fin n ↦ tail (Fin.last m) = uₘ).filter
      (fun tail ↦ tail 0 = u₁) = Finset.univ.filter fun tail : Fin (m + 1) → Fin n ↦
        tail 0 = u₁ ∧ tail (Fin.last m) = uₘ := by ext tail; simp [and_comm]
  rw [hfib, fernWeight_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun tail htail ↦ by rw [(Finset.mem_filter.mp htail).2.1]
/-- Explicit formula for height-$1$ fern weights. -/
theorem fernWeight_one (d : ℕ) {n : ℕ} (u₀ u₁ : Fin n) (ν : LevelLabeling d n 1) :
    fernWeight d u₀ u₁ ν = aVar u₀ u₁ * ∏ j : Fin (d - 1), aVar u₀ (ν 0 j) := by
  rw [fernWeight_succ]; simp [fernWeight_zero]
/-- Explicit formula for height-$2$ fern weights. -/
theorem fernWeight_two (d : ℕ) {n : ℕ} (u₀ u₂ : Fin n) (ν : LevelLabeling d n 2) :
    fernWeight d u₀ u₂ ν = ∑ u₁ : Fin n, (aVar u₀ u₁ * ∏ j : Fin (d - 1), aVar u₀ (ν 0 j)) *
      (aVar u₁ u₂ * ∏ j : Fin (d - 1), aVar u₁ (ν 1 j)) := by
  rw [fernWeight_succ]; exact Finset.sum_congr rfl fun u₁ _ ↦ by rw [fernWeight_one]; rfl

end TreesAndFern
end Papers.arxiv_2111_10739
