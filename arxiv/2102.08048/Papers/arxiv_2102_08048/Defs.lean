module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyue Zhang, Bingjie Li, "Exterior Point
   Method for Completely Positive Factorization", arXiv:2102.08048 (v1),
   https://arxiv.org/abs/2102.08048. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.KaykobadDecomposition
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Shared Definitions for the Exterior Point Method for Completely Positive Factorization

This module defines the core mathematical objects of Zhenyue Zhang and Bingjie Li, *Exterior Point
Method for Completely Positive Factorization* (`arXiv:2102.08048v1`), together with complete
`@[simp]` and unfolding API lemmas inside `namespace Papers.«arxiv-2102.08048»`.

## Main declarations

- `Papers.«arxiv-2102.08048».IsCPFFactor`, `IsStrictCPF`, `IsWeakCPF`: nonnegative symmetric
  factorizations $A = B B^T$, strict CPF ($r_+ = r_{\mathrm{cp}}(A)$), and weak CPF
  ($r_+ > r_{\mathrm{cp}}(A)$).
- `Papers.«arxiv-2102.08048».posPart`, `negPart`, `negIndicator`, `zeroIndicator`: entrywise
  nonnegative part $(M)_+ = \max(M, 0)$, nonpositive part $(M)_- = \min(M, 0)$, strict-negativity
  indicator $T_-$, and zero-entry indicator $T_0$, with orthogonal Hadamard decomposition and
  Frobenius norm-splitting identities.
- `Papers.«arxiv-2102.08048».rowOrthonormalSet`, `nonnegImageSet`: the Stiefel constraint domain
  $\mathbb{Q} = \{Q \in \mathbb{R}^{r \times r_+} \mid Q Q^T = I_r\}$ and polyhedral cone preimage
  $\mathbb{P} = \{P \in \mathbb{R}^{r \times r_+} \mid W P \ge 0\}$.
- `Papers.«arxiv-2102.08048».epmObj`, `epmGrad`, `IsStationaryPoint`: the exterior point objective
  $f(X) = \frac{1}{4}\|X X^T - I\|_F^2 + \frac{\lambda}{2}\|(W X)_-\|_F^2$, its Frobenius gradient
  $\nabla f(X) = (X X^T - I)X + \lambda W^T (W X)_-$, and first-order stationarity.
- `Papers.«arxiv-2102.08048».polyPieceObj`, `polyPieceGrad`, `epmCriticalValues`,
  `epmPosCriticalValues`: fixed-indicator polynomial pieces $f_T(X)$ and critical-value sets of
  $f$.

## Source correspondence

- Source file: `EPM_CPF.tex` (`arXiv:2102.08048v1`)
- Section 1 (`lines 148–150`) & Section 5.1 (`lines 1139–1140`): `IsCPFFactor`, `IsStrictCPF`,
  `IsWeakCPF`.
- Section 2.1 (`lines 235–238, 259, 276, 280–282`, `\label{prob:epm}`): `rowOrthonormalSet`,
  `nonnegImageSet`, `posPart`, `negPart`, `epmObj`.
- Section 2.2 (`lines 295–305`, `\label{f:der}`, `\label{first order}`): `epmGrad`,
  `IsStationaryPoint`.
- Section 2.3 & Appendix B (`lines 405–411, 1595`): `negIndicator`, `zeroIndicator`,
  `polyPieceObj`, `polyPieceGrad`, `epmCriticalValues`, `epmPosCriticalValues`.
-/

public section

namespace Papers.arxiv_2102_08048

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix

section CPFFactorization

variable {n k : Type*} [Fintype k]

/-- `IsCPFFactor A B` asserts that `B` is entrywise nonnegative and satisfies `A = B * Bᵀ`. -/
def IsCPFFactor (A : Matrix n n ℝ) (B : Matrix n k ℝ) : Prop :=
  B.IsEntrywiseNonneg ∧ A = B * Bᵀ

theorem isCPFFactor_def (A : Matrix n n ℝ) (B : Matrix n k ℝ) :
    IsCPFFactor A B = (B.IsEntrywiseNonneg ∧ A = B * Bᵀ) := by
  rfl

@[simp, grind =]
theorem isCPFFactor_iff {A : Matrix n n ℝ} {B : Matrix n k ℝ} :
    IsCPFFactor A B ↔ B.IsEntrywiseNonneg ∧ A = B * Bᵀ := by
  rfl

theorem IsCPFFactor.isCompletelyPositive {A : Matrix n n ℝ} {B : Matrix n k ℝ}
    (h : IsCPFFactor A B) : A.IsCompletelyPositiveMatrix :=
  Matrix.isCompletelyPositiveMatrix_of_factor h.1 h.2

theorem IsCPFFactor.completelyPositiveRank_le {A : Matrix n n ℝ} {B : Matrix n k ℝ}
    (h : IsCPFFactor A B) : A.completelyPositiveRank ≤ Fintype.card k :=
  Matrix.completelyPositiveRank_le_card_of_factor h.1 h.2

/-- A strict completely positive factorization of `A`: an entrywise nonnegative factor `B` with
`A = B * Bᵀ` whose column count equals `A.completelyPositiveRank`. -/
def IsStrictCPF (A : Matrix n n ℝ) (B : Matrix n k ℝ) : Prop :=
  B.IsEntrywiseNonneg ∧ A = B * Bᵀ ∧ Fintype.card k = A.completelyPositiveRank

theorem isStrictCPF_def (A : Matrix n n ℝ) (B : Matrix n k ℝ) :
    IsStrictCPF A B =
      (B.IsEntrywiseNonneg ∧ A = B * Bᵀ ∧ Fintype.card k = A.completelyPositiveRank) := by
  rfl

@[simp, grind =]
theorem isStrictCPF_iff {A : Matrix n n ℝ} {B : Matrix n k ℝ} :
    IsStrictCPF A B ↔
      B.IsEntrywiseNonneg ∧ A = B * Bᵀ ∧ Fintype.card k = A.completelyPositiveRank := by
  rfl

theorem IsStrictCPF.isCPFFactor {A : Matrix n n ℝ} {B : Matrix n k ℝ} (h : IsStrictCPF A B) :
    IsCPFFactor A B :=
  ⟨h.1, h.2.1⟩

theorem IsStrictCPF.isCompletelyPositive {A : Matrix n n ℝ} {B : Matrix n k ℝ}
    (h : IsStrictCPF A B) : A.IsCompletelyPositiveMatrix :=
  h.isCPFFactor.isCompletelyPositive

/-- A weak completely positive factorization of `A`: an entrywise nonnegative factor `B` with
`A = B * Bᵀ` whose column count strictly exceeds `A.completelyPositiveRank`. -/
def IsWeakCPF (A : Matrix n n ℝ) (B : Matrix n k ℝ) : Prop :=
  B.IsEntrywiseNonneg ∧ A = B * Bᵀ ∧ A.completelyPositiveRank < Fintype.card k

theorem isWeakCPF_def (A : Matrix n n ℝ) (B : Matrix n k ℝ) :
    IsWeakCPF A B =
      (B.IsEntrywiseNonneg ∧ A = B * Bᵀ ∧ A.completelyPositiveRank < Fintype.card k) := by
  rfl

@[simp, grind =]
theorem isWeakCPF_iff {A : Matrix n n ℝ} {B : Matrix n k ℝ} :
    IsWeakCPF A B ↔
      B.IsEntrywiseNonneg ∧ A = B * Bᵀ ∧ A.completelyPositiveRank < Fintype.card k := by
  rfl

theorem IsWeakCPF.isCPFFactor {A : Matrix n n ℝ} {B : Matrix n k ℝ} (h : IsWeakCPF A B) :
    IsCPFFactor A B :=
  ⟨h.1, h.2.1⟩

end CPFFactorization

section EntrywiseParts

variable {m n : Type*}

/-- Entrywise nonnegative part `(M)_+ = max(M, 0)` of a real matrix `M`. -/
def posPart (M : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ max (M i j) 0

theorem posPart_def (M : Matrix m n ℝ) :
    posPart M = Matrix.of fun i j ↦ max (M i j) 0 := by
  rfl

@[simp, grind =]
theorem posPart_apply (M : Matrix m n ℝ) (i : m) (j : n) :
    posPart M i j = max (M i j) 0 := by
  rfl

/-- Entrywise nonpositive part `(M)_- = min(M, 0)` of a real matrix `M`, matching the paper's sign
convention `(WX)_- = min{WX, 0} ≤ 0`. -/
def negPart (M : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ min (M i j) 0

theorem negPart_def (M : Matrix m n ℝ) :
    negPart M = Matrix.of fun i j ↦ min (M i j) 0 := by
  rfl

@[simp, grind =]
theorem negPart_apply (M : Matrix m n ℝ) (i : m) (j : n) :
    negPart M i j = min (M i j) 0 := by
  rfl

/-- Strict-negativity indicator matrix `T_-` with entries `1` where `M i j < 0` and `0`
otherwise. -/
noncomputable def negIndicator (M : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ if M i j < 0 then 1 else 0

theorem negIndicator_def (M : Matrix m n ℝ) :
    negIndicator M = Matrix.of fun i j ↦ if M i j < 0 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem negIndicator_apply (M : Matrix m n ℝ) (i : m) (j : n) :
    negIndicator M i j = if M i j < 0 then 1 else 0 := by
  rfl

/-- Zero-entry indicator matrix `T_0` with entries `1` where `M i j = 0` and `0` otherwise. -/
noncomputable def zeroIndicator (M : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ if M i j = 0 then 1 else 0

theorem zeroIndicator_def (M : Matrix m n ℝ) :
    zeroIndicator M = Matrix.of fun i j ↦ if M i j = 0 then 1 else 0 := by
  rfl

@[simp, grind =]
theorem zeroIndicator_apply (M : Matrix m n ℝ) (i : m) (j : n) :
    zeroIndicator M i j = if M i j = 0 then 1 else 0 := by
  rfl

@[simp]
theorem posPart_zero : posPart (0 : Matrix m n ℝ) = 0 := by
  ext i j; simp

@[simp]
theorem negPart_zero : negPart (0 : Matrix m n ℝ) = 0 := by
  ext i j; simp

@[simp]
theorem posPart_transpose (M : Matrix m n ℝ) : (posPart M)ᵀ = posPart Mᵀ := by
  ext i j; simp

@[simp]
theorem negPart_transpose (M : Matrix m n ℝ) : (negPart M)ᵀ = negPart Mᵀ := by
  ext i j; simp

theorem posPart_nonneg (M : Matrix m n ℝ) (i : m) (j : n) : 0 ≤ posPart M i j :=
  le_max_right _ _

theorem isEntrywiseNonneg_posPart (M : Matrix m n ℝ) : (posPart M).IsEntrywiseNonneg :=
  posPart_nonneg M

theorem negPart_nonpos (M : Matrix m n ℝ) (i : m) (j : n) : negPart M i j ≤ 0 :=
  min_le_right _ _

@[simp]
theorem posPart_add_negPart (M : Matrix m n ℝ) : posPart M + negPart M = M := by
  ext i j
  simp [max_add_min]

@[simp]
theorem posPart_hadamard_negPart (M : Matrix m n ℝ) : posPart M ⊙ negPart M = 0 := by
  ext i j
  simp only [hadamard_apply, posPart_apply, negPart_apply]
  rcases le_total (M i j) 0 with h | h
  · simp [max_eq_right h]
  · simp [min_eq_right h]

@[simp]
theorem negPart_hadamard_posPart (M : Matrix m n ℝ) : negPart M ⊙ posPart M = 0 := by
  rw [hadamard_comm, posPart_hadamard_negPart]

@[simp]
theorem hadamard_negIndicator_self (M : Matrix m n ℝ) :
    negIndicator M ⊙ negIndicator M = negIndicator M := by
  ext i j
  simp only [hadamard_apply, negIndicator_apply]
  split_ifs <;> ring

@[simp]
theorem hadamard_zeroIndicator_self (M : Matrix m n ℝ) :
    zeroIndicator M ⊙ zeroIndicator M = zeroIndicator M := by
  ext i j
  simp only [hadamard_apply, zeroIndicator_apply]
  split_ifs <;> ring

@[simp]
theorem hadamard_negIndicator_zeroIndicator (M : Matrix m n ℝ) :
    negIndicator M ⊙ zeroIndicator M = 0 := by
  ext i j
  simp only [hadamard_apply, negIndicator_apply, zeroIndicator_apply]
  by_cases h : M i j < 0
  · simp [h, h.ne]
  · simp [h]

@[simp]
theorem hadamard_self_negIndicator (M : Matrix m n ℝ) :
    M ⊙ negIndicator M = negPart M := by
  ext i j
  simp only [hadamard_apply, negIndicator_apply, negPart_apply]
  by_cases h : M i j < 0
  · simp [h, min_eq_left h.le]
  · simp [h, min_eq_right (not_lt.mp h)]

@[simp]
theorem hadamard_self_zeroIndicator (M : Matrix m n ℝ) :
    M ⊙ zeroIndicator M = 0 := by
  ext i j
  simp only [hadamard_apply, zeroIndicator_apply]
  by_cases h : M i j = 0 <;> simp [h]

@[simp]
theorem negPart_eq_zero_iff {M : Matrix m n ℝ} :
    negPart M = 0 ↔ M.IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]
  constructor
  · intro h i j
    have hij := congr_fun (congr_fun h i) j
    simp only [negPart_apply, Matrix.zero_apply, min_eq_right_iff] at hij
    exact hij
  · intro h
    ext i j
    simp [min_eq_right (h i j)]

@[simp]
theorem posPart_eq_self_iff {M : Matrix m n ℝ} :
    posPart M = M ↔ M.IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff]
  constructor
  · intro h i j
    have hij := congr_fun (congr_fun h i) j
    rw [← hij]
    exact le_max_right _ _
  · intro h
    ext i j
    simp [max_eq_left (h i j)]

theorem frobenius_inner_posPart_negPart [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ⟪posPart M, negPart M⟫_ℝ = 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [← hadamard_apply, posPart_hadamard_negPart, Matrix.zero_apply]

theorem frobenius_norm_sq_eq_sum_sq [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : n, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

theorem frobenius_norm_sq_eq_posPart_add_negPart [Fintype m] [Fintype n] (M : Matrix m n ℝ) :
    ‖M‖ ^ 2 = ‖posPart M‖ ^ 2 + ‖negPart M‖ ^ 2 := by
  calc
    ‖M‖ ^ 2 = ‖posPart M + negPart M‖ ^ 2 := by rw [posPart_add_negPart]
    _ = ‖posPart M‖ ^ 2 + 2 * ⟪posPart M, negPart M⟫_ℝ + ‖negPart M‖ ^ 2 :=
      norm_add_sq_real (posPart M) (negPart M)
    _ = ‖posPart M‖ ^ 2 + ‖negPart M‖ ^ 2 := by
      rw [frobenius_inner_posPart_negPart]; ring

end EntrywiseParts

section EPMModel

/-- The row-orthonormal Stiefel constraint domain $\mathbb{Q} = \{Q \mid Q Q^T = I_r\}$. -/
def rowOrthonormalSet (r rPlus : Type*) [DecidableEq r] [Fintype rPlus] :
    Set (Matrix r rPlus ℝ) :=
  {Q : Matrix r rPlus ℝ | Q * Qᵀ = 1}

theorem rowOrthonormalSet_def {r rPlus : Type*} [DecidableEq r] [Fintype rPlus] :
    rowOrthonormalSet r rPlus = {Q : Matrix r rPlus ℝ | Q * Qᵀ = 1} := by
  rfl

@[simp, grind =]
theorem mem_rowOrthonormalSet_iff {r rPlus : Type*} [DecidableEq r] [Fintype rPlus]
    {Q : Matrix r rPlus ℝ} :
    Q ∈ rowOrthonormalSet r rPlus ↔ Q * Qᵀ = 1 := by
  rfl

theorem mem_rowOrthonormalSet_iff_isOrthonormalCols {r rPlus : Type*} [DecidableEq r]
    [Fintype rPlus] {Q : Matrix r rPlus ℝ} :
    Q ∈ rowOrthonormalSet r rPlus ↔ Qᵀ.IsOrthonormalCols := by
  simp

/-- The polyhedral cone preimage domain $\mathbb{P} = \{P \mid W P \ge 0\}$. -/
def nonnegImageSet {n r : Type*} (rPlus : Type*) [Fintype r] (W : Matrix n r ℝ) :
    Set (Matrix r rPlus ℝ) :=
  {P : Matrix r rPlus ℝ | (W * P).IsEntrywiseNonneg}

theorem nonnegImageSet_def {n r rPlus : Type*} [Fintype r] (W : Matrix n r ℝ) :
    nonnegImageSet rPlus W = {P : Matrix r rPlus ℝ | (W * P).IsEntrywiseNonneg} := by
  rfl

@[simp, grind =]
theorem mem_nonnegImageSet_iff {n r rPlus : Type*} [Fintype r] {W : Matrix n r ℝ}
    {P : Matrix r rPlus ℝ} :
    P ∈ nonnegImageSet rPlus W ↔ (W * P).IsEntrywiseNonneg := by
  rfl

section Objective

variable {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r] [Fintype rPlus]

/-- Exterior point objective function
$f(X) = \frac{1}{4}\|X X^T - I_r\|_F^2 + \frac{\lambda}{2}\|(W X)_-\|_F^2$. -/
noncomputable def epmObj (W : Matrix n r ℝ) (lam : ℝ) (X : Matrix r rPlus ℝ) : ℝ :=
  (1 / 4 : ℝ) * ‖X * Xᵀ - 1‖ ^ 2 + (lam / 2) * ‖negPart (W * X)‖ ^ 2

theorem epmObj_def (W : Matrix n r ℝ) (lam : ℝ) (X : Matrix r rPlus ℝ) :
    epmObj W lam X = (1 / 4 : ℝ) * ‖X * Xᵀ - 1‖ ^ 2 + (lam / 2) * ‖negPart (W * X)‖ ^ 2 := by
  rfl

@[simp]
theorem epmObj_eq_zero_of_mem_inter {W : Matrix n r ℝ} {lam : ℝ} {X : Matrix r rPlus ℝ}
    (hQ : X ∈ rowOrthonormalSet r rPlus) (hP : X ∈ nonnegImageSet rPlus W) :
    epmObj W lam X = 0 := by
  have h1 : X * Xᵀ - 1 = 0 := sub_eq_zero.mpr hQ
  have h2 : negPart (W * X) = 0 := negPart_eq_zero_iff.mpr hP
  simp [epmObj, h1, h2]

theorem epmObj_nonneg {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (X : Matrix r rPlus ℝ) :
    0 ≤ epmObj W lam X := by
  rw [epmObj]
  positivity

/-- Frobenius gradient of `epmObj`:
$\nabla f(X) = (X X^T - I_r) X + \lambda W^T (W X)_-$. -/
noncomputable def epmGrad (W : Matrix n r ℝ) (lam : ℝ) (X : Matrix r rPlus ℝ) :
    Matrix r rPlus ℝ :=
  (X * Xᵀ - 1) * X + lam • (Wᵀ * negPart (W * X))

theorem epmGrad_def (W : Matrix n r ℝ) (lam : ℝ) (X : Matrix r rPlus ℝ) :
    epmGrad W lam X = (X * Xᵀ - 1) * X + lam • (Wᵀ * negPart (W * X)) := by
  rfl

/-- First-order stationarity predicate $\nabla f(X) = 0$. -/
def IsStationaryPoint (W : Matrix n r ℝ) (lam : ℝ) (X : Matrix r rPlus ℝ) : Prop :=
  epmGrad W lam X = 0

theorem isStationaryPoint_def (W : Matrix n r ℝ) (lam : ℝ) (X : Matrix r rPlus ℝ) :
    IsStationaryPoint W lam X = (epmGrad W lam X = 0) := by
  rfl

@[simp, grind =]
theorem isStationaryPoint_iff {W : Matrix n r ℝ} {lam : ℝ} {X : Matrix r rPlus ℝ} :
    IsStationaryPoint W lam X ↔ (X * Xᵀ - 1) * X + lam • (Wᵀ * negPart (W * X)) = 0 := by
  rfl

/-- Fixed-indicator polynomial piece
$f_T(X) = \frac{1}{4}\|X X^T - I_r\|_F^2 + \frac{\lambda}{2}\|(W X) \odot T\|_F^2$. -/
noncomputable def polyPieceObj (W : Matrix n r ℝ) (lam : ℝ) (T : Matrix n rPlus ℝ)
    (X : Matrix r rPlus ℝ) : ℝ :=
  (1 / 4 : ℝ) * ‖X * Xᵀ - 1‖ ^ 2 + (lam / 2) * ‖(W * X) ⊙ T‖ ^ 2

theorem polyPieceObj_def (W : Matrix n r ℝ) (lam : ℝ) (T : Matrix n rPlus ℝ)
    (X : Matrix r rPlus ℝ) :
    polyPieceObj W lam T X =
      (1 / 4 : ℝ) * ‖X * Xᵀ - 1‖ ^ 2 + (lam / 2) * ‖(W * X) ⊙ T‖ ^ 2 := by
  rfl

@[simp]
theorem polyPieceObj_negIndicator_self (W : Matrix n r ℝ) (lam : ℝ) (X : Matrix r rPlus ℝ) :
    polyPieceObj W lam (negIndicator (W * X)) X = epmObj W lam X := by
  simp [polyPieceObj, epmObj]

/-- Frobenius gradient of `polyPieceObj`:
$\nabla f_T(X) = (X X^T - I_r) X + \lambda W^T (((W X) \odot T) \odot T)$. -/
noncomputable def polyPieceGrad (W : Matrix n r ℝ) (lam : ℝ) (T : Matrix n rPlus ℝ)
    (X : Matrix r rPlus ℝ) : Matrix r rPlus ℝ :=
  (X * Xᵀ - 1) * X + lam • (Wᵀ * (((W * X) ⊙ T) ⊙ T))

theorem polyPieceGrad_def (W : Matrix n r ℝ) (lam : ℝ) (T : Matrix n rPlus ℝ)
    (X : Matrix r rPlus ℝ) :
    polyPieceGrad W lam T X = (X * Xᵀ - 1) * X + lam • (Wᵀ * (((W * X) ⊙ T) ⊙ T)) := by
  rfl

@[simp]
theorem polyPieceGrad_negIndicator_self (W : Matrix n r ℝ) (lam : ℝ) (X : Matrix r rPlus ℝ) :
    polyPieceGrad W lam (negIndicator (W * X)) X = epmGrad W lam X := by
  have h : ((W * X) ⊙ negIndicator (W * X)) ⊙ negIndicator (W * X) = negPart (W * X) := by
    rw [hadamard_assoc, hadamard_negIndicator_self, hadamard_self_negIndicator]
  rw [polyPieceGrad, epmGrad, h]

/-- Set of critical values of `epmObj W lam` attained at stationary points. -/
noncomputable def epmCriticalValues (W : Matrix n r ℝ) (lam : ℝ) : Set ℝ :=
  epmObj W lam '' {X : Matrix r rPlus ℝ | IsStationaryPoint W lam X}

theorem epmCriticalValues_def (W : Matrix n r ℝ) (lam : ℝ) :
    epmCriticalValues (rPlus := rPlus) W lam =
      epmObj W lam '' {X : Matrix r rPlus ℝ | IsStationaryPoint W lam X} := by
  rfl

@[simp, grind =]
theorem mem_epmCriticalValues_iff {W : Matrix n r ℝ} {lam v : ℝ} :
    v ∈ epmCriticalValues (rPlus := rPlus) W lam ↔
      ∃ X : Matrix r rPlus ℝ, IsStationaryPoint W lam X ∧ epmObj W lam X = v := by
  rfl

/-- Set of strictly positive critical values of `epmObj W lam`. -/
noncomputable def epmPosCriticalValues (W : Matrix n r ℝ) (lam : ℝ) : Set ℝ :=
  {v ∈ epmCriticalValues (rPlus := rPlus) W lam | 0 < v}

theorem epmPosCriticalValues_def (W : Matrix n r ℝ) (lam : ℝ) :
    epmPosCriticalValues (rPlus := rPlus) W lam =
      {v ∈ epmCriticalValues (rPlus := rPlus) W lam | 0 < v} := by
  rfl

@[simp, grind =]
theorem mem_epmPosCriticalValues_iff {W : Matrix n r ℝ} {lam v : ℝ} :
    v ∈ epmPosCriticalValues (rPlus := rPlus) W lam ↔
      v ∈ epmCriticalValues (rPlus := rPlus) W lam ∧ 0 < v := by
  rfl

end Objective

end EPMModel

end Papers.arxiv_2102_08048
