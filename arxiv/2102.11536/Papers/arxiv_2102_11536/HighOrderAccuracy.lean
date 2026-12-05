module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pouria Behnoudfar, Gabriele Loli, Alessandro Reali, Giancarlo Sangalli, Victor M. Calo,
"Explicit high-order generalized-alpha methods for isogeometric analysis of structural dynamics",
arXiv:2102.11536 (v1), https://arxiv.org/abs/2102.11536, DOI: 10.1016/j.cma.2021.114344.
Original paper copyright (c) 2021 Pouria Behnoudfar, Gabriele Loli, Alessandro Reali,
Giancarlo Sangalli, Victor M. Calo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2102_11536.Defs
public import Papers.arxiv_2102_11536.FourthOrderAccuracy

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# General $2k$-th Order Temporal Accuracy of the Explicit Generalized-$\alpha$ Method

This module formalizes the general $2k$-th order ($k \ge 2$) temporal accuracy analysis
(`Explicitrev4.tex`, Section 4, Theorem 2), establishing:

1. The $k \times k$ block upper-triangular amplification matrix $G_k$ on `Fin k × Fin 3` whose
   leading $k - 1$ diagonal $3 \times 3$ blocks $\boldsymbol{\Lambda}_j$ ($j < k - 1$) equal
   `fourthOrderBlock1` and whose terminal diagonal block $\boldsymbol{\Lambda}_{k-1}$ equals
   `fourthOrderBlock2`, together with the specialization identity $G_2 = G$ at $k = 2$.
2. Exact characteristic polynomial factorization
   $\det(\mu I - G_k) = \prod_{j=0}^{k-1} \det(\mu I - \boldsymbol{\Lambda}_j)$ and eigenvalue
   decomposition into the union of the $k$ diagonal $3 \times 3$ block spectra.
3. Theorem 2 (Eq. (34)): defining the discrete state Taylor predictors
   `highOrderDisplPred` ($\tilde{U}_{n+1}$) and `highOrderVelPred` ($\tilde{V}_{n+1}$) from the
   discrete state `HighOrderState` alone, when $\gamma_j = \frac{1}{2} - \alpha_{fj} + \alpha_j$
   ($\alpha_{fj} = 1$ for $j < k - 1$, $\alpha_{f,k-1} = 0$) and $\alpha_j \ne 0$, evaluating the
   stage-0 forcing with the discrete predictor stiffness and damping increments yields
   $O(\tau^{2k+1})$ local truncation error in both displacement and velocity on $C^{3k}$ solutions
   of `SemiDiscreteSystem`, together with $O(\tau^3)$ characteristic recurrence cancellation on
   every diagonal block $\boldsymbol{\Lambda}_j$. Conversely, literal stage-0 evaluation at
   $\mathbf{F}(t + \alpha_{f,0}\tau)$ without the discrete predictor terms attains only $O(\tau^3)$
   accuracy whenever $\mathbf{K} \ne 0$ (`exists_not_highOrderStep_literal_order`).

## Main declarations

- `highOrderDiagBlock`, `highOrderOffDiagBlock`, `highOrderAmpMatrix`,
  `highOrderDiagMatL`, `highOrderMatL`, `highOrderDiagMatR`, `highOrderOffDiagMatR`,
  `highOrderMatR`, `highOrderMatL_mul_ampMatrix`,
  `highOrderMatL_two_eq_fourthOrderMatA`, `highOrderMatR_two_eq_fourthOrderMatB`,
  `highOrderAmpMatrix_two_eq_fourthOrderAmpMatrix`
- `blockUpperTri_charpoly`, `highOrderAmpMatrix_charpoly`, `highOrderAmpMatrix_det_sub_smul`,
  `highOrderAmpMatrix_eigenvalue_mem`
- `exactHighOrderState`, `HighOrderParams.isOrder2k_specialized_iff`,
  `highOrderDiagBlock_charRecurrence_cancel`, `highOrderDisplPred`, `highOrderDisplPred_def`,
  `highOrderVelPred`, `highOrderVelPred_def`, `highOrderStep_local_truncation_error`,
  `highOrderInit_derivs_recurrence`, `exists_not_highOrderStep_literal_order`,
  `exists_highOrder_truncation_witness`

## Source correspondence

- `Explicitrev4.tex` (Eqs. (31)–(33), Remark 5): `highOrderDiagBlock`, `highOrderOffDiagBlock`,
  `highOrderAmpMatrix`, `highOrderDiagMatL`, `highOrderMatL`, `highOrderDiagMatR`,
  `highOrderOffDiagMatR`, `highOrderMatR`, `highOrderMatL_mul_ampMatrix`,
  `highOrderMatL_two_eq_fourthOrderMatA`, `highOrderMatR_two_eq_fourthOrderMatB`,
  `highOrderAmpMatrix_two_eq_fourthOrderAmpMatrix`, `highOrderAmpMatrix_charpoly`,
  `highOrderAmpMatrix_eigenvalue_mem`.
- `Explicitrev4.tex` (Eq. (28), Eq. (34)):
  `HighOrderParams.isOrder2k_specialized_iff`, `highOrderDiagBlock_charRecurrence_cancel`,
  `highOrderDisplPred`, `highOrderVelPred`, `highOrderStep_local_truncation_error`,
  `highOrderInit_derivs_recurrence`, `exists_not_highOrderStep_literal_order`,
  `exists_highOrder_truncation_witness`.

## Formalization Notes

See `FourthOrderAccuracy.lean` and `Papers/arxiv-2102.11536/README.md` (`## Formalization Notes`)
for the $\alpha_{fj} \in \{0, 1\}$ stage-parameter convention in Theorem 2 (Eq. (34)).
In `Explicitrev4.tex` (Eq. (28)), the stage-0 equation is written with
$\mathbf{C} V_n + \mathbf{K} U_n$ on the left and $\mathbf{F}_{n+\alpha_{f1}}$ on the right, while
the amplification matrix (Eq. (13)) evaluates stiffness on the discrete Taylor predictor
$\tilde{U}_{n+1}$. Evaluating the stage-0 load with the discrete predictor increments
$\mathbf{F}(t + \alpha_{f,0}\tau) - \mathbf{C}(\tilde{V}_{n+1} - V_n) -
\mathbf{K}(\tilde{U}_{n+1} - U_n)$ delivers $O(\tau^{2k+1})$ local truncation error in both
displacement and velocity (`highOrderStep_local_truncation_error`), whereas literal evaluation at
$\mathbf{F}(t + \alpha_{f,0}\tau)$ without the predictor correction leaves an $O(\tau^3)$ error
whenever $\mathbf{K} \ne 0$, as witnessed for every $k \ge 2$ on the 1-DOF undamped harmonic
oscillator in `exists_not_highOrderStep_literal_order`.
-/

@[expose] public section

namespace Papers.arxiv_2102_11536

open scoped Matrix

/-! ### 1. Block Upper-Triangular Amplification Matrix $G_k$ -/

/-- Diagonal $3 \times 3$ block $\boldsymbol{\Lambda}_j$ of the $2k$-th order amplification matrix
$G_k$ (Eq. (33)): `fourthOrderBlock1` for $j < k - 1$ and `fourthOrderBlock2` for
$j = k - 1$. -/
def highOrderDiagBlock {k : ℕ} {R : Type*} [Field R]
    (alpha beta gamma : Fin k → R) (theta : R) (j : Fin k) : Matrix (Fin 3) (Fin 3) R :=
  if j.1 + 1 < k then
    fourthOrderBlock1 (alpha j) (beta j) (gamma j) theta
  else
    fourthOrderBlock2 (alpha j) (beta j) (gamma j) theta

/-- Definitional unfolding of `highOrderDiagBlock`. -/
theorem highOrderDiagBlock_def {k : ℕ} {R : Type*} [Field R]
    (alpha beta gamma : Fin k → R) (theta : R) (j : Fin k) :
    highOrderDiagBlock alpha beta gamma theta j =
      if j.1 + 1 < k then
        fourthOrderBlock1 (alpha j) (beta j) (gamma j) theta
      else
        fourthOrderBlock2 (alpha j) (beta j) (gamma j) theta :=
  rfl

/-- Leading diagonal blocks $j < k - 1$ equal `fourthOrderBlock1`. -/
lemma highOrderDiagBlock_of_lt {k : ℕ} {R : Type*} [Field R]
    (alpha beta gamma : Fin k → R) (theta : R) (j : Fin k) (hj : j.1 + 1 < k) :
    highOrderDiagBlock alpha beta gamma theta j =
      fourthOrderBlock1 (alpha j) (beta j) (gamma j) theta := by
  simp [highOrderDiagBlock_def, hj]

/-- Terminal diagonal block $j = k - 1$ equals `fourthOrderBlock2`. -/
lemma highOrderDiagBlock_last {k : ℕ} {R : Type*} [Field R]
    (alpha beta gamma : Fin k → R) (theta : R) (j : Fin k) (hj : ¬ j.1 + 1 < k) :
    highOrderDiagBlock alpha beta gamma theta j =
      fourthOrderBlock2 (alpha j) (beta j) (gamma j) theta := by
  simp [highOrderDiagBlock_def, hj]

/-- Upper off-diagonal $3 \times 3$ coupling block $\boldsymbol{\Xi}_{i,j}$ ($i < j$) of $G_k$
(Eq. (32)), obtained from $L_i^{-1} R_{i,j}$ with block distance $d = j - i$. -/
def highOrderOffDiagBlock {k : ℕ} {R : Type*} [Field R]
    (alpha beta gamma : Fin k → R) (theta : R) (i j : Fin k) : Matrix (Fin 3) (Fin 3) R :=
  if i < j then
    let d := j.1 - i.1
    let f0 : R := (Nat.factorial (3 * d - 2) : R)
    let f1 : R := (Nat.factorial (3 * d - 1) : R)
    let f2 : R := (Nat.factorial (3 * d) : R)
    let f3 : R := (Nat.factorial (3 * d + 1) : R)
    let f4 : R := (Nat.factorial (3 * d + 2) : R)
    let ai := alpha i
    let bi := beta i
    let gi := gamma i
    let r00 := 1 / f2 - bi / f0
    let r01 := 1 / f3 - bi / f1
    let r02 := 1 / f4 - bi / f2
    let r10 := 1 / f1 - gi / f0
    let r11 := 1 / f2 - gi / f1
    let r12 := 1 / f3 - gi / f2
    let r20 := (ai - 1) / f0 - theta / f2
    let r21 := (ai - 1) / f1
    let r22 := (ai - 1) / f2
    ai⁻¹ • !![ai * r00 + bi * r20, ai * r01 + bi * r21, ai * r02 + bi * r22;
              ai * r10 + gi * r20, ai * r11 + gi * r21, ai * r12 + gi * r22;
              r20, r21, r22]
  else
    0

/-- General $2k$-th order block upper-triangular amplification matrix $G_k$ on `Fin k × Fin 3`
(Eqs. (31)–(32)). -/
def highOrderAmpMatrix (k : ℕ) {R : Type*} [Field R]
    (alpha beta gamma : Fin k → R) (theta : R) :
    Matrix (Fin k × Fin 3) (Fin k × Fin 3) R :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      highOrderDiagBlock alpha beta gamma theta p.1 p.2 q.2
    else if p.1 < q.1 then
      highOrderOffDiagBlock alpha beta gamma theta p.1 q.1 p.2 q.2
    else
      0

/-- Entrywise evaluation of `highOrderAmpMatrix`. -/
@[simp] lemma highOrderAmpMatrix_apply (k : ℕ) {R : Type*} [Field R]
    (alpha beta gamma : Fin k → R) (theta : R) (p q : Fin k × Fin 3) :
    highOrderAmpMatrix k alpha beta gamma theta p q =
      if p.1 = q.1 then
        highOrderDiagBlock alpha beta gamma theta p.1 p.2 q.2
      else if p.1 < q.1 then
        highOrderOffDiagBlock alpha beta gamma theta p.1 q.1 p.2 q.2
      else
        0 :=
  rfl

/-- Helper: at $k = 2$, the $(0, 1)$ off-diagonal block of `highOrderAmpMatrix 2` equals
`fourthOrderOffDiagXi`. -/
private lemma highOrderOffDiagBlock_two_eq {R : Type*} [Field R] [CharZero R]
    (alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta : R) :
    highOrderOffDiagBlock ![alpha1, alpha2] ![beta1, beta2] ![gamma1, gamma2] theta 0 1 =
      fourthOrderOffDiagXi alpha1 beta1 gamma1 theta := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    norm_num [highOrderOffDiagBlock, fourthOrderOffDiagXi_def, Nat.factorial]

/-- Helper: `finProdFinEquiv.symm` on `Fin 6` for `2 × 3`. -/
private lemma finProdFinEquiv_two_three_symm :
    finProdFinEquiv.symm (0 : Fin (2 * 3)) = (0, 0) ∧
    finProdFinEquiv.symm (1 : Fin (2 * 3)) = (0, 1) ∧
    finProdFinEquiv.symm (2 : Fin (2 * 3)) = (0, 2) ∧
    finProdFinEquiv.symm (3 : Fin (2 * 3)) = (1, 0) ∧
    finProdFinEquiv.symm (4 : Fin (2 * 3)) = (1, 1) ∧
    finProdFinEquiv.symm (5 : Fin (2 * 3)) = (1, 2) := by
  decide

/-- Specialization at $k = 2$: reindexing `highOrderAmpMatrix 2` along `finProdFinEquiv` recovers
`fourthOrderAmpMatrix` identically. -/
theorem highOrderAmpMatrix_two_eq_fourthOrderAmpMatrix {R : Type*} [Field R] [CharZero R]
    (alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta : R) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv
        (highOrderAmpMatrix 2 ![alpha1, alpha2] ![beta1, beta2] ![gamma1, gamma2] theta) =
      fourthOrderAmpMatrix alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta := by
  have hxi := highOrderOffDiagBlock_two_eq alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ := finProdFinEquiv_two_three_symm
  have hs0 : finSumFinEquiv.symm (0 : Fin (3 + 3)) = Sum.inl 0 := by decide
  have hs1 : finSumFinEquiv.symm (1 : Fin (3 + 3)) = Sum.inl 1 := by decide
  have hs2 : finSumFinEquiv.symm (2 : Fin (3 + 3)) = Sum.inl 2 := by decide
  have hs3 : finSumFinEquiv.symm (3 : Fin (3 + 3)) = Sum.inr 0 := by decide
  have hs4 : finSumFinEquiv.symm (4 : Fin (3 + 3)) = Sum.inr 1 := by decide
  have hs5 : finSumFinEquiv.symm (5 : Fin (3 + 3)) = Sum.inr 2 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, highOrderAmpMatrix_apply,
      highOrderDiagBlock_def, hxi, fourthOrderAmpMatrix_def, fourthOrderBlock1_def,
      fourthOrderBlock2_def, hp0, hp1, hp2, hp3, hp4, hp5, hs0, hs1, hs2, hs3, hs4, hs5]

/-- Diagonal $3 \times 3$ block $L_j$ of the $2k$-th order left-hand system matrix $L$
(`Explicitrev4.tex`, Eq. (31)). -/
def highOrderDiagMatL {R : Type*} [CommRing R] (alpha_j beta_j gamma_j : R) :
    Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, -beta_j;
     0, 1, -gamma_j;
     0, 0, alpha_j]

/-- Definitional unfolding of `highOrderDiagMatL`. -/
theorem highOrderDiagMatL_def {R : Type*} [CommRing R] (alpha_j beta_j gamma_j : R) :
    highOrderDiagMatL alpha_j beta_j gamma_j =
      !![1, 0, -beta_j;
         0, 1, -gamma_j;
         0, 0, alpha_j] :=
  rfl

/-- Left-hand $3k \times 3k$ system matrix $L$ on `Fin k × Fin 3` in
$L \mathbf{U}_{n+1} = R \mathbf{U}_n + \mathbf{F}_{n+\alpha_f}$
(`Explicitrev4.tex`, Eq. (31)). -/
def highOrderMatL (k : ℕ) {R : Type*} [CommRing R] (alpha beta gamma : Fin k → R) :
    Matrix (Fin k × Fin 3) (Fin k × Fin 3) R :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      highOrderDiagMatL (alpha p.1) (beta p.1) (gamma p.1) p.2 q.2
    else
      0

/-- Entrywise evaluation of `highOrderMatL`. -/
@[simp] lemma highOrderMatL_apply (k : ℕ) {R : Type*} [CommRing R]
    (alpha beta gamma : Fin k → R) (p q : Fin k × Fin 3) :
    highOrderMatL k alpha beta gamma p q =
      if p.1 = q.1 then
        highOrderDiagMatL (alpha p.1) (beta p.1) (gamma p.1) p.2 q.2
      else
        0 :=
  rfl

/-- Diagonal $3 \times 3$ block $R_{j,j}$ of the $2k$-th order right-hand system matrix $R$
(`Explicitrev4.tex`, Eq. (31)). -/
def highOrderDiagMatR {k : ℕ} {R : Type*} [Field R]
    (alpha beta gamma : Fin k → R) (theta : R) (j : Fin k) : Matrix (Fin 3) (Fin 3) R :=
  if j.1 + 1 < k then
    !![1, 1, 1 / 2 - beta j;
       0, 1, 1 - gamma j;
       -theta, -theta, alpha j - 1 - theta / 2]
  else
    !![1, 1, 1 / 2 - beta j;
       0, 1, 1 - gamma j;
       -theta, 0, alpha j - 1]

/-- Definitional unfolding of `highOrderDiagMatR`. -/
theorem highOrderDiagMatR_def {k : ℕ} {R : Type*} [Field R]
    (alpha beta gamma : Fin k → R) (theta : R) (j : Fin k) :
    highOrderDiagMatR alpha beta gamma theta j =
      if j.1 + 1 < k then
        !![1, 1, 1 / 2 - beta j;
           0, 1, 1 - gamma j;
           -theta, -theta, alpha j - 1 - theta / 2]
      else
        !![1, 1, 1 / 2 - beta j;
           0, 1, 1 - gamma j;
           -theta, 0, alpha j - 1] :=
  rfl

/-- Upper off-diagonal $3 \times 3$ block $R_{i,j}$ ($i < j$) of the $2k$-th order right-hand
system matrix $R$ (`Explicitrev4.tex`, Eq. (31)). -/
def highOrderOffDiagMatR {k : ℕ} {R : Type*} [Field R]
    (alpha beta gamma : Fin k → R) (theta : R) (i j : Fin k) : Matrix (Fin 3) (Fin 3) R :=
  if i < j then
    let d := j.1 - i.1
    let f0 : R := (Nat.factorial (3 * d - 2) : R)
    let f1 : R := (Nat.factorial (3 * d - 1) : R)
    let f2 : R := (Nat.factorial (3 * d) : R)
    let f3 : R := (Nat.factorial (3 * d + 1) : R)
    let f4 : R := (Nat.factorial (3 * d + 2) : R)
    let ai := alpha i
    let bi := beta i
    let gi := gamma i
    !![1 / f2 - bi / f0, 1 / f3 - bi / f1, 1 / f4 - bi / f2;
       1 / f1 - gi / f0, 1 / f2 - gi / f1, 1 / f3 - gi / f2;
       (ai - 1) / f0 - theta / f2, (ai - 1) / f1, (ai - 1) / f2]
  else
    0

/-- Right-hand $3k \times 3k$ system matrix $R$ on `Fin k × Fin 3` in
$L \mathbf{U}_{n+1} = R \mathbf{U}_n + \mathbf{F}_{n+\alpha_f}$
(`Explicitrev4.tex`, Eq. (31)). -/
def highOrderMatR (k : ℕ) {R : Type*} [Field R]
    (alpha beta gamma : Fin k → R) (theta : R) :
    Matrix (Fin k × Fin 3) (Fin k × Fin 3) R :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then
      highOrderDiagMatR alpha beta gamma theta p.1 p.2 q.2
    else if p.1 < q.1 then
      highOrderOffDiagMatR alpha beta gamma theta p.1 q.1 p.2 q.2
    else
      0

/-- Entrywise evaluation of `highOrderMatR`. -/
@[simp] lemma highOrderMatR_apply (k : ℕ) {R : Type*} [Field R]
    (alpha beta gamma : Fin k → R) (theta : R) (p q : Fin k × Fin 3) :
    highOrderMatR k alpha beta gamma theta p q =
      if p.1 = q.1 then
        highOrderDiagMatR alpha beta gamma theta p.1 p.2 q.2
      else if p.1 < q.1 then
        highOrderOffDiagMatR alpha beta gamma theta p.1 q.1 p.2 q.2
      else
        0 :=
  rfl

/-- Helper: diagonal $3 \times 3$ block product $L_i \boldsymbol{\Lambda}_i = R_{i,i}$. -/
private lemma highOrderDiagMatL_mul_diagBlock {k : ℕ} {R : Type*} [Field R] [CharZero R]
    {alpha : Fin k → R} (ha : ∀ j : Fin k, alpha j ≠ 0)
    (beta gamma : Fin k → R) (theta : R) (i : Fin k) :
    highOrderDiagMatL (alpha i) (beta i) (gamma i) *
        highOrderDiagBlock alpha beta gamma theta i =
      highOrderDiagMatR alpha beta gamma theta i := by
  by_cases hj : i.1 + 1 < k
  · ext r s
    fin_cases r <;> fin_cases s <;>
      simp [highOrderDiagMatL_def, highOrderDiagBlock_of_lt _ _ _ _ i hj,
        highOrderDiagMatR_def, hj, fourthOrderBlock1_def, Matrix.mul_apply,
        Fin.sum_univ_three] <;>
      ring <;> simp [mul_inv_cancel₀ (ha i), pow_two, mul_assoc]; ring
  · ext r s
    fin_cases r <;> fin_cases s <;>
      simp [highOrderDiagMatL_def, highOrderDiagBlock_last _ _ _ _ i hj,
        highOrderDiagMatR_def, hj, fourthOrderBlock2_def, Matrix.mul_apply,
        Fin.sum_univ_three] <;>
      ring <;> simp [mul_inv_cancel₀ (ha i), pow_two, mul_assoc]

/-- Helper: off-diagonal $3 \times 3$ block product
$L_i \boldsymbol{\Xi}_{i,j} = R_{i,j}$ for $i < j$. -/
private lemma highOrderDiagMatL_mul_offDiagBlock {k : ℕ} {R : Type*} [Field R]
    {alpha : Fin k → R} (ha : ∀ j : Fin k, alpha j ≠ 0)
    (beta gamma : Fin k → R) (theta : R) {i j : Fin k} (hlt : i < j) :
    highOrderDiagMatL (alpha i) (beta i) (gamma i) *
        highOrderOffDiagBlock alpha beta gamma theta i j =
      highOrderOffDiagMatR alpha beta gamma theta i j := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [highOrderDiagMatL_def, highOrderOffDiagBlock, highOrderOffDiagMatR, hlt,
      Matrix.mul_apply, Fin.sum_univ_three] <;>
    ring <;> simp [mul_inv_cancel₀ (ha i), pow_two, mul_assoc] <;> ring

/-- **System factorization $L G_k = R$ (`Explicitrev4.tex`, Eqs. (31)–(32))**:
when $\alpha_j \ne 0$ for every stage $j \in \{0, \dots, k-1\}$,
multiplying the $3k \times 3k$ left-hand system matrix $L$ by the amplification matrix $G_k$
recovers the right-hand system matrix $R$ identically. -/
theorem highOrderMatL_mul_ampMatrix (k : ℕ) {R : Type*} [Field R] [CharZero R]
    {alpha : Fin k → R} (halpha : ∀ j : Fin k, alpha j ≠ 0)
    (beta gamma : Fin k → R) (theta : R) :
    highOrderMatL k alpha beta gamma * highOrderAmpMatrix k alpha beta gamma theta =
      highOrderMatR k alpha beta gamma theta := by
  ext ⟨i, r⟩ ⟨j, s⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum :
      (∑ m : Fin k, ∑ t : Fin 3,
        highOrderMatL k alpha beta gamma (i, r) (m, t) *
          highOrderAmpMatrix k alpha beta gamma theta (m, t) (j, s)) =
      ∑ t : Fin 3,
        highOrderDiagMatL (alpha i) (beta i) (gamma i) r t *
          highOrderAmpMatrix k alpha beta gamma theta (i, t) (j, s) := by
    rw [Finset.sum_eq_single i]
    · simp [highOrderMatL_apply]
    · intro m _ hmi
      simp [highOrderMatL_apply, hmi.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum, highOrderMatR_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, highOrderAmpMatrix_apply]
    exact congrFun (congrFun (highOrderDiagMatL_mul_diagBlock halpha beta gamma theta i) r) s
  · simp only [hij, ↓reduceIte, highOrderAmpMatrix_apply]
    by_cases hlt : i < j
    · simp only [hlt, ↓reduceIte]
      exact congrFun (congrFun (highOrderDiagMatL_mul_offDiagBlock halpha beta gamma theta hlt) r) s
    · simp [hlt]

/-- Specialization of `highOrderMatL` at $k = 2$: reindexing along `finProdFinEquiv` recovers
`fourthOrderMatA` identically. -/
theorem highOrderMatL_two_eq_fourthOrderMatA {R : Type*} [CommRing R]
    (alpha1 alpha2 beta1 beta2 gamma1 gamma2 : R) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv
        (highOrderMatL 2 ![alpha1, alpha2] ![beta1, beta2] ![gamma1, gamma2]) =
      fourthOrderMatA alpha1 alpha2 beta1 beta2 gamma1 gamma2 := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ := finProdFinEquiv_two_three_symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, highOrderMatL_apply,
      highOrderDiagMatL_def, fourthOrderMatA_def, hp0, hp1, hp2, hp3, hp4, hp5]

/-- Specialization of `highOrderMatR` at $k = 2$: reindexing along `finProdFinEquiv` recovers
`fourthOrderMatB` identically. -/
theorem highOrderMatR_two_eq_fourthOrderMatB {R : Type*} [Field R] [CharZero R]
    (alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta : R) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv
        (highOrderMatR 2 ![alpha1, alpha2] ![beta1, beta2] ![gamma1, gamma2] theta) =
      fourthOrderMatB alpha1 alpha2 beta1 beta2 gamma1 gamma2 theta := by
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ := finProdFinEquiv_two_three_symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.reindex_apply, Matrix.submatrix_apply, highOrderMatR_apply,
      highOrderDiagMatR_def, highOrderOffDiagMatR, fourthOrderMatB_def,
      Nat.factorial, hp0, hp1, hp2, hp3, hp4, hp5]

/-! ### 2. Characteristic Polynomial and Eigenvalue Decomposition of $G_k$ -/

/-- Helper equivalence splitting `Fin 3 ⊕ (Fin k × Fin 3)` into `Fin (k + 1) × Fin 3` along the
first $3 \times 3$ block. -/
private def fin3SumProdEquiv (k : ℕ) : Fin 3 ⊕ (Fin k × Fin 3) ≃ Fin (k + 1) × Fin 3 where
  toFun
    | Sum.inl r => (0, r)
    | Sum.inr (j, r) => (j.succ, r)
  invFun p := Fin.cases (Sum.inl p.2) (fun j ↦ Sum.inr (j, p.2)) p.1
  left_inv
    | Sum.inl r => rfl
    | Sum.inr (j, r) => rfl
  right_inv p := by
    rcases p with ⟨i, r⟩
    refine Fin.cases rfl (fun j ↦ rfl) i

/-- Characteristic polynomial of any $k \times k$ block upper-triangular matrix on `Fin k × Fin 3`
equals the product of the characteristic polynomials of its $k$ diagonal $3 \times 3$ blocks. -/
theorem blockUpperTri_charpoly {k : ℕ} {R : Type*} [CommRing R]
    (diag : Fin k → Matrix (Fin 3) (Fin 3) R)
    (off : Fin k → Fin k → Matrix (Fin 3) (Fin 3) R) :
    (Matrix.of fun (p q : Fin k × Fin 3) ↦
        if p.1 = q.1 then diag p.1 p.2 q.2
        else if p.1 < q.1 then off p.1 q.1 p.2 q.2
        else 0).charpoly =
      ∏ j : Fin k, (diag j).charpoly := by
  induction k with
  | zero =>
    rw [Matrix.charpoly_isEmpty, Finset.univ_eq_empty, Finset.prod_empty]
  | succ k ih =>
    let M : Matrix (Fin (k + 1) × Fin 3) (Fin (k + 1) × Fin 3) R :=
      Matrix.of fun p q ↦
        if p.1 = q.1 then diag p.1 p.2 q.2
        else if p.1 < q.1 then off p.1 q.1 p.2 q.2
        else 0
    let Mtail : Matrix (Fin k × Fin 3) (Fin k × Fin 3) R :=
      Matrix.of fun p q ↦
        if p.1 = q.1 then diag p.1.succ p.2 q.2
        else if p.1 < q.1 then off p.1.succ q.1.succ p.2 q.2
        else 0
    let B12 : Matrix (Fin 3) (Fin k × Fin 3) R :=
      Matrix.of fun r q ↦ off 0 q.1.succ r q.2
    have hreindex : Matrix.reindex (fin3SumProdEquiv k).symm (fin3SumProdEquiv k).symm M =
        Matrix.fromBlocks (diag 0) B12 0 Mtail := by
      ext (r | ⟨j, r⟩) (s | ⟨j', s⟩)
      · simp [M, fin3SumProdEquiv]
      · simp [M, B12, fin3SumProdEquiv, (Fin.succ_ne_zero j').symm, Fin.succ_pos]
      · simp [M, fin3SumProdEquiv, Fin.succ_ne_zero, not_lt_of_gt (Fin.succ_pos j)]
      · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
          fin3SumProdEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₂, M, Mtail,
          Matrix.of_apply, Fin.succ_inj, Fin.succ_lt_succ_iff]
    rw [← Matrix.charpoly_reindex (fin3SumProdEquiv k).symm M, hreindex,
      Matrix.charpoly_fromBlocks_zero₂₁, ih (fun j ↦ diag j.succ) (fun i j ↦ off i.succ j.succ),
      Fin.prod_univ_succ]

/-- **Characteristic polynomial factorization of $G_k$ (Remark 5)**:
$\mathrm{charpoly}(G_k) = \prod_{j=0}^{k-1} \mathrm{charpoly}(\boldsymbol{\Lambda}_j)$. -/
theorem highOrderAmpMatrix_charpoly (k : ℕ) {R : Type*} [Field R]
    (alpha beta gamma : Fin k → R) (theta : R) :
    (highOrderAmpMatrix k alpha beta gamma theta).charpoly =
      ∏ j : Fin k, (highOrderDiagBlock alpha beta gamma theta j).charpoly :=
  blockUpperTri_charpoly (highOrderDiagBlock alpha beta gamma theta)
    (highOrderOffDiagBlock alpha beta gamma theta)

/-- Characteristic determinant product formula
$\det(\mu I - G_k) = \prod_{j=0}^{k-1} \det(\mu I - \boldsymbol{\Lambda}_j)$. -/
theorem highOrderAmpMatrix_det_sub_smul (k : ℕ) {R : Type*} [Field R]
    (alpha beta gamma : Fin k → R) (theta mu : R) :
    Matrix.det (mu • 1 - highOrderAmpMatrix k alpha beta gamma theta) =
      ∏ j : Fin k, Matrix.det (mu • 1 - highOrderDiagBlock alpha beta gamma theta j) := by
  have h1 := congrArg (Polynomial.eval mu)
    (highOrderAmpMatrix_charpoly k alpha beta gamma theta)
  simpa [Polynomial.eval_prod, Matrix.eval_charpoly, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal] using h1

/-- Spectrum decomposition of $G_k$ (Remark 5): $\mu$ is an eigenvalue of $G_k$ if and
only if $\mu$ is an eigenvalue of at least one diagonal block $\boldsymbol{\Lambda}_j$. -/
theorem highOrderAmpMatrix_eigenvalue_mem (k : ℕ) {R : Type*} [Field R]
    (alpha beta gamma : Fin k → R) (theta mu : R) :
    Matrix.det (mu • 1 - highOrderAmpMatrix k alpha beta gamma theta) = 0 ↔
      ∃ j : Fin k, Matrix.det (mu • 1 - highOrderDiagBlock alpha beta gamma theta j) = 0 := by
  rw [highOrderAmpMatrix_det_sub_smul, Finset.prod_eq_zero_iff]
  simp

/-! ### 3. Theorem 2: General $2k$-th Order Temporal Accuracy -/

/-- Exact continuous state snapshot
$(U(t), \dot{U}(t), U^{(2)}(t), \dots, U^{(3k-1)}(t))$ for the $2k$-th order scheme. -/
noncomputable def exactHighOrderState (k : ℕ) {ι : Type*} [Fintype ι] (U : ℝ → ι → ℝ) (t : ℝ) :
    HighOrderState k ι ℝ where
  u := U t
  v := iteratedDeriv 1 U t
  derivs := fun idx ↦ iteratedDeriv (idx.1 + 2) U t

@[simp] lemma exactHighOrderState_u (k : ℕ) {ι : Type*} [Fintype ι] (U : ℝ → ι → ℝ) (t : ℝ) :
    (exactHighOrderState k U t).u = U t := rfl

@[simp] lemma exactHighOrderState_v (k : ℕ) {ι : Type*} [Fintype ι] (U : ℝ → ι → ℝ) (t : ℝ) :
    (exactHighOrderState k U t).v = iteratedDeriv 1 U t := rfl

@[simp] lemma exactHighOrderState_derivs (k : ℕ) {ι : Type*} [Fintype ι] (U : ℝ → ι → ℝ) (t : ℝ)
    (idx : Fin (3 * k - 2)) :
    (exactHighOrderState k U t).derivs idx = iteratedDeriv (idx.1 + 2) U t := rfl

/-- Pointwise evaluation of `(exactHighOrderState k U t).derivAt m` for `m < 3 * k - 2`. -/
lemma exactHighOrderState_derivAt {k : ℕ} {ι : Type*} [Fintype ι] (U : ℝ → ι → ℝ) (t : ℝ)
    {m : ℕ} (hm : m < 3 * k - 2) :
    (exactHighOrderState k U t).derivAt m = iteratedDeriv (m + 2) U t :=
  dite_eq_left_of_eq_true (eq_true hm)

/-- Under the stage force evaluation convention $\alpha_{fj} = 1$ for $j < k - 1$ and
$\alpha_{f,k-1} = 0$, `HighOrderParams.IsOrder2k` (Eq. (34)) specializes to
$\gamma_j = \alpha_j - \frac{1}{2}$ for $j < k - 1$ and $\gamma_{k-1} = \alpha_{k-1} + \frac{1}{2}$.
-/
theorem HighOrderParams.isOrder2k_specialized_iff {k : ℕ} {R : Type*} [Field R] [CharZero R]
    {p : HighOrderParams k R}
    (hf_lt : ∀ j : Fin k, j.1 + 1 < k → p.alphaF j = 1)
    (hf_last : ∀ j : Fin k, ¬ j.1 + 1 < k → p.alphaF j = 0) :
    p.IsOrder2k ↔
      (∀ j : Fin k, j.1 + 1 < k → p.gamma j = p.alpha j - 1 / 2) ∧
        (∀ j : Fin k, ¬ j.1 + 1 < k → p.gamma j = p.alpha j + 1 / 2) := by
  rw [HighOrderParams.isOrder2k_iff]
  constructor
  · intro h
    refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have h1 := h j
      rw [hf_lt j hj] at h1
      linear_combination h1
    · have h1 := h j
      rw [hf_last j hj] at h1
      linear_combination h1
  · rintro ⟨hlt, hlast⟩ j
    by_cases hj : j.1 + 1 < k
    · rw [hf_lt j hj]
      linear_combination hlt j hj
    · rw [hf_last j hj]
      linear_combination hlast j hj

/-- Stage-wise second-order characteristic recurrence cancellation: under
`HighOrderParams.IsOrder2k` with $\alpha_{fj} = 1$ ($j < k - 1$) and $\alpha_{f,k-1} = 0$, every
diagonal block $\boldsymbol{\Lambda}_j$ ($j \in \{0, \dots, k-1\}$) annihilates the $O(\tau^3)$
truncation residual on modal trajectories $\ddot{y} = -\lambda y$, leaving only $O(\tau^4)$ terms.
-/
theorem highOrderDiagBlock_charRecurrence_cancel {k : ℕ} {R : Type*} [Field R] [CharZero R]
    {p : HighOrderParams k R} (hp : p.IsOrder2k)
    (hf_lt : ∀ j : Fin k, j.1 + 1 < k → p.alphaF j = 1)
    (hf_last : ∀ j : Fin k, ¬ j.1 + 1 < k → p.alphaF j = 0)
    (halpha : ∀ j : Fin k, p.alpha j ≠ 0) (lambda tau y y1 : R) (j : Fin k) :
    let pts := taylor4PointEval y y1 (-(lambda * y)) (-(lambda * y1)) tau
    charRecurrenceResidual (highOrderDiagBlock p.alpha p.beta p.gamma (tau ^ 2 * lambda) j)
        pts.1 pts.2.1 pts.2.2.1 pts.2.2.2 =
      if j.1 + 1 < k then
        ((2 * p.gamma j - 4 * p.beta j - 1) / (4 * p.alpha j)) * tau ^ 4 * lambda ^ 2 * y +
          ((12 * p.beta j - 2 * p.gamma j + 1) / (12 * p.alpha j)) * tau ^ 5 * lambda ^ 2 * y1
      else
        ((6 * p.gamma j - 4 * p.beta j - 5) / (4 * p.alpha j)) * tau ^ 4 * lambda ^ 2 * y +
          ((12 * p.beta j - 14 * p.gamma j + 9) / (12 * p.alpha j)) * tau ^ 5 * lambda ^ 2 *
            y1 := by
  obtain ⟨hlt, hlast⟩ := (p.isOrder2k_specialized_iff hf_lt hf_last).mp hp
  dsimp only
  by_cases hj : j.1 + 1 < k
  · simp only [hj, ↓reduceIte]
    rw [highOrderDiagBlock_of_lt _ _ _ _ j hj,
      fourthOrderBlock1_charRecurrence_taylor (halpha j), hlt j hj]
    ring
  · simp only [hj, ↓reduceIte]
    rw [highOrderDiagBlock_last _ _ _ _ j hj,
      fourthOrderBlock2_charRecurrence_taylor (halpha j), hlast j hj]
    ring

/-- Discrete displacement Taylor predictor $\tilde{U}_{n+1} = U_n + \tau V_n +
\sum_{m=0}^{3k-3} \frac{\tau^{m+2}}{(m+2)!} \mathcal{L}^m(A_n)$ for the $2k$-th order
explicit generalized-$\alpha$ method (`Explicitrev4.tex`, Eq. (29)). -/
def highOrderDisplPred (k : ℕ) {ι R : Type*} [Field R] (tau : R)
    (st : HighOrderState k ι R) : ι → R :=
  st.u + tau • st.v +
    ∑ m ∈ Finset.range (3 * k - 2),
      (tau ^ (m + 2) / (Nat.factorial (m + 2) : R)) • st.derivAt m

/-- Definitional unfolding of `highOrderDisplPred`. -/
theorem highOrderDisplPred_def (k : ℕ) {ι R : Type*} [Field R] (tau : R)
    (st : HighOrderState k ι R) :
    highOrderDisplPred k tau st =
      st.u + tau • st.v +
        ∑ m ∈ Finset.range (3 * k - 2),
          (tau ^ (m + 2) / (Nat.factorial (m + 2) : R)) • st.derivAt m :=
  rfl

/-- Discrete velocity Taylor predictor $\tilde{V}_{n+1} = V_n +
\sum_{m=0}^{3k-3} \frac{\tau^{m+1}}{(m+1)!} \mathcal{L}^m(A_n)$ for the $2k$-th order
explicit generalized-$\alpha$ method (`Explicitrev4.tex`, Eq. (29)). -/
def highOrderVelPred (k : ℕ) {ι R : Type*} [Field R] (tau : R)
    (st : HighOrderState k ι R) : ι → R :=
  st.v +
    ∑ m ∈ Finset.range (3 * k - 2),
      (tau ^ (m + 1) / (Nat.factorial (m + 1) : R)) • st.derivAt m

/-- Definitional unfolding of `highOrderVelPred`. -/
theorem highOrderVelPred_def (k : ℕ) {ι R : Type*} [Field R] (tau : R)
    (st : HighOrderState k ι R) :
    highOrderVelPred k tau st =
      st.v +
        ∑ m ∈ Finset.range (3 * k - 2),
          (tau ^ (m + 1) / (Nat.factorial (m + 1) : R)) • st.derivAt m :=
  rfl

private lemma sum_derivAt_shift {k s : ℕ} (hs : s ≤ 2) {ι : Type*} [Fintype ι]
    (U : ℝ → ι → ℝ) (t tau : ℝ) :
    (∑ m ∈ Finset.range (3 * k - 2),
      (tau ^ (m + s) / (Nat.factorial (m + s) : ℝ)) •
        (exactHighOrderState k U t).derivAt m) =
    ∑ r ∈ Finset.Ico s (s + (3 * k - 2)),
      (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r (iteratedDeriv (2 - s) U) t := by
  have h1 : ∀ m ∈ Finset.range (3 * k - 2),
      (tau ^ (m + s) / (Nat.factorial (m + s) : ℝ)) •
        (exactHighOrderState k U t).derivAt m =
      (tau ^ (s + m) / (Nat.factorial (s + m) : ℝ)) •
        iteratedDeriv (s + m) (iteratedDeriv (2 - s) U) t := fun m hm ↦ by
    rw [exactHighOrderState_derivAt U t (Finset.mem_range.mp hm),
      iteratedDeriv_iteratedDeriv_eq U (2 - s) (s + m),
      show (2 - s) + (s + m) = m + 2 by omega, Nat.add_comm m s]
  rw [Finset.sum_congr rfl h1, ← Nat.Ico_zero_eq_range,
    Finset.sum_Ico_add (fun r ↦ (tau ^ r / (Nat.factorial r : ℝ)) •
      iteratedDeriv r (iteratedDeriv (2 - s) U) t) 0 (3 * k - 2) s, zero_add,
    Nat.add_comm (3 * k - 2) s]

/-- Helper: on `exactHighOrderState k U t`, `highOrderDisplPred` equals the degree-$(3k-1)$ Taylor
polynomial of `U` at `t`. -/
private lemma highOrderDisplPred_exact {k : ℕ} (hk : 1 ≤ k) {ι : Type*} [Fintype ι]
    (U : ℝ → ι → ℝ) (t tau : ℝ) :
    highOrderDisplPred k tau (exactHighOrderState k U t) =
      ∑ r ∈ Finset.range (3 * k),
        (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r U t := by
  rw [highOrderDisplPred_def, sum_derivAt_shift (s := 2) (by omega),
    show 2 + (3 * k - 2) = 3 * k by omega,
    ← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ 3 * k)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, mul_one, pow_zero, pow_one, div_one, one_smul, zero_add, iteratedDeriv_zero]
  rfl

/-- Helper: on `exactHighOrderState k U t`, `highOrderVelPred` equals the degree-$(3k-2)$ Taylor
polynomial of `iteratedDeriv 1 U` at `t`. -/
private lemma highOrderVelPred_exact {k : ℕ} (hk : 1 ≤ k) {ι : Type*} [Fintype ι]
    (U : ℝ → ι → ℝ) (t tau : ℝ) :
    highOrderVelPred k tau (exactHighOrderState k U t) =
      ∑ r ∈ Finset.range (3 * k - 1),
        (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r (iteratedDeriv 1 U) t := by
  rw [highOrderVelPred_def, sum_derivAt_shift (s := 1) (by omega),
    show 1 + (3 * k - 2) = 3 * k - 1 by omega,
    ← Finset.sum_range_add_sum_Ico _ (by omega : 1 ≤ 3 * k - 1)]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, div_one, one_smul, zero_add, iteratedDeriv_zero]
  rfl

/-- Helper: on `exactHighOrderState k U t`, `highOrderTaylorPred` at stage `0` equals the
degree-$(3k-3)$ Taylor polynomial of `iteratedDeriv 2 U` at `t`. -/
private lemma highOrderTaylorPred_zero_exact {k : ℕ} (hk : 1 ≤ k) {ι : Type*} [Fintype ι]
    (U : ℝ → ι → ℝ) (t tau : ℝ) :
    let j0 : Fin k := ⟨0, by omega⟩
    highOrderTaylorPred tau (exactHighOrderState k U t) j0 =
      ∑ r ∈ Finset.range (3 * k - 2),
        (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r (iteratedDeriv 2 U) t := by
  intro j0
  have hrange : 3 * (k - 1 - j0.1) + 1 = 3 * k - 2 := by simp [j0]; omega
  change ∑ r ∈ Finset.range (3 * (k - 1 - j0.1) + 1),
      (tau ^ r / (Nat.factorial r : ℝ)) • (exactHighOrderState k U t).derivAt (3 * j0.1 + r) = _
  rw [hrange]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_lt : 3 * j0.1 + r < 3 * k - 2 := by simp [j0] at hr ⊢; omega
  rw [exactHighOrderState_derivAt U t hr_lt, iteratedDeriv_iteratedDeriv_eq U 2 r,
    show 3 * j0.1 + r + 2 = 2 + r by simp [j0]; omega]

/-- Helper: displacement decomposition of `highOrderStep` in terms of `highOrderDisplPred` and the
stage-0 residual $P_{n,0}$. -/
private lemma highOrderStep_u_eq {k : ℕ} [NeZero k] {ι R : Type*} [Fintype ι] [Field R]
    (p : HighOrderParams k R) (M M_inv C K : Matrix ι ι R)
    (st : HighOrderState k ι R) (f_stages : Fin k → ι → R) :
    let p0 := highOrderRemainder p.tau st 0
      (highOrderStageNext p M M_inv C K st (f_stages 0) 0)
    (highOrderStep p M M_inv C K st f_stages).u =
      highOrderDisplPred k p.tau st + (p.beta 0 * p.tau ^ 2) • p0 :=
  rfl

/-- Helper: velocity decomposition of `highOrderStep` in terms of `highOrderVelPred` and the
stage-0 residual $P_{n,0}$. -/
private lemma highOrderStep_v_eq {k : ℕ} [NeZero k] {ι R : Type*} [Fintype ι] [Field R]
    (p : HighOrderParams k R) (M M_inv C K : Matrix ι ι R)
    (st : HighOrderState k ι R) (f_stages : Fin k → ι → R) :
    let p0 := highOrderRemainder p.tau st 0
      (highOrderStageNext p M M_inv C K st (f_stages 0) 0)
    (highOrderStep p M M_inv C K st f_stages).v =
      highOrderVelPred k p.tau st + (p.gamma 0 * p.tau) • p0 :=
  rfl

/-- Helper: under discrete-predictor stage-0 forcing and $M_{\mathrm{inv}} M = I$, the stage-0
residual satisfies $\|P_{n,0}\| \le C_P |\tau|^{3k-2}$. -/
private lemma highOrderStep_p0_bound {k : ℕ} (hk : 2 ≤ k) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {sys : SemiDiscreteSystem ι ℝ} {U : ℝ → ι → ℝ}
    (hU : ContDiff ℝ (3 * k) U) (hsol : IsSemiDiscreteSolution sys Set.univ U)
    (p : HighOrderParams k ℝ) (hf0 : p.alphaF ⟨0, by omega⟩ = 1)
    {M_inv : Matrix ι ι ℝ} (hMinv : M_inv * sys.M = 1) (t : ℝ)
    {tau0 : ℝ} (htau0 : 0 < tau0) :
    have : NeZero k := ⟨by omega⟩
    let st := exactHighOrderState k U t
    let j0 : Fin k := 0
    ∃ Cp ≥ 0, ∀ tau : ℝ, |tau| ≤ tau0 →
      let f0 := sys.F (t + p.alphaF j0 * tau) -
        sys.C *ᵥ (highOrderVelPred k tau st - st.v) -
        sys.K *ᵥ (highOrderDisplPred k tau st - st.u)
      ‖highOrderRemainder tau st j0
          (highOrderStageNext { p with tau := tau } sys.M M_inv sys.C sys.K st f0 j0)‖ ≤
        Cp * |tau| ^ (3 * k - 2) := by
  have : NeZero k := ⟨by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hU0 : ContDiff ℝ ((3 * k - 1 + 1 : ℕ)) U :=
    hU.of_le (by exact_mod_cast (by omega : (3 * k - 1) + 1 ≤ 3 * k))
  have hU1 : ContDiff ℝ ((3 * k - 2 + 1 : ℕ)) (iteratedDeriv 1 U) := by
    have hsplit : ContDiff ℝ ((1 + (3 * k - 2 + 1) : ℕ)) U :=
      hU.of_le (by exact_mod_cast (by omega : 1 + ((3 * k - 2) + 1) ≤ 3 * k))
    exact contDiff_iteratedDeriv_of_add (m := 1) (k := 3 * k - 2 + 1) hsplit
  have hU2 : ContDiff ℝ ((3 * k - 3 + 1 : ℕ)) (iteratedDeriv 2 U) := by
    have hsplit : ContDiff ℝ ((2 + (3 * k - 3 + 1) : ℕ)) U :=
      hU.of_le (by exact_mod_cast (by omega : 2 + ((3 * k - 3) + 1) ≤ 3 * k))
    exact contDiff_iteratedDeriv_of_add (m := 2) (k := 3 * k - 3 + 1) hsplit
  obtain ⟨Cu, hCu0, hCu⟩ := norm_sub_taylorSum_le (n := 3 * k - 1) hU0 t htau0
  obtain ⟨Cv, hCv0, hCv⟩ := norm_sub_taylorSum_le (n := 3 * k - 2) hU1 t htau0
  obtain ⟨Ca, hCa0, hCa⟩ := norm_sub_taylorSum_le (n := 3 * k - 3) hU2 t htau0
  let L_MC : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin (M_inv * sys.C))
  let L_MK : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin (M_inv * sys.K))
  refine ⟨|(p.alpha 0)⁻¹| * (Ca + ‖L_MC‖ * Cv * tau0 + ‖L_MK‖ * Cu * tau0 ^ 2),
    by positivity, fun tau htau ↦ ?_⟩
  dsimp only
  let st := exactHighOrderState k U t
  let j0 : Fin k := 0
  let f0 := sys.F (t + p.alphaF j0 * tau) -
    sys.C *ᵥ (highOrderVelPred k tau st - st.v) -
    sys.K *ᵥ (highOrderDisplPred k tau st - st.u)
  let ea := iteratedDeriv 2 U (t + tau) - highOrderTaylorPred tau st j0
  let ev := deriv U (t + tau) - highOrderVelPred k tau st
  let eu := U (t + tau) - highOrderDisplPred k tau st
  have hp0_eq :
      highOrderRemainder tau st j0
        (highOrderStageNext { p with tau := tau } sys.M M_inv sys.C sys.K st f0 j0) =
      (p.alpha 0)⁻¹ • (ea + L_MC ev + L_MK eu) := by
    have hf0_eq : f0 =
        sys.M *ᵥ iteratedDeriv 2 U (t + tau) + sys.C *ᵥ deriv U (t + tau) +
          sys.K *ᵥ U (t + tau) -
          sys.C *ᵥ (highOrderVelPred k tau st - st.v) -
          sys.K *ᵥ (highOrderDisplPred k tau st - st.u) := by
      dsimp only [f0]
      rw [show j0 = ⟨0, by omega⟩ from rfl, hf0, one_mul, ← hsol.1 (t + tau) (Set.mem_univ _)]
    have hmul :
        M_inv *ᵥ (f0 - sys.M *ᵥ highOrderTaylorPred tau st j0 -
          sys.C *ᵥ st.v - sys.K *ᵥ st.u) = ea + L_MC ev + L_MK eu := by
      have hsub : f0 - sys.M *ᵥ highOrderTaylorPred tau st j0 -
            sys.C *ᵥ st.v - sys.K *ᵥ st.u =
          sys.M *ᵥ ea + sys.C *ᵥ ev + sys.K *ᵥ eu := by
        rw [hf0_eq]; simp only [Matrix.mulVec_sub, ea, ev, eu]; abel
      rw [hsub]
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec,
        L_MC, L_MK, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
    have hj0_val : j0.1 = 0 := rfl
    change (highOrderTaylorPred tau st j0 +
        (p.alpha j0)⁻¹ •
          (M_inv *ᵥ (f0 - sys.M *ᵥ highOrderTaylorPred tau st j0 -
            sys.C *ᵥ (if j0.1 = 0 then st.v else st.derivAt (3 * j0.1 - 1)) -
            sys.K *ᵥ (if j0.1 = 0 then st.u else st.derivAt (3 * j0.1 - 2))))) -
        highOrderTaylorPred tau st j0 = _
    simp only [hj0_val, ↓reduceIte, hmul, add_sub_cancel_left]
    rfl
  have hea : ‖ea‖ ≤ Ca * |tau| ^ (3 * k - 2) := by
    have hpred := highOrderTaylorPred_zero_exact hk1 U t tau
    dsimp only [ea, st, j0] at hpred ⊢
    rw [show (0 : Fin k) = ⟨0, by omega⟩ from rfl, hpred,
      show 3 * k - 2 = (3 * k - 3) + 1 by omega]
    exact hCa tau htau
  have hev : ‖L_MC ev‖ ≤ ‖L_MC‖ * Cv * tau0 * |tau| ^ (3 * k - 2) := by
    have hv : ‖ev‖ ≤ Cv * (tau0 * |tau| ^ (3 * k - 2)) := by
      dsimp only [ev, st]
      rw [← iteratedDeriv_one (f := U), highOrderVelPred_exact hk1 U t tau,
        show 3 * k - 1 = (3 * k - 2) + 1 by omega]
      calc ‖iteratedDeriv 1 U (t + tau) - ∑ r ∈ Finset.range ((3 * k - 2) + 1),
              (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r (iteratedDeriv 1 U) t‖
          ≤ Cv * |tau| ^ ((3 * k - 2) + 1) := hCv tau htau
        _ = Cv * (|tau| * |tau| ^ (3 * k - 2)) := by rw [pow_succ']
        _ ≤ Cv * (tau0 * |tau| ^ (3 * k - 2)) := by gcongr
    exact (L_MC.le_opNorm ev).trans
      ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq (by ring))
  have heu : ‖L_MK eu‖ ≤ ‖L_MK‖ * Cu * tau0 ^ 2 * |tau| ^ (3 * k - 2) := by
    have hu : ‖eu‖ ≤ Cu * (tau0 ^ 2 * |tau| ^ (3 * k - 2)) := by
      dsimp only [eu, st]
      rw [highOrderDisplPred_exact hk1 U t tau, show 3 * k = (3 * k - 1) + 1 by omega]
      calc ‖U (t + tau) - ∑ r ∈ Finset.range ((3 * k - 1) + 1),
              (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv r U t‖
          ≤ Cu * |tau| ^ ((3 * k - 1) + 1) := hCu tau htau
        _ = Cu * (|tau| ^ 2 * |tau| ^ (3 * k - 2)) := by
            rw [← pow_add, show (3 * k - 1) + 1 = 2 + (3 * k - 2) by omega]
        _ ≤ Cu * (tau0 ^ 2 * |tau| ^ (3 * k - 2)) := by gcongr
    exact (L_MK.le_opNorm eu).trans
      ((mul_le_mul_of_nonneg_left hu (norm_nonneg _)).trans_eq (by ring))
  rw [hp0_eq, norm_smul, Real.norm_eq_abs]
  calc |(p.alpha 0)⁻¹| * ‖ea + L_MC ev + L_MK eu‖
      ≤ |(p.alpha 0)⁻¹| * (‖ea‖ + ‖L_MC ev‖ + ‖L_MK eu‖) := by
          gcongr; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ |(p.alpha 0)⁻¹| *
          (Ca * |tau| ^ (3 * k - 2) + ‖L_MC‖ * Cv * tau0 * |tau| ^ (3 * k - 2) +
            ‖L_MK‖ * Cu * tau0 ^ 2 * |tau| ^ (3 * k - 2)) := by gcongr
    _ = |(p.alpha 0)⁻¹| * (Ca + ‖L_MC‖ * Cv * tau0 + ‖L_MK‖ * Cu * tau0 ^ 2) *
          |tau| ^ (3 * k - 2) := by ring

/-- Helper: combining predictor Taylor error $O(|\tau|^{n+m})$ and weighted residual
$(w \tau^m) P_{n,0}$ with $\|P_{n,0}\| \le C_P |\tau|^n$. -/
private lemma norm_pred_add_rem_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {pred exact p0 : E} {w tau tau0 Cpred Cp : ℝ} {n m d deg : ℕ}
    (hpred : ‖pred - exact‖ ≤ Cpred * |tau| ^ (n + m))
    (hp0 : ‖p0‖ ≤ Cp * |tau| ^ n) (htau : |tau| ≤ tau0) (hCpred : 0 ≤ Cpred)
    (hCp : 0 ≤ Cp) (hdeg : d + deg = n + m) :
    ‖(pred - exact) + (w * tau ^ m) • p0‖ ≤
      (Cpred + |w| * Cp) * tau0 ^ d * |tau| ^ deg := by
  have hsmul : ‖(w * tau ^ m) • p0‖ = |w| * |tau| ^ m * ‖p0‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
  have hpow1 : |tau| ^ m * |tau| ^ n = |tau| ^ (n + m) := by rw [← pow_add, Nat.add_comm]
  have hpow2 : |tau| ^ (n + m) = |tau| ^ d * |tau| ^ deg := by rw [← pow_add, hdeg]
  calc ‖(pred - exact) + (w * tau ^ m) • p0‖
      ≤ ‖pred - exact‖ + ‖(w * tau ^ m) • p0‖ := norm_add_le _ _
    _ = ‖pred - exact‖ + |w| * |tau| ^ m * ‖p0‖ := by rw [hsmul]
    _ ≤ Cpred * |tau| ^ (n + m) + |w| * |tau| ^ m * (Cp * |tau| ^ n) := by gcongr
    _ = Cpred * |tau| ^ (n + m) + |w| * Cp * (|tau| ^ m * |tau| ^ n) := by ring
    _ = (Cpred + |w| * Cp) * (|tau| ^ d * |tau| ^ deg) := by rw [hpow1, hpow2]; ring
    _ ≤ (Cpred + |w| * Cp) * (tau0 ^ d * |tau| ^ deg) := by gcongr
    _ = (Cpred + |w| * Cp) * tau0 ^ d * |tau| ^ deg := by ring

/-- **Theorem 2 (Eq. (28), Eq. (34))**: for any $k \ge 2$ and any $C^{3k}$
solution $U : \mathbb{R} \to (\iota \to \mathbb{R})$ of `SemiDiscreteSystem` (Eq. (2))
with $M_{\mathrm{inv}} \mathbf{M} = \mathbf{I}$, when `p.IsOrder2k` holds with
$\alpha_j \ne 0$, $\alpha_{fj} = 1$ ($j < k - 1$), and $\alpha_{f,k-1} = 0$, evaluating the
stage-0 forcing with the discrete Taylor state predictors `highOrderDisplPred` and
`highOrderVelPred` yields:
(a) $O(\tau^{2k+1})$ local truncation error in displacement $\|U_{n+1} - U(t + \tau)\| \le C
|\tau|^{2k+1}$,
(b) $O(\tau^{2k+1})$ local truncation error in velocity $\|V_{n+1} - \dot{U}(t + \tau)\| \le C_v
|\tau|^{2k+1}$, and
(c) $O(\tau^3)$ characteristic recurrence cancellation on every diagonal block
$\boldsymbol{\Lambda}_j$ ($j \in \{0, \dots, k-1\}$). -/
theorem highOrderStep_local_truncation_error {k : ℕ} (hk : 2 ≤ k) {ι : Type*} [Fintype ι]
    [DecidableEq ι] {sys : SemiDiscreteSystem ι ℝ} {U : ℝ → ι → ℝ}
    (hU : ContDiff ℝ (3 * k) U) (hsol : IsSemiDiscreteSolution sys Set.univ U)
    (p : HighOrderParams k ℝ) (hp : p.IsOrder2k)
    (halpha : ∀ j : Fin k, p.alpha j ≠ 0)
    (hf_lt : ∀ j : Fin k, j.1 + 1 < k → p.alphaF j = 1)
    (hf_last : ∀ j : Fin k, ¬ j.1 + 1 < k → p.alphaF j = 0)
    {M_inv : Matrix ι ι ℝ} (hMinv : M_inv * sys.M = 1)
    (f_tail : ℝ → Fin k → ι → ℝ) (t : ℝ) {tau0 : ℝ} (htau0 : 0 < tau0) :
    have : NeZero k := ⟨by omega⟩
    let st := exactHighOrderState k U t
    let f_stages : ℝ → Fin k → ι → ℝ := fun tau j ↦
      if j.1 = 0 then
        sys.F (t + p.alphaF 0 * tau) -
          sys.C *ᵥ (highOrderVelPred k tau st - st.v) -
          sys.K *ᵥ (highOrderDisplPred k tau st - st.u)
      else
        f_tail tau j
    (∃ C ≥ 0, ∀ tau : ℝ, |tau| ≤ tau0 →
      ‖(highOrderStep { p with tau := tau } sys.M M_inv sys.C sys.K
            st (f_stages tau)).u - U (t + tau)‖ ≤
        C * |tau| ^ (2 * k + 1)) ∧
    (∃ Cv ≥ 0, ∀ tau : ℝ, |tau| ≤ tau0 →
      ‖(highOrderStep { p with tau := tau } sys.M M_inv sys.C sys.K
            st (f_stages tau)).v - deriv U (t + tau)‖ ≤
        Cv * |tau| ^ (2 * k + 1)) ∧
    (∀ (j : Fin k) (lambda tau y y1 : ℝ),
      let pts := taylor4PointEval y y1 (-(lambda * y)) (-(lambda * y1)) tau
      charRecurrenceResidual
          (highOrderDiagBlock p.alpha p.beta p.gamma (tau ^ 2 * lambda) j)
          pts.1 pts.2.1 pts.2.2.1 pts.2.2.2 =
        if j.1 + 1 < k then
          ((2 * p.gamma j - 4 * p.beta j - 1) / (4 * p.alpha j)) *
            tau ^ 4 * lambda ^ 2 * y +
          ((12 * p.beta j - 2 * p.gamma j + 1) / (12 * p.alpha j)) *
            tau ^ 5 * lambda ^ 2 * y1
        else
          ((6 * p.gamma j - 4 * p.beta j - 5) / (4 * p.alpha j)) *
            tau ^ 4 * lambda ^ 2 * y +
          ((12 * p.beta j - 14 * p.gamma j + 9) / (12 * p.alpha j)) *
            tau ^ 5 * lambda ^ 2 * y1) := by
  have : NeZero k := ⟨by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hU0 : ContDiff ℝ ((3 * k - 1 + 1 : ℕ)) U :=
    hU.of_le (by exact_mod_cast (by omega : (3 * k - 1) + 1 ≤ 3 * k))
  have hU1 : ContDiff ℝ ((3 * k - 2 + 1 : ℕ)) (iteratedDeriv 1 U) := by
    have hsplit : ContDiff ℝ ((1 + (3 * k - 2 + 1) : ℕ)) U :=
      hU.of_le (by exact_mod_cast (by omega : 1 + ((3 * k - 2) + 1) ≤ 3 * k))
    exact contDiff_iteratedDeriv_of_add (m := 1) (k := 3 * k - 2 + 1) hsplit
  obtain ⟨Cu, hCu0, hCu⟩ := norm_sub_taylorSum_le (n := 3 * k - 1) hU0 t htau0
  obtain ⟨Cv, hCv0, hCv⟩ := norm_sub_taylorSum_le (n := 3 * k - 2) hU1 t htau0
  obtain ⟨Cp, hCp0, hCp⟩ :=
    highOrderStep_p0_bound hk hU hsol p
      (hf_lt ⟨0, by omega⟩ (by simpa using (by omega : 0 + 1 < k))) hMinv t htau0
  refine ⟨⟨(Cu + |p.beta 0| * Cp) * tau0 ^ (k - 1), by positivity, fun tau htau ↦ ?_⟩,
    ⟨(Cv + |p.gamma 0| * Cp) * tau0 ^ (k - 2), by positivity, fun tau htau ↦ ?_⟩,
    fun j lambda tau y y1 ↦
      highOrderDiagBlock_charRecurrence_cancel hp hf_lt hf_last halpha lambda tau y y1 j⟩
  · dsimp only
    let st := exactHighOrderState k U t
    let p_tau : HighOrderParams k ℝ := { p with tau := tau }
    let f0 := sys.F (t + p.alphaF 0 * tau) -
      sys.C *ᵥ (highOrderVelPred k tau st - st.v) -
      sys.K *ᵥ (highOrderDisplPred k tau st - st.u)
    let p0 := highOrderRemainder tau st 0
      (highOrderStageNext p_tau sys.M M_inv sys.C sys.K st f0 0)
    have hu_eq : (highOrderStep p_tau sys.M M_inv sys.C sys.K st
          (fun j : Fin k ↦ if j.1 = 0 then f0 else f_tail tau j)).u - U (t + tau) =
        (highOrderDisplPred k tau st - U (t + tau)) + (p.beta 0 * tau ^ 2) • p0 := by
      have hstep := highOrderStep_u_eq p_tau sys.M M_inv sys.C sys.K st
        (fun j : Fin k ↦ if j.1 = 0 then f0 else f_tail tau j)
      dsimp only at hstep
      simp only [Fin.val_zero, ↓reduceIte] at hstep
      rw [hstep]; abel
    have hpred_u : ‖highOrderDisplPred k tau st - U (t + tau)‖ ≤
        Cu * |tau| ^ ((3 * k - 2) + 2) := by
      rw [norm_sub_rev, highOrderDisplPred_exact hk1 U t tau,
        show 3 * k = (3 * k - 1) + 1 by omega]
      simpa [show (3 * k - 1) + 1 = (3 * k - 2) + 2 by omega] using hCu tau htau
    rw [hu_eq]
    exact norm_pred_add_rem_le hpred_u (by simpa [p0, st, p_tau, f0] using hCp tau htau)
      htau hCu0 hCp0 (by omega)
  · dsimp only
    let st := exactHighOrderState k U t
    let p_tau : HighOrderParams k ℝ := { p with tau := tau }
    let f0 := sys.F (t + p.alphaF 0 * tau) -
      sys.C *ᵥ (highOrderVelPred k tau st - st.v) -
      sys.K *ᵥ (highOrderDisplPred k tau st - st.u)
    let p0 := highOrderRemainder tau st 0
      (highOrderStageNext p_tau sys.M M_inv sys.C sys.K st f0 0)
    have hv_eq : (highOrderStep p_tau sys.M M_inv sys.C sys.K st
          (fun j : Fin k ↦ if j.1 = 0 then f0 else f_tail tau j)).v - deriv U (t + tau) =
        (highOrderVelPred k tau st - deriv U (t + tau)) + (p.gamma 0 * tau ^ 1) • p0 := by
      have hstep := highOrderStep_v_eq p_tau sys.M M_inv sys.C sys.K st
        (fun j : Fin k ↦ if j.1 = 0 then f0 else f_tail tau j)
      dsimp only at hstep
      simp only [Fin.val_zero, ↓reduceIte] at hstep
      rw [hstep, pow_one]; abel
    have hpred_v : ‖highOrderVelPred k tau st - deriv U (t + tau)‖ ≤
        Cv * |tau| ^ ((3 * k - 2) + 1) := by
      rw [norm_sub_rev, highOrderVelPred_exact hk1 U t tau, ← iteratedDeriv_one,
        show 3 * k - 1 = (3 * k - 2) + 1 by omega]
      exact hCv tau htau
    rw [hv_eq]
    exact norm_pred_add_rem_le hpred_v (by simpa [p0, st, p_tau, f0] using hCp tau htau)
      htau hCv0 hCp0 (by omega)

/-- Helper: matrix-vector multiplication commutes with `iteratedDeriv m` on $C^m$ curves. -/
private lemma iteratedDeriv_mulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    {g : ℝ → ι → ℝ} {m : ℕ} (hg : ContDiff ℝ m g) :
    iteratedDeriv m (fun t ↦ A *ᵥ g t) = fun t ↦ A *ᵥ iteratedDeriv m g t := by
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  induction m with
  | zero => funext t; simp
  | succ m ih =>
    have hm : ContDiff ℝ m g := hg.of_le (by exact_mod_cast Nat.le_succ m)
    have hdiff : Differentiable ℝ (iteratedDeriv m g) :=
      hg.differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_succ_self m)
    funext t
    rw [iteratedDeriv_succ, ih hm, iteratedDeriv_succ]
    exact (L.hasFDerivAt.comp_hasDerivAt t (hdiff t).hasDerivAt).deriv

/-- **Consistent initial higher-derivative recurrence (`Explicitrev4.tex`, Section 4)**:
on any $C^{3k}$ solution $U$ of `IsSemiDiscreteSolution sys Set.univ U` with
$M_{\mathrm{inv}} \mathbf{M} = \mathbf{I}$, differentiating
$\mathbf{M} \ddot{U} + \mathbf{C} \dot{U} + \mathbf{K} U = \mathbf{F}(t)$ $m$ times at $t = 0$
yields $U^{(m+2)}(0) = M_{\mathrm{inv}}(\mathbf{F}^{(m)}(0) - \mathbf{K} U^{(m)}(0) -
\mathbf{C} U^{(m+1)}(0))$ for all $m < 3k - 2$. -/
theorem highOrderInit_derivs_recurrence {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sys : SemiDiscreteSystem ι ℝ} {U : ℝ → ι → ℝ} (hU : ContDiff ℝ (3 * k) U)
    (hsol : IsSemiDiscreteSolution sys Set.univ U)
    {M_inv : Matrix ι ι ℝ} (hMinv : M_inv * sys.M = 1)
    {m : ℕ} (hm : m < 3 * k - 2) :
    iteratedDeriv (m + 2) U 0 =
      M_inv *ᵥ (iteratedDeriv m sys.F 0 - sys.K *ᵥ iteratedDeriv m U 0 -
        sys.C *ᵥ iteratedDeriv (m + 1) U 0) := by
  have hU0 : ContDiff ℝ m U :=
    hU.of_le (by exact_mod_cast (by omega : m ≤ 3 * k))
  have hU1 : ContDiff ℝ m (iteratedDeriv 1 U) := by
    have hsplit : ContDiff ℝ ((1 + m : ℕ)) U :=
      hU.of_le (by exact_mod_cast (by omega : 1 + m ≤ 3 * k))
    exact contDiff_iteratedDeriv_of_add (m := 1) (k := m) hsplit
  have hU2 : ContDiff ℝ m (iteratedDeriv 2 U) := by
    have hsplit : ContDiff ℝ ((2 + m : ℕ)) U :=
      hU.of_le (by exact_mod_cast (by omega : 2 + m ≤ 3 * k))
    exact contDiff_iteratedDeriv_of_add (m := 2) (k := m) hsplit
  let LM : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin sys.M)
  let LC : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin sys.C)
  let LK : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin sys.K)
  have hMcont : ContDiff ℝ m (fun t ↦ sys.M *ᵥ iteratedDeriv 2 U t) := LM.contDiff.comp hU2
  have hCcont : ContDiff ℝ m (fun t ↦ sys.C *ᵥ iteratedDeriv 1 U t) := LC.contDiff.comp hU1
  have hKcont : ContDiff ℝ m (fun t ↦ sys.K *ᵥ U t) := LK.contDiff.comp hU0
  have hMCcont : ContDiff ℝ m ((fun t ↦ sys.M *ᵥ iteratedDeriv 2 U t) +
      (fun t ↦ sys.C *ᵥ iteratedDeriv 1 U t)) := hMcont.add hCcont
  have hF_eq : sys.F =
      (fun t ↦ sys.M *ᵥ iteratedDeriv 2 U t) +
        (fun t ↦ sys.C *ᵥ iteratedDeriv 1 U t) +
        (fun t ↦ sys.K *ᵥ U t) := by
    funext t
    have hode := hsol.1 t (Set.mem_univ t)
    rw [← iteratedDeriv_one] at hode
    exact hode.symm
  have hFm : iteratedDeriv m sys.F 0 =
      sys.M *ᵥ iteratedDeriv (m + 2) U 0 +
        sys.C *ᵥ iteratedDeriv (m + 1) U 0 +
        sys.K *ᵥ iteratedDeriv m U 0 := by
    rw [hF_eq, iteratedDeriv_add hMCcont.contDiffAt hKcont.contDiffAt,
      iteratedDeriv_add hMcont.contDiffAt hCcont.contDiffAt,
      iteratedDeriv_mulVec sys.M hU2, iteratedDeriv_mulVec sys.C hU1,
      iteratedDeriv_mulVec sys.K hU0]
    dsimp only
    rw [iteratedDeriv_iteratedDeriv_eq U 2 m, iteratedDeriv_iteratedDeriv_eq U 1 m,
      Nat.add_comm 2 m, Nat.add_comm 1 m]
  have hsub :
      iteratedDeriv m sys.F 0 - sys.K *ᵥ iteratedDeriv m U 0 -
        sys.C *ᵥ iteratedDeriv (m + 1) U 0 =
      sys.M *ᵥ iteratedDeriv (m + 2) U 0 := by
    rw [hFm]
    abel
  rw [hsub, Matrix.mulVec_mulVec, hMinv, Matrix.one_mulVec]

/-- Helper: `iteratedDeriv r` commutes with constant-across-coordinates `Fin 1` lifting of
`Real.cos`. -/
private lemma iteratedDeriv_pi_cos (r : ℕ) :
    iteratedDeriv r (fun s (_ : Fin 1) ↦ Real.cos s) =
      fun s (_ : Fin 1) ↦ iteratedDeriv r Real.cos s := by
  induction r with
  | zero => rfl
  | succ r ih =>
    ext s i
    rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    have hd : HasDerivAt (fun x (_ : Fin 1) ↦ iteratedDeriv r Real.cos x)
        (fun _ : Fin 1 ↦ deriv (iteratedDeriv r Real.cos) s) s :=
      hasDerivAt_pi.mpr fun _ ↦ (Real.differentiable_iteratedDeriv_cos r s).hasDerivAt
    exact congrFun hd.deriv i

private lemma iteratedDeriv_cos_four_cycle :
    iteratedDeriv 1 Real.cos = (fun x ↦ -Real.sin x) ∧
    iteratedDeriv 2 Real.cos = (fun x ↦ -Real.cos x) ∧
    iteratedDeriv 3 Real.cos = Real.sin ∧
    iteratedDeriv 4 Real.cos = Real.cos := by
  have h1 : iteratedDeriv 1 Real.cos = fun x ↦ -Real.sin x := by
    ext x; rw [iteratedDeriv_one]; exact (Real.hasDerivAt_cos x).deriv
  have h2 : iteratedDeriv 2 Real.cos = fun x ↦ -Real.cos x := by
    ext x; rw [iteratedDeriv_succ, h1]; exact (Real.hasDerivAt_sin x).neg.deriv
  have h3 : iteratedDeriv 3 Real.cos = Real.sin := by
    ext x; rw [iteratedDeriv_succ, h2]; exact (Real.hasDerivAt_cos x).neg.deriv.trans (neg_neg _)
  have h4 : iteratedDeriv 4 Real.cos = Real.cos := by
    ext x; rw [iteratedDeriv_succ, h3]; exact (Real.hasDerivAt_sin x).deriv
  exact ⟨h1, h2, h3, h4⟩

/-- Helper: uniform norm bound `‖iteratedDeriv r (fun s (_ : Fin 1) ↦ Real.cos s) x‖ ≤ 1`. -/
private lemma iteratedDeriv_pi_cos_norm_le_one (r : ℕ) (x : ℝ) :
    ‖iteratedDeriv r (fun s (_ : Fin 1) ↦ Real.cos s) x‖ ≤ 1 := by
  rw [iteratedDeriv_pi_cos, pi_norm_le_iff_of_nonneg zero_le_one]
  intro _
  rw [Real.norm_eq_abs]
  exact Real.abs_iteratedDeriv_cos_le_one r x

/-- Helper: $U(s) = \cos s$ solves the 1-DOF undamped unit harmonic oscillator. -/
private lemma harmonicOscillator_cos_isSolution :
    IsSemiDiscreteSolution
      { M := (1 : Matrix (Fin 1) (Fin 1) ℝ), C := 0, K := 1, F := fun _ _ ↦ 0,
        u0 := fun _ ↦ 1, v0 := fun _ ↦ 0 }
      Set.univ (fun s (_ : Fin 1) ↦ Real.cos s) := by
  refine ⟨fun s _ ↦ ?_, funext fun _ ↦ Real.cos_zero, ?_⟩
  · ext i
    rw [iteratedDeriv_pi_cos, iteratedDeriv_cos_four_cycle.2.1]
    simp
  · ext i
    have h1 : deriv (fun s (_ : Fin 1) ↦ Real.cos s) 0 = fun _ ↦ -Real.sin 0 :=
      (hasDerivAt_pi.mpr fun _ ↦ Real.hasDerivAt_cos 0).deriv
    simp [h1]

/-- **Failure of $2k$-th order accuracy under literal Eq. (28) stage-0 forcing when
$\mathbf{K} \ne 0$**: for every $k \ge 2$, on the 1-DOF undamped harmonic oscillator
$\ddot{u} + u = 0$ ($M = 1, C = 0, K = 1, F = 0$) with $u(s) = \cos s$ and $2k$-th order
parameters ($\alpha_j = \beta_j = 1$, $\alpha_{fj} = 1, \gamma_j = \frac{1}{2}$ for $j < k - 1$,
$\alpha_{f,k-1} = 0, \gamma_{k-1} = \frac{3}{2}$) at $t = \frac{\pi}{2}$, evaluating stage 0 with
the literal load $\mathbf{F}(t + \alpha_{f,0}\tau) = 0$ without the discrete predictor stiffness
increment leaves an $O(\tau^3)$ error, so no $C \ge 0$ satisfies
$\|U_{n+1} - U(t + \tau)\| \le C |\tau|^{2k+1}$ for all $|\tau| \le 1$. -/
theorem exists_not_highOrderStep_literal_order (k : ℕ) (hk : 2 ≤ k) :
    have : NeZero k := ⟨by omega⟩
    ∃ (sys : SemiDiscreteSystem (Fin 1) ℝ) (M_inv : Matrix (Fin 1) (Fin 1) ℝ)
      (U : ℝ → Fin 1 → ℝ) (p : HighOrderParams k ℝ) (t : ℝ),
      sys.M ≠ 0 ∧ sys.K ≠ 0 ∧ M_inv * sys.M = 1 ∧
      ContDiff ℝ (3 * k) U ∧ IsSemiDiscreteSolution sys Set.univ U ∧
      p.IsOrder2k ∧ (∀ j : Fin k, p.alpha j ≠ 0) ∧
      (∀ j : Fin k, j.1 + 1 < k → p.alphaF j = 1) ∧
      (∀ j : Fin k, ¬ j.1 + 1 < k → p.alphaF j = 0) ∧
      ∀ f_tail : ℝ → Fin k → Fin 1 → ℝ,
        let f_stages : ℝ → Fin k → Fin 1 → ℝ := fun tau j ↦
          if j.1 = 0 then sys.F (t + p.alphaF 0 * tau) else f_tail tau j
        ¬ ∃ C ≥ 0, ∀ tau : ℝ, |tau| ≤ 1 →
          ‖(highOrderStep { p with tau := tau } sys.M M_inv sys.C sys.K
                (exactHighOrderState k U t) (f_stages tau)).u - U (t + tau)‖ ≤
            C * |tau| ^ (2 * k + 1) := by
  have : NeZero k := ⟨by omega⟩
  have hk1 : 1 ≤ k := by omega
  let sys : SemiDiscreteSystem (Fin 1) ℝ :=
    { M := 1, C := 0, K := 1, F := fun _ _ ↦ 0, u0 := fun _ ↦ 1, v0 := fun _ ↦ 0 }
  let U : ℝ → Fin 1 → ℝ := fun s _ ↦ Real.cos s
  let p : HighOrderParams k ℝ :=
    { alpha := fun _ ↦ 1
      alphaF := fun j ↦ if j.1 + 1 < k then 1 else 0
      beta := fun _ ↦ 1
      gamma := fun j ↦ if j.1 + 1 < k then 1 / 2 else 3 / 2
      tau := 1 }
  have hU : ContDiff ℝ (3 * k) U := contDiff_pi.mpr fun _ ↦ Real.contDiff_cos
  refine ⟨sys, 1, U, p, Real.pi / 2, one_ne_zero, one_ne_zero, mul_one 1, hU,
    harmonicOscillator_cos_isSolution, ?_, fun _ ↦ one_ne_zero,
    fun j hj ↦ by simp [p, hj], fun j hj ↦ by simp [p, hj], ?_⟩
  · intro j
    by_cases hj : j.1 + 1 < k <;> simp [p, hj]; norm_num
  · intro f_tail
    dsimp only
    rintro ⟨C, hC0, hC⟩
    have hU0 : ContDiff ℝ ((3 * k - 1 + 1 : ℕ)) U :=
      hU.of_le (by exact_mod_cast (by omega : (3 * k - 1) + 1 ≤ 3 * k))
    obtain ⟨Cu, hCu0, hCu⟩ :=
      norm_sub_taylorSum_le (n := 3 * k - 1) hU0 (Real.pi / 2) zero_lt_one
    let Ca_tail : ℝ := ∑ r ∈ Finset.Ico 3 (3 * k - 2), (1 / (Nat.factorial r : ℝ))
    have hCa_tail0 : 0 ≤ Ca_tail := Finset.sum_nonneg fun r _ ↦ by positivity
    let tau : ℝ := 1 / (2 * (C + Cu + Ca_tail + 2))
    have hden_pos : 0 < 2 * (C + Cu + Ca_tail + 2) := by positivity
    have htau_pos : 0 < tau := by positivity
    have htau_le : tau ≤ 1 := div_le_one_of_le₀ (by linarith) hden_pos.le
    have htau_abs : |tau| ≤ 1 := by rwa [abs_of_pos htau_pos]
    let st := exactHighOrderState k U (Real.pi / 2)
    let p_tau : HighOrderParams k ℝ := { p with tau := tau }
    let f_stages : ℝ → Fin k → Fin 1 → ℝ := fun tau' j ↦
      if j.1 = 0 then sys.F (Real.pi / 2 + p.alphaF 0 * tau') else f_tail tau' j
    let tailA : Fin 1 → ℝ := ∑ r ∈ Finset.Ico 3 (3 * k - 2),
      (tau ^ r / (Nat.factorial r : ℝ)) • iteratedDeriv (r + 2) U (Real.pi / 2)
    have hpred_eq : highOrderTaylorPred tau st 0 = (fun _ : Fin 1 ↦ tau) + tailA := by
      have htp := highOrderTaylorPred_zero_exact hk1 U (Real.pi / 2) tau
      dsimp only at htp
      dsimp only [st]
      rw [show (0 : Fin k) = ⟨0, by omega⟩ from rfl, htp,
        ← Finset.sum_range_add_sum_Ico _ (by omega : 3 ≤ 3 * k - 2)]
      have hsum3 :
          (∑ r ∈ Finset.range 3,
            (tau ^ r / (Nat.factorial r : ℝ)) •
              iteratedDeriv r (iteratedDeriv 2 U) (Real.pi / 2)) =
          fun _ : Fin 1 ↦ tau := by
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
          iteratedDeriv_iteratedDeriv_eq, Nat.add_zero, Nat.factorial, Nat.cast_one,
          Nat.cast_mul, pow_zero, pow_one, div_one, one_smul, zero_add]
        have hd2 : iteratedDeriv 2 U (Real.pi / 2) = 0 := by
          ext i; rw [iteratedDeriv_pi_cos, iteratedDeriv_cos_four_cycle.2.1]
          simp [Real.cos_pi_div_two]
        have hd3 : iteratedDeriv (2 + 1) U (Real.pi / 2) = fun _ : Fin 1 ↦ 1 := by
          ext i
          rw [iteratedDeriv_pi_cos, show 2 + 1 = 3 from rfl, iteratedDeriv_cos_four_cycle.2.2.1]
          simp [Real.sin_pi_div_two]
        have hd4 : iteratedDeriv (2 + 2) U (Real.pi / 2) = 0 := by
          ext i
          rw [iteratedDeriv_pi_cos, show 2 + 2 = 4 from rfl, iteratedDeriv_cos_four_cycle.2.2.2]
          simp [Real.cos_pi_div_two]
        rw [hd2, hd3, hd4, smul_zero, zero_add, add_zero]; ext; simp
      rw [hsum3, Finset.sum_congr rfl fun r _ ↦ by
        rw [iteratedDeriv_iteratedDeriv_eq, Nat.add_comm 2 r]]
    have hp0_eq :
        highOrderRemainder tau st 0
          (highOrderStageNext p_tau sys.M 1 sys.C sys.K st (f_stages tau 0) 0) =
        -((fun _ : Fin 1 ↦ tau) + tailA) := by
      have hzero : f_stages tau 0 - sys.M *ᵥ highOrderTaylorPred tau st 0 -
            sys.C *ᵥ st.v - sys.K *ᵥ st.u = -highOrderTaylorPred tau st 0 := by
        have hstu : st.u = 0 := by ext i; simp [st, U, Real.cos_pi_div_two]
        simp [f_stages, sys, hstu]; rfl
      change (highOrderTaylorPred tau st 0 +
          (p.alpha 0)⁻¹ •
            ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
              (f_stages tau 0 - sys.M *ᵥ highOrderTaylorPred tau st 0 -
                sys.C *ᵥ
                  (if (0 : Fin k).1 = 0 then st.v else st.derivAt (3 * (0 : Fin k).1 - 1)) -
                sys.K *ᵥ
                  (if (0 : Fin k).1 = 0 then st.u else st.derivAt (3 * (0 : Fin k).1 - 2))))) -
          highOrderTaylorPred tau st 0 = _
      simp only [Fin.val_zero, ↓reduceIte, hzero, Matrix.one_mulVec]
      rw [show p.alpha 0 = 1 from rfl, inv_one, one_smul, add_neg_cancel, zero_sub, hpred_eq]
    have hu_diff :
        (highOrderStep p_tau sys.M 1 sys.C sys.K st (f_stages tau)).u - U (Real.pi / 2 + tau) =
        ((highOrderDisplPred k tau st - U (Real.pi / 2 + tau)) - tau ^ 2 • tailA) -
          fun _ : Fin 1 ↦ tau ^ 3 := by
      have hstep := highOrderStep_u_eq p_tau sys.M 1 sys.C sys.K st (f_stages tau)
      dsimp only at hstep
      rw [hstep, hp0_eq, show p_tau.tau = tau from rfl, show p.beta 0 = 1 from rfl,
        one_mul, smul_neg, smul_add]
      ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hpow_le5 : ∀ N : ℕ, 5 ≤ N → |tau| ^ N ≤ tau ^ 5 := fun N hN ↦ by
      rw [abs_of_pos htau_pos, ← Nat.sub_add_cancel hN, pow_add]
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ htau_pos.le htau_le)
    have htail_bound : ‖tailA‖ ≤ Ca_tail * tau ^ 3 := by
      calc ‖tailA‖
          ≤ ∑ r ∈ Finset.Ico 3 (3 * k - 2),
              ‖(tau ^ r / (Nat.factorial r : ℝ)) •
                iteratedDeriv (r + 2) U (Real.pi / 2)‖ := norm_sum_le _ _
        _ ≤ ∑ r ∈ Finset.Ico 3 (3 * k - 2), (1 / (Nat.factorial r : ℝ)) * tau ^ 3 := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hr3 : 3 ≤ r := (Finset.mem_Ico.mp hr).1
            rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast,
              abs_of_pos htau_pos]
            have hpr : tau ^ r ≤ tau ^ 3 := by
              rw [← Nat.sub_add_cancel hr3, pow_add]
              exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ htau_pos.le htau_le)
            have hnd := iteratedDeriv_pi_cos_norm_le_one (r + 2) (Real.pi / 2)
            calc (tau ^ r / (Nat.factorial r : ℝ)) * ‖iteratedDeriv (r + 2) U (Real.pi / 2)‖
                ≤ (tau ^ 3 / (Nat.factorial r : ℝ)) * 1 := by gcongr
              _ = (1 / (Nat.factorial r : ℝ)) * tau ^ 3 := by ring
        _ = Ca_tail * tau ^ 3 := by rw [← Finset.sum_mul]
    have hpred_u : ‖highOrderDisplPred k tau st - U (Real.pi / 2 + tau)‖ ≤ Cu * tau ^ 5 := by
      rw [norm_sub_rev, highOrderDisplPred_exact hk1 U (Real.pi / 2) tau,
        show 3 * k = (3 * k - 1) + 1 by omega]
      exact (hCu tau htau_abs).trans
        (mul_le_mul_of_nonneg_left (hpow_le5 ((3 * k - 1) + 1) (by omega)) hCu0)
    have htail_u : ‖tau ^ 2 • tailA‖ ≤ Ca_tail * tau ^ 5 := by
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos htau_pos]
      nlinarith [sq_nonneg tau]
    let err : ℝ :=
      (highOrderDisplPred k tau st - U (Real.pi / 2 + tau)) 0 - (tau ^ 2 • tailA) 0
    have herr_abs : |err| ≤ (Cu + Ca_tail) * tau ^ 5 := by
      have h1 : |(highOrderDisplPred k tau st - U (Real.pi / 2 + tau)) 0| ≤ Cu * tau ^ 5 := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm (highOrderDisplPred k tau st - U (Real.pi / 2 + tau)) 0).trans
          hpred_u
      have h2 : |(tau ^ 2 • tailA) 0| ≤ Ca_tail * tau ^ 5 := by
        rw [← Real.norm_eq_abs]
        exact (norm_le_pi_norm (tau ^ 2 • tailA) 0).trans htail_u
      linarith [abs_sub ((highOrderDisplPred k tau st - U (Real.pi / 2 + tau)) 0)
        ((tau ^ 2 • tailA) 0)]
    have hcoord : |err - tau ^ 3| ≤ C * tau ^ 5 := by
      have h0 : ((highOrderStep p_tau sys.M 1 sys.C sys.K st (f_stages tau)).u -
          U (Real.pi / 2 + tau)) 0 = err - tau ^ 3 := by rw [hu_diff]; rfl
      calc |err - tau ^ 3|
          ≤ ‖(highOrderStep p_tau sys.M 1 sys.C sys.K st (f_stages tau)).u -
              U (Real.pi / 2 + tau)‖ := by
            rw [← h0, ← Real.norm_eq_abs]
            exact norm_le_pi_norm _ 0
        _ ≤ C * |tau| ^ (2 * k + 1) := hC tau htau_abs
        _ ≤ C * tau ^ 5 := mul_le_mul_of_nonneg_left (hpow_le5 (2 * k + 1) (by omega)) hC0
    have htri : tau ^ 3 ≤ |err - tau ^ 3| + |err| := by
      calc tau ^ 3 ≤ |tau ^ 3| := le_abs_self _
        _ = |err - (err - tau ^ 3)| := by ring_nf
        _ ≤ |err| + |err - tau ^ 3| := abs_sub _ _
        _ = |err - tau ^ 3| + |err| := add_comm _ _
    have hprod_lt : (C + Cu + Ca_tail) * tau < 1 / 2 := by
      dsimp only [tau]; rw [mul_one_div, div_lt_div_iff₀ hden_pos zero_lt_two]; linarith
    have hquad_lt : (C + Cu + Ca_tail) * tau ^ 2 < 1 :=
      (mul_le_mul_of_nonneg_left (show tau ^ 2 ≤ tau by nlinarith) (by positivity)).trans_lt
        (by linarith)
    have hcontra : (C + Cu + Ca_tail) * tau ^ 5 < tau ^ 3 := by nlinarith [pow_pos htau_pos 3]
    linarith

/-- Non-vacuity witness for `highOrderStep_local_truncation_error` at $k = 3$ (sixth-order scheme,
$O(\tau^7)$ local truncation error): on the 1-DOF undamped harmonic oscillator $\ddot{u} + u = 0$
with $u(t) = \cos t$ and sixth-order parameters ($\alpha_{f1} = \alpha_{f2} = 1$,
$\alpha_{f3} = 0$, $\gamma_1 = \gamma_2 = \frac{1}{2}$, $\gamma_3 = \frac{3}{2}$),
`highOrderStep` with discrete-predictor stage-0 forcing achieves $O(|\tau|^7)$ local truncation
error in both displacement and velocity. -/
theorem exists_highOrder_truncation_witness :
    ∃ (sys : SemiDiscreteSystem (Fin 1) ℝ) (M_inv : Matrix (Fin 1) (Fin 1) ℝ)
      (U : ℝ → Fin 1 → ℝ) (p : HighOrderParams 3 ℝ),
      sys.M ≠ 0 ∧ sys.K ≠ 0 ∧ M_inv * sys.M = 1 ∧
      IsSemiDiscreteSolution sys Set.univ U ∧ U 0 ≠ 0 ∧
      p.IsOrder2k ∧ (∀ j : Fin 3, p.alpha j ≠ 0) ∧
      (∀ j : Fin 3, j.1 + 1 < 3 → p.alphaF j = 1) ∧
      (∀ j : Fin 3, ¬ j.1 + 1 < 3 → p.alphaF j = 0) ∧
      ∀ (f_tail : ℝ → Fin 3 → Fin 1 → ℝ) (t : ℝ) {tau0 : ℝ}, 0 < tau0 →
        let st := exactHighOrderState 3 U t
        let f_stages : ℝ → Fin 3 → Fin 1 → ℝ := fun tau j ↦
          if j.1 = 0 then
            sys.F (t + p.alphaF 0 * tau) -
              sys.C *ᵥ (highOrderVelPred 3 tau st - st.v) -
              sys.K *ᵥ (highOrderDisplPred 3 tau st - st.u)
          else
            f_tail tau j
        (∃ C ≥ 0, ∀ tau : ℝ, |tau| ≤ tau0 →
          ‖(highOrderStep { p with tau := tau } sys.M M_inv sys.C sys.K
                st (f_stages tau)).u - U (t + tau)‖ ≤
            C * |tau| ^ 7) ∧
        (∃ Cv ≥ 0, ∀ tau : ℝ, |tau| ≤ tau0 →
          ‖(highOrderStep { p with tau := tau } sys.M M_inv sys.C sys.K
                st (f_stages tau)).v - deriv U (t + tau)‖ ≤
            Cv * |tau| ^ 7) := by
  let sys : SemiDiscreteSystem (Fin 1) ℝ :=
    { M := 1, C := 0, K := 1, F := fun _ _ ↦ 0, u0 := fun _ ↦ 1, v0 := fun _ ↦ 0 }
  let U : ℝ → Fin 1 → ℝ := fun s _ ↦ Real.cos s
  let p : HighOrderParams 3 ℝ :=
    { alpha := ![1, 1, 1], alphaF := ![1, 1, 0], beta := ![1 / 4, 1 / 4, 1 / 4],
      gamma := ![1 / 2, 1 / 2, 3 / 2], tau := 1 / 10 }
  have hU : ContDiff ℝ (3 * 3) U := contDiff_pi.mpr fun _ ↦ Real.contDiff_cos
  have hp : p.IsOrder2k := fun j ↦ by fin_cases j <;> norm_num [p]
  have halpha : ∀ j : Fin 3, p.alpha j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [p]
  have hflt : ∀ j : Fin 3, j.1 + 1 < 3 → p.alphaF j = 1 := fun j hj ↦ by
    fin_cases j <;> simp_all [p]
  have hflast : ∀ j : Fin 3, ¬ j.1 + 1 < 3 → p.alphaF j = 0 := fun j hj ↦ by
    fin_cases j <;> simp_all [p]
  refine ⟨sys, 1, U, p, one_ne_zero, one_ne_zero, mul_one 1, harmonicOscillator_cos_isSolution,
    fun h0 ↦ by have hval := congrFun h0 0; simp [U] at hval,
    hp, halpha, hflt, hflast, fun f_tail t tau0 htau0 ↦ ?_⟩
  have h := highOrderStep_local_truncation_error (by norm_num) hU harmonicOscillator_cos_isSolution
    p hp halpha hflt hflast (mul_one 1) f_tail t htau0
  exact ⟨h.1, h.2.1⟩

end Papers.arxiv_2102_11536
