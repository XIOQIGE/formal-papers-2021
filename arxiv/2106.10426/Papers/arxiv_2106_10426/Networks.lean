module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yandong Shi, Hayoung Choi, Yuanming Shi,
   Yong Zhou, "Algorithm Unrolling for Massive Access via Deep Neural Network with Theoretical
   Guarantee", arXiv:2106.10426 (v1), https://arxiv.org/abs/2106.10426. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10426.Model

/-!
# IoT Signal Model, Group LASSO, ISTA-GS, Unrolled Networks, and Signal Classes

Formalizes the remaining system-model and architecture definitions from Sections II and III of
Shi, Choi, Shi, and Zhou (`arXiv:2106.10426v1`): the uplink IoT preamble model, complex and real
group LASSO problems, ISTA-GS and its proximal-gradient characterization, the three unrolled
networks (LISTA-GS, LISTA-GSCP, ALISTA-GS), the empirical training loss, and the bounded
group-sparse signal-noise classes $\mathcal{X}(\beta, s, \sigma)$ and
$\tilde{\mathcal{X}}(\beta, \tilde{\beta}, s, \sigma)$.

All theorems are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_10426.receivedPreambleSignal`,
  `Papers.arxiv_2106_10426.activityMatrix`,
  `Papers.arxiv_2106_10426.mmv_from_receivedPreambleSignal`.
- `Papers.arxiv_2106_10426.complexGroupLassoObj`,
  `Papers.arxiv_2106_10426.realGroupLassoObj`,
  `Papers.arxiv_2106_10426.complexGroupLassoObj_le_realGroupLassoObj`,
  `Papers.arxiv_2106_10426.realGroupLassoObj_realify_le`,
  `Papers.arxiv_2106_10426.istaGSIter`,
  `Papers.arxiv_2106_10426.istaGSIter_succ_isMinOn_prox`.
- `Papers.arxiv_2106_10426.listaGSIter`, `Papers.arxiv_2106_10426.listaGSCPIter`,
  `Papers.arxiv_2106_10426.alistaGSIter`,
  `Papers.arxiv_2106_10426.istaGSIter_eq_listaGSIter`,
  `Papers.arxiv_2106_10426.listaGSCPIter_eq_listaGSIter`,
  `Papers.arxiv_2106_10426.alistaGSIter_eq_listaGSCPIter`.
- `Papers.arxiv_2106_10426.signalNoiseClass`,
  `Papers.arxiv_2106_10426.boundedSignalNoiseClass`,
  `Papers.arxiv_2106_10426.trainingLoss`.

## Source correspondence

Corresponds to `LISTA.tex` (`arXiv:2106.10426v1`):
- Eqs. `\eqref{rs}`–`\eqref{mmv}`: `receivedPreambleSignal`, `activityMatrix`,
  `mmv_from_receivedPreambleSignal`.
- Eqs. `\eqref{probi}`, `\eqref{groupLASSO}` and Remark 1: `complexGroupLassoObj`,
  `realGroupLassoObj`, `complexGroupLassoObj_le_realGroupLassoObj`, `realGroupLassoObj_realify_le`.
- Eqs. `\eqref{ISTA}`–`\eqref{eq:ALISTA}`: `istaGSIter`, `listaGSIter`,
  `listaGSCPIter`, `alistaGSIter`.
- Eqs. `\eqref{train}`–`\eqref{tr:2}` and Section IV intro: `trainingLoss`,
  `signalNoiseClass`, `boundedSignalNoiseClass`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2106_10426

open scoped Matrix Matrix.Norms.Frobenius

section SignalModelAndGroupLasso

/-- Complex received preamble signal
$\bm{y}(\ell) = \sum_{n=1}^N \bm{h}_n a_n s_n(\ell) + \bm{z}(\ell)$ (`\eqref{rs}`). -/
noncomputable def receivedPreambleSignal {l m n : Type*} [Fintype n]
    (H : Matrix n m ℂ) (a : n → ℝ) (s : l → n → ℂ) (z : l → m → ℂ)
    (ell : l) (j : m) : ℂ :=
  (∑ i : n, H i j * (a i : ℂ) * s ell i) + z ell j

/-- Diagonal activity matrix $\bm{A} = \mathrm{diag}(a_1, \dots, a_N)$ (`\eqref{ms}`). -/
noncomputable def activityMatrix {n : Type*} [DecidableEq n] (a : n → ℝ) : Matrix n n ℂ :=
  Matrix.diagonal fun i ↦ (a i : ℂ)

/-- Equivalence between entrywise `receivedPreambleSignal` and matrix MMV equation
$\bm{Y} = \bm{S}\bm{A}\bm{H} + \bm{Z}$ (`\eqref{rs}`, `\eqref{ms}`). -/
theorem mmv_from_receivedPreambleSignal {l m n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix l n ℂ) (a : n → ℝ) (H : Matrix n m ℂ) (Z : Matrix l m ℂ)
    (ell : l) (j : m) :
    (S * activityMatrix a * H + Z) ell j =
      receivedPreambleSignal H a (fun t i ↦ S t i) (fun t k ↦ Z t k) ell j := by
  simp only [Matrix.add_apply, Matrix.mul_apply, activityMatrix, Matrix.diagonal_apply, mul_ite,
    mul_zero, receivedPreambleSignal]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (fun h ↦ absurd (Finset.mem_univ i) h)]
  simp [mul_comm, mul_left_comm]

/-- Group LASSO objective `\eqref{probi}` over complex matrices. -/
noncomputable def complexGroupLassoObj {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (Y : Matrix l m ℂ) (S : Matrix l n ℂ) (lam : ℝ) (X : Matrix n m ℂ) : ℝ :=
  (1 / 2 : ℝ) * ‖Y - S * X‖ ^ 2 + lam * complexMixedL21Norm X

/-- Real-valued group LASSO objective `\eqref{groupLASSO}`. -/
noncomputable def realGroupLassoObj {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    (Y : Matrix p r ℝ) (S : Matrix p q ℝ) (lam : ℝ) (X : Matrix q r ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖Y - S * X‖ ^ 2 + lam * X.rowL2L1Norm

lemma realGroupLassoObj_def {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    (Y : Matrix p r ℝ) (S : Matrix p q ℝ) (lam : ℝ) (X : Matrix q r ℝ) :
    realGroupLassoObj Y S lam X = (1 / 2 : ℝ) * ‖Y - S * X‖ ^ 2 + lam * X.rowL2L1Norm := by
  rfl

/-- Realification preserves the Group LASSO least-squares residual Frobenius norm identically. -/
theorem frobenius_realifyMat_sub_mul {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]
    (Y : Matrix l n ℂ) (S : Matrix l m ℂ) (X : Matrix m n ℂ) :
    ‖realifyMat Y - S.realify * realifyMat X‖ = ‖Y - S * X‖ := by
  rw [realify_mul_realifyMat, ← realifyMat_sub, frobenius_realifyMat]

private lemma complex_rowNorm_sq_eq_realify {m n : Type*} [Fintype n] (X : Matrix m n ℂ)
    (i : m) :
    ‖WithLp.toLp 2 (X i)‖ ^ 2 =
      (realifyMat X).rowL2Norm (Sum.inl i) ^ 2 +
        (realifyMat X).rowL2Norm (Sum.inr i) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Matrix.rowL2Norm_sq, Matrix.rowL2Norm_sq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [realifyMat_apply_inl, realifyMat_apply_inr]
  change ‖X i j‖ ^ 2 = (X i j).re ^ 2 + (X i j).im ^ 2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Two-sided row-grouping norm comparison (`Remark 1`): splitting complex rows into `2N` real
and imaginary rows satisfies `‖X‖_{2,1} ≤ ‖realifyMat X‖_{2,1} ≤ √2 ‖X‖_{2,1}`. -/
theorem complexMixedL21Norm_le_rowL2L1Norm_realifyMat {m n : Type*} [Fintype m] [Fintype n]
    (X : Matrix m n ℂ) :
    complexMixedL21Norm X ≤ (realifyMat X).rowL2L1Norm := by
  rw [complexMixedL21Norm_def, Matrix.rowL2L1Norm_def, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hc : ‖WithLp.toLp 2 (X i)‖ ^ 2 ≤
      ((realifyMat X).rowL2Norm (Sum.inl i) + (realifyMat X).rowL2Norm (Sum.inr i)) ^ 2 := by
    rw [complex_rowNorm_sq_eq_realify]
    have ha := Matrix.rowL2Norm_nonneg (realifyMat X) (Sum.inl i)
    have hb := Matrix.rowL2Norm_nonneg (realifyMat X) (Sum.inr i)
    nlinarith
  exact le_of_sq_le_sq hc
    (add_nonneg (Matrix.rowL2Norm_nonneg _ _) (Matrix.rowL2Norm_nonneg _ _))

/-- Upper bound complementary to `complexMixedL21Norm_le_rowL2L1Norm_realifyMat`:
`(realifyMat X).rowL2L1Norm ≤ √2 * complexMixedL21Norm X`. -/
theorem rowL2L1Norm_realifyMat_le {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) :
    (realifyMat X).rowL2L1Norm ≤ Real.sqrt 2 * complexMixedL21Norm X := by
  rw [complexMixedL21Norm_def, Matrix.rowL2L1Norm_def, Fintype.sum_sum_type,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by norm_num), complex_rowNorm_sq_eq_realify]
  nlinarith [sq_nonneg ((realifyMat X).rowL2Norm (Sum.inl i) -
    (realifyMat X).rowL2Norm (Sum.inr i))]

/-- Complex-to-real Group LASSO lower comparison (`\eqref{probi}` vs `\eqref{groupLASSO}`):
for `0 ≤ lam`, `complexGroupLassoObj Y S lam X ≤ realGroupLassoObj ...`. -/
theorem complexGroupLassoObj_le_realGroupLassoObj {l m n : Type*}
    [Fintype l] [Fintype m] [Fintype n] (Y : Matrix l n ℂ) (S : Matrix l m ℂ) {lam : ℝ}
    (hlam : 0 ≤ lam) (X : Matrix m n ℂ) :
    complexGroupLassoObj Y S lam X ≤
      realGroupLassoObj (realifyMat Y) S.realify lam (realifyMat X) := by
  rw [complexGroupLassoObj, realGroupLassoObj, frobenius_realifyMat_sub_mul]
  gcongr
  exact complexMixedL21Norm_le_rowL2L1Norm_realifyMat X

/-- Upper bound complementary to `complexGroupLassoObj_le_realGroupLassoObj`. -/
theorem realGroupLassoObj_realify_le {l m n : Type*}
    [Fintype l] [Fintype m] [Fintype n] (Y : Matrix l n ℂ) (S : Matrix l m ℂ) {lam : ℝ}
    (hlam : 0 ≤ lam) (X : Matrix m n ℂ) :
    realGroupLassoObj (realifyMat Y) S.realify lam (realifyMat X) ≤
      (1 / 2 : ℝ) * ‖Y - S * X‖ ^ 2 + Real.sqrt 2 * lam * complexMixedL21Norm X := by
  rw [realGroupLassoObj, frobenius_realifyMat_sub_mul]
  have hreg := mul_le_mul_of_nonneg_left (rowL2L1Norm_realifyMat_le X) hlam
  linarith

end SignalModelAndGroupLasso

section UnrolledNetworks

variable {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]

/-- ISTA-GS recursion `\eqref{ISTA}`:
$\tilde{\bm{X}}^{k+1} = \eta_{\lambda / C}(\tilde{\bm{X}}^k +
\frac{1}{C} \tilde{\bm{S}}^T (\tilde{\bm{Y}} - \tilde{\bm{S}} \tilde{\bm{X}}^k))$. -/
noncomputable def istaGSIter (Y : Matrix p r ℝ) (S : Matrix p q ℝ) (lam C : ℝ)
    (X0 : Matrix q r ℝ) : ℕ → Matrix q r ℝ
  | 0 => X0
  | k + 1 =>
    let Xk := istaGSIter Y S lam C X0 k
    msto (lam / C) (Xk + (1 / C) • (Sᵀ * (Y - S * Xk)))

lemma istaGSIter_zero (Y : Matrix p r ℝ) (S : Matrix p q ℝ) (lam C : ℝ) (X0 : Matrix q r ℝ) :
    istaGSIter Y S lam C X0 0 = X0 := by rfl

lemma istaGSIter_succ (Y : Matrix p r ℝ) (S : Matrix p q ℝ) (lam C : ℝ) (X0 : Matrix q r ℝ)
    (k : ℕ) :
    istaGSIter Y S lam C X0 (k + 1) =
      msto (lam / C)
        (istaGSIter Y S lam C X0 k + (1 / C) • (Sᵀ * (Y - S * istaGSIter Y S lam C X0 k))) := by
  rfl

/-- Proximal-gradient optimality of the ISTA-GS step via
`Optimization.isMinOn_prox_weightedGroupL21_iff_eq_blockSoftThreshold`:
each ISTA-GS update uniquely minimizes the linearized quadratic majorant plus `lam * ‖·‖_{2,1}`. -/
theorem istaGSIter_succ_isMinOn_prox (Y : Matrix p r ℝ) (S : Matrix p q ℝ)
    {lam C : ℝ} (hlam : 0 ≤ lam) (hC : 0 < C) (X0 : Matrix q r ℝ) (k : ℕ) :
    let Xk := istaGSIter Y S lam C X0 k
    let Zk := Xk + (1 / C) • (Sᵀ * (Y - S * Xk))
    IsMinOn (fun U : Matrix q r ℝ ↦ (C / 2) * ‖U - Zk‖ ^ 2 + lam * U.rowL2L1Norm)
      Set.univ (istaGSIter Y S lam C X0 (k + 1)) := by
  intro Xk Zk
  have hη : 0 < (1 / C) := one_div_pos.mpr hC
  have hbst : matRowPiLpEquiv q r (istaGSIter Y S lam C X0 (k + 1)) =
      Optimization.blockSoftThreshold ((1 / C) * lam) (matRowPiLpEquiv q r Zk) := by
    simp [istaGSIter_succ, Zk, Xk, msto_def, div_eq_inv_mul]
  have hmin := (Optimization.isMinOn_prox_weightedGroupL21_iff_eq_blockSoftThreshold
    hη hlam (matRowPiLpEquiv q r Zk)
    (matRowPiLpEquiv q r (istaGSIter Y S lam C X0 (k + 1)))).mpr hbst
  intro U _
  have hU : (1 / (2 * (1 / C))) *
      ‖matRowPiLpEquiv q r (istaGSIter Y S lam C X0 (k + 1)) - matRowPiLpEquiv q r Zk‖ ^ 2 +
      Optimization.weightedGroupL21 lam
        (matRowPiLpEquiv q r (istaGSIter Y S lam C X0 (k + 1))) ≤
      (1 / (2 * (1 / C))) * ‖matRowPiLpEquiv q r U - matRowPiLpEquiv q r Zk‖ ^ 2 +
      Optimization.weightedGroupL21 lam (matRowPiLpEquiv q r U) :=
    hmin (Set.mem_univ (matRowPiLpEquiv q r U))
  have hnorm_eq (A B : Matrix q r ℝ) :
      ‖matRowPiLpEquiv q r A - matRowPiLpEquiv q r B‖ = ‖A - B‖ := by
    rw [← map_sub, (matRowPiLpEquiv q r).norm_map]
  have hm21 (A : Matrix q r ℝ) :
      Optimization.weightedGroupL21 lam (matRowPiLpEquiv q r A) = lam * A.rowL2L1Norm := by
    rw [← weightedGroupL21_matRowPiLpEquiv A, Optimization.weightedGroupL21_def,
      Optimization.weightedGroupL21_def, one_mul]
  have hcoeff : 1 / (2 * (1 / C)) = C / 2 := by field_simp [hC.ne']
  change (C / 2) * ‖istaGSIter Y S lam C X0 (k + 1) - Zk‖ ^ 2 +
      lam * (istaGSIter Y S lam C X0 (k + 1)).rowL2L1Norm ≤
    (C / 2) * ‖U - Zk‖ ^ 2 + lam * U.rowL2L1Norm
  rw [hnorm_eq, hnorm_eq, hm21, hm21, hcoeff] at hU
  exact hU

/-- LISTA-GS unrolled RNN recursion `\eqref{eq:LISTA1}`:
`X^{k+1} = η_{θ^k}(W_1^k Y + W_2^k X^k)`. -/
noncomputable def listaGSIter (W1 : ℕ → Matrix q p ℝ) (W2 : ℕ → Matrix q q ℝ)
    (theta : ℕ → ℝ) (Y : Matrix p r ℝ) (X0 : Matrix q r ℝ) : ℕ → Matrix q r ℝ
  | 0 => X0
  | k + 1 => msto (theta k) (W1 k * Y + W2 k * listaGSIter W1 W2 theta Y X0 k)

lemma listaGSIter_zero (W1 : ℕ → Matrix q p ℝ) (W2 : ℕ → Matrix q q ℝ)
    (theta : ℕ → ℝ) (Y : Matrix p r ℝ) (X0 : Matrix q r ℝ) :
    listaGSIter W1 W2 theta Y X0 0 = X0 := by rfl

lemma listaGSIter_succ (W1 : ℕ → Matrix q p ℝ) (W2 : ℕ → Matrix q q ℝ)
    (theta : ℕ → ℝ) (Y : Matrix p r ℝ) (X0 : Matrix q r ℝ) (k : ℕ) :
    listaGSIter W1 W2 theta Y X0 (k + 1) =
      msto (theta k) (W1 k * Y + W2 k * listaGSIter W1 W2 theta Y X0 k) := by rfl

/-- Constant-parameter LISTA-GS reproduces ISTA-GS `\eqref{eq:ista}`. -/
theorem istaGSIter_eq_listaGSIter [DecidableEq q] (Y : Matrix p r ℝ) (S : Matrix p q ℝ)
    {lam C : ℝ} (X0 : Matrix q r ℝ) (k : ℕ) :
    istaGSIter Y S lam C X0 k =
      listaGSIter (fun _ ↦ (1 / C) • Sᵀ) (fun _ ↦ (1 - (1 / C) • (Sᵀ * S)))
        (fun _ ↦ lam / C) Y X0 k := by
  induction k with
  | zero => rw [istaGSIter_zero, listaGSIter_zero]
  | succ k ih =>
    rw [istaGSIter_succ, listaGSIter_succ, ih]
    congr 1
    rw [Matrix.mul_sub, smul_sub, Matrix.sub_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc]
    abel

/-- LISTA-GSCP unrolled RNN recursion `\eqref{eq:LISTA-CP}`:
$\tilde{\bm{X}}^{k+1} = \eta_{\theta^k}(\tilde{\bm{X}}^k +
(\bm{W}^k)^T (\tilde{\bm{Y}} - \tilde{\bm{S}} \tilde{\bm{X}}^k))$. -/
noncomputable def listaGSCPIter (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    (theta : ℕ → ℝ) (Y : Matrix p r ℝ) (X0 : Matrix q r ℝ) : ℕ → Matrix q r ℝ
  | 0 => X0
  | k + 1 =>
    let Xk := listaGSCPIter S W theta Y X0 k
    msto (theta k) (Xk + (W k)ᵀ * (Y - S * Xk))

lemma listaGSCPIter_zero (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    (theta : ℕ → ℝ) (Y : Matrix p r ℝ) (X0 : Matrix q r ℝ) :
    listaGSCPIter S W theta Y X0 0 = X0 := by rfl

lemma listaGSCPIter_succ (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    (theta : ℕ → ℝ) (Y : Matrix p r ℝ) (X0 : Matrix q r ℝ) (k : ℕ) :
    listaGSCPIter S W theta Y X0 (k + 1) =
      msto (theta k)
        (listaGSCPIter S W theta Y X0 k + (W k)ᵀ * (Y - S * listaGSCPIter S W theta Y X0 k)) := by
  rfl

/-- Weight coupling equivalence between LISTA-GSCP and LISTA-GS with
$\bm{W}_1^k = (\bm{W}^k)^T$ and $\bm{W}_2^k = \bm{I} - (\bm{W}^k)^T \tilde{\bm{S}}$. -/
theorem listaGSCPIter_eq_listaGSIter [DecidableEq q] (S : Matrix p q ℝ) (W : ℕ → Matrix p q ℝ)
    (theta : ℕ → ℝ) (Y : Matrix p r ℝ) (X0 : Matrix q r ℝ) (k : ℕ) :
    listaGSCPIter S W theta Y X0 k =
      listaGSIter (fun j ↦ (W j)ᵀ) (fun j ↦ 1 - (W j)ᵀ * S) theta Y X0 k := by
  induction k with
  | zero => rw [listaGSCPIter_zero, listaGSIter_zero]
  | succ k ih =>
    rw [listaGSCPIter_succ, listaGSIter_succ, ih]
    congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    abel

/-- ALISTA-GS unrolled RNN recursion `\eqref{eq:ALISTA}`:
$\tilde{\bm{X}}^{k+1} = \eta_{\theta^k}(\tilde{\bm{X}}^k +
\gamma^k \bm{W}^T (\tilde{\bm{Y}} - \tilde{\bm{S}} \tilde{\bm{X}}^k))$. -/
noncomputable def alistaGSIter (S : Matrix p q ℝ) (W : Matrix p q ℝ)
    (theta gamma : ℕ → ℝ) (Y : Matrix p r ℝ) (X0 : Matrix q r ℝ) : ℕ → Matrix q r ℝ
  | 0 => X0
  | k + 1 =>
    let Xk := alistaGSIter S W theta gamma Y X0 k
    msto (theta k) (Xk + (gamma k) • (Wᵀ * (Y - S * Xk)))

lemma alistaGSIter_zero (S : Matrix p q ℝ) (W : Matrix p q ℝ)
    (theta gamma : ℕ → ℝ) (Y : Matrix p r ℝ) (X0 : Matrix q r ℝ) :
    alistaGSIter S W theta gamma Y X0 0 = X0 := by rfl

lemma alistaGSIter_succ (S : Matrix p q ℝ) (W : Matrix p q ℝ)
    (theta gamma : ℕ → ℝ) (Y : Matrix p r ℝ) (X0 : Matrix q r ℝ) (k : ℕ) :
    alistaGSIter S W theta gamma Y X0 (k + 1) =
      msto (theta k)
        (alistaGSIter S W theta gamma Y X0 k +
          (gamma k) • (Wᵀ * (Y - S * alistaGSIter S W theta gamma Y X0 k))) := by
  rfl

/-- ALISTA-GS equals LISTA-GSCP with factored weights $\bm{W}^k = \gamma^k \bm{W}$. -/
theorem alistaGSIter_eq_listaGSCPIter (S : Matrix p q ℝ) (W : Matrix p q ℝ)
    (theta gamma : ℕ → ℝ) (Y : Matrix p r ℝ) (X0 : Matrix q r ℝ) (k : ℕ) :
    alistaGSIter S W theta gamma Y X0 k =
      listaGSCPIter S (fun j ↦ gamma j • W) theta Y X0 k := by
  induction k with
  | zero => rw [alistaGSIter_zero, listaGSCPIter_zero]
  | succ k ih =>
    rw [alistaGSIter_succ, listaGSCPIter_succ, ih]
    simp [Matrix.transpose_smul, Matrix.smul_mul]

end UnrolledNetworks

section SignalNoiseSetsAndTraining

/-- Signal-and-noise class $\mathcal{X}(\beta, s, \sigma)$ from Section IV:
group-row-sparse signals with row $\ell_2$-norms bounded by $\beta$, support size at most $s$,
and noise Frobenius norm bounded by $\sigma$. -/
def signalNoiseClass {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    (β : ℝ) (s : ℕ) (σ : ℝ) : Set (Matrix q r ℝ × Matrix p r ℝ) :=
  {pair | (∀ i : q, pair.1.rowL2Norm i ≤ β) ∧
    pair.1.nonzeroRowFinset.card ≤ s ∧ ‖pair.2‖ ≤ σ}

lemma mem_signalNoiseClass_iff {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {β : ℝ} {s : ℕ} {σ : ℝ} {X : Matrix q r ℝ} {Z : Matrix p r ℝ} :
    (X, Z) ∈ signalNoiseClass (q := q) (r := r) (p := p) β s σ ↔
      (∀ i : q, X.rowL2Norm i ≤ β) ∧ X.nonzeroRowFinset.card ≤ s ∧ ‖Z‖ ≤ σ := by
  rfl

/-- Zero pair `(0, 0)` belongs to `signalNoiseClass β s σ` whenever `0 ≤ β` and `0 ≤ σ`. -/
theorem zero_mem_signalNoiseClass {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {β σ : ℝ} (hβ : 0 ≤ β) (hσ : 0 ≤ σ) (s : ℕ) :
    ((0 : Matrix q r ℝ), (0 : Matrix p r ℝ)) ∈ signalNoiseClass β s σ := by
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · simpa using hβ
  · simp [Matrix.nonzeroRowFinset_zero]
  · simpa using hσ

/-- Mixed $\ell_{2,1}$-norm bound on `signalNoiseClass β s σ`: `X.rowL2L1Norm ≤ s * β`. -/
theorem rowL2L1Norm_le_of_mem_signalNoiseClass {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {β : ℝ} (hβ : 0 ≤ β) {s : ℕ} {σ : ℝ} {X : Matrix q r ℝ} {Z : Matrix p r ℝ}
    (hmem : (X, Z) ∈ signalNoiseClass (q := q) (r := r) (p := p) β s σ) :
    X.rowL2L1Norm ≤ (s : ℝ) * β := by
  rw [rowL2L1Norm_eq_sum_support (Finset.Subset.refl X.nonzeroRowFinset)]
  calc
    ∑ i ∈ X.nonzeroRowFinset, X.rowL2Norm i ≤ ∑ _i ∈ X.nonzeroRowFinset, β :=
      Finset.sum_le_sum fun i _ ↦ hmem.1 i
    _ = (X.nonzeroRowFinset.card : ℝ) * β := by simp
    _ ≤ (s : ℝ) * β := by
      gcongr
      exact_mod_cast hmem.2.1

/-- Restricted signal-and-noise class $\tilde{\mathcal{X}}(\beta, \tilde{\beta}, s, \sigma)$
from Appendix A, requiring active rows to have Euclidean norm at least $\tilde{\beta}$. -/
def boundedSignalNoiseClass {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    (β βtilde : ℝ) (s : ℕ) (σ : ℝ) : Set (Matrix q r ℝ × Matrix p r ℝ) :=
  {pair | pair ∈ signalNoiseClass β s σ ∧
    ∀ i ∈ pair.1.nonzeroRowFinset, βtilde ≤ pair.1.rowL2Norm i}

lemma mem_boundedSignalNoiseClass_iff {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {β βtilde : ℝ} {s : ℕ} {σ : ℝ} {X : Matrix q r ℝ} {Z : Matrix p r ℝ} :
    (X, Z) ∈ boundedSignalNoiseClass (q := q) (r := r) (p := p) β βtilde s σ ↔
      (X, Z) ∈ signalNoiseClass β s σ ∧
        ∀ i ∈ X.nonzeroRowFinset, βtilde ≤ X.rowL2Norm i := by
  rfl

theorem boundedSignalNoiseClass_subset {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {β βtilde : ℝ} {s : ℕ} {σ : ℝ} :
    boundedSignalNoiseClass (q := q) (r := r) (p := p) β βtilde s σ ⊆
      signalNoiseClass β s σ :=
  fun _ h ↦ h.1

/-- Scaling an element of `boundedSignalNoiseClass (β / 2) βtilde s 0` by `2` lies in
`boundedSignalNoiseClass β βtilde s 0`. -/
theorem two_smul_mem_boundedSignalNoiseClass {p q r : Type*} [Fintype p] [Fintype q] [Fintype r]
    {β βtilde : ℝ} {s : ℕ} {X : Matrix q r ℝ}
    (hX : (X, (0 : Matrix p r ℝ)) ∈ boundedSignalNoiseClass (β / 2) βtilde s 0) :
    ((2 : ℝ) • X, (0 : Matrix p r ℝ)) ∈ boundedSignalNoiseClass β βtilde s 0 := by
  refine ⟨⟨fun i ↦ ?_, ?_, ?_⟩, fun i hi ↦ ?_⟩
  · rw [Matrix.rowL2Norm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [hX.1.1 i]
  · exact (card_nonzeroRowFinset_smul_le 2 X).trans hX.1.2.1
  · simp
  · rw [nonzeroRowFinset_smul_eq (by norm_num : (2 : ℝ) ≠ 0)] at hi
    rw [Matrix.rowL2Norm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h0 : 0 ≤ X.rowL2Norm i := Matrix.rowL2Norm_nonneg X i
    linarith [hX.2 i hi]

/-- Empirical training loss `\eqref{train}` over `P` training pairs `(X_i^♮, Y_i)` for an
unrolled `k`-layer network map `net`. -/
noncomputable def trainingLoss {p q r : Type*} [Fintype q] [Fintype r] {P : ℕ}
    (net : Matrix p r ℝ → Matrix q r ℝ)
    (samples : Fin P → Matrix q r ℝ × Matrix p r ℝ) : ℝ :=
  ∑ i : Fin P, ‖net (samples i).2 - (samples i).1‖ ^ 2

lemma trainingLoss_nonneg {p q r : Type*} [Fintype q] [Fintype r] {P : ℕ}
    (net : Matrix p r ℝ → Matrix q r ℝ)
    (samples : Fin P → Matrix q r ℝ × Matrix p r ℝ) :
    0 ≤ trainingLoss net samples :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end SignalNoiseSetsAndTraining

end Papers.arxiv_2106_10426
