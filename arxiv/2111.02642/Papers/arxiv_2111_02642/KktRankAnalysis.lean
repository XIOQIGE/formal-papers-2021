module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Jian Chen, Yuanwei Liu,
   Qingqing Wu, Bingtao He, Long Yang, "On the Secrecy Design of STAR-RIS assisted Uplink NOMA
   Networks", arXiv:2111.02642 (v1), https://arxiv.org/abs/2111.02642. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2111_02642.RankRelaxation
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Appendix A KKT Rank Analysis and Rank-Two Counterexamples

Formalization of the Appendix A Karush-Kuhn-Tucker (KKT) Lagrangian and stationarity conditions
`(A-1)`–`(A-4)` for the rank-relaxed receive-beamforming subproblem `(24)`, the formal Fréchet
derivative bridge from `kktLagrangian` `(A-1)` to `kktLagrangianMatrix` `(A-3)` and
`KktDualStationarity`, the repaired rank-one theorem under the corank-one condition
$M - 1 \le \mathrm{rank}(\mathbf{Y}^*)$, and explicit counterexamples showing both the factor-of-2
mismatch in printed `(A-3)` and that when the top eigenvalue of $\bm{\Lambda}$ has multiplicity
greater than $1$, KKT stationarity permits rank-$2$ solutions and a rank-$2$ feasible solution
can strictly outperform every rank-$\le 1$ feasible point.

## Main declarations

- `Papers.arxiv_2111_02642.kktLagrangian`, `Papers.arxiv_2111_02642.kktLagrangianMatrix`,
  `Papers.arxiv_2111_02642.kktLagrangianMatrix_isHermitian`,
  `Papers.arxiv_2111_02642.differentiableAt_kktLagrangian`,
  `Papers.arxiv_2111_02642.hasFDerivAt_kktLagrangian`,
  `Papers.arxiv_2111_02642.fderiv_kktLagrangian_apply`,
  `Papers.arxiv_2111_02642.fderiv_kktLagrangian_eq_zero_iff`,
  `Papers.arxiv_2111_02642.KktDualStationarity`,
  `Papers.arxiv_2111_02642.kktDualStationarity_of_fderiv_eq_zero`,
  `Papers.arxiv_2111_02642.fderiv_kktLagrangian_eq_zero_of_kktDualStationarity`: Lagrangian `(A-1)`,
  corrected $M \times M$ dual matrix `(A-3)`, Fréchet derivative equivalence, and KKT stationarity
  system `(A-2)`–`(A-3)`.
- `Papers.arxiv_2111_02642.literalEqA3Matrix`,
  `Papers.arxiv_2111_02642.literalEqA3Matrix_not_fderiv_kktLagrangian`: counterexample showing the
  printed factor-of-2 mismatch in `(A-3)` disagrees with the derivative of `(A-1)`.
- `Papers.arxiv_2111_02642.kkt_not_posDef_of_trace_one`,
  `Papers.arxiv_2111_02642.kkt_rank_lt_dim`,
  `Papers.arxiv_2111_02642.kkt_max_eigenvalue_eq`,
  `Papers.arxiv_2111_02642.kkt_rank_one_of_corank_one`: Appendix A spectral equality
  $\rho_{\max}(\bm{\Lambda}) = \lambda$ and repaired Lemma 2 `(A-4)` under
  $M - 1 \le \mathrm{rank}(\mathbf{Y}^*)$.
- `Papers.arxiv_2111_02642.kkt_multiplicity_counterexample`,
  `Papers.arxiv_2111_02642.counterexampleChannel`,
  `Papers.arxiv_2111_02642.counterexampleFullProblem`,
  `Papers.arxiv_2111_02642.counterexamplePoint`,
  `Papers.arxiv_2111_02642.rankRelaxed_counterexample_rank_two`: $2 \times 2$ counterexamples
  exhibiting KKT multiplicity $2$ and strict rank-$2$ superiority over every rank-$\le 1$ feasible
  solution of `(24)`.

## Source correspondence

`arXiv:2111.02642v1` (`STAR_NOMA_PLS_arxiv.tex`), Section III-A
(`STAR_NOMA_PLS_arxiv.tex:364-366`, Lemma 2) and Appendix A
(`STAR_NOMA_PLS_arxiv.tex:884-923`, eqs. `(A-1)`–`(A-4)`).

## Formalization Notes

1. `STAR_NOMA_PLS_arxiv.tex:911-918` (eq. `(A-3)`): the printed formula for $\bm{\Lambda}$
   exhibits two discrepancies relative to differentiating `(A-1)`:
   (a) it omits the outer $\mathbf{q}_\rho (\cdot) \mathbf{q}_\rho^H$ conjugation on the first
   $2(\mathbf{q}_\rho^H \widetilde{\mathbf{W}} \mathbf{q}_\rho \pm
   \widetilde{\mathbf{U}}_{\mathrm{t}/\mathrm{r}})^H$ summands, producing an $N \times N$ vs.
   $M \times M$ dimension mismatch whenever $M \neq N$; and
   (b) it places the factor $2$ only on
   $(\mathbf{q}_\rho^H \widetilde{\mathbf{W}} \mathbf{q}_\rho \pm
   \widetilde{\mathbf{U}}_{\mathrm{t}/\mathrm{r}})^H$ and not on
   $\pm \mathbf{U}_{\mathrm{t}/\mathrm{r}}^H - \mathbf{q}_\rho^H \mathbf{W}\mathbf{q}_\rho$,
   whereas differentiating $\|\mathbf{q}_\rho^H \mathbf{W}\mathbf{q}_\rho \mp
   \mathbf{U}_{\mathrm{t}/\mathrm{r}}\|_F^2$ in `(A-1)` produces a matching factor of $2$ on all
   terms (`hasFDerivAt_kktLagrangian`, `literalEqA3Matrix_not_fderiv_kktLagrangian`).
   `kktLagrangianMatrix` restores both the outer $\mathbf{q}_\rho (\cdot) \mathbf{q}_\rho^H$
   conjugation and the uniform factor of $2$.
2. `STAR_NOMA_PLS_arxiv.tex:364-366, 918` (Lemma 2 and Appendix A): the claim that any optimal
   receive beamforming matrix $\mathbf{W}^*$ of `(24)` satisfies $\mathrm{rank}(\mathbf{W}^*) = 1$
   deduces $M - 1 \le \mathrm{rank}(\mathbf{Y}^*)$ solely from
   $\rho_{\max}(\bm{\Lambda}) = \lambda$. When the maximum eigenvalue of $\bm{\Lambda}$ has
   multiplicity $\ge 2$, $\mathrm{rank}(\mathbf{Y}^*) \le M - 2$ and rank-$2$ solutions can
   strictly outperform every rank-$\le 1$ feasible solution (`kkt_multiplicity_counterexample`,
   `rankRelaxed_counterexample_rank_two`).
-/

public section
noncomputable section

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2111_02642

/-! ### Appendix A KKT stationarity and repaired Lemma 2 -/

section AppendixAKkt

/-- Lagrangian `(A-1)` with respect to the receive beamforming matrix $\mathbf{W}$ for the
rank-relaxed subproblem `(24)`. -/
def kktLagrangian {M N : ℕ} (C : StarRisChannel M N) (pt : ScaIterationPoint M N)
    (W : Matrix (Fin M) (Fin M) ℂ) (Ut Ur : Matrix (Fin N) (Fin N) ℂ)
    (Y : Matrix (Fin M) (Fin M) ℂ) (lam μI₁ μI₂ μO₁ μO₂ τConst : ℝ) : ℝ :=
  let qI := cascadedLegMatrixI C
  let qO := cascadedLegMatrixO C
  let AI := qIᴴ * W * qI
  let AO := qOᴴ * W * qO
  let AtI := qIᴴ * pt.Wtilde * qI
  let AtO := qOᴴ * pt.Wtilde * qO
  lam * W.trace.re +
    μI₁ * (‖AI - Ut‖ ^ 2 - 2 * ((AI + Ut) * (AtI + pt.UtTilde)ᴴ).trace.re) +
    μO₁ * (‖AO - Ur‖ ^ 2 - 2 * ((AO + Ur) * (AtO + pt.UrTilde)ᴴ).trace.re) +
    μI₂ * (‖AI + Ut‖ ^ 2 - 2 * ((AI - Ut) * (AtI - pt.UtTilde)ᴴ).trace.re) +
    μO₂ * (‖AO + Ur‖ ^ 2 - 2 * ((AO - Ur) * (AtO - pt.UrTilde)ᴴ).trace.re) -
    (Y * W).trace.re + τConst

/-- Definitional unfolding of `kktLagrangian`. -/
theorem kktLagrangian_def {M N : ℕ} (C : StarRisChannel M N) (pt : ScaIterationPoint M N)
    (W : Matrix (Fin M) (Fin M) ℂ) (Ut Ur : Matrix (Fin N) (Fin N) ℂ)
    (Y : Matrix (Fin M) (Fin M) ℂ) (lam μI₁ μI₂ μO₁ μO₂ τConst : ℝ) :
    kktLagrangian C pt W Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst =
      let qI := cascadedLegMatrixI C
      let qO := cascadedLegMatrixO C
      let AI := qIᴴ * W * qI
      let AO := qOᴴ * W * qO
      let AtI := qIᴴ * pt.Wtilde * qI
      let AtO := qOᴴ * pt.Wtilde * qO
      lam * W.trace.re +
        μI₁ * (‖AI - Ut‖ ^ 2 - 2 * ((AI + Ut) * (AtI + pt.UtTilde)ᴴ).trace.re) +
        μO₁ * (‖AO - Ur‖ ^ 2 - 2 * ((AO + Ur) * (AtO + pt.UrTilde)ᴴ).trace.re) +
        μI₂ * (‖AI + Ut‖ ^ 2 - 2 * ((AI - Ut) * (AtI - pt.UtTilde)ᴴ).trace.re) +
        μO₂ * (‖AO + Ur‖ ^ 2 - 2 * ((AO - Ur) * (AtO - pt.UrTilde)ᴴ).trace.re) -
        (Y * W).trace.re + τConst := by rfl

/-- Corrected $M \times M$ dual multiplier matrix $\bm{\Lambda}$ corresponding to `(A-3)`,
restoring both the outer $\mathbf{q}_\rho (\cdot) \mathbf{q}_\rho^H$ conjugation on the
$(\mathbf{q}_\rho^H \widetilde{\mathbf{W}} \mathbf{q}_\rho \pm \widetilde{\mathbf{U}})^H$
summands and the uniform factor of $2$ arising from differentiating the squared Frobenius norms
in `kktLagrangian` `(A-1)`. -/
def kktLagrangianMatrix {M N : ℕ} (C : StarRisChannel M N) (pt : ScaIterationPoint M N)
    (W : Matrix (Fin M) (Fin M) ℂ) (Ut Ur : Matrix (Fin N) (Fin N) ℂ)
    (μI₁ μI₂ μO₁ μO₂ : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  let qI := cascadedLegMatrixI C
  let qO := cascadedLegMatrixO C
  (2 * μI₁ : ℂ) • (qI * ((qIᴴ * pt.Wtilde * qI + pt.UtTilde)ᴴ + Utᴴ -
      qIᴴ * W * qI) * qIᴴ) +
    (2 * μO₁ : ℂ) • (qO * ((qOᴴ * pt.Wtilde * qO + pt.UrTilde)ᴴ + Urᴴ -
      qOᴴ * W * qO) * qOᴴ) +
    (2 * μI₂ : ℂ) • (qI * ((qIᴴ * pt.Wtilde * qI - pt.UtTilde)ᴴ -
      qIᴴ * W * qI - Utᴴ) * qIᴴ) +
    (2 * μO₂ : ℂ) • (qO * ((qOᴴ * pt.Wtilde * qO - pt.UrTilde)ᴴ -
      qOᴴ * W * qO - Urᴴ) * qOᴴ)

/-- Definitional unfolding of `kktLagrangianMatrix`. -/
theorem kktLagrangianMatrix_def {M N : ℕ} (C : StarRisChannel M N) (pt : ScaIterationPoint M N)
    (W : Matrix (Fin M) (Fin M) ℂ) (Ut Ur : Matrix (Fin N) (Fin N) ℂ)
    (μI₁ μI₂ μO₁ μO₂ : ℝ) :
    kktLagrangianMatrix C pt W Ut Ur μI₁ μI₂ μO₁ μO₂ =
      let qI := cascadedLegMatrixI C
      let qO := cascadedLegMatrixO C
      (2 * μI₁ : ℂ) • (qI * ((qIᴴ * pt.Wtilde * qI + pt.UtTilde)ᴴ + Utᴴ -
          qIᴴ * W * qI) * qIᴴ) +
        (2 * μO₁ : ℂ) • (qO * ((qOᴴ * pt.Wtilde * qO + pt.UrTilde)ᴴ + Urᴴ -
          qOᴴ * W * qO) * qOᴴ) +
        (2 * μI₂ : ℂ) • (qI * ((qIᴴ * pt.Wtilde * qI - pt.UtTilde)ᴴ -
          qIᴴ * W * qI - Utᴴ) * qIᴴ) +
        (2 * μO₂ : ℂ) • (qO * ((qOᴴ * pt.Wtilde * qO - pt.UrTilde)ᴴ -
          qOᴴ * W * qO - Urᴴ) * qOᴴ) := by rfl

/-- Printed factor-of-2 mismatch version of `(A-3)` (after restoring outer
$\mathbf{q}_\rho (\cdot) \mathbf{q}_\rho^H$ conjugation), retaining the factor $2$ only on
$(\mathbf{q}_\rho^H \widetilde{\mathbf{W}} \mathbf{q}_\rho \pm \widetilde{\mathbf{U}})^H$. -/
def literalEqA3Matrix {M N : ℕ} (C : StarRisChannel M N) (pt : ScaIterationPoint M N)
    (W : Matrix (Fin M) (Fin M) ℂ) (Ut Ur : Matrix (Fin N) (Fin N) ℂ)
    (μI₁ μI₂ μO₁ μO₂ : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  let qI := cascadedLegMatrixI C
  let qO := cascadedLegMatrixO C
  (μI₁ : ℂ) • (qI * ((2 : ℂ) • (qIᴴ * pt.Wtilde * qI + pt.UtTilde)ᴴ + Utᴴ -
      qIᴴ * W * qI) * qIᴴ) +
    (μO₁ : ℂ) • (qO * ((2 : ℂ) • (qOᴴ * pt.Wtilde * qO + pt.UrTilde)ᴴ + Urᴴ -
      qOᴴ * W * qO) * qOᴴ) +
    (μI₂ : ℂ) • (qI * ((2 : ℂ) • (qIᴴ * pt.Wtilde * qI - pt.UtTilde)ᴴ -
      qIᴴ * W * qI - Utᴴ) * qIᴴ) +
    (μO₂ : ℂ) • (qO * ((2 : ℂ) • (qOᴴ * pt.Wtilde * qO - pt.UrTilde)ᴴ -
      qOᴴ * W * qO - Urᴴ) * qOᴴ)

/-- Definitional unfolding of `literalEqA3Matrix`. -/
theorem literalEqA3Matrix_def {M N : ℕ} (C : StarRisChannel M N) (pt : ScaIterationPoint M N)
    (W : Matrix (Fin M) (Fin M) ℂ) (Ut Ur : Matrix (Fin N) (Fin N) ℂ)
    (μI₁ μI₂ μO₁ μO₂ : ℝ) :
    literalEqA3Matrix C pt W Ut Ur μI₁ μI₂ μO₁ μO₂ =
      let qI := cascadedLegMatrixI C
      let qO := cascadedLegMatrixO C
      (μI₁ : ℂ) • (qI * ((2 : ℂ) • (qIᴴ * pt.Wtilde * qI + pt.UtTilde)ᴴ + Utᴴ -
          qIᴴ * W * qI) * qIᴴ) +
        (μO₁ : ℂ) • (qO * ((2 : ℂ) • (qOᴴ * pt.Wtilde * qO + pt.UrTilde)ᴴ + Urᴴ -
          qOᴴ * W * qO) * qOᴴ) +
        (μI₂ : ℂ) • (qI * ((2 : ℂ) • (qIᴴ * pt.Wtilde * qI - pt.UtTilde)ᴴ -
          qIᴴ * W * qI - Utᴴ) * qIᴴ) +
        (μO₂ : ℂ) • (qO * ((2 : ℂ) • (qOᴴ * pt.Wtilde * qO - pt.UrTilde)ᴴ -
          qOᴴ * W * qO - Urᴴ) * qOᴴ) := by rfl

private lemma isHermitian_conj_mul_self {M N : ℕ} (q : Matrix (Fin M) (Fin N) ℂ)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    (q * H * qᴴ).IsHermitian := by
  change (q * H * qᴴ)ᴴ = q * H * qᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hH.eq, Matrix.mul_assoc]

private lemma isHermitian_conjTranspose_mul_self {M N : ℕ} (q : Matrix (Fin M) (Fin N) ℂ)
    {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.IsHermitian) :
    (qᴴ * W * q).IsHermitian := by
  change (qᴴ * W * q)ᴴ = qᴴ * W * q
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hW.eq, Matrix.mul_assoc]

private lemma isHermitian_real_smul {M : ℕ} (r : ℝ) {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  change ((r : ℂ) • A)ᴴ = (r : ℂ) • A
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

/-- Hermitian symmetry of the corrected dual multiplier matrix `kktLagrangianMatrix` when
$\mathbf{W}, \mathbf{U}_{\mathrm{t}}, \mathbf{U}_{\mathrm{r}}$ are Hermitian. -/
theorem kktLagrangianMatrix_isHermitian {M N : ℕ} (C : StarRisChannel M N)
    (pt : ScaIterationPoint M N) {W : Matrix (Fin M) (Fin M) ℂ}
    {Ut Ur : Matrix (Fin N) (Fin N) ℂ} (hW : W.IsHermitian) (hUt : Ut.IsHermitian)
    (hUr : Ur.IsHermitian) (μI₁ μI₂ μO₁ μO₂ : ℝ) :
    (kktLagrangianMatrix C pt W Ut Ur μI₁ μI₂ μO₁ μO₂).IsHermitian := by
  rw [kktLagrangianMatrix_def]
  let qI := cascadedLegMatrixI C
  let qO := cascadedLegMatrixO C
  have hAtI : (qIᴴ * pt.Wtilde * qI).IsHermitian :=
    isHermitian_conjTranspose_mul_self qI pt.Wtilde_psd.1
  have hAtO : (qOᴴ * pt.Wtilde * qO).IsHermitian :=
    isHermitian_conjTranspose_mul_self qO pt.Wtilde_psd.1
  have hAI : (qIᴴ * W * qI).IsHermitian := isHermitian_conjTranspose_mul_self qI hW
  have hAO : (qOᴴ * W * qO).IsHermitian := isHermitian_conjTranspose_mul_self qO hW
  have hUtH : Utᴴ.IsHermitian := by simpa [hUt.eq] using hUt
  have hUrH : Urᴴ.IsHermitian := by simpa [hUr.eq] using hUr
  have h1 : ((qIᴴ * pt.Wtilde * qI + pt.UtTilde)ᴴ + Utᴴ - qIᴴ * W * qI).IsHermitian := by
    rw [(hAtI.add pt.UtTilde_psd.1).eq]
    exact ((hAtI.add pt.UtTilde_psd.1).add hUtH).sub hAI
  have h2 : ((qOᴴ * pt.Wtilde * qO + pt.UrTilde)ᴴ + Urᴴ - qOᴴ * W * qO).IsHermitian := by
    rw [(hAtO.add pt.UrTilde_psd.1).eq]
    exact ((hAtO.add pt.UrTilde_psd.1).add hUrH).sub hAO
  have h3 : ((qIᴴ * pt.Wtilde * qI - pt.UtTilde)ᴴ - qIᴴ * W * qI - Utᴴ).IsHermitian := by
    rw [(hAtI.sub pt.UtTilde_psd.1).eq]
    exact ((hAtI.sub pt.UtTilde_psd.1).sub hAI).sub hUtH
  have h4 : ((qOᴴ * pt.Wtilde * qO - pt.UrTilde)ᴴ - qOᴴ * W * qO - Urᴴ).IsHermitian := by
    rw [(hAtO.sub pt.UrTilde_psd.1).eq]
    exact ((hAtO.sub pt.UrTilde_psd.1).sub hAO).sub hUrH
  simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using
    (((isHermitian_real_smul (2 * μI₁) (isHermitian_conj_mul_self qI h1)).add
      (isHermitian_real_smul (2 * μO₁) (isHermitian_conj_mul_self qO h2))).add
      (isHermitian_real_smul (2 * μI₂) (isHermitian_conj_mul_self qI h3))).add
      (isHermitian_real_smul (2 * μO₂) (isHermitian_conj_mul_self qO h4))

private lemma trace_re_mul_conjTranspose_self {M : ℕ} (A : Matrix (Fin M) (Fin M) ℂ) :
    (A * Aᴴ).trace.re = ‖A‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hsum : (∑ i : Fin M, ∑ j : Fin M, ‖A i j‖ ^ (2 : ℝ)) =
      ∑ i : Fin M, ∑ j : Fin M, ‖A i j‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Real.rpow_two ‖A i j‖
  rw [hsum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma abs_trace_re_mul_le_frobenius {M : ℕ} (A H : Matrix (Fin M) (Fin M) ℂ) :
    |(A * H).trace.re| ≤ ‖A‖ * ‖H‖ := by
  have hf : ∀ Z : Matrix (Fin M) (Fin M) ℂ,
      ‖Z‖ ^ 2 = ∑ i : Fin M, ∑ j : Fin M, ‖Z i j‖ ^ 2 := fun Z ↦ by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    have hsum : (∑ i : Fin M, ∑ j : Fin M, ‖Z i j‖ ^ (2 : ℝ)) =
        ∑ i : Fin M, ∑ j : Fin M, ‖Z i j‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Real.rpow_two ‖Z i j‖
    rw [hsum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M × Fin M))
    (fun p ↦ ‖A p.1 p.2‖) (fun p ↦ ‖H p.2 p.1‖)
  have hnorm_sum : |(A * H).trace.re| ≤ ∑ p : Fin M × Fin M, ‖A p.1 p.2‖ * ‖H p.2 p.1‖ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
      Fintype.sum_prod_type]
    calc
      |∑ i : Fin M, ∑ j : Fin M, (A i j * H j i).re|
          ≤ ∑ i : Fin M, |∑ j : Fin M, (A i j * H j i).re| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin M, ∑ j : Fin M, |(A i j * H j i).re| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin M, ∑ j : Fin M, ‖A i j‖ * ‖H j i‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            (Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)
  have hA : (∑ p : Fin M × Fin M, ‖A p.1 p.2‖ ^ 2) = ‖A‖ ^ 2 := by
    rw [Fintype.sum_prod_type, hf]
  have hH : (∑ p : Fin M × Fin M, ‖H p.2 p.1‖ ^ 2) = ‖H‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, hf]
  rw [hA, hH] at hcs
  have hsq : |(A * H).trace.re| ^ 2 ≤ (‖A‖ * ‖H‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hnorm_sum 2
    nlinarith only [h1, hcs]
  nlinarith only [hsq, abs_nonneg (A * H).trace.re, mul_nonneg (norm_nonneg A) (norm_nonneg H)]

private lemma frobenius_sq_add_sub {P Q : ℕ} (X Y : Matrix (Fin P) (Fin Q) ℂ) :
    ‖X + Y‖ ^ 2 - ‖X‖ ^ 2 = 2 * (Xᴴ * Y).trace.re + ‖Y‖ ^ 2 := by
  have hf : ∀ Z : Matrix (Fin P) (Fin Q) ℂ,
      ‖Z‖ ^ 2 = ∑ i : Fin P, ∑ j : Fin Q, ‖Z i j‖ ^ 2 := fun Z ↦ by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    have hsum : (∑ i : Fin P, ∑ j : Fin Q, ‖Z i j‖ ^ (2 : ℝ)) =
        ∑ i : Fin P, ∑ j : Fin Q, ‖Z i j‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Real.rpow_two ‖Z i j‖
    rw [hsum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hpt : ∀ x y : ℂ, ‖x + y‖ ^ 2 - ‖x‖ ^ 2 = 2 * (star x * y).re + ‖y‖ ^ 2 := fun x y ↦ by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hf, hf, hf]
  simp only [Matrix.add_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j i ↦ 2 * (star (X i j) * Y i j).re)]
  simp_rw [← Finset.sum_add_distrib, hpt]

private lemma trace_conj_mul_comm_re {M N : ℕ} (q : Matrix (Fin M) (Fin N) ℂ)
    (B : Matrix (Fin N) (Fin N) ℂ) (H : Matrix (Fin M) (Fin M) ℂ) :
    (B * (qᴴ * H * q)).trace.re = ((q * B * qᴴ) * H).trace.re := by
  have h1 : B * (qᴴ * H * q) = (B * qᴴ) * (H * q) := by simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  have h2 : (H * q) * (B * qᴴ) = H * (q * B * qᴴ) := by simp only [Matrix.mul_assoc]
  rw [h2, Matrix.trace_mul_comm]

private lemma frobenius_conj_sq_diff {M N : ℕ} (q : Matrix (Fin M) (Fin N) ℂ)
    (W H : Matrix (Fin M) (Fin M) ℂ) (U : Matrix (Fin N) (Fin N) ℂ) :
    ‖qᴴ * (W + H) * q - U‖ ^ 2 - ‖qᴴ * W * q - U‖ ^ 2 =
      2 * ((q * (qᴴ * Wᴴ * q - Uᴴ) * qᴴ) * H).trace.re + ‖qᴴ * H * q‖ ^ 2 := by
  have hsplit : qᴴ * (W + H) * q - U = (qᴴ * W * q - U) + qᴴ * H * q := by
    rw [Matrix.mul_add, Matrix.add_mul]; abel
  rw [hsplit, frobenius_sq_add_sub]
  have hconj : (qᴴ * W * q - U)ᴴ = qᴴ * Wᴴ * q - Uᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hconj, trace_conj_mul_comm_re]

private lemma trace_conj_linear_diff {M N : ℕ} (q : Matrix (Fin M) (Fin N) ℂ)
    (W H : Matrix (Fin M) (Fin M) ℂ) (U B : Matrix (Fin N) (Fin N) ℂ) :
    ((qᴴ * (W + H) * q + U) * B).trace.re - ((qᴴ * W * q + U) * B).trace.re =
      ((q * B * qᴴ) * H).trace.re := by
  have hsplit : (qᴴ * (W + H) * q + U) * B - (qᴴ * W * q + U) * B =
      (qᴴ * H * q) * B := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  have hre : ((qᴴ * (W + H) * q + U) * B).trace.re - ((qᴴ * W * q + U) * B).trace.re =
      ((qᴴ * H * q) * B).trace.re := by
    rw [← Complex.sub_re, ← Matrix.trace_sub, hsplit]
  rw [hre, Matrix.trace_mul_comm, trace_conj_mul_comm_re]

private lemma frobenius_conj_norm_le {M N : ℕ} (q : Matrix (Fin M) (Fin N) ℂ)
    (H : Matrix (Fin M) (Fin M) ℂ) : ‖qᴴ * H * q‖ ≤ ‖q‖ ^ 2 * ‖H‖ := by
  have hmul : ∀ {P Q R : ℕ} (A : Matrix (Fin P) (Fin Q) ℂ) (B : Matrix (Fin Q) (Fin R) ℂ),
      ‖A * B‖ ≤ ‖A‖ * ‖B‖ := fun A B ↦ Matrix.frobenius_norm_mul A B
  have hqH : ‖qᴴ‖ = ‖q‖ := by
    have hf : ∀ {P Q : ℕ} (Z : Matrix (Fin P) (Fin Q) ℂ),
        ‖Z‖ = Real.sqrt (∑ i : Fin P, ∑ j : Fin Q, ‖Z i j‖ ^ 2) := fun Z ↦ by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Real.rpow_two ‖Z i j‖
    rw [hf, hf, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp
  calc
    ‖qᴴ * H * q‖ ≤ ‖qᴴ * H‖ * ‖q‖ := hmul (qᴴ * H) q
    _ ≤ (‖qᴴ‖ * ‖H‖) * ‖q‖ := mul_le_mul_of_nonneg_right (hmul qᴴ H) (norm_nonneg q)
    _ = ‖q‖ ^ 2 * ‖H‖ := by rw [hqH]; ring

private lemma kktLagrangian_diff {M N : ℕ} (C : StarRisChannel M N)
    (pt : ScaIterationPoint M N) (W H : Matrix (Fin M) (Fin M) ℂ)
    (Ut Ur : Matrix (Fin N) (Fin N) ℂ) (Y : Matrix (Fin M) (Fin M) ℂ)
    (lam μI₁ μI₂ μO₁ μO₂ τConst : ℝ) :
    kktLagrangian C pt (W + H) Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst -
        kktLagrangian C pt W Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst -
        (((lam : ℂ) • 1 - kktLagrangianMatrix C pt Wᴴ Ut Ur μI₁ μI₂ μO₁ μO₂ - Y) *
          H).trace.re =
      (μI₁ + μI₂) * ‖(cascadedLegMatrixI C)ᴴ * H * cascadedLegMatrixI C‖ ^ 2 +
        (μO₁ + μO₂) * ‖(cascadedLegMatrixO C)ᴴ * H * cascadedLegMatrixO C‖ ^ 2 := by
  let qI := cascadedLegMatrixI C
  let qO := cascadedLegMatrixO C
  let AtI := qIᴴ * pt.Wtilde * qI
  let AtO := qOᴴ * pt.Wtilde * qO
  have hlam : lam * (W + H).trace.re - lam * W.trace.re =
      (((lam : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * H).trace.re := by
    rw [Matrix.trace_add, Complex.add_re, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      smul_eq_mul, Complex.re_ofReal_mul]
    ring
  have hY : (Y * (W + H)).trace.re - (Y * W).trace.re = (Y * H).trace.re := by
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]; ring
  have hI1 := frobenius_conj_sq_diff qI W H Ut
  have hO1 := frobenius_conj_sq_diff qO W H Ur
  have hI2 := frobenius_conj_sq_diff qI W H (-Ut)
  have hO2 := frobenius_conj_sq_diff qO W H (-Ur)
  simp only [sub_neg_eq_add, Matrix.conjTranspose_neg, sub_neg_eq_add] at hI2 hO2
  have htI1 := trace_conj_linear_diff qI W H Ut (AtI + pt.UtTilde)ᴴ
  have htO1 := trace_conj_linear_diff qO W H Ur (AtO + pt.UrTilde)ᴴ
  have htI2 := trace_conj_linear_diff qI W H (-Ut) (AtI - pt.UtTilde)ᴴ
  have htO2 := trace_conj_linear_diff qO W H (-Ur) (AtO - pt.UrTilde)ᴴ
  simp only [← sub_eq_add_neg] at htI2 htO2
  have hsmul : ∀ (r : ℝ) (A : Matrix (Fin M) (Fin M) ℂ),
      (((r : ℂ) • A) * H).trace.re = r * (A * H).trace.re := fun r A ↦ by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hL : (((lam : ℂ) • 1 - kktLagrangianMatrix C pt Wᴴ Ut Ur μI₁ μI₂ μO₁ μO₂ - Y) *
        H).trace.re =
      (((lam : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * H).trace.re - (Y * H).trace.re -
        ((2 * μI₁) * ((qI * ((AtI + pt.UtTilde)ᴴ + Utᴴ - qIᴴ * Wᴴ * qI) * qIᴴ) * H).trace.re +
         (2 * μO₁) * ((qO * ((AtO + pt.UrTilde)ᴴ + Urᴴ - qOᴴ * Wᴴ * qO) * qOᴴ) * H).trace.re +
         (2 * μI₂) * ((qI * ((AtI - pt.UtTilde)ᴴ - qIᴴ * Wᴴ * qI - Utᴴ) * qIᴴ) * H).trace.re +
         (2 * μO₂) *
           ((qO * ((AtO - pt.UrTilde)ᴴ - qOᴴ * Wᴴ * qO - Urᴴ) * qOᴴ) * H).trace.re) := by
    rw [kktLagrangianMatrix_def]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add,
      Complex.sub_re, Complex.add_re]
    simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, hsmul]
    dsimp only [qI, qO, AtI, AtO]
    ring
  have hqI1 : (qI * ((AtI + pt.UtTilde)ᴴ + Utᴴ - qIᴴ * Wᴴ * qI) * qIᴴ * H).trace.re =
      ((qI * (AtI + pt.UtTilde)ᴴ * qIᴴ) * H).trace.re -
        ((qI * (qIᴴ * Wᴴ * qI - Utᴴ) * qIᴴ) * H).trace.re := by
    have hmat : qI * ((AtI + pt.UtTilde)ᴴ + Utᴴ - qIᴴ * Wᴴ * qI) * qIᴴ =
        qI * (AtI + pt.UtTilde)ᴴ * qIᴴ - qI * (qIᴴ * Wᴴ * qI - Utᴴ) * qIᴴ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hmat, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  have hqO1 : (qO * ((AtO + pt.UrTilde)ᴴ + Urᴴ - qOᴴ * Wᴴ * qO) * qOᴴ * H).trace.re =
      ((qO * (AtO + pt.UrTilde)ᴴ * qOᴴ) * H).trace.re -
        ((qO * (qOᴴ * Wᴴ * qO - Urᴴ) * qOᴴ) * H).trace.re := by
    have hmat : qO * ((AtO + pt.UrTilde)ᴴ + Urᴴ - qOᴴ * Wᴴ * qO) * qOᴴ =
        qO * (AtO + pt.UrTilde)ᴴ * qOᴴ - qO * (qOᴴ * Wᴴ * qO - Urᴴ) * qOᴴ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hmat, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  have hqI2 : (qI * ((AtI - pt.UtTilde)ᴴ - qIᴴ * Wᴴ * qI - Utᴴ) * qIᴴ * H).trace.re =
      ((qI * (AtI - pt.UtTilde)ᴴ * qIᴴ) * H).trace.re -
        ((qI * (qIᴴ * Wᴴ * qI + Utᴴ) * qIᴴ) * H).trace.re := by
    have hmat : qI * ((AtI - pt.UtTilde)ᴴ - qIᴴ * Wᴴ * qI - Utᴴ) * qIᴴ =
        qI * (AtI - pt.UtTilde)ᴴ * qIᴴ - qI * (qIᴴ * Wᴴ * qI + Utᴴ) * qIᴴ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hmat, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  have hqO2 : (qO * ((AtO - pt.UrTilde)ᴴ - qOᴴ * Wᴴ * qO - Urᴴ) * qOᴴ * H).trace.re =
      ((qO * (AtO - pt.UrTilde)ᴴ * qOᴴ) * H).trace.re -
        ((qO * (qOᴴ * Wᴴ * qO + Urᴴ) * qOᴴ) * H).trace.re := by
    have hmat : qO * ((AtO - pt.UrTilde)ᴴ - qOᴴ * Wᴴ * qO - Urᴴ) * qOᴴ =
        qO * (AtO - pt.UrTilde)ᴴ * qOᴴ - qO * (qOᴴ * Wᴴ * qO + Urᴴ) * qOᴴ := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hmat, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  rw [hL, hqI1, hqO1, hqI2, hqO2]
  simp only [kktLagrangian_def]
  dsimp only [qI, qO, AtI, AtO] at *
  have hgroup :
      (lam * (W + H).trace.re +
          μI₁ * (‖qIᴴ * (W + H) * qI - Ut‖ ^ 2 - 2 * ((qIᴴ * (W + H) * qI + Ut) *
            (qIᴴ * pt.Wtilde * qI + pt.UtTilde)ᴴ).trace.re) +
          μO₁ * (‖qOᴴ * (W + H) * qO - Ur‖ ^ 2 - 2 * ((qOᴴ * (W + H) * qO + Ur) *
            (qOᴴ * pt.Wtilde * qO + pt.UrTilde)ᴴ).trace.re) +
          μI₂ * (‖qIᴴ * (W + H) * qI + Ut‖ ^ 2 - 2 * ((qIᴴ * (W + H) * qI - Ut) *
            (qIᴴ * pt.Wtilde * qI - pt.UtTilde)ᴴ).trace.re) +
          μO₂ * (‖qOᴴ * (W + H) * qO + Ur‖ ^ 2 - 2 * ((qOᴴ * (W + H) * qO - Ur) *
            (qOᴴ * pt.Wtilde * qO - pt.UrTilde)ᴴ).trace.re) -
          (Y * (W + H)).trace.re + τConst) -
        (lam * W.trace.re +
          μI₁ * (‖qIᴴ * W * qI - Ut‖ ^ 2 - 2 * ((qIᴴ * W * qI + Ut) *
            (qIᴴ * pt.Wtilde * qI + pt.UtTilde)ᴴ).trace.re) +
          μO₁ * (‖qOᴴ * W * qO - Ur‖ ^ 2 - 2 * ((qOᴴ * W * qO + Ur) *
            (qOᴴ * pt.Wtilde * qO + pt.UrTilde)ᴴ).trace.re) +
          μI₂ * (‖qIᴴ * W * qI + Ut‖ ^ 2 - 2 * ((qIᴴ * W * qI - Ut) *
            (qIᴴ * pt.Wtilde * qI - pt.UtTilde)ᴴ).trace.re) +
          μO₂ * (‖qOᴴ * W * qO + Ur‖ ^ 2 - 2 * ((qOᴴ * W * qO - Ur) *
            (qOᴴ * pt.Wtilde * qO - pt.UrTilde)ᴴ).trace.re) -
          (Y * W).trace.re + τConst) =
      (lam * (W + H).trace.re - lam * W.trace.re) -
        ((Y * (W + H)).trace.re - (Y * W).trace.re) +
        μI₁ * ((‖qIᴴ * (W + H) * qI - Ut‖ ^ 2 - ‖qIᴴ * W * qI - Ut‖ ^ 2) -
          2 * (((qIᴴ * (W + H) * qI + Ut) *
              (qIᴴ * pt.Wtilde * qI + pt.UtTilde)ᴴ).trace.re -
            ((qIᴴ * W * qI + Ut) * (qIᴴ * pt.Wtilde * qI + pt.UtTilde)ᴴ).trace.re)) +
        μO₁ * ((‖qOᴴ * (W + H) * qO - Ur‖ ^ 2 - ‖qOᴴ * W * qO - Ur‖ ^ 2) -
          2 * (((qOᴴ * (W + H) * qO + Ur) *
              (qOᴴ * pt.Wtilde * qO + pt.UrTilde)ᴴ).trace.re -
            ((qOᴴ * W * qO + Ur) * (qOᴴ * pt.Wtilde * qO + pt.UrTilde)ᴴ).trace.re)) +
        μI₂ * ((‖qIᴴ * (W + H) * qI + Ut‖ ^ 2 - ‖qIᴴ * W * qI + Ut‖ ^ 2) -
          2 * (((qIᴴ * (W + H) * qI - Ut) *
              (qIᴴ * pt.Wtilde * qI - pt.UtTilde)ᴴ).trace.re -
            ((qIᴴ * W * qI - Ut) * (qIᴴ * pt.Wtilde * qI - pt.UtTilde)ᴴ).trace.re)) +
        μO₂ * ((‖qOᴴ * (W + H) * qO + Ur‖ ^ 2 - ‖qOᴴ * W * qO + Ur‖ ^ 2) -
          2 * (((qOᴴ * (W + H) * qO - Ur) *
              (qOᴴ * pt.Wtilde * qO - pt.UrTilde)ᴴ).trace.re -
            ((qOᴴ * W * qO - Ur) * (qOᴴ * pt.Wtilde * qO - pt.UrTilde)ᴴ).trace.re)) := by
    ring
  rw [hgroup, hlam, hY, hI1, hO1, hI2, hO2, htI1, htO1, htI2, htO2]
  ring

private lemma kktLagrangian_hasFDerivAt_aux {M N : ℕ} (C : StarRisChannel M N)
    (pt : ScaIterationPoint M N) {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.IsHermitian)
    (Ut Ur : Matrix (Fin N) (Fin N) ℂ) (Y : Matrix (Fin M) (Fin M) ℂ)
    (lam μI₁ μI₂ μO₁ μO₂ τConst : ℝ) :
    DifferentiableAt ℝ
        (fun X ↦ kktLagrangian C pt X Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst) W ∧
      ∀ H : Matrix (Fin M) (Fin M) ℂ,
        fderiv ℝ (fun X ↦ kktLagrangian C pt X Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst) W H =
          (((lam : ℂ) • 1 - kktLagrangianMatrix C pt W Ut Ur μI₁ μI₂ μO₁ μO₂ - Y) *
            H).trace.re := by
  let A : Matrix (Fin M) (Fin M) ℂ :=
    (lam : ℂ) • 1 - kktLagrangianMatrix C pt W Ut Ur μI₁ μI₂ μO₁ μO₂ - Y
  let Llin : Matrix (Fin M) (Fin M) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun H ↦ (A * H).trace.re
      map_add' := fun H₁ H₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      map_smul' := fun r H ↦ by
        rw [RingHom.id_apply, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,
          Complex.re_ofReal_mul, smul_eq_mul] }
  let L := LinearMap.mkContinuous Llin ‖A‖ fun H ↦ by
    simpa [Llin, Real.norm_eq_abs] using abs_trace_re_mul_le_frobenius A H
  have hfd : HasFDerivAt (fun X ↦ kktLagrangian C pt X Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst) L W := by
    refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
    have hWh : kktLagrangianMatrix C pt Wᴴ Ut Ur μI₁ μI₂ μO₁ μO₂ =
        kktLagrangianMatrix C pt W Ut Ur μI₁ μI₂ μO₁ μO₂ := by rw [hW.eq]
    have hdiff : ∀ H : Matrix (Fin M) (Fin M) ℂ,
        kktLagrangian C pt (W + H) Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst -
            kktLagrangian C pt W Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst - L H =
          (μI₁ + μI₂) * ‖(cascadedLegMatrixI C)ᴴ * H * cascadedLegMatrixI C‖ ^ 2 +
            (μO₁ + μO₂) * ‖(cascadedLegMatrixO C)ᴴ * H * cascadedLegMatrixO C‖ ^ 2 := by
      intro H
      change kktLagrangian C pt (W + H) Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst -
          kktLagrangian C pt W Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst - (A * H).trace.re = _
      dsimp only [A]
      rw [← hWh]
      exact kktLagrangian_diff C pt W H Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst
    simp_rw [hdiff]
    let K : ℝ := |μI₁ + μI₂| * (‖cascadedLegMatrixI C‖ ^ 2) ^ 2 +
      |μO₁ + μO₂| * (‖cascadedLegMatrixO C‖ ^ 2) ^ 2
    have hK_nn : 0 ≤ K := add_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
      (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    have hbound : ∀ H : Matrix (Fin M) (Fin M) ℂ,
        ‖(μI₁ + μI₂) * ‖(cascadedLegMatrixI C)ᴴ * H * cascadedLegMatrixI C‖ ^ 2 +
            (μO₁ + μO₂) * ‖(cascadedLegMatrixO C)ᴴ * H * cascadedLegMatrixO C‖ ^ 2‖ ≤
          K * ‖H‖ ^ 2 := by
      intro H
      have hI := frobenius_conj_norm_le (cascadedLegMatrixI C) H
      have hO := frobenius_conj_norm_le (cascadedLegMatrixO C) H
      have hIsq : ‖(cascadedLegMatrixI C)ᴴ * H * cascadedLegMatrixI C‖ ^ 2 ≤
          (‖cascadedLegMatrixI C‖ ^ 2) ^ 2 * ‖H‖ ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg _) hI 2
        simpa [mul_pow] using h
      have hOsq : ‖(cascadedLegMatrixO C)ᴴ * H * cascadedLegMatrixO C‖ ^ 2 ≤
          (‖cascadedLegMatrixO C‖ ^ 2) ^ 2 * ‖H‖ ^ 2 := by
        have h := pow_le_pow_left₀ (norm_nonneg _) hO 2
        simpa [mul_pow] using h
      calc
        ‖(μI₁ + μI₂) * ‖(cascadedLegMatrixI C)ᴴ * H * cascadedLegMatrixI C‖ ^ 2 +
            (μO₁ + μO₂) * ‖(cascadedLegMatrixO C)ᴴ * H * cascadedLegMatrixO C‖ ^ 2‖
            = |(μI₁ + μI₂) * ‖(cascadedLegMatrixI C)ᴴ * H * cascadedLegMatrixI C‖ ^ 2 +
                (μO₁ + μO₂) * ‖(cascadedLegMatrixO C)ᴴ * H * cascadedLegMatrixO C‖ ^ 2| :=
          Real.norm_eq_abs _
        _ ≤ |(μI₁ + μI₂) * ‖(cascadedLegMatrixI C)ᴴ * H * cascadedLegMatrixI C‖ ^ 2| +
              |(μO₁ + μO₂) * ‖(cascadedLegMatrixO C)ᴴ * H * cascadedLegMatrixO C‖ ^ 2| :=
          abs_add_le _ _
        _ = |μI₁ + μI₂| * ‖(cascadedLegMatrixI C)ᴴ * H * cascadedLegMatrixI C‖ ^ 2 +
            |μO₁ + μO₂| * ‖(cascadedLegMatrixO C)ᴴ * H * cascadedLegMatrixO C‖ ^ 2 := by
          rw [abs_mul, abs_mul,
            abs_of_nonneg (sq_nonneg ‖(cascadedLegMatrixI C)ᴴ * H * cascadedLegMatrixI C‖),
            abs_of_nonneg (sq_nonneg ‖(cascadedLegMatrixO C)ᴴ * H * cascadedLegMatrixO C‖)]
        _ ≤ |μI₁ + μI₂| * ((‖cascadedLegMatrixI C‖ ^ 2) ^ 2 * ‖H‖ ^ 2) +
            |μO₁ + μO₂| * ((‖cascadedLegMatrixO C‖ ^ 2) ^ 2 * ‖H‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hIsq (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hOsq (abs_nonneg _))
        _ = K * ‖H‖ ^ 2 := by dsimp [K]; ring
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hK_pos : 0 < K + 1 := by linarith
    filter_upwards [Metric.ball_mem_nhds (0 : Matrix (Fin M) (Fin M) ℂ)
      (div_pos hc hK_pos)] with H hH
    rw [Metric.mem_ball, dist_zero_right] at hH
    calc
      ‖(μI₁ + μI₂) * ‖(cascadedLegMatrixI C)ᴴ * H * cascadedLegMatrixI C‖ ^ 2 +
          (μO₁ + μO₂) * ‖(cascadedLegMatrixO C)ᴴ * H * cascadedLegMatrixO C‖ ^ 2‖
          ≤ K * ‖H‖ ^ 2 := hbound H
      _ = (K * ‖H‖) * ‖H‖ := by ring
      _ ≤ ((K + 1) * (c / (K + 1))) * ‖H‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg H)
        exact mul_le_mul (by linarith) hH.le (norm_nonneg H) (by linarith)
      _ = c * ‖H‖ := by field_simp
  exact ⟨hfd.differentiableAt, fun H ↦ (congrArg (fun f ↦ f H) hfd.fderiv).trans rfl⟩

/-- Differentiability of `kktLagrangian` `(A-1)` with respect to $\mathbf{W}$ at any Hermitian
matrix $\mathbf{W}$. -/
theorem differentiableAt_kktLagrangian {M N : ℕ} (C : StarRisChannel M N)
    (pt : ScaIterationPoint M N) {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.IsHermitian)
    (Ut Ur : Matrix (Fin N) (Fin N) ℂ) (Y : Matrix (Fin M) (Fin M) ℂ)
    (lam μI₁ μI₂ μO₁ μO₂ τConst : ℝ) :
    DifferentiableAt ℝ
      (fun X ↦ kktLagrangian C pt X Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst) W :=
  (kktLagrangian_hasFDerivAt_aux C pt hW Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst).1

/-- Fréchet derivative characterization of `kktLagrangian` `(A-1)` with respect to $\mathbf{W}$
at any Hermitian $\mathbf{W}$. -/
theorem hasFDerivAt_kktLagrangian {M N : ℕ} (C : StarRisChannel M N)
    (pt : ScaIterationPoint M N) {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.IsHermitian)
    (Ut Ur : Matrix (Fin N) (Fin N) ℂ) (Y : Matrix (Fin M) (Fin M) ℂ)
    (lam μI₁ μI₂ μO₁ μO₂ τConst : ℝ) :
    HasFDerivAt
      (fun X ↦ kktLagrangian C pt X Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst)
      (fderiv ℝ (fun X ↦ kktLagrangian C pt X Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst) W)
      W :=
  (differentiableAt_kktLagrangian C pt hW Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst).hasFDerivAt

/-- Directional evaluation of the Fréchet derivative of `kktLagrangian` at any Hermitian
$\mathbf{W}$, recovering `(A-3)` in `kktLagrangianMatrix` with the uniform factor of $2$. -/
theorem fderiv_kktLagrangian_apply {M N : ℕ} (C : StarRisChannel M N)
    (pt : ScaIterationPoint M N) {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.IsHermitian)
    (Ut Ur : Matrix (Fin N) (Fin N) ℂ) (Y : Matrix (Fin M) (Fin M) ℂ)
    (lam μI₁ μI₂ μO₁ μO₂ τConst : ℝ) (H : Matrix (Fin M) (Fin M) ℂ) :
    fderiv ℝ (fun X ↦ kktLagrangian C pt X Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst) W H =
      (((lam : ℂ) • 1 - kktLagrangianMatrix C pt W Ut Ur μI₁ μI₂ μO₁ μO₂ - Y) * H).trace.re :=
  (kktLagrangian_hasFDerivAt_aux C pt hW Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst).2 H

/-- First-order stationarity equivalence `(A-2c)` $\leftrightarrow$ `(A-3)`: the Fréchet
derivative of `kktLagrangian` vanishes at Hermitian $\mathbf{W}$ if and only if
$\mathbf{Y} = \lambda \mathbf{I} - \bm{\Lambda}$ with `kktLagrangianMatrix`. -/
theorem fderiv_kktLagrangian_eq_zero_iff {M N : ℕ} (C : StarRisChannel M N)
    (pt : ScaIterationPoint M N) {W : Matrix (Fin M) (Fin M) ℂ} (hW : W.IsHermitian)
    (Ut Ur : Matrix (Fin N) (Fin N) ℂ) (Y : Matrix (Fin M) (Fin M) ℂ)
    (lam μI₁ μI₂ μO₁ μO₂ τConst : ℝ) :
    (DifferentiableAt ℝ (fun X ↦ kktLagrangian C pt X Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst) W ∧
        fderiv ℝ (fun X ↦ kktLagrangian C pt X Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst) W = 0) ↔
      Y = (lam : ℂ) • 1 - kktLagrangianMatrix C pt W Ut Ur μI₁ μI₂ μO₁ μO₂ := by
  let A : Matrix (Fin M) (Fin M) ℂ :=
    (lam : ℂ) • 1 - kktLagrangianMatrix C pt W Ut Ur μI₁ μI₂ μO₁ μO₂ - Y
  constructor
  · intro ⟨_, h⟩
    have h0 : fderiv ℝ (fun X ↦ kktLagrangian C pt X Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst) W Aᴴ =
        0 := by rw [h]; rfl
    rw [fderiv_kktLagrangian_apply C pt hW Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst Aᴴ] at h0
    change (A * Aᴴ).trace.re = 0 at h0
    rw [trace_re_mul_conjTranspose_self] at h0
    have hA : A = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
    exact (sub_eq_zero.mp hA).symm
  · intro hY
    refine ⟨differentiableAt_kktLagrangian C pt hW Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst, ?_⟩
    ext H
    rw [fderiv_kktLagrangian_apply C pt hW Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst H, hY]
    simp

/-- Karush-Kuhn-Tucker (KKT) dual stationarity system `(A-2)`–`(A-3)` for the receive
beamforming matrix $\mathbf{W}$. -/
def KktDualStationarity {M : ℕ} (Λ Y W : Matrix (Fin M) (Fin M) ℂ) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ Λ.IsHermitian ∧ Y.PosSemidef ∧ W.PosSemidef ∧ W.trace = 1 ∧
    Y * W = 0 ∧ Y = (lam : ℂ) • 1 - Λ

/-- Definitional unfolding of `KktDualStationarity`. -/
theorem kktDualStationarity_def {M : ℕ} (Λ Y W : Matrix (Fin M) (Fin M) ℂ) (lam : ℝ) :
    KktDualStationarity Λ Y W lam =
      (0 ≤ lam ∧ Λ.IsHermitian ∧ Y.PosSemidef ∧ W.PosSemidef ∧ W.trace = 1 ∧
        Y * W = 0 ∧ Y = (lam : ℂ) • 1 - Λ) := by rfl

/-- Extract Hermitian symmetry of $\bm{\Lambda}$ from `KktDualStationarity`. -/
theorem KktDualStationarity.isHermitian {M : ℕ} {Λ Y W : Matrix (Fin M) (Fin M) ℂ} {lam : ℝ}
    (hkkt : KktDualStationarity Λ Y W lam) : Λ.IsHermitian := by
  rw [kktDualStationarity_def] at hkkt
  exact hkkt.2.1

/-- Bridge from vanishing Fréchet derivative of `kktLagrangian` `(A-1)` and primal/dual KKT
feasibility `(A-2a)`–`(A-2b)` to `KktDualStationarity`. -/
theorem kktDualStationarity_of_fderiv_eq_zero {M N : ℕ} (C : StarRisChannel M N)
    (pt : ScaIterationPoint M N) {W : Matrix (Fin M) (Fin M) ℂ}
    {Ut Ur : Matrix (Fin N) (Fin N) ℂ} {Y : Matrix (Fin M) (Fin M) ℂ}
    {lam : ℝ} (μI₁ μI₂ μO₁ μO₂ τConst : ℝ)
    (hlam : 0 ≤ lam) (hW : W.PosSemidef) (hUt : Ut.IsHermitian) (hUr : Ur.IsHermitian)
    (hY : Y.PosSemidef) (htr : W.trace = 1) (hYW : Y * W = 0)
    (hfderiv : DifferentiableAt ℝ
        (fun X ↦ kktLagrangian C pt X Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst) W ∧
      fderiv ℝ (fun X ↦ kktLagrangian C pt X Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst) W = 0) :
    KktDualStationarity (kktLagrangianMatrix C pt W Ut Ur μI₁ μI₂ μO₁ μO₂) Y W lam :=
  ⟨hlam, kktLagrangianMatrix_isHermitian C pt hW.1 hUt hUr μI₁ μI₂ μO₁ μO₂, hY, hW, htr, hYW,
    (fderiv_kktLagrangian_eq_zero_iff C pt hW.1 Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst).mp hfderiv⟩

/-- Converse bridge: any solution of `KktDualStationarity` using `kktLagrangianMatrix` satisfies
first-order stationarity $\nabla_{\mathbf{W}} \mathcal{L} = 0$ `(A-2c)` for `kktLagrangian`. -/
theorem fderiv_kktLagrangian_eq_zero_of_kktDualStationarity {M N : ℕ} (C : StarRisChannel M N)
    (pt : ScaIterationPoint M N) {W : Matrix (Fin M) (Fin M) ℂ}
    {Ut Ur : Matrix (Fin N) (Fin N) ℂ} {Y : Matrix (Fin M) (Fin M) ℂ}
    {lam μI₁ μI₂ μO₁ μO₂ : ℝ} (τConst : ℝ)
    (hkkt : KktDualStationarity (kktLagrangianMatrix C pt W Ut Ur μI₁ μI₂ μO₁ μO₂) Y W lam) :
    DifferentiableAt ℝ (fun X ↦ kktLagrangian C pt X Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst) W ∧
      fderiv ℝ (fun X ↦ kktLagrangian C pt X Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst) W = 0 :=
  (fderiv_kktLagrangian_eq_zero_iff C pt hkkt.2.2.2.1.1 Ut Ur Y lam μI₁ μI₂ μO₁ μO₂ τConst).mpr
    hkkt.2.2.2.2.2.2

/-- Complementary slackness $\mathbf{Y}^* \mathbf{W}^* = \mathbf{0}$ together with
$\mathrm{Tr}(\mathbf{W}^*) = 1$ prevents $\mathbf{Y}^*$ from being positive definite. -/
theorem kkt_not_posDef_of_trace_one {M : ℕ} {Y W : Matrix (Fin M) (Fin M) ℂ}
    (hYW : Y * W = 0) (htr : W.trace = 1) : ¬ Y.PosDef := by
  intro hY
  rcases hY.isUnit with ⟨u, hu⟩
  have hW0 : W = 0 := by
    have hmul : ((u⁻¹ : (Matrix (Fin M) (Fin M) ℂ)ˣ) : Matrix (Fin M) (Fin M) ℂ) *
        (Y * W) = 0 := by rw [hYW, Matrix.mul_zero]
    rw [← hu, ← Matrix.mul_assoc] at hmul
    simpa [Units.inv_mul] using hmul
  rw [hW0, Matrix.trace_zero] at htr
  exact zero_ne_one htr

/-- Complementary slackness $\mathbf{Y}^* \mathbf{W}^* = \mathbf{0}$ together with
$\mathrm{Tr}(\mathbf{W}^*) = 1$ forces $\mathrm{rank}(\mathbf{Y}^*) < M$. -/
theorem kkt_rank_lt_dim {M : ℕ} {Y W : Matrix (Fin M) (Fin M) ℂ}
    (hYW : Y * W = 0) (htr : W.trace = 1) : Y.rank < M := by
  have hWne : W ≠ 0 := by
    intro h0
    rw [h0, Matrix.trace_zero] at htr
    exact zero_ne_one htr
  have hexcol : ∃ j : Fin M, W.col j ≠ 0 := by
    by_contra h0
    push Not at h0
    apply hWne
    ext i j
    exact congrFun (h0 j) i
  rcases hexcol with ⟨j, hj⟩
  have hker_mem : W.col j ∈ LinearMap.ker Y.mulVecLin := by
    rw [LinearMap.mem_ker]
    ext i
    have hij := congrFun (congrFun hYW i) j
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col]
      using hij
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker Y.mulVecLin) := by
    by_contra h0
    have hzero : Module.finrank ℂ (LinearMap.ker Y.mulVecLin) = 0 := by omega
    rw [Module.finrank_zero_iff] at hzero
    exact hj (congrArg Subtype.val (Subsingleton.elim ⟨W.col j, hker_mem⟩ 0))
  have hrn := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
  rw [Module.finrank_pi] at hrn
  change Y.rank + Module.finrank ℂ (LinearMap.ker Y.mulVecLin) = Fintype.card (Fin M) at hrn
  rw [Fintype.card_fin] at hrn
  omega

/-- Appendix A spectral equality: under `KktDualStationarity Λ Y W lam`, the maximum eigenvalue
of $\bm{\Lambda}$ equals $\lambda$. -/
theorem kkt_max_eigenvalue_eq {M : ℕ} {Λ Y W : Matrix (Fin M) (Fin M) ℂ} {lam : ℝ}
    (hkkt : KktDualStationarity Λ Y W lam) :
    (∀ i : Fin M, hkkt.isHermitian.eigenvalues i ≤ lam) ∧
      (∃ i : Fin M, hkkt.isHermitian.eigenvalues i = lam) := by
  have hΛ : Λ.IsHermitian := hkkt.isHermitian
  rw [kktDualStationarity_def] at hkkt
  have hY : Y.PosSemidef := hkkt.2.2.1
  have htr : W.trace = 1 := hkkt.2.2.2.2.1
  have hYW : Y * W = 0 := hkkt.2.2.2.2.2.1
  have hYeq : Y = (lam : ℂ) • 1 - Λ := hkkt.2.2.2.2.2.2
  have hle : ∀ i : Fin M, hΛ.eigenvalues i ≤ lam := by
    intro i
    let v : Fin M → ℂ := (hΛ.eigenvectorBasis i).ofLp
    have heig : Λ *ᵥ v = hΛ.eigenvalues i • v := hΛ.mulVec_eigenvectorBasis i
    have hv_norm : star v ⬝ᵥ v = 1 := by
      have hn := hΛ.eigenvectorBasis.orthonormal.1 i
      have hsum : (∑ m : Fin M, ‖v m‖ ^ 2) = 1 := by
        have hsq : (∑ m : Fin M, ‖v m‖ ^ 2) = ‖hΛ.eigenvectorBasis i‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
        rw [hsq, hn, one_pow]
      simp only [dotProduct, Pi.star_apply]
      have hterm : ∀ m : Fin M, star (v m) * v m = ((‖v m‖ ^ 2 : ℝ) : ℂ) := fun m ↦ by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp_rw [hterm]
      exact_mod_cast hsum
    have hYv : Y *ᵥ v = ((lam - hΛ.eigenvalues i : ℝ) : ℂ) • v := by
      rw [hYeq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig]
      ext m
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_sub]
      ring
    have hpsd : 0 ≤ star v ⬝ᵥ (Y *ᵥ v) := Matrix.posSemidef_iff_dotProduct_mulVec.mp hY |>.2 v
    have hre : 0 ≤ (star v ⬝ᵥ (Y *ᵥ v)).re := (Complex.nonneg_iff.mp hpsd).1
    rw [hYv, dotProduct_smul, hv_norm, smul_eq_mul, mul_one, Complex.ofReal_re] at hre
    linarith
  refine ⟨hle, ?_⟩
  by_contra hno
  push Not at hno
  have hpos : ∀ i : Fin M, 0 < lam - hΛ.eigenvalues i := fun i ↦
    sub_pos.mpr (lt_of_le_of_ne (hle i) (hno i))
  let U : Matrix (Fin M) (Fin M) ℂ := hΛ.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := Unitary.coe_mul_star_self hΛ.eigenvectorUnitary
  have hspec : Λ = U * Matrix.diagonal (RCLike.ofReal ∘ hΛ.eigenvalues) * Uᴴ := by
    have hs := hΛ.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at hs
  have hYdiag : Y =
      U * Matrix.diagonal (fun i ↦ ((lam - hΛ.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hYeq, hspec]
    have h1eq : (lam : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
        U * Matrix.diagonal (fun _ ↦ (lam : ℂ)) * Uᴴ := by
      have hd : Matrix.diagonal (fun _ : Fin M ↦ (lam : ℂ)) = (lam : ℂ) • 1 := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU]
    rw [h1eq, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    congr 2
    ext i
    simp [Complex.ofReal_sub]
  have hD_pos :
      (Matrix.diagonal (fun i : Fin M ↦ ((lam - hΛ.eigenvalues i : ℝ) : ℂ))).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    have hp := hpos i
    exact lt_of_le_of_ne (Complex.nonneg_iff.mpr ⟨hp.le, rfl⟩)
      (fun h ↦ hp.ne.symm (Complex.ofReal_injective (h.symm.trans Complex.ofReal_zero.symm)))
  have hU_inj : Function.Injective (fun v : Fin M → ℂ ↦ Matrix.vecMul v U) := by
    intro v₁ v₂ hv
    have h1 := congrArg (fun x ↦ Matrix.vecMul x Uᴴ) hv
    dsimp only at h1
    rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hUU, Matrix.vecMul_one,
      Matrix.vecMul_one] at h1
  have hY_pos : Y.PosDef := by
    rw [hYdiag]
    exact hD_pos.mul_mul_conjTranspose_same hU_inj
  exact kkt_not_posDef_of_trace_one hYW htr hY_pos

/-- Repaired Lemma 2 (`(A-4)`): under KKT dual stationarity `(A-2)`–`(A-3)` together with the
corank-one condition $M - 1 \le \mathrm{rank}(\mathbf{Y}^*)$, we have
$\mathrm{rank}(\mathbf{Y}^*) = M - 1$, $\mathrm{rank}(\mathbf{W}^*) = 1$, and
$\mathbf{W}^* = \mathbf{w}\mathbf{w}^H$ for a unit-norm receive beamformer $\mathbf{w}$. -/
theorem kkt_rank_one_of_corank_one {M : ℕ} {Λ Y W : Matrix (Fin M) (Fin M) ℂ} {lam : ℝ}
    (hkkt : KktDualStationarity Λ Y W lam) (hcorank : M - 1 ≤ Y.rank) :
    Y.rank = M - 1 ∧ W.rank = 1 ∧ ∃ w : ReceiveBeamformer M, W = beamformerLift w := by
  rw [kktDualStationarity_def] at hkkt
  have hW : W.PosSemidef := hkkt.2.2.2.1
  have htr : W.trace = 1 := hkkt.2.2.2.2.1
  have hYW : Y * W = 0 := hkkt.2.2.2.2.2.1
  have hlt : Y.rank < M := kkt_rank_lt_dim hYW htr
  have hrankY : Y.rank = M - 1 := by omega
  have hrn := LinearMap.finrank_range_add_finrank_ker Y.mulVecLin
  rw [Module.finrank_pi] at hrn
  change Y.rank + Module.finrank ℂ (LinearMap.ker Y.mulVecLin) = Fintype.card (Fin M) at hrn
  rw [Fintype.card_fin] at hrn
  have hker : Module.finrank ℂ (LinearMap.ker Y.mulVecLin) = 1 := by omega
  have hspan_le : Submodule.span ℂ (Set.range W.col) ≤ LinearMap.ker Y.mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext i
    have hij := congrFun (congrFun hYW i) j
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col]
      using hij
  have hW_le : W.rank ≤ 1 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    exact (Submodule.finrank_mono hspan_le).trans_eq hker
  rcases exists_receiveBeamformer_of_posSemidef_rank_le_one hW htr hW_le with ⟨w, rfl⟩
  exact ⟨hrankY, rank_beamformerLift w, w, rfl⟩

end AppendixAKkt

/-! ### KKT multiplicity and rank-two counterexamples -/

section Counterexamples

private lemma rank_half_one_two :
    ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).rank = 2 := by
  have htop : LinearMap.range ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVecLin = ⊤ := by
    rw [eq_top_iff]
    intro v _
    refine ⟨(2 : ℂ) • v, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    norm_num
  change Module.finrank ℂ ↥(LinearMap.range
    ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVecLin) = 2
  rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]

/-- Multiplicity counterexample for Lemma 2 / `(A-3)`: on $M = 2$, $\bm{\Lambda} = \mathbf{I}_2$
has top eigenvalue $1$ with multiplicity $2$, so $\lambda = 1$, $\mathbf{Y} = \mathbf{0}$, and
$\mathbf{W} = \frac{1}{2}\mathbf{I}_2$ satisfy `KktDualStationarity` while
$\mathrm{rank}(\mathbf{W}) = 2 \neq 1$. -/
theorem kkt_multiplicity_counterexample :
    let Λ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Y : Matrix (Fin 2) (Fin 2) ℂ := 0
    let W : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • 1
    KktDualStationarity Λ Y W 1 ∧ W.rank = 2 ∧ W.rank ≠ 1 := by
  intro Λ Y W
  have hWpsd : W.PosSemidef := by
    dsimp [W]
    rw [show ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (1 / 2 : ℝ) • 1 by
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; norm_num]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  have hWtr : W.trace = 1 := by
    dsimp [W]
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hkkt : KktDualStationarity Λ Y W 1 := by
    rw [kktDualStationarity_def]
    refine ⟨by norm_num, Matrix.isHermitian_one, Matrix.PosSemidef.zero, hWpsd, hWtr,
      by simp [Y], by simp [Y, Λ]⟩
  have hr : W.rank = 2 := rank_half_one_two
  exact ⟨hkkt, hr, by omega⟩

/-- Concrete non-degenerate $2 \times 2$ channel for the rank-two subproblem `(24)`
counterexample. -/
def counterexampleChannel : StarRisChannel 2 2 where
  G := 1
  hI := ![1, 1]
  hO := ![1, 1]
  hE := ![1 / 4, 1 / 4]
  noiseVar := 1
  noiseVar_pos := one_pos

@[simp] theorem counterexampleChannel_G : counterexampleChannel.G = 1 := by rfl
@[simp] theorem counterexampleChannel_hI : counterexampleChannel.hI = ![1, 1] := by rfl
@[simp] theorem counterexampleChannel_hO : counterexampleChannel.hO = ![1, 1] := by rfl
@[simp] theorem counterexampleChannel_hE : counterexampleChannel.hE = ![1 / 4, 1 / 4] := by rfl
@[simp] theorem counterexampleChannel_noiseVar : counterexampleChannel.noiseVar = 1 := by rfl

/-- Concrete full-CSI problem instance with $P_{\mathrm{I},\max} = P_{\mathrm{O},\max} = 2$. -/
def counterexampleFullProblem : FullCsiProblem 2 2 where
  channel := counterexampleChannel
  pIMax := 2
  pOMax := 2
  pIMax_pos := by norm_num
  pOMax_pos := by norm_num

@[simp] theorem counterexampleFullProblem_channel :
    counterexampleFullProblem.channel = counterexampleChannel := by rfl

private lemma unit_e0_normSq : (∑ n : Fin 2, ‖(![1, 0] : Fin 2 → ℂ) n‖ ^ 2) = 1 := by
  rw [Fin.sum_univ_two]; norm_num

private lemma unit_e1_normSq : (∑ n : Fin 2, ‖(![0, 1] : Fin 2 → ℂ) n‖ ^ 2) = 1 := by
  rw [Fin.sum_univ_two]; norm_num

/-- Concrete SCA iteration point with $\widetilde{\mathbf{W}} = \frac{1}{2}\mathbf{I}_2$,
$\widetilde{\mathbf{U}}_{\mathrm{t}} = \mathrm{diag}(1,0)$,
$\widetilde{\mathbf{U}}_{\mathrm{r}} = \mathrm{diag}(0,1)$,
$\varpi_{\mathrm{O},\mathrm{r}} = \varpi_{\mathrm{I},\mathrm{t}} = 1/3$, $\mu = 0$, and
$\tau = 10$. -/
def counterexamplePoint : ScaIterationPoint 2 2 where
  Wtilde := (1 / 2 : ℂ) • 1
  UtTilde := Matrix.diagonal ![1, 0]
  UrTilde := Matrix.diagonal ![0, 1]
  uT1 := ![1, 0]
  uR1 := ![0, 1]
  varpiOr := 1 / 3
  varpiIt := 1 / 3
  μ := 0
  τ := 10
  Wtilde_psd := by
    rw [show ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (1 / 2 : ℝ) • 1 by
      ext i j; simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]; norm_num]
    exact Matrix.PosSemidef.one.smul (by norm_num)
  UtTilde_psd := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  UrTilde_psd := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  uT1_normSq := unit_e0_normSq
  uR1_normSq := unit_e1_normSq
  varpiOr_pos := by norm_num
  varpiIt_pos := by norm_num
  μ_nonneg := le_rfl
  τ_pos := by norm_num

private lemma counterexample_qI : cascadedLegMatrixI counterexampleChannel = 1 := by
  rw [cascadedLegMatrixI_def, counterexampleChannel_G, counterexampleChannel_hI,
    Matrix.conjTranspose_one, Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma counterexample_qO : cascadedLegMatrixO counterexampleChannel = 1 := by
  rw [cascadedLegMatrixO_def, counterexampleChannel_G, counterexampleChannel_hO,
    Matrix.conjTranspose_one, Matrix.one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma polarizationUpper_sub_Lower_eq {N : ℕ} (A B At Bt : Matrix (Fin N) (Fin N) ℂ) :
    polarizationUpperRhs A B At Bt - polarizationLowerRhs A B At Bt =
      2 * ‖A - At‖ ^ 2 + 2 * ‖B - Bt‖ ^ 2 := by
  rw [polarizationUpperRhs_def, polarizationLowerRhs_def]
  have hf : ∀ X : Matrix (Fin N) (Fin N) ℂ,
      ‖X‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2 := fun X ↦ by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    have hsum : (∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ (2 : ℝ)) =
        ∑ i : Fin N, ∑ j : Fin N, ‖X i j‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Real.rpow_two ‖X i j‖
    rw [hsum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hsub : ∀ U V : Matrix (Fin N) (Fin N) ℂ,
      ‖U‖ ^ 2 + ‖V‖ ^ 2 - 2 * (U * Vᴴ).trace.re = ‖U - V‖ ^ 2 := fun U V ↦ by
    have hpt : ∀ x y : ℂ, ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * (x * star y).re = ‖x - y‖ ^ 2 := fun x y ↦ by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hf, hf, hf]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Matrix.sub_apply]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, hpt]
  have h1 := hsub (A + B) (At + Bt)
  have h2 := hsub (A - B) (At - Bt)
  have hpar : ‖(A + B) - (At + Bt)‖ ^ 2 + ‖(A - B) - (At - Bt)‖ ^ 2 =
      2 * ‖A - At‖ ^ 2 + 2 * ‖B - Bt‖ ^ 2 := by
    have hpt : ∀ x y : ℂ, ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := fun x y ↦ by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
        Complex.add_im, Complex.sub_re, Complex.sub_im]
      ring
    have ha : (A + B) - (At + Bt) = (A - At) + (B - Bt) := by abel
    have hb : (A - B) - (At - Bt) = (A - At) - (B - Bt) := by abel
    rw [ha, hb, hf, hf, hf, hf]
    simp only [Matrix.add_apply, Matrix.sub_apply]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, hpt]
  linarith

private lemma frobenius_beamformerLift_sub_half_one (w : ReceiveBeamformer 2) :
    ‖beamformerLift w - (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ^ 2 = 1 / 2 := by
  have hf : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      ‖X‖ ^ 2 = ∑ i : Fin 2, ∑ j : Fin 2, ‖X i j‖ ^ 2 := fun X ↦ by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2, ‖X i j‖ ^ (2 : ℝ)) =
        ∑ i : Fin 2, ∑ j : Fin 2, ‖X i j‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ Real.rpow_two ‖X i j‖
    rw [hsum, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [hf]
  have hnw : (∑ i : Fin 2, ‖w.vec i‖ ^ 2) = 1 := w.sum_normSq_vec
  rw [Fin.sum_univ_two] at hnw
  simp only [Fin.sum_univ_two, Matrix.sub_apply, beamformerLift_def, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue]
  norm_num
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hdiag0 : ‖w.vec 0 * (starRingEnd ℂ) (w.vec 0) - 1 / 2‖ ^ 2 =
      ((w.vec 0).re ^ 2 + (w.vec 0).im ^ 2 - 1 / 2) ^ 2 := by
    have hmul : w.vec 0 * (starRingEnd ℂ) (w.vec 0) =
        (((w.vec 0).re ^ 2 + (w.vec 0).im ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_apply, ← sq, ← sq]
    rw [hmul]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im]
    ring
  have hdiag1 : ‖w.vec 1 * (starRingEnd ℂ) (w.vec 1) - 1 / 2‖ ^ 2 =
      ((w.vec 1).re ^ 2 + (w.vec 1).im ^ 2 - 1 / 2) ^ 2 := by
    have hmul : w.vec 1 * (starRingEnd ℂ) (w.vec 1) =
        (((w.vec 1).re ^ 2 + (w.vec 1).im ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_apply, ← sq, ← sq]
    rw [hmul]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.div_ofNat_re, Complex.one_re,
      Complex.div_ofNat_im, Complex.one_im]
    ring
  have hnw' : ((w.vec 0).re ^ 2 + (w.vec 0).im ^ 2) +
      ((w.vec 1).re ^ 2 + (w.vec 1).im ^ 2) = 1 := by
    rwa [← hsq (w.vec 0), ← hsq (w.vec 1)]
  rw [hdiag0, hdiag1, mul_pow, mul_pow, hsq, hsq]
  nlinarith only [hnw']

private lemma trace_beamformerLift_mul_posSemidef_re (w : ReceiveBeamformer 2)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U.PosSemidef) {ε : ℝ} (hε : ε ≠ 0) :
    (beamformerLift w * U).trace.re ≤
      (1 + ε ^ 2) * ‖w.vec 0‖ ^ 2 * (U 0 0).re +
        (1 + 1 / ε ^ 2) * ‖w.vec 1‖ ^ 2 * (U 1 1).re := by
  let v : Fin 2 → ℂ := ![((ε : ℝ) : ℂ) * w.vec 0, ((-(1 / ε) : ℝ) : ℂ) * w.vec 1]
  have hpsd_v : 0 ≤ (star v ⬝ᵥ (U *ᵥ v)).re :=
    (Complex.nonneg_iff.mp (Matrix.posSemidef_iff_dotProduct_mulVec.mp hU |>.2 v)).1
  have htr : (beamformerLift w * U).trace.re = (star w.vec ⬝ᵥ (U *ᵥ w.vec)).re := by
    rw [Matrix.trace_mul_comm, beamformerLift_def]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, dotProduct, Matrix.mulVec, Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      have h : U i j * (w.vec j * star (w.vec i)) = star (w.vec i) * (U i j * w.vec j) := by
        ring
      rw [h]
  have hH : U 1 0 = star (U 0 1) := by
    have h01 := congrFun (congrFun hU.1.eq 1) 0
    simpa [Matrix.conjTranspose_apply] using h01.symm
  have him0 : (U 0 0).im = 0 := by
    have h00 := congrFun (congrFun hU.1.eq 0) 0
    have him := congrArg Complex.im h00
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at him
    linarith
  have him1 : (U 1 1).im = 0 := by
    have h11 := congrFun (congrFun hU.1.eq 1) 1
    have him := congrArg Complex.im h11
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at him
    linarith
  have hsum : (star w.vec ⬝ᵥ (U *ᵥ w.vec)).re + (star v ⬝ᵥ (U *ᵥ v)).re =
      (1 + ε ^ 2) * ‖w.vec 0‖ ^ 2 * (U 0 0).re +
        (1 + 1 / ε ^ 2) * ‖w.vec 1‖ ^ 2 * (U 1 1).re := by
    have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      v, hH, him0, him1, hsq]
    field_simp [hε]
    ring
  linarith only [htr, hpsd_v, hsum]

private lemma dc_e0_trace_re (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.PosSemidef) :
    (Uᴴ * (1 - Matrix.vecMulVec ![1, 0] (star ![1, 0]))).trace.re = (U 1 1).re := by
  rw [hU.1.eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two, Fin.isValue]
  norm_num

private lemma dc_e1_trace_re (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.PosSemidef) :
    (Uᴴ * (1 - Matrix.vecMulVec ![0, 1] (star ![0, 1]))).trace.re = (U 0 0).re := by
  rw [hU.1.eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two, Fin.isValue]
  norm_num

/-- Subproblem `(24)` rank-two counterexample: on the concrete $M = 2, N = 2$ instance
`counterexampleFullProblem` with `pI = 3/2`, `pO = 1`, `order = .indoorFirst`, and
`counterexamplePoint`, there exists a rank-two feasible solution `sol₂` achieving objective value
`3 / 2`, whereas every feasible solution with `sol.W.rank ≤ 1` has strictly smaller objective
value `< 3 / 2`. -/
theorem rankRelaxed_counterexample_rank_two :
    (∃ sol₂ : RankRelaxedSolution 2 2,
      IsRankRelaxedFeasible counterexampleFullProblem .indoorFirst (3 / 2) 1
        counterexamplePoint sol₂ ∧
      sol₂.W.rank = 2 ∧ rankRelaxedObjective counterexamplePoint sol₂ = 3 / 2) ∧
    (∀ sol : RankRelaxedSolution 2 2,
      IsRankRelaxedFeasible counterexampleFullProblem .indoorFirst (3 / 2) 1
        counterexamplePoint sol →
      sol.W.rank ≤ 1 → rankRelaxedObjective counterexamplePoint sol < 3 / 2) := by
  let prob := counterexampleFullProblem
  let pt := counterexamplePoint
  constructor
  · let sol₂ : RankRelaxedSolution 2 2 :=
      ⟨pt.UtTilde, pt.UrTilde, pt.Wtilde, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 1 / 2, 0, 0, 3 / 2⟩
    refine ⟨sol₂, ?_, rank_half_one_two, ?_⟩
    · rw [isRankRelaxedFeasible_def]
      have hWtr : sol₂.W.trace = 1 := by
        change ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).trace = 1
        rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
        norm_num
      have hdiag : ∀ n : Fin 2, (sol₂.Ut n n + sol₂.Ur n n).re ≤ 1 := fun n ↦ by
        fin_cases n <;> simp [sol₂, pt, counterexamplePoint]
      have htrI : (pt.Wtilde * pt.UtTilde).trace.re = 1 / 2 := by
        change (((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          Matrix.diagonal ![1, 0]).trace.re = 1 / 2
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
        simp [Matrix.trace, Fin.sum_univ_two]
      have htrO : (pt.Wtilde * pt.UrTilde).trace.re = 1 / 2 := by
        change (((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          Matrix.diagonal ![0, 1]).trace.re = 1 / 2
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
        simp [Matrix.trace, Fin.sum_univ_two]
      have hLowI : 4 * sol₂.tLowI ≤ polarizationLowerRhs
          ((cascadedLegMatrixI prob.channel)ᴴ * sol₂.W * cascadedLegMatrixI prob.channel)
          sol₂.Ut
          ((cascadedLegMatrixI prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixI prob.channel)
          pt.UtTilde := by
        simp only [prob, counterexampleFullProblem_channel, counterexample_qI,
          Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
        rw [polarizationLowerRhs_self pt.Wtilde_psd.1 pt.UtTilde_psd.1, htrI]
      have hLowO : 4 * sol₂.tLowO ≤ polarizationLowerRhs
          ((cascadedLegMatrixO prob.channel)ᴴ * sol₂.W * cascadedLegMatrixO prob.channel)
          sol₂.Ur
          ((cascadedLegMatrixO prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixO prob.channel)
          pt.UrTilde := by
        simp only [prob, counterexampleFullProblem_channel, counterexample_qO,
          Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
        rw [polarizationLowerRhs_self pt.Wtilde_psd.1 pt.UrTilde_psd.1, htrO]
      have hUpI : polarizationUpperRhs
          ((cascadedLegMatrixI prob.channel)ᴴ * sol₂.W * cascadedLegMatrixI prob.channel)
          sol₂.Ut
          ((cascadedLegMatrixI prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixI prob.channel)
          pt.UtTilde ≤ 4 * sol₂.tUpI := by
        simp only [prob, counterexampleFullProblem_channel, counterexample_qI,
          Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
        rw [polarizationUpperRhs_self pt.Wtilde_psd.1 pt.UtTilde_psd.1, htrI]
      have hUpO : polarizationUpperRhs
          ((cascadedLegMatrixO prob.channel)ᴴ * sol₂.W * cascadedLegMatrixO prob.channel)
          sol₂.Ur
          ((cascadedLegMatrixO prob.channel)ᴴ * pt.Wtilde * cascadedLegMatrixO prob.channel)
          pt.UrTilde ≤ 4 * sol₂.tUpO := by
        simp only [prob, counterexampleFullProblem_channel, counterexample_qO,
          Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
        rw [polarizationUpperRhs_self pt.Wtilde_psd.1 pt.UrTilde_psd.1, htrO]
      have hSic : IsConservativeSicFeasible .indoorFirst (3 / 2) 1
          sol₂.tLowI sol₂.tUpI sol₂.tLowO sol₂.tUpO := by
        rw [isConservativeSicFeasible_def]; norm_num [sol₂]
      have hBeck : IsBeckSlackFeasible .indoorFirst (3 / 2) 1 prob.channel.noiseVar
          sol₂.tLowI sol₂.tUpI sol₂.tLowO sol₂.tUpO sol₂.φ pt.varpiOr pt.varpiIt := by
        rw [isBeckSlackFeasible_def, beckUpperApprox_def]
        norm_num [sol₂, prob, pt, counterexamplePoint]
      have hDcT : (sol₂.Utᴴ * (1 - Matrix.vecMulVec pt.uT1 (star pt.uT1))).trace.re ≤
          sol₂.varrhoT := by
        change (pt.UtTildeᴴ * (1 - Matrix.vecMulVec ![1, 0] (star ![1, 0]))).trace.re ≤ 0
        rw [dc_e0_trace_re pt.UtTilde pt.UtTilde_psd]
        simp [pt, counterexamplePoint]
      have hDcR : (sol₂.Urᴴ * (1 - Matrix.vecMulVec pt.uR1 (star pt.uR1))).trace.re ≤
          sol₂.varrhoR := by
        change (pt.UrTildeᴴ * (1 - Matrix.vecMulVec ![0, 1] (star ![0, 1]))).trace.re ≤ 0
        rw [dc_e1_trace_re pt.UrTilde pt.UrTilde_psd]
        simp [pt, counterexamplePoint]
      have h24c : sol₂.ξ ≤ 1 + sol₂.φ - pt.μ * (1 + SicOrder.indoorFirst.uI *
          eveSnrLiftedI prob.channel sol₂.Ut (3 / 2) +
          SicOrder.indoorFirst.uO * eveSnrLiftedO prob.channel sol₂.Ur 1) := by
        norm_num [sol₂, pt, counterexamplePoint]
      have h24d : sol₂.ξ ≤ 1 +
          SicOrder.indoorFirst.uI * (1 * sol₂.tLowO / prob.channel.noiseVar) +
          SicOrder.indoorFirst.uO * ((3 / 2) * sol₂.tLowI / prob.channel.noiseVar) -
          pt.μ * (1 + SicOrder.indoorFirst.uI * eveSnrLiftedO prob.channel sol₂.Ur 1 +
            SicOrder.indoorFirst.uO * eveSnrLiftedI prob.channel sol₂.Ut (3 / 2)) := by
        norm_num [sol₂, pt, prob, counterexamplePoint]
      exact ⟨hWtr, hdiag, pt.Wtilde_psd, pt.UtTilde_psd, pt.UrTilde_psd, hLowI, hLowO, hUpI, hUpO,
        hSic, hBeck, hDcT, hDcR, h24c, h24d, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · rw [rankRelaxedObjective_def]; norm_num [sol₂]
  · intro sol hfeas hW_rank
    by_contra hge
    push Not at hge
    rw [rankRelaxedObjective_def] at hge
    rw [isRankRelaxedFeasible_def] at hfeas
    rcases hfeas with ⟨hWtr, hdiag, hWpsd, hUtpsd, hUrpsd, hLowI, hLowO, _, hUpO,
      _, hBeck, hDcT, hDcR, h24c, h24d, hφ0, hϱT0, hϱR0, hξ0⟩
    simp only [counterexampleFullProblem_channel, counterexample_qI, counterexample_qO,
      Matrix.conjTranspose_one, Matrix.mul_one,
      counterexampleChannel_noiseVar, div_one, SicOrder.uI_indoorFirst, SicOrder.uO_indoorFirst,
      one_mul, zero_mul, add_zero] at hLowI hLowO hUpO h24c h24d
    have hμ0 : pt.μ = 0 := rfl
    have hτ10 : pt.τ = 10 := rfl
    rw [hμ0, zero_mul, sub_zero] at h24c h24d
    rw [hτ10] at hge
    set δ : ℝ := sol.varrhoT + sol.varrhoR with hδ_def
    set s : ℝ := sol.ξ - 3 / 2 with hs_def
    have hδ0 : 0 ≤ δ := add_nonneg hϱT0 hϱR0
    have h10δ : 10 * δ ≤ s := by linarith only [hge, hδ_def, hs_def]
    have hs0 : 0 ≤ s := by linarith only [hδ0, h10δ]
    have hφ_lb : 1 / 2 + s ≤ sol.φ := by linarith only [h24c, hs_def]
    have htLowO_lb : 1 / 2 + s ≤ sol.tLowO := by linarith only [h24d, hs_def]
    rcases exists_receiveBeamformer_of_posSemidef_rank_le_one hWpsd hWtr hW_rank with ⟨w, hWeq⟩
    have hgap : 1 / 4 ≤ sol.tUpO - sol.tLowO := by
      have hdiff := polarizationUpper_sub_Lower_eq sol.W sol.Ur pt.Wtilde pt.UrTilde
      have hnormW : ‖sol.W - pt.Wtilde‖ ^ 2 = 1 / 2 := by
        rw [hWeq]
        exact frobenius_beamformerLift_sub_half_one w
      have hUr_nn : 0 ≤ ‖sol.Ur - pt.UrTilde‖ ^ 2 := sq_nonneg _
      linarith only [hLowO, hUpO, hdiff, hnormW, hUr_nn]
    have htUpO_lb : 3 / 4 + s ≤ sol.tUpO := by linarith only [htLowO_lb, hgap]
    have hbeck' : ((sol.tUpO + 1) ^ 2 / 3 + 3 * sol.φ ^ 2) / 2 ≤ (3 / 2) * sol.tLowI := by
      simp only [isBeckSlackFeasible_def, beckUpperApprox_def,
        counterexampleFullProblem_channel, counterexampleChannel_noiseVar,
        counterexamplePoint] at hBeck
      linarith only [hBeck]
    have hsq1 : (7 / 4 + s) ^ 2 ≤ (sol.tUpO + 1) ^ 2 := by
      have h74 : 0 ≤ 7 / 4 + s := by linarith only [hs0]
      nlinarith only [htUpO_lb, h74]
    have hsq2 : (1 / 2 + s) ^ 2 ≤ sol.φ ^ 2 := by
      have h12 : 0 ≤ 1 / 2 + s := by linarith only [hs0]
      nlinarith only [hφ_lb, h12]
    have htLowI_lb : 85 / 144 + 25 / 18 * s + 10 / 9 * s ^ 2 ≤ sol.tLowI := by
      linarith only [hbeck', hsq1, hsq2]
    have hsum_lb : 157 / 144 + 43 / 18 * s + 10 / 9 * s ^ 2 ≤ sol.tLowI + sol.tLowO := by
      linarith only [htLowI_lb, htLowO_lb]
    have htLowI_tr : sol.tLowI ≤ (sol.W * sol.Ut).trace.re :=
      le_trace_re_of_polarizationLowerRhs hWpsd.1 hUtpsd.1 hLowI
    have htLowO_tr : sol.tLowO ≤ (sol.W * sol.Ur).trace.re :=
      le_trace_re_of_polarizationLowerRhs hWpsd.1 hUrpsd.1 hLowO
    have hUt_diag11 : (sol.Ut 1 1).re ≤ sol.varrhoT := by
      have hDcT' : (sol.Utᴴ * (1 - Matrix.vecMulVec ![1, 0] (star ![1, 0]))).trace.re ≤
          sol.varrhoT := hDcT
      rwa [dc_e0_trace_re sol.Ut hUtpsd] at hDcT'
    have hUr_diag00 : (sol.Ur 0 0).re ≤ sol.varrhoR := by
      have hDcR' : (sol.Urᴴ * (1 - Matrix.vecMulVec ![0, 1] (star ![0, 1]))).trace.re ≤
          sol.varrhoR := hDcR
      rwa [dc_e1_trace_re sol.Ur hUrpsd] at hDcR'
    have hUt_nn0 : 0 ≤ (sol.Ut 0 0).re := (Complex.nonneg_iff.mp (hUtpsd.diag_nonneg (i := 0))).1
    have hUr_nn0 : 0 ≤ (sol.Ur 0 0).re := (Complex.nonneg_iff.mp (hUrpsd.diag_nonneg (i := 0))).1
    have hUt_nn1 : 0 ≤ (sol.Ut 1 1).re := (Complex.nonneg_iff.mp (hUtpsd.diag_nonneg (i := 1))).1
    have hUr_nn1 : 0 ≤ (sol.Ur 1 1).re := (Complex.nonneg_iff.mp (hUrpsd.diag_nonneg (i := 1))).1
    have hUt_diag00 : (sol.Ut 0 0).re ≤ 1 := by
      have hd0 := hdiag 0; rw [Complex.add_re] at hd0; linarith only [hd0, hUr_nn0]
    have hUr_diag11 : (sol.Ur 1 1).re ≤ 1 := by
      have hd1 := hdiag 1; rw [Complex.add_re] at hd1; linarith only [hd1, hUt_nn1]
    have hw_sum : ‖w.vec 0‖ ^ 2 + ‖w.vec 1‖ ^ 2 = 1 := by
      have h := w.sum_normSq_vec; rwa [Fin.sum_univ_two] at h
    have hw0_le : ‖w.vec 0‖ ^ 2 ≤ 1 := by linarith only [hw_sum, sq_nonneg ‖w.vec 1‖]
    have hw1_le : ‖w.vec 1‖ ^ 2 ≤ 1 := by linarith only [hw_sum, sq_nonneg ‖w.vec 0‖]
    have hboundI : sol.tLowI ≤ (17 / 16) * ‖w.vec 0‖ ^ 2 + 17 * sol.varrhoT := by
      have htr := trace_beamformerLift_mul_posSemidef_re w hUtpsd (by norm_num : (1 / 4 : ℝ) ≠ 0)
      rw [← hWeq] at htr
      have ht1 : (1 + (1 / 4 : ℝ) ^ 2) * ‖w.vec 0‖ ^ 2 * (sol.Ut 0 0).re ≤
          (17 / 16) * ‖w.vec 0‖ ^ 2 := by
        nlinarith only [hUt_diag00, sq_nonneg ‖w.vec 0‖]
      have ht2 : (1 + 1 / (1 / 4 : ℝ) ^ 2) * ‖w.vec 1‖ ^ 2 * (sol.Ut 1 1).re ≤
          17 * sol.varrhoT := by
        have h1 : ‖w.vec 1‖ ^ 2 * (sol.Ut 1 1).re ≤ 1 * sol.varrhoT := by
          nlinarith only [hw1_le, hUt_nn1, hUt_diag11, sq_nonneg ‖w.vec 1‖]
        linarith only [h1]
      linarith only [htLowI_tr, htr, ht1, ht2]
    have hboundO : sol.tLowO ≤ 17 * sol.varrhoR + (17 / 16) * ‖w.vec 1‖ ^ 2 := by
      have htr := trace_beamformerLift_mul_posSemidef_re w hUrpsd (by norm_num : (4 : ℝ) ≠ 0)
      rw [← hWeq] at htr
      have ht1 : (1 + (4 : ℝ) ^ 2) * ‖w.vec 0‖ ^ 2 * (sol.Ur 0 0).re ≤ 17 * sol.varrhoR := by
        have h1 : ‖w.vec 0‖ ^ 2 * (sol.Ur 0 0).re ≤ 1 * sol.varrhoR := by
          nlinarith only [hw0_le, hUr_nn0, hUr_diag00, sq_nonneg ‖w.vec 0‖]
        linarith only [h1]
      have ht2 : (1 + 1 / (4 : ℝ) ^ 2) * ‖w.vec 1‖ ^ 2 * (sol.Ur 1 1).re ≤
          (17 / 16) * ‖w.vec 1‖ ^ 2 := by
        nlinarith only [hUr_diag11, sq_nonneg ‖w.vec 1‖]
      linarith only [htLowO_tr, htr, ht1, ht2]
    have hsum_ub : sol.tLowI + sol.tLowO ≤ 153 / 144 + 17 / 10 * s := by
      have h1 : sol.tLowI + sol.tLowO ≤ 17 / 16 + 17 * δ := by
        linarith only [hboundI, hboundO, hw_sum]
      linarith only [h1, h10δ]
    nlinarith only [hsum_lb, hsum_ub, hs0]

/-- Counterexample showing that the printed factor-of-2 mismatch in `literalEqA3Matrix` fails
the first-order KKT stationarity equation for `kktLagrangian` `(A-1)` on `counterexampleChannel`
and `counterexamplePoint`: setting $\mathbf{W} = \mathbf{I}_2$, $\mathbf{U}_{\mathrm{t}} =
\mathbf{U}_{\mathrm{r}} = \mathbf{0}$, $\lambda = 0$, $\mu_{\mathrm{I},1} = 1$, and
$\mathbf{Y} = -\bm{\Lambda}_{\mathrm{lit}}$ gives $\nabla_{\mathbf{W}} \mathcal{L} \neq 0$. -/
theorem literalEqA3Matrix_not_fderiv_kktLagrangian :
    let W : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Ut : Matrix (Fin 2) (Fin 2) ℂ := 0
    let Ur : Matrix (Fin 2) (Fin 2) ℂ := 0
    let Λlit := literalEqA3Matrix counterexampleChannel counterexamplePoint W Ut Ur 1 0 0 0
    let Y : Matrix (Fin 2) (Fin 2) ℂ := -Λlit
    DifferentiableAt ℝ (fun X ↦ kktLagrangian counterexampleChannel counterexamplePoint
      X Ut Ur Y 0 1 0 0 0 0) W ∧
      fderiv ℝ (fun X ↦ kktLagrangian counterexampleChannel counterexamplePoint
        X Ut Ur Y 0 1 0 0 0 0) W ≠ 0 := by
  intro W Ut Ur Λlit Y
  refine ⟨differentiableAt_kktLagrangian counterexampleChannel counterexamplePoint
    Matrix.isHermitian_one Ut Ur Y 0 1 0 0 0 0, ?_⟩
  intro hzero
  have h1 : fderiv ℝ (fun X ↦ kktLagrangian counterexampleChannel counterexamplePoint
      X Ut Ur Y 0 1 0 0 0 0) W 1 =
      (((0 : ℂ) • 1 - kktLagrangianMatrix counterexampleChannel counterexamplePoint
        W Ut Ur 1 0 0 0 - Y) * 1).trace.re :=
    fderiv_kktLagrangian_apply counterexampleChannel counterexamplePoint
      Matrix.isHermitian_one Ut Ur Y 0 1 0 0 0 0 1
  have h0 : fderiv ℝ (fun X ↦ kktLagrangian counterexampleChannel counterexamplePoint
      X Ut Ur Y 0 1 0 0 0 0) W 1 = 0 := by
    rw [hzero]; rfl
  rw [h0] at h1
  have htr : (((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      kktLagrangianMatrix counterexampleChannel counterexamplePoint W Ut Ur 1 0 0 0 - Y) *
      1).trace.re = 2 := by
    simp only [Y, Λlit, literalEqA3Matrix_def, kktLagrangianMatrix_def, counterexample_qI, W, Ut,
      Ur, counterexamplePoint, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      Matrix.conjTranspose_zero, zero_smul, add_zero, sub_zero]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  linarith

end Counterexamples

end Papers.arxiv_2111_02642
end
