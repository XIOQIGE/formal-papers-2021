module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Xinyue Pei, Yingyang Chen, Miaowen Wen, Hua Yu, Erdal Panayirci, H. Vincent Poor,
"Next-Generation Multiple Access Based on NOMA with Power Level Modulation",
arXiv:2107.12668 (v1), https://arxiv.org/abs/2107.12668.
Original paper copyright (c) 2021 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FeedbackChannel.PamConstellation
public import PaperLib.InformationTheory.GaussianChannel
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# System Model for Downlink NOMA with Power Level Modulation

This module formalizes the downlink two-user power-selection non-orthogonal multiple access
(PS-NOMA) transmission and decoding model of X. Pei, Y. Chen, M. Wen, H. Yu, E. Panayirci,
and H. V. Poor, *"Next-Generation Multiple Access Based on NOMA with Power Level Modulation"*,
`arXiv:2107.12668v1`, Section II, under standard Lean axioms.

The system consists of a single-antenna base station (BS), a near user $U_A$, and a far user
$U_B$ with complex Gaussian channels $h_A \sim \mathcal{N}_c(0, \beta_A)$ and
$h_B \sim \mathcal{N}_c(0, \beta_B)$ satisfying $\beta_A \ge \beta_B > 0$. Across $N$ power
levels, the transmitter forms the $N \times 2$ power allocation coefficient matrix $\mathbf{P}$
with row $l$ equal to $[\sqrt{p_A(l)}, \sqrt{1 - p_A(l)}]$ where $0 < p_A(l) < 1/2$, applies
the diagonal phase-rotation matrix
$\bm{\Theta} = \mathrm{diag}(\exp(0), \exp(j\pi/N), \dots, \exp(j(N-1)\pi/N))$ to obtain
$\mathbf{G} = \bm{\Theta}\mathbf{P} = [\alpha_A(l), \alpha_B(l)]_{l=1}^N$, and transmits the
superimposed symbol $s_C = \alpha_A(l)s_A + \alpha_B(l)s_B$ drawn from normalized $M_A$-PAM
and $M_B$-PAM constellations $\mathcal{S}_A$ and $\mathcal{S}_B$ (`InformationTheory.pamPoint`,
with half-spacing `InformationTheory.pamSpacing`). Both users decode the active power level and
far-user symbol from the joint constellation $\mathcal{S}_B^R$ by minimum Euclidean distance, and
the near user subsequently performs successive interference cancellation (SIC) to decode $s_A$.

## Main declarations

* `Papers.arxiv_2107_12668.powerAllocMatrix`,
  `Papers.arxiv_2107_12668.phaseRotationAngle`,
  `Papers.arxiv_2107_12668.phaseRotationFactor`,
  `Papers.arxiv_2107_12668.phaseRotationMatrix`,
  `Papers.arxiv_2107_12668.rotatedPowerMatrix`:
  the power allocation matrix $\mathbf{P}$, phase rotation angles and factors, diagonal
  rotation matrix $\bm{\Theta}$, and rotated coefficient matrix
  $\mathbf{G} = \bm{\Theta}\mathbf{P}$.
* `Papers.arxiv_2107_12668.alphaA`, `Papers.arxiv_2107_12668.alphaB`:
  the rotated amplitude coefficients $\alpha_A(l) = \exp(j(l-1)\pi/N)\sqrt{p_A(l)}$ and
  $\alpha_B(l) = \exp(j(l-1)\pi/N)\sqrt{1 - p_A(l)}$ from the matrix product
  $\mathbf{G} = \bm{\Theta}\mathbf{P}$, together with their norm and unit-power identities
  `Papers.arxiv_2107_12668.norm_sq_alphaA_add_norm_sq_alphaB` and
  `Papers.arxiv_2107_12668.norm_alphaA_lt_norm_alphaB`.
* `Papers.arxiv_2107_12668.alphaALiteral`, `Papers.arxiv_2107_12668.alphaBLiteral`,
  `Papers.arxiv_2107_12668.norm_sq_alphaALiteral_add_norm_sq_alphaBLiteral_ne_one`,
  `Papers.arxiv_2107_12668.alphaALiteral_ne_rotatedPowerMatrix_zero`:
  formalization of the un-square-rooted inline expressions printed after Equation (2) and proof
  that they disagree with the matrix product $\bm{\Theta}\mathbf{P}$ and violate unit total
  power whenever $0 < p_A(l) < 1/2$.
* `Papers.arxiv_2107_12668.pamPoint_sub`, `Papers.arxiv_2107_12668.sum_pamPoint`,
  `Papers.arxiv_2107_12668.sum_pamPoint_sq`,
  `Papers.arxiv_2107_12668.pamOuterEndpointLiteral`,
  `Papers.arxiv_2107_12668.pamOuterEndpointLiteral_ne_outerEndpoint`,
  `Papers.arxiv_2107_12668.pamAvgSqLiteral_ne_one`:
  supplementary identities on the canonical normalized $M$-PAM carrier
  `InformationTheory.pamPoint` / `InformationTheory.pamSpacing`, plus disproofs of the literal
  $(2M - 1)d_M$ outer endpoint printed in Equations (4)–(5).
* `Papers.arxiv_2107_12668.superimposedSymbol`,
  `Papers.arxiv_2107_12668.superimposedConstellation`,
  `Papers.arxiv_2107_12668.avg_norm_sq_superimposedSymbol`,
  `Papers.arxiv_2107_12668.superimposedSymbol_two_two_injective`:
  the superimposed symbol $s_C = \alpha_A(l)s_A + \alpha_B(l)s_B$, the $M_A M_B N$-point
  constellation $\mathcal{S}_C$, its unit average energy, and unconditional injectivity for
  $(2, 2, N)$ whenever $0 < p_A(l) < 1/2$.
* `Papers.arxiv_2107_12668.receivedSignal`,
  `Papers.arxiv_2107_12668.rayleighChannelSqPDF`,
  `Papers.arxiv_2107_12668.complexGaussian1D_eq_withDensity`,
  `Papers.arxiv_2107_12668.map_re_im_complexGaussian1D_zero`,
  `Papers.arxiv_2107_12668.map_norm_sq_complexGaussian1D_zero`,
  `Papers.arxiv_2107_12668.map_norm_sq_complexGaussian1D_eq_expMeasure`:
  the AWGN received signal $y = h s_C + n$, the exponential PDF
  $p_{|h|^2}(x) = \beta^{-1}e^{-x/\beta}$ (`ProbabilityTheory.exponentialPDFReal`), and explicit
  Lebesgue density, real/imaginary decoupling, and exponential squared-modulus laws for the
  canonical proper complex Gaussian measure `InformationTheory.complexGaussian1D`.
* `Papers.arxiv_2107_12668.jointSymbolB`,
  `Papers.arxiv_2107_12668.jointSymbolB_injective`,
  `Papers.arxiv_2107_12668.mlJointDistSq`,
  `Papers.arxiv_2107_12668.mlJointDistSq_two_noiseless_lt_of_ne`,
  `Papers.arxiv_2107_12668.mlSicDistSqA`,
  `Papers.arxiv_2107_12668.mlSicDistSqA_noiseless`,
  `Papers.arxiv_2107_12668.mlSicDistSqA_noiseless_eq_zero_iff`:
  the joint far-user constellation $\mathcal{S}_B^R$, injectivity of $(l, k_B) \mapsto
  \mathcal{S}_B^R(l, k_B)$ for even $M_B \ge 2$, the maximum-likelihood (ML) and SIC
  squared-distance decoding objectives of Algorithm 1, and exact noiseless joint ML and SIC
  recovery.

## Source correspondence

* Section II-A, Equation (1) (`xypei_noma_sm_jsac.tex`, lines 202–212):
  `Papers.arxiv_2107_12668.powerAllocMatrix`.
* Section II-A, Equation (2) (`xypei_noma_sm_jsac.tex`, lines 212–223):
  `Papers.arxiv_2107_12668.phaseRotationAngle`,
  `Papers.arxiv_2107_12668.phaseRotationFactor`,
  `Papers.arxiv_2107_12668.phaseRotationMatrix`,
  `Papers.arxiv_2107_12668.rotatedPowerMatrix`,
  `Papers.arxiv_2107_12668.alphaA`, `Papers.arxiv_2107_12668.alphaB`,
  `Papers.arxiv_2107_12668.alphaA_eq`, `Papers.arxiv_2107_12668.alphaB_eq`,
  `Papers.arxiv_2107_12668.norm_sq_alphaA_add_norm_sq_alphaB`.
* Section II-A, Equations (3)–(6) (`xypei_noma_sm_jsac.tex`, lines 225–243):
  `InformationTheory.pamSpacing`, `InformationTheory.pamPoint`,
  `Papers.arxiv_2107_12668.pamPoint_ne_zero_of_even`,
  `Papers.arxiv_2107_12668.sum_pamPoint`, `Papers.arxiv_2107_12668.sum_pamPoint_sq`,
  `Papers.arxiv_2107_12668.superimposedSymbol`,
  `Papers.arxiv_2107_12668.superimposedConstellation`,
  `Papers.arxiv_2107_12668.avg_norm_sq_superimposedSymbol`,
  `Papers.arxiv_2107_12668.superimposedSymbol_two_two_injective`.
* Section II-A, Equations (7)–(8) and Section III-B, Equations (28) and (33)
  (`xypei_noma_sm_jsac.tex`, lines 194–196, 244–251, 395–397, 462–464):
  `Papers.arxiv_2107_12668.receivedSignal`,
  `Papers.arxiv_2107_12668.rayleighChannelSqPDF`,
  `Papers.arxiv_2107_12668.rayleighChannelSqPDF_eq_exponentialPDFReal`,
  `InformationTheory.complexGaussian1D`,
  `Papers.arxiv_2107_12668.complexGaussian1D_eq_withDensity`,
  `Papers.arxiv_2107_12668.map_re_im_complexGaussian1D_zero`,
  `Papers.arxiv_2107_12668.map_norm_sq_complexGaussian1D_zero`,
  `Papers.arxiv_2107_12668.map_norm_sq_complexGaussian1D_eq_expMeasure`.
* Section II-B, Algorithm 1 (`\label{Detection_algorithm}`, Equations (9)–(11)) and
  Equation (12) (`xypei_noma_sm_jsac.tex`, lines 264–305):
  `Papers.arxiv_2107_12668.jointSymbolB`,
  `Papers.arxiv_2107_12668.jointSymbolB_injective`,
  `Papers.arxiv_2107_12668.jointSymbolB_two_zero_zero`,
  `Papers.arxiv_2107_12668.jointSymbolB_two_zero_one`,
  `Papers.arxiv_2107_12668.jointSymbolB_two_one_zero`,
  `Papers.arxiv_2107_12668.jointSymbolB_two_one_one`,
  `Papers.arxiv_2107_12668.mlJointDistSq`,
  `Papers.arxiv_2107_12668.mlJointDistSq_two_noiseless_lt_of_ne`,
  `Papers.arxiv_2107_12668.mlJointDistSq_literal_ne_zero`,
  `Papers.arxiv_2107_12668.mlJointDistSq_literal_misclassifies`,
  `Papers.arxiv_2107_12668.mlSicDistSqA`,
  `Papers.arxiv_2107_12668.mlSicDistSqA_noiseless`,
  `Papers.arxiv_2107_12668.mlSicDistSqA_noiseless_eq_zero_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_12668

open MeasureTheory ProbabilityTheory Complex Matrix TauCeti InformationTheory
open scoped BigOperators ComplexOrder ENNReal

/-! ### Power Allocation Matrix, Phase Rotation, and Rotated Coefficients -/

/-- The $N \times 2$ transmit power allocation coefficient matrix $\mathbf{P}$, whose $l$-th row
is $[\sqrt{p_A(l)}, \sqrt{1 - p_A(l)}]$. -/
def powerAllocMatrix {N : ℕ} (pA : Fin N → ℝ) : Matrix (Fin N) (Fin 2) ℂ :=
  Matrix.of fun l j ↦
    if j = 0 then (Real.sqrt (pA l) : ℂ) else (Real.sqrt (1 - pA l) : ℂ)

/-- Entrywise formula for `powerAllocMatrix`. -/
theorem powerAllocMatrix_apply {N : ℕ} (pA : Fin N → ℝ) (l : Fin N) (j : Fin 2) :
    powerAllocMatrix pA l j =
      if j = 0 then (Real.sqrt (pA l) : ℂ) else (Real.sqrt (1 - pA l) : ℂ) :=
  (rfl)

@[simp, grind =]
theorem powerAllocMatrix_apply_zero {N : ℕ} (pA : Fin N → ℝ) (l : Fin N) :
    powerAllocMatrix pA l 0 = (Real.sqrt (pA l) : ℂ) :=
  (rfl)

@[simp, grind =]
theorem powerAllocMatrix_apply_one {N : ℕ} (pA : Fin N → ℝ) (l : Fin N) :
    powerAllocMatrix pA l 1 = (Real.sqrt (1 - pA l) : ℂ) :=
  (rfl)

/-- The phase rotation angle $\theta_l = l\pi / N$ (corresponding to $(l - 1)\pi / N$ in
$1$-indexed notation) assigned to power level $l \in \mathrm{Fin}\,N$. -/
def phaseRotationAngle (N : ℕ) (l : Fin N) : ℝ :=
  (l.val : ℝ) * Real.pi / (N : ℝ)

/-- Evaluation formula for `phaseRotationAngle`. -/
theorem phaseRotationAngle_apply (N : ℕ) (l : Fin N) :
    phaseRotationAngle N l = (l.val : ℝ) * Real.pi / (N : ℝ) :=
  (rfl)

@[simp]
theorem phaseRotationAngle_zero {N : ℕ} [NeZero N] :
    phaseRotationAngle N 0 = 0 := by
  simp [phaseRotationAngle]

@[simp]
theorem phaseRotationAngle_two_one :
    phaseRotationAngle 2 1 = Real.pi / 2 := by
  simp [phaseRotationAngle]

/-- The unit-modulus complex phase rotation factor $\exp(j l \pi / N)$ for power level
$l \in \mathrm{Fin}\,N$. -/
def phaseRotationFactor (N : ℕ) (l : Fin N) : ℂ :=
  Complex.exp (Complex.I * (phaseRotationAngle N l : ℂ))

/-- Unfolding formula for `phaseRotationFactor`. -/
theorem phaseRotationFactor_def (N : ℕ) (l : Fin N) :
    phaseRotationFactor N l = Complex.exp (Complex.I * (phaseRotationAngle N l : ℂ)) :=
  (rfl)

@[simp]
theorem phaseRotationFactor_zero {N : ℕ} [NeZero N] :
    phaseRotationFactor N 0 = 1 := by
  simp [phaseRotationFactor]

@[simp]
theorem phaseRotationFactor_two_one :
    phaseRotationFactor 2 1 = Complex.I := by
  rw [phaseRotationFactor_def, phaseRotationAngle_two_one, mul_comm]
  simp

/-- Every phase rotation factor $\exp(j l \pi / N)$ has unit complex norm. -/
@[simp]
theorem norm_phaseRotationFactor (N : ℕ) (l : Fin N) :
    ‖phaseRotationFactor N l‖ = 1 := by
  rw [phaseRotationFactor_def, mul_comm]
  exact Complex.norm_exp_ofReal_mul_I (phaseRotationAngle N l)

/-- The $N \times N$ diagonal phase rotation matrix
$\bm{\Theta} = \mathrm{diag}(1, \exp(j\pi/N), \dots, \exp(j(N-1)\pi/N))$. -/
def phaseRotationMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (phaseRotationFactor N)

/-- Unfolding formula for `phaseRotationMatrix`. -/
theorem phaseRotationMatrix_def (N : ℕ) :
    phaseRotationMatrix N = Matrix.diagonal (phaseRotationFactor N) :=
  (rfl)

/-- The rotated $N \times 2$ power allocation coefficient matrix
$\mathbf{G} = \bm{\Theta}\mathbf{P}$. -/
def rotatedPowerMatrix {N : ℕ} (pA : Fin N → ℝ) : Matrix (Fin N) (Fin 2) ℂ :=
  phaseRotationMatrix N * powerAllocMatrix pA

/-- Unfolding formula for `rotatedPowerMatrix`. -/
theorem rotatedPowerMatrix_def {N : ℕ} (pA : Fin N → ℝ) :
    rotatedPowerMatrix pA = phaseRotationMatrix N * powerAllocMatrix pA :=
  (rfl)

/-- Entrywise evaluation of `rotatedPowerMatrix` as the product of the $l$-th phase rotation
factor and the $(l, j)$ entry of `powerAllocMatrix`. -/
@[simp, grind =]
theorem rotatedPowerMatrix_apply {N : ℕ} (pA : Fin N → ℝ) (l : Fin N) (j : Fin 2) :
    rotatedPowerMatrix pA l j = phaseRotationFactor N l * powerAllocMatrix pA l j := by
  rw [rotatedPowerMatrix_def, phaseRotationMatrix_def, Matrix.diagonal_mul]

/-- The rotated complex amplitude coefficient $\alpha_A(l) = \mathbf{G}_{l, 0}$ for the near
user $U_A$ at power level $l$. -/
def alphaA {N : ℕ} (pA : Fin N → ℝ) (l : Fin N) : ℂ :=
  rotatedPowerMatrix pA l 0

/-- The rotated complex amplitude coefficient $\alpha_B(l) = \mathbf{G}_{l, 1}$ for the far
user $U_B$ at power level $l$. -/
def alphaB {N : ℕ} (pA : Fin N → ℝ) (l : Fin N) : ℂ :=
  rotatedPowerMatrix pA l 1

/-- Explicit formula $\alpha_A(l) = \exp(j l \pi / N)\sqrt{p_A(l)}$ derived from the matrix
product $\mathbf{G} = \bm{\Theta}\mathbf{P}$. -/
theorem alphaA_eq {N : ℕ} (pA : Fin N → ℝ) (l : Fin N) :
    alphaA pA l = phaseRotationFactor N l * (Real.sqrt (pA l) : ℂ) := by
  simp [alphaA]

/-- Explicit formula $\alpha_B(l) = \exp(j l \pi / N)\sqrt{1 - p_A(l)}$ derived from the matrix
product $\mathbf{G} = \bm{\Theta}\mathbf{P}$. -/
theorem alphaB_eq {N : ℕ} (pA : Fin N → ℝ) (l : Fin N) :
    alphaB pA l = phaseRotationFactor N l * (Real.sqrt (1 - pA l) : ℂ) := by
  simp [alphaB]

/-- The modulus of $\alpha_A(l)$ is $\sqrt{p_A(l)}$. -/
@[simp]
theorem norm_alphaA {N : ℕ} (pA : Fin N → ℝ) (l : Fin N) :
    ‖alphaA pA l‖ = Real.sqrt (pA l) := by
  rw [alphaA_eq, norm_mul, norm_phaseRotationFactor, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The modulus of $\alpha_B(l)$ is $\sqrt{1 - p_A(l)}$. -/
@[simp]
theorem norm_alphaB {N : ℕ} (pA : Fin N → ℝ) (l : Fin N) :
    ‖alphaB pA l‖ = Real.sqrt (1 - pA l) := by
  rw [alphaB_eq, norm_mul, norm_phaseRotationFactor, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- For $0 \le p_A(l)$, the squared modulus $|\alpha_A(l)|^2$ equals the near-user power
allocation $p_A(l)$. -/
theorem norm_sq_alphaA {N : ℕ} {pA : Fin N → ℝ} {l : Fin N} (h : 0 ≤ pA l) :
    ‖alphaA pA l‖ ^ 2 = pA l := by
  rw [norm_alphaA, Real.sq_sqrt h]

/-- For $p_A(l) \le 1$, the squared modulus $|\alpha_B(l)|^2$ equals the far-user power
allocation $1 - p_A(l)$. -/
theorem norm_sq_alphaB {N : ℕ} {pA : Fin N → ℝ} {l : Fin N} (h : pA l ≤ 1) :
    ‖alphaB pA l‖ ^ 2 = 1 - pA l := by
  rw [norm_alphaB, Real.sq_sqrt (sub_nonneg.mpr h)]

/-- For $0 \le p_A(l) \le 1$, the rotated amplitude coefficients satisfy conservation of total
transmit power $|\alpha_A(l)|^2 + |\alpha_B(l)|^2 = 1$. -/
theorem norm_sq_alphaA_add_norm_sq_alphaB {N : ℕ} {pA : Fin N → ℝ} {l : Fin N}
    (h0 : 0 ≤ pA l) (h1 : pA l ≤ 1) :
    ‖alphaA pA l‖ ^ 2 + ‖alphaB pA l‖ ^ 2 = 1 := by
  rw [norm_sq_alphaA h0, norm_sq_alphaB h1, add_sub_cancel]

/-- When $0 \le p_A(l) < 1/2$, the near-user amplitude modulus $|\alpha_A(l)|$ is strictly
smaller than the far-user amplitude modulus $|\alpha_B(l)|$. -/
theorem norm_alphaA_lt_norm_alphaB {N : ℕ} {pA : Fin N → ℝ} {l : Fin N}
    (h0 : 0 ≤ pA l) (hhalf : pA l < 1 / 2) :
    ‖alphaA pA l‖ < ‖alphaB pA l‖ := by
  rw [norm_alphaA, norm_alphaB]
  exact Real.sqrt_lt_sqrt h0 (by linarith)

/-- Un-square-rooted complex amplitude expression $\exp(j l \pi / N) p_A(l)$ without the square
root on the near-user power coefficient. -/
def alphaALiteral {N : ℕ} (pA : Fin N → ℝ) (l : Fin N) : ℂ :=
  phaseRotationFactor N l * (pA l : ℂ)

/-- Unfolding formula for `alphaALiteral`. -/
theorem alphaALiteral_def {N : ℕ} (pA : Fin N → ℝ) (l : Fin N) :
    alphaALiteral pA l = phaseRotationFactor N l * (pA l : ℂ) :=
  (rfl)

/-- Un-square-rooted complex amplitude expression $\exp(j l \pi / N)(1 - p_A(l))$ without the
square root on the far-user power coefficient. -/
def alphaBLiteral {N : ℕ} (pA : Fin N → ℝ) (l : Fin N) : ℂ :=
  phaseRotationFactor N l * ((1 - pA l : ℝ) : ℂ)

/-- Unfolding formula for `alphaBLiteral`. -/
theorem alphaBLiteral_def {N : ℕ} (pA : Fin N → ℝ) (l : Fin N) :
    alphaBLiteral pA l = phaseRotationFactor N l * ((1 - pA l : ℝ) : ℂ) :=
  (rfl)

/-- For any near-user power allocation $0 < p_A(l) < 1$, the un-square-rooted expression
`alphaALiteral` disagrees with the $(l, 0)$ entry of $\mathbf{G} = \bm{\Theta}\mathbf{P}$. -/
theorem alphaALiteral_ne_rotatedPowerMatrix_zero {N : ℕ} {pA : Fin N → ℝ} {l : Fin N}
    (h0 : 0 < pA l) (h1 : pA l < 1) :
    alphaALiteral pA l ≠ (phaseRotationMatrix N * powerAllocMatrix pA) l 0 := by
  intro heq
  have hnorm : ‖alphaALiteral pA l‖ = ‖alphaA pA l‖ := congrArg (‖·‖) heq
  rw [alphaALiteral_def, norm_mul, norm_phaseRotationFactor, one_mul, Complex.norm_real,
    Real.norm_of_nonneg h0.le, norm_alphaA] at hnorm
  have hsq : pA l ^ 2 = pA l := by
    calc
      pA l ^ 2 = Real.sqrt (pA l) ^ 2 := by rw [← hnorm]
      _ = pA l := Real.sq_sqrt h0.le
  nlinarith

/-- For any near-user power allocation $0 < p_A(l) < 1$, the un-square-rooted expressions
`alphaALiteral` and `alphaBLiteral` have sum of squared moduli strictly less than $1$, and in
particular not equal to $1$. -/
theorem norm_sq_alphaALiteral_add_norm_sq_alphaBLiteral_ne_one {N : ℕ} {pA : Fin N → ℝ}
    {l : Fin N} (h0 : 0 < pA l) (h1 : pA l < 1) :
    ‖alphaALiteral pA l‖ ^ 2 + ‖alphaBLiteral pA l‖ ^ 2 ≠ 1 := by
  have hA : ‖alphaALiteral pA l‖ = pA l := by
    rw [alphaALiteral_def, norm_mul, norm_phaseRotationFactor, one_mul, Complex.norm_real,
      Real.norm_of_nonneg h0.le]
  have hB : ‖alphaBLiteral pA l‖ = 1 - pA l := by
    rw [alphaBLiteral_def, norm_mul, norm_phaseRotationFactor, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr h1.le)]
  rw [hA, hB]
  intro heq
  nlinarith

/-! ### Normalized $M$-PAM Constellations and Superposition Coding -/

/-- The difference between two $M$-PAM constellation symbols is an even multiple of the
half-minimum distance: $\mathcal{S}_M(k_1) - \mathcal{S}_M(k_2) = 2(k_1 - k_2)d_M$. -/
theorem pamPoint_sub (M : ℕ) (k₁ k₂ : Fin M) :
    pamPoint M k₁ - pamPoint M k₂ = 2 * ((k₁.val : ℝ) - (k₂.val : ℝ)) * pamSpacing M := by
  simp only [pamPoint_def]
  ring

private lemma sum_range_two_mul_add_one_sq (n : ℕ) :
    ∑ k ∈ Finset.range n, (2 * (k : ℝ) + 1) ^ 2 = (n : ℝ) * (4 * (n : ℝ) ^ 2 - 1) / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The symmetric $M$-PAM constellation has zero sum: $\sum_{k=0}^{M-1} \mathcal{S}_M(k) = 0$. -/
theorem sum_pamPoint (M : ℕ) :
    ∑ k : Fin M, pamPoint M k = 0 := by
  have hrev : ∑ k : Fin M, pamPoint M k = -(∑ k : Fin M, pamPoint M k) := by
    calc
      ∑ k : Fin M, pamPoint M k
        = ∑ k : Fin M, pamPoint M (Fin.rev k) :=
          (Equiv.sum_comp Fin.revPerm (pamPoint M)).symm
      _ = ∑ k : Fin M, -pamPoint M k := by simp only [pamPoint_rev]
      _ = -(∑ k : Fin M, pamPoint M k) := Finset.sum_neg_distrib (f := pamPoint M)
  linarith

/-- For $M \ge 2$, the sum of squares of the $M$-PAM constellation symbols equals $M$. -/
theorem sum_pamPoint_sq {M : ℕ} (hM : 2 ≤ M) :
    ∑ k : Fin M, pamPoint M k ^ 2 = (M : ℝ) := by
  have havg := avg_pamPoint_sq_eq_one hM
  have hM0 : (M : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
    linarith
  exact (div_eq_one_iff_eq hM0).mp havg

/-- The outer positive endpoint $(M - 1) d_M$ of a unit-energy $M$-PAM constellation. -/
def pamOuterEndpoint (M : ℕ) : ℝ :=
  ((M : ℝ) - 1) * pamSpacing M

/-- Unfolding formula for `pamOuterEndpoint`. -/
theorem pamOuterEndpoint_def (M : ℕ) :
    pamOuterEndpoint M = ((M : ℝ) - 1) * pamSpacing M := (rfl)

/-- The outer endpoint expression $(2M - 1) d_M$ corresponding to a $2M$-point odd-multiple PAM
grid with step $2 d_M$. -/
def pamOuterEndpointLiteral (M : ℕ) : ℝ :=
  (2 * (M : ℝ) - 1) * pamSpacing M

/-- Unfolding formula for `pamOuterEndpointLiteral`. -/
theorem pamOuterEndpointLiteral_def (M : ℕ) :
    pamOuterEndpointLiteral M = (2 * (M : ℝ) - 1) * pamSpacing M := (rfl)

/-- For $2$-PAM ($M = 2$), `pamOuterEndpointLiteral 2` evaluates to $3$ rather than $1$. -/
@[simp]
theorem pamOuterEndpointLiteral_two :
    pamOuterEndpointLiteral 2 = 3 := by
  rw [pamOuterEndpointLiteral_def, pamSpacing_two]
  norm_num

/-- For every $M \ge 2$, the outer endpoint $(2M - 1)d_M$ strictly disagrees with the unit-energy
$M$-PAM outer endpoint $(M - 1)d_M$. -/
theorem pamOuterEndpointLiteral_ne_outerEndpoint {M : ℕ} (hM : 2 ≤ M) :
    pamOuterEndpointLiteral M ≠ pamOuterEndpoint M := by
  rw [pamOuterEndpointLiteral_def, pamOuterEndpoint_def]
  have hd : pamSpacing M ≠ 0 := (pamSpacing_pos hM).ne'
  have hM0 : (M : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
    linarith
  intro heq
  apply hM0
  have hdiff : ((2 * (M : ℝ) - 1) - ((M : ℝ) - 1)) * pamSpacing M = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h | h
  · linarith
  · exact False.elim (hd h)

/-- Closed-form average squared energy of the $2M$-point symmetric set
$\{\pm(2k + 1)d_M\}_{k=0}^{M-1}$: $(4M^2 - 1) / (M^2 - 1)$. -/
theorem pamAvgSqLiteral_eq {M : ℕ} (hM : 2 ≤ M) :
    ((2 * (M : ℝ))⁻¹ *
      ∑ k : Fin M,
        (((2 * (k.val : ℝ) + 1) * pamSpacing M) ^ 2 +
          (-((2 * (k.val : ℝ) + 1) * pamSpacing M)) ^ 2)) =
      (4 * (M : ℝ) ^ 2 - 1) / ((M : ℝ) ^ 2 - 1) := by
  have hM' : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
  have hM0 : (M : ℝ) ≠ 0 := by linarith
  have hden : (M : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hfac :
      ∑ k : Fin M,
          (((2 * (k.val : ℝ) + 1) * pamSpacing M) ^ 2 +
            (-((2 * (k.val : ℝ) + 1) * pamSpacing M)) ^ 2) =
        2 * pamSpacing M ^ 2 * ∑ k : Fin M, (2 * (k.val : ℝ) + 1) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hfac, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (2 * (k : ℝ) + 1) ^ 2) M,
    sum_range_two_mul_add_one_sq, sq_pamSpacing hM]
  field_simp [hM0, hden]

/-- For every $M \ge 2$, the $2M$-point symmetric set $\{\pm(2k + 1)d_M\}_{k=0}^{M-1}$ up to
$\pm(2M - 1)d_M$ does not have unit average energy. -/
theorem pamAvgSqLiteral_ne_one {M : ℕ} (hM : 2 ≤ M) :
    ((2 * (M : ℝ))⁻¹ *
      ∑ k : Fin M,
        (((2 * (k.val : ℝ) + 1) * pamSpacing M) ^ 2 +
          (-((2 * (k.val : ℝ) + 1) * pamSpacing M)) ^ 2)) ≠ 1 := by
  rw [pamAvgSqLiteral_eq hM]
  have hM' : (2 : ℝ) ≤ (M : ℝ) := Nat.ofNat_le_cast.mpr hM
  have hden : (M : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [ne_eq, div_eq_one_iff_eq hden]
  nlinarith

/-- The superposition coded symbol
$s_C = \alpha_A(l)\mathcal{S}_A(k_A) + \alpha_B(l)\mathcal{S}_B(k_B)$ transmitted when near-user
symbol index $k_A$, far-user symbol index $k_B$, and power level $l$ are selected. -/
def superimposedSymbol {N M_A M_B : ℕ} (pA : Fin N → ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) : ℂ :=
  alphaA pA l * (pamPoint M_A kA : ℂ) + alphaB pA l * (pamPoint M_B kB : ℂ)

/-- Unfolding formula for `superimposedSymbol`. -/
theorem superimposedSymbol_def {N M_A M_B : ℕ} (pA : Fin N → ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :
    superimposedSymbol pA kA kB l =
      alphaA pA l * (pamPoint M_A kA : ℂ) + alphaB pA l * (pamPoint M_B kB : ℂ) :=
  (rfl)

/-- The irregular $M_A M_B N$-ary superimposed constellation $\mathcal{S}_C$ consisting of all
superposition coded symbols across $k_A \in \mathrm{Fin}\,M_A$, $k_B \in \mathrm{Fin}\,M_B$, and
$l \in \mathrm{Fin}\,N$. -/
def superimposedConstellation {N M_A M_B : ℕ} (pA : Fin N → ℝ) : Finset ℂ :=
  Finset.univ.image
    (fun x : Fin M_A × Fin M_B × Fin N ↦ superimposedSymbol pA x.1 x.2.1 x.2.2)

/-- Membership characterization for `superimposedConstellation`. -/
@[simp]
theorem mem_superimposedConstellation {N M_A M_B : ℕ} (pA : Fin N → ℝ) (z : ℂ) :
    z ∈ superimposedConstellation (M_A := M_A) (M_B := M_B) pA ↔
      ∃ (kA : Fin M_A) (kB : Fin M_B) (l : Fin N), superimposedSymbol pA kA kB l = z := by
  simp only [superimposedConstellation, Finset.mem_image, Finset.mem_univ, true_and,
    Prod.exists]

/-- Because $\alpha_A(l)$ and $\alpha_B(l)$ share the phase factor $\exp(j l \pi / N)$ and
$\mathcal{S}_A(k_A), \mathcal{S}_B(k_B)$ are real, the squared modulus of the superimposed symbol
equals $(\sqrt{p_A(l)}\mathcal{S}_A(k_A) + \sqrt{1 - p_A(l)}\mathcal{S}_B(k_B))^2$. -/
theorem norm_sq_superimposedSymbol {N M_A M_B : ℕ} (pA : Fin N → ℝ)
    (kA : Fin M_A) (kB : Fin M_B) (l : Fin N) :
    ‖superimposedSymbol pA kA kB l‖ ^ 2 =
      (Real.sqrt (pA l) * pamPoint M_A kA + Real.sqrt (1 - pA l) * pamPoint M_B kB) ^ 2 := by
  have hfac :
      superimposedSymbol pA kA kB l =
        phaseRotationFactor N l *
          ((Real.sqrt (pA l) * pamPoint M_A kA +
            Real.sqrt (1 - pA l) * pamPoint M_B kB : ℝ) : ℂ) := by
    rw [superimposedSymbol_def, alphaA_eq, alphaB_eq]
    push_cast
    ring
  rw [hfac, norm_mul, norm_phaseRotationFactor, one_mul, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

/-- Under uniform selection of $(k_A, k_B, l) \in \mathrm{Fin}\,M_A \times \mathrm{Fin}\,M_B
\times \mathrm{Fin}\,N$ with $0 \le p_A(l) \le 1$, the superimposed constellation has unit
average symbol energy. -/
theorem avg_norm_sq_superimposedSymbol {N M_A M_B : ℕ} {pA : Fin N → ℝ}
    (hN : 0 < N) (hMA : 2 ≤ M_A) (hMB : 2 ≤ M_B)
    (hp0 : ∀ l, 0 ≤ pA l) (hp1 : ∀ l, pA l ≤ 1) :
    ((M_A * M_B * N : ℝ)⁻¹ *
      ∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N, ‖superimposedSymbol pA kA kB l‖ ^ 2) = 1 := by
  have hlevel (l : Fin N) :
      ∑ kA : Fin M_A, ∑ kB : Fin M_B, ‖superimposedSymbol pA kA kB l‖ ^ 2 =
        (M_A : ℝ) * (M_B : ℝ) := by
    have hinner (kA : Fin M_A) :
        ∑ kB : Fin M_B, ‖superimposedSymbol pA kA kB l‖ ^ 2 =
          (M_B : ℝ) * (pA l * pamPoint M_A kA ^ 2) + (M_B : ℝ) * (1 - pA l) := by
      have hexp (kB : Fin M_B) :
          ‖superimposedSymbol pA kA kB l‖ ^ 2 =
            (pA l * pamPoint M_A kA ^ 2 +
              2 * Real.sqrt (pA l) * Real.sqrt (1 - pA l) * pamPoint M_A kA *
                pamPoint M_B kB) +
              (1 - pA l) * pamPoint M_B kB ^ 2 := by
        rw [norm_sq_superimposedSymbol]
        have hsqA : Real.sqrt (pA l) ^ 2 = pA l := Real.sq_sqrt (hp0 l)
        have hsqB : Real.sqrt (1 - pA l) ^ 2 = 1 - pA l :=
          Real.sq_sqrt (sub_nonneg.mpr (hp1 l))
        linear_combination
          (pamPoint M_A kA ^ 2) * hsqA + (pamPoint M_B kB ^ 2) * hsqB
      simp only [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_pamPoint, mul_zero,
        add_zero, sum_pamPoint_sq hMB, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    simp only [hinner, Finset.sum_add_distrib, ← Finset.mul_sum, sum_pamPoint_sq hMA,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsum :
      (∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N, ‖superimposedSymbol pA kA kB l‖ ^ 2) =
        (M_A : ℝ) * (M_B : ℝ) * (N : ℝ) := by
    calc
      (∑ kA : Fin M_A, ∑ kB : Fin M_B, ∑ l : Fin N, ‖superimposedSymbol pA kA kB l‖ ^ 2)
        = ∑ kA : Fin M_A, ∑ l : Fin N, ∑ kB : Fin M_B, ‖superimposedSymbol pA kA kB l‖ ^ 2 := by
          congr 1
          ext kA
          exact Finset.sum_comm
      _ = ∑ l : Fin N, ∑ kA : Fin M_A, ∑ kB : Fin M_B, ‖superimposedSymbol pA kA kB l‖ ^ 2 :=
          Finset.sum_comm
      _ = ∑ _l : Fin N, (M_A : ℝ) * (M_B : ℝ) := by
          simp only [hlevel]
      _ = (M_A : ℝ) * (M_B : ℝ) * (N : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  rw [hsum]
  have hMA0 : (M_A : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (M_A : ℝ) := Nat.ofNat_le_cast.mpr hMA
    linarith
  have hMB0 : (M_B : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (M_B : ℝ) := Nat.ofNat_le_cast.mpr hMB
    linarith
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  exact inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero hMA0 hMB0) hN0)

/-- For $2$-PAM modulation at both users ($M_A = M_B = 2$) and any number $N$ of power levels
satisfying the standing constraint $0 < p_A(l) < 1/2$, the superimposed constellation map
$(k_A, k_B, l) \mapsto s_C(k_A, k_B, l)$ is unconditionally injective. -/
theorem superimposedSymbol_two_two_injective {N : ℕ} {pA : Fin N → ℝ}
    (hp0 : ∀ l, 0 < pA l) (hp_half : ∀ l, pA l < 1 / 2) :
    Function.Injective
      (fun x : Fin 2 × Fin 2 × Fin N ↦ superimposedSymbol pA x.1 x.2.1 x.2.2) := by
  rintro ⟨kA₁, kB₁, l₁⟩ ⟨kA₂, kB₂, l₂⟩ heq
  dsimp only at heq
  let r : Fin 2 → Fin 2 → Fin N → ℝ := fun kA kB l ↦
    Real.sqrt (pA l) * pamPoint 2 kA + Real.sqrt (1 - pA l) * pamPoint 2 kB
  have hfac (kA kB : Fin 2) (l : Fin N) :
      superimposedSymbol pA kA kB l = phaseRotationFactor N l * ((r kA kB l : ℝ) : ℂ) := by
    rw [superimposedSymbol_def, alphaA_eq, alphaB_eq]
    dsimp [r]
    push_cast
    ring
  have hr_ne_zero (kA kB : Fin 2) (l : Fin N) : r kA kB l ≠ 0 := by
    have hlt : Real.sqrt (pA l) < Real.sqrt (1 - pA l) :=
      Real.sqrt_lt_sqrt (hp0 l).le (by linarith [hp_half l])
    have hpos : 0 < Real.sqrt (pA l) := Real.sqrt_pos.mpr (hp0 l)
    fin_cases kA <;> fin_cases kB <;>
      simp only [r, Fin.zero_eta, Fin.mk_one, Fin.isValue, pamPoint_two_zero, pamPoint_two_one] <;>
      linarith
  by_cases hl : l₁ = l₂
  · subst hl
    have hphi : phaseRotationFactor N l₁ ≠ 0 := by
      intro h0
      have := norm_phaseRotationFactor N l₁
      rw [h0, norm_zero] at this
      norm_num at this
    rw [hfac, hfac, mul_right_inj' hphi, Complex.ofReal_inj] at heq
    have hpos : 0 < Real.sqrt (pA l₁) := Real.sqrt_pos.mpr (hp0 l₁)
    have hlt : Real.sqrt (pA l₁) < Real.sqrt (1 - pA l₁) :=
      Real.sqrt_lt_sqrt (hp0 l₁).le (by linarith [hp_half l₁])
    fin_cases kA₁ <;> fin_cases kB₁ <;> fin_cases kA₂ <;> fin_cases kB₂ <;>
      first
      | rfl
      | (simp only [r, Fin.zero_eta, Fin.mk_one, Fin.isValue, pamPoint_two_zero,
            pamPoint_two_one] at heq
         linarith)
  · exfalso
    have hN2 : 2 ≤ N := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hl) with h | h <;> omega
    have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
    have hd_im : ∀ {a b : Fin N}, a.val < b.val →
        Real.sin (phaseRotationAngle N b - phaseRotationAngle N a) ≠ 0 := by
      intro a b hab
      have hangle : phaseRotationAngle N b - phaseRotationAngle N a =
          ((b.val - a.val : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
        simp only [phaseRotationAngle_apply, Nat.cast_sub hab.le]
        ring
      rw [hangle]
      have hd_pos : (0 : ℝ) < ((b.val - a.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd_lt : ((b.val - a.val : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
      have hpi := Real.pi_pos
      exact (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        ((div_lt_iff₀ hN0).mpr (by nlinarith))).ne'
    have hsin_ne : Real.sin (phaseRotationAngle N l₁ - phaseRotationAngle N l₂) ≠ 0 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hl) with hlt | hgt
      · rw [show phaseRotationAngle N l₁ - phaseRotationAngle N l₂ =
            -(phaseRotationAngle N l₂ - phaseRotationAngle N l₁) by ring, Real.sin_neg]
        exact neg_ne_zero.mpr (hd_im hlt)
      · exact hd_im hgt
    have hexp :
        ((r kA₁ kB₁ l₁ : ℝ) : ℂ) * Complex.exp (Complex.I * ((phaseRotationAngle N l₁ -
            phaseRotationAngle N l₂ : ℝ) : ℂ)) = (r kA₂ kB₂ l₂ : ℂ) := by
      have hmul := congrArg (· * Complex.exp (-Complex.I * (phaseRotationAngle N l₂ : ℂ))) heq
      rw [hfac, hfac, phaseRotationFactor_def, phaseRotationFactor_def] at hmul
      have h1 :
          Complex.exp (Complex.I * (phaseRotationAngle N l₁ : ℂ)) * ((r kA₁ kB₁ l₁ : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (phaseRotationAngle N l₂ : ℂ)) =
            ((r kA₁ kB₁ l₁ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (phaseRotationAngle N l₁ : ℂ)) *
                Complex.exp (-Complex.I * (phaseRotationAngle N l₂ : ℂ))) := by ring
      have h2 :
          Complex.exp (Complex.I * (phaseRotationAngle N l₂ : ℂ)) * ((r kA₂ kB₂ l₂ : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (phaseRotationAngle N l₂ : ℂ)) =
            ((r kA₂ kB₂ l₂ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (phaseRotationAngle N l₂ : ℂ)) *
                Complex.exp (-Complex.I * (phaseRotationAngle N l₂ : ℂ))) := by ring
      rw [h1, h2, ← Complex.exp_add, ← Complex.exp_add] at hmul
      simpa [sub_eq_add_neg, mul_add] using hmul
    have him := congrArg Complex.im hexp
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      mul_comm Complex.I, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] at him
    exact mul_ne_zero (hr_ne_zero kA₁ kB₁ l₁) hsin_ne him

/-! ### Received Signals and Complex Gaussian Channel / Fading Laws -/

/-- The complex baseband signal $y = h s_C + n$ received over flat-fading channel coefficient $h$
with transmitted symbol $s_C$ and additive noise $n$. -/
def receivedSignal (h sC n : ℂ) : ℂ :=
  h * sC + n

@[simp, grind =]
theorem receivedSignal_apply (h sC n : ℂ) :
    receivedSignal h sC n = h * sC + n :=
  (rfl)

/-- The probability density function
$p_{|h|^2}(x) = \beta^{-1}\exp(-x / \beta)\mathbf{1}_{[0, \infty)}(x)$
of the squared channel magnitude $|h|^2$ when $h \sim \mathcal{N}_c(0, \beta)$, defined directly
as Mathlib's canonical exponential density `ProbabilityTheory.exponentialPDFReal β⁻¹ x`. -/
def rayleighChannelSqPDF (β x : ℝ) : ℝ :=
  ProbabilityTheory.exponentialPDFReal β⁻¹ x

/-- Unfolding formula for `rayleighChannelSqPDF`. -/
theorem rayleighChannelSqPDF_eq_exponentialPDFReal (β x : ℝ) :
    rayleighChannelSqPDF β x = ProbabilityTheory.exponentialPDFReal β⁻¹ x :=
  (rfl)

/-- Evaluation of `rayleighChannelSqPDF` on $[0, \infty)$. -/
@[simp]
theorem rayleighChannelSqPDF_of_nonneg {β x : ℝ} (hx : 0 ≤ x) :
    rayleighChannelSqPDF β x = β⁻¹ * Real.exp (-x / β) := by
  simp only [rayleighChannelSqPDF_eq_exponentialPDFReal, ProbabilityTheory.exponentialPDFReal,
    ProbabilityTheory.gammaPDFReal, ite_eq_left_iff.mpr fun h ↦ absurd hx h, Real.rpow_one,
    Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
  congr 2
  ring

/-- Evaluation of `rayleighChannelSqPDF` on $(-\infty, 0)$. -/
@[simp]
theorem rayleighChannelSqPDF_of_neg {β x : ℝ} (hx : x < 0) :
    rayleighChannelSqPDF β x = 0 := by
  simp only [rayleighChannelSqPDF_eq_exponentialPDFReal, ProbabilityTheory.exponentialPDFReal,
    ProbabilityTheory.gammaPDFReal, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

/-- The extended squared-channel-gain PDF coincides with Mathlib's canonical exponential density
`exponentialPDF (β⁻¹) x` of rate $\beta^{-1}$. -/
theorem ofReal_rayleighChannelSqPDF_eq_exponentialPDF (β x : ℝ) :
    ENNReal.ofReal (rayleighChannelSqPDF β x) = ProbabilityTheory.exponentialPDF β⁻¹ x :=
  (rfl)

/-- For $\beta > 0$, the squared-channel-gain PDF $p_{|h|^2}(x)$ is nonnegative everywhere. -/
theorem rayleighChannelSqPDF_nonneg {β : ℝ} (hβ : 0 < β) (x : ℝ) :
    0 ≤ rayleighChannelSqPDF β x :=
  ProbabilityTheory.exponentialPDFReal_nonneg (inv_pos.mpr hβ) x

private lemma eq_diagonal_unit_complex (β : ℝ) :
    (Matrix.of fun _ _ : Unit ↦ (β : ℂ)) = Matrix.diagonal (fun _ : Unit ↦ (β : ℂ)) := by
  ext i j
  cases i
  cases j
  rfl

private lemma posSemidef_unit_complex_of_nonneg {β : ℝ} (hβ : 0 ≤ β) :
    (Matrix.of fun _ _ : Unit ↦ (β : ℂ)).PosSemidef := by
  rw [eq_diagonal_unit_complex]
  exact Matrix.PosSemidef.diagonal (fun _ ↦ by simpa using hβ)

private lemma posDef_unit_complex_of_pos {β : ℝ} (hβ : 0 < β) :
    (Matrix.of fun _ _ : Unit ↦ (β : ℂ)).PosDef := by
  rw [eq_diagonal_unit_complex]
  exact Matrix.PosDef.diagonal (fun _ ↦ by simpa using hβ)

/-- For $\beta > 0$, the `Unit`-indexed proper complex Gaussian density
`properComplexGaussianPDFReal` evaluates to $(\pi\beta)^{-1}\exp(-|z() - \mu|^2 / \beta)$. -/
theorem properComplexGaussianPDFReal_unit {β : ℝ} (hβ : 0 < β) (μ : ℂ) (z : Unit → ℂ) :
    TauCeti.Probability.properComplexGaussianPDFReal
        (fun _ : Unit ↦ μ) (Matrix.of fun _ _ : Unit ↦ (β : ℂ)) z =
      (Real.pi * β)⁻¹ * Real.exp (-‖z () - μ‖ ^ 2 / β) := by
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef _ _
    (posDef_unit_complex_of_pos hβ)]
  have hinv : (Matrix.of fun _ _ : Unit ↦ (β : ℂ))⁻¹ =
      Matrix.diagonal (fun _ : Unit ↦ (β : ℂ)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [eq_diagonal_unit_complex, Matrix.diagonal_mul_diagonal]
    ext i j
    cases i
    cases j
    have hβ0 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
    simp [mul_inv_cancel₀ hβ0]
  have hdet : (Matrix.of fun _ _ : Unit ↦ (β : ℂ)).det.re = β := by
    rw [eq_diagonal_unit_complex, Matrix.det_diagonal]
    simp
  have hquad : (star (z - fun _ : Unit ↦ μ) ⬝ᵥ
      (Matrix.of fun _ _ : Unit ↦ (β : ℂ))⁻¹ *ᵥ (z - fun _ : Unit ↦ μ)).re =
      ‖z () - μ‖ ^ 2 / β := by
    rw [hinv]
    simp only [Matrix.mulVec_diagonal, dotProduct, Finset.univ_unique, PUnit.default_eq_unit,
      Finset.sum_singleton, Pi.star_apply, Pi.sub_apply, Complex.star_def]
    have hmul : (starRingEnd ℂ) (z () - μ) * ((β : ℂ)⁻¹ * (z () - μ)) =
        ((‖z () - μ‖ ^ 2 / β : ℝ) : ℂ) := by
      rw [← mul_assoc, mul_comm ((starRingEnd ℂ) (z () - μ)) (β : ℂ)⁻¹, mul_assoc,
        Complex.conj_mul', ← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
      congr 1
      ring
    rw [hmul, Complex.ofReal_re]
  rw [hdet, hquad, Fintype.card_unit, pow_one, div_eq_inv_mul, neg_div]

/-- For $\beta > 0$, the canonical 1D proper complex Gaussian law `complexGaussian1D μ β` has
Lebesgue density $(\pi\beta)^{-1}\exp(-|z - \mu|^2 / \beta)$ on $\mathbb{C}$. -/
theorem complexGaussian1D_eq_withDensity (μ : ℂ) {β : ℝ} (hβ : 0 < β) :
    complexGaussian1D μ β =
      (volume : Measure ℂ).withDensity
        (fun z : ℂ ↦ ENNReal.ofReal ((Real.pi * β)⁻¹ * Real.exp (-‖z - μ‖ ^ 2 / β))) := by
  let e : (Unit → ℂ) ≃ᵐ ℂ := (Homeomorph.funUnique Unit ℂ).toMeasurableEquiv
  have he_mp : MeasurePreserving e (volume : Measure (Unit → ℂ)) (volume : Measure ℂ) :=
    volume_preserving_funUnique Unit ℂ
  have he_coe : (fun z : Unit → ℂ ↦ z ()) = ⇑e := rfl
  rw [complexGaussian1D_def,
    TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity _
      (posDef_unit_complex_of_pos hβ),
    he_coe, MeasurableEquiv.map_withDensity e volume, he_mp.map_eq]
  apply withDensity_congr_ae
  refine Filter.Eventually.of_forall fun z ↦ ?_
  have hz : (e.symm z) () = z := rfl
  simp only [TauCeti.Probability.properComplexGaussianPDF_eq_ofReal,
    properComplexGaussianPDFReal_unit hβ μ (e.symm z), hz]

/-- For $\beta \ge 0$, the real and imaginary parts of a centered complex Gaussian random variable
$z \sim \mathcal{N}_c(0, \beta)$ are independent real Gaussians $\mathcal{N}(0, \beta / 2)$. -/
theorem map_re_im_complexGaussian1D_zero {β : ℝ} (hβ : 0 ≤ β) :
    (complexGaussian1D 0 β).map (fun z : ℂ ↦ (z.re, z.im)) =
      (gaussianReal 0 (β / 2).toNNReal).prod (gaussianReal 0 (β / 2).toNNReal) := by
  rw [complexGaussian1D_def, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def] using
    TauCeti.Probability.map_re_im_sub_eval_properComplexGaussianMeasure
      (fun _ : Unit ↦ (0 : ℂ)) (posSemidef_unit_complex_of_nonneg hβ) ()

/-- For $\beta \ge 0$, the squared modulus $|z|^2$ of a centered complex Gaussian random variable
$z \sim \mathcal{N}_c(0, \beta)$ follows the scaled exponential law
`(expMeasure 1).map (β * ·)`. -/
theorem map_norm_sq_complexGaussian1D_zero {β : ℝ} (hβ : 0 ≤ β) :
    (complexGaussian1D 0 β).map (fun z : ℂ ↦ ‖z‖ ^ 2) =
      (ProbabilityTheory.expMeasure 1).map (fun x ↦ β * x) := by
  rw [complexGaussian1D_def, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def] using
    TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
      (fun _ : Unit ↦ (0 : ℂ)) (posSemidef_unit_complex_of_nonneg hβ) ()

/-- For $\beta > 0$, the squared modulus $|z|^2$ of $z \sim \mathcal{N}_c(0, \beta)$ has law
`expMeasure (β⁻¹)`, whose Lebesgue density on $\mathbb{R}$ is `rayleighChannelSqPDF β`. -/
theorem map_norm_sq_complexGaussian1D_eq_expMeasure {β : ℝ} (hβ : 0 < β) :
    (complexGaussian1D 0 β).map (fun z : ℂ ↦ ‖z‖ ^ 2) =
      ProbabilityTheory.expMeasure β⁻¹ := by
  rw [map_norm_sq_complexGaussian1D_zero hβ.le,
    TauCeti.Probability.expMeasure_map_const_mul hβ, one_div]

/-! ### Joint Constellation $\mathcal{S}_B^R$ and ML / SIC Decoding Objectives -/

/-- A point $\mathcal{S}_B^R(l, k_B) = \alpha_B(l)\mathcal{S}_B(k_B)$ of the joint constellation
$\mathcal{S}_B^R$ combining power level $l \in \mathrm{Fin}\,N$ and far-user symbol
$k_B \in \mathrm{Fin}\,M_B$. -/
def jointSymbolB {N M_B : ℕ} (pA : Fin N → ℝ) (l : Fin N) (kB : Fin M_B) : ℂ :=
  alphaB pA l * (pamPoint M_B kB : ℂ)

/-- Unfolding formula for `jointSymbolB`. -/
theorem jointSymbolB_def {N M_B : ℕ} (pA : Fin N → ℝ) (l : Fin N) (kB : Fin M_B) :
    jointSymbolB pA l kB = alphaB pA l * (pamPoint M_B kB : ℂ) :=
  (rfl)

/-- For $N = 2$ and $2$-PAM $s_B$, the point $(l = 0, k_B = 0)$ of $\mathcal{S}_B^R$ is
$-\sqrt{1 - p_A(0)}$. -/
@[simp]
theorem jointSymbolB_two_zero_zero (pA : Fin 2 → ℝ) :
    jointSymbolB pA 0 (0 : Fin 2) = -(Real.sqrt (1 - pA 0) : ℂ) := by
  simp [jointSymbolB, alphaB_eq, pamPoint_two_zero]

/-- For $N = 2$ and $2$-PAM $s_B$, the point $(l = 0, k_B = 1)$ of $\mathcal{S}_B^R$ is
$\sqrt{1 - p_A(0)}$. -/
@[simp]
theorem jointSymbolB_two_zero_one (pA : Fin 2 → ℝ) :
    jointSymbolB pA 0 (1 : Fin 2) = (Real.sqrt (1 - pA 0) : ℂ) := by
  simp [jointSymbolB, alphaB_eq, pamPoint_two_one]

/-- For $N = 2$ and $2$-PAM $s_B$, the point $(l = 1, k_B = 0)$ of $\mathcal{S}_B^R$ is
$-j\sqrt{1 - p_A(1)}$. -/
@[simp]
theorem jointSymbolB_two_one_zero (pA : Fin 2 → ℝ) :
    jointSymbolB pA 1 (0 : Fin 2) = -Complex.I * (Real.sqrt (1 - pA 1) : ℂ) := by
  simp [jointSymbolB, alphaB_eq, pamPoint_two_zero]

/-- For $N = 2$ and $2$-PAM $s_B$, the point $(l = 1, k_B = 1)$ of $\mathcal{S}_B^R$ is
$j\sqrt{1 - p_A(1)}$. -/
@[simp]
theorem jointSymbolB_two_one_one (pA : Fin 2 → ℝ) :
    jointSymbolB pA 1 (1 : Fin 2) = Complex.I * (Real.sqrt (1 - pA 1) : ℂ) := by
  simp [jointSymbolB, alphaB_eq, pamPoint_two_one]

/-- The maximum-likelihood squared Euclidean distance objective
$|y - h \mathcal{S}_B^R(l, k_B)|^2$ minimized over $(l, k_B) \in \mathrm{Fin}\,N \times
\mathrm{Fin}\,M_B$ to jointly detect the active power level and far-user symbol. -/
def mlJointDistSq {N M_B : ℕ} (pA : Fin N → ℝ) (y h : ℂ) (l : Fin N) (kB : Fin M_B) : ℝ :=
  ‖y - h * jointSymbolB pA l kB‖ ^ 2

/-- Unfolding formula for `mlJointDistSq`. -/
theorem mlJointDistSq_def {N M_B : ℕ} (pA : Fin N → ℝ) (y h : ℂ)
    (l : Fin N) (kB : Fin M_B) :
    mlJointDistSq pA y h l kB = ‖y - h * jointSymbolB pA l kB‖ ^ 2 :=
  (rfl)

/-- When $h_A \ne h_B$, $p_A(l) < 1$, and $\mathcal{S}_B(k_B) \ne 0$, evaluating the ML
squared-distance objective $|y_B - h_A \mathcal{S}_B^R(l, k_B)|^2$ with mismatched channel
coefficient $h_A$ at the noiseless single-user signal $y_B = h_B \mathcal{S}_B^R(l, k_B)$ fails
to vanish at the transmitted pair $(l, k_B)$. -/
theorem mlJointDistSq_literal_ne_zero {N M_B : ℕ} {pA : Fin N → ℝ} {hA hB : ℂ}
    {l : Fin N} {kB : Fin M_B} (hh : hA ≠ hB) (hp : pA l < 1) (hkB : pamPoint M_B kB ≠ 0) :
    mlJointDistSq pA (hB * jointSymbolB pA l kB) hA l kB ≠ 0 := by
  rw [mlJointDistSq_def, ne_eq, sq_eq_zero_iff, norm_eq_zero]
  have hsub : hB * jointSymbolB pA l kB - hA * jointSymbolB pA l kB =
      (hB - hA) * jointSymbolB pA l kB := by ring
  rw [hsub, mul_eq_zero, not_or]
  refine ⟨sub_ne_zero.mpr hh.symm, ?_⟩
  rw [jointSymbolB_def, alphaB_eq]
  have hphi : phaseRotationFactor N l ≠ 0 := by
    intro h0
    have := norm_phaseRotationFactor N l
    rw [h0, norm_zero] at this
    norm_num at this
  have hrt : (Real.sqrt (1 - pA l) : ℂ) ≠ 0 := by
    rw [ne_eq, Complex.ofReal_eq_zero]
    exact (Real.sqrt_pos.mpr (sub_pos.mpr hp)).ne'
  have hsym : (pamPoint M_B kB : ℂ) ≠ 0 := by
    rw [ne_eq, Complex.ofReal_eq_zero]
    exact hkB
  exact mul_ne_zero (mul_ne_zero hphi hrt) hsym

/-- For every $N = 2$ power allocation profile with $0 \le p_A(0) < 1/2$, $2$-PAM modulation at
both users, and nonzero channels $h_B = 1$, $h_A = -1$, evaluating the mismatched objective
$|y_B - h_A \mathcal{S}_B^R(l', k_B')|^2$ on the noiseless received signal
$y_B = h_B(\alpha_A(0)\mathcal{S}_A(0) + \alpha_B(0)\mathcal{S}_B(1))$ strictly prefers the wrong
far-user symbol $k_B' = 0$ over the true transmitted symbol $k_B = 1$. -/
theorem mlJointDistSq_literal_misclassifies {pA : Fin 2 → ℝ}
    (hp0_nonneg : 0 ≤ pA 0) (hp0_half : pA 0 < 1 / 2) :
    let yB := receivedSignal (1 : ℂ) (@superimposedSymbol 2 2 2 pA 0 1 0) 0
    mlJointDistSq pA yB (-1 : ℂ) (0 : Fin 2) (0 : Fin 2) <
      mlJointDistSq pA yB (-1 : ℂ) (0 : Fin 2) (1 : Fin 2) := by
  intro yB
  have hsqrt_lt : Real.sqrt (pA 0) < Real.sqrt (1 - pA 0) :=
    Real.sqrt_lt_sqrt hp0_nonneg (by linarith)
  have hyB : yB = ((Real.sqrt (1 - pA 0) - Real.sqrt (pA 0) : ℝ) : ℂ) := by
    simp only [yB, receivedSignal_apply, superimposedSymbol_def, alphaA_eq, alphaB_eq,
      phaseRotationFactor_zero, pamPoint_two_zero, pamPoint_two_one]
    push_cast
    ring
  have hwrong : mlJointDistSq pA yB (-1 : ℂ) (0 : Fin 2) (0 : Fin 2) = Real.sqrt (pA 0) ^ 2 := by
    rw [mlJointDistSq_def, hyB, jointSymbolB_two_zero_zero]
    have hcalc : ((Real.sqrt (1 - pA 0) - Real.sqrt (pA 0) : ℝ) : ℂ) -
        (-1 : ℂ) * -(Real.sqrt (1 - pA 0) : ℂ) = (-Real.sqrt (pA 0) : ℂ) := by
      push_cast
      ring
    rw [hcalc, norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hright : mlJointDistSq pA yB (-1 : ℂ) (0 : Fin 2) (1 : Fin 2) =
      (2 * Real.sqrt (1 - pA 0) - Real.sqrt (pA 0)) ^ 2 := by
    rw [mlJointDistSq_def, hyB, jointSymbolB_two_zero_one]
    have hcalc : ((Real.sqrt (1 - pA 0) - Real.sqrt (pA 0) : ℝ) : ℂ) -
        (-1 : ℂ) * (Real.sqrt (1 - pA 0) : ℂ) =
        ((2 * Real.sqrt (1 - pA 0) - Real.sqrt (pA 0) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcalc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hwrong, hright]
  have hlt : Real.sqrt (pA 0) < 2 * Real.sqrt (1 - pA 0) - Real.sqrt (pA 0) := by linarith
  have hpos : 0 ≤ Real.sqrt (pA 0) := Real.sqrt_nonneg _
  nlinarith

/-- The successive interference cancellation (SIC) maximum-likelihood squared Euclidean distance
objective $|y_A - h_A\alpha_B(\hat{l})\mathcal{S}_B(\hat{k}_B) - h_A\alpha_A(\hat{l})
\mathcal{S}_A(k_A)|^2$ minimized over $k_A \in \mathrm{Fin}\,M_A$ at user $U_A$. -/
def mlSicDistSqA {N M_A M_B : ℕ} (pA : Fin N → ℝ) (yA hA : ℂ)
    (lHat : Fin N) (kBHat : Fin M_B) (kA : Fin M_A) : ℝ :=
  ‖yA - hA * alphaB pA lHat * (pamPoint M_B kBHat : ℂ) -
    hA * alphaA pA lHat * (pamPoint M_A kA : ℂ)‖ ^ 2

/-- Unfolding formula for `mlSicDistSqA`. -/
theorem mlSicDistSqA_def {N M_A M_B : ℕ} (pA : Fin N → ℝ) (yA hA : ℂ)
    (lHat : Fin N) (kBHat : Fin M_B) (kA : Fin M_A) :
    mlSicDistSqA pA yA hA lHat kBHat kA =
      ‖yA - hA * alphaB pA lHat * (pamPoint M_B kBHat : ℂ) -
        hA * alphaA pA lHat * (pamPoint M_A kA : ℂ)‖ ^ 2 :=
  (rfl)

/-- When the active power level $l$ and far-user symbol $k_B$ are correctly estimated and thermal
noise is zero, the SIC ML objective at user $U_A$ reduces to
$|h_A|^2 |\alpha_A(l)|^2 (\mathcal{S}_A(k_A) - \mathcal{S}_A(k_A'))^2$. -/
theorem mlSicDistSqA_noiseless {N M_A M_B : ℕ} (pA : Fin N → ℝ) (hA : ℂ)
    (kA kA' : Fin M_A) (kB : Fin M_B) (l : Fin N) :
    mlSicDistSqA pA (receivedSignal hA (superimposedSymbol pA kA kB l) 0) hA l kB kA' =
      ‖hA‖ ^ 2 * ‖alphaA pA l‖ ^ 2 * (pamPoint M_A kA - pamPoint M_A kA') ^ 2 := by
  rw [mlSicDistSqA_def, receivedSignal_apply, superimposedSymbol_def]
  have hsub :
      (hA * (alphaA pA l * (pamPoint M_A kA : ℂ) + alphaB pA l * (pamPoint M_B kB : ℂ)) + 0) -
          hA * alphaB pA l * (pamPoint M_B kB : ℂ) -
          hA * alphaA pA l * (pamPoint M_A kA' : ℂ) =
        hA * alphaA pA l * ((pamPoint M_A kA - pamPoint M_A kA' : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]

/-- Under nonzero channel gain $h_A \ne 0$, positive near-user power $p_A(l) > 0$, and $M_A \ge 2$,
the noiseless SIC ML objective vanishes if and only if the candidate index $k_A'$ equals the
transmitted near-user symbol index $k_A$. -/
theorem mlSicDistSqA_noiseless_eq_zero_iff {N M_A M_B : ℕ} {pA : Fin N → ℝ} {hA : ℂ}
    {kA kA' : Fin M_A} {kB : Fin M_B} {l : Fin N}
    (hhA : hA ≠ 0) (hp : 0 < pA l) (hMA : 2 ≤ M_A) :
    mlSicDistSqA pA (receivedSignal hA (superimposedSymbol pA kA kB l) 0) hA l kB kA' = 0 ↔
      kA' = kA := by
  rw [mlSicDistSqA_noiseless, norm_sq_alphaA (le_of_lt hp)]
  have hhA2 : ‖hA‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hhA)
  have hp0 : pA l ≠ 0 := ne_of_gt hp
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hhA2, or_iff_right hp0, sq_eq_zero_iff,
    sub_eq_zero, eq_comm, (strictMono_pamPoint hMA).injective.eq_iff]

/-- For an even constellation size $M \ge 2$, every normalized $M$-PAM symbol is strictly nonzero
because $2k + 1$ is odd while $M$ is even. -/
theorem pamPoint_ne_zero_of_even {M : ℕ} (hM : 2 ≤ M) (heven : Even M) (k : Fin M) :
    pamPoint M k ≠ 0 := by
  rw [pamPoint_def, mul_ne_zero_iff]
  refine ⟨?_, (pamSpacing_pos hM).ne'⟩
  obtain ⟨m, rfl⟩ := heven
  intro hzero
  have hcast : ((2 * k.val + 1 : ℤ) : ℝ) = ((m + m : ℤ) : ℝ) := by
    push_cast at hzero ⊢
    linarith
  have hint : (2 * k.val + 1 : ℤ) = m + m := by exact_mod_cast hcast
  omega

/-- For even $M_B \ge 2$ and $p_A(l) < 1$ across all $l \in \mathrm{Fin}\,N$, the joint far-user
constellation map $(l, k_B) \mapsto \mathcal{S}_B^R(l, k_B)$ is injective, so every constellation
point uniquely resolves both the active power level and the far-user PAM symbol. -/
theorem jointSymbolB_injective {N M_B : ℕ} {pA : Fin N → ℝ}
    (hMB : 2 ≤ M_B) (heven : Even M_B) (hp : ∀ l, pA l < 1) :
    Function.Injective (Function.uncurry (jointSymbolB (M_B := M_B) pA)) := by
  rintro ⟨l₁, k₁⟩ ⟨l₂, k₂⟩ heq
  dsimp only [Function.uncurry] at heq
  by_cases hl : l₁ = l₂
  · subst hl
    have hα : alphaB pA l₁ ≠ 0 := by
      intro h0
      have hnorm := norm_alphaB pA l₁
      rw [h0, norm_zero] at hnorm
      exact (Real.sqrt_pos.mpr (sub_pos.mpr (hp l₁))).ne' hnorm.symm
    rw [jointSymbolB_def, jointSymbolB_def, mul_right_inj' hα, Complex.ofReal_inj] at heq
    exact Prod.ext rfl ((strictMono_pamPoint hMB).injective heq)
  · exfalso
    have hN2 : 2 ≤ N := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hl) with h | h <;> omega
    have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
    have hd_im : ∀ {a b : Fin N}, a.val < b.val →
        Real.sin (phaseRotationAngle N b - phaseRotationAngle N a) ≠ 0 := by
      intro a b hab
      have hangle : phaseRotationAngle N b - phaseRotationAngle N a =
          ((b.val - a.val : ℕ) : ℝ) * Real.pi / (N : ℝ) := by
        simp only [phaseRotationAngle_apply, Nat.cast_sub hab.le]
        ring
      rw [hangle]
      have hd_pos : (0 : ℝ) < ((b.val - a.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd_lt : ((b.val - a.val : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
      have hpi := Real.pi_pos
      exact (Real.sin_pos_of_pos_of_lt_pi (by positivity)
        ((div_lt_iff₀ hN0).mpr (by nlinarith))).ne'
    have hsin_ne : Real.sin (phaseRotationAngle N l₁ - phaseRotationAngle N l₂) ≠ 0 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hl) with hlt | hgt
      · rw [show phaseRotationAngle N l₁ - phaseRotationAngle N l₂ =
            -(phaseRotationAngle N l₂ - phaseRotationAngle N l₁) by ring, Real.sin_neg]
        exact neg_ne_zero.mpr (hd_im hlt)
      · exact hd_im hgt
    let r₁ : ℝ := Real.sqrt (1 - pA l₁) * pamPoint M_B k₁
    let r₂ : ℝ := Real.sqrt (1 - pA l₂) * pamPoint M_B k₂
    have hr₁ : r₁ ≠ 0 := mul_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr (hp l₁))).ne'
      (pamPoint_ne_zero_of_even hMB heven k₁)
    have hexp :
        ((r₁ : ℝ) : ℂ) * Complex.exp (Complex.I * ((phaseRotationAngle N l₁ -
            phaseRotationAngle N l₂ : ℝ) : ℂ)) = (r₂ : ℂ) := by
      have hmul := congrArg (· * Complex.exp (-Complex.I * (phaseRotationAngle N l₂ : ℂ))) heq
      simp only [jointSymbolB_def, alphaB_eq, phaseRotationFactor_def] at hmul
      have h1 :
          Complex.exp (Complex.I * (phaseRotationAngle N l₁ : ℂ)) * (Real.sqrt (1 - pA l₁) : ℂ) *
              (pamPoint M_B k₁ : ℂ) *
              Complex.exp (-Complex.I * (phaseRotationAngle N l₂ : ℂ)) =
            ((r₁ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (phaseRotationAngle N l₁ : ℂ)) *
                Complex.exp (-Complex.I * (phaseRotationAngle N l₂ : ℂ))) := by
        dsimp [r₁]; push_cast; ring
      have h2 :
          Complex.exp (Complex.I * (phaseRotationAngle N l₂ : ℂ)) * (Real.sqrt (1 - pA l₂) : ℂ) *
              (pamPoint M_B k₂ : ℂ) *
              Complex.exp (-Complex.I * (phaseRotationAngle N l₂ : ℂ)) =
            ((r₂ : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (phaseRotationAngle N l₂ : ℂ)) *
                Complex.exp (-Complex.I * (phaseRotationAngle N l₂ : ℂ))) := by
        dsimp [r₂]; push_cast; ring
      rw [h1, h2, ← Complex.exp_add, ← Complex.exp_add] at hmul
      simpa [sub_eq_add_neg, mul_add] using hmul
    have him := congrArg Complex.im hexp
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      mul_comm Complex.I, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im] at him
    exact mul_ne_zero hr₁ hsin_ne him

/-- At $N = 2$ and $2$-PAM modulation ($M_A = M_B = 2$), for any valid near-user power profile
$0 \le p_A(l) < 1/2$ and nonzero channel $h \ne 0$, the noiseless ($n = 0$) first-stage ML
objective `mlJointDistSq` is strictly minimized at the true transmitted pair $(l, k_B)$. -/
theorem mlJointDistSq_two_noiseless_lt_of_ne {pA : Fin 2 → ℝ} {h : ℂ}
    (hh : h ≠ 0) (hp0 : ∀ l, 0 ≤ pA l) (hp_half : ∀ l, pA l < 1 / 2)
    (kA kB kB' : Fin 2) (l l' : Fin 2) (hne : (l', kB') ≠ (l, kB)) :
    let y := receivedSignal h (superimposedSymbol pA kA kB l) 0
    mlJointDistSq pA y h l kB < mlJointDistSq pA y h l' kB' := by
  intro y
  have hh2 : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh)
  have hfac (l'' kB'' : Fin 2) :
      mlJointDistSq pA y h l'' kB'' =
        ‖h‖ ^ 2 * ‖superimposedSymbol pA kA kB l - jointSymbolB pA l'' kB''‖ ^ 2 := by
    rw [mlJointDistSq_def]
    have hy : y - h * jointSymbolB pA l'' kB'' =
        h * (superimposedSymbol pA kA kB l - jointSymbolB pA l'' kB'') := by
      simp only [y, receivedSignal_apply, add_zero]; ring
    rw [hy, norm_mul, mul_pow]
  rw [hfac, hfac]
  apply mul_lt_mul_of_pos_left _ hh2
  have htrue : ‖superimposedSymbol pA kA kB l - jointSymbolB pA l kB‖ ^ 2 = pA l := by
    rw [superimposedSymbol_def, jointSymbolB_def, add_sub_cancel_right, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, norm_sq_alphaA (hp0 l)]
    fin_cases kA <;> simp [pamPoint_two_zero, pamPoint_two_one]
  rw [htrue]
  by_cases hl : l' = l
  · subst hl
    have hkB : kB' ≠ kB := fun h ↦ hne (Prod.ext rfl h)
    have hfactor :
        superimposedSymbol pA kA kB l' - jointSymbolB pA l' kB' =
          phaseRotationFactor 2 l' *
            ((Real.sqrt (pA l') * pamPoint 2 kA +
              Real.sqrt (1 - pA l') * (pamPoint 2 kB - pamPoint 2 kB') : ℝ) : ℂ) := by
      simp only [superimposedSymbol_def, jointSymbolB_def, alphaA_eq, alphaB_eq]
      push_cast
      ring
    rw [hfactor, norm_mul, norm_phaseRotationFactor, one_mul, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    have hp_lt_sub : Real.sqrt (pA l') < Real.sqrt (1 - pA l') :=
      Real.sqrt_lt_sqrt (hp0 l') (by linarith [hp_half l'])
    have hsq_p : Real.sqrt (pA l') ^ 2 = pA l' := Real.sq_sqrt (hp0 l')
    have hpos_p : 0 ≤ Real.sqrt (pA l') := Real.sqrt_nonneg (pA l')
    fin_cases kB <;> fin_cases kB'
    · exact False.elim (hkB rfl)
    · fin_cases kA <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, pamPoint_two_zero,
        pamPoint_two_one] <;> nlinarith
    · fin_cases kA <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, pamPoint_two_zero,
        pamPoint_two_one] <;> nlinarith
    · exact False.elim (hkB rfl)
  · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    fin_cases l <;> fin_cases l'
    · exact False.elim (hl rfl)
    · have him_s : (superimposedSymbol pA kA kB 0).im = 0 := by
        simp [superimposedSymbol_def, alphaA_eq, alphaB_eq]
      have hsq_q : Real.sqrt (1 - pA 1) * Real.sqrt (1 - pA 1) = 1 - pA 1 :=
        Real.mul_self_sqrt (by linarith [hp_half 1])
      have him_j : (jointSymbolB pA 1 kB').im * (jointSymbolB pA 1 kB').im = 1 - pA 1 := by
        fin_cases kB' <;> simp [hsq_q]
      have hre_nonneg : 0 ≤ (superimposedSymbol pA kA kB 0 - jointSymbolB pA 1 kB').re *
          (superimposedSymbol pA kA kB 0 - jointSymbolB pA 1 kB').re := mul_self_nonneg _
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hre_nonneg ⊢
      have him_sq :
          (superimposedSymbol pA kA kB 0 - jointSymbolB pA 1 kB').im *
            (superimposedSymbol pA kA kB 0 - jointSymbolB pA 1 kB').im = 1 - pA 1 := by
        rw [Complex.sub_im, him_s, zero_sub, neg_mul_neg, him_j]
      linarith [hp_half 0, hp_half 1]
    · have hre_s : (superimposedSymbol pA kA kB 1).re = 0 := by
        simp [superimposedSymbol_def, alphaA_eq, alphaB_eq]
      have hsq_q : Real.sqrt (1 - pA 0) * Real.sqrt (1 - pA 0) = 1 - pA 0 :=
        Real.mul_self_sqrt (by linarith [hp_half 0])
      have hre_j : (jointSymbolB pA 0 kB').re * (jointSymbolB pA 0 kB').re = 1 - pA 0 := by
        fin_cases kB' <;> simp [hsq_q]
      have him_nonneg : 0 ≤ (superimposedSymbol pA kA kB 1 - jointSymbolB pA 0 kB').im *
          (superimposedSymbol pA kA kB 1 - jointSymbolB pA 0 kB').im := mul_self_nonneg _
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at him_nonneg ⊢
      have hre_sq :
          (superimposedSymbol pA kA kB 1 - jointSymbolB pA 0 kB').re *
            (superimposedSymbol pA kA kB 1 - jointSymbolB pA 0 kB').re = 1 - pA 0 := by
        rw [Complex.sub_re, hre_s, zero_sub, neg_mul_neg, hre_j]
      linarith [hp_half 0, hp_half 1]
    · exact False.elim (hl rfl)

end Papers.arxiv_2107_12668
