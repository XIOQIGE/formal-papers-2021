module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianrui Qin, Wanchun Liu, Branka Vucetic,
   Yonghui Li, "Over-the-Air Computation via Broadband Channels", arXiv:2106.02243 (v1),
   https://arxiv.org/abs/2106.02243. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Frequency Over-the-Air Computation System Model

This module formalizes the multi-frequency over-the-air computation (AirComp) system model
with $K$ single-antenna sensors, $M$ orthogonal frequency channels (sub-carriers), and a
fusion center (FC) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_02243.normalizedMeasurement`: affine normalization
  $\bar{x}_k = (x_k - \mu) / \delta$ of sensor measurements with mean $\mu$ and standard
  deviation $\delta$, together with the sum identity `sum_measurement_eq_scale_add` and
  squared-error equivalence `sq_sub_sum_measurement_eq`.
* `Papers.arxiv_2106_02243.complexToRealVec`, `Papers.arxiv_2106_02243.realVecToComplex`,
  `Papers.arxiv_2106_02243.channelRealMatrix`: the real two-dimensional vector and $2 \times 2$
  orthogonal-similarity matrix representations of complex signals and channel coefficients, with
  multiplication compatibility `channelRealMatrix_mulVec_complexToRealVec` and orthogonality
  identities `channelRealMatrix_transpose_mul_self` and `dotProduct_channelRealMatrix_mulVec`.
* `Papers.arxiv_2106_02243.sensorPower`, `Papers.arxiv_2106_02243.IsFeasibleSensorTx`,
  `Papers.arxiv_2106_02243.IsFeasibleTx`: per-sensor transmit power across the $M$ frequency
  channels, its measure-theoretic second-moment derivation
  `sum_integral_normSq_mul_eq_sensorPower`, and the power budget constraint $\le P$.
* `Papers.arxiv_2106_02243.complexChannelOutput`,
  `Papers.arxiv_2106_02243.realChannelOutput`, `Papers.arxiv_2106_02243.fcOutput`:
  per-frequency complex and real two-dimensional channel outputs, their equivalence
  `complexToRealVec_complexChannelOutput`, the fusion center linear combiner output, and the
  estimation error decomposition `fcOutput_realChannelOutput_sub_sum`.
* `Papers.arxiv_2106_02243.sensorLoss`, `Papers.arxiv_2106_02243.cmse`,
  `Papers.arxiv_2106_02243.integral_sq_fcOutput_sub_sum_eq_cmse`: per-sensor residual squared
  error, the closed-form computation mean-squared error (CMSE), and its measure-theoretic
  derivation from uncorrelated zero-mean unit-variance sensor measurements and white Gaussian
  receiver noise.
* `Papers.arxiv_2106_02243.stackVec`, `Papers.arxiv_2106_02243.unstackVec`,
  `Papers.arxiv_2106_02243.onesVec`, `Papers.arxiv_2106_02243.signalMatrix`,
  `Papers.arxiv_2106_02243.matrixCmse`, `Papers.arxiv_2106_02243.effectiveChannelVec`:
  the stacked $2M$-dimensional vector and $2M \times K$ signal matrix formulations of the
  computation MSE (`cmse_eq_matrixCmse`) and decoupled per-sensor objective
  (`sensorLoss_eq_sq_dotProduct_effectiveChannelVec`).

## Source correspondence

* Section II, Footnote 2 (lines 135–142): `normalizedMeasurement`,
  `sum_measurement_eq_scale_add`, `sq_sub_sum_measurement_eq`.
* Section II, Eq. `\eqref{eq:constraint}` (lines 158–160) and Eq. `\eqref{eq:prob}` (line 241):
  `sensorPower`, `IsFeasibleSensorTx`, `IsFeasibleTx`, `sensorPower_complexToRealVec`,
  `sum_integral_normSq_mul_eq_sensorPower`.
* Section II, Eqs. `\eqref{eq:rm_1}`–`\eqref{received signal_c}` (lines 162–193):
  `complexChannelOutput`, `realChannelOutput`, `complexToRealVec`, `channelRealMatrix`,
  `complexToRealVec_complexChannelOutput`, `fcOutput`.
* Section II, Eqs. `\eqref{MSE}`–`\eqref{MSE_c}` (lines 195–205):
  `fcOutput_realChannelOutput_sub_sum`, `cmse`, `integral_sq_fcOutput_sub_sum_eq_cmse`.
* Section II, Eqs. `\eqref{matrix MSE_c}`–`\eqref{eq:S}` (lines 208–224):
  `stackVec`, `unstackVec`, `onesVec`, `signalMatrix`, `matrixCmse`, `cmse_eq_matrixCmse`.
* Section III-B, Eqs. `\eqref{findbkm}` and `\eqref{eq:hk}` (lines 279–304):
  `sensorLoss`, `effectiveChannelVec`, `dotProduct_effectiveChannelVec`,
  `sensorLoss_eq_sq_dotProduct_effectiveChannelVec`.
-/

@[expose] public section

namespace Papers.arxiv_2106_02243

open Matrix BigOperators MeasureTheory

/-! ### Measurement Normalization -/

/-- Affine normalization $\bar{x} = (x - \mu) / \delta$ mapping a sensor measurement $x$ with
mean $\mu$ and standard deviation $\delta$ to a standardized measurement. -/
noncomputable def normalizedMeasurement (μ δ : ℝ) (x : ℝ) : ℝ :=
  (x - μ) / δ

/-- Unfolding lemma for `normalizedMeasurement`. -/
theorem normalizedMeasurement_def (μ δ x : ℝ) :
    normalizedMeasurement μ δ x = (x - μ) / δ :=
  rfl

/-- The sum of $K$ unnormalized sensor measurements $x_k$ equals $\delta$ times the sum of the
normalized measurements $\bar{x}_k = (x_k - \mu) / \delta$ plus $K \mu$. -/
theorem sum_measurement_eq_scale_add {K : ℕ} (x : Fin K → ℝ) (μ δ : ℝ) (hδ : δ ≠ 0) :
    ∑ k : Fin K, x k = δ * ∑ k : Fin K, normalizedMeasurement μ δ (x k) + (K : ℝ) * μ := by
  rw [Finset.mul_sum]
  have hterm : ∀ k : Fin K, δ * normalizedMeasurement μ δ (x k) = x k - μ := by
    intro k
    rw [normalizedMeasurement_def, mul_div_cancel₀ _ hδ]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Estimating the unnormalized sum $\sum_{k=1}^K x_k$ via $\delta s + K \mu$ incurs squared error
equal to $\delta^2$ times the squared error of estimating the normalized sum
$\sum_{k=1}^K \bar{x}_k$ via $s$. -/
theorem sq_sub_sum_measurement_eq {K : ℕ} (x : Fin K → ℝ) (μ δ s : ℝ) (hδ : δ ≠ 0) :
    ((δ * s + (K : ℝ) * μ) - ∑ k : Fin K, x k) ^ 2 =
      δ ^ 2 * (s - ∑ k : Fin K, normalizedMeasurement μ δ (x k)) ^ 2 := by
  rw [sum_measurement_eq_scale_add x μ δ hδ]
  ring

/-! ### Real Two-Dimensional Representation of Complex Numbers and Channel Matrices -/

/-- Real two-dimensional column vector representation $[\mathrm{Re}(z), \mathrm{Im}(z)]^\top$
of a complex number $z \in \mathbb{C}$. -/
def complexToRealVec (z : ℂ) : Fin 2 → ℝ :=
  ![z.re, z.im]

/-- Unfolding lemma for `complexToRealVec`. -/
theorem complexToRealVec_def (z : ℂ) :
    complexToRealVec z = ![z.re, z.im] :=
  rfl

/-- First coordinate of `complexToRealVec`. -/
@[simp, grind =]
theorem complexToRealVec_apply_zero (z : ℂ) :
    complexToRealVec z 0 = z.re :=
  rfl

/-- Second coordinate of `complexToRealVec`. -/
@[simp, grind =]
theorem complexToRealVec_apply_one (z : ℂ) :
    complexToRealVec z 1 = z.im :=
  rfl

/-- The real vector representation of $0 \in \mathbb{C}$ is the zero vector. -/
@[simp]
theorem complexToRealVec_zero :
    complexToRealVec 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- The real vector representation of $1 \in \mathbb{C}$ is $[1, 0]^\top$. -/
@[simp]
theorem complexToRealVec_one :
    complexToRealVec 1 = ![1, 0] := by
  ext i
  fin_cases i <;> rfl

/-- `complexToRealVec` is additive. -/
theorem complexToRealVec_add (z w : ℂ) :
    complexToRealVec (z + w) = complexToRealVec z + complexToRealVec w := by
  ext i
  fin_cases i <;> rfl

/-- `complexToRealVec` commutes with real scalar multiplication. -/
theorem complexToRealVec_smul (c : ℝ) (z : ℂ) :
    complexToRealVec (c • z) = c • complexToRealVec z := by
  ext i
  fin_cases i <;> simp

/-- The Euclidean inner product of `complexToRealVec z` with itself equals $|z|^2$. -/
theorem dotProduct_complexToRealVec_self (z : ℂ) :
    dotProduct (complexToRealVec z) (complexToRealVec z) = Complex.normSq z := by
  simp [dotProduct, Fin.sum_univ_two, Complex.normSq_apply]

/-- Inverse map reconstructing a complex number $v_0 + i v_1 \in \mathbb{C}$ from a real
two-dimensional vector $v \in \mathbb{R}^2$. -/
def realVecToComplex (v : Fin 2 → ℝ) : ℂ :=
  ⟨v 0, v 1⟩

/-- Unfolding lemma for `realVecToComplex`. -/
theorem realVecToComplex_def (v : Fin 2 → ℝ) :
    realVecToComplex v = ⟨v 0, v 1⟩ :=
  rfl

/-- `realVecToComplex` is a left inverse of `complexToRealVec`. -/
@[simp]
theorem realVecToComplex_complexToRealVec (z : ℂ) :
    realVecToComplex (complexToRealVec z) = z := by
  apply Complex.ext <;> rfl

/-- `realVecToComplex` is a right inverse of `complexToRealVec`. -/
@[simp]
theorem complexToRealVec_realVecToComplex (v : Fin 2 → ℝ) :
    complexToRealVec (realVecToComplex v) = v := by
  ext i
  fin_cases i <;> rfl

/-- Real $2 \times 2$ matrix representation
$\begin{bmatrix} \mathrm{Re}(z) & -\mathrm{Im}(z) \\ \mathrm{Im}(z) & \mathrm{Re}(z) \end{bmatrix}$
of multiplication by a complex channel coefficient $z \in \mathbb{C}$. -/
def channelRealMatrix (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![z.re, -z.im], ![z.im, z.re]]

/-- Unfolding lemma for `channelRealMatrix`. -/
theorem channelRealMatrix_def (z : ℂ) :
    channelRealMatrix z = Matrix.of ![![z.re, -z.im], ![z.im, z.re]] :=
  rfl

/-- Top-left entry $(0, 0)$ of `channelRealMatrix`. -/
@[simp, grind =]
theorem channelRealMatrix_apply_zero_zero (z : ℂ) :
    channelRealMatrix z 0 0 = z.re :=
  rfl

/-- Top-right entry $(0, 1)$ of `channelRealMatrix`. -/
@[simp, grind =]
theorem channelRealMatrix_apply_zero_one (z : ℂ) :
    channelRealMatrix z 0 1 = -z.im :=
  rfl

/-- Bottom-left entry $(1, 0)$ of `channelRealMatrix`. -/
@[simp, grind =]
theorem channelRealMatrix_apply_one_zero (z : ℂ) :
    channelRealMatrix z 1 0 = z.im :=
  rfl

/-- Bottom-right entry $(1, 1)$ of `channelRealMatrix`. -/
@[simp, grind =]
theorem channelRealMatrix_apply_one_one (z : ℂ) :
    channelRealMatrix z 1 1 = z.re :=
  rfl

/-- Matrix-vector multiplication by `channelRealMatrix h` on `complexToRealVec b` corresponds
to complex multiplication $h b$. -/
theorem channelRealMatrix_mulVec_complexToRealVec (h b : ℂ) :
    (channelRealMatrix h).mulVec (complexToRealVec b) = complexToRealVec (h * b) := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;>
    ring

/-- The transpose of `channelRealMatrix z` is the real matrix representation of the complex
conjugate $\bar{z}$. -/
theorem channelRealMatrix_transpose (z : ℂ) :
    (channelRealMatrix z)ᵀ = channelRealMatrix (starRingEnd ℂ z) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- For any complex coefficient $z$, $\mathbf{H}^\top \mathbf{H} = |z|^2 \mathbf{I}_2$. -/
theorem channelRealMatrix_transpose_mul_self (z : ℂ) :
    (channelRealMatrix z)ᵀ * channelRealMatrix z =
      Complex.normSq z • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply] <;>
    ring

/-- For any complex coefficient $z$, $\mathbf{H} \mathbf{H}^\top = |z|^2 \mathbf{I}_2$. -/
theorem channelRealMatrix_mul_transpose_self (z : ℂ) :
    channelRealMatrix z * (channelRealMatrix z)ᵀ =
      Complex.normSq z • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.normSq_apply] <;>
    ring

/-- Multiplication by `channelRealMatrix z` scales Euclidean inner products on $\mathbb{R}^2$
by $|z|^2$. -/
theorem dotProduct_channelRealMatrix_mulVec (z : ℂ) (u v : Fin 2 → ℝ) :
    dotProduct ((channelRealMatrix z).mulVec u) ((channelRealMatrix z).mulVec v) =
      Complex.normSq z * dotProduct u v := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_apply]
  ring

/-- Multiplication by `channelRealMatrix z` scales the squared Euclidean norm on $\mathbb{R}^2$
by $|z|^2$. -/
theorem dotProduct_channelRealMatrix_mulVec_self (z : ℂ) (v : Fin 2 → ℝ) :
    dotProduct ((channelRealMatrix z).mulVec v) ((channelRealMatrix z).mulVec v) =
      Complex.normSq z * dotProduct v v :=
  dotProduct_channelRealMatrix_mulVec z v v

/-! ### Transmit Power Constraint and Channel / Fusion Center Outputs -/

/-- Total transmit power $\sum_{m=1}^M |\mathbf{b}_{km}|^2$ of sensor $k$ across $M$ frequency
channels. -/
def sensorPower {M : ℕ} (bk : Fin M → Fin 2 → ℝ) : ℝ :=
  ∑ m : Fin M, dotProduct (bk m) (bk m)

/-- Unfolding lemma for `sensorPower`. -/
theorem sensorPower_def {M : ℕ} (bk : Fin M → Fin 2 → ℝ) :
    sensorPower bk = ∑ m : Fin M, dotProduct (bk m) (bk m) :=
  rfl

/-- The total transmit power of a sensor across all frequency channels is nonnegative. -/
theorem sensorPower_nonneg {M : ℕ} (bk : Fin M → Fin 2 → ℝ) :
    0 ≤ sensorPower bk := by
  rw [sensorPower_def]
  refine Finset.sum_nonneg ?_
  intro m _
  simp only [dotProduct, Fin.sum_univ_two]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- Feasibility predicate $\sum_{m=1}^M |\mathbf{b}_{km}|^2 \le P$ for a single sensor's transmit
scaling vector across $M$ frequency channels under power budget $P$. -/
def IsFeasibleSensorTx {M : ℕ} (P : ℝ) (bk : Fin M → Fin 2 → ℝ) : Prop :=
  sensorPower bk ≤ P

/-- Unfolding lemma for `IsFeasibleSensorTx`. -/
theorem isFeasibleSensorTx_def {M : ℕ} (P : ℝ) (bk : Fin M → Fin 2 → ℝ) :
    IsFeasibleSensorTx P bk = (sensorPower bk ≤ P) :=
  rfl

/-- Simp characterization of `IsFeasibleSensorTx`. -/
@[simp, grind =]
theorem isFeasibleSensorTx_iff {M : ℕ} (P : ℝ) (bk : Fin M → Fin 2 → ℝ) :
    IsFeasibleSensorTx P bk ↔ sensorPower bk ≤ P :=
  Iff.rfl

/-- Joint feasibility predicate requiring every sensor $k \in \{1, \dots, K\}$ to satisfy the
average transmit power constraint $\sum_{m=1}^M |\mathbf{b}_{km}|^2 \le P$. -/
def IsFeasibleTx {K M : ℕ} (P : ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) : Prop :=
  ∀ k : Fin K, IsFeasibleSensorTx P (b k)

/-- Unfolding lemma for `IsFeasibleTx`. -/
theorem isFeasibleTx_def {K M : ℕ} (P : ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    IsFeasibleTx P b = ∀ k : Fin K, IsFeasibleSensorTx P (b k) :=
  rfl

/-- Simp characterization of `IsFeasibleTx`. -/
@[simp, grind =]
theorem isFeasibleTx_iff {K M : ℕ} (P : ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    IsFeasibleTx P b ↔ ∀ k : Fin K, sensorPower (b k) ≤ P :=
  Iff.rfl

/-- The real-vector transmit power of `complexToRealVec (bk m)` equals the sum of squared complex
moduli $\sum_{m=1}^M |b_{km}|^2$. -/
theorem sensorPower_complexToRealVec {M : ℕ} (bk : Fin M → ℂ) :
    sensorPower (fun m ↦ complexToRealVec (bk m)) = ∑ m : Fin M, Complex.normSq (bk m) := by
  rw [sensorPower_def]
  refine Finset.sum_congr rfl ?_
  intro m _
  exact dotProduct_complexToRealVec_self (bk m)

/-- Under the normalized unit second-moment assumption $\mathbb{E}[x_k^2] = 1$, the expected total
transmit power $\sum_{m=1}^M \mathbb{E}[|b_{km} x_k|^2]$ equals the deterministic transmit power
$\sum_{m=1}^M |\mathbf{b}_{km}|^2$. -/
theorem sum_integral_normSq_mul_eq_sensorPower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {M : ℕ} (bk : Fin M → ℂ) (x : Ω → ℝ)
    (hx_var : ∫ ω, (x ω) ^ 2 ∂μ = 1) :
    ∑ m : Fin M, ∫ ω, Complex.normSq (bk m * (x ω : ℂ)) ∂μ =
      sensorPower (fun m ↦ complexToRealVec (bk m)) := by
  rw [sensorPower_complexToRealVec]
  refine Finset.sum_congr rfl ?_
  intro m _
  have hpoint : ∀ ω : Ω,
      Complex.normSq (bk m * (x ω : ℂ)) = Complex.normSq (bk m) * (x ω) ^ 2 := by
    intro ω
    rw [map_mul, Complex.normSq_ofReal, sq]
  simp_rw [hpoint]
  rw [integral_const_mul, hx_var, mul_one]

/-- Complex signal $r_m = \sum_{k=1}^K h_{km} b_{km} x_k + n_m$ received by the fusion center at
frequency channel $m$. -/
def complexChannelOutput {K M : ℕ} (h b : Fin K → Fin M → ℂ) (x : Fin K → ℝ)
    (n : Fin M → ℂ) (m : Fin M) : ℂ :=
  ∑ k : Fin K, h k m * b k m * (x k : ℂ) + n m

/-- Unfolding lemma for `complexChannelOutput`. -/
theorem complexChannelOutput_def {K M : ℕ} (h b : Fin K → Fin M → ℂ) (x : Fin K → ℝ)
    (n : Fin M → ℂ) (m : Fin M) :
    complexChannelOutput h b x n m = ∑ k : Fin K, h k m * b k m * (x k : ℂ) + n m :=
  rfl

/-- Two-dimensional real vector representation
$\mathbf{r}_m = \sum_{k=1}^K \mathbf{H}_{km} \mathbf{b}_{km} x_k + \mathbf{n}_m$ of the signal
received by the fusion center at frequency channel $m$. -/
def realChannelOutput {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (b : Fin K → Fin M → Fin 2 → ℝ) (x : Fin K → ℝ) (n : Fin M → Fin 2 → ℝ)
    (m : Fin M) : Fin 2 → ℝ :=
  ∑ k : Fin K, x k • (channelRealMatrix (h k m)).mulVec (b k m) + n m

/-- Unfolding lemma for `realChannelOutput`. -/
theorem realChannelOutput_def {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (b : Fin K → Fin M → Fin 2 → ℝ) (x : Fin K → ℝ) (n : Fin M → Fin 2 → ℝ)
    (m : Fin M) :
    realChannelOutput h b x n m =
      ∑ k : Fin K, x k • (channelRealMatrix (h k m)).mulVec (b k m) + n m :=
  rfl

private theorem complexToRealVec_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    complexToRealVec (∑ i ∈ s, f i) = ∑ i ∈ s, complexToRealVec (f i) := by
  ext j
  fin_cases j <;> simp

/-- Equivalence between the complex received signal model and the real two-dimensional vector
received signal model at each frequency channel $m$. -/
theorem complexToRealVec_complexChannelOutput {K M : ℕ} (h b : Fin K → Fin M → ℂ)
    (x : Fin K → ℝ) (n : Fin M → ℂ) (m : Fin M) :
    complexToRealVec (complexChannelOutput h b x n m) =
      realChannelOutput h (fun k m ↦ complexToRealVec (b k m)) x
        (fun m ↦ complexToRealVec (n m)) m := by
  rw [complexChannelOutput_def, realChannelOutput_def, complexToRealVec_add,
    complexToRealVec_sum]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k _
  have hmul : h k m * b k m * (x k : ℂ) = x k • (h k m * b k m) := by
    rw [Complex.real_smul, mul_comm]
  rw [hmul, complexToRealVec_smul, channelRealMatrix_mulVec_complexToRealVec]

/-- Linear computation output $r = \sum_{m=1}^M \mathbf{g}_m^\top \mathbf{r}_m$ produced by the
fusion center using receive scaling vectors $\mathbf{g}_m \in \mathbb{R}^2$. -/
def fcOutput {M : ℕ} (g r : Fin M → Fin 2 → ℝ) : ℝ :=
  ∑ m : Fin M, dotProduct (g m) (r m)

/-- Unfolding lemma for `fcOutput`. -/
theorem fcOutput_def {M : ℕ} (g r : Fin M → Fin 2 → ℝ) :
    fcOutput g r = ∑ m : Fin M, dotProduct (g m) (r m) :=
  rfl

/-- Algebraic decomposition of the computation error $r - \sum_{k=1}^K x_k$ into a weighted sum of
sensor measurements with residual coefficients $\sum_{m=1}^M \mathbf{g}_m^\top \mathbf{H}_{km}
\mathbf{b}_{km} - 1$ plus aggregated receiver noise $\sum_{m=1}^M \mathbf{g}_m^\top \mathbf{n}_m$.
-/
theorem fcOutput_realChannelOutput_sub_sum {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) (x : Fin K → ℝ)
    (n : Fin M → Fin 2 → ℝ) :
    fcOutput g (realChannelOutput h b x n) - ∑ k : Fin K, x k =
      ∑ k : Fin K,
        (∑ m : Fin M, dotProduct (g m) ((channelRealMatrix (h k m)).mulVec (b k m)) - 1) * x k +
      ∑ m : Fin M, dotProduct (g m) (n m) := by
  rw [fcOutput_def]
  simp_rw [realChannelOutput_def, dotProduct_add]
  rw [Finset.sum_add_distrib]
  have hsig :
      ∑ m : Fin M,
        dotProduct (g m) (∑ k : Fin K, x k • (channelRealMatrix (h k m)).mulVec (b k m)) =
      ∑ k : Fin K,
        (∑ m : Fin M, dotProduct (g m) ((channelRealMatrix (h k m)).mulVec (b k m))) * x k := by
    simp_rw [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro m _
    ring
  rw [hsig]
  have hsub :
      (∑ k : Fin K,
        (∑ m : Fin M, dotProduct (g m) ((channelRealMatrix (h k m)).mulVec (b k m))) * x k +
      ∑ m : Fin M, dotProduct (g m) (n m)) - ∑ k : Fin K, x k =
      (∑ k : Fin K,
        (∑ m : Fin M, dotProduct (g m) ((channelRealMatrix (h k m)).mulVec (b k m))) * x k -
      ∑ k : Fin K, x k) + ∑ m : Fin M, dotProduct (g m) (n m) := by
    ring
  rw [hsub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k _
  ring

/-! ### Computation Mean-Squared Error (CMSE) and Measure-Theoretic Derivation -/

/-- Decoupled per-sensor squared signal-alignment loss
$L_k(\mathbf{b}_k) = (\sum_{m=1}^M \mathbf{g}_m^\top \mathbf{H}_{km} \mathbf{b}_{km} - 1)^2$. -/
def sensorLoss {K M : ℕ} (h : Fin K → Fin M → ℂ) (g : Fin M → Fin 2 → ℝ)
    (k : Fin K) (bk : Fin M → Fin 2 → ℝ) : ℝ :=
  (∑ m : Fin M, dotProduct (g m) ((channelRealMatrix (h k m)).mulVec (bk m)) - 1) ^ 2

/-- Unfolding lemma for `sensorLoss`. -/
theorem sensorLoss_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (g : Fin M → Fin 2 → ℝ)
    (k : Fin K) (bk : Fin M → Fin 2 → ℝ) :
    sensorLoss h g k bk =
      (∑ m : Fin M, dotProduct (g m) ((channelRealMatrix (h k m)).mulVec (bk m)) - 1) ^ 2 :=
  rfl

/-- The per-sensor squared signal-alignment loss `sensorLoss` is nonnegative. -/
theorem sensorLoss_nonneg {K M : ℕ} (h : Fin K → Fin M → ℂ) (g : Fin M → Fin 2 → ℝ)
    (k : Fin K) (bk : Fin M → Fin 2 → ℝ) :
    0 ≤ sensorLoss h g k bk :=
  sq_nonneg _

/-- Closed-form computation mean-squared error
$\mathrm{CMSE} = \sum_{k=1}^K (\sum_{m=1}^M \mathbf{g}_m^\top \mathbf{H}_{km} \mathbf{b}_{km} - 1)^2
+ \frac{1}{2} \sigma^2 \sum_{m=1}^M |\mathbf{g}_m|^2$. -/
noncomputable def cmse {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) : ℝ :=
  ∑ k : Fin K,
    (∑ m : Fin M, dotProduct (g m) ((channelRealMatrix (h k m)).mulVec (b k m)) - 1) ^ 2 +
  (1 / 2 : ℝ) * σ ^ 2 * ∑ m : Fin M, dotProduct (g m) (g m)

/-- Unfolding lemma for `cmse`. -/
theorem cmse_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    cmse h σ g b =
      ∑ k : Fin K,
        (∑ m : Fin M, dotProduct (g m) ((channelRealMatrix (h k m)).mulVec (b k m)) - 1) ^ 2 +
      (1 / 2 : ℝ) * σ ^ 2 * ∑ m : Fin M, dotProduct (g m) (g m) :=
  rfl

/-- Decomposition of `cmse` into the sum of decoupled per-sensor losses `sensorLoss` plus the
noise power term. -/
theorem cmse_eq_sum_sensorLoss_add {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    cmse h σ g b =
      ∑ k : Fin K, sensorLoss h g k (b k) +
      (1 / 2 : ℝ) * σ ^ 2 * ∑ m : Fin M, dotProduct (g m) (g m) :=
  rfl

/-- The computation mean-squared error `cmse` is always nonnegative. -/
theorem cmse_nonneg {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    0 ≤ cmse h σ g b := by
  rw [cmse_eq_sum_sensorLoss_add]
  refine add_nonneg (Finset.sum_nonneg fun k _ ↦ sensorLoss_nonneg h g k (b k)) ?_
  refine mul_nonneg (by positivity) (Finset.sum_nonneg ?_)
  intro m _
  simp only [dotProduct, Fin.sum_univ_two]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private theorem integrable_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hint_a : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hint_s : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_sum μ s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add hint_a hint_s, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem integral_sq_sum_orthonormal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (z : ι → Ω → ℝ) (v : ℝ)
    (hint : ∀ i j : ι, Integrable (fun ω ↦ z i ω * z j ω) μ)
    (hcov : ∀ i j : ι, ∫ ω, z i ω * z j ω ∂μ = if i = j then v else 0) :
    ∫ ω, (∑ i : ι, c i * z i ω) ^ 2 ∂μ = v * ∑ i : ι, (c i) ^ 2 := by
  have hpoint : ∀ ω : Ω,
      (∑ i : ι, c i * z i ω) ^ 2 =
        ∑ i : ι, ∑ j : ι, (c i * c j) * (z i ω * z j ω) := by
    intro ω
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  simp_rw [hpoint]
  rw [integral_sum μ Finset.univ _ (fun i _ ↦ integrable_sum μ Finset.univ _
    (fun j _ ↦ (hint i j).const_mul (c i * c j)))]
  simp_rw [integral_sum μ Finset.univ _ (fun j _ ↦ (hint _ j).const_mul _),
    integral_const_mul, hcov]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp
  ring

private theorem integral_mul_sum_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (a : ι₁ → ℝ) (b : ι₂ → ℝ) (z₁ : ι₁ → Ω → ℝ) (z₂ : ι₂ → Ω → ℝ)
    (hint : ∀ (i : ι₁) (j : ι₂), Integrable (fun ω ↦ z₁ i ω * z₂ j ω) μ)
    (horth : ∀ (i : ι₁) (j : ι₂), ∫ ω, z₁ i ω * z₂ j ω ∂μ = 0) :
    ∫ ω, (∑ i : ι₁, a i * z₁ i ω) * (∑ j : ι₂, b j * z₂ j ω) ∂μ = 0 := by
  have hpoint : ∀ ω : Ω,
      (∑ i : ι₁, a i * z₁ i ω) * (∑ j : ι₂, b j * z₂ j ω) =
        ∑ i : ι₁, ∑ j : ι₂, (a i * b j) * (z₁ i ω * z₂ j ω) := by
    intro ω
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  simp_rw [hpoint]
  rw [integral_sum μ Finset.univ _ (fun i _ ↦ integrable_sum μ Finset.univ _
    (fun j _ ↦ (hint i j).const_mul (a i * b j)))]
  simp_rw [integral_sum μ Finset.univ _ (fun j _ ↦ (hint _ j).const_mul _),
    integral_const_mul, horth, mul_zero, Finset.sum_const_zero]

private theorem integral_add_three {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f₁ f₂ f₃ : Ω → ℝ) (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) :
    (∫ ω, (f₁ ω + f₂ ω) + f₃ ω ∂μ) =
      (∫ ω, f₁ ω ∂μ) + (∫ ω, f₂ ω ∂μ) + (∫ ω, f₃ ω ∂μ) := by
  have h₁₂ : Integrable (fun ω ↦ f₁ ω + f₂ ω) μ := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂]

/-- Measure-theoretic derivation of the closed-form computation MSE from the expected squared
estimation error $\mathbb{E}[|r - \sum_{k=1}^K x_k|^2]$ under orthonormal sensor measurements
($\mathbb{E}[x_k x_j] = \delta_{kj}$), independent white Gaussian receiver noise components with
variance $\sigma^2 / 2$, and uncorrelated signal and noise. -/
theorem integral_sq_fcOutput_sub_sum_eq_cmse {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ) (g : Fin M → Fin 2 → ℝ)
    (b : Fin K → Fin M → Fin 2 → ℝ) (x : Fin K → Ω → ℝ) (n : Fin M → Fin 2 → Ω → ℝ)
    (hx_int : ∀ k j : Fin K, Integrable (fun ω ↦ x k ω * x j ω) μ)
    (hn_int : ∀ (m m' : Fin M) (i i' : Fin 2),
      Integrable (fun ω ↦ n m i ω * n m' i' ω) μ)
    (hxn_int : ∀ (k : Fin K) (m : Fin M) (i : Fin 2),
      Integrable (fun ω ↦ x k ω * n m i ω) μ)
    (hx_cov : ∀ k j : Fin K, ∫ ω, x k ω * x j ω ∂μ = if k = j then 1 else 0)
    (hn_cov : ∀ (m m' : Fin M) (i i' : Fin 2),
      ∫ ω, n m i ω * n m' i' ω ∂μ = if m = m' ∧ i = i' then σ ^ 2 / 2 else 0)
    (hxn_cov : ∀ (k : Fin K) (m : Fin M) (i : Fin 2),
      ∫ ω, x k ω * n m i ω ∂μ = 0) :
    ∫ ω, (fcOutput g (realChannelOutput h b (fun k ↦ x k ω) (fun m i ↦ n m i ω)) -
        ∑ k : Fin K, x k ω) ^ 2 ∂μ =
      cmse h σ g b := by
  let a : Fin K → ℝ := fun k ↦
    ∑ m : Fin M, dotProduct (g m) ((channelRealMatrix (h k m)).mulVec (b k m)) - 1
  let gFlat : Fin M × Fin 2 → ℝ := fun mi ↦ g mi.1 mi.2
  let nFlat : Fin M × Fin 2 → Ω → ℝ := fun mi ω ↦ n mi.1 mi.2 ω
  have hdecomp : ∀ ω : Ω,
      fcOutput g (realChannelOutput h b (fun k ↦ x k ω) (fun m i ↦ n m i ω)) -
          ∑ k : Fin K, x k ω =
        (∑ k : Fin K, a k * x k ω) + ∑ mi : Fin M × Fin 2, gFlat mi * nFlat mi ω := by
    intro ω
    rw [fcOutput_realChannelOutput_sub_sum]
    congr 1
    rw [Fintype.sum_prod_type]
    rfl
  simp_rw [hdecomp]
  have hsq : ∀ ω : Ω,
      ((∑ k : Fin K, a k * x k ω) + ∑ mi : Fin M × Fin 2, gFlat mi * nFlat mi ω) ^ 2 =
        ((∑ k : Fin K, a k * x k ω) ^ 2 +
          2 * ((∑ k : Fin K, a k * x k ω) * ∑ mi : Fin M × Fin 2, gFlat mi * nFlat mi ω)) +
        (∑ mi : Fin M × Fin 2, gFlat mi * nFlat mi ω) ^ 2 := by
    intro ω
    ring
  simp_rw [hsq]
  have hint_sig : Integrable (fun ω ↦ (∑ k : Fin K, a k * x k ω) ^ 2) μ := by
    have hpoint : (fun ω ↦ (∑ k : Fin K, a k * x k ω) ^ 2) =
        fun ω ↦ ∑ k : Fin K, ∑ j : Fin K, (a k * a j) * (x k ω * x j ω) := by
      ext ω
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpoint]
    exact integrable_sum μ Finset.univ _ fun k _ ↦
      integrable_sum μ Finset.univ _ fun j _ ↦ (hx_int k j).const_mul (a k * a j)
  have hint_cross : Integrable
      (fun ω ↦ (∑ k : Fin K, a k * x k ω) * ∑ mi : Fin M × Fin 2, gFlat mi * nFlat mi ω) μ := by
    have hpoint :
        (fun ω ↦ (∑ k : Fin K, a k * x k ω) * ∑ mi : Fin M × Fin 2, gFlat mi * nFlat mi ω) =
        fun ω ↦ ∑ k : Fin K, ∑ mi : Fin M × Fin 2,
          (a k * gFlat mi) * (x k ω * nFlat mi ω) := by
      ext ω
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun mi _ ↦ by ring
    rw [hpoint]
    exact integrable_sum μ Finset.univ _ fun k _ ↦
      integrable_sum μ Finset.univ _ fun mi _ ↦ (hxn_int k mi.1 mi.2).const_mul (a k * gFlat mi)
  have hint_noise :
      Integrable (fun ω ↦ (∑ mi : Fin M × Fin 2, gFlat mi * nFlat mi ω) ^ 2) μ := by
    have hpoint : (fun ω ↦ (∑ mi : Fin M × Fin 2, gFlat mi * nFlat mi ω) ^ 2) =
        fun ω ↦ ∑ mi : Fin M × Fin 2, ∑ mj : Fin M × Fin 2,
          (gFlat mi * gFlat mj) * (nFlat mi ω * nFlat mj ω) := by
      ext ω
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun mi _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun mj _ ↦ by ring
    rw [hpoint]
    exact integrable_sum μ Finset.univ _ fun mi _ ↦
      integrable_sum μ Finset.univ _ fun mj _ ↦
        (hn_int mi.1 mj.1 mi.2 mj.2).const_mul (gFlat mi * gFlat mj)
  rw [integral_add_three μ _ _ _ hint_sig (hint_cross.const_mul 2) hint_noise, integral_const_mul]
  have hsig_val : ∫ ω, (∑ k : Fin K, a k * x k ω) ^ 2 ∂μ = ∑ k : Fin K, (a k) ^ 2 := by
    rw [integral_sq_sum_orthonormal μ a x 1 hx_int hx_cov, one_mul]
  have hcross_val :
      ∫ ω, (∑ k : Fin K, a k * x k ω) * ∑ mi : Fin M × Fin 2, gFlat mi * nFlat mi ω ∂μ = 0 := by
    exact integral_mul_sum_zero μ a gFlat x nFlat
      (fun k mi ↦ hxn_int k mi.1 mi.2) (fun k mi ↦ hxn_cov k mi.1 mi.2)
  have hnoise_cov : ∀ mi mj : Fin M × Fin 2,
      ∫ ω, nFlat mi ω * nFlat mj ω ∂μ = if mi = mj then σ ^ 2 / 2 else 0 := by
    intro mi mj
    rw [hn_cov mi.1 mj.1 mi.2 mj.2]
    simp [Prod.ext_iff]
  have hnoise_val :
      ∫ ω, (∑ mi : Fin M × Fin 2, gFlat mi * nFlat mi ω) ^ 2 ∂μ =
        (1 / 2 : ℝ) * σ ^ 2 * ∑ m : Fin M, dotProduct (g m) (g m) := by
    rw [integral_sq_sum_orthonormal μ gFlat nFlat (σ ^ 2 / 2)
      (fun mi mj ↦ hn_int mi.1 mj.1 mi.2 mj.2) hnoise_cov]
    rw [Fintype.sum_prod_type]
    have hsum : (∑ m : Fin M, ∑ i : Fin 2, (gFlat (m, i)) ^ 2) =
        ∑ m : Fin M, dotProduct (g m) (g m) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [gFlat, dotProduct, Fin.sum_univ_two, sq]
    rw [hsum]
    ring
  rw [hsig_val, hcross_val, hnoise_val, mul_zero, add_zero]
  rfl

/-! ### Stacked $2M$-Dimensional Vector and Matrix Representation -/

/-- Stacked $2M$-dimensional vector
$\mathbf{v} = [\mathbf{v}_1^\top, \dots, \mathbf{v}_M^\top]^\top$ indexed by `Fin M × Fin 2`. -/
def stackVec {M : ℕ} (v : Fin M → Fin 2 → ℝ) : Fin M × Fin 2 → ℝ :=
  fun mi ↦ v mi.1 mi.2

/-- Unfolding lemma for `stackVec`. -/
theorem stackVec_def {M : ℕ} (v : Fin M → Fin 2 → ℝ) :
    stackVec v = fun mi ↦ v mi.1 mi.2 :=
  rfl

/-- Coordinate access for `stackVec`. -/
@[simp, grind =]
theorem stackVec_apply {M : ℕ} (v : Fin M → Fin 2 → ℝ) (mi : Fin M × Fin 2) :
    stackVec v mi = v mi.1 mi.2 :=
  rfl

/-- Inverse operation unstacking a `Fin M × Fin 2 → ℝ` vector into an $M$-tuple of two-dimensional
real vectors. -/
def unstackVec {M : ℕ} (v : Fin M × Fin 2 → ℝ) : Fin M → Fin 2 → ℝ :=
  fun m i ↦ v (m, i)

/-- Unfolding lemma for `unstackVec`. -/
theorem unstackVec_def {M : ℕ} (v : Fin M × Fin 2 → ℝ) :
    unstackVec v = fun m i ↦ v (m, i) :=
  rfl

/-- Coordinate access for `unstackVec`. -/
@[simp, grind =]
theorem unstackVec_apply {M : ℕ} (v : Fin M × Fin 2 → ℝ) (m : Fin M) (i : Fin 2) :
    unstackVec v m i = v (m, i) :=
  rfl

/-- `unstackVec` is a left inverse of `stackVec`. -/
@[simp]
theorem unstackVec_stackVec {M : ℕ} (v : Fin M → Fin 2 → ℝ) :
    unstackVec (stackVec v) = v :=
  rfl

/-- `unstackVec` is a right inverse of `stackVec`. -/
@[simp]
theorem stackVec_unstackVec {M : ℕ} (v : Fin M × Fin 2 → ℝ) :
    stackVec (unstackVec v) = v :=
  rfl

/-- The Euclidean inner product of two stacked $2M$-dimensional vectors equals the sum of their
per-frequency inner products in $\mathbb{R}^2$. -/
theorem dotProduct_stackVec {M : ℕ} (u v : Fin M → Fin 2 → ℝ) :
    dotProduct (stackVec u) (stackVec v) = ∑ m : Fin M, dotProduct (u m) (v m) := by
  simp [dotProduct, Fintype.sum_prod_type]

/-- All-ones vector $\mathbf{1} \in \mathbb{R}^K$. -/
def onesVec (K : ℕ) : Fin K → ℝ :=
  fun _ ↦ 1

/-- Unfolding lemma for `onesVec`. -/
theorem onesVec_def (K : ℕ) :
    onesVec K = fun _ ↦ 1 :=
  rfl

/-- Each component of `onesVec K` is $1$. -/
@[simp, grind =]
theorem onesVec_apply {K : ℕ} (k : Fin K) :
    onesVec K k = 1 :=
  rfl

/-- The $2M \times K$ effective signal matrix $\mathbf{S}$ whose $(m, k)$-th $2 \times 1$ block
is $\mathbf{H}_{km} \mathbf{b}_{km}$. -/
def signalMatrix {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (b : Fin K → Fin M → Fin 2 → ℝ) : Matrix (Fin M × Fin 2) (Fin K) ℝ :=
  fun mi k ↦ (channelRealMatrix (h k mi.1)).mulVec (b k mi.1) mi.2

/-- Unfolding lemma for `signalMatrix`. -/
theorem signalMatrix_def {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (b : Fin K → Fin M → Fin 2 → ℝ) :
    signalMatrix h b = fun mi k ↦ (channelRealMatrix (h k mi.1)).mulVec (b k mi.1) mi.2 :=
  rfl

/-- Entry access for `signalMatrix`. -/
@[simp, grind =]
theorem signalMatrix_apply {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (b : Fin K → Fin M → Fin 2 → ℝ) (mi : Fin M × Fin 2) (k : Fin K) :
    signalMatrix h b mi k = (channelRealMatrix (h k mi.1)).mulVec (b k mi.1) mi.2 :=
  rfl

/-- The $k$-th entry of the row-vector product $\mathbf{g}^\top \mathbf{S}$ equals
$\sum_{m=1}^M \mathbf{g}_m^\top \mathbf{H}_{km} \mathbf{b}_{km}$. -/
theorem vecMul_stackVec_signalMatrix {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) (k : Fin K) :
    vecMul (stackVec g) (signalMatrix h b) k =
      ∑ m : Fin M, dotProduct (g m) ((channelRealMatrix (h k m)).mulVec (b k m)) := by
  simp [vecMul, dotProduct, Fintype.sum_prod_type]

/-- Matrix-form computation MSE
$(\mathbf{g}^\top \mathbf{S} - \mathbf{1}^\top)(\mathbf{g}^\top \mathbf{S} - \mathbf{1}^\top)^\top
+ \frac{1}{2} \sigma^2 \mathbf{g}^\top \mathbf{g}$ expressed in terms of the stacked
$2M$-dimensional receive scaling vector $\mathbf{g} \in \mathbb{R}^{2M}$ and the $2M \times K$
signal matrix $\mathbf{S}$. -/
noncomputable def matrixCmse {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M × Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) : ℝ :=
  dotProduct (vecMul g (signalMatrix h b) - onesVec K)
    (vecMul g (signalMatrix h b) - onesVec K) +
  (1 / 2 : ℝ) * σ ^ 2 * dotProduct g g

/-- Unfolding lemma for `matrixCmse`. -/
theorem matrixCmse_def {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M × Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    matrixCmse h σ g b =
      dotProduct (vecMul g (signalMatrix h b) - onesVec K)
        (vecMul g (signalMatrix h b) - onesVec K) +
      (1 / 2 : ℝ) * σ ^ 2 * dotProduct g g :=
  rfl

/-- Equivalence between the summation form `cmse` and the stacked matrix form `matrixCmse`. -/
theorem cmse_eq_matrixCmse {K M : ℕ} (h : Fin K → Fin M → ℂ) (σ : ℝ)
    (g : Fin M → Fin 2 → ℝ) (b : Fin K → Fin M → Fin 2 → ℝ) :
    cmse h σ g b = matrixCmse h σ (stackVec g) b := by
  rw [cmse_def, matrixCmse_def, dotProduct_stackVec]
  congr 1
  change (∑ k : Fin K,
      (∑ m : Fin M, dotProduct (g m) ((channelRealMatrix (h k m)).mulVec (b k m)) - 1) ^ 2) =
    ∑ k : Fin K,
      (vecMul (stackVec g) (signalMatrix h b) k - onesVec K k) *
      (vecMul (stackVec g) (signalMatrix h b) k - onesVec K k)
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [vecMul_stackVec_signalMatrix, onesVec_apply, sq]

/-- Stacked $2M$-dimensional effective channel vector
$\mathbf{h}_k = [(\mathbf{H}_{k1}^\top \mathbf{g}_1)^\top, \dots,
(\mathbf{H}_{kM}^\top \mathbf{g}_M)^\top]^\top$ for sensor $k$ given receive scaling vectors
$\mathbf{g}_1, \dots, \mathbf{g}_M$. -/
def effectiveChannelVec {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (k : Fin K) : Fin M × Fin 2 → ℝ :=
  stackVec (fun m ↦ (channelRealMatrix (h k m))ᵀ.mulVec (g m))

/-- Unfolding lemma for `effectiveChannelVec`. -/
theorem effectiveChannelVec_def {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (k : Fin K) :
    effectiveChannelVec h g k =
      stackVec (fun m ↦ (channelRealMatrix (h k m))ᵀ.mulVec (g m)) :=
  rfl

/-- The inner product $\mathbf{h}_k^\top \mathbf{b}_k$ between the stacked effective channel vector
and sensor $k$'s stacked transmit scaling vector equals
$\sum_{m=1}^M \mathbf{g}_m^\top \mathbf{H}_{km} \mathbf{b}_{km}$. -/
theorem dotProduct_effectiveChannelVec {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (k : Fin K) (bk : Fin M → Fin 2 → ℝ) :
    dotProduct (effectiveChannelVec h g k) (stackVec bk) =
      ∑ m : Fin M, dotProduct (g m) ((channelRealMatrix (h k m)).mulVec (bk m)) := by
  rw [effectiveChannelVec_def, dotProduct_stackVec]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- The per-sensor objective $L_k(\mathbf{b}_k)$ equals $(\mathbf{h}_k^\top \mathbf{b}_k - 1)^2$
in terms of the stacked effective channel vector $\mathbf{h}_k$ and stacked transmit scaling vector
$\mathbf{b}_k$. -/
theorem sensorLoss_eq_sq_dotProduct_effectiveChannelVec {K M : ℕ} (h : Fin K → Fin M → ℂ)
    (g : Fin M → Fin 2 → ℝ) (k : Fin K) (bk : Fin M → Fin 2 → ℝ) :
    sensorLoss h g k bk =
      (dotProduct (effectiveChannelVec h g k) (stackVec bk) - 1) ^ 2 := by
  rw [sensorLoss_def, dotProduct_effectiveChannelVec]

end Papers.arxiv_2106_02243
