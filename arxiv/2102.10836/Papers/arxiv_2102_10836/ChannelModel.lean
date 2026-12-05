module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Zhang, Aidin Ferdowsi, Walid Saad,
   "Distributed Generative Adversarial Networks for mmWaveChannel Modeling in Wireless UAV
   Networks", arXiv:2102.10836 (v1), https://arxiv.org/abs/2102.10836. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Millimeter-Wave MIMO Channel Model, Kronecker Vectorization, and Pilot Channel Estimation

This module formalizes Section II (``) of `arXiv:2102.10836v1`, covering the
air-to-ground (A2G) millimeter-wave (mmWave) multiple-input multiple-output (MIMO) channel model,
uniform linear antenna array (ULA) steering vectors, pilot transmission and Kronecker-product
vectorization identities, and downlink complex channel gain estimation:

1. **Uniform linear array steering vectors and MIMO channel matrices (Section II-A)**:
   - `steeringVec`: the $M \times 1$ ULA steering column matrix
     $\boldsymbol{a}(\phi) = [1, e^{j \frac{\pi}{\lambda} \sin \phi}, \dots,
     e^{j (M - 1) \frac{\pi}{\lambda} \sin \phi}]^T \in \mathbb{C}^{M \times 1}$, with unit-modulus
     entries and squared Euclidean norm $\boldsymbol{a}(\phi)^H \boldsymbol{a}(\phi) = M$;
   - `multipathChannelMatrix`: the $K$-path MIMO channel matrix
     $\boldsymbol{H} = \sum_{k=1}^K \alpha_k \boldsymbol{a}_r(\phi_k^r)
     \boldsymbol{a}_t^H(\phi_k^t) \in \mathbb{C}^{N \times M}$;
   - `a2gChannelMatrix`: the single-path A2G channel matrix
     $\boldsymbol{H}(\boldsymbol{x}, \boldsymbol{y}, t) =
     \alpha(\boldsymbol{x}, \boldsymbol{y}, t) \boldsymbol{a}_r(\boldsymbol{x}, \boldsymbol{y})
     \boldsymbol{a}_t^H(\boldsymbol{x}, \boldsymbol{y})$, agreeing with the $K = 1$ multipath model
     and satisfying $\boldsymbol{H} = 0 \iff \|\alpha\| = 0$ (NLOS regime) and
     $\boldsymbol{H} \ne 0 \iff 0 < \|\alpha\|$ (LOS regime for $M, N \ge 1$).
2. **Pilot signal reception, Kronecker vectorization, and channel estimation (Section II-B)**:
   - `receivedPilot` (``, Eq. (1)): the received scalar pilot signal
     $r = \sqrt{P} \boldsymbol{q}^H \boldsymbol{H} \boldsymbol{w} +
     \boldsymbol{q}^H \boldsymbol{n}$;
   - `vecMatrix` and `conjMatrix`: column-major vectorization $\mathrm{vec}(\boldsymbol{H}) \in
     \mathbb{C}^{(M \times N) \times 1}$ and elementwise complex conjugation $\boldsymbol{a}_t^*$,
     proving the fundamental bilinear Kronecker identity
     $\boldsymbol{q}^H \boldsymbol{H} \boldsymbol{w} =
     (\boldsymbol{w}^T \otimes \boldsymbol{q}^H) \mathrm{vec}(\boldsymbol{H})$ and the rank-1
     vectorization identity $\mathrm{vec}(\alpha \boldsymbol{a}_r \boldsymbol{a}_t^H) =
     \alpha (\boldsymbol{a}_t^* \otimes \boldsymbol{a}_r)$;
   - `pilotBeta` and Eq. (2): the effective pilot gain
     $\beta = \sqrt{P} (\boldsymbol{w}^T \otimes \boldsymbol{q}^H)
     (\boldsymbol{a}_t^* \otimes \boldsymbol{a}_r) =
     \sqrt{P} (\boldsymbol{q}^H \boldsymbol{a}_r)(\boldsymbol{a}_t^H \boldsymbol{w})$,
     the three-step derivation of Eq. (2)
     $r = \sqrt{P}(\boldsymbol{w}^T \otimes \boldsymbol{q}^H)\mathrm{vec}(\boldsymbol{H}) +
     \boldsymbol{q}^H \boldsymbol{n} = \beta \alpha(\boldsymbol{x}, \boldsymbol{y}, t) +
     \boldsymbol{q}^H \boldsymbol{n}$, and non-vanishing $\beta \ne 0$ under matched beamforming;
   - `estimatedGain` and `estimationError` (Eq. (3)): the channel gain estimator
     $\tilde{\alpha} = r \beta^{-1} = \alpha(\boldsymbol{x}, \boldsymbol{y}, t) + \tilde{n}$ with
     $\tilde{n} = (\boldsymbol{q}^H \boldsymbol{n}) \beta^{-1}$ whenever $\beta \ne 0$.

## Main declarations

- `Papers.arxiv_2102_10836.steeringVec`
- `Papers.arxiv_2102_10836.multipathChannelMatrix`
- `Papers.arxiv_2102_10836.a2gChannelMatrix`
- `Papers.arxiv_2102_10836.receivedPilot`
- `Papers.arxiv_2102_10836.vecMatrix`
- `Papers.arxiv_2102_10836.conjMatrix`
- `Papers.arxiv_2102_10836.pilotBeta`
- `Papers.arxiv_2102_10836.conjTranspose_mul_mul_eq_kronecker_mul_vecMatrix`
- `Papers.arxiv_2102_10836.vecMatrix_a2gChannelMatrix`
- `Papers.arxiv_2102_10836.receivedPilot_eq_kronecker_vec`
- `Papers.arxiv_2102_10836.receivedPilot_a2g_eq_kronecker`
- `Papers.arxiv_2102_10836.receivedPilot_a2g_eq_pilotBeta_mul`
- `Papers.arxiv_2102_10836.estimatedGain`
- `Papers.arxiv_2102_10836.estimationError`
- `Papers.arxiv_2102_10836.estimatedGain_a2g_eq_add_estimationError`

## Source correspondence

- `UAV_channelMap_Distributed_GAN.tex`:
  - Section II-A (``, lines 167–190): `steeringVec`, `multipathChannelMatrix`,
    `a2gChannelMatrix`, `a2gChannelMatrix_eq_zero_iff_norm_eq_zero`,
    `a2gChannelMatrix_ne_zero_iff_norm_pos`.
  - Section II-B (``, Eq. (1), lines 193–197): `receivedPilot`.
  - Section II-B (Eq. (2), lines 198–207): `vecMatrix`, `conjMatrix`, `pilotBeta`,
    `conjTranspose_mul_mul_eq_kronecker_mul_vecMatrix`, `vecMatrix_a2gChannelMatrix`,
    `pilotBeta_eq_inner_mul`, `receivedPilot_eq_kronecker_vec`, `receivedPilot_a2g_eq_kronecker`,
    `receivedPilot_a2g_eq_pilotBeta_mul`.
  - Section II-B (Eq. (3), lines 210–218): `estimatedGain`, `estimationError`,
    `estimatedGain_a2g_eq_add_estimationError`, `ChannelSample`, `mkChannelSample`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_10836

open Complex Matrix
open scoped ComplexOrder Matrix Kronecker

/-! ### Section II-A: Uniform Linear Array Steering Vectors and MIMO Channel Matrices -/

section ChannelModel

/-- The uniform linear antenna array (ULA) steering vector
$\boldsymbol{a}(\phi) = [1, e^{j \frac{\pi}{\lambda} \sin \phi}, \dots,
e^{j (L - 1) \frac{\pi}{\lambda} \sin \phi}]^T \in \mathbb{C}^{L \times 1}$ for an array of $L$
antennas at carrier wavelength $\lambda$ and steering angle $\phi$. -/
noncomputable def steeringVec (L : ℕ) (wavelength phi : ℝ) : Matrix (Fin L) (Fin 1) ℂ :=
  Matrix.of fun m _ ↦
    Complex.exp (Complex.I * (((m.val : ℝ) * (Real.pi / wavelength) * Real.sin phi : ℝ) : ℂ))

/-- Definitional unfolding of `steeringVec`. -/
lemma steeringVec_def (L : ℕ) (wavelength phi : ℝ) :
    steeringVec L wavelength phi =
      Matrix.of fun m _ ↦
        Complex.exp
          (Complex.I * (((m.val : ℝ) * (Real.pi / wavelength) * Real.sin phi : ℝ) : ℂ)) := by
  rfl

/-- Entry evaluation of `steeringVec`. -/
@[simp, grind =]
theorem steeringVec_apply (L : ℕ) (wavelength phi : ℝ) (m : Fin L) (c : Fin 1) :
    steeringVec L wavelength phi m c =
      Complex.exp
        (Complex.I * (((m.val : ℝ) * (Real.pi / wavelength) * Real.sin phi : ℝ) : ℂ)) := by
  rfl

/-- The initial antenna element ($m = 0$) of any ULA steering vector has response $1$. -/
theorem steeringVec_zero {L : ℕ} [NeZero L] (wavelength phi : ℝ) (c : Fin 1) :
    steeringVec L wavelength phi 0 c = 1 := by
  simp [steeringVec_apply]

/-- Every entry of a ULA steering vector has unit complex modulus. -/
theorem norm_steeringVec_apply (L : ℕ) (wavelength phi : ℝ) (m : Fin L) (c : Fin 1) :
    ‖steeringVec L wavelength phi m c‖ = 1 := by
  rw [steeringVec_apply, mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I ((m.val : ℝ) * (Real.pi / wavelength) * Real.sin phi)

/-- For any entry of a ULA steering vector, multiplying its conjugate by itself yields $1$. -/
theorem star_mul_self_steeringVec_apply (L : ℕ) (wavelength phi : ℝ) (m : Fin L) (c : Fin 1) :
    star (steeringVec L wavelength phi m c) * steeringVec L wavelength phi m c = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj', norm_steeringVec_apply]
  norm_num

/-- The Hermitian inner product $\boldsymbol{a}(\phi)^H \boldsymbol{a}(\phi)$ of an $L$-antenna ULA
steering vector with itself has $(0, 0)$ entry equal to $(L : \mathbb{C})$. -/
@[simp]
theorem conjTranspose_mul_steeringVec_self (L : ℕ) (wavelength phi : ℝ) :
    ((steeringVec L wavelength phi)ᴴ * steeringVec L wavelength phi) 0 0 = (L : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul_self_steeringVec_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The $K$-path mmWave MIMO channel matrix
$\boldsymbol{H} = \sum_{k=1}^K \alpha_k \boldsymbol{a}_r(\phi_k^r)
\boldsymbol{a}_t^H(\phi_k^t) \in \mathbb{C}^{N \times M}$ for $M$ transmit antennas and $N$
receive antennas. -/
noncomputable def multipathChannelMatrix (M N K : ℕ) (wavelength : ℝ) (alpha : Fin K → ℂ)
    (phiR phiT : Fin K → ℝ) : Matrix (Fin N) (Fin M) ℂ :=
  ∑ k : Fin K, alpha k • (steeringVec N wavelength (phiR k) * (steeringVec M wavelength (phiT k))ᴴ)

/-- Definitional unfolding of `multipathChannelMatrix`. -/
lemma multipathChannelMatrix_def (M N K : ℕ) (wavelength : ℝ) (alpha : Fin K → ℂ)
    (phiR phiT : Fin K → ℝ) :
    multipathChannelMatrix M N K wavelength alpha phiR phiT =
      ∑ k : Fin K,
        alpha k • (steeringVec N wavelength (phiR k) * (steeringVec M wavelength (phiT k))ᴴ) := by
  rfl

/-- Matrix entry evaluation of `multipathChannelMatrix`. -/
theorem multipathChannelMatrix_apply (M N K : ℕ) (wavelength : ℝ) (alpha : Fin K → ℂ)
    (phiR phiT : Fin K → ℝ) (n : Fin N) (m : Fin M) :
    multipathChannelMatrix M N K wavelength alpha phiR phiT n m =
      ∑ k : Fin K,
        alpha k * (steeringVec N wavelength (phiR k) n 0 *
          star (steeringVec M wavelength (phiT k) m 0)) := by
  simp [multipathChannelMatrix_def, Matrix.sum_apply, Matrix.mul_apply]

/-- The single-path air-to-ground (A2G) mmWave MIMO channel matrix
$\boldsymbol{H}(\boldsymbol{x}, \boldsymbol{y}, t) =
\alpha(\boldsymbol{x}, \boldsymbol{y}, t) \boldsymbol{a}_r(\boldsymbol{x}, \boldsymbol{y})
\boldsymbol{a}_t^H(\boldsymbol{x}, \boldsymbol{y}) \in \mathbb{C}^{N \times M}$ determined by the
complex path gain $\alpha$ and the receive/transmit steering vectors $\boldsymbol{a}_r$ and
$\boldsymbol{a}_t$. -/
def a2gChannelMatrix {M N : ℕ} (alpha : ℂ) (aR : Matrix (Fin N) (Fin 1) ℂ)
    (aT : Matrix (Fin M) (Fin 1) ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  alpha • (aR * aTᴴ)

/-- Definitional unfolding of `a2gChannelMatrix`. -/
lemma a2gChannelMatrix_def {M N : ℕ} (alpha : ℂ) (aR : Matrix (Fin N) (Fin 1) ℂ)
    (aT : Matrix (Fin M) (Fin 1) ℂ) :
    a2gChannelMatrix alpha aR aT = alpha • (aR * aTᴴ) := by
  rfl

/-- Matrix entry evaluation of `a2gChannelMatrix`. -/
@[simp, grind =]
theorem a2gChannelMatrix_apply {M N : ℕ} (alpha : ℂ) (aR : Matrix (Fin N) (Fin 1) ℂ)
    (aT : Matrix (Fin M) (Fin 1) ℂ) (n : Fin N) (m : Fin M) :
    a2gChannelMatrix alpha aR aT n m = alpha * (aR n 0 * star (aT m 0)) := by
  simp [a2gChannelMatrix_def, Matrix.mul_apply]

/-- For $K = 1$ (single-path line-of-sight propagation), `multipathChannelMatrix` reduces to
`a2gChannelMatrix`. -/
theorem multipathChannelMatrix_one (M N : ℕ) (wavelength : ℝ) (alpha : Fin 1 → ℂ)
    (phiR phiT : Fin 1 → ℝ) :
    multipathChannelMatrix M N 1 wavelength alpha phiR phiT =
      a2gChannelMatrix (alpha 0) (steeringVec N wavelength (phiR 0))
        (steeringVec M wavelength (phiT 0)) := by
  simp [multipathChannelMatrix_def, a2gChannelMatrix_def]

/-- For $K = 0$ (non-line-of-sight propagation with zero paths), `multipathChannelMatrix` is the
zero matrix. -/
@[simp]
theorem multipathChannelMatrix_zero (M N : ℕ) (wavelength : ℝ) (alpha : Fin 0 → ℂ)
    (phiR phiT : Fin 0 → ℝ) :
    multipathChannelMatrix M N 0 wavelength alpha phiR phiT = 0 := by
  simp [multipathChannelMatrix_def]

/-- In a system with $M, N \ge 1$ antennas using ULA steering vectors, the A2G channel matrix
vanishes if and only if the complex path gain satisfies $\|\alpha\| = 0$ (the NLOS regime
$|\alpha_{\mathrm{NLOS}}| = 0$). -/
theorem a2gChannelMatrix_eq_zero_iff_norm_eq_zero {M N : ℕ} [NeZero M] [NeZero N]
    (alpha : ℂ) (wavelength phiR phiT : ℝ) :
    a2gChannelMatrix alpha (steeringVec N wavelength phiR) (steeringVec M wavelength phiT) = 0 ↔
      ‖alpha‖ = 0 := by
  rw [norm_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [a2gChannelMatrix_def, h]⟩
  have h00 := congrFun (congrFun h 0) 0
  simpa [a2gChannelMatrix_apply] using h00

/-- In a system with $M, N \ge 1$ antennas using ULA steering vectors, the A2G channel matrix is
nonzero if and only if the complex path gain satisfies $0 < \|\alpha\|$ (the LOS regime
$|\alpha_{\mathrm{LOS}}| > 0$). -/
theorem a2gChannelMatrix_ne_zero_iff_norm_pos {M N : ℕ} [NeZero M] [NeZero N]
    (alpha : ℂ) (wavelength phiR phiT : ℝ) :
    a2gChannelMatrix alpha (steeringVec N wavelength phiR) (steeringVec M wavelength phiT) ≠ 0 ↔
      0 < ‖alpha‖ := by
  rw [ne_eq, a2gChannelMatrix_eq_zero_iff_norm_eq_zero, norm_eq_zero, ← ne_eq, ← norm_pos_iff]

end ChannelModel

/-! ### Section II-B: Pilot Reception, Kronecker Vectorization, and Channel Gain Estimation -/

section ChannelEstimation

/-- The scalar received pilot signal $r = \sqrt{P} \boldsymbol{q}^H \boldsymbol{H} \boldsymbol{w} +
\boldsymbol{q}^H \boldsymbol{n} \in \mathbb{C}$ (``, Eq. (1)), where $P$ is the
pilot signal power, $\boldsymbol{H} \in \mathbb{C}^{N \times M}$ is the MIMO channel matrix,
$\boldsymbol{w} \in \mathbb{C}^{M \times 1}$ is the transmit beamforming vector,
$\boldsymbol{q} \in \mathbb{C}^{N \times 1}$ is the receive combining vector, and
$\boldsymbol{n} \in \mathbb{C}^{N \times 1}$ is the receiver noise vector. -/
noncomputable def receivedPilot {M N : ℕ} (P : ℝ) (q : Matrix (Fin N) (Fin 1) ℂ)
    (H : Matrix (Fin N) (Fin M) ℂ) (w : Matrix (Fin M) (Fin 1) ℂ)
    (n : Matrix (Fin N) (Fin 1) ℂ) : ℂ :=
  ((Real.sqrt P : ℂ) • (qᴴ * H * w) + qᴴ * n) 0 0

/-- Definitional unfolding of `receivedPilot`. -/
lemma receivedPilot_def {M N : ℕ} (P : ℝ) (q : Matrix (Fin N) (Fin 1) ℂ)
    (H : Matrix (Fin N) (Fin M) ℂ) (w : Matrix (Fin M) (Fin 1) ℂ)
    (n : Matrix (Fin N) (Fin 1) ℂ) :
    receivedPilot P q H w n = (((Real.sqrt P : ℂ) • (qᴴ * H * w) + qᴴ * n) 0 0) := by
  rfl

/-- Column-major vectorization $\mathrm{vec}(\boldsymbol{H}) \in \mathbb{C}^{(M \times N) \times 1}$
of a matrix $\boldsymbol{H} \in \mathbb{C}^{N \times M}$, indexing column $m \in \mathrm{Fin}\ M$
first and row $n \in \mathrm{Fin}\ N$ second to match $(\boldsymbol{w}^T \otimes \boldsymbol{q}^H)
\mathrm{vec}(\boldsymbol{H})$ in Eq. (2). -/
def vecMatrix {M N : ℕ} (H : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin M × Fin N) (Fin 1) ℂ :=
  Matrix.of fun p _ ↦ H p.2 p.1

/-- Definitional unfolding of `vecMatrix`. -/
lemma vecMatrix_def {M N : ℕ} (H : Matrix (Fin N) (Fin M) ℂ) :
    vecMatrix H = Matrix.of fun p _ ↦ H p.2 p.1 := by
  rfl

/-- Entry evaluation of `vecMatrix`. -/
@[simp, grind =]
theorem vecMatrix_apply {M N : ℕ} (H : Matrix (Fin N) (Fin M) ℂ)
    (p : Fin M × Fin N) (c : Fin 1) :
    vecMatrix H p c = H p.2 p.1 := by
  rfl

/-- Elementwise complex conjugate $\boldsymbol{A}^*$ of a complex matrix $\boldsymbol{A}$. -/
def conjMatrix {I J : Type*} (A : Matrix I J ℂ) : Matrix I J ℂ :=
  A.map star

/-- Definitional unfolding of `conjMatrix`. -/
lemma conjMatrix_def {I J : Type*} (A : Matrix I J ℂ) :
    conjMatrix A = A.map star := by
  rfl

/-- Entry evaluation of `conjMatrix`. -/
@[simp, grind =]
theorem conjMatrix_apply {I J : Type*} (A : Matrix I J ℂ) (i : I) (j : J) :
    conjMatrix A i j = star (A i j) := by
  rfl

/-- **Bilinear Kronecker-vectorization identity (Eq. (2), line 1)**:
for any $\boldsymbol{H} \in \mathbb{C}^{N \times M}$, $\boldsymbol{w} \in \mathbb{C}^{M \times 1}$,
and $\boldsymbol{q} \in \mathbb{C}^{N \times 1}$,
$\boldsymbol{q}^H \boldsymbol{H} \boldsymbol{w} =
(\boldsymbol{w}^T \otimes_K \boldsymbol{q}^H) \mathrm{vec}(\boldsymbol{H})$ (where we reindex the
unit row index $\mathrm{Fin}\ 1 \times \mathrm{Fin}\ 1 \simeq \mathrm{Fin}\ 1$ at entry $(0, 0)$).
-/
theorem conjTranspose_mul_mul_eq_kronecker_mul_vecMatrix {M N : ℕ}
    (q : Matrix (Fin N) (Fin 1) ℂ) (H : Matrix (Fin N) (Fin M) ℂ)
    (w : Matrix (Fin M) (Fin 1) ℂ) :
    (qᴴ * H * w) 0 0 = ((wᵀ ⊗ₖ qᴴ) * vecMatrix H) (0, 0) 0 := by
  conv_lhs => rw [Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.kroneckerMap_apply, vecMatrix_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- **Rank-1 outer-product vectorization identity (Eq. (2), line 2)**:
for the single-path A2G channel matrix
$\boldsymbol{H} = \alpha \boldsymbol{a}_r \boldsymbol{a}_t^H$, its column-major vectorization
satisfies $\mathrm{vec}(\alpha \boldsymbol{a}_r \boldsymbol{a}_t^H)_{(m, n), 0} =
\alpha (\boldsymbol{a}_t^* \otimes_K \boldsymbol{a}_r)_{(m, n), (0, 0)}$. -/
theorem vecMatrix_a2gChannelMatrix {M N : ℕ} (alpha : ℂ)
    (aR : Matrix (Fin N) (Fin 1) ℂ) (aT : Matrix (Fin M) (Fin 1) ℂ)
    (p : Fin M × Fin N) :
    vecMatrix (a2gChannelMatrix alpha aR aT) p 0 =
      ((conjMatrix aT ⊗ₖ aR) p (0, 0)) * alpha := by
  simp only [vecMatrix_apply, a2gChannelMatrix_apply, Matrix.kroneckerMap_apply, conjMatrix_apply]
  ring

/-- The effective scalar complex gain
$\beta = \sqrt{P} (\boldsymbol{w}^T \otimes \boldsymbol{q}^H)
(\boldsymbol{a}_t^* \otimes \boldsymbol{a}_r) \in \mathbb{C}$ from Eq. (2). -/
noncomputable def pilotBeta {M N : ℕ} (P : ℝ) (w : Matrix (Fin M) (Fin 1) ℂ)
    (q : Matrix (Fin N) (Fin 1) ℂ) (aT : Matrix (Fin M) (Fin 1) ℂ)
    (aR : Matrix (Fin N) (Fin 1) ℂ) : ℂ :=
  (Real.sqrt P : ℂ) * (((wᵀ ⊗ₖ qᴴ) * (conjMatrix aT ⊗ₖ aR)) (0, 0) (0, 0))

/-- Definitional unfolding of `pilotBeta`. -/
lemma pilotBeta_def {M N : ℕ} (P : ℝ) (w : Matrix (Fin M) (Fin 1) ℂ)
    (q : Matrix (Fin N) (Fin 1) ℂ) (aT : Matrix (Fin M) (Fin 1) ℂ)
    (aR : Matrix (Fin N) (Fin 1) ℂ) :
    pilotBeta P w q aT aR =
      (Real.sqrt P : ℂ) * (((wᵀ ⊗ₖ qᴴ) * (conjMatrix aT ⊗ₖ aR)) (0, 0) (0, 0)) := by
  rfl

/-- **Factorization of the effective pilot gain $\beta$**:
$\beta = \sqrt{P} (\boldsymbol{q}^H \boldsymbol{a}_r)_{0,0}
(\boldsymbol{a}_t^H \boldsymbol{w})_{0,0}$. -/
theorem pilotBeta_eq_inner_mul {M N : ℕ} (P : ℝ) (w : Matrix (Fin M) (Fin 1) ℂ)
    (q : Matrix (Fin N) (Fin 1) ℂ) (aT : Matrix (Fin M) (Fin 1) ℂ)
    (aR : Matrix (Fin N) (Fin 1) ℂ) :
    pilotBeta P w q aT aR =
      (Real.sqrt P : ℂ) * ((qᴴ * aR) 0 0) * ((aTᴴ * w) 0 0) := by
  rw [pilotBeta_def, mul_assoc]
  congr 1
  conv_lhs => rw [Matrix.mul_apply, Fintype.sum_prod_type]
  conv_rhs => rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
    conjMatrix_apply]
  ring

/-- **Matched-filter non-vanishing of $\beta$**:
when the transmit beamformer $\boldsymbol{w} = \boldsymbol{a}_t(\phi^t)$ and receive combiner
$\boldsymbol{q} = \boldsymbol{a}_r(\phi^r)$ are matched to the ULA steering vectors,
$\beta = \sqrt{P} \cdot N \cdot M$, which is strictly nonzero whenever $P > 0$ and $M, N \ge 1$. -/
theorem pilotBeta_matched_steeringVec {M N : ℕ} (P wavelength phiT phiR : ℝ) :
    pilotBeta P (steeringVec M wavelength phiT) (steeringVec N wavelength phiR)
        (steeringVec M wavelength phiT) (steeringVec N wavelength phiR) =
      (Real.sqrt P : ℂ) * (N : ℂ) * (M : ℂ) := by
  rw [pilotBeta_eq_inner_mul, conjTranspose_mul_steeringVec_self,
    conjTranspose_mul_steeringVec_self]

/-- Under matched ULA beamforming and combining with $P > 0$ and $M, N \ge 1$, the effective pilot
gain $\beta$ is nonzero. -/
theorem pilotBeta_matched_ne_zero {M N : ℕ} [NeZero M] [NeZero N] {P : ℝ} (hP : 0 < P)
    (wavelength phiT phiR : ℝ) :
    pilotBeta P (steeringVec M wavelength phiT) (steeringVec N wavelength phiR)
        (steeringVec M wavelength phiT) (steeringVec N wavelength phiR) ≠ 0 := by
  rw [pilotBeta_matched_steeringVec]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hP)
  · exact Nat.cast_ne_zero.mpr (NeZero.ne N)
  · exact Nat.cast_ne_zero.mpr (NeZero.ne M)

/-- **Equation (2), Step 1**: rewriting the received pilot signal in terms of the Kronecker product
$(\boldsymbol{w}^T \otimes \boldsymbol{q}^H)$ and $\mathrm{vec}(\boldsymbol{H})$,
$r = \sqrt{P} (\boldsymbol{w}^T \otimes \boldsymbol{q}^H) \mathrm{vec}(\boldsymbol{H}) +
\boldsymbol{q}^H \boldsymbol{n}$. -/
theorem receivedPilot_eq_kronecker_vec {M N : ℕ} (P : ℝ) (q : Matrix (Fin N) (Fin 1) ℂ)
    (H : Matrix (Fin N) (Fin M) ℂ) (w : Matrix (Fin M) (Fin 1) ℂ)
    (n : Matrix (Fin N) (Fin 1) ℂ) :
    receivedPilot P q H w n =
      (Real.sqrt P : ℂ) * (((wᵀ ⊗ₖ qᴴ) * vecMatrix H) (0, 0) 0) + (qᴴ * n) 0 0 := by
  rw [receivedPilot_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    conjTranspose_mul_mul_eq_kronecker_mul_vecMatrix]

/-- **Equation (2), Step 2**: for the single-path A2G channel
$\boldsymbol{H}(\boldsymbol{x}, \boldsymbol{y}, t) = \alpha \boldsymbol{a}_r \boldsymbol{a}_t^H$,
$r = \sqrt{P} (\boldsymbol{w}^T \otimes \boldsymbol{q}^H)
(\boldsymbol{a}_t^* \otimes \boldsymbol{a}_r) \alpha + \boldsymbol{q}^H \boldsymbol{n}$. -/
theorem receivedPilot_a2g_eq_kronecker {M N : ℕ} (P : ℝ) (alpha : ℂ)
    (q : Matrix (Fin N) (Fin 1) ℂ) (w : Matrix (Fin M) (Fin 1) ℂ)
    (aR : Matrix (Fin N) (Fin 1) ℂ) (aT : Matrix (Fin M) (Fin 1) ℂ)
    (n : Matrix (Fin N) (Fin 1) ℂ) :
    receivedPilot P q (a2gChannelMatrix alpha aR aT) w n =
      (Real.sqrt P : ℂ) * (((wᵀ ⊗ₖ qᴴ) * (conjMatrix aT ⊗ₖ aR)) (0, 0) (0, 0)) * alpha +
        (qᴴ * n) 0 0 := by
  rw [receivedPilot_eq_kronecker_vec, mul_assoc]
  congr 2
  calc
    ((wᵀ ⊗ₖ qᴴ) * vecMatrix (a2gChannelMatrix alpha aR aT)) (0, 0) 0
      = ∑ p : Fin M × Fin N,
          ((wᵀ ⊗ₖ qᴴ) (0, 0) p * (conjMatrix aT ⊗ₖ aR) p (0, 0)) * alpha := by
      simp only [Matrix.mul_apply, vecMatrix_a2gChannelMatrix, mul_assoc]
    _ = (((wᵀ ⊗ₖ qᴴ) * (conjMatrix aT ⊗ₖ aR)) (0, 0) (0, 0)) * alpha := by
      rw [← Finset.sum_mul, Matrix.mul_apply]

/-- **Equation (2), Step 3**: for the single-path A2G channel
$\boldsymbol{H}(\boldsymbol{x}, \boldsymbol{y}, t) = \alpha \boldsymbol{a}_r \boldsymbol{a}_t^H$,
the received pilot signal equals $r = \beta \alpha + \boldsymbol{q}^H \boldsymbol{n}$. -/
theorem receivedPilot_a2g_eq_pilotBeta_mul {M N : ℕ} (P : ℝ) (alpha : ℂ)
    (q : Matrix (Fin N) (Fin 1) ℂ) (w : Matrix (Fin M) (Fin 1) ℂ)
    (aR : Matrix (Fin N) (Fin 1) ℂ) (aT : Matrix (Fin M) (Fin 1) ℂ)
    (n : Matrix (Fin N) (Fin 1) ℂ) :
    receivedPilot P q (a2gChannelMatrix alpha aR aT) w n =
      pilotBeta P w q aT aR * alpha + (qᴴ * n) 0 0 := by
  rw [receivedPilot_a2g_eq_kronecker, pilotBeta_def]

/-- The estimated complex downlink channel gain $\tilde{\alpha} = r \beta^{-1}$ (Eq. (3), LHS). -/
noncomputable def estimatedGain (r beta : ℂ) : ℂ :=
  r * beta⁻¹

/-- Definitional unfolding of `estimatedGain`. -/
lemma estimatedGain_def (r beta : ℂ) :
    estimatedGain r beta = r * beta⁻¹ := by
  rfl

/-- The complex channel estimation error $\tilde{n} = (\boldsymbol{q}^H \boldsymbol{n}) \beta^{-1}$
(Eq. (3), line 216). -/
noncomputable def estimationError {N : ℕ} (q n : Matrix (Fin N) (Fin 1) ℂ) (beta : ℂ) : ℂ :=
  ((qᴴ * n) 0 0) * beta⁻¹

/-- Definitional unfolding of `estimationError`. -/
lemma estimationError_def {N : ℕ} (q n : Matrix (Fin N) (Fin 1) ℂ) (beta : ℂ) :
    estimationError q n beta = ((qᴴ * n) 0 0) * beta⁻¹ := by
  rfl

/-- **Equation (3) (Channel gain estimation identity)**:
whenever the effective pilot gain $\beta$ is nonzero, the estimated channel gain
$\tilde{\alpha}(\boldsymbol{x}, \boldsymbol{y}, t) = r \beta^{-1}$ decomposes as
$\tilde{\alpha}(\boldsymbol{x}, \boldsymbol{y}, t) = \alpha(\boldsymbol{x}, \boldsymbol{y}, t) +
\tilde{n}$, where $\tilde{n} = (\boldsymbol{q}^H \boldsymbol{n}) \beta^{-1}$. -/
theorem estimatedGain_a2g_eq_add_estimationError {M N : ℕ} (P : ℝ) (alpha : ℂ)
    (q : Matrix (Fin N) (Fin 1) ℂ) (w : Matrix (Fin M) (Fin 1) ℂ)
    (aR : Matrix (Fin N) (Fin 1) ℂ) (aT : Matrix (Fin M) (Fin 1) ℂ)
    (n : Matrix (Fin N) (Fin 1) ℂ) (hbeta : pilotBeta P w q aT aR ≠ 0) :
    estimatedGain (receivedPilot P q (a2gChannelMatrix alpha aR aT) w n)
        (pilotBeta P w q aT aR) =
      alpha + estimationError q n (pilotBeta P w q aT aR) := by
  rw [estimatedGain_def, receivedPilot_a2g_eq_pilotBeta_mul, add_mul,
    mul_right_comm (pilotBeta P w q aT aR) alpha, mul_inv_cancel₀ hbeta, one_mul,
    estimationError_def]

/-- In the noiseless limit $\boldsymbol{n} = 0$, the estimation error vanishes
($\tilde{n} = 0$) and the estimator recovers the true complex channel gain
$\tilde{\alpha} = \alpha$ exactly whenever $\beta \ne 0$. -/
@[simp]
theorem estimatedGain_a2g_zero_noise {M N : ℕ} (P : ℝ) (alpha : ℂ)
    (q : Matrix (Fin N) (Fin 1) ℂ) (w : Matrix (Fin M) (Fin 1) ℂ)
    (aR : Matrix (Fin N) (Fin 1) ℂ) (aT : Matrix (Fin M) (Fin 1) ℂ)
    (hbeta : pilotBeta P w q aT aR ≠ 0) :
    estimatedGain (receivedPilot P q (a2gChannelMatrix alpha aR aT) w 0)
        (pilotBeta P w q aT aR) = alpha := by
  rw [estimatedGain_a2g_eq_add_estimationError P alpha q w aR aT 0 hbeta]
  simp [estimationError_def]

/-- A spatial-temporal channel measurement sample
$\boldsymbol{s}_n = (\boldsymbol{x}_n, \boldsymbol{y}_n, t_n, \tilde{\alpha}_n)$ collected by a UAV
(Section II-B, line 218), recording the UAV 3D coordinates $\boldsymbol{x}_n \in \mathbb{R}^3$,
the ground UE 3D coordinates $\boldsymbol{y}_n \in \mathbb{R}^3$, the service timestamp
$t_n \in \mathbb{R}$, and the estimated complex channel gain $\tilde{\alpha}_n \in \mathbb{C}$. -/
abbrev ChannelSample : Type :=
  EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) × ℝ × ℂ

/-- Construct a spatial-temporal channel sample
$\boldsymbol{s} = (\boldsymbol{x}, \boldsymbol{y}, t, \tilde{\alpha})$ from the pilot reception
model of Eqs. (1)–(3). -/
noncomputable def mkChannelSample {M N : ℕ} (x y : EuclideanSpace ℝ (Fin 3)) (t P : ℝ)
    (alpha : ℂ) (q : Matrix (Fin N) (Fin 1) ℂ) (w : Matrix (Fin M) (Fin 1) ℂ)
    (aR : Matrix (Fin N) (Fin 1) ℂ) (aT : Matrix (Fin M) (Fin 1) ℂ)
    (n : Matrix (Fin N) (Fin 1) ℂ) : ChannelSample :=
  (x, y, t,
    estimatedGain (receivedPilot P q (a2gChannelMatrix alpha aR aT) w n)
      (pilotBeta P w q aT aR))

/-- Definitional unfolding of `mkChannelSample`. -/
lemma mkChannelSample_def {M N : ℕ} (x y : EuclideanSpace ℝ (Fin 3)) (t P : ℝ)
    (alpha : ℂ) (q : Matrix (Fin N) (Fin 1) ℂ) (w : Matrix (Fin M) (Fin 1) ℂ)
    (aR : Matrix (Fin N) (Fin 1) ℂ) (aT : Matrix (Fin M) (Fin 1) ℂ)
    (n : Matrix (Fin N) (Fin 1) ℂ) :
    mkChannelSample x y t P alpha q w aR aT n =
      (x, y, t,
        estimatedGain (receivedPilot P q (a2gChannelMatrix alpha aR aT) w n)
          (pilotBeta P w q aT aR)) := by
  rfl

/-- Intended-domain non-vacuity witness for Section II: in a MIMO link with $M = 256$ UAV antennas
and $N = 64$ UE antennas (matching the simulation setup of Section V, line 483), pilot power
$P = 1$, and matched ULA beamforming, $\beta \ne 0$ and the channel gain estimator
$\tilde{\alpha}$ decomposes into $\alpha + \tilde{n}$. -/
theorem exists_mimo_channel_estimation_witness :
    ∃ (w : Matrix (Fin 256) (Fin 1) ℂ) (q : Matrix (Fin 64) (Fin 1) ℂ),
      pilotBeta 1 w q w q ≠ 0 ∧
      ∀ (alpha : ℂ) (n : Matrix (Fin 64) (Fin 1) ℂ),
        estimatedGain (receivedPilot 1 q (a2gChannelMatrix alpha q w) w n)
            (pilotBeta 1 w q w q) =
          alpha + estimationError q n (pilotBeta 1 w q w q) := by
  refine ⟨steeringVec 256 0.01 0, steeringVec 64 0.01 0, ?_, fun alpha n ↦ ?_⟩
  · exact pilotBeta_matched_ne_zero one_pos 0.01 0 0
  · exact estimatedGain_a2g_eq_add_estimationError 1 alpha _ _ _ _ n
      (pilotBeta_matched_ne_zero one_pos 0.01 0 0)

end ChannelEstimation

end Papers.arxiv_2102_10836
