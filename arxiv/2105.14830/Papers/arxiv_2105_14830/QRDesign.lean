module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Ding, H. Vincent Poor, "Advantages
   of NOMA for Multi-User BackCom Networks", arXiv:2105.14830 (v1),
   https://arxiv.org/abs/2105.14830. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MatrixQR
public import PaperLib.Analysis.SpecialFunctions.ExpScaledIntegral
public import PaperLib.Probability.Distributions.ComplexGaussianQuadratic
public import Papers.arxiv_2105_14830.SDMAModel
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Topology.Basic

import PaperLib.Analysis.Matrix.HermitianLogDet
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Low-Complexity QR-Based BackCom Design (Section 3.2, Lemma 1, and Remarks 4–5)

This module formalizes Section 3.2 (*Approach II - A Low-complexity QR Based Design*), Problem (P2),
Problem (P3), Lemma 1, Appendix A, Remark 4, Remark 5, and Section 5 QR reflection-coefficient
monotonicity of Zhiguo Ding and H. Vincent Poor, *"Advantages of NOMA for Multi-User BackCom
Networks"* (`arXiv:2105.14830v1`), under standard Lean axioms.

When the number of BackCom devices does not exceed the number of base-station antennas ($M \le N$),
a rectangular QR factorization $\tilde{\mathbf{H}} = \mathbf{Q}\mathbf{R}$ with unitary
$\mathbf{Q} \in \mathrm{U}(N)$ and rectangular upper-triangular $\mathbf{R}$ enables low-complexity
backward-substitution SIC detection without per-stage $N \times N$ matrix inversion, and permits
long-term reflection-coefficient optimization via a closed-form ergodic sum rate in terms of the
exponentially scaled exponential integral $\mathcal{E}(x) = e^{1/x} E_1(1/x)$.

## Main declarations

- **Rectangular QR detection & backward-substitution SIC**:
  `SDMABackComSystem.exists_qr_decomposition`, `SDMABackComSystem.qrDetectedObservation_eq`,
  `SDMABackComSystem.qrWhitenedNoise_covariance_eq_one`,
  `SDMABackComSystem.qrUpperTriangular_sic_residual`, `normSq_diag_eq_re_sq_of_nonneg`.
- **Instantaneous & ergodic QR rates, Problems (P2) & (P3)**:
  `SDMABackComSystem.qrDeviceRate`, `SDMABackComSystem.qrDeviceRate_def`,
  `SDMABackComSystem.qrDeviceRate_eq_re_sq`, `SDMABackComSystem.qrSumRate`,
  `SDMABackComSystem.qrSumRate_def`, `SDMABackComSystem.qrErgodicDeviceRate`,
  `SDMABackComSystem.qrErgodicDeviceRate_def`,
  `SDMABackComSystem.qrErgodicDeviceRate_eq_integral_Ioi_sub`,
  `SDMABackComSystem.qrErgodicSumRate`, `SDMABackComSystem.qrErgodicSumRate_def`,
  `SDMABackComSystem.qrProblemP3Objective`, `SDMABackComSystem.qrProblemP3Objective_def`,
  `SDMABackComSystem.qrErgodicSumRate_eq_logb_exp_mul_qrProblemP3Objective`,
  `SDMABackComSystem.integrable_qrDeviceRate_broadcast`,
  `SDMABackComSystem.integral_log_qrDeviceSNR_broadcast_eq`,
  `SDMABackComSystem.integral_qrDeviceRate_broadcast_eq`,
  `SDMABackComSystem.integral_qrSumRate_broadcast_eq`.
- **Appendix A calculus & Lemma 1 (concavity and attainment of Problem P3)**:
  `appendixA_u`, `appendixA_g`, `appendixA_firstDeriv_expScaledE1`,
  `appendixA_secondDeriv_expScaledE1`, `appendixA_secondDeriv_eq_mul_u`,
  `appendixA_hasDerivAt_u`, `appendixA_helper_g_nonneg`, `appendixA_u_nonpos`,
  `appendixA_secondDeriv_neg`, `SDMABackComSystem.concaveOn_qrProblemP3Objective`,
  `SDMABackComSystem.concaveOn_qrProblemP3Objective_feasible`,
  `SDMABackComSystem.concaveOn_qrErgodicDeviceRate`,
  `SDMABackComSystem.concaveOn_qrErgodicSumRate`,
  `SDMABackComSystem.concaveOn_qrErgodicSumRate_feasible`,
  `SDMABackComSystem.isMaxOn_expected_qrSumRate_iff_isMaxOn_qrProblemP3Objective`,
  `SDMABackComSystem.exists_isMaxOn_qrErgodicSumRate`.
- **Remark 4 (small-$x$ incomplete-gamma approximation & quantitative bounds)**:
  `expScaledE1_eq_exp_mul_upperIncompleteGamma`, `abs_expScaledE1_sub_self_le_sq`,
  `tendsto_expScaledE1_div_zero`, `remark4_smallX_approx_witness`.
- **Remark 5 & Section 5 (QR-SIC vs. MAC sum capacity, reflection monotonicity & overloading)**:
  `SDMABackComSystem.qrSumRate_mono_reflection`,
  `SDMABackComSystem.qrErgodicSumRate_mono_reflection`,
  `SDMABackComSystem.qrSumRate_le_macSumCapacity`,
  `SDMABackComSystem.integrable_macSumCapacity_broadcast`,
  `SDMABackComSystem.qrErgodicSumRate_le_ergodicMacSumCapacity`,
  `SDMABackComSystem.overloaded_matrix_ker_nontrivial`.

## Source correspondence

- `draft_single.tex` (`arXiv:2105.14830v1`, Sec. 3.2, Sec. 5,
  & App. A):
  - QR factorization $\tilde{\mathbf{H}} = \mathbf{Q}\mathbf{R}$:
    `SDMABackComSystem.exists_qr_decomposition`.
  - QR-detected model, Eq. (6) (``), and unitary noise covariance
    invariance (normalizing the typographical omission of `^H` on the second $\mathbf{Q}$ in
    Eq. (6)): `SDMABackComSystem.qrDetectedObservation_eq`,
    `SDMABackComSystem.qrWhitenedNoise_covariance_eq_one`.
  - Backward-substitution SIC cancellation and achievable rate $R_m$, Eq. (7):
    `SDMABackComSystem.qrUpperTriangular_sic_residual`, `normSq_diag_eq_re_sq_of_nonneg`,
    `SDMABackComSystem.qrDeviceRate`, `SDMABackComSystem.qrDeviceRate_eq_re_sq`,
    `SDMABackComSystem.qrSumRate`.
  - Ergodic QR sum rate $\bar{R}_{\mathrm{sum}}$, Eq. (8), Problem (P2) (``),
    closed-form expectation $\bar{R}_m = \log_b(e) f(P_0 R_{m,m}^2 \eta_m \|\mathbf{h}_m^T
    \mathbf{W}\|^2)$, Eqs. (9)–(13) (``–``, including the Hamdi integral
    representation in Eqs. (11)–(12)), and equivalence with Problem (P3) (``):
    `SDMABackComSystem.qrErgodicDeviceRate`,
    `SDMABackComSystem.qrErgodicDeviceRate_eq_integral_Ioi_sub`,
    `SDMABackComSystem.qrErgodicSumRate`, `SDMABackComSystem.qrProblemP3Objective`,
    `SDMABackComSystem.qrErgodicSumRate_eq_logb_exp_mul_qrProblemP3Objective`,
    `SDMABackComSystem.integrable_qrDeviceRate_broadcast`,
    `SDMABackComSystem.integral_log_qrDeviceSNR_broadcast_eq`,
    `SDMABackComSystem.integral_qrDeviceRate_broadcast_eq`,
    `SDMABackComSystem.integral_qrSumRate_broadcast_eq`,
    `SDMABackComSystem.isMaxOn_expected_qrSumRate_iff_isMaxOn_qrProblemP3Objective`.
  - Appendix A (``), Eqs. (21)–(25), and Lemma 1 (``):
    `appendixA_u`, `appendixA_g`, `appendixA_firstDeriv_expScaledE1`,
    `appendixA_secondDeriv_expScaledE1`, `appendixA_secondDeriv_eq_mul_u`,
    `appendixA_hasDerivAt_u`, `appendixA_helper_g_nonneg`, `appendixA_u_nonpos`,
    `appendixA_secondDeriv_neg`, `SDMABackComSystem.concaveOn_qrProblemP3Objective`,
    `SDMABackComSystem.concaveOn_qrProblemP3Objective_feasible`,
    `SDMABackComSystem.concaveOn_qrErgodicDeviceRate`,
    `SDMABackComSystem.concaveOn_qrErgodicSumRate`,
    `SDMABackComSystem.concaveOn_qrErgodicSumRate_feasible`,
    `SDMABackComSystem.exists_isMaxOn_qrErgodicSumRate`.
  - Remark 4 (incomplete-gamma small-$x$ approximation $f(x) = e^{1/x}\Gamma(0, 1/x) \approx x$
    and numerical evaluation near $x = 0.0013$, $1/x = 750$, Eqs. (14)–(15), normalizing the stray
    minus sign in the display $-e^{1/x}\Gamma(0, 1/x)$):
    `expScaledE1_eq_exp_mul_upperIncompleteGamma`, `abs_expScaledE1_sub_self_le_sq`,
    `tendsto_expScaledE1_div_zero`, `remark4_smallX_approx_witness`.
  - Remark 5 & Section 5 (QR-SIC reflection monotonicity, rate suboptimality relative to MAC sum
    capacity, and overloading $M > N$ linear-algebraic obstruction):
    `SDMABackComSystem.qrSumRate_mono_reflection`,
    `SDMABackComSystem.qrErgodicSumRate_mono_reflection`,
    `SDMABackComSystem.qrSumRate_le_macSumCapacity`,
    `SDMABackComSystem.integrable_macSumCapacity_broadcast`,
    `SDMABackComSystem.qrErgodicSumRate_le_ergodicMacSumCapacity`,
    `SDMABackComSystem.overloaded_matrix_ker_nontrivial`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2105_14830

open scoped ComplexOrder Matrix

/-! ### Rectangular QR Detection and Backward-Substitution SIC (Section 3.2) -/

/-- When a complex diagonal entry `R (Fin.castLE hMN m) m` is nonnegative in `ComplexOrder`,
its squared norm equals the square of its real part. -/
lemma normSq_diag_eq_re_sq_of_nonneg {N M : ℕ} (hMN : M ≤ N)
    (R : Matrix (Fin N) (Fin M) ℂ) (m : Fin M)
    (hdiag : 0 ≤ R (Fin.castLE hMN m) m) :
    ‖R (Fin.castLE hMN m) m‖ ^ 2 = (R (Fin.castLE hMN m) m).re ^ 2 := by
  rcases Complex.nonneg_iff.mp hdiag with ⟨_, him⟩
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← him, mul_zero, add_zero, sq]

namespace SDMABackComSystem

/-- **Rectangular QR decomposition of the pre-whitened channel (`M ≤ N`)**: whenever
`sys.M ≤ sys.N`, `sys.whitenedChannelMatrix` admits a factorization `Q * R` with
`Q ∈ Matrix.unitaryGroup (Fin sys.N) ℂ` and `R : Matrix (Fin sys.N) (Fin sys.M) ℂ` rectangular
upper triangular with nonnegative real diagonal entries. -/
theorem exists_qr_decomposition (sys : SDMABackComSystem) (hMN : sys.M ≤ sys.N) :
    ∃ Q ∈ Matrix.unitaryGroup (Fin sys.N) ℂ,
      ∃ R : Matrix (Fin sys.N) (Fin sys.M) ℂ,
        R.IsUpperTriangularRect ∧
          (∀ m : Fin sys.M, 0 ≤ R (Fin.castLE hMN m) m) ∧
          sys.whitenedChannelMatrix = Q * R :=
  Matrix.exists_unitary_mul_isUpperTriangularRect hMN sys.whitenedChannelMatrix

/-- **QR-detected uplink observation identity**: for `sys.whitenedChannelMatrix = Q * R` with
`Q ∈ Matrix.unitaryGroup (Fin sys.N) ℂ`, left-multiplying the pre-whitened observation by `Qᴴ`
decouples the signal through `R * sys.powerAllocDiag η s₀`. -/
theorem qrDetectedObservation_eq (sys : SDMABackComSystem)
    {Q : Matrix (Fin sys.N) (Fin sys.N) ℂ} {R : Matrix (Fin sys.N) (Fin sys.M) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin sys.N) ℂ)
    (hQR : sys.whitenedChannelMatrix = Q * R)
    (η : Fin sys.M → ℝ) (s₀ : Fin sys.N → ℂ) (s : Fin sys.M → ℂ)
    (s_SI n_BS : Fin sys.N → ℂ) :
    Qᴴ *ᵥ (sys.preWhiteningMatrix *ᵥ sys.uplinkBSObservation η s₀ s s_SI n_BS) =
      (R * sys.powerAllocDiag η s₀) *ᵥ s + Qᴴ *ᵥ (sys.preWhiteningMatrix *ᵥ (s_SI + n_BS)) := by
  rw [sys.preWhitening_uplinkBSObservation_eq, Matrix.mulVec_add, hQR,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc Qᴴ,
    ← Matrix.mul_assoc Qᴴ, ← Matrix.star_eq_conjTranspose,
    (Matrix.mem_unitaryGroup_iff').mp hQ, Matrix.one_mul]

/-- **Unitary invariance of the pre-whitened noise-plus-SI covariance**: applying `Qᴴ` preserves
the identity covariance matrix of the pre-whitened noise-plus-self-interference vector. -/
theorem qrWhitenedNoise_covariance_eq_one (sys : SDMABackComSystem)
    {Q : Matrix (Fin sys.N) (Fin sys.N) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin sys.N) ℂ) :
    Qᴴ * (sys.preWhiteningMatrix * sys.noiseSICovariance * sys.preWhiteningMatrixᴴ) * Q = 1 := by
  rw [sys.preWhiteningMatrix_mul_noiseSICovariance_mul_conjTranspose, Matrix.mul_one]
  exact (Matrix.mem_unitaryGroup_iff').mp hQ

/-- **Backward-substitution upper-triangular SIC cancellation**: for `hMN : sys.M ≤ sys.N` and
`hR : R.IsUpperTriangularRect`, at row `Fin.castLE hMN m`, all earlier devices `j < m` vanish and
subtracting the already-decoded interference from `j ∈ Finset.Ioi m` isolates device `m`. -/
theorem qrUpperTriangular_sic_residual (sys : SDMABackComSystem) (hMN : sys.M ≤ sys.N)
    {R : Matrix (Fin sys.N) (Fin sys.M) ℂ} (hR : R.IsUpperTriangularRect)
    (η : Fin sys.M → ℝ) (s₀ : Fin sys.N → ℂ) (s : Fin sys.M → ℂ) (m : Fin sys.M) :
    ((R * sys.powerAllocDiag η s₀) *ᵥ s) (Fin.castLE hMN m) -
        ∑ j ∈ Finset.Ioi m,
          R (Fin.castLE hMN m) j * (((Real.sqrt (η j) : ℝ) : ℂ) * (sys.bdChannel j ⬝ᵥ s₀)) *
            s j =
      R (Fin.castLE hMN m) m * (((Real.sqrt (η m) : ℝ) : ℂ) * (sys.bdChannel m ⬝ᵥ s₀)) * s m := by
  let f : Fin sys.M → ℂ := fun j ↦
    R (Fin.castLE hMN m) j * (((Real.sqrt (η j) : ℝ) : ℂ) * (sys.bdChannel j ⬝ᵥ s₀)) * s j
  have hmulVec : ((R * sys.powerAllocDiag η s₀) *ᵥ s) (Fin.castLE hMN m) =
      ∑ j : Fin sys.M, f j := by
    simp only [Matrix.mulVec, dotProduct, powerAllocDiag_def, Matrix.mul_diagonal, f, mul_assoc]
  have hsub : Finset.Ioi m ⊆ Finset.univ.erase m := fun j hj ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_Ioi.mp hj).ne', Finset.mem_univ j⟩
  have hzero : ∀ j ∈ Finset.univ.erase m, j ∉ Finset.Ioi m → f j = 0 := by
    intro j hj hj_not
    have hj_ne : j ≠ m := (Finset.mem_erase.mp hj).1
    have hj_le : j ≤ m := not_lt.mp (Finset.mem_Ioi.not.mp hj_not)
    have hj_lt : (j : ℕ) < (Fin.castLE hMN m : ℕ) :=
      Fin.lt_def.mp (lt_of_le_of_ne hj_le hj_ne)
    simp [f, hR.apply hj_lt]
  have hsum_eq : ∑ j ∈ Finset.Ioi m, f j = ∑ j ∈ Finset.univ.erase m, f j :=
    Finset.sum_subset hsub hzero
  rw [hmulVec, ← Finset.insert_erase (Finset.mem_univ m),
    Finset.sum_insert (Finset.notMem_erase m _), ← hsum_eq, add_sub_cancel_right]

/-! ### Instantaneous and Ergodic QR Rates, Problems (P2) & (P3) -/

/-- Instantaneous achievable uplink rate `R_m` of BackCom device `m` under QR-based SIC detection
with logarithm base `b`. -/
def qrDeviceRate (sys : SDMABackComSystem) (hMN : sys.M ≤ sys.N)
    (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) (b : ℝ) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) : ℝ :=
  Real.logb b
    (1 + ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2)

@[simp]
lemma qrDeviceRate_def (sys : SDMABackComSystem) (hMN : sys.M ≤ sys.N)
    (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) (b : ℝ) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) :
    sys.qrDeviceRate hMN R b η s₀ m =
      Real.logb b
        (1 + ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2) :=
  rfl

/-- When the diagonal entry `R (Fin.castLE hMN m) m` is nonnegative in `ComplexOrder`,
`qrDeviceRate` uses `(R (Fin.castLE hMN m) m).re ^ 2`. -/
theorem qrDeviceRate_eq_re_sq (sys : SDMABackComSystem) (hMN : sys.M ≤ sys.N)
    (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) (b : ℝ) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) (m : Fin sys.M) (hdiag : 0 ≤ R (Fin.castLE hMN m) m) :
    sys.qrDeviceRate hMN R b η s₀ m =
      Real.logb b
        (1 + (R (Fin.castLE hMN m) m).re ^ 2 * η m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2) := by
  rw [qrDeviceRate_def, normSq_diag_eq_re_sq_of_nonneg hMN R m hdiag]

/-- Instantaneous QR-SIC uplink sum rate `∑ m, R_m` across all `M` BackCom devices. -/
def qrSumRate (sys : SDMABackComSystem) (hMN : sys.M ≤ sys.N)
    (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) (b : ℝ) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) : ℝ :=
  ∑ m : Fin sys.M, sys.qrDeviceRate hMN R b η s₀ m

@[simp]
lemma qrSumRate_def (sys : SDMABackComSystem) (hMN : sys.M ≤ sys.N)
    (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) (b : ℝ) (η : Fin sys.M → ℝ)
    (s₀ : Fin sys.N → ℂ) :
    sys.qrSumRate hMN R b η s₀ = ∑ m : Fin sys.M, sys.qrDeviceRate hMN R b η s₀ m :=
  rfl

/-- Closed-form ergodic QR-SIC rate `\bar{R}_m = \log_b(e) \mathcal{E}(P_0 |R_{m,m}|^2 \eta_m
∑_k |h_m^T w_k|^2)` of BackCom device `m` averaged over standard complex Gaussian broadcast
symbols `x ~ CN(0, I_K)`. -/
def qrErgodicDeviceRate (sys : SDMABackComSystem) (hMN : sys.M ≤ sys.N)
    (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) (b : ℝ) (η : Fin sys.M → ℝ)
    (m : Fin sys.M) : ℝ :=
  Real.logb b (Real.exp 1) *
    Real.expScaledE1
      (sys.power * ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m *
        ∑ k : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer k‖ ^ 2)

@[simp]
lemma qrErgodicDeviceRate_def (sys : SDMABackComSystem) (hMN : sys.M ≤ sys.N)
    (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) (b : ℝ) (η : Fin sys.M → ℝ)
    (m : Fin sys.M) :
    sys.qrErgodicDeviceRate hMN R b η m =
      Real.logb b (Real.exp 1) *
        Real.expScaledE1
          (sys.power * ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m *
            ∑ k : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer k‖ ^ 2) :=
  rfl

/-- Closed-form ergodic QR-SIC sum rate `\bar{R}_{\mathrm{sum}} = ∑ m, \bar{R}_m` for long-term
reflection-coefficient optimization. -/
def qrErgodicSumRate (sys : SDMABackComSystem) (hMN : sys.M ≤ sys.N)
    (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) (b : ℝ) (η : Fin sys.M → ℝ) : ℝ :=
  ∑ m : Fin sys.M, sys.qrErgodicDeviceRate hMN R b η m

@[simp]
lemma qrErgodicSumRate_def (sys : SDMABackComSystem) (hMN : sys.M ≤ sys.N)
    (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) (b : ℝ) (η : Fin sys.M → ℝ) :
    sys.qrErgodicSumRate hMN R b η = ∑ m : Fin sys.M, sys.qrErgodicDeviceRate hMN R b η m :=
  rfl

/-- **Hamdi regularized integral representation of ergodic QR device rate** (Eqs. (11)–(12)):
when `P_0 |R_{m,m}|^2 η_m ∑_k |h_m^T w_k|^2 > 0`,
`\bar{R}_m = \log_b(e) \int_0^\infty (e^{-t}/t - e^{-t}/(t(1 + t x))) dt`. -/
theorem qrErgodicDeviceRate_eq_integral_Ioi_sub (sys : SDMABackComSystem)
    (hMN : sys.M ≤ sys.N) (R : Matrix (Fin sys.N) (Fin sys.M) ℂ)
    (b : ℝ) (η : Fin sys.M → ℝ) (m : Fin sys.M)
    (hpos : 0 < sys.power * ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m *
      ∑ k : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer k‖ ^ 2) :
    sys.qrErgodicDeviceRate hMN R b η m =
      Real.logb b (Real.exp 1) *
        ∫ t in Set.Ioi (0 : ℝ),
          (Real.exp (-t) / t -
            Real.exp (-t) /
              (t * (1 + t * (sys.power * ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m *
                ∑ k : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer k‖ ^ 2)))) := by
  rw [qrErgodicDeviceRate_def, Real.expScaledE1_eq_integral_Ioi_sub hpos]

/-- Objective function `∑ m, \mathcal{E}(P_0 |R_{m,m}|^2 η_m ∑_k |h_m^T w_k|^2)` of Problem
`(P3)` (``), obtained by dropping the positive constant factor `\log_b(e)` from
`\bar{R}_{\mathrm{sum}}`. -/
def qrProblemP3Objective (sys : SDMABackComSystem) (hMN : sys.M ≤ sys.N)
    (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) (η : Fin sys.M → ℝ) : ℝ :=
  ∑ m : Fin sys.M,
    Real.expScaledE1
      (sys.power * ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m *
        ∑ k : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer k‖ ^ 2)

@[simp]
lemma qrProblemP3Objective_def (sys : SDMABackComSystem) (hMN : sys.M ≤ sys.N)
    (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) (η : Fin sys.M → ℝ) :
    sys.qrProblemP3Objective hMN R η =
      ∑ m : Fin sys.M,
        Real.expScaledE1
          (sys.power * ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m *
            ∑ k : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer k‖ ^ 2) :=
  rfl

/-- Relation between the Problem `(P2)` objective `\bar{R}_{\mathrm{sum}}` and the Problem `(P3)`
objective: `\bar{R}_{\mathrm{sum}}(η) = \log_b(e) · \mathrm{obj}_{\mathrm{P3}}(η)`. -/
theorem qrErgodicSumRate_eq_logb_exp_mul_qrProblemP3Objective (sys : SDMABackComSystem)
    (hMN : sys.M ≤ sys.N) (R : Matrix (Fin sys.N) (Fin sys.M) ℂ)
    (b : ℝ) (η : Fin sys.M → ℝ) :
    sys.qrErgodicSumRate hMN R b η =
      Real.logb b (Real.exp 1) * sys.qrProblemP3Objective hMN R η := by
  simp only [qrErgodicSumRate_def, qrErgodicDeviceRate_def, qrProblemP3Objective_def,
    Finset.mul_sum]

private lemma bdChannel_dotProduct_broadcastSignal (sys : SDMABackComSystem)
    (m : Fin sys.M) (x : Fin sys.K → ℂ) :
    sys.bdChannel m ⬝ᵥ sys.broadcastSignal x =
      ((Real.sqrt sys.power : ℝ) : ℂ) *
        ((fun k : Fin sys.K ↦ sys.bdChannel m ⬝ᵥ sys.beamformer k) ⬝ᵥ x) := by
  simp only [dotProduct, broadcastSignal_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma normSq_bdChannel_dotProduct_broadcastSignal (sys : SDMABackComSystem)
    (m : Fin sys.M) (x : Fin sys.K → ℂ) :
    ‖sys.bdChannel m ⬝ᵥ sys.broadcastSignal x‖ ^ 2 =
      sys.power * ‖(fun k : Fin sys.K ↦ sys.bdChannel m ⬝ᵥ sys.beamformer k) ⬝ᵥ x‖ ^ 2 := by
  rw [bdChannel_dotProduct_broadcastSignal, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt sys.power_pos.le]

/-- **Bochner integrability of the instantaneous QR device rate**: for `0 ≤ η m`,
`x ↦ sys.qrDeviceRate hMN R b η (sys.broadcastSignal x) m` is integrable under the standard
circularly symmetric complex Gaussian broadcast distribution `properComplexGaussianMeasure 0 1`. -/
theorem integrable_qrDeviceRate_broadcast (sys : SDMABackComSystem)
    (hMN : sys.M ≤ sys.N) (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) (b : ℝ)
    {η : Fin sys.M → ℝ} (m : Fin sys.M) (hη : 0 ≤ η m) :
    MeasureTheory.Integrable
      (fun x : Fin sys.K → ℂ ↦ sys.qrDeviceRate hMN R b η (sys.broadcastSignal x) m)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin sys.K → ℂ) 1) := by
  let v : Fin sys.K → ℂ := fun k ↦ sys.bdChannel m ⬝ᵥ sys.beamformer k
  let c : ℝ := sys.power * ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg sys.power_pos.le (sq_nonneg _)) hη
  have hint : MeasureTheory.Integrable
      (fun x : Fin sys.K → ℂ ↦ Real.log (1 + c * ‖v ⬝ᵥ x‖ ^ 2))
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin sys.K → ℂ) 1) :=
    ProbabilityTheory.integrable_log_one_add_mul_normSq_dotProduct_stdComplexGaussian v hc
  have hfun : (fun x : Fin sys.K → ℂ ↦ sys.qrDeviceRate hMN R b η (sys.broadcastSignal x) m) =
      fun x : Fin sys.K → ℂ ↦ (Real.log b)⁻¹ * Real.log (1 + c * ‖v ⬝ᵥ x‖ ^ 2) := by
    ext x
    rw [qrDeviceRate_def, normSq_bdChannel_dotProduct_broadcastSignal sys m x,
      Real.logb, div_eq_inv_mul]
    have harg : ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m * (sys.power * ‖v ⬝ᵥ x‖ ^ 2) =
        c * ‖v ⬝ᵥ x‖ ^ 2 := by
      dsimp only [c]
      ring
    rw [harg]
  rw [hfun]
  exact hint.const_mul (Real.log b)⁻¹

/-- **Closed-form expected natural-log QR device rate**: for `0 ≤ η m`,
`∫ x, Real.log (1 + ‖R m m‖^2 η_m ‖h_m ⬝ᵥ s₀(x)‖^2) = Real.expScaledE1 (P_0 ‖R m m‖^2 η_m
∑ k, ‖h_m ⬝ᵥ w_k‖^2)`. -/
theorem integral_log_qrDeviceSNR_broadcast_eq (sys : SDMABackComSystem)
    (hMN : sys.M ≤ sys.N) (R : Matrix (Fin sys.N) (Fin sys.M) ℂ)
    {η : Fin sys.M → ℝ} (m : Fin sys.M) (hη : 0 ≤ η m) :
    ∫ x : Fin sys.K → ℂ,
        Real.log (1 + ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m *
          ‖sys.bdChannel m ⬝ᵥ sys.broadcastSignal x‖ ^ 2)
        ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin sys.K → ℂ) 1) =
      Real.expScaledE1 (sys.power * ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m *
        ∑ k : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer k‖ ^ 2) := by
  let v : Fin sys.K → ℂ := fun k ↦ sys.bdChannel m ⬝ᵥ sys.beamformer k
  let c : ℝ := sys.power * ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg sys.power_pos.le (sq_nonneg _)) hη
  have hfun : (fun x : Fin sys.K → ℂ ↦
        Real.log (1 + ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m *
          ‖sys.bdChannel m ⬝ᵥ sys.broadcastSignal x‖ ^ 2)) =
      fun x : Fin sys.K → ℂ ↦ Real.log (1 + c * ‖v ⬝ᵥ x‖ ^ 2) := by
    ext x
    rw [normSq_bdChannel_dotProduct_broadcastSignal sys m x]
    have harg : ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m * (sys.power * ‖v ⬝ᵥ x‖ ^ 2) =
        c * ‖v ⬝ᵥ x‖ ^ 2 := by
      dsimp only [c]
      ring
    rw [harg]
  rw [hfun, ProbabilityTheory.integral_log_one_add_mul_normSq_dotProduct_stdComplexGaussian v hc]

/-- **Closed-form expected QR device rate (base `b`)**: for `0 ≤ η m`,
`∫ x, sys.qrDeviceRate hMN R b η (sys.broadcastSignal x) m = sys.qrErgodicDeviceRate hMN R b η m`.
-/
theorem integral_qrDeviceRate_broadcast_eq (sys : SDMABackComSystem)
    (hMN : sys.M ≤ sys.N) (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) (b : ℝ)
    {η : Fin sys.M → ℝ} (m : Fin sys.M) (hη : 0 ≤ η m) :
    ∫ x : Fin sys.K → ℂ, sys.qrDeviceRate hMN R b η (sys.broadcastSignal x) m
        ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin sys.K → ℂ) 1) =
      sys.qrErgodicDeviceRate hMN R b η m := by
  have hfun : (fun x : Fin sys.K → ℂ ↦ sys.qrDeviceRate hMN R b η (sys.broadcastSignal x) m) =
      fun x : Fin sys.K → ℂ ↦ (Real.log b)⁻¹ *
        Real.log (1 + ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m *
          ‖sys.bdChannel m ⬝ᵥ sys.broadcastSignal x‖ ^ 2) := by
    ext x
    rw [qrDeviceRate_def, Real.logb, div_eq_inv_mul]
  rw [hfun, MeasureTheory.integral_const_mul,
    sys.integral_log_qrDeviceSNR_broadcast_eq hMN R m hη, qrErgodicDeviceRate_def,
    Real.logb, Real.log_exp, one_div]

/-- **Ergodic vs. instantaneous QR sum rate equivalence**: for every nonnegative
reflection-coefficient profile `η`, the expected instantaneous QR sum rate over `x ~ CN(0, I_K)`
equals the closed-form ergodic QR sum rate `sys.qrErgodicSumRate hMN R b η`. -/
theorem integral_qrSumRate_broadcast_eq (sys : SDMABackComSystem)
    (hMN : sys.M ≤ sys.N) (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) (b : ℝ)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) :
    ∫ x : Fin sys.K → ℂ, sys.qrSumRate hMN R b η (sys.broadcastSignal x)
        ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin sys.K → ℂ) 1) =
      sys.qrErgodicSumRate hMN R b η := by
  simp_rw [qrSumRate_def]
  rw [MeasureTheory.integral_finsetSum Finset.univ
    fun m _ ↦ sys.integrable_qrDeviceRate_broadcast hMN R b m (hη m)]
  rw [qrErgodicSumRate_def]
  exact Finset.sum_congr rfl fun m _ ↦ sys.integral_qrDeviceRate_broadcast_eq hMN R b m (hη m)

end SDMABackComSystem

/-! ### Appendix A Calculus and Lemma 1 (Concavity & Global Attainment of Problem P3) -/

/-- Auxiliary function `u(x) = -Ei(-1/x) - x e^{-1/x} - 2x Ei(-1/x) - x^2 e^{-1/x}` in Appendix A
of `arXiv:2105.14830v1`, factoring `f''(x) = e^{1/x} x^{-4} u(x)`. -/
def appendixA_u (x : ℝ) : ℝ :=
  -Real.cauchyExpIntegral (-x⁻¹) - x * Real.exp (-x⁻¹) -
    2 * x * Real.cauchyExpIntegral (-x⁻¹) - x ^ 2 * Real.exp (-x⁻¹)

/-- Auxiliary function `g(x) = Ei(-1/x) + x e^{-1/x}` in Appendix A of `arXiv:2105.14830v1`,
satisfying `u'(x) = -2 g(x)`. -/
def appendixA_g (x : ℝ) : ℝ :=
  Real.cauchyExpIntegral (-x⁻¹) + x * Real.exp (-x⁻¹)

/-- **First derivative of the exponentially scaled exponential integral**: for `x > 0`,
`Real.expScaledE1` has derivative `e^{1/x} x^{-2} Ei(-1/x) + x^{-1}`. -/
theorem appendixA_firstDeriv_expScaledE1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.expScaledE1
      (Real.exp (x⁻¹) * x ^ (-2 : ℤ) * Real.cauchyExpIntegral (-x⁻¹) + x⁻¹) x :=
  Real.hasDerivAt_expScaledE1 hx

/-- **Second derivative of the exponentially scaled exponential integral**: for `x > 0`,
`deriv Real.expScaledE1` has derivative
`e^{1/x} x^{-4} (-Ei(-1/x) - x e^{-1/x} - 2x Ei(-1/x) - x^2 e^{-1/x})`. -/
theorem appendixA_secondDeriv_expScaledE1 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv Real.expScaledE1)
      (Real.exp (x⁻¹) * x ^ (-4 : ℤ) *
        (-Real.cauchyExpIntegral (-x⁻¹) - x * Real.exp (-x⁻¹) -
          2 * x * Real.cauchyExpIntegral (-x⁻¹) - x ^ 2 * Real.exp (-x⁻¹))) x := by
  refine (Real.hasDerivAt_deriv_expScaledE1 hx).congr_deriv ?_
  have hexp : Real.exp (x⁻¹) * Real.exp (-x⁻¹) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hx3 : x * x ^ (-4 : ℤ) = x ^ (-3 : ℤ) := by
    simp only [zpow_neg, zpow_ofNat]
    field_simp [hx.ne']
  have hx2 : x ^ 2 * x ^ (-4 : ℤ) = x ^ (-2 : ℤ) := by
    simp only [zpow_neg, zpow_ofNat]
    field_simp [hx.ne']
  calc -Real.exp (x⁻¹) * x ^ (-4 : ℤ) * (1 + 2 * x) * Real.cauchyExpIntegral (-x⁻¹) -
        x ^ (-3 : ℤ) - x ^ (-2 : ℤ)
      = Real.exp (x⁻¹) * x ^ (-4 : ℤ) *
          (-Real.cauchyExpIntegral (-x⁻¹) - 2 * x * Real.cauchyExpIntegral (-x⁻¹)) -
          (Real.exp (x⁻¹) * Real.exp (-x⁻¹)) * (x * x ^ (-4 : ℤ)) -
          (Real.exp (x⁻¹) * Real.exp (-x⁻¹)) * (x ^ 2 * x ^ (-4 : ℤ)) := by
        rw [hexp, hx3, hx2]
        ring
    _ = Real.exp (x⁻¹) * x ^ (-4 : ℤ) *
          (-Real.cauchyExpIntegral (-x⁻¹) - x * Real.exp (-x⁻¹) -
            2 * x * Real.cauchyExpIntegral (-x⁻¹) - x ^ 2 * Real.exp (-x⁻¹)) := by
        ring

/-- **Second-derivative factorization via `appendixA_u`** (Eq. (22)): for `x > 0`,
`deriv^[2] Real.expScaledE1 x = e^{1/x} x^{-4} u(x)`. -/
theorem appendixA_secondDeriv_eq_mul_u {x : ℝ} (hx : 0 < x) :
    deriv^[2] Real.expScaledE1 x = Real.exp (x⁻¹) * x ^ (-4 : ℤ) * appendixA_u x := by
  change deriv (deriv Real.expScaledE1) x = _
  rw [(appendixA_secondDeriv_expScaledE1 hx).deriv, appendixA_u]

/-- **Derivative identity for `appendixA_u`** (Eqs. (23)–(24)): for `x > 0`,
`u'(x) = -2 (Ei(-1/x) + x e^{-1/x}) = -2 g(x)`. -/
theorem appendixA_hasDerivAt_u {x : ℝ} (hx : 0 < x) :
    HasDerivAt appendixA_u (-2 * appendixA_g x) x := by
  have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
  have hneginv : HasDerivAt (fun y : ℝ ↦ -y⁻¹) (-(-(x ^ 2)⁻¹)) x := hinv.neg
  have hexp := hneginv.exp
  have hEi_base := Real.hasDerivAt_cauchyExpIntegral (neg_ne_zero.mpr (inv_ne_zero hx.ne'))
  have hEi := hEi_base.comp x hneginv
  have h1 := hEi.neg
  have h2 := (hasDerivAt_id x).mul hexp
  have h2y := (hasDerivAt_id x).const_mul (2 : ℝ)
  have h3 := h2y.mul hEi
  have hsq := (hasDerivAt_id x).pow 2
  have h4 := hsq.mul hexp
  have hu : HasDerivAt appendixA_u _ x := ((h1.sub h2).sub h3).sub h4
  refine hu.congr_deriv ?_
  dsimp only [appendixA_g]
  norm_num
  field_simp [hx.ne']
  ring

/-- **Auxiliary exponential-integral positivity**: for `x > 0`,
`Ei(-1/x) + x e^{-1/x} ≥ 0`. -/
theorem appendixA_helper_g_nonneg {x : ℝ} (hx : 0 < x) :
    0 ≤ Real.cauchyExpIntegral (-x⁻¹) + x * Real.exp (-x⁻¹) :=
  Real.expIntegral_neg_inv_add_mul_exp_nonneg hx

/-- **Nonpositivity of `appendixA_u`** (Eq. (25)): for `x > 0`, `u(x) ≤ 0`. -/
theorem appendixA_u_nonpos {x : ℝ} (hx : 0 < x) : appendixA_u x ≤ 0 := by
  have hfac := appendixA_secondDeriv_eq_mul_u hx
  have hneg := Real.secondDeriv_expScaledE1_neg hx
  have hpos : 0 < Real.exp (x⁻¹) * x ^ (-4 : ℤ) :=
    mul_pos (Real.exp_pos _) (zpow_pos hx _)
  exact nonpos_of_mul_nonpos_right (hfac ▸ hneg.le) hpos

/-- **Strict negativity of the second derivative**: for `x > 0`,
`deriv^[2] Real.expScaledE1 x < 0`. -/
theorem appendixA_secondDeriv_neg {x : ℝ} (hx : 0 < x) :
    deriv^[2] Real.expScaledE1 x < 0 :=
  Real.secondDeriv_expScaledE1_neg hx

namespace SDMABackComSystem

private lemma convex_nonnegOrthant (M : ℕ) :
    Convex ℝ {η : Fin M → ℝ | ∀ j, 0 ≤ η j} := by
  rw [convex_iff_forall_pos]
  intro η₁ hη₁ η₂ hη₂ a₁ a₂ ha₁ ha₂ _ j
  exact add_nonneg (mul_nonneg ha₁.le (hη₁ j)) (mul_nonneg ha₂.le (hη₂ j))

/-- **Lemma 1 (Concavity of Problem `(P3)` objective on the nonnegative orthant)**:
`η ↦ sys.qrProblemP3Objective hMN R η` is concave on `{η : Fin sys.M → ℝ | ∀ m, 0 ≤ η m}`. -/
theorem concaveOn_qrProblemP3Objective (sys : SDMABackComSystem)
    (hMN : sys.M ≤ sys.N) (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) :
    ConcaveOn ℝ {η : Fin sys.M → ℝ | ∀ m, 0 ≤ η m}
      (sys.qrProblemP3Objective hMN R) := by
  refine ⟨convex_nonnegOrthant sys.M, ?_⟩
  intro η₁ hη₁ η₂ hη₂ a₁ a₂ ha₁ ha₂ hsum
  simp only [qrProblemP3Objective_def, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  let c : ℝ := sys.power * ‖R (Fin.castLE hMN m) m‖ ^ 2 *
    ∑ k : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer k‖ ^ 2
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg sys.power_pos.le (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h1 : c * η₁ m ∈ Set.Ici (0 : ℝ) := mul_nonneg hc (hη₁ m)
  have h2 : c * η₂ m ∈ Set.Ici (0 : ℝ) := mul_nonneg hc (hη₂ m)
  have hconc := Real.concaveOn_expScaledE1.2 h1 h2 ha₁ ha₂ hsum
  have hcomb : a₁ • (c * η₁ m) + a₂ • (c * η₂ m) = c * (a₁ • η₁ + a₂ • η₂) m := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hcomb] at hconc
  have hmul : ∀ η : Fin sys.M → ℝ,
      sys.power * ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m *
        ∑ k : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer k‖ ^ 2 = c * η m := fun η ↦ by
    dsimp only [c]
    ring
  simpa only [smul_eq_mul, hmul] using hconc

/-- **Lemma 1 (Concavity of Problem `(P3)` on the feasible set)**:
`η ↦ sys.qrProblemP3Objective hMN R η` is concave on `sys.sdmaFeasibleSet τ`. -/
theorem concaveOn_qrProblemP3Objective_feasible (sys : SDMABackComSystem)
    (hMN : sys.M ≤ sys.N) (R : Matrix (Fin sys.N) (Fin sys.M) ℂ)
    (τ : Fin sys.K → ℝ) :
    ConcaveOn ℝ (sys.sdmaFeasibleSet τ) (sys.qrProblemP3Objective hMN R) :=
  (sys.concaveOn_qrProblemP3Objective hMN R).subset
    (fun _ hη m ↦ ((sys.mem_sdmaFeasibleSet_iff τ _).mp hη).2 m |>.1)
    (sys.convex_sdmaFeasibleSet τ)

/-- **Concavity of per-device ergodic QR rate**: for base `b > 1` and device `m : Fin sys.M`,
`η ↦ sys.qrErgodicDeviceRate hMN R b η m` is concave on `{η : Fin sys.M → ℝ | ∀ j, 0 ≤ η j}`. -/
theorem concaveOn_qrErgodicDeviceRate (sys : SDMABackComSystem)
    (hMN : sys.M ≤ sys.N) (R : Matrix (Fin sys.N) (Fin sys.M) ℂ)
    {b : ℝ} (hb : 1 < b) (m : Fin sys.M) :
    ConcaveOn ℝ {η : Fin sys.M → ℝ | ∀ j, 0 ≤ η j}
      (fun η ↦ sys.qrErgodicDeviceRate hMN R b η m) := by
  refine ⟨convex_nonnegOrthant sys.M, ?_⟩
  intro η₁ hη₁ η₂ hη₂ a₁ a₂ ha₁ ha₂ hsum
  let c : ℝ := sys.power * ‖R (Fin.castLE hMN m) m‖ ^ 2 *
    ∑ k : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer k‖ ^ 2
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg sys.power_pos.le (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h1 : c * η₁ m ∈ Set.Ici (0 : ℝ) := mul_nonneg hc (hη₁ m)
  have h2 : c * η₂ m ∈ Set.Ici (0 : ℝ) := mul_nonneg hc (hη₂ m)
  have hconc := Real.concaveOn_expScaledE1.2 h1 h2 ha₁ ha₂ hsum
  have hcomb : a₁ • (c * η₁ m) + a₂ • (c * η₂ m) = c * (a₁ • η₁ + a₂ • η₂) m := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hcomb] at hconc
  have hlogb_nn : 0 ≤ Real.logb b (Real.exp 1) := by
    rw [Real.logb, Real.log_exp, one_div]
    exact inv_nonneg.mpr (Real.log_pos hb).le
  have hmul := mul_le_mul_of_nonneg_left hconc hlogb_nn
  have heq : ∀ η : Fin sys.M → ℝ,
      sys.qrErgodicDeviceRate hMN R b η m =
        Real.logb b (Real.exp 1) * Real.expScaledE1 (c * η m) := fun η ↦ by
    rw [qrErgodicDeviceRate_def]
    congr 2
    dsimp only [c]
    ring
  calc a₁ • sys.qrErgodicDeviceRate hMN R b η₁ m + a₂ • sys.qrErgodicDeviceRate hMN R b η₂ m
      = Real.logb b (Real.exp 1) *
          (a₁ • Real.expScaledE1 (c * η₁ m) + a₂ • Real.expScaledE1 (c * η₂ m)) := by
        rw [heq η₁, heq η₂]
        simp only [smul_eq_mul]
        ring
    _ ≤ Real.logb b (Real.exp 1) * Real.expScaledE1 (c * (a₁ • η₁ + a₂ • η₂) m) := hmul
    _ = sys.qrErgodicDeviceRate hMN R b (a₁ • η₁ + a₂ • η₂) m := (heq (a₁ • η₁ + a₂ • η₂)).symm

/-- **Concavity of ergodic QR sum rate on the nonnegative orthant**: for base `b > 1`, the ergodic
QR sum rate `η ↦ sys.qrErgodicSumRate hMN R b η` is concave on `{η : Fin sys.M → ℝ | ∀ m, 0 ≤ η m}`.
-/
theorem concaveOn_qrErgodicSumRate (sys : SDMABackComSystem)
    (hMN : sys.M ≤ sys.N) (R : Matrix (Fin sys.N) (Fin sys.M) ℂ)
    {b : ℝ} (hb : 1 < b) :
    ConcaveOn ℝ {η : Fin sys.M → ℝ | ∀ m, 0 ≤ η m}
      (fun η ↦ sys.qrErgodicSumRate hMN R b η) := by
  refine ⟨convex_nonnegOrthant sys.M, ?_⟩
  intro η₁ hη₁ η₂ hη₂ a₁ a₂ ha₁ ha₂ hsum
  simp only [qrErgodicSumRate_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ ↦
    (sys.concaveOn_qrErgodicDeviceRate hMN R hb m).2 hη₁ hη₂ ha₁ ha₂ hsum

/-- **Concavity of ergodic QR sum rate on the feasible set**: for base `b > 1`,
`η ↦ sys.qrErgodicSumRate hMN R b η` is concave on `sys.sdmaFeasibleSet τ`. -/
theorem concaveOn_qrErgodicSumRate_feasible (sys : SDMABackComSystem)
    (hMN : sys.M ≤ sys.N) (R : Matrix (Fin sys.N) (Fin sys.M) ℂ)
    {b : ℝ} (hb : 1 < b) (τ : Fin sys.K → ℝ) :
    ConcaveOn ℝ (sys.sdmaFeasibleSet τ) (fun η ↦ sys.qrErgodicSumRate hMN R b η) :=
  (sys.concaveOn_qrErgodicSumRate hMN R hb).subset
    (fun _ hη m ↦ ((sys.mem_sdmaFeasibleSet_iff τ _).mp hη).2 m |>.1)
    (sys.convex_sdmaFeasibleSet τ)

/-- **Equivalence of global maximizers between Problem `(P2)` and Problem `(P3)`**: for base
`b > 1` and any feasible reflection-coefficient vector `ηStar ∈ sys.sdmaFeasibleSet τ`, `ηStar`
maximizes the expected instantaneous QR sum rate `𝔼[R_{\mathrm{sum}}(η, x)]` over
`sys.sdmaFeasibleSet τ` if and only if `ηStar` maximizes `sys.qrProblemP3Objective hMN R` over
`sys.sdmaFeasibleSet τ`. -/
theorem isMaxOn_expected_qrSumRate_iff_isMaxOn_qrProblemP3Objective
    (sys : SDMABackComSystem) (hMN : sys.M ≤ sys.N)
    (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) {b : ℝ} (hb : 1 < b)
    (τ : Fin sys.K → ℝ) (ηStar : Fin sys.M → ℝ)
    (hηStar : ηStar ∈ sys.sdmaFeasibleSet τ) :
    IsMaxOn
        (fun η ↦ ∫ x : Fin sys.K → ℂ,
          sys.qrSumRate hMN R b η (sys.broadcastSignal x)
            ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin sys.K → ℂ) 1))
        (sys.sdmaFeasibleSet τ) ηStar ↔
      IsMaxOn (sys.qrProblemP3Objective hMN R) (sys.sdmaFeasibleSet τ) ηStar := by
  have hlogb_pos : 0 < Real.logb b (Real.exp 1) := by
    rw [Real.logb, Real.log_exp, one_div]
    exact inv_pos.mpr (Real.log_pos hb)
  have hηStar_nn : ∀ m, 0 ≤ ηStar m :=
    fun m ↦ ((sys.mem_sdmaFeasibleSet_iff τ ηStar).mp hηStar).2 m |>.1
  have hstar_eq :
      (∫ x : Fin sys.K → ℂ, sys.qrSumRate hMN R b ηStar (sys.broadcastSignal x)
          ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin sys.K → ℂ) 1)) =
        Real.logb b (Real.exp 1) * sys.qrProblemP3Objective hMN R ηStar := by
    rw [sys.integral_qrSumRate_broadcast_eq hMN R b hηStar_nn,
      sys.qrErgodicSumRate_eq_logb_exp_mul_qrProblemP3Objective]
  constructor
  · intro hmax η hη
    have hη_nn : ∀ m, 0 ≤ η m :=
      fun m ↦ ((sys.mem_sdmaFeasibleSet_iff τ η).mp hη).2 m |>.1
    have hle :
        (∫ x : Fin sys.K → ℂ, sys.qrSumRate hMN R b η (sys.broadcastSignal x)
            ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin sys.K → ℂ) 1)) ≤
          (∫ x : Fin sys.K → ℂ, sys.qrSumRate hMN R b ηStar (sys.broadcastSignal x)
            ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin sys.K → ℂ) 1)) :=
      hmax hη
    rw [sys.integral_qrSumRate_broadcast_eq hMN R b hη_nn,
      sys.qrErgodicSumRate_eq_logb_exp_mul_qrProblemP3Objective, hstar_eq] at hle
    exact (mul_le_mul_iff_right₀ hlogb_pos).mp hle
  · intro hmax η hη
    have hη_nn : ∀ m, 0 ≤ η m :=
      fun m ↦ ((sys.mem_sdmaFeasibleSet_iff τ η).mp hη).2 m |>.1
    change (∫ x : Fin sys.K → ℂ, sys.qrSumRate hMN R b η (sys.broadcastSignal x)
        ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin sys.K → ℂ) 1)) ≤
      (∫ x : Fin sys.K → ℂ, sys.qrSumRate hMN R b ηStar (sys.broadcastSignal x)
        ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin sys.K → ℂ) 1))
    rw [sys.integral_qrSumRate_broadcast_eq hMN R b hη_nn,
      sys.qrErgodicSumRate_eq_logb_exp_mul_qrProblemP3Objective, hstar_eq]
    exact (mul_le_mul_iff_right₀ hlogb_pos).mpr (hmax hη)

/-- **Global maximum attainment for ergodic QR sum rate**: whenever `sys.sdmaFeasibleSet τ` is
nonempty, `η ↦ sys.qrErgodicSumRate hMN R b η` attains a global maximum on `sys.sdmaFeasibleSet τ`.
-/
theorem exists_isMaxOn_qrErgodicSumRate (sys : SDMABackComSystem)
    (hMN : sys.M ≤ sys.N) (R : Matrix (Fin sys.N) (Fin sys.M) ℂ)
    (b : ℝ) (τ : Fin sys.K → ℝ) (hfeas : (sys.sdmaFeasibleSet τ).Nonempty) :
    ∃ η ∈ sys.sdmaFeasibleSet τ,
      IsMaxOn (fun η' ↦ sys.qrErgodicSumRate hMN R b η') (sys.sdmaFeasibleSet τ) η := by
  refine (sys.isCompact_sdmaFeasibleSet τ).exists_isMaxOn hfeas ?_
  have hdev_cont : ∀ m : Fin sys.M,
      ContinuousOn (fun η : Fin sys.M → ℝ ↦ sys.qrErgodicDeviceRate hMN R b η m)
        (sys.sdmaFeasibleSet τ) := by
    intro m
    let g : (Fin sys.M → ℝ) → ℝ := fun η ↦
      sys.power * ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m *
        ∑ k : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer k‖ ^ 2
    have hg_cont : ContinuousOn g (sys.sdmaFeasibleSet τ) :=
      (by fun_prop : Continuous g).continuousOn
    have hg_maps : Set.MapsTo g (sys.sdmaFeasibleSet τ) (Set.Ici 0) := by
      intro η hη
      have hηm : 0 ≤ η m := ((sys.mem_sdmaFeasibleSet_iff τ η).mp hη).2 m |>.1
      change 0 ≤ g η
      dsimp only [g]
      exact mul_nonneg (mul_nonneg (mul_nonneg sys.power_pos.le (sq_nonneg _)) hηm)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hcomp : ContinuousOn (fun η : Fin sys.M → ℝ ↦ Real.expScaledE1 (g η))
        (sys.sdmaFeasibleSet τ) :=
      Real.continuousOn_expScaledE1_Ici.comp hg_cont hg_maps
    have hdev_eq : (fun η : Fin sys.M → ℝ ↦ sys.qrErgodicDeviceRate hMN R b η m) =
        fun η ↦ Real.logb b (Real.exp 1) * Real.expScaledE1 (g η) := by
      ext η
      exact sys.qrErgodicDeviceRate_def hMN R b η m
    rw [hdev_eq]
    exact continuousOn_const.mul hcomp
  have hsum_cont : ∀ s : Finset (Fin sys.M),
      ContinuousOn (fun η : Fin sys.M → ℝ ↦ ∑ m ∈ s, sys.qrErgodicDeviceRate hMN R b η m)
        (sys.sdmaFeasibleSet τ) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hdev_cont a).add ih
  have hsum_eq : (fun η : Fin sys.M → ℝ ↦ sys.qrErgodicSumRate hMN R b η) =
      fun η ↦ ∑ m : Fin sys.M, sys.qrErgodicDeviceRate hMN R b η m := by
    ext η
    exact sys.qrErgodicSumRate_def hMN R b η
  rw [hsum_eq]
  exact hsum_cont Finset.univ

end SDMABackComSystem

/-! ### Remark 4: Small-$x$ Incomplete-Gamma Approximation and Error Bounds -/

/-- **Upper incomplete gamma identity**: for `x > 0`,
`Real.expScaledE1 x = Real.exp (x⁻¹) * Real.upperIncompleteGamma 0 (x⁻¹)`. -/
theorem expScaledE1_eq_exp_mul_upperIncompleteGamma {x : ℝ} (hx : 0 < x) :
    Real.expScaledE1 x = Real.exp (x⁻¹) * Real.upperIncompleteGamma 0 (x⁻¹) :=
  Real.expScaledE1_eq_exp_mul_upperIncompleteGamma hx

/-- **Quadratic error bound for small-`x` approximation**: for every `x ≥ 0`,
`|Real.expScaledE1 x - x| ≤ x ^ 2`. -/
theorem abs_expScaledE1_sub_self_le_sq {x : ℝ} (hx : 0 ≤ x) :
    |Real.expScaledE1 x - x| ≤ x ^ 2 := by
  have hlow := Real.sub_sq_le_expScaledE1 hx
  have hhigh := Real.expScaledE1_le_self hx
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Asymptotic equivalence as `x → 0⁺`**:
`Filter.Tendsto (fun x : ℝ ↦ Real.expScaledE1 x / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)`. -/
theorem tendsto_expScaledE1_div_zero :
    Filter.Tendsto (fun x : ℝ ↦ Real.expScaledE1 x / x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
  Real.tendsto_expScaledE1_div_nhdsGT_zero

/-- **Quantitative small-`x` approximation witness**: at `x = 1 / 750` and
`x = 13 / 10000 = 0.0013`, the small-`x` linear approximation `Real.expScaledE1 x ≈ x` satisfies
`|Real.expScaledE1 x - x| ≤ x ^ 2 < 2 / 10 ^ 6`. -/
theorem remark4_smallX_approx_witness :
    (|Real.expScaledE1 (1 / 750 : ℝ) - (1 / 750 : ℝ)| ≤ (1 / 750 : ℝ) ^ 2 ∧
      (1 / 750 : ℝ) ^ 2 < 2 / 10 ^ 6) ∧
    (|Real.expScaledE1 (13 / 10000 : ℝ) - (13 / 10000 : ℝ)| ≤ (13 / 10000 : ℝ) ^ 2 ∧
      (13 / 10000 : ℝ) ^ 2 < 2 / 10 ^ 6) :=
  ⟨⟨abs_expScaledE1_sub_self_le_sq (by norm_num), by norm_num⟩,
    ⟨abs_expScaledE1_sub_self_le_sq (by norm_num), by norm_num⟩⟩

/-! ### Remark 5 & Section 5: QR-SIC Monotonicity, Suboptimality & Overloading Obstruction -/

namespace SDMABackComSystem

/-- **Instantaneous QR-SIC reflection-coefficient monotonicity** (Section 5): for `M ≤ N`,
base `b > 1`, and `0 ≤ η₁ ≤ η₂`, the instantaneous QR-SIC sum rate is monotonically nondecreasing
in `η`. -/
theorem qrSumRate_mono_reflection (sys : SDMABackComSystem) (hMN : sys.M ≤ sys.N)
    (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) {b : ℝ} (hb : 1 < b)
    {η₁ η₂ : Fin sys.M → ℝ} (hη₁ : ∀ m, 0 ≤ η₁ m) (hle : ∀ m, η₁ m ≤ η₂ m)
    (s₀ : Fin sys.N → ℂ) :
    sys.qrSumRate hMN R b η₁ s₀ ≤ sys.qrSumRate hMN R b η₂ s₀ := by
  simp only [qrSumRate_def, qrDeviceRate_def]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have h1 : 0 < 1 + ‖R (Fin.castLE hMN m) m‖ ^ 2 * η₁ m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2 := by
    have hnn : 0 ≤ ‖R (Fin.castLE hMN m) m‖ ^ 2 * η₁ m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2 :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (hη₁ m)) (sq_nonneg _)
    linarith
  have hle_arg :
      1 + ‖R (Fin.castLE hMN m) m‖ ^ 2 * η₁ m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2 ≤
        1 + ‖R (Fin.castLE hMN m) m‖ ^ 2 * η₂ m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2 := by
    gcongr
    exact hle m
  exact (Real.logb_le_logb hb h1 (lt_of_lt_of_le h1 hle_arg)).mpr hle_arg

/-- **Ergodic QR-SIC reflection-coefficient monotonicity** (Section 5): for `M ≤ N`, base `b > 1`,
and `0 ≤ η₁ ≤ η₂`, the ergodic QR-SIC sum rate is monotonically nondecreasing in `η`. -/
theorem qrErgodicSumRate_mono_reflection (sys : SDMABackComSystem) (hMN : sys.M ≤ sys.N)
    (R : Matrix (Fin sys.N) (Fin sys.M) ℂ) {b : ℝ} (hb : 1 < b)
    {η₁ η₂ : Fin sys.M → ℝ} (hη₁ : ∀ m, 0 ≤ η₁ m) (hle : ∀ m, η₁ m ≤ η₂ m) :
    sys.qrErgodicSumRate hMN R b η₁ ≤ sys.qrErgodicSumRate hMN R b η₂ := by
  simp only [qrErgodicSumRate_def, qrErgodicDeviceRate_def]
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hlogb_nn : 0 ≤ Real.logb b (Real.exp 1) := by
    rw [Real.logb, Real.log_exp, one_div]
    exact inv_nonneg.mpr (Real.log_pos hb).le
  refine mul_le_mul_of_nonneg_left ?_ hlogb_nn
  have h1 :
      sys.power * ‖R (Fin.castLE hMN m) m‖ ^ 2 * η₁ m *
          ∑ k : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer k‖ ^ 2 ∈ Set.Ici (0 : ℝ) :=
    mul_nonneg (mul_nonneg (mul_nonneg sys.power_pos.le (sq_nonneg _)) (hη₁ m))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2 :
      sys.power * ‖R (Fin.castLE hMN m) m‖ ^ 2 * η₂ m *
          ∑ k : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer k‖ ^ 2 ∈ Set.Ici (0 : ℝ) :=
    mul_nonneg
      (mul_nonneg (mul_nonneg sys.power_pos.le (sq_nonneg _)) (le_trans (hη₁ m) (hle m)))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have harg :
      sys.power * ‖R (Fin.castLE hMN m) m‖ ^ 2 * η₁ m *
          ∑ k : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer k‖ ^ 2 ≤
        sys.power * ‖R (Fin.castLE hMN m) m‖ ^ 2 * η₂ m *
          ∑ k : Fin sys.K, ‖sys.bdChannel m ⬝ᵥ sys.beamformer k‖ ^ 2 := by
    gcongr
    · exact mul_nonneg sys.power_pos.le (sq_nonneg _)
    · exact hle m
  exact Real.strictMonoOn_expScaledE1.monotoneOn h1 h2 harg

/-- **Instantaneous QR-SIC rate vs. MAC sum capacity**: for `M ≤ N`, base `b > 1`, any unitary QR
factorization `sys.whitenedChannelMatrix = Q * R`, any `η ≥ 0`, and any broadcast vector `s₀`, the
QR-SIC sum rate never exceeds the MAC sum capacity. -/
theorem qrSumRate_le_macSumCapacity (sys : SDMABackComSystem)
    (hMN : sys.M ≤ sys.N) {b : ℝ} (hb : 1 < b)
    {Q : Matrix (Fin sys.N) (Fin sys.N) ℂ} {R : Matrix (Fin sys.N) (Fin sys.M) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin sys.N) ℂ) (hR : R.IsUpperTriangularRect)
    (hQR : sys.whitenedChannelMatrix = Q * R)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) (s₀ : Fin sys.N → ℂ) :
    sys.qrSumRate hMN R b η s₀ ≤ sys.macSumCapacity b η s₀ := by
  let T : Matrix (Fin sys.N) (Fin sys.M) ℂ := R * sys.powerAllocDiag η s₀
  have hT : T.IsUpperTriangularRect := by
    intro i j hij
    simp only [T, powerAllocDiag_def, Matrix.mul_diagonal, hR.apply hij, zero_mul]
  have hA : sys.whitenedChannelMatrix * sys.powerAllocDiag η s₀ = Q * T := by
    rw [hQR, Matrix.mul_assoc]
  have hlog := Matrix.sum_log_one_add_diag_normSq_le_log_det_re_of_unitary_mul hMN hQ hT hA
  simp only [RCLike.re_eq_complex_re] at hlog
  have hdiag_norm : ∀ m : Fin sys.M,
      ‖T (Fin.castLE hMN m) m‖ ^ 2 =
        ‖R (Fin.castLE hMN m) m‖ ^ 2 * η m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2 := by
    intro m
    simp only [T, powerAllocDiag_def, Matrix.mul_diagonal, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hη m)]
    ring
  simp_rw [hdiag_norm] at hlog
  have hlogb_nn : 0 ≤ (Real.log b)⁻¹ := inv_nonneg.mpr (Real.log_pos hb).le
  have hmul := mul_le_mul_of_nonneg_left hlog hlogb_nn
  rw [sys.macSumCapacity_eq_logb_det_re_one_add_mul b hη s₀]
  simp only [qrSumRate_def, qrDeviceRate_def, Real.logb, div_eq_inv_mul, Finset.mul_sum]
    at hmul ⊢
  exact hmul

private lemma log_re_det_one_add_le_trace_re {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) :
    Real.log (1 + A).det.re ≤ A.trace.re := by
  let M : Matrix (Fin N) (Fin N) ℂ := 1 + A
  have hM : M.PosDef := Matrix.PosDef.one.add_posSemidef hA
  let ev : Fin N → ℝ := hM.isHermitian.eigenvalues
  have hev_pos : ∀ i : Fin N, 0 < ev i := fun i ↦ hM.eigenvalues_pos i
  have hdet : M.det.re = ∏ i : Fin N, ev i := by
    have hprod : ((∏ i : Fin N, ev i : ℝ) : ℂ) = ∏ i : Fin N, (ev i : ℂ) :=
      map_prod Complex.ofRealHom ev Finset.univ
    rw [hM.isHermitian.det_eq_prod_eigenvalues]
    change (∏ i : Fin N, (ev i : ℂ)).re = ∏ i : Fin N, ev i
    rw [← hprod, Complex.ofReal_re]
  let U : Matrix (Fin N) (Fin N) ℂ :=
    (hM.isHermitian.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hmul_U : star U * U = 1 := Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary
  have hspec := hM.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have htr_M : M.trace = (U * Matrix.diagonal (Complex.ofReal ∘ ev) * star U).trace :=
    congrArg Matrix.trace hspec
  rw [Matrix.trace_mul_cycle, hmul_U, Matrix.one_mul, Matrix.trace_diagonal] at htr_M
  have htr_ev : (∑ i : Fin N, ev i) = (N : ℝ) + A.trace.re := by
    have hre := congrArg Complex.re htr_M
    simp only [M, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, Complex.re_sum,
      Function.comp_apply, Complex.ofReal_re] at hre
    exact hre.symm
  rw [hdet, Real.log_prod fun i _ ↦ (hev_pos i).ne']
  calc ∑ i : Fin N, Real.log (ev i)
      ≤ ∑ i : Fin N, (ev i - 1) :=
        Finset.sum_le_sum fun i _ ↦ Real.log_le_sub_one_of_pos (hev_pos i)
    _ = (∑ i : Fin N, ev i) - (N : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
    _ = A.trace.re := by linarith

private lemma trace_re_sum_macCovTerm (sys : SDMABackComSystem)
    (η : Fin sys.M → ℝ) (s₀ : Fin sys.N → ℂ) :
    (∑ m : Fin sys.M, sys.macCovTerm η s₀ m).trace.re =
      ∑ m : Fin sys.M,
        η m * ‖sys.bdChannel m ⬝ᵥ s₀‖ ^ 2 *
          ∑ i : Fin sys.N, ‖sys.whitenedChannelVec m i‖ ^ 2 := by
  rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Matrix.trace, Matrix.diag, macCovTerm_def, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Complex.real_smul, Complex.re_sum,
    Complex.re_ofReal_mul, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, Finset.mul_sum]

private lemma integrable_normSq_dotProduct_stdComplexGaussian {K : ℕ} (v : Fin K → ℂ) :
    MeasureTheory.Integrable (fun x : Fin K → ℂ ↦ ‖v ⬝ᵥ x‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin K → ℂ) 1) := by
  have hpow : MeasureTheory.Integrable (fun t : ℝ ↦ t) (ProbabilityTheory.expMeasure 1) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1
  have hmul : MeasureTheory.Integrable
      (fun t : ℝ ↦ (∑ k : Fin K, ‖v k‖ ^ 2) * t) (ProbabilityTheory.expMeasure 1) :=
    hpow.const_mul _
  have hid_map : MeasureTheory.Integrable (fun y : ℝ ↦ y)
      ((ProbabilityTheory.expMeasure 1).map (fun t : ℝ ↦ (∑ k : Fin K, ‖v k‖ ^ 2) * t)) :=
    (MeasureTheory.integrable_map_measure (by fun_prop) (by fun_prop)).mpr hmul
  rw [← ProbabilityTheory.map_normSq_dotProduct_stdComplexGaussian v] at hid_map
  exact (MeasureTheory.integrable_map_measure (by fun_prop) (by fun_prop)).mp hid_map

/-- **Bochner integrability of the instantaneous MAC sum capacity**: for `b > 1` and `η ≥ 0`,
`x ↦ sys.macSumCapacity b η (sys.broadcastSignal x)` is integrable under the standard circularly
symmetric complex Gaussian broadcast distribution `properComplexGaussianMeasure 0 1`. -/
theorem integrable_macSumCapacity_broadcast (sys : SDMABackComSystem)
    {b : ℝ} (hb : 1 < b) {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) :
    MeasureTheory.Integrable
      (fun x : Fin sys.K → ℂ ↦ sys.macSumCapacity b η (sys.broadcastSignal x))
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin sys.K → ℂ) 1) := by
  have hcont_bs : Continuous sys.broadcastSignal := by
    rw [continuous_pi_iff]
    intro i
    simp only [broadcastSignal_apply]
    fun_prop
  have hcont_mat : Continuous (fun x : Fin sys.K → ℂ ↦
      (1 + ∑ m : Fin sys.M, sys.macCovTerm η (sys.broadcastSignal x) m).det.re) := by
    simp only [macCovTerm_def]
    refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
    fun_prop
  have hcont : Continuous (fun x : Fin sys.K → ℂ ↦
      sys.macSumCapacity b η (sys.broadcastSignal x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    have hdet_pos : 0 < (1 + ∑ m : Fin sys.M,
        sys.macCovTerm η (sys.broadcastSignal x) m).det.re := by
      have h0 := (sys.posDef_one_add_sum_macCovTerm hη (sys.broadcastSignal x)).det_pos
      rcases Complex.nonneg_iff.mp h0.le with ⟨hre, him⟩
      exact lt_of_le_of_ne hre fun h0re ↦ h0.ne' (Complex.ext h0re.symm him.symm)
    have hlog : ContinuousAt (fun x' : Fin sys.K → ℂ ↦
        Real.log (1 + ∑ m : Fin sys.M, sys.macCovTerm η (sys.broadcastSignal x') m).det.re) x :=
      ContinuousAt.comp (g := Real.log) (Real.continuousAt_log hdet_pos.ne')
        hcont_mat.continuousAt
    simpa only [macSumCapacity_def, Real.logb] using hlog.div_const (Real.log b)
  let bound : (Fin sys.K → ℂ) → ℝ := fun x ↦
    (Real.log b)⁻¹ * ∑ m : Fin sys.M,
      (η m * sys.power * ∑ i : Fin sys.N, ‖sys.whitenedChannelVec m i‖ ^ 2) *
        ‖(fun k : Fin sys.K ↦ sys.bdChannel m ⬝ᵥ sys.beamformer k) ⬝ᵥ x‖ ^ 2
  have hbound_int : MeasureTheory.Integrable bound
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin sys.K → ℂ) 1) := by
    refine MeasureTheory.Integrable.const_mul ?_ _
    refine MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ ?_
    exact (integrable_normSq_dotProduct_stdComplexGaussian _).const_mul _
  refine hbound_int.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hnonneg : 0 ≤ sys.macSumCapacity b η (sys.broadcastSignal x) := by
    have homa := sys.omaSumRate_le_macSumCapacity hb (fun _ ↦ le_rfl)
      (by simp) hη (sys.broadcastSignal x)
    simpa only [omaSumRate_def, zero_mul, Finset.sum_const_zero] using homa
  rw [Real.norm_eq_abs, abs_of_nonneg hnonneg, macSumCapacity_def, Real.logb, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.log_pos hb).le)
  have hpsd : (∑ m : Fin sys.M, sys.macCovTerm η (sys.broadcastSignal x) m).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun m _ ↦
      sys.posSemidef_macCovTerm hη (sys.broadcastSignal x) m
  have hle := (log_re_det_one_add_le_trace_re hpsd).trans_eq
    (trace_re_sum_macCovTerm sys η (sys.broadcastSignal x))
  refine hle.trans_eq (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [normSq_bdChannel_dotProduct_broadcastSignal]
  ring

/-- **Ergodic QR-SIC sum rate vs. ergodic MAC sum capacity**: for `M ≤ N`, base `b > 1`,
any unitary QR factorization `sys.whitenedChannelMatrix = Q * R`, and any `η ≥ 0`, the ergodic
QR-SIC sum rate never exceeds the expected MAC sum capacity over `x ~ CN(0, I_K)`. -/
theorem qrErgodicSumRate_le_ergodicMacSumCapacity (sys : SDMABackComSystem)
    (hMN : sys.M ≤ sys.N) {b : ℝ} (hb : 1 < b)
    {Q : Matrix (Fin sys.N) (Fin sys.N) ℂ} {R : Matrix (Fin sys.N) (Fin sys.M) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin sys.N) ℂ) (hR : R.IsUpperTriangularRect)
    (hQR : sys.whitenedChannelMatrix = Q * R)
    {η : Fin sys.M → ℝ} (hη : ∀ m, 0 ≤ η m) :
    sys.qrErgodicSumRate hMN R b η ≤
      ∫ x : Fin sys.K → ℂ, sys.macSumCapacity b η (sys.broadcastSignal x)
        ∂(TauCeti.Probability.properComplexGaussianMeasure (0 : Fin sys.K → ℂ) 1) := by
  rw [← sys.integral_qrSumRate_broadcast_eq hMN R b hη]
  refine MeasureTheory.integral_mono ?_ (sys.integrable_macSumCapacity_broadcast hb hη)
    fun x ↦ sys.qrSumRate_le_macSumCapacity hMN hb hQ hR hQR hη (sys.broadcastSignal x)
  simp_rw [qrSumRate_def]
  exact MeasureTheory.integrable_finsetSum Finset.univ
    fun m _ ↦ sys.integrable_qrDeviceRate_broadcast hMN R b m (hη m)

/-- **Overloaded system (`M > N`) nullspace & upper-triangular equalizer obstruction** (Remark 5):
whenever `sys.N < sys.M`, every `N × M` complex matrix `A` has a nontrivial right kernel
(`∃ v ≠ 0, A *ᵥ v = 0`), and every `M × N` linear equalizer `B` making `B * A` upper triangular
forces at least one diagonal entry `(B * A) m m` to vanish. -/
theorem overloaded_matrix_ker_nontrivial (sys : SDMABackComSystem)
    (hNM : sys.N < sys.M) (A : Matrix (Fin sys.N) (Fin sys.M) ℂ) :
    (∃ v : Fin sys.M → ℂ, v ≠ 0 ∧ A *ᵥ v = 0) ∧
      (∀ B : Matrix (Fin sys.M) (Fin sys.N) ℂ,
        (B * A).IsUpperTriangular → ∃ m : Fin sys.M, (B * A) m m = 0) := by
  have hrank : Module.finrank ℂ (Fin sys.N → ℂ) < Module.finrank ℂ (Fin sys.M → ℂ) := by
    simpa only [Module.finrank_fin_fun] using hNM
  obtain ⟨v, hv_ker, hv_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hrank)
  have hv_mul : A *ᵥ v = 0 := by
    rw [← Matrix.mulVecLin_apply]
    exact hv_ker
  refine ⟨⟨v, hv_ne, hv_mul⟩, fun B hUT ↦ ?_⟩
  have hBAv : (B * A) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, hv_mul, Matrix.mulVec_zero]
  have hdet : (B * A).det = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff (M := B * A)).mp ⟨v, hv_ne, hBAv⟩
  rw [Matrix.det_of_isUpperTriangular hUT, Finset.prod_eq_zero_iff] at hdet
  obtain ⟨m, _, hm⟩ := hdet
  exact ⟨m, hm⟩

end SDMABackComSystem

end Papers.arxiv_2105_14830
