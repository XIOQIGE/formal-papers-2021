module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Ma, Shuaishuai Guo, Haixia Zhang,
   Yuguang Fang, Dongfeng Yuan, "Joint Beamforming and Reflecting Design in Reconfigurable
   Intelligent Surface-Aided Multi-User Communication Systems", arXiv:2101.02904 (v1),
   https://arxiv.org/abs/2101.02904. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_02904.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.Order.MonotoneConvergence
import Papers.arxiv_2101_02904.PerfectCSI

/-!
# Cascaded Channel Estimation and Alternating Design with Cascaded CSI

Formalization of Section IV, Section V-B (effective sum rate), and Appendix C of Ma, Guo,
Zhang, Fang, and Yuan (`arXiv:2101.02904v1`): uplink cascaded channel `H_k = G diag(h_{r,k})`,
DFT pilot orthogonality, LS pseudo-inverse estimation and probabilistic Bochner-expectation MSE
(Section IV-A, Eq. (40)), cascaded-CSI SINR `γ_k^{im}` and closed-form alternating optimization
in Propositions 5–8 / Algorithm 2 (Section IV-B, Appendix C), and pilot-overhead effective sum
rate `R̃` (Section V-B).

## Source correspondence

- `Arxiv_MXY.tex` Section IV-A (`\label{m1}`, Eq. (40)),
  Section IV-B (Propositions 5–8, `\label{alpha-im}`, `\label{ww-im}`, `\label{beta-im}`,
  `\label{lamm-im}`, `\label{phi-im}`, `\label{angle-im}`, `\label{49}` Eq. (54),
  `\label{var-im}` Eq. (57)), Section V-B (line 852), Appendix C.

## Formalization notes

- Expected LS estimation MSE is formalized via Bochner integration over arbitrary measurable spaces
  for isotropic and entrywise white noise (`expected_frobeniusNormSq_mul_of_isotropic`,
  `expected_frobeniusNormSq_estimationError_dft`, `expected_frobeniusNormSq_lsError_dft`,
  `expected_frobeniusNormSq_lsError_dft_of_whiteNoise`), paired with an unconditional finite
  white-noise probability space witness (`exists_whiteNoise_probabilitySpace`) and a concrete
  probabilistic counterexample (`cascadedEstimationMSE_eq40_disproof`) refuting the printed
  Eq. (40) formula `P_k M σ_n^2 N / L` in favor of `M σ_n^2 N / (P_k^2 L)`.
- In Eq. (57) (`\label{var-im}`), `b_{i,k}^{im}` is written in the numerator of `ε_k^{im^{op}}`
  instead of `b_{k,k}^{im}`; `optEpsilonCascaded` uses `b_{k,k}^{im}`.
-/

public section

namespace Papers.arxiv_2101_02904

open scoped BigOperators Matrix ComplexConjugate

private lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  change z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma complex_star_mul_self_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, complex_mul_star_self, hz]; norm_num

private lemma star_dotProduct_symm {M : ℕ} (u v : Fin M → ℂ) :
    star u ⬝ᵥ v = star (star v ⬝ᵥ u) := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma hermitian_re_symm {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ} (hM : Mᴴ = M)
    (u v : Fin N → ℂ) : (star u ⬝ᵥ (M *ᵥ v)).re = (star v ⬝ᵥ (M *ᵥ u)).re := by
  rw [← Complex.conj_re (star v ⬝ᵥ (M *ᵥ u))]; congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
    starRingEnd_self_apply, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hMij : starRingEnd ℂ (M i j) = M j i := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM j) i
  rw [hMij]; ring

private lemma dotProduct_vecMulVec_mulVec {N : ℕ} (u b v : Fin N → ℂ) :
    star u ⬝ᵥ (Matrix.vecMulVec b (star b) *ᵥ v) = (star u ⬝ᵥ b) * (star b ⬝ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum,
    Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma quad_term_completing_square (a D : ℝ) (hD : 0 < D) (z β : ℂ) :
    2 * a * (star β * z).re - ‖β‖ ^ 2 * D =
      a ^ 2 * (‖z‖ ^ 2 / D) - D * ‖β - ((a : ℂ) * z) / (D : ℂ)‖ ^ 2 := by
  have hD0 : D ≠ 0 := ne_of_gt hD; set β₀ : ℂ := ((a : ℂ) * z) / (D : ℂ)
  have hexp : ‖β - β₀‖ ^ 2 = ‖β‖ ^ 2 + ‖β₀‖ ^ 2 - 2 * (β * starRingEnd ℂ β₀).re := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_sub]
  have hcr : (β * starRingEnd ℂ β₀).re = (a / D) * (star β * z).re := by
    rw [← Complex.conj_re]; change (star (β * star β₀)).re = _
    have hm : star β * β₀ = (((a / D : ℝ) : ℂ)) * (star β * z) := by simp only [β₀]; push_cast; ring
    rw [star_mul, star_star, mul_comm, hm, Complex.re_ofReal_mul]
  have hn : ‖β₀‖ ^ 2 = a ^ 2 * ‖z‖ ^ 2 / D ^ 2 := by
    simp only [β₀, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, div_pow, mul_pow,
      sq_abs]
  rw [hexp, hcr, hn]; field_simp [hD0]; ring

private lemma totalPowerDenom_pos {M K : ℕ} (h : Fin K → Fin M → ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    (w : Fin K → Fin M → ℂ) (k : Fin K) : 0 < ∑ i : Fin K, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq := by
  linarith [Finset.sum_nonneg fun (i : Fin K) (_ : i ∈ Finset.univ) ↦
    sq_nonneg ‖star (h k) ⬝ᵥ w i‖]

section UplinkCascadedChannelEstimation

/-- Uplink user-RIS-BS cascaded channel `H_k = G diag(h_{r,k}) ∈ ℂ^{M × N}`. -/
def uplinkCascadedChannel {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (h_r_k : Fin N → ℂ) :
    Matrix (Fin M) (Fin N) ℂ := G * Matrix.diagonal h_r_k

@[simp]
theorem uplinkCascadedChannel_apply {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ) (h_r_k : Fin N → ℂ)
    (m : Fin M) (n : Fin N) : uplinkCascadedChannel G h_r_k m n = G m n * h_r_k n := by
  simp [uplinkCascadedChannel, Matrix.mul_diagonal]

/-- Uplink pilot reformulation `(G Φ) h_{r,k} = H_k φ` (Eq. 37). -/
theorem mulVec_risPhaseMatrix_eq_uplinkCascadedChannel {M N : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (φ h_r_k : Fin N → ℂ) :
    (G * risPhaseMatrix φ) *ᵥ h_r_k = uplinkCascadedChannel G h_r_k *ᵥ φ := by
  ext m; simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, uplinkCascadedChannel_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single n (fun j _ hj ↦ by simp [risPhaseMatrix_apply_ne φ hj])
    (fun h ↦ (h (Finset.mem_univ n)).elim), risPhaseMatrix_apply_same]; ring

/-- `N × L` discrete Fourier transform (DFT) RIS pilot matrix `Ψ_{n,l} = exp(2π j n l / L)`. -/
noncomputable def dftPilotMatrix (N L : ℕ) : Matrix (Fin N) (Fin L) ℂ :=
  Matrix.of fun n l ↦ Complex.exp (2 * Real.pi * (n.1 : ℝ) * (l.1 : ℝ) / (L : ℝ) * Complex.I)

private lemma dft_root_ne_one {L : ℕ} (hL : 0 < L) {d : ℤ} (hd_ne : d ≠ 0) (hd_lt : |d| < (L : ℤ)) :
    Complex.exp (2 * Real.pi * (d : ℝ) / (L : ℝ) * Complex.I) ≠ 1 := by
  intro h1; rcases Complex.exp_eq_one_iff.mp h1 with ⟨k, hk⟩
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hd_eq : d = k * (L : ℤ) := by
    apply Int.cast_injective (α := ℂ); rw [Int.cast_mul, Int.cast_natCast]
    refine (div_eq_iff (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL))).mp (mul_right_cancel₀ h2piI ?_)
    rw [← hk]; push_cast; ring
  have habs : |k| * (L : ℤ) < (L : ℤ) := by
    calc |k| * (L : ℤ) = |k| * |(L : ℤ)| := by rw [abs_of_pos (Int.natCast_pos.mpr hL)]
      _ = |d| := by rw [← abs_mul, ← hd_eq]
      _ < (L : ℤ) := hd_lt
  have hk0 : k = 0 := by rcases abs_lt.mp (by nlinarith : |k| < 1) with ⟨_, _⟩; omega
  exact hd_ne (by simp [hd_eq, hk0])

/-- Row orthogonality `Ψ Ψ^H = L I_N` of the `N × L` DFT pilot matrix when `N ≤ L`. -/
theorem dftPilotMatrix_mul_conjTranspose {N L : ℕ} (hL : 0 < L) (hNL : N ≤ L) :
    dftPilotMatrix N L * (dftPilotMatrix N L)ᴴ = (L : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dftPilotMatrix,
    Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  set d : ℤ := (i.1 : ℤ) - (j.1 : ℤ)
  set ω : ℂ := Complex.exp (2 * Real.pi * (d : ℝ) / (L : ℝ) * Complex.I)
  have hterm : ∀ l : Fin L,
      Complex.exp (2 * Real.pi * (i.1 : ℝ) * (l.1 : ℝ) / (L : ℝ) * Complex.I) *
        star (Complex.exp (2 * Real.pi * (j.1 : ℝ) * (l.1 : ℝ) / (L : ℝ) * Complex.I)) =
      ω ^ l.1 := fun l ↦ by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    rw [← Complex.exp_add, ← Complex.exp_nat_mul]; congr 1; simp only [d]; push_cast; ring
  simp_rw [hterm]; rw [Fin.sum_univ_eq_sum_range]
  by_cases hij : i = j
  · subst hij; simp [ω, d]
  · have hd_ne : d ≠ 0 := fun hd0 ↦ hij (Fin.ext (by omega))
    have hd_lt : |d| < (L : ℤ) := by
      have hi : (i.1 : ℤ) < (L : ℤ) := Int.ofNat_lt.mpr (lt_of_lt_of_le i.2 hNL)
      have hj : (j.1 : ℤ) < (L : ℤ) := Int.ofNat_lt.mpr (lt_of_lt_of_le j.2 hNL)
      rw [abs_lt]; constructor <;> omega
    have hpow : ω ^ L = 1 := by
      dsimp only [ω]; rw [← Complex.exp_nat_mul]
      have harg : (L : ℂ) * (2 * Real.pi * (d : ℝ) / (L : ℝ) * Complex.I) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)]
      rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I d
    rw [geom_sum_eq (dft_root_ne_one hL hd_ne hd_lt) L, hpow]; simp [hij]

/-- Equivalent pilot training signal matrix `X = Ψ diag(P_k s) ∈ ℂ^{N × L}`. -/
def pilotTrainingMatrix {N L : ℕ} (Ψ : Matrix (Fin N) (Fin L) ℂ) (P_k : ℝ) (s : Fin L → ℂ) :
    Matrix (Fin N) (Fin L) ℂ := Ψ * Matrix.diagonal (fun l ↦ (P_k : ℂ) * s l)

/-- Training covariance `X X^H = (P_k^2 L) I_N` for DFT pilots with unit-modulus symbols `s`. -/
theorem pilotTrainingMatrix_dft_mul_conjTranspose {N L : ℕ} (hL : 0 < L) (hNL : N ≤ L)
    (P_k : ℝ) {s : Fin L → ℂ} (hs : ∀ l : Fin L, ‖s l‖ = 1) :
    pilotTrainingMatrix (dftPilotMatrix N L) P_k s *
      (pilotTrainingMatrix (dftPilotMatrix N L) P_k s)ᴴ =
      ((P_k ^ 2 * (L : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hdiag : Matrix.diagonal (fun l : Fin L ↦ (P_k : ℂ) * s l) *
      (Matrix.diagonal (fun l : Fin L ↦ (P_k : ℂ) * s l))ᴴ =
      ((P_k ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext l₁ l₂; simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Pi.star_apply]
    split_ifs with h12
    · have h1 : s l₁ * star (s l₁) = 1 := by rw [complex_mul_star_self, hs l₁]; norm_num
      have hm : ((P_k : ℂ) * s l₁) * star ((P_k : ℂ) * s l₁) =
          (P_k : ℂ) * (P_k : ℂ) * (s l₁ * star (s l₁)) := by
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
      rw [hm, h1, Complex.ofReal_pow, sq, mul_one]
    · simp
  simp only [pilotTrainingMatrix, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.diagonal _), hdiag, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, dftPilotMatrix_mul_conjTranspose hL hNL, smul_smul]; congr 1; push_cast; ring

/-- Right Moore-Penrose pseudo-inverse `X^+ = X^H (X X^H)^{-1}`. -/
noncomputable def rightPseudoInverse {N L : ℕ} (X : Matrix (Fin N) (Fin L) ℂ) :
    Matrix (Fin L) (Fin N) ℂ := Xᴴ * (X * Xᴴ)⁻¹

/-- Right inverse property `X X^+ = I_N` whenever `IsUnit (X * Xᴴ)`. -/
theorem mul_rightPseudoInverse_eq_one {N L : ℕ} {X : Matrix (Fin N) (Fin L) ℂ}
    (hX : IsUnit (X * Xᴴ)) : X * rightPseudoInverse X = 1 := by
  unfold rightPseudoInverse; rw [← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX)

/-- Least-squares (LS) cascaded channel estimate `Ĥ_k = Y_k X^+`. -/
noncomputable def lsCascadedEstimate {M N L : ℕ} (Y_k : Matrix (Fin M) (Fin L) ℂ)
    (X : Matrix (Fin N) (Fin L) ℂ) : Matrix (Fin M) (Fin N) ℂ := Y_k * rightPseudoInverse X

/-- LS estimation error `H_k - Ĥ_k = -N X^+` when `Y_k = H_k X + N` (Eq. 39). -/
theorem uplinkCascadedChannel_sub_lsCascadedEstimate {M N L : ℕ}
    (H_k : Matrix (Fin M) (Fin N) ℂ) (X : Matrix (Fin N) (Fin L) ℂ)
    (N_noise : Matrix (Fin M) (Fin L) ℂ) (hX : IsUnit (X * Xᴴ)) :
    H_k - lsCascadedEstimate (H_k * X + N_noise) X = -(N_noise * rightPseudoInverse X) := by
  unfold lsCascadedEstimate
  rw [Matrix.add_mul, Matrix.mul_assoc, mul_rightPseudoInverse_eq_one hX, Matrix.mul_one]; abel

/-- Squared Frobenius norm `‖A‖_F^2 = ∑_{m,n} |A_{m,n}|^2`. -/
noncomputable def frobeniusNormSq {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) : ℝ :=
  ∑ m : Fin M, ∑ n : Fin N, ‖A m n‖ ^ 2

theorem frobeniusNormSq_nonneg {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) : 0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Trace identity `‖A‖_F^2 = Re(Tr(A A^H))`. -/
theorem frobeniusNormSq_eq_trace_re {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ) :
    frobeniusNormSq A = (A * Aᴴ).trace.re := by
  unfold frobeniusNormSq; rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [complex_mul_star_self, Complex.ofReal_re]

/-- Closed-form right pseudo-inverse `X^+ = (P_k^2 L)^{-1} X^H` for DFT pilot training. -/
theorem rightPseudoInverse_dft_eq {N L : ℕ} (hL : 0 < L) (hNL : N ≤ L) {P_k : ℝ} (hP : P_k ≠ 0)
    {s : Fin L → ℂ} (hs : ∀ l : Fin L, ‖s l‖ = 1) :
    rightPseudoInverse (pilotTrainingMatrix (dftPilotMatrix N L) P_k s) =
      (((P_k ^ 2 * (L : ℝ))⁻¹ : ℝ) : ℂ) •
        (pilotTrainingMatrix (dftPilotMatrix N L) P_k s)ᴴ := by
  set X := pilotTrainingMatrix (dftPilotMatrix N L) P_k s; set c : ℝ := P_k ^ 2 * (L : ℝ)
  have hc_ne : c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hP) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL))
  have hinv : (X * Xᴴ)⁻¹ = ((c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [pilotTrainingMatrix_dft_mul_conjTranspose hL hNL P_k hs, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_ne, Complex.ofReal_one,
      one_smul]
  unfold rightPseudoInverse; rw [hinv, Matrix.mul_smul, Matrix.mul_one]

/-- Squared Frobenius norm `‖X^+‖_F^2 = N / (P_k^2 L)` of the DFT pilot pseudo-inverse. -/
theorem frobeniusNormSq_rightPseudoInverse_dft {N L : ℕ} (hL : 0 < L) (hNL : N ≤ L)
    {P_k : ℝ} (hP : P_k ≠ 0) {s : Fin L → ℂ} (hs : ∀ l : Fin L, ‖s l‖ = 1) :
    frobeniusNormSq (rightPseudoInverse (pilotTrainingMatrix (dftPilotMatrix N L) P_k s)) =
      (N : ℝ) / (P_k ^ 2 * (L : ℝ)) := by
  set X := pilotTrainingMatrix (dftPilotMatrix N L) P_k s; set c : ℝ := P_k ^ 2 * (L : ℝ)
  have hc_ne : c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hP) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL))
  rw [frobeniusNormSq_eq_trace_re, rightPseudoInverse_dft_eq hL hNL hP hs,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose]
  simp only [Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.trace_mul_comm Xᴴ X, pilotTrainingMatrix_dft_mul_conjTranspose hL hNL P_k hs,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  dsimp only [c]; field_simp [hc_ne]

/-- Deterministic squared Frobenius estimation error `‖N X^+‖_F^2 = ‖N X^H‖_F^2 / (P_k^2 L)^2`. -/
theorem frobeniusNormSq_estimationError_dft {M N L : ℕ} (hL : 0 < L) (hNL : N ≤ L)
    {P_k : ℝ} (hP : P_k ≠ 0) {s : Fin L → ℂ} (hs : ∀ l : Fin L, ‖s l‖ = 1)
    (N_noise : Matrix (Fin M) (Fin L) ℂ) :
    frobeniusNormSq
      (N_noise * rightPseudoInverse (pilotTrainingMatrix (dftPilotMatrix N L) P_k s)) =
      frobeniusNormSq (N_noise * (pilotTrainingMatrix (dftPilotMatrix N L) P_k s)ᴴ) /
        (P_k ^ 2 * (L : ℝ)) ^ 2 := by
  rw [rightPseudoInverse_dft_eq hL hNL hP hs, Matrix.mul_smul]; unfold frobeniusNormSq
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, abs_inv, ← Finset.mul_sum, inv_pow, sq_abs, div_eq_inv_mul]

/-- Corrected expected LS cascaded channel estimation MSE
`𝔼[‖H_k - Ĥ_k‖_F^2] = M σ_n^2 N / (P_k^2 L)` (corrected Eq. 40). -/
noncomputable def expectedCascadedEstimationMSE (M N L : ℕ) (P_k σ_nSq : ℝ) : ℝ :=
  (M : ℝ) * σ_nSq * (N : ℝ) / (P_k ^ 2 * (L : ℝ))

/-- Exact MSE identity for square DFT pilot training (`N = L`):
`‖N X^+‖_F^2 = Re(Tr(N N^H)) / (P_k^2 L)`. -/
theorem frobeniusNormSq_estimationError_dft_of_square {M L : ℕ} (hL : 0 < L)
    {P_k : ℝ} (hP : P_k ≠ 0) {s : Fin L → ℂ} (hs : ∀ l : Fin L, ‖s l‖ = 1)
    (N_noise : Matrix (Fin M) (Fin L) ℂ) :
    frobeniusNormSq
      (N_noise * rightPseudoInverse (pilotTrainingMatrix (dftPilotMatrix L L) P_k s)) =
      (N_noise * N_noiseᴴ).trace.re / (P_k ^ 2 * (L : ℝ)) := by
  set X := pilotTrainingMatrix (dftPilotMatrix L L) P_k s; set c : ℝ := P_k ^ 2 * (L : ℝ)
  have hc_ne : c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hP) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL))
  have hXHX : Xᴴ * X = (c : ℂ) • (1 : Matrix (Fin L) (Fin L) ℂ) := by
    have hmul : X * (((c⁻¹ : ℝ) : ℂ) • Xᴴ) = 1 := by
      rw [Matrix.mul_smul, pilotTrainingMatrix_dft_mul_conjTranspose hL le_rfl P_k hs, smul_smul,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hc_ne, Complex.ofReal_one, one_smul]
    have hinv := mul_eq_one_comm.mp hmul; rw [Matrix.smul_mul] at hinv
    rw [← one_smul ℂ (Xᴴ * X), ← Complex.ofReal_one, ← mul_inv_cancel₀ hc_ne, Complex.ofReal_mul,
      ← smul_smul, hinv]
  rw [frobeniusNormSq_estimationError_dft hL le_rfl hP hs N_noise, frobeniusNormSq_eq_trace_re]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Xᴴ X, hXHX, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; dsimp only [c]; field_simp [hc_ne]

/-- Expected squared Frobenius norm `𝔼[‖N A‖_F^2] = M σ_n^2 ‖A‖_F^2` under isotropic second-order
noise covariance `𝔼[N^H N] = M σ_n^2 I_L`. -/
theorem expected_frobeniusNormSq_mul_of_isotropic {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {M N L : ℕ} {σ_nSq : ℝ}
    (A : Matrix (Fin L) (Fin N) ℂ) (N_noise : Ω → Matrix (Fin M) (Fin L) ℂ)
    (hInt : ∀ l₁ l₂ : Fin L,
      MeasureTheory.Integrable (fun ω ↦ ((N_noise ω)ᴴ * N_noise ω) l₁ l₂) μ)
    (hCov : ∀ l₁ l₂ : Fin L,
      ∫ ω, ((N_noise ω)ᴴ * N_noise ω) l₁ l₂ ∂μ =
        if l₁ = l₂ then (((M : ℝ) * σ_nSq : ℝ) : ℂ) else 0) :
    ∫ ω, frobeniusNormSq (N_noise ω * A) ∂μ = (M : ℝ) * σ_nSq * frobeniusNormSq A := by
  have hpt : ∀ ω : Ω, frobeniusNormSq (N_noise ω * A) =
      ∑ l₁ : Fin L, ∑ l₂ : Fin L,
        (((N_noise ω)ᴴ * N_noise ω) l₁ l₂ * (A * Aᴴ) l₂ l₁).re := fun ω ↦ by
    have htr : ((N_noise ω * A) * (N_noise ω * A)ᴴ).trace =
        (((N_noise ω)ᴴ * N_noise ω) * (A * Aᴴ)).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc (N_noise ω) A,
        Matrix.trace_mul_comm (N_noise ω), ← Matrix.mul_assoc A Aᴴ,
        Matrix.mul_assoc (A * Aᴴ), Matrix.trace_mul_comm (A * Aᴴ)]
    rw [frobeniusNormSq_eq_trace_re, htr, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
    simp only [Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  have hIntProd : ∀ l₁ l₂ : Fin L,
      MeasureTheory.Integrable
        (fun ω ↦ ((N_noise ω)ᴴ * N_noise ω) l₁ l₂ * (A * Aᴴ) l₂ l₁) μ :=
    fun l₁ l₂ ↦ (hInt l₁ l₂).mul_const ((A * Aᴴ) l₂ l₁)
  have hIntRe : ∀ l₁ l₂ : Fin L,
      MeasureTheory.Integrable
        (fun ω ↦ (((N_noise ω)ᴴ * N_noise ω) l₁ l₂ * (A * Aᴴ) l₂ l₁).re) μ :=
    fun l₁ l₂ ↦ Complex.reCLM.integrable_comp (hIntProd l₁ l₂)
  simp_rw [hpt]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun l₁ _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun l₂ _ ↦ hIntRe l₁ l₂]
  have hterm : ∀ l₁ : Fin L,
      ∫ ω, ∑ l₂ : Fin L, (((N_noise ω)ᴴ * N_noise ω) l₁ l₂ * (A * Aᴴ) l₂ l₁).re ∂μ =
        (M : ℝ) * σ_nSq * ((A * Aᴴ) l₁ l₁).re := fun l₁ ↦ by
    rw [MeasureTheory.integral_finsetSum Finset.univ fun l₂ _ ↦ hIntRe l₁ l₂]
    have hinner : ∀ l₂ : Fin L,
        ∫ ω, (((N_noise ω)ᴴ * N_noise ω) l₁ l₂ * (A * Aᴴ) l₂ l₁).re ∂μ =
          if l₁ = l₂ then (M : ℝ) * σ_nSq * ((A * Aᴴ) l₁ l₁).re else 0 := fun l₂ ↦ by
      have hre := Complex.reCLM.integral_comp_comm (hIntProd l₁ l₂)
      simp only [Complex.reCLM_apply] at hre
      rw [hre, MeasureTheory.integral_mul_const, hCov l₁ l₂]
      split_ifs with h12
      · subst h12; rw [Complex.re_ofReal_mul]
      · simp
    simp_rw [hinner]
    rw [Finset.sum_eq_single l₁ (fun l₂ _ hne ↦ by simp [Ne.symm hne])
      (fun h ↦ (h (Finset.mem_univ l₁)).elim)]
    simp
  simp_rw [hterm]
  rw [← Finset.mul_sum, frobeniusNormSq_eq_trace_re, Matrix.trace, Complex.re_sum]
  rfl

/-- Expected LS estimation MSE `𝔼[‖N X^+‖_F^2] = M σ_n^2 N / (P_k^2 L)` under DFT pilot
training and isotropic second-order noise covariance. -/
theorem expected_frobeniusNormSq_estimationError_dft {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {M N L : ℕ} (hL : 0 < L) (hNL : N ≤ L)
    {P_k σ_nSq : ℝ} (hP : P_k ≠ 0) {s : Fin L → ℂ} (hs : ∀ l : Fin L, ‖s l‖ = 1)
    (N_noise : Ω → Matrix (Fin M) (Fin L) ℂ)
    (hInt : ∀ l₁ l₂ : Fin L,
      MeasureTheory.Integrable (fun ω ↦ ((N_noise ω)ᴴ * N_noise ω) l₁ l₂) μ)
    (hCov : ∀ l₁ l₂ : Fin L,
      ∫ ω, ((N_noise ω)ᴴ * N_noise ω) l₁ l₂ ∂μ =
        if l₁ = l₂ then (((M : ℝ) * σ_nSq : ℝ) : ℂ) else 0) :
    ∫ ω, frobeniusNormSq
        (N_noise ω * rightPseudoInverse (pilotTrainingMatrix (dftPilotMatrix N L) P_k s)) ∂μ =
      expectedCascadedEstimationMSE M N L P_k σ_nSq := by
  rw [expected_frobeniusNormSq_mul_of_isotropic _ N_noise hInt hCov,
    frobeniusNormSq_rightPseudoInverse_dft hL hNL hP hs]
  unfold expectedCascadedEstimationMSE; ring

/-- Expected LS cascaded channel estimation MSE
`𝔼[‖H_k - Ĥ_k‖_F^2] = M σ_n^2 N / (P_k^2 L)` under DFT pilot training and isotropic noise. -/
theorem expected_frobeniusNormSq_lsError_dft {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {M N L : ℕ} (hL : 0 < L) (hNL : N ≤ L)
    {P_k σ_nSq : ℝ} (hP : P_k ≠ 0) {s : Fin L → ℂ} (hs : ∀ l : Fin L, ‖s l‖ = 1)
    (H_k : Matrix (Fin M) (Fin N) ℂ) (N_noise : Ω → Matrix (Fin M) (Fin L) ℂ)
    (hInt : ∀ l₁ l₂ : Fin L,
      MeasureTheory.Integrable (fun ω ↦ ((N_noise ω)ᴴ * N_noise ω) l₁ l₂) μ)
    (hCov : ∀ l₁ l₂ : Fin L,
      ∫ ω, ((N_noise ω)ᴴ * N_noise ω) l₁ l₂ ∂μ =
        if l₁ = l₂ then (((M : ℝ) * σ_nSq : ℝ) : ℂ) else 0) :
    let X := pilotTrainingMatrix (dftPilotMatrix N L) P_k s
    ∫ ω, frobeniusNormSq (H_k - lsCascadedEstimate (H_k * X + N_noise ω) X) ∂μ =
      expectedCascadedEstimationMSE M N L P_k σ_nSq := by
  dsimp only
  set X := pilotTrainingMatrix (dftPilotMatrix N L) P_k s
  set c : ℝ := P_k ^ 2 * (L : ℝ)
  have hc_ne : c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hP) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL))
  have hX : IsUnit (X * Xᴴ) := by
    rw [pilotTrainingMatrix_dft_mul_conjTranspose hL hNL P_k hs]
    refine isUnit_iff_exists.mpr ⟨((c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ), ?_, ?_⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hc_ne, Complex.ofReal_one, one_smul]
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hc_ne, Complex.ofReal_one, one_smul]
  have hneg : ∀ B : Matrix (Fin M) (Fin N) ℂ, frobeniusNormSq (-B) = frobeniusNormSq B := by
    intro B; unfold frobeniusNormSq; simp
  simp_rw [uplinkCascadedChannel_sub_lsCascadedEstimate H_k X _ hX, hneg]
  exact expected_frobeniusNormSq_estimationError_dft hL hNL hP hs N_noise hInt hCov

/-- Expected LS cascaded channel estimation MSE under entrywise uncorrelated white noise
`𝔼[(N_{m,l_1})^* N_{m,l_2}] = σ_n^2 δ_{l_1, l_2}`. -/
theorem expected_frobeniusNormSq_lsError_dft_of_whiteNoise {Ω : Type*} [MeasurableSpace Ω]
    {μ : MeasureTheory.Measure Ω} {M N L : ℕ} (hL : 0 < L) (hNL : N ≤ L)
    {P_k σ_nSq : ℝ} (hP : P_k ≠ 0) {s : Fin L → ℂ} (hs : ∀ l : Fin L, ‖s l‖ = 1)
    (H_k : Matrix (Fin M) (Fin N) ℂ) (N_noise : Ω → Matrix (Fin M) (Fin L) ℂ)
    (hInt : ∀ (m : Fin M) (l₁ l₂ : Fin L),
      MeasureTheory.Integrable (fun ω ↦ star (N_noise ω m l₁) * N_noise ω m l₂) μ)
    (hWhite : ∀ (m : Fin M) (l₁ l₂ : Fin L),
      ∫ ω, star (N_noise ω m l₁) * N_noise ω m l₂ ∂μ =
        if l₁ = l₂ then (σ_nSq : ℂ) else 0) :
    let X := pilotTrainingMatrix (dftPilotMatrix N L) P_k s
    ∫ ω, frobeniusNormSq (H_k - lsCascadedEstimate (H_k * X + N_noise ω) X) ∂μ =
      expectedCascadedEstimationMSE M N L P_k σ_nSq := by
  have hentry : ∀ (ω : Ω) (l₁ l₂ : Fin L),
      ((N_noise ω)ᴴ * N_noise ω) l₁ l₂ =
        ∑ m : Fin M, star (N_noise ω m l₁) * N_noise ω m l₂ := fun ω l₁ l₂ ↦ by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hInt' : ∀ l₁ l₂ : Fin L,
      MeasureTheory.Integrable (fun ω ↦ ((N_noise ω)ᴴ * N_noise ω) l₁ l₂) μ := fun l₁ l₂ ↦ by
    simp_rw [hentry]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun m _ ↦ hInt m l₁ l₂
  have hCov : ∀ l₁ l₂ : Fin L,
      ∫ ω, ((N_noise ω)ᴴ * N_noise ω) l₁ l₂ ∂μ =
        if l₁ = l₂ then (((M : ℝ) * σ_nSq : ℝ) : ℂ) else 0 := fun l₁ l₂ ↦ by
    simp_rw [hentry]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun m _ ↦ hInt m l₁ l₂]
    simp_rw [hWhite]
    split_ifs <;> simp
  exact expected_frobeniusNormSq_lsError_dft hL hNL hP hs H_k N_noise hInt' hCov

/-- Unconditional existence of a zero-mean white-noise probability space for any `L > 0` and
`σ_n^2 ≥ 0`, including the RIS regime `0 < M < N ≤ L`. -/
theorem exists_whiteNoise_probabilitySpace {M L : ℕ} (hL : 0 < L) {σ_nSq : ℝ} (hσ : 0 ≤ σ_nSq) :
    ∃ (μ : MeasureTheory.Measure (Fin L × Bool))
      (N_noise : Fin L × Bool → Matrix (Fin M) (Fin L) ℂ),
      MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ (m : Fin M) (l : Fin L), ∫ ω, N_noise ω m l ∂μ = 0) ∧
      (∀ (m : Fin M) (l₁ l₂ : Fin L),
        MeasureTheory.Integrable (fun ω ↦ star (N_noise ω m l₁) * N_noise ω m l₂) μ) ∧
      (∀ (m : Fin M) (l₁ l₂ : Fin L),
        ∫ ω, star (N_noise ω m l₁) * N_noise ω m l₂ ∂μ =
          if l₁ = l₂ then (σ_nSq : ℂ) else 0) ∧
      (∀ l₁ l₂ : Fin L,
        MeasureTheory.Integrable (fun ω ↦ ((N_noise ω)ᴴ * N_noise ω) l₁ l₂) μ) ∧
      (∀ l₁ l₂ : Fin L,
        ∫ ω, ((N_noise ω)ᴴ * N_noise ω) l₁ l₂ ∂μ =
          if l₁ = l₂ then (((M : ℝ) * σ_nSq : ℝ) : ℂ) else 0) := by
  let c : ENNReal := ((2 * L : ℕ) : ENNReal)⁻¹
  let μ : MeasureTheory.Measure (Fin L × Bool) := c • MeasureTheory.Measure.count
  let N_noise : Fin L × Bool → Matrix (Fin M) (Fin L) ℂ := fun ω _ l ↦
    if l = ω.1 then
      (((if ω.2 then (1 : ℝ) else -1) * Real.sqrt ((L : ℝ) * σ_nSq) : ℝ) : ℂ)
    else 0
  have h2L_ne : (2 * L : ℕ) ≠ 0 := by omega
  have hc_toReal : c.toReal = ((2 * L : ℝ)⁻¹) := by
    dsimp only [c]
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    push_cast; rfl
  have hprob : MeasureTheory.IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, c, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      MeasureTheory.Measure.count_univ, ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm L 2]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr h2L_ne) (ENNReal.natCast_ne_top _)
  have hmean : ∀ (m : Fin M) (l : Fin L), ∫ ω, N_noise ω m l ∂μ = 0 := fun m l ↦ by
    rw [show μ = c • MeasureTheory.Measure.count from rfl, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_count, Fintype.sum_prod_type]
    have hzero : ∀ l' : Fin L, ∑ b : Bool, N_noise (l', b) m l = 0 := fun l' ↦ by
      simp only [Fintype.sum_bool, N_noise, ↓reduceIte, Bool.false_eq_true]
      by_cases hl : l = l'
      · simp only [hl, ↓reduceIte, one_mul, neg_mul, Complex.ofReal_neg, add_neg_cancel]
      · simp [hl]
    simp_rw [hzero]; simp
  have hIntW : ∀ (m : Fin M) (l₁ l₂ : Fin L),
      MeasureTheory.Integrable (fun ω ↦ star (N_noise ω m l₁) * N_noise ω m l₂) μ :=
    fun _ _ _ ↦ MeasureTheory.Integrable.of_finite
  have hWhite : ∀ (m : Fin M) (l₁ l₂ : Fin L),
      ∫ ω, star (N_noise ω m l₁) * N_noise ω m l₂ ∂μ =
        if l₁ = l₂ then (σ_nSq : ℂ) else 0 := fun m l₁ l₂ ↦ by
    rw [show μ = c • MeasureTheory.Measure.count from rfl, MeasureTheory.integral_smul_measure,
      MeasureTheory.integral_count, hc_toReal]
    split_ifs with h12
    · subst h12
      rw [Fintype.sum_prod_type]
      have hinner : ∀ l' : Fin L,
          ∑ b : Bool, star (N_noise (l', b) m l₁) * N_noise (l', b) m l₁ =
            if l₁ = l' then (((2 * (L : ℝ) * σ_nSq : ℝ) : ℂ)) else 0 := fun l' ↦ by
        simp only [Fintype.sum_bool, N_noise, ↓reduceIte, Bool.false_eq_true]
        by_cases hl : l₁ = l'
        · simp only [hl, ↓reduceIte, one_mul, neg_mul, Complex.star_def, Complex.conj_ofReal,
            ← Complex.ofReal_mul, ← Complex.ofReal_add]
          congr 1
          have hsq : Real.sqrt ((L : ℝ) * σ_nSq) * Real.sqrt ((L : ℝ) * σ_nSq) =
              (L : ℝ) * σ_nSq :=
            Real.mul_self_sqrt (mul_nonneg (Nat.cast_nonneg L) hσ)
          linarith
        · simp [hl]
      simp_rw [hinner]
      rw [Finset.sum_eq_single l₁ (fun l' _ hne ↦ by simp [Ne.symm hne])
        (fun h ↦ (h (Finset.mem_univ l₁)).elim)]
      simp only [↓reduceIte, Complex.real_smul, ← Complex.ofReal_mul]
      congr 1
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hL)
      field_simp [hL_ne]
    · have hzero : ∀ ω : Fin L × Bool, star (N_noise ω m l₁) * N_noise ω m l₂ = 0 := fun ω ↦ by
        by_cases h₁ : l₁ = ω.1
        · have h₂ : l₂ ≠ ω.1 := fun h ↦ h12 (h₁.trans h.symm)
          simp [N_noise, h₁, h₂]
        · simp [N_noise, h₁]
      simp_rw [hzero]; simp
  have hIntG : ∀ l₁ l₂ : Fin L,
      MeasureTheory.Integrable (fun ω ↦ ((N_noise ω)ᴴ * N_noise ω) l₁ l₂) μ :=
    fun _ _ ↦ MeasureTheory.Integrable.of_finite
  have hCov : ∀ l₁ l₂ : Fin L,
      ∫ ω, ((N_noise ω)ᴴ * N_noise ω) l₁ l₂ ∂μ =
        if l₁ = l₂ then (((M : ℝ) * σ_nSq : ℝ) : ℂ) else 0 := fun l₁ l₂ ↦ by
    have hentry : ∀ ω : Fin L × Bool,
        ((N_noise ω)ᴴ * N_noise ω) l₁ l₂ =
          ∑ m : Fin M, star (N_noise ω m l₁) * N_noise ω m l₂ := fun ω ↦ by
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp_rw [hentry]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun m _ ↦ hIntW m l₁ l₂]
    simp_rw [hWhite]
    split_ifs <;> simp
  exact ⟨μ, N_noise, hprob, hmean, hIntW, hWhite, hIntG, hCov⟩

/-- Probabilistic counterexample in the RIS regime `M = 1, N = 2, L = 2, P_k = 2, σ_n^2 = 1`
refuting the printed Eq. (40) formula `P_k M σ_n^2 N / L` (`1 / 4 ≠ 2`). -/
theorem cascadedEstimationMSE_eq40_disproof :
    ∃ (μ : MeasureTheory.Measure (Fin 2 × Bool))
      (N_noise : Fin 2 × Bool → Matrix (Fin 1) (Fin 2) ℂ),
      MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ (m : Fin 1) (l : Fin 2), ∫ ω, N_noise ω m l ∂μ = 0) ∧
      (∀ (m : Fin 1) (l₁ l₂ : Fin 2),
        ∫ ω, star (N_noise ω m l₁) * N_noise ω m l₂ ∂μ =
          if l₁ = l₂ then (1 : ℂ) else 0) ∧
      ∀ H_k : Matrix (Fin 1) (Fin 2) ℂ,
        let X := pilotTrainingMatrix (dftPilotMatrix 2 2) (2 : ℝ) (fun _ ↦ 1)
        ∫ ω, frobeniusNormSq (H_k - lsCascadedEstimate (H_k * X + N_noise ω) X) ∂μ = 1 / 4 ∧
        ∫ ω, frobeniusNormSq (H_k - lsCascadedEstimate (H_k * X + N_noise ω) X) ∂μ ≠
          (2 : ℝ) * (1 : ℕ) * (1 : ℝ) * (2 : ℕ) / (2 : ℕ) := by
  rcases exists_whiteNoise_probabilitySpace (M := 1) (L := 2) (by decide)
    (σ_nSq := 1) zero_le_one with ⟨μ, N_noise, hprob, hmean, hInt, hWhite, _, _⟩
  refine ⟨μ, N_noise, hprob, hmean, ?_, fun H_k ↦ ?_⟩
  · simpa using hWhite
  · have hmse := expected_frobeniusNormSq_lsError_dft_of_whiteNoise (M := 1) (N := 2) (L := 2)
      (by decide) le_rfl (P_k := 2) (by norm_num) (s := fun _ ↦ 1) (fun _ ↦ by simp)
      H_k N_noise hInt hWhite
    have hval : expectedCascadedEstimationMSE 1 2 2 2 1 = 1 / 4 := by
      unfold expectedCascadedEstimationMSE; norm_num
    dsimp only at hmse ⊢
    rw [hmse, hval]
    exact ⟨rfl, by norm_num⟩

end UplinkCascadedChannelEstimation

section CascadedSinrAndProposition5

/-- Downlink equivalent channel `h_k^{im} = Ĥ_k φ^{im}` satisfying `h_k^{im^H} = φ^{im^H} Ĥ_k^H`. -/
def cascadedEquivChannel {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (φ : Fin N → ℂ) (k : Fin K) : Fin M → ℂ :=
  fun m ↦ ∑ n : Fin N, star (H_hatH k n m) * φ n

@[simp]
theorem cascadedEquivChannel_apply {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (φ : Fin N → ℂ) (k : Fin K) (m : Fin M) :
    cascadedEquivChannel H_hatH φ k m = ∑ n : Fin N, star (H_hatH k n m) * φ n := by
  unfold cascadedEquivChannel; rfl

/-- Exact-CSI consistency: when `Ĥ_k^H = (G diag(h_{r,k}))^H`, `h_k^{im}` equals
`equivChannel G h_r (star φ)`. -/
theorem cascadedEquivChannel_exact_eq_equivChannel {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (φ : Fin N → ℂ) (k : Fin K) :
    cascadedEquivChannel (fun j ↦ (uplinkCascadedChannel G (h_r j))ᴴ) φ k =
      equivChannel G h_r (star φ) k := by
  ext m; simp only [cascadedEquivChannel_apply, Matrix.conjTranspose_apply,
    uplinkCascadedChannel_apply, star_star, equivChannel_apply, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_cascadedEquivChannel {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (φ : Fin N → ℂ) (k : Fin K) (v : Fin M → ℂ) :
    star (cascadedEquivChannel H_hatH φ k) ⬝ᵥ v = star φ ⬝ᵥ (H_hatH k *ᵥ v) := by
  simp only [dotProduct, Pi.star_apply, cascadedEquivChannel_apply, star_sum, star_mul',
    star_star, Finset.sum_mul, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Downlink SINR `γ_k^{im}` with estimated cascaded channels `Ĥ_k^H` (Eq. 41). -/
noncomputable def cascadedSinr {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (σ₀Sq : ℝ) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (k : Fin K) : ℝ :=
  ‖star φ ⬝ᵥ (H_hatH k *ᵥ w k)‖ ^ 2 /
    (∑ i ∈ Finset.univ.erase k, ‖star φ ⬝ᵥ (H_hatH k *ᵥ w i)‖ ^ 2 + σ₀Sq)

theorem cascadedSinr_nonneg {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (k : Fin K) :
    0 ≤ cascadedSinr H_hatH σ₀Sq w φ k := by
  unfold cascadedSinr; exact div_nonneg (sq_nonneg _)
    (by linarith [Finset.sum_nonneg fun (i : Fin K) (_ : i ∈ Finset.univ.erase k) ↦
      sq_nonneg ‖star φ ⬝ᵥ (H_hatH k *ᵥ w i)‖])

private lemma cascadedSinr_div_one_add {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (k : Fin K) :
    cascadedSinr H_hatH σ₀Sq w φ k / (1 + cascadedSinr H_hatH σ₀Sq w φ k) =
      ‖star (cascadedEquivChannel H_hatH φ k) ⬝ᵥ w k‖ ^ 2 /
        (∑ i : Fin K, ‖star (cascadedEquivChannel H_hatH φ k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq) := by
  unfold cascadedSinr; simp_rw [← dotProduct_cascadedEquivChannel]
  set h := cascadedEquivChannel H_hatH φ; set a : ℝ := ‖star (h k) ⬝ᵥ w k‖ ^ 2
  set b : ℝ := ∑ i ∈ Finset.univ.erase k, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq
  have hb : 0 < b := by
    linarith [Finset.sum_nonneg fun (i : Fin K) (_ : i ∈ Finset.univ.erase k) ↦
      sq_nonneg ‖star (h k) ⬝ᵥ w i‖]
  have hab : a + b = ∑ i : Fin K, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq := by
    have := Finset.add_sum_erase Finset.univ (fun i : Fin K ↦ ‖star (h k) ⬝ᵥ w i‖ ^ 2)
      (Finset.mem_univ k); dsimp only [a, b]; linarith
  rw [← hab, one_add_div (ne_of_gt hb), add_comm b a, div_div_div_cancel_right₀ (ne_of_gt hb)]

/-- Downlink sum rate `∑_k log(1 + γ_k^{im})` under cascaded CSI. -/
noncomputable def cascadedSumRate {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (σ₀Sq : ℝ) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) : ℝ :=
  ∑ k : Fin K, Real.log (1 + cascadedSinr H_hatH σ₀Sq w φ k)

theorem cascadedSumRate_nonneg {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) :
    0 ≤ cascadedSumRate H_hatH σ₀Sq w φ :=
  Finset.sum_nonneg fun k _ ↦ Real.log_nonneg (by linarith [cascadedSinr_nonneg H_hatH hσ w φ k])

/-- Lagrangian dual objective `f_1(α^{im}, W^{im}, Φ^{im})` for `(P_{1a}^{im})` (Eq. 46). -/
noncomputable def cascadedLagrangianDualObj {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) : ℝ :=
  ∑ k : Fin K, Real.log (1 + α k) - ∑ k : Fin K, α k +
    ∑ k : Fin K, (1 + α k) * cascadedSinr H_hatH σ₀Sq w φ k /
      (1 + cascadedSinr H_hatH σ₀Sq w φ k)

/-- Closed-form optimal auxiliary variable `α_k^{im^{op}} = γ_k^{im}` (Proposition 5, Eq. 47). -/
noncomputable def optAlphaCascaded {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (σ₀Sq : ℝ) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) : Fin K → ℝ :=
  fun k ↦ cascadedSinr H_hatH σ₀Sq w φ k

theorem optAlphaCascaded_nonneg {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (k : Fin K) :
    0 ≤ optAlphaCascaded H_hatH σ₀Sq w φ k :=
  cascadedSinr_nonneg H_hatH hσ w φ k

/-- Equivalence `f_1(α^{im^{op}}, W^{im}, Φ^{im}) = ∑_k log(1 + γ_k^{im})`. -/
theorem cascadedLagrangianDualObj_optAlpha_eq {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) :
    cascadedLagrangianDualObj H_hatH σ₀Sq (optAlphaCascaded H_hatH σ₀Sq w φ) w φ =
      cascadedSumRate H_hatH σ₀Sq w φ := by
  unfold cascadedLagrangianDualObj cascadedSumRate optAlphaCascaded
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hg1 : 1 + cascadedSinr H_hatH σ₀Sq w φ k ≠ 0 := by
    linarith [cascadedSinr_nonneg H_hatH hσ w φ k]
  rw [mul_div_cancel_left₀ _ hg1]; ring

/-- **Proposition 5** (`\label{alpha-im}`): `α^{im^{op}} = γ^{im}` globally maximizes
`f_1(·, W^{im}, Φ^{im})` over all `α_k > -1` (in particular all `α_k ≥ 0`). -/
theorem cascadedLagrangianDualObj_le_optAlpha {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    {α : Fin K → ℝ} (hα : ∀ k : Fin K, -1 < α k) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) :
    cascadedLagrangianDualObj H_hatH σ₀Sq α w φ ≤
      cascadedLagrangianDualObj H_hatH σ₀Sq (optAlphaCascaded H_hatH σ₀Sq w φ) w φ := by
  rw [cascadedLagrangianDualObj_optAlpha_eq H_hatH hσ w φ]
  unfold cascadedLagrangianDualObj cascadedSumRate
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k _ ↦ ?_
  set g := cascadedSinr H_hatH σ₀Sq w φ k
  have h1γ : 0 < 1 + g := by linarith [cascadedSinr_nonneg H_hatH hσ w φ k]
  have h1α : 0 < 1 + α k := by linarith [hα k]
  have hlog : Real.log (1 + α k) - Real.log (1 + g) ≤ (1 + α k) / (1 + g) - 1 := by
    rw [← Real.log_div (ne_of_gt h1α) (ne_of_gt h1γ)]
    exact Real.log_le_sub_one_of_pos (div_pos h1α h1γ)
  have halg : -α k + (1 + α k) * g / (1 + g) = 1 - (1 + α k) / (1 + g) := by
    field_simp [ne_of_gt h1γ]; ring
  linarith

end CascadedSinrAndProposition5

section CascadedBeamformingProposition6

/-- Quadratic transform objective `f_{2a}(W^{im}, β^{im})` for active beamforming (Eq. 49). -/
noncomputable def quadBeamformingCascadedObj {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (β : Fin K → ℂ) : ℝ :=
  ∑ k : Fin K, 2 * Real.sqrt (1 + α k) *
      (star (β k) * (star (cascadedEquivChannel H_hatH φ k) ⬝ᵥ w k)).re -
    ∑ k : Fin K, ‖β k‖ ^ 2 *
      (∑ i : Fin K, ‖star (cascadedEquivChannel H_hatH φ k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq)

/-- Closed-form optimal auxiliary variable `β_k^{im^{op}}` (Proposition 6, Eq. 51). -/
noncomputable def optBetaCascaded {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) : Fin K → ℂ :=
  fun k ↦ ((Real.sqrt (1 + α k) : ℂ) * (star (cascadedEquivChannel H_hatH φ k) ⬝ᵥ w k)) /
    ((∑ i : Fin K, ‖star (cascadedEquivChannel H_hatH φ k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq : ℝ) : ℂ)

/-- Equivalence `f_{2a}(W^{im}, β^{im^{op}}) = ∑_k (1 + α_k^{im}) γ_k^{im} / (1 + γ_k^{im})`. -/
theorem quadBeamformingCascadedObj_optBeta_eq {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    {α : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) :
    quadBeamformingCascadedObj H_hatH σ₀Sq α w φ (optBetaCascaded H_hatH σ₀Sq α w φ) =
      ∑ k : Fin K, (1 + α k) * cascadedSinr H_hatH σ₀Sq w φ k /
        (1 + cascadedSinr H_hatH σ₀Sq w φ k) := by
  unfold quadBeamformingCascadedObj optBetaCascaded; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_rhs => rw [mul_div_assoc, cascadedSinr_div_one_add H_hatH hσ w φ k]
  rw [quad_term_completing_square _ _ (totalPowerDenom_pos _ hσ w k), sub_self, norm_zero,
    Real.sq_sqrt (by linarith [hα k])]; ring

/-- Global optimality of `β^{im^{op}}` for fixed `(W^{im}, Φ^{im})` via completing the square. -/
theorem quadBeamformingCascadedObj_le_optBeta {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    {α : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ)
    (β : Fin K → ℂ) :
    quadBeamformingCascadedObj H_hatH σ₀Sq α w φ β ≤
      quadBeamformingCascadedObj H_hatH σ₀Sq α w φ (optBetaCascaded H_hatH σ₀Sq α w φ) := by
  rw [quadBeamformingCascadedObj_optBeta_eq H_hatH hσ hα w φ]
  unfold quadBeamformingCascadedObj; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  conv_rhs => rw [mul_div_assoc, cascadedSinr_div_one_add H_hatH hσ w φ k]
  have hD := totalPowerDenom_pos (cascadedEquivChannel H_hatH φ) hσ w k
  rw [quad_term_completing_square _ _ hD, Real.sq_sqrt (by linarith [hα k])]
  have hnn := mul_nonneg (le_of_lt hD) (sq_nonneg ‖β k - optBetaCascaded H_hatH σ₀Sq α w φ k‖)
  unfold optBetaCascaded at hnn; linarith

/-- Regularized channel Gram matrix `∑_i |β_i|^2 h_i h_i^H + λ I_M` in Eq. (50). -/
noncomputable def cascadedBeamformingGram {M K : ℕ} (h : Fin K → Fin M → ℂ) (β : Fin K → ℂ)
    (lam : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  (∑ i : Fin K, ((‖β i‖ ^ 2 : ℝ) : ℂ) • Matrix.vecMulVec (h i) (star (h i))) +
    (lam : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)

private lemma cascadedBeamformingGram_conjTranspose {M K : ℕ} (h : Fin K → Fin M → ℂ)
    (β : Fin K → ℂ) (lam : ℝ) :
    (cascadedBeamformingGram h β lam)ᴴ = cascadedBeamformingGram h β lam := by
  ext m₁ m₂; simp only [Matrix.conjTranspose_apply, cascadedBeamformingGram, Matrix.add_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, Pi.star_apply,
    smul_eq_mul, star_add, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal,
    starRingEnd_self_apply]
  congr 1; · exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · by_cases h12 : m₁ = m₂; · subst h12; simp
    · simp [h12, Ne.symm h12]

/-- Closed-form beamforming update `w_k^{im^{op}}(λ)` in Proposition 6 (Eq. 50). -/
noncomputable def optBeamformingCascadedVec {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (α : Fin K → ℝ) (φ : Fin N → ℂ) (β : Fin K → ℂ) (lam : ℝ) (k : Fin K) : Fin M → ℂ :=
  let h := cascadedEquivChannel H_hatH φ
  ((Real.sqrt (1 + α k) : ℂ) * β k) • ((cascadedBeamformingGram h β lam)⁻¹ *ᵥ h k)

/-- Linear system `(∑_i |β_i|^2 h_i h_i^H + λ I_M) w_k^{im^{op}}(λ) = √(1 + α_k) β_k h_k`. -/
theorem cascadedBeamformingGram_mulVec_optBeamformingCascadedVec {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℝ) (φ : Fin N → ℂ) (β : Fin K → ℂ)
    {lam : ℝ} (hGram : IsUnit (cascadedBeamformingGram (cascadedEquivChannel H_hatH φ) β lam))
    (k : Fin K) :
    cascadedBeamformingGram (cascadedEquivChannel H_hatH φ) β lam *ᵥ
        optBeamformingCascadedVec H_hatH α φ β lam k =
      ((Real.sqrt (1 + α k) : ℂ) * β k) • cascadedEquivChannel H_hatH φ k := by
  unfold optBeamformingCascadedVec; dsimp only
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hGram), Matrix.one_mulVec]

/-- KKT optimality predicate for active beamforming `(W^*, λ^*)` in Proposition 6
(Eqs. 50 and 52). -/
def IsOptimalCascadedBeamformingUpdate {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (P_T : ℝ) (α : Fin K → ℝ) (φ : Fin N → ℂ) (β : Fin K → ℂ)
    (wStar : Fin K → Fin M → ℂ) (lam : ℝ) : Prop :=
  0 ≤ lam ∧ SatisfiesPowerConstraint P_T wStar ∧
    lam * (P_T - ∑ k : Fin K, vecNormSq (wStar k)) = 0 ∧
    ∀ k : Fin K, cascadedBeamformingGram (cascadedEquivChannel H_hatH φ) β lam *ᵥ wStar k =
      ((Real.sqrt (1 + α k) : ℂ) * β k) • cascadedEquivChannel H_hatH φ k

private lemma dotProduct_gram_self_re {M K : ℕ} (h : Fin K → Fin M → ℂ) (β : Fin K → ℂ)
    (lam : ℝ) (u : Fin M → ℂ) :
    (star u ⬝ᵥ (cascadedBeamformingGram h β lam *ᵥ u)).re =
      (∑ i : Fin K, ‖β i‖ ^ 2 * ‖star (h i) ⬝ᵥ u‖ ^ 2) + lam * vecNormSq u := by
  simp only [cascadedBeamformingGram, Matrix.add_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_add, dotProduct_sum, dotProduct_smul, smul_eq_mul,
    Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul]; congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_vecMulVec_mulVec, star_dotProduct_symm u (h i), mul_comm (star _),
      complex_mul_star_self, Complex.ofReal_re]
  · congr 1; rw [vecNormSq_def, dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Pi.star_apply, mul_comm, complex_mul_star_self, Complex.ofReal_re]

/-- **Proposition 6** (`\label{ww-im}`, `\label{beta-im}`, `\label{lamm-im}`): any KKT update
`(W^*, λ^*)` satisfying `IsOptimalCascadedBeamformingUpdate` globally maximizes
`f_{2a}(·, β^{im})` over all power-feasible beamformers `∑_k ‖w_k‖^2 ≤ P_T`. -/
theorem quadBeamformingCascadedObj_le_of_isOptimalUpdate {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ₀Sq P_T : ℝ) (α : Fin K → ℝ) (φ : Fin N → ℂ)
    (β : Fin K → ℂ) {wStar : Fin K → Fin M → ℂ} {lam : ℝ}
    (hopt : IsOptimalCascadedBeamformingUpdate H_hatH P_T α φ β wStar lam)
    {w : Fin K → Fin M → ℂ} (hw : SatisfiesPowerConstraint P_T w) :
    quadBeamformingCascadedObj H_hatH σ₀Sq α w φ β ≤
      quadBeamformingCascadedObj H_hatH σ₀Sq α wStar φ β := by
  rcases hopt with ⟨hlam, _, hcomp, hstat⟩
  set h := cascadedEquivChannel H_hatH φ; set A := cascadedBeamformingGram h β lam
  have hlin : ∀ u : Fin K → Fin M → ℂ, ∀ k : Fin K,
      Real.sqrt (1 + α k) * (star (β k) * (star (h k) ⬝ᵥ u k)).re =
        (star (u k) ⬝ᵥ (A *ᵥ wStar k)).re := fun u k ↦ by
    rw [hstat k, dotProduct_smul, smul_eq_mul, star_dotProduct_symm (u k) (h k)]
    have hp : ((Real.sqrt (1 + α k) : ℂ) * β k) * star (star (h k) ⬝ᵥ u k) =
        ((Real.sqrt (1 + α k) : ℂ)) * star (star (β k) * (star (h k) ⬝ᵥ u k)) := by
      simp only [star_mul', star_star]; ring
    rw [hp, Complex.re_ofReal_mul]; congr 1
  have hquad_diff : ∀ k : Fin K,
      2 * Real.sqrt (1 + α k) * (star (β k) * (star (h k) ⬝ᵥ w k)).re -
        (star (w k) ⬝ᵥ (A *ᵥ w k)).re ≤
      2 * Real.sqrt (1 + α k) * (star (β k) * (star (h k) ⬝ᵥ wStar k)).re -
        (star (wStar k) ⬝ᵥ (A *ᵥ wStar k)).re := fun k ↦ by
    have hpsd : 0 ≤ (star (w k - wStar k) ⬝ᵥ (A *ᵥ (w k - wStar k))).re := by
      rw [dotProduct_gram_self_re]
      exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (mul_nonneg hlam (vecNormSq_nonneg _))
    have hexp : star (w k - wStar k) ⬝ᵥ (A *ᵥ (w k - wStar k)) =
        star (w k) ⬝ᵥ (A *ᵥ w k) - star (w k) ⬝ᵥ (A *ᵥ wStar k) -
          star (wStar k) ⬝ᵥ (A *ᵥ w k) + star (wStar k) ⬝ᵥ (A *ᵥ wStar k) := by
      simp only [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]; ring
    rw [hexp, Complex.add_re, Complex.sub_re, Complex.sub_re,
      ← hermitian_re_symm (cascadedBeamformingGram_conjTranspose h β lam) (w k) (wStar k)] at hpsd
    linarith [hlin w k, hlin wStar k]
  have hlag_eq : ∀ u : Fin K → Fin M → ℂ,
      quadBeamformingCascadedObj H_hatH σ₀Sq α u φ β - lam * ∑ k : Fin K, vecNormSq (u k) =
        (∑ k : Fin K, (2 * Real.sqrt (1 + α k) * (star (β k) * (star (h k) ⬝ᵥ u k)).re -
          (star (u k) ⬝ᵥ (A *ᵥ u k)).re)) - ∑ k : Fin K, ‖β k‖ ^ 2 * σ₀Sq := fun u ↦ by
    unfold quadBeamformingCascadedObj
    have hswap : ∑ k : Fin K, ‖β k‖ ^ 2 * (∑ i : Fin K, ‖star (h k) ⬝ᵥ u i‖ ^ 2 + σ₀Sq) =
        (∑ k : Fin K, ∑ i : Fin K, ‖β i‖ ^ 2 * ‖star (h i) ⬝ᵥ u k‖ ^ 2) +
          ∑ k : Fin K, ‖β k‖ ^ 2 * σ₀Sq := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1; exact Finset.sum_comm
    rw [hswap]; dsimp only [A]; simp_rw [dotProduct_gram_self_re]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]; ring
  rw [satisfiesPowerConstraint_iff] at hw
  have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hquad_diff k
  linarith [hlag_eq w, hlag_eq wStar, mul_le_mul_of_nonneg_left hw hlam]

/-- Existence of a power-feasible global maximizer of `f_{2a}(·, β)` for any `P_T ≥ 0`. -/
theorem exists_optimal_cascadedBeamforming_vec {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ₀Sq : ℝ) {P_T : ℝ} (hP : 0 ≤ P_T)
    (α : Fin K → ℝ) (φ : Fin N → ℂ) (β : Fin K → ℂ) :
    ∃ wStar : Fin K → Fin M → ℂ, SatisfiesPowerConstraint P_T wStar ∧
      ∀ w : Fin K → Fin M → ℂ, SatisfiesPowerConstraint P_T w →
        quadBeamformingCascadedObj H_hatH σ₀Sq α w φ β ≤
          quadBeamformingCascadedObj H_hatH σ₀Sq α wStar φ β := by
  let S : Set (Fin K → Fin M → ℂ) := {w | ∑ k : Fin K, vecNormSq (w k) ≤ P_T}
  have hS_eq : ∀ w, w ∈ S ↔ SatisfiesPowerConstraint P_T w :=
    fun w ↦ (satisfiesPowerConstraint_iff P_T w).symm
  have hS_bdd : Bornology.IsBounded S := by
    rw [isBounded_iff_forall_norm_le]; refine ⟨Real.sqrt P_T, fun w hw ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg P_T)]; intro k
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg P_T)]; intro m
    refine Real.le_sqrt_of_sq_le (le_trans (b := vecNormSq (w k)) ?_
      (le_trans (Finset.single_le_sum (fun _ _ ↦ vecNormSq_nonneg _) (Finset.mem_univ k)) hw))
    rw [vecNormSq_def]
    exact Finset.single_le_sum (f := fun m' : Fin M ↦ ‖w k m'‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
      (Finset.mem_univ m)
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (by simp_rw [vecNormSq_def]; fun_prop) continuous_const) hS_bdd
  have hcont : Continuous (fun w : Fin K → Fin M → ℂ ↦
      quadBeamformingCascadedObj H_hatH σ₀Sq α w φ β) := by
    unfold quadBeamformingCascadedObj; fun_prop
  rcases hS_compact.exists_isMaxOn ⟨0, (hS_eq 0).mpr (satisfiesPowerConstraint_zero hP)⟩
    hcont.continuousOn with ⟨wStar, hwStar, hmax⟩
  exact ⟨wStar, (hS_eq wStar).mp hwStar, fun w hw ↦ hmax ((hS_eq w).mpr hw)⟩

/-- Existence of a KKT optimal cascaded beamforming update `(W^*, λ^*)` for any `P_T > 0`
(Proposition 6). -/
theorem exists_isOptimalCascadedBeamformingUpdate {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) {P_T : ℝ} (hP : 0 < P_T)
    (α : Fin K → ℝ) (φ : Fin N → ℂ) (β : Fin K → ℂ) :
    ∃ (wStar : Fin K → Fin M → ℂ) (lam : ℝ),
      IsOptimalCascadedBeamformingUpdate H_hatH P_T α φ β wStar lam := by
  rcases exists_isOptimalBeamformingUpdate (cascadedEquivChannel H_hatH φ) hP α β with
    ⟨wStar, hwStar⟩
  rw [isOptimalBeamformingUpdate_iff] at hwStar
  rcases hwStar with ⟨hpow, lam, hlam, hcomp, hstat⟩
  refine ⟨wStar, lam, hlam, hpow, ?_, fun k ↦ ?_⟩
  · have hneg : lam * (P_T - ∑ k : Fin K, vecNormSq (wStar k)) =
        -(lam * (∑ k : Fin K, vecNormSq (wStar k) - P_T)) := by ring
    rw [hneg, hcomp, neg_zero]
  · have hgram : cascadedBeamformingGram (cascadedEquivChannel H_hatH φ) β lam =
        beamformingSystemMatrix (cascadedEquivChannel H_hatH φ) β lam := by
      rw [beamformingSystemMatrix_def]; rfl
    rw [hgram]; exact hstat k

end CascadedBeamformingProposition6

section CascadedReflectingProposition7

/-- Equivalent RIS reflecting vector `b_{i,k}^{im} = Ĥ_k^H w_i^{im}` (Eq. 54). -/
def cascadedReflectingVec {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (w : Fin K → Fin M → ℂ) (i k : Fin K) : Fin N → ℂ := H_hatH k *ᵥ w i

/-- Closed-form optimal auxiliary variable `ε_k^{im^{op}}` in Proposition 7 (Eq. 57). -/
noncomputable def optEpsilonCascaded {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) : Fin K → ℂ :=
  fun k ↦ ((Real.sqrt (1 + α k) : ℂ) * (star φ ⬝ᵥ cascadedReflectingVec H_hatH w k k)) /
    ((∑ i : Fin K, ‖star φ ⬝ᵥ cascadedReflectingVec H_hatH w i k‖ ^ 2 + σ₀Sq : ℝ) : ℂ)

theorem optEpsilonCascaded_eq_optBetaCascaded {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) :
    optEpsilonCascaded H_hatH σ₀Sq α w φ = optBetaCascaded H_hatH σ₀Sq α w φ := by
  ext k; unfold optEpsilonCascaded optBetaCascaded cascadedReflectingVec
  simp_rw [dotProduct_cascadedEquivChannel]

/-- Quadratic transform objective `f_{3a}(φ^{im}, ε^{im})` for passive reflecting (Eq. 54). -/
noncomputable def cascadedQuadReflectingObj {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (ε : Fin K → ℂ) : ℝ :=
  ∑ k : Fin K, 2 * Real.sqrt (1 + α k) *
      (star (ε k) * (star φ ⬝ᵥ cascadedReflectingVec H_hatH w k k)).re -
    ∑ k : Fin K, ‖ε k‖ ^ 2 *
      (∑ i : Fin K, ‖star φ ⬝ᵥ cascadedReflectingVec H_hatH w i k‖ ^ 2 + σ₀Sq)

theorem cascadedQuadReflectingObj_eq_quadBeamformingCascadedObj {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (ε : Fin K → ℂ) :
    cascadedQuadReflectingObj H_hatH σ₀Sq α w φ ε =
      quadBeamformingCascadedObj H_hatH σ₀Sq α w φ ε := by
  unfold cascadedQuadReflectingObj quadBeamformingCascadedObj cascadedReflectingVec
  simp_rw [dotProduct_cascadedEquivChannel]

theorem cascadedQuadReflectingObj_optEpsilon_eq {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    {α : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) :
    cascadedQuadReflectingObj H_hatH σ₀Sq α w φ (optEpsilonCascaded H_hatH σ₀Sq α w φ) =
      ∑ k : Fin K, (1 + α k) * cascadedSinr H_hatH σ₀Sq w φ k /
        (1 + cascadedSinr H_hatH σ₀Sq w φ k) := by
  rw [cascadedQuadReflectingObj_eq_quadBeamformingCascadedObj,
    optEpsilonCascaded_eq_optBetaCascaded]
  exact quadBeamformingCascadedObj_optBeta_eq H_hatH hσ hα w φ

theorem cascadedQuadReflectingObj_le_optEpsilon {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    {α : Fin K → ℝ} (hα : ∀ k : Fin K, 0 ≤ α k) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ)
    (ε : Fin K → ℂ) :
    cascadedQuadReflectingObj H_hatH σ₀Sq α w φ ε ≤
      cascadedQuadReflectingObj H_hatH σ₀Sq α w φ (optEpsilonCascaded H_hatH σ₀Sq α w φ) := by
  simp_rw [cascadedQuadReflectingObj_eq_quadBeamformingCascadedObj]
  rw [optEpsilonCascaded_eq_optBetaCascaded]
  exact quadBeamformingCascadedObj_le_optBeta H_hatH hσ hα w φ ε

/-- Hermitian matrix `U^{im} = ∑_k |ε_k|^2 ∑_i b_{i,k}^{im} b_{i,k}^{im^H}` (Appendix C). -/
noncomputable def cascadedReflectingQuadMatrix {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (w : Fin K → Fin M → ℂ) (ε : Fin K → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ k : Fin K, ((‖ε k‖ ^ 2 : ℝ) : ℂ) • ∑ i : Fin K,
    Matrix.vecMulVec (cascadedReflectingVec H_hatH w i k)
      (star (cascadedReflectingVec H_hatH w i k))

theorem cascadedReflectingQuadMatrix_conjTranspose {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (w : Fin K → Fin M → ℂ) (ε : Fin K → ℂ) :
    (cascadedReflectingQuadMatrix H_hatH w ε)ᴴ = cascadedReflectingQuadMatrix H_hatH w ε := by
  ext n₁ n₂; simp only [Matrix.conjTranspose_apply, cascadedReflectingQuadMatrix,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul,
    star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linear coefficient vector `V^{im} = ∑_k √(1 + α_k^{im}) ε_k^* b_{k,k}^{im}` (Appendix C). -/
noncomputable def cascadedReflectingLinearVec {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ)
    (ε : Fin K → ℂ) : Fin N → ℂ :=
  fun n ↦ ∑ k : Fin K, ((Real.sqrt (1 + α k) : ℂ) * star (ε k)) *
    cascadedReflectingVec H_hatH w k k n

/-- Constant term `C^{im} = ∑_k |ε_k|^2 σ_0^2` in Eq. (68) (Appendix C). -/
noncomputable def cascadedReflectingConst {K : ℕ} (σ₀Sq : ℝ) (ε : Fin K → ℂ) : ℝ :=
  ∑ k : Fin K, ‖ε k‖ ^ 2 * σ₀Sq

/-- Quadratic form `f_{3a}(φ^{im}, ε^{im}) = -Re(φ^H U^{im} φ) + 2 Re(φ^H V^{im}) - C^{im}`
(Eq. 68, Appendix C). -/
theorem cascadedQuadReflectingObj_eq_quadratic_form {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (ε : Fin K → ℂ) :
    cascadedQuadReflectingObj H_hatH σ₀Sq α w φ ε =
      -(star φ ⬝ᵥ (cascadedReflectingQuadMatrix H_hatH w ε *ᵥ φ)).re +
        2 * (star φ ⬝ᵥ cascadedReflectingLinearVec H_hatH α w ε).re -
        cascadedReflectingConst σ₀Sq ε := by
  unfold cascadedQuadReflectingObj cascadedReflectingConst
  have hlin : ∑ k : Fin K, 2 * Real.sqrt (1 + α k) *
      (star (ε k) * (star φ ⬝ᵥ cascadedReflectingVec H_hatH w k k)).re =
      2 * (star φ ⬝ᵥ cascadedReflectingLinearVec H_hatH α w ε).re := by
    simp only [dotProduct, Pi.star_apply, cascadedReflectingLinearVec, Complex.re_sum,
      Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hm : star (φ n) * (((Real.sqrt (1 + α k) : ℂ) * star (ε k)) *
        cascadedReflectingVec H_hatH w k k n) =
        ((Real.sqrt (1 + α k) : ℂ)) * (star (ε k) * (star (φ n) *
          cascadedReflectingVec H_hatH w k k n)) := by ring
    rw [hm, Complex.re_ofReal_mul]; ring
  have hquad : ∑ k : Fin K, ‖ε k‖ ^ 2 *
      (∑ i : Fin K, ‖star φ ⬝ᵥ cascadedReflectingVec H_hatH w i k‖ ^ 2 + σ₀Sq) =
      (star φ ⬝ᵥ (cascadedReflectingQuadMatrix H_hatH w ε *ᵥ φ)).re +
        ∑ k : Fin K, ‖ε k‖ ^ 2 * σ₀Sq := by
    simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
    simp only [cascadedReflectingQuadMatrix, Matrix.sum_mulVec, Matrix.smul_mulVec,
      dotProduct_sum, dotProduct_smul, smul_eq_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_ofReal_mul, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; set b := cascadedReflectingVec H_hatH w i k
    rw [dotProduct_vecMulVec_mulVec, star_dotProduct_symm b φ, complex_mul_star_self,
      Complex.ofReal_re]
  rw [hlin, hquad]; ring

/-- Scalar coefficient `B_2^{im} = v_n^{im} - ∑_{q ≠ n} u_{n,q}^{im} φ_q^{im}` (Eq. 56). -/
noncomputable def cascadedReflectingB2 {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (ε : Fin K → ℂ) (n : Fin N) : ℂ :=
  cascadedReflectingLinearVec H_hatH α w ε n -
    ∑ q ∈ Finset.univ.erase n, cascadedReflectingQuadMatrix H_hatH w ε n q * φ q

/-- Optimal phase angle `θ_n^{im^{op}} = ∠ B_2^{im}` in Proposition 7 (Eq. 56). -/
noncomputable def optThetaCascadedCoord {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (ε : Fin K → ℂ) (n : Fin N) : ℝ :=
  Complex.arg (cascadedReflectingB2 H_hatH α w φ ε n)

/-- Optimal phase shift `φ_n^{im^{op}} = exp(j θ_n^{im^{op}})` in Proposition 7 (Eq. 55). -/
noncomputable def optPhiCascadedCoord {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (ε : Fin K → ℂ) (n : Fin N) : ℂ :=
  Complex.exp ((optThetaCascadedCoord H_hatH α w φ ε n : ℂ) * Complex.I)

@[simp]
theorem norm_optPhiCascadedCoord {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (ε : Fin K → ℂ) (n : Fin N) :
    ‖optPhiCascadedCoord H_hatH α w φ ε n‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma dotProduct_update_linear_sub {N : ℕ} (φ v : Fin N → ℂ) (n : Fin N) (z₁ z₂ : ℂ) :
    (star (Function.update φ n z₁) ⬝ᵥ v).re - (star (Function.update φ n z₂) ⬝ᵥ v).re =
      (star z₁ * v n).re - (star z₂ * v n).re := by
  have hs : ∀ z : ℂ, star (Function.update φ n z) ⬝ᵥ v =
      star z * v n + ∑ i ∈ Finset.univ.erase n, star (φ i) * v i := fun z ↦ by
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
    simp only [Pi.star_apply, Function.update_self]; congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hs z₁, hs z₂, Complex.add_re, Complex.add_re]; ring

private lemma dotProduct_update_hermitian_sub {N : ℕ} {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : Uᴴ = U) (φ : Fin N → ℂ) (n : Fin N) {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1) :
    (star (Function.update φ n z₁) ⬝ᵥ (U *ᵥ Function.update φ n z₁)).re -
      (star (Function.update φ n z₂) ⬝ᵥ (U *ᵥ Function.update φ n z₂)).re =
      2 * ((star z₁ * ∑ q ∈ Finset.univ.erase n, U n q * φ q).re -
        (star z₂ * ∑ q ∈ Finset.univ.erase n, U n q * φ q).re) := by
  let ψ₀ : Fin N → ℂ := Function.update φ n 0
  let e : ℂ → Fin N → ℂ := fun z ↦ Pi.single n z
  have hupd : ∀ z : ℂ, Function.update φ n z = ψ₀ + e z := fun z ↦ by
    ext i; by_cases hi : i = n; · subst hi; simp [ψ₀, e]
    · simp [ψ₀, e, hi]
  have hcross : ∀ z : ℂ, (star (ψ₀ + e z) ⬝ᵥ (U *ᵥ (ψ₀ + e z))).re =
      (star ψ₀ ⬝ᵥ (U *ᵥ ψ₀)).re + 2 * (star z * ∑ q ∈ Finset.univ.erase n, U n q * φ q).re +
        (star (e z) ⬝ᵥ (U *ᵥ e z)).re := fun z ↦ by
    have hb : star (ψ₀ + e z) ⬝ᵥ (U *ᵥ (ψ₀ + e z)) = star ψ₀ ⬝ᵥ (U *ᵥ ψ₀) +
        (star (e z) ⬝ᵥ (U *ᵥ ψ₀) + star ψ₀ ⬝ᵥ (U *ᵥ e z)) + star (e z) ⬝ᵥ (U *ᵥ e z) := by
      simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add]; ring
    have hez : star (e z) ⬝ᵥ (U *ᵥ ψ₀) = star z * ∑ q ∈ Finset.univ.erase n, U n q * φ q := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, e]
      rw [Finset.sum_eq_single n (fun i _ hi ↦ by simp [hi]) (fun h ↦ (h (Finset.mem_univ n)).elim)]
      simp only [Pi.single_eq_same, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n),
        ψ₀, Function.update_self, mul_zero, zero_add]; congr 1
      exact Finset.sum_congr rfl fun q hq ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    rw [hb, Complex.add_re, Complex.add_re, Complex.add_re, hermitian_re_symm hU ψ₀ (e z),
      hez]; ring
  have hediag : ∀ z : ℂ, ‖z‖ = 1 → (star (e z) ⬝ᵥ (U *ᵥ e z)).re = (U n n).re := fun z hz ↦ by
    have h1 : star (e z) ⬝ᵥ (U *ᵥ e z) = U n n * (star z * z) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, e]
      rw [Finset.sum_eq_single n (fun i _ hi ↦ by simp [hi]) (fun h ↦ (h (Finset.mem_univ n)).elim),
        Finset.sum_eq_single n (fun q _ hq ↦ by simp [hq]) (fun h ↦ (h (Finset.mem_univ n)).elim)]
      simp; ring
    rw [h1, complex_star_mul_self_of_norm_one hz, mul_one]
  rw [hupd z₁, hupd z₂, hcross z₁, hcross z₂, hediag z₁ hz₁, hediag z₂ hz₂]; ring

/-- Coordinate objective difference identity (Appendix C): for `|z_1| = |z_2| = 1`,
`f_{3a}(φ[n ↦ z_1], ε) - f_{3a}(φ[n ↦ z_2], ε) = 2 Re(z_1^* B_2^{im}) - 2 Re(z_2^* B_2^{im})`. -/
theorem cascadedQuadReflectingObj_update_sub_eq {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (ε : Fin K → ℂ) (n : Fin N)
    {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ = 1) (hz₂ : ‖z₂‖ = 1) :
    cascadedQuadReflectingObj H_hatH σ₀Sq α w (Function.update φ n z₁) ε -
      cascadedQuadReflectingObj H_hatH σ₀Sq α w (Function.update φ n z₂) ε =
      2 * ((star z₁ * cascadedReflectingB2 H_hatH α w φ ε n).re -
        (star z₂ * cascadedReflectingB2 H_hatH α w φ ε n).re) := by
  rw [cascadedQuadReflectingObj_eq_quadratic_form, cascadedQuadReflectingObj_eq_quadratic_form]
  have hlin := dotProduct_update_linear_sub φ (cascadedReflectingLinearVec H_hatH α w ε) n z₁ z₂
  have hquad := dotProduct_update_hermitian_sub
    (cascadedReflectingQuadMatrix_conjTranspose H_hatH w ε) φ n hz₁ hz₂
  simp only [cascadedReflectingB2, mul_sub, Complex.sub_re]; linarith

/-- **Proposition 7** (`\label{phi-im}`, `\label{angle-im}`, `\label{var-im}`):
updating coordinate `n` to `φ_n^{im^{op}} = exp(j ∠ B_2^{im})` maximizes `f_{3a}(·, ε^{im})`
over all unit-modulus choices `|z| = 1`. -/
theorem cascadedQuadReflectingObj_update_le_optPhiCoord {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (ε : Fin K → ℂ) (n : Fin N)
    {z : ℂ} (hz : ‖z‖ = 1) :
    cascadedQuadReflectingObj H_hatH σ₀Sq α w (Function.update φ n z) ε ≤
      cascadedQuadReflectingObj H_hatH σ₀Sq α w
        (Function.update φ n (optPhiCascadedCoord H_hatH α w φ ε n)) ε := by
  have hdiff := cascadedQuadReflectingObj_update_sub_eq H_hatH σ₀Sq α w φ ε n
    (norm_optPhiCascadedCoord H_hatH α w φ ε n) hz
  set B₂ := cascadedReflectingB2 H_hatH α w φ ε n
  set φ₀ := optPhiCascadedCoord H_hatH α w φ ε n
  have hopt_re : (star φ₀ * B₂).re = ‖B₂‖ := by
    have hpolar : (‖B₂‖ : ℂ) * φ₀ = B₂ := Complex.norm_mul_exp_arg_mul_I B₂
    have hunit : star φ₀ * φ₀ = 1 :=
      complex_star_mul_self_of_norm_one (norm_optPhiCascadedCoord H_hatH α w φ ε n)
    calc (star φ₀ * B₂).re = (star φ₀ * ((‖B₂‖ : ℂ) * φ₀)).re := by rw [hpolar]
      _ = (((‖B₂‖ : ℝ) : ℂ) * (star φ₀ * φ₀)).re := by ring_nf
      _ = ‖B₂‖ := by rw [hunit, mul_one, Complex.ofReal_re]
  have hz_re : (star z * B₂).re ≤ ‖B₂‖ :=
    le_trans (Complex.re_le_norm _) (by rw [norm_mul, norm_star, hz, one_mul])
  linarith

/-- Sequential Gauss-Seidel coordinate sweep over `n = 0, ..., N - 1` updating each `φ_n`
according to Proposition 7. -/
noncomputable def optPhiCascadedSweep {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) (ε : Fin K → ℂ) : Fin N → ℂ :=
  (List.finRange N).foldl
    (fun cur n ↦ Function.update cur n (optPhiCascadedCoord H_hatH α w cur ε n)) φ

private lemma optPhiCascadedSweep_aux {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) (ε : Fin K → ℂ) :
    ∀ (l : List (Fin N)) (ψ : Fin N → ℂ), IsUnitModulus ψ →
      IsUnitModulus (l.foldl
        (fun cur n ↦ Function.update cur n (optPhiCascadedCoord H_hatH α w cur ε n)) ψ) ∧
      cascadedQuadReflectingObj H_hatH σ₀Sq α w ψ ε ≤ cascadedQuadReflectingObj H_hatH σ₀Sq α w
        (l.foldl (fun cur n ↦ Function.update cur n (optPhiCascadedCoord H_hatH α w cur ε n)) ψ)
        ε
  | [], ψ, hψ => ⟨hψ, le_rfl⟩
  | n :: l, ψ, hψ => by
    have hψ' : IsUnitModulus (Function.update ψ n (optPhiCascadedCoord H_hatH α w ψ ε n)) := by
      rw [isUnitModulus_iff] at hψ ⊢; intro m
      by_cases hmn : m = n; · subst hmn; simp
      · rw [Function.update_of_ne hmn]; exact hψ m
    have hstep : cascadedQuadReflectingObj H_hatH σ₀Sq α w ψ ε ≤
        cascadedQuadReflectingObj H_hatH σ₀Sq α w
          (Function.update ψ n (optPhiCascadedCoord H_hatH α w ψ ε n)) ε := by
      conv_lhs => rw [← Function.update_eq_self n ψ]
      exact cascadedQuadReflectingObj_update_le_optPhiCoord H_hatH σ₀Sq α w ψ ε n
        ((isUnitModulus_iff ψ).mp hψ n)
    rcases optPhiCascadedSweep_aux H_hatH σ₀Sq α w ε l _ hψ' with ⟨hu, hm⟩
    exact ⟨hu, le_trans hstep hm⟩

theorem isUnitModulus_optPhiCascadedSweep {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) {φ : Fin N → ℂ} (hφ : IsUnitModulus φ)
    (ε : Fin K → ℂ) : IsUnitModulus (optPhiCascadedSweep H_hatH α w φ ε) :=
  (optPhiCascadedSweep_aux H_hatH 1 α w ε (List.finRange N) φ hφ).1

/-- Sequential coordinate sweep monotonically increases `f_{3a}(·, ε^{im})`. -/
theorem cascadedQuadReflectingObj_sweep_le {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (σ₀Sq : ℝ) (α : Fin K → ℝ) (w : Fin K → Fin M → ℂ) {φ : Fin N → ℂ} (hφ : IsUnitModulus φ)
    (ε : Fin K → ℂ) :
    cascadedQuadReflectingObj H_hatH σ₀Sq α w φ ε ≤
      cascadedQuadReflectingObj H_hatH σ₀Sq α w (optPhiCascadedSweep H_hatH α w φ ε) ε :=
  (optPhiCascadedSweep_aux H_hatH σ₀Sq α w ε (List.finRange N) φ hφ).2

/-- Safeguarded RIS phase-shift update from Algorithm 2 (retaining `φ^{i-1}` if a candidate
does not improve the weighted SINR objective). -/
noncomputable def safeguardedPhiCascadedUpdate {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (φ φCand : Fin N → ℂ) : Fin N → ℂ :=
  if (∑ k : Fin K, (1 + α k) * cascadedSinr H_hatH σ₀Sq w φ k /
        (1 + cascadedSinr H_hatH σ₀Sq w φ k)) ≤
      (∑ k : Fin K, (1 + α k) * cascadedSinr H_hatH σ₀Sq w φCand k /
        (1 + cascadedSinr H_hatH σ₀Sq w φCand k)) then φCand else φ

theorem isUnitModulus_safeguardedPhiCascadedUpdate {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) {φ φCand : Fin N → ℂ} (hφ : IsUnitModulus φ)
    (hCand : IsUnitModulus φCand) :
    IsUnitModulus (safeguardedPhiCascadedUpdate H_hatH σ₀Sq α w φ φCand) := by
  unfold safeguardedPhiCascadedUpdate; split_ifs
  · exact hCand
  · exact hφ

theorem cascadedQuadReflectingObj_safeguarded_le {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ₀Sq : ℝ) (α : Fin K → ℝ)
    (w : Fin K → Fin M → ℂ) (φ φCand : Fin N → ℂ) :
    ∑ k : Fin K, (1 + α k) * cascadedSinr H_hatH σ₀Sq w φ k /
        (1 + cascadedSinr H_hatH σ₀Sq w φ k) ≤
      ∑ k : Fin K, (1 + α k) *
        cascadedSinr H_hatH σ₀Sq w (safeguardedPhiCascadedUpdate H_hatH σ₀Sq α w φ φCand) k /
        (1 + cascadedSinr H_hatH σ₀Sq w
          (safeguardedPhiCascadedUpdate H_hatH σ₀Sq α w φ φCand) k) := by
  unfold safeguardedPhiCascadedUpdate; split_ifs with h
  · exact h
  · exact le_rfl

end CascadedReflectingProposition7

section Algorithm2AndProposition8

/-- Iteration state `(α^{im}, W^{im}, φ^{im})` of Algorithm 2. -/
structure Algorithm2State (M N K : ℕ) where
  /-- Auxiliary fractional programming vector `α^{im}`. -/
  alpha : Fin K → ℝ
  /-- Active transmit beamforming vectors `w_1^{im}, ..., w_K^{im}`. -/
  w : Fin K → Fin M → ℂ
  /-- Passive RIS reflecting phase-shift vector `φ^{im}`. -/
  phi : Fin N → ℂ

/-- Feasibility of an Algorithm 2 state: `α_k ≥ 0`, `∑_k ‖w_k‖^2 ≤ P_T`, and `|φ_n| = 1`. -/
def IsFeasibleAlgorithm2State {M N K : ℕ} (P_T : ℝ) (s : Algorithm2State M N K) : Prop :=
  (∀ k : Fin K, 0 ≤ s.alpha k) ∧ SatisfiesPowerConstraint P_T s.w ∧ IsUnitModulus s.phi

/-- Non-vacuity of `IsFeasibleAlgorithm2State`: the zero beamformer and all-ones RIS phase
vector form a feasible Algorithm 2 state for any `P_T ≥ 0`. -/
theorem isFeasibleAlgorithm2State_default {M N K : ℕ} {P_T : ℝ} (hP : 0 ≤ P_T) :
    IsFeasibleAlgorithm2State (M := M) (N := N) (K := K) P_T ⟨0, 0, fun _ ↦ 1⟩ :=
  ⟨fun _ ↦ le_rfl, satisfiesPowerConstraint_zero hP, (isUnitModulus_iff _).mpr fun _ ↦ norm_one⟩

/-- Power-constrained optimal beamforming update `W^{i}` given `(α^i, β^i, φ^{i-1})`. -/
noncomputable def algorithm2BeamformingUpdate {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ₀Sq : ℝ) {P_T : ℝ} (hP : 0 ≤ P_T)
    (α : Fin K → ℝ) (φ : Fin N → ℂ) (β : Fin K → ℂ) : Fin K → Fin M → ℂ :=
  Classical.choose (exists_optimal_cascadedBeamforming_vec H_hatH σ₀Sq hP α φ β)

private lemma algorithm2BeamformingUpdate_spec {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ₀Sq : ℝ) {P_T : ℝ} (hP : 0 ≤ P_T)
    (α : Fin K → ℝ) (φ : Fin N → ℂ) (β : Fin K → ℂ) :
    SatisfiesPowerConstraint P_T (algorithm2BeamformingUpdate H_hatH σ₀Sq hP α φ β) ∧
      ∀ w : Fin K → Fin M → ℂ, SatisfiesPowerConstraint P_T w →
        quadBeamformingCascadedObj H_hatH σ₀Sq α w φ β ≤
          quadBeamformingCascadedObj H_hatH σ₀Sq α
            (algorithm2BeamformingUpdate H_hatH σ₀Sq hP α φ β) φ β :=
  Classical.choose_spec (exists_optimal_cascadedBeamforming_vec H_hatH σ₀Sq hP α φ β)

/-- One full alternating iteration of **Algorithm 2** (Section IV-B). -/
noncomputable def algorithm2Step {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    (σ₀Sq : ℝ) {P_T : ℝ} (hP : 0 ≤ P_T) (s : Algorithm2State M N K) : Algorithm2State M N K :=
  let αNew := optAlphaCascaded H_hatH σ₀Sq s.w s.phi
  let βNew := optBetaCascaded H_hatH σ₀Sq αNew s.w s.phi
  let wNew := algorithm2BeamformingUpdate H_hatH σ₀Sq hP αNew s.phi βNew
  let εNew := optEpsilonCascaded H_hatH σ₀Sq αNew wNew s.phi
  let φCand := optPhiCascadedSweep H_hatH αNew wNew s.phi εNew
  ⟨αNew, wNew, safeguardedPhiCascadedUpdate H_hatH σ₀Sq αNew wNew s.phi φCand⟩

/-- Algorithm 2 preserves state feasibility at every step. -/
theorem algorithm2Step_feasible {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 ≤ P_T) {s : Algorithm2State M N K}
    (hs : IsFeasibleAlgorithm2State P_T s) :
    IsFeasibleAlgorithm2State P_T (algorithm2Step H_hatH σ₀Sq hP s) := by
  rcases hs with ⟨_, _, hφ⟩
  exact ⟨fun k ↦ optAlphaCascaded_nonneg H_hatH hσ s.w s.phi k,
    (algorithm2BeamformingUpdate_spec H_hatH σ₀Sq hP _ _ _).1,
    isUnitModulus_safeguardedPhiCascadedUpdate H_hatH σ₀Sq _ _ hφ
      (isUnitModulus_optPhiCascadedSweep H_hatH _ _ hφ _)⟩

/-- Step-wise monotonic ascent `f_1(s) ≤ f_1(algorithm2Step s)` of the Lagrangian dual
objective in Algorithm 2. -/
theorem cascadedLagrangianDualObj_step_le {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 ≤ P_T) {s : Algorithm2State M N K}
    (hs : IsFeasibleAlgorithm2State P_T s) :
    cascadedLagrangianDualObj H_hatH σ₀Sq s.alpha s.w s.phi ≤
      cascadedLagrangianDualObj H_hatH σ₀Sq
        (algorithm2Step H_hatH σ₀Sq hP s).alpha
        (algorithm2Step H_hatH σ₀Sq hP s).w
        (algorithm2Step H_hatH σ₀Sq hP s).phi := by
  rcases hs with ⟨hα, hw, _⟩; set s' := algorithm2Step H_hatH σ₀Sq hP s
  have hα_pos : ∀ k : Fin K, -1 < s.alpha k := fun k ↦ by linarith [hα k]
  have hαNew_nn : ∀ k : Fin K, 0 ≤ s'.alpha k :=
    fun k ↦ optAlphaCascaded_nonneg H_hatH hσ s.w s.phi k
  have hstep1 := cascadedLagrangianDualObj_le_optAlpha H_hatH hσ hα_pos s.w s.phi
  have hs'_alpha : s'.alpha = optAlphaCascaded H_hatH σ₀Sq s.w s.phi := rfl
  have hstep2 : ∑ k : Fin K, (1 + s'.alpha k) * cascadedSinr H_hatH σ₀Sq s.w s.phi k /
        (1 + cascadedSinr H_hatH σ₀Sq s.w s.phi k) ≤
      ∑ k : Fin K, (1 + s'.alpha k) * cascadedSinr H_hatH σ₀Sq s'.w s.phi k /
        (1 + cascadedSinr H_hatH σ₀Sq s'.w s.phi k) := by
    rw [← quadBeamformingCascadedObj_optBeta_eq H_hatH hσ hαNew_nn s.w s.phi,
      ← quadBeamformingCascadedObj_optBeta_eq H_hatH hσ hαNew_nn s'.w s.phi]
    exact le_trans ((algorithm2BeamformingUpdate_spec H_hatH σ₀Sq hP s'.alpha s.phi _).2 s.w hw)
      (quadBeamformingCascadedObj_le_optBeta H_hatH hσ hαNew_nn s'.w s.phi _)
  have hstep3 := cascadedQuadReflectingObj_safeguarded_le H_hatH σ₀Sq s'.alpha s'.w s.phi
    (optPhiCascadedSweep H_hatH s'.alpha s'.w s.phi
      (optEpsilonCascaded H_hatH σ₀Sq s'.alpha s'.w s.phi))
  have hs'_phi : s'.phi = safeguardedPhiCascadedUpdate H_hatH σ₀Sq s'.alpha s'.w s.phi
      (optPhiCascadedSweep H_hatH s'.alpha s'.w s.phi
        (optEpsilonCascaded H_hatH σ₀Sq s'.alpha s'.w s.phi)) := rfl
  unfold cascadedLagrangianDualObj at hstep1 ⊢
  rw [← hs'_alpha] at hstep1; rw [← hs'_phi] at hstep3; linarith

/-- Feasibility is preserved along the entire trajectory `(algorithm2Step^[t]) s₀`. -/
theorem algorithm2Iter_feasible {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 ≤ P_T) {s₀ : Algorithm2State M N K}
    (hs₀ : IsFeasibleAlgorithm2State P_T s₀) (t : ℕ) :
    IsFeasibleAlgorithm2State P_T ((algorithm2Step H_hatH σ₀Sq hP)^[t] s₀) := by
  induction t with
  | zero => exact hs₀
  | succ t ih => rw [Function.iterate_succ_apply']; exact algorithm2Step_feasible H_hatH hσ hP ih

/-- Monotonicity of `t ↦ f_1((algorithm2Step^[t]) s₀)` (Proposition 8, Part 1). -/
theorem cascadedLagrangianDualObj_iter_monotone {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 ≤ P_T)
    {s₀ : Algorithm2State M N K} (hs₀ : IsFeasibleAlgorithm2State P_T s₀) :
    Monotone (fun t : ℕ ↦
      let st := (algorithm2Step H_hatH σ₀Sq hP)^[t] s₀
      cascadedLagrangianDualObj H_hatH σ₀Sq st.alpha st.w st.phi) := by
  refine monotone_nat_of_le_succ fun t ↦ ?_; dsimp only; rw [Function.iterate_succ_apply']
  exact cascadedLagrangianDualObj_step_le H_hatH hσ hP
    (algorithm2Iter_feasible H_hatH hσ hP hs₀ t)

/-- Uniform upper bound on `f_1(α, W, φ)` over all feasible `(α, W, φ)` (Proposition 8, Part 2). -/
theorem cascadedLagrangianDualObj_le_uniformBound {M N K : ℕ}
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 ≤ P_T)
    {s : Algorithm2State M N K} (hs : IsFeasibleAlgorithm2State P_T s) :
    cascadedLagrangianDualObj H_hatH σ₀Sq s.alpha s.w s.phi ≤
      ∑ k : Fin K, Real.log
        (1 + (∑ m : Fin M, (∑ n : Fin N, ‖H_hatH k n m‖) ^ 2) * P_T / σ₀Sq) := by
  rcases hs with ⟨hα, hw, hφ⟩
  rw [satisfiesPowerConstraint_iff] at hw; rw [isUnitModulus_iff] at hφ
  have hα_pos : ∀ k : Fin K, -1 < s.alpha k := fun k ↦ by linarith [hα k]
  have hle1 : cascadedLagrangianDualObj H_hatH σ₀Sq s.alpha s.w s.phi ≤
      cascadedSumRate H_hatH σ₀Sq s.w s.phi := by
    rw [← cascadedLagrangianDualObj_optAlpha_eq H_hatH hσ s.w s.phi]
    exact cascadedLagrangianDualObj_le_optAlpha H_hatH hσ hα_pos s.w s.phi
  refine le_trans hle1 ?_
  unfold cascadedSumRate; refine Finset.sum_le_sum fun k _ ↦ Real.log_le_log
    (by linarith [cascadedSinr_nonneg H_hatH hσ s.w s.phi k]) ?_
  gcongr; unfold cascadedSinr
  refine div_le_div₀ (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hP) ?_ hσ
    (by linarith [Finset.sum_nonneg fun (i : Fin K) (_ : i ∈ Finset.univ.erase k) ↦
      sq_nonneg ‖star s.phi ⬝ᵥ (H_hatH k *ᵥ s.w i)‖])
  rw [← dotProduct_cascadedEquivChannel]
  refine le_trans (norm_dotProduct_sq_le _ _) (mul_le_mul ?_
    (le_trans (Finset.single_le_sum (fun i _ ↦ vecNormSq_nonneg (s.w i)) (Finset.mem_univ k)) hw)
    (vecNormSq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  rw [vecNormSq_def]; refine Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [cascadedEquivChannel_apply]; refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
  exact Finset.sum_congr rfl fun n _ ↦ by rw [norm_mul, norm_star, hφ n, mul_one]

/-- **Proposition 8** (Section IV-B): starting from any feasible initialization
`(α^0, W^0, φ^0)`, the objective sequence generated by Algorithm 2 converges. -/
theorem algorithm2_converges {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 ≤ P_T) {s₀ : Algorithm2State M N K}
    (hs₀ : IsFeasibleAlgorithm2State P_T s₀) :
    ∃ L : ℝ, Filter.Tendsto (fun t : ℕ ↦
      let st := (algorithm2Step H_hatH σ₀Sq hP)^[t] s₀
      cascadedLagrangianDualObj H_hatH σ₀Sq st.alpha st.w st.phi)
      Filter.atTop (nhds L) := by
  let f : ℕ → ℝ := fun t ↦
    let st := (algorithm2Step H_hatH σ₀Sq hP)^[t] s₀
    cascadedLagrangianDualObj H_hatH σ₀Sq st.alpha st.w st.phi
  refine ⟨⨆ t, f t, tendsto_atTop_ciSup (cascadedLagrangianDualObj_iter_monotone H_hatH hσ hP hs₀)
    ⟨∑ k : Fin K, Real.log (1 + (∑ m : Fin M, (∑ n : Fin N, ‖H_hatH k n m‖) ^ 2) * P_T / σ₀Sq),
      ?_⟩⟩
  rintro _ ⟨t, rfl⟩
  exact cascadedLagrangianDualObj_le_uniformBound H_hatH hσ hP
    (algorithm2Iter_feasible H_hatH hσ hP hs₀ t)

/-- For any positive stopping tolerance `τ > 0`, the per-iteration objective gain of
Algorithm 2 eventually falls below `τ`. -/
theorem algorithm2_increment_eventually_le {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 ≤ P_T) {s₀ : Algorithm2State M N K}
    (hs₀ : IsFeasibleAlgorithm2State P_T s₀) {τ : ℝ} (hτ : 0 < τ) :
    ∃ t : ℕ,
      let st := (algorithm2Step H_hatH σ₀Sq hP)^[t] s₀
      let st1 := (algorithm2Step H_hatH σ₀Sq hP)^[t + 1] s₀
      cascadedLagrangianDualObj H_hatH σ₀Sq st1.alpha st1.w st1.phi -
        cascadedLagrangianDualObj H_hatH σ₀Sq st.alpha st.w st.phi ≤ τ := by
  rcases algorithm2_converges H_hatH hσ hP hs₀ with ⟨_, hconv⟩
  rcases Metric.cauchySeq_iff.mp hconv.cauchySeq τ hτ with ⟨N₀, hN₀⟩; refine ⟨N₀, ?_⟩
  have hd := hN₀ (N₀ + 1) (Nat.le_succ N₀) N₀ le_rfl; rw [Real.dist_eq] at hd
  exact le_of_lt (lt_of_abs_lt hd)

/-- Finite-step termination of Algorithm 2 under tolerance `τ > 0`: there exists an iteration
threshold `T₀` such that for all `t ≥ T₀`, the per-iteration objective gain is at most `τ`. -/
theorem algorithm2_terminates {M N K : ℕ} (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ)
    {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq) (hP : 0 ≤ P_T) {s₀ : Algorithm2State M N K}
    (hs₀ : IsFeasibleAlgorithm2State P_T s₀) {τ : ℝ} (hτ : 0 < τ) :
    ∃ T₀ : ℕ, ∀ t ≥ T₀,
      let st := (algorithm2Step H_hatH σ₀Sq hP)^[t] s₀
      let st1 := (algorithm2Step H_hatH σ₀Sq hP)^[t + 1] s₀
      cascadedLagrangianDualObj H_hatH σ₀Sq st1.alpha st1.w st1.phi -
        cascadedLagrangianDualObj H_hatH σ₀Sq st.alpha st.w st.phi ≤ τ := by
  rcases algorithm2_converges H_hatH hσ hP hs₀ with ⟨_, hconv⟩
  rcases Metric.cauchySeq_iff.mp hconv.cauchySeq τ hτ with ⟨T₀, hT₀⟩
  refine ⟨T₀, fun t ht ↦ ?_⟩
  have hd := hT₀ (t + 1) (Nat.le_succ_of_le ht) t ht
  rw [Real.dist_eq] at hd
  exact le_of_lt (lt_of_abs_lt hd)

end Algorithm2AndProposition8

section EffectiveSumRate

/-- Effective sum rate `R̃ = ((ϒ - L) / ϒ) ∑_{k=1}^K log(1 + γ_k^{im})` accounting for pilot
overhead `L` within time-slot length `ϒ` (Section V-B, line 852). -/
noncomputable def effectiveSumRate {M N K : ℕ} (ϒ L : ℝ)
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) (σ₀Sq : ℝ)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) : ℝ :=
  ((ϒ - L) / ϒ) * cascadedSumRate H_hatH σ₀Sq w φ

/-- Nonnegativity of effective sum rate when `0 < ϒ`, `L ≤ ϒ`, and `0 < σ_0^2`. -/
theorem effectiveSumRate_nonneg {M N K : ℕ} {ϒ L : ℝ} (hϒ : 0 < ϒ) (hLϒ : L ≤ ϒ)
    (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) :
    0 ≤ effectiveSumRate ϒ L H_hatH σ₀Sq w φ := by
  unfold effectiveSumRate
  exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hϒ)) (cascadedSumRate_nonneg H_hatH hσ w φ)

/-- For fixed beamformer `W` and phase vector `φ`, the effective sum rate is antitone in the
pilot length `L` due to the shrinking data-transmission fraction `(ϒ - L) / ϒ`. -/
theorem effectiveSumRate_antitone_pilotLength {M N K : ℕ} {ϒ L₁ L₂ : ℝ} (hϒ : 0 < ϒ)
    (hL : L₁ ≤ L₂) (H_hatH : Fin K → Matrix (Fin N) (Fin M) ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    (w : Fin K → Fin M → ℂ) (φ : Fin N → ℂ) :
    effectiveSumRate ϒ L₂ H_hatH σ₀Sq w φ ≤ effectiveSumRate ϒ L₁ H_hatH σ₀Sq w φ := by
  unfold effectiveSumRate
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith) (le_of_lt hϒ)) (cascadedSumRate_nonneg H_hatH hσ w φ)

end EffectiveSumRate

end Papers.arxiv_2101_02904
