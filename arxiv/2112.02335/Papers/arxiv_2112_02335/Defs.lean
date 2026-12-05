module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chandan Kumar Sheemar, Symeon Chatzinotas,
   Dirk Slock, Eva Lagunas, Jorge Querol, "Parallel and Distributed Hybrid Beamforming for
   Multicell Millimeter Wave MIMO Full Duplex", arXiv:2112.02335 (v11),
   https://arxiv.org/abs/2112.02335. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# System Model, Phase Shifters, and Channel Carriers for Multicell mmWave Full-Duplex HYBF

This module formalizes the foundational matrix operators, discrete phase-shifter alphabet,
geometric multipath and Rician self-interference channel models, and multicell full-duplex
massive MIMO network and beamformer structures of `arXiv:2112.02335v11`:

1. **Matrix diagonal helpers (`Matrix.diagonal M.diag`), real trace, and log-determinant**
   (`reTrace`, `logReDet`, `det_eq_coe_re_and_pos_of_posDef`, `logReDet_inv_mul_of_posDef`,
   `logReDet_inv_mul_add_mul_conjTranspose`).
2. **Discrete phase-shifter alphabet and quantization** (`phaseAlphabet`, `unitModulusEntry`,
   `unitModulusMatrix`, `quantizePhaseEntry`, `quantizePhaseMatrix`).
3. **Geometric multipath mmWave and Rician LoS self-interference channels** (`ulaResponse`,
   `multipathChannel`, `losChannel`, `ricianSIChannel`).
4. **Multicell full-duplex hybrid MIMO network and beamformer carriers** (`MulticellFDNetwork`,
   `HybridBeamformer`, `ULCovFamily`, `DLCovFamily`, `CombinerFamily`).

## Main declarations

* `Papers.arxiv_2112_02335.reTrace`, `Papers.arxiv_2112_02335.logReDet`,
  `Papers.arxiv_2112_02335.posSemidef_diagonal_diag`,
  `Papers.arxiv_2112_02335.posDef_diagonal_diag`
* `Papers.arxiv_2112_02335.phaseAlphabet`, `Papers.arxiv_2112_02335.quantizePhaseMatrix`
* `Papers.arxiv_2112_02335.multipathChannel`, `Papers.arxiv_2112_02335.losChannel`,
  `Papers.arxiv_2112_02335.ricianSIChannel`
* `Papers.arxiv_2112_02335.MulticellFDNetwork`, `Papers.arxiv_2112_02335.HybridBeamformer`

## Source correspondence

* Section II of
  `main.tex` (`arXiv:2112.02335v11`).

## Formalization notes

* Line 265 writes `F_b ∈ ℂ^{N_b^{RF} × N_b}`, whereas every matrix product in the received
  signal, covariance, gradient, and analog combiner equations requires `F_b ∈ ℂ^{N_b × N_b^{RF}}`;
  `HybridBeamformer.F` and `CombinerFamily` use the consistent `N_b × N_b^{RF}` orientation.
-/

public section

namespace Papers.arxiv_2112_02335

open Matrix BigOperators
open scoped ComplexOrder

/-! ### 1. Matrix diagonal helpers, real trace, and log-determinant -/

/-- Additivity of `Matrix.diagonal M.diag` on square matrices. -/
theorem diagonal_diag_add {n R : Type*} [DecidableEq n] [AddZeroClass R] (A B : Matrix n n R) :
    Matrix.diagonal (A + B).diag = Matrix.diagonal A.diag + Matrix.diagonal B.diag := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- Compatibility of `Matrix.diagonal M.diag` with matrix subtraction. -/
theorem diagonal_diag_sub {n R : Type*} [DecidableEq n] [SubNegZeroMonoid R] (A B : Matrix n n R) :
    Matrix.diagonal (A - B).diag = Matrix.diagonal A.diag - Matrix.diagonal B.diag := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- Compatibility of `Matrix.diagonal M.diag` with scalar multiplication. -/
theorem diagonal_diag_smul {n S R : Type*} [DecidableEq n] [Zero R] [SMulZeroClass S R]
    (c : S) (A : Matrix n n R) :
    Matrix.diagonal (c • A).diag = c • Matrix.diagonal A.diag := by
  ext i j; by_cases h : i = j <;> simp [h]

/-- Extracting `Matrix.diagonal M.diag` preserves Hermitian symmetry. -/
theorem isHermitian_diagonal_diag {n : Type*} [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.IsHermitian) : (Matrix.diagonal M.diag).IsHermitian := by
  ext i j
  by_cases h : i = j
  · subst h; simpa using congr_arg (fun X : Matrix n n ℂ ↦ X i i) hM
  · simp [h, Ne.symm h]

/-- Extracting `Matrix.diagonal M.diag` preserves positive semidefiniteness of complex matrices. -/
theorem posSemidef_diagonal_diag {n : Type*} [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) : (Matrix.diagonal M.diag).PosSemidef :=
  Matrix.PosSemidef.diagonal fun _ ↦ hM.diag_nonneg

/-- Extracting `Matrix.diagonal M.diag` preserves positive definiteness of complex matrices. -/
theorem posDef_diagonal_diag {n : Type*} [DecidableEq n] {M : Matrix n n ℂ}
    (hM : M.PosDef) : (Matrix.diagonal M.diag).PosDef :=
  Matrix.PosDef.diagonal fun _ ↦ hM.diag_pos

/-- Real part of the trace of a complex square matrix, agreeing with the exact trace on Hermitian
matrices. -/
def reTrace {n : Type*} [Fintype n] (M : Matrix n n ℂ) : ℝ :=
  M.trace.re

theorem reTrace_def {n : Type*} [Fintype n] (M : Matrix n n ℂ) :
    reTrace M = M.trace.re := by rfl

@[simp]
theorem reTrace_zero {n : Type*} [Fintype n] : reTrace (0 : Matrix n n ℂ) = 0 := by
  simp [reTrace]

@[simp]
theorem reTrace_add {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    reTrace (A + B) = reTrace A + reTrace B := by
  simp [reTrace]

@[simp]
theorem reTrace_sub {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    reTrace (A - B) = reTrace A - reTrace B := by
  simp [reTrace]

@[simp]
theorem reTrace_neg {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    reTrace (-A) = -reTrace A := by
  simp [reTrace]

@[simp]
theorem reTrace_smul {n : Type*} [Fintype n] (c : ℝ) (A : Matrix n n ℂ) :
    reTrace (c • A) = c * reTrace A := by
  simp [reTrace]

/-- Cyclicity of `reTrace` on rectangular complex matrix products. -/
theorem reTrace_mul_comm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n m ℂ) :
    reTrace (A * B) = reTrace (B * A) := by
  rw [reTrace, reTrace, Matrix.trace_mul_comm]

/-- A positive-semidefinite complex matrix has non-negative real trace. -/
theorem reTrace_nonneg_of_posSemidef {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (hM : M.PosSemidef) : 0 ≤ reTrace M :=
  (Complex.nonneg_iff.mp hM.trace_nonneg).1

/-- Natural logarithm of the real part of the determinant of a complex square matrix. -/
noncomputable def logReDet {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : ℝ :=
  Real.log M.det.re

theorem logReDet_def {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    logReDet M = Real.log M.det.re := by rfl

@[simp]
theorem logReDet_one {n : Type*} [Fintype n] [DecidableEq n] :
    logReDet (1 : Matrix n n ℂ) = 0 := by
  simp [logReDet]

/-- Every positive-definite complex matrix has a real, strictly positive determinant. -/
theorem det_eq_coe_re_and_pos_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosDef) :
    M.det = (M.det.re : ℂ) ∧ 0 < M.det.re := by
  have hdet : M.det = ((∏ i, hM.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [hM.isHermitian.det_eq_prod_eigenvalues]
    norm_cast
  have hpos : 0 < ∏ i, hM.isHermitian.eigenvalues i :=
    Finset.prod_pos fun i _ ↦ hM.eigenvalues_pos i
  have hre : M.det.re = ∏ i, hM.isHermitian.eigenvalues i := by
    rw [hdet, Complex.ofReal_re]
  exact ⟨hre ▸ hdet, hre ▸ hpos⟩

/-- Logarithmic splitting `logReDet (A⁻¹ * B) = logReDet B - logReDet A` for positive-definite
complex matrices `A` and `B`. -/
theorem logReDet_inv_mul_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    logReDet (A⁻¹ * B) = logReDet B - logReDet A := by
  obtain ⟨hAdet, hApos⟩ := det_eq_coe_re_and_pos_of_posDef hA
  obtain ⟨hBdet, hBpos⟩ := det_eq_coe_re_and_pos_of_posDef hB
  have hquot : (A⁻¹ * B).det.re = B.det.re / A.det.re := by
    conv_lhs =>
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hAdet, hBdet,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← div_eq_inv_mul, Complex.ofReal_re]
  rw [logReDet, logReDet, logReDet, hquot, Real.log_div hBpos.ne' hApos.ne']

/-- Sylvester's determinant identity for `logReDet`: for positive-definite `R` and rectangular
`X`, `logReDet (R⁻¹ * (R + X * Xᴴ)) = logReDet (1 + Xᴴ * R⁻¹ * X)`. -/
theorem logReDet_inv_mul_add_mul_conjTranspose {n d : Type*} [Fintype n] [DecidableEq n]
    [Fintype d] [DecidableEq d] {R : Matrix n n ℂ} (hR : R.PosDef) (X : Matrix n d ℂ) :
    logReDet (R⁻¹ * (R + X * Xᴴ)) = logReDet (1 + Xᴴ * R⁻¹ * X) := by
  have h1 : R⁻¹ * (R + X * Xᴴ) = 1 + (R⁻¹ * X) * Xᴴ := by
    rw [Matrix.mul_add, Matrix.nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit),
      Matrix.mul_assoc]
  rw [h1, logReDet_def, logReDet_def, Matrix.det_one_add_mul_comm (R⁻¹ * X) Xᴴ]
  simp [Matrix.mul_assoc]

/-! ### 2. Phase-shifter alphabet and quantization -/

/-- Discrete phase-shifter alphabet `{e^{i 2π m / n_b} : m ∈ Fin n_b}` of unit-modulus complex
phases with resolution `n_b`. -/
noncomputable def phaseAlphabet (n_b : ℕ) : Set ℂ :=
  Set.range fun m : Fin n_b ↦ Complex.exp ((2 * Real.pi * (m : ℝ) / (n_b : ℝ) : ℝ) * Complex.I)

theorem phaseAlphabet_def (n_b : ℕ) :
    phaseAlphabet n_b =
      Set.range fun m : Fin n_b ↦
        Complex.exp ((2 * Real.pi * (m : ℝ) / (n_b : ℝ) : ℝ) * Complex.I) := by rfl

/-- The discrete phase alphabet is nonempty whenever `0 < n_b`. -/
theorem phaseAlphabet_nonempty {n_b : ℕ} (hn : 0 < n_b) : (phaseAlphabet n_b).Nonempty :=
  ⟨Complex.exp ((2 * Real.pi * ((⟨0, hn⟩ : Fin n_b) : ℝ) / (n_b : ℝ) : ℝ) * Complex.I),
   ⟨0, hn⟩, rfl⟩

/-- Every element of `phaseAlphabet n_b` has unit modulus. -/
theorem norm_eq_one_of_mem_phaseAlphabet {n_b : ℕ} {z : ℂ} (hz : z ∈ phaseAlphabet n_b) :
    ‖z‖ = 1 := by
  rcases hz with ⟨m, rfl⟩
  exact Complex.norm_exp_ofReal_mul_I _

/-- Unit-modulus phasor extraction `z / ‖z‖` (returning `1` at `z = 0`). -/
noncomputable def unitModulusEntry (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem unitModulusEntry_def (z : ℂ) :
    unitModulusEntry z = if z = 0 then 1 else z / (‖z‖ : ℂ) := by rfl

@[simp]
theorem norm_unitModulusEntry (z : ℂ) : ‖unitModulusEntry z‖ = 1 := by
  by_cases hz : z = 0 <;> simp [unitModulusEntry, hz]

/-- Entrywise unit-modulus projection of a complex matrix `X`. -/
noncomputable def unitModulusMatrix {m n : Type*} (X : Matrix m n ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ unitModulusEntry (X i j)

@[simp]
theorem unitModulusMatrix_apply {m n : Type*} (X : Matrix m n ℂ) (i : m) (j : n) :
    unitModulusMatrix X i j = unitModulusEntry (X i j) := by rfl

/-- Nearest-point phase quantizer mapping a complex scalar onto `phaseAlphabet n_b` when
`0 < n_b` (returning `1` in the unused degenerate `n_b = 0` case). -/
noncomputable def quantizePhaseEntry (n_b : ℕ) (z : ℂ) : ℂ :=
  if hn : 0 < n_b then
    have : Nonempty (Fin n_b) := ⟨⟨0, hn⟩⟩
    let u := unitModulusEntry z
    let f : Fin n_b → ℂ := fun m ↦
      Complex.exp ((2 * Real.pi * (m : ℝ) / (n_b : ℝ) : ℝ) * Complex.I)
    have hex : ∃ m : Fin n_b, ∀ m' : Fin n_b, ‖u - f m‖ ≤ ‖u - f m'‖ :=
      Finset.exists_min_image Finset.univ (fun m ↦ ‖u - f m‖) Finset.univ_nonempty |>
        fun ⟨m, _, hm⟩ ↦ ⟨m, fun m' ↦ hm m' (Finset.mem_univ m')⟩
    f hex.choose
  else 1

/-- Quantizing any scalar with positive resolution `n_b` lands in `phaseAlphabet n_b`. -/
theorem quantizePhaseEntry_mem_phaseAlphabet {n_b : ℕ} (hn : 0 < n_b) (z : ℂ) :
    quantizePhaseEntry n_b z ∈ phaseAlphabet n_b := by
  simp only [quantizePhaseEntry, hn, dite_true]
  exact ⟨_, rfl⟩

/-- Entrywise quantized phase-shifter projection of a complex matrix onto `phaseAlphabet n_b`. -/
noncomputable def quantizePhaseMatrix {m n : Type*} (n_b : ℕ) (X : Matrix m n ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ quantizePhaseEntry n_b (X i j)

@[simp]
theorem quantizePhaseMatrix_apply {m n : Type*} (n_b : ℕ) (X : Matrix m n ℂ) (i : m) (j : n) :
    quantizePhaseMatrix n_b X i j = quantizePhaseEntry n_b (X i j) := by rfl

/-- Every entry of `quantizePhaseMatrix n_b X` belongs to `phaseAlphabet n_b` when `0 < n_b`. -/
theorem quantizePhaseMatrix_mem_phaseAlphabet {m n : Type*} {n_b : ℕ} (hn : 0 < n_b)
    (X : Matrix m n ℂ) (i : m) (j : n) :
    quantizePhaseMatrix n_b X i j ∈ phaseAlphabet n_b :=
  quantizePhaseEntry_mem_phaseAlphabet hn (X i j)

/-! ### 3. Geometric multipath mmWave and Rician LoS channel constructors -/

/-- Half-wavelength uniform linear array (ULA) steering vector `a(θ)_m = e^{-i π m sin θ}`. -/
noncomputable def ulaResponse (M : ℕ) (theta : ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp ((-(Real.pi * (m : ℝ) * Real.sin theta) : ℝ) * Complex.I)

/-- Geometric multipath mmWave channel matrix `(1 / √N_rx) ∑_{p < N_p} α_p a_r(φ_p) a_t(θ_p)ᵀ`
(intended for `0 < N_rx`; returns `0` when `N_rx = 0` under real division by zero). -/
noncomputable def multipathChannel (N_rx M_tx N_paths : ℕ) (alpha : Fin N_paths → ℂ)
    (a_rx : Fin N_paths → Fin N_rx → ℂ) (a_tx : Fin N_paths → Fin M_tx → ℂ) :
    Matrix (Fin N_rx) (Fin M_tx) ℂ :=
  ((1 / Real.sqrt (N_rx : ℝ) : ℝ) : ℂ) •
    ∑ p : Fin N_paths, alpha p • Matrix.vecMulVec (a_rx p) (a_tx p)

theorem multipathChannel_def (N_rx M_tx N_paths : ℕ) (alpha : Fin N_paths → ℂ)
    (a_rx : Fin N_paths → Fin N_rx → ℂ) (a_tx : Fin N_paths → Fin M_tx → ℂ) :
    multipathChannel N_rx M_tx N_paths alpha a_rx a_tx =
      ((1 / Real.sqrt (N_rx : ℝ) : ℝ) : ℂ) •
        ∑ p : Fin N_paths, alpha p • Matrix.vecMulVec (a_rx p) (a_tx p) := by rfl

/-- Near-field spherical-wave Line-of-Sight (LoS) self-interference channel matrix with entries
`(ρ_b / r_{m,n}) e^{-i 2π r_{m,n} / λ}` (intended for `0 < dist m n` and `0 < wavelength`). -/
noncomputable def losChannel (N_b M_b : ℕ) (rho_b wavelength : ℝ)
    (dist : Fin N_b → Fin M_b → ℝ) : Matrix (Fin N_b) (Fin M_b) ℂ :=
  Matrix.of fun m n ↦
    ((rho_b / dist m n : ℝ) : ℂ) *
      Complex.exp ((-(2 * Real.pi * dist m n / wavelength) : ℝ) * Complex.I)

@[simp]
theorem losChannel_apply (N_b M_b : ℕ) (rho_b wavelength : ℝ)
    (dist : Fin N_b → Fin M_b → ℝ) (m : Fin N_b) (n : Fin M_b) :
    losChannel N_b M_b rho_b wavelength dist m n =
      ((rho_b / dist m n : ℝ) : ℂ) *
        Complex.exp ((-(2 * Real.pi * dist m n / wavelength) : ℝ) * Complex.I) := by rfl

/-- Squared Frobenius norm of `losChannel` equals `ρ_b^2 ∑_{m,n} r_{m,n}^{-2}`. -/
theorem norm_sq_losChannel_sum (N_b M_b : ℕ) (rho_b wavelength : ℝ)
    (dist : Fin N_b → Fin M_b → ℝ) :
    (∑ m : Fin N_b, ∑ n : Fin M_b, ‖losChannel N_b M_b rho_b wavelength dist m n‖ ^ 2) =
      rho_b ^ 2 * ∑ m : Fin N_b, ∑ n : Fin M_b, (dist m n)⁻¹ ^ 2 := by
  simp only [losChannel_apply, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I,
    mul_one, Real.norm_eq_abs, sq_abs, div_eq_mul_inv, mul_pow, ← Finset.mul_sum]

/-- Rician self-interference channel `√(κ_b / (κ_b + 1)) H_L + √(1 / (κ_b + 1)) H_R`
(intended for Rician K-factor `0 ≤ κ_b`, where weights satisfy `w_L^2 + w_R^2 = 1`). -/
noncomputable def ricianSIChannel {N_b M_b : ℕ} (kappa_b : ℝ)
    (H_L H_R : Matrix (Fin N_b) (Fin M_b) ℂ) : Matrix (Fin N_b) (Fin M_b) ℂ :=
  (Real.sqrt (kappa_b / (kappa_b + 1)) : ℂ) • H_L +
    (Real.sqrt (1 / (kappa_b + 1)) : ℂ) • H_R

theorem ricianSIChannel_def {N_b M_b : ℕ} (kappa_b : ℝ)
    (H_L H_R : Matrix (Fin N_b) (Fin M_b) ℂ) :
    ricianSIChannel kappa_b H_L H_R =
      (Real.sqrt (kappa_b / (kappa_b + 1)) : ℂ) • H_L +
        (Real.sqrt (1 / (kappa_b + 1)) : ℂ) • H_R := by rfl

/-- Unit-energy Rician factor identity `√(κ / (κ + 1))^2 + √(1 / (κ + 1))^2 = 1` for `0 ≤ κ`. -/
theorem ricianSIChannel_sq_weights {kappa : ℝ} (hk : 0 ≤ kappa) :
    Real.sqrt (kappa / (kappa + 1)) ^ 2 + Real.sqrt (1 / (kappa + 1)) ^ 2 = 1 := by
  have h1 : 0 < kappa + 1 := by linarith
  rw [Real.sq_sqrt (div_nonneg hk h1.le), Real.sq_sqrt (div_nonneg zero_le_one h1.le)]
  field_simp [h1.ne']

/-! ### 4. Multicell full-duplex MIMO network and hybrid beamformer carriers -/

/-- Complete channel, noise, limited-dynamic-range (LDR), rate-weight, and power-budget
specification of a multicell full-duplex massive MIMO network. -/
structure MulticellFDNetwork where
  /-- Number of full-duplex base-station cells `B`. -/
  B : ℕ
  /-- Number of multi-antenna downlink users `D_b` in cell `b`. -/
  D_b : Fin B → ℕ
  /-- Number of multi-antenna uplink users `U_b` in cell `b`. -/
  U_b : Fin B → ℕ
  /-- Number of transmit antennas `M_b` at FD BS `b`. -/
  M_b : Fin B → ℕ
  /-- Number of receive antennas `N_b` at FD BS `b`. -/
  N_b : Fin B → ℕ
  /-- Number of transmit RF chains `M_b^{RF}` at FD BS `b`. -/
  M_RF : Fin B → ℕ
  /-- Number of receive RF chains `N_b^{RF}` at FD BS `b`. -/
  N_RF : Fin B → ℕ
  /-- Number of receive antennas `N_{j_b}` at DL user `j_b`. -/
  N_dl : ∀ b : Fin B, Fin (D_b b) → ℕ
  /-- Number of transmit antennas `M_{k_b}` at UL user `k_b`. -/
  M_ul : ∀ b : Fin B, Fin (U_b b) → ℕ
  /-- Number of data streams `d_{j_b}` transmitted to DL user `j_b`. -/
  d_dl : ∀ b : Fin B, Fin (D_b b) → ℕ
  /-- Number of data streams `d_{k_b}` transmitted by UL user `k_b`. -/
  d_ul : ∀ b : Fin B, Fin (U_b b) → ℕ
  /-- Discrete phase-shifter resolution `n_b` at FD BS `b`. -/
  n_phase : Fin B → ℕ
  /-- Transmit LDR noise factor `k_{k_b}` of UL user `k_b`. -/
  k_ul : ∀ b : Fin B, Fin (U_b b) → ℝ
  /-- Receive LDR noise factor `β_{j_b}` of DL user `j_b`. -/
  beta_dl : ∀ b : Fin B, Fin (D_b b) → ℝ
  /-- Transmit LDR noise factor `k_b` of FD BS `b`. -/
  k_bs : Fin B → ℝ
  /-- Receive LDR noise factor `β_b` of FD BS `b`. -/
  beta_bs : Fin B → ℝ
  /-- Thermal noise variance `σ_b^2` at FD BS `b`. -/
  sigma_bs_sq : Fin B → ℝ
  /-- Thermal noise variance `σ_{j_b}^2` at DL user `j_b`. -/
  sigma_dl_sq : ∀ b : Fin B, Fin (D_b b) → ℝ
  /-- Non-negative rate weight `w_{k_b}` for UL user `k_b`. -/
  w_ul : ∀ b : Fin B, Fin (U_b b) → ℝ
  /-- Non-negative rate weight `w_{j_b}` for DL user `j_b`. -/
  w_dl : ∀ b : Fin B, Fin (D_b b) → ℝ
  /-- Sum-power budget `p_{k_b}` for UL user `k_b`. -/
  p_ul : ∀ b : Fin B, Fin (U_b b) → ℝ
  /-- Sum-power budget `p_b` for FD BS `b`. -/
  p_bs : Fin B → ℝ
  /-- Direct DL (`c = b`) and cross-cell BS-to-DL interference (`c ≠ b`) channels. -/
  H_bs_dl : ∀ (b : Fin B) (j : Fin (D_b b)) (c : Fin B),
    Matrix (Fin (N_dl b j)) (Fin (M_b c)) ℂ
  /-- Direct UL (`c = b`) and cross-cell UL-to-BS interference (`c ≠ b`) channels. -/
  H_ul_bs : ∀ (b c : Fin B) (k : Fin (U_b c)),
    Matrix (Fin (N_b b)) (Fin (M_ul c k)) ℂ
  /-- In-cell (`c = b`) and out-cell (`c ≠ b`) UL-to-DL cross-interference channels. -/
  H_ci : ∀ (b : Fin B) (j : Fin (D_b b)) (c : Fin B) (k : Fin (U_b c)),
    Matrix (Fin (N_dl b j)) (Fin (M_ul c k)) ℂ
  /-- BS-to-BS cross-interference (`c ≠ b`) and self-interference (`c = b`) channels. -/
  H_bs_bs : ∀ b c : Fin B, Matrix (Fin (N_b b)) (Fin (M_b c)) ℂ
  /-- Standing positivity of BS thermal noise variances `σ_b^2 > 0`. -/
  sigma_bs_sq_pos : ∀ b, 0 < sigma_bs_sq b
  /-- Standing positivity of DL user thermal noise variances `σ_{j_b}^2 > 0`. -/
  sigma_dl_sq_pos : ∀ b j, 0 < sigma_dl_sq b j
  /-- Non-negativity of UL transmit LDR factors `k_{k_b} ≥ 0`. -/
  k_ul_nonneg : ∀ b k, 0 ≤ k_ul b k
  /-- Non-negativity of DL receive LDR factors `β_{j_b} ≥ 0`. -/
  beta_dl_nonneg : ∀ b j, 0 ≤ beta_dl b j
  /-- Non-negativity of BS transmit LDR factors `k_b ≥ 0`. -/
  k_bs_nonneg : ∀ b, 0 ≤ k_bs b
  /-- Non-negativity of BS receive LDR factors `β_b ≥ 0`. -/
  beta_bs_nonneg : ∀ b, 0 ≤ beta_bs b
  /-- Non-negativity of UL rate weights `w_{k_b} ≥ 0`. -/
  w_ul_nonneg : ∀ b k, 0 ≤ w_ul b k
  /-- Non-negativity of DL rate weights `w_{j_b} ≥ 0`. -/
  w_dl_nonneg : ∀ b j, 0 ≤ w_dl b j
  /-- Non-negativity of UL power budgets `p_{k_b} ≥ 0`. -/
  p_ul_nonneg : ∀ b k, 0 ≤ p_ul b k
  /-- Non-negativity of BS power budgets `p_b ≥ 0`. -/
  p_bs_nonneg : ∀ b, 0 ≤ p_bs b
  /-- Positive phase-shifter resolution `n_b > 0`. -/
  n_phase_pos : ∀ b, 0 < n_phase b

/-- Direct downlink channel `H_{j_b} = H_bs_dl b j b`. -/
abbrev MulticellFDNetwork.H_dl (net : MulticellFDNetwork) (b : Fin net.B)
    (j : Fin (net.D_b b)) : Matrix (Fin (net.N_dl b j)) (Fin (net.M_b b)) ℂ :=
  net.H_bs_dl b j b

theorem MulticellFDNetwork.H_dl_def (net : MulticellFDNetwork) (b : Fin net.B)
    (j : Fin (net.D_b b)) : net.H_dl b j = net.H_bs_dl b j b := by rfl

/-- Direct uplink channel `H_{k_b} = H_ul_bs b b k`. -/
abbrev MulticellFDNetwork.H_ul (net : MulticellFDNetwork) (b : Fin net.B)
    (k : Fin (net.U_b b)) : Matrix (Fin (net.N_b b)) (Fin (net.M_ul b k)) ℂ :=
  net.H_ul_bs b b k

theorem MulticellFDNetwork.H_ul_def (net : MulticellFDNetwork) (b : Fin net.B)
    (k : Fin (net.U_b b)) : net.H_ul b k = net.H_ul_bs b b k := by rfl

/-- Self-interference channel `H_{b,b} = H_bs_bs b b` at FD BS `b`. -/
abbrev MulticellFDNetwork.H_si (net : MulticellFDNetwork) (b : Fin net.B) :
    Matrix (Fin (net.N_b b)) (Fin (net.M_b b)) ℂ :=
  net.H_bs_bs b b

theorem MulticellFDNetwork.H_si_def (net : MulticellFDNetwork) (b : Fin net.B) :
    net.H_si b = net.H_bs_bs b b := by rfl

/-- Hybrid analog/digital beamforming matrices `(U, V, W, F)` across all cells and users. -/
structure HybridBeamformer (net : MulticellFDNetwork) where
  /-- Digital uplink beamformers `U_{k_b} ∈ ℂ^{M_{k_b} × d_{k_b}}`. -/
  U : ∀ (b : Fin net.B) (k : Fin (net.U_b b)),
    Matrix (Fin (net.M_ul b k)) (Fin (net.d_ul b k)) ℂ
  /-- Digital downlink beamformers `V_{j_b} ∈ ℂ^{M_b^{RF} × d_{j_b}}`. -/
  V : ∀ (b : Fin net.B) (j : Fin (net.D_b b)),
    Matrix (Fin (net.M_RF b)) (Fin (net.d_dl b j)) ℂ
  /-- Analog transmit beamformers `W_b ∈ ℂ^{M_b × M_b^{RF}}` at FD BS `b`. -/
  W : ∀ b : Fin net.B, Matrix (Fin (net.M_b b)) (Fin (net.M_RF b)) ℂ
  /-- Analog receive combiners `F_b ∈ ℂ^{N_b × N_b^{RF}}` at FD BS `b`. -/
  F : ∀ b : Fin net.B, Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ

/-- Type alias for a family of uplink transmit covariance matrices `T_{k_b}` on `net`. -/
abbrev ULCovFamily (net : MulticellFDNetwork) : Type :=
  ∀ (b : Fin net.B) (k : Fin (net.U_b b)),
    Matrix (Fin (net.M_ul b k)) (Fin (net.M_ul b k)) ℂ

/-- Type alias for a family of downlink transmit covariance matrices `Q_{j_b}` on `net`. -/
abbrev DLCovFamily (net : MulticellFDNetwork) : Type :=
  ∀ b : Fin net.B, Fin (net.D_b b) →
    Matrix (Fin (net.M_b b)) (Fin (net.M_b b)) ℂ

/-- Type alias for a family of analog receive combiners `F_b` on `net`. -/
abbrev CombinerFamily (net : MulticellFDNetwork) : Type :=
  ∀ b : Fin net.B, Matrix (Fin (net.N_b b)) (Fin (net.N_RF b)) ℂ

end Papers.arxiv_2112_02335
