module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiancheng An, Qingqing Wu, Chau Yuen,
   "Scalable Channel Estimation and Reflection Optimization for Reconfigurable Intelligent
   Surface-Enhanced OFDM Systems", arXiv:2110.12799 (v1), https://arxiv.org/abs/2110.12799.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.LinearAlgebra.FiniteDimensional.ZeroPadding
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# System Model for RIS-Enhanced OFDM Communications

This module formalizes the baseband channel model, unnormalized discrete Fourier transform (DFT)
identities, achievable rate expression, and joint transmit power and passive reflection
optimization problem for a reconfigurable intelligent surface (RIS)-enhanced orthogonal frequency
division multiplexing (OFDM) system (`arXiv:2110.12799v1`, Section II).

## Main declarations

* `linearConv`, `directChannel`, `reflectedChannel`, `cascadedChannelMatrix`:
  linear convolution of AP–RIS and RIS–UE taps, zero-padded direct AP–UE and reflected baseband
  channels via `Pi.zeroPadLinearMap`, and the $N \times M$ cascaded reflected channel matrix.
* `IsUnitModulus`, `circleToPhase`, `compositeChannel`: unit-modulus constraint on the $M$
  passive RIS reflecting elements and the composite channel
  $\mathbf{d} + \mathbf{R}\boldsymbol{\phi}$.
* `dftMatrix`, `dftMatrix_eq_smul_canonical`, `dftVector`, `star_dftVector_dotProduct`,
  `dftMatrix_mulVec_eq_zmodDft`, `dftMatrix_conjTranspose_mul_self`,
  `dftMatrix_mul_conjTranspose_self`, `inv_dftMatrix_conjTranspose_mulVec`,
  `sum_norm_dftMatrix_mulVec_sq`: unnormalized $N$-point DFT matrix $\mathbf{F}$, its bridge to
  canonical `Matrix.dftMatrix` and `ZMod.dft`, orthogonality $\mathbf{F}^H \mathbf{F} =
  \mathbf{F}\mathbf{F}^H = N \mathbf{I}_N$, inversion, and Parseval energy identity.
* `subcarrierGain`, `achievableRate`, `IsFeasiblePower`, `IsJointFeasible`,
  `jointRateObjective`, `jointFeasible_nonempty`, `isCompact_jointFeasible`,
  `exists_isMaxOn_jointRateObjective`, `exists_isMaxOn_achievableRate`,
  `exists_optimal_power_and_reflection`, `benchmark_twoSubcarrier_subcarrierGain`: effective
  subcarrier channel gains, achievable spectral efficiency, compactness and nonemptiness of the
  joint feasible region, existence of a global maximizer, and concrete benchmark evaluation.

## Source correspondence

* `bare_jrnl_comsoc.tex` (`arXiv:2110.12799v1`, Section II
  ``, Figs. 1–2):
  - Baseband direct, reflected, and composite channels: `linearConv`,
    `directChannel`, `reflectedChannel`, `cascadedChannelMatrix`, `IsUnitModulus`, `circleToPhase`,
    `compositeChannel`, `compositeChannel_eq_add_sum`, `compositeChannel_eq_zero_of_le`,
    `benchmark_twoSubcarrier_subcarrierGain`.
  - Unnormalized $N$-point DFT matrix and inversion/Parseval identities: `dftMatrix`,
    `dftMatrix_eq_smul_canonical`, `dftVector`, `star_dftVector_dotProduct`,
    `dftMatrix_mulVec_eq_zmodDft`, `dftMatrix_conjTranspose_mul_self`,
    `dftMatrix_mul_conjTranspose_self`, `inv_dftMatrix_conjTranspose_mulVec`,
    `sum_norm_dftMatrix_mulVec_sq`.
  - Achievable rate (Eq. (1)): `subcarrierGain`, `sum_subcarrierGain_eq`, `achievableRate`,
    `achievableRate_nonneg`.
  - Joint transmit power allocation and RIS reflection optimization problem (Eq. (2) ``):
    `IsFeasiblePower`, `IsJointFeasible`, `jointRateObjective`,
    `achievableRate_eq_mul_jointRateObjective`, `jointFeasible_nonempty`,
    `isCompact_jointFeasible`, `exists_isMaxOn_jointRateObjective`,
    `exists_isMaxOn_achievableRate`, `exists_optimal_power_and_reflection`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2110_12799

/-! ### Baseband Channels, Linear Convolution, and Zero-Padding -/

section BasebandChannels

/-- Discrete linear convolution $(u * v)_k = \sum_{j} u_j v_{k - j}$ of an $L_u$-tap vector
`u : Fin Lᵤ → ℂ` and an $L_v$-tap vector `v : Fin Lᵥ → ℂ`, indexed over
`k : Fin (Lᵤ + Lᵥ - 1)`. -/
def linearConv {Lᵤ Lᵥ : ℕ} (u : Fin Lᵤ → ℂ) (v : Fin Lᵥ → ℂ)
    (k : Fin (Lᵤ + Lᵥ - 1)) : ℂ :=
  ∑ j : Fin Lᵤ,
    if h : (j : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) - (j : ℕ) < Lᵥ then
      u j * v ⟨(k : ℕ) - (j : ℕ), h.2⟩
    else 0

/-- Definitional function-level formula for `linearConv`. -/
theorem linearConv_def {Lᵤ Lᵥ : ℕ} (u : Fin Lᵤ → ℂ) (v : Fin Lᵥ → ℂ) :
    linearConv u v = fun k : Fin (Lᵤ + Lᵥ - 1) ↦
      ∑ j : Fin Lᵤ,
        if h : (j : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) - (j : ℕ) < Lᵥ then
          u j * v ⟨(k : ℕ) - (j : ℕ), h.2⟩
        else 0 := by
  rfl

/-- Pointwise evaluation of `linearConv`. -/
@[simp, grind =]
theorem linearConv_apply {Lᵤ Lᵥ : ℕ} (u : Fin Lᵤ → ℂ) (v : Fin Lᵥ → ℂ)
    (k : Fin (Lᵤ + Lᵥ - 1)) :
    linearConv u v k =
      ∑ j : Fin Lᵤ,
        if h : (j : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) - (j : ℕ) < Lᵥ then
          u j * v ⟨(k : ℕ) - (j : ℕ), h.2⟩
        else 0 := by
  rfl

/-- Linear convolution with the zero vector on the left vanishes identically. -/
@[simp]
theorem linearConv_zero_left {Lᵤ Lᵥ : ℕ} (v : Fin Lᵥ → ℂ) :
    linearConv (0 : Fin Lᵤ → ℂ) v = 0 := by
  ext k
  simp

/-- Linear convolution with the zero vector on the right vanishes identically. -/
@[simp]
theorem linearConv_zero_right {Lᵤ Lᵥ : ℕ} (u : Fin Lᵤ → ℂ) :
    linearConv u (0 : Fin Lᵥ → ℂ) = 0 := by
  ext k
  simp

/-- Zero-padded $N$-tap direct baseband channel $\mathbf{d} \in \mathbb{C}^N$ obtained from the
$L_d$-tap AP–UE channel $\tilde{\mathbf{d}} \in \mathbb{C}^{L_d}$ when $L_d \le N$. -/
def directChannel {L_d N : ℕ} (_hLd : L_d ≤ N) (d_tilde : Fin L_d → ℂ) : Fin N → ℂ :=
  Pi.zeroPadLinearMap ℂ L_d N d_tilde

/-- Definitional formula for `directChannel`. -/
theorem directChannel_def {L_d N : ℕ} (hLd : L_d ≤ N) (d_tilde : Fin L_d → ℂ) :
    directChannel hLd d_tilde = Pi.zeroPadLinearMap ℂ L_d N d_tilde := by
  rfl

/-- Pointwise evaluation of `directChannel`. -/
@[simp, grind =]
theorem directChannel_apply {L_d N : ℕ} (hLd : L_d ≤ N) (d_tilde : Fin L_d → ℂ) (k : Fin N) :
    directChannel hLd d_tilde k = Pi.zeroPadLinearMap ℂ L_d N d_tilde k := by
  rfl

/-- Zero-padded $N$-tap cascaded reflected channel $\mathbf{r}_m \in \mathbb{C}^N$ via a single
RIS element, obtained by zero-padding the linear convolution $\mathbf{u}_m * \mathbf{v}_m$ of
length $L_r = L_u + L_v - 1 \le N$. -/
def reflectedChannel {Lᵤ Lᵥ N : ℕ} (_hLr : Lᵤ + Lᵥ - 1 ≤ N)
    (u : Fin Lᵤ → ℂ) (v : Fin Lᵥ → ℂ) : Fin N → ℂ :=
  Pi.zeroPadLinearMap ℂ (Lᵤ + Lᵥ - 1) N (linearConv u v)

/-- Definitional formula for `reflectedChannel`. -/
theorem reflectedChannel_def {Lᵤ Lᵥ N : ℕ} (hLr : Lᵤ + Lᵥ - 1 ≤ N)
    (u : Fin Lᵤ → ℂ) (v : Fin Lᵥ → ℂ) :
    reflectedChannel hLr u v = Pi.zeroPadLinearMap ℂ (Lᵤ + Lᵥ - 1) N (linearConv u v) := by
  rfl

/-- Pointwise evaluation of `reflectedChannel`. -/
@[simp, grind =]
theorem reflectedChannel_apply {Lᵤ Lᵥ N : ℕ} (hLr : Lᵤ + Lᵥ - 1 ≤ N)
    (u : Fin Lᵤ → ℂ) (v : Fin Lᵥ → ℂ) (k : Fin N) :
    reflectedChannel hLr u v k = Pi.zeroPadLinearMap ℂ (Lᵤ + Lᵥ - 1) N (linearConv u v) k := by
  rfl

/-- The $N \times M$ cascaded reflected channel matrix $\mathbf{R} = [\mathbf{r}_1, \dots,
\mathbf{r}_M] \in \mathbb{C}^{N \times M}$, whose $m$-th column is the zero-padded cascaded
reflected channel via the $m$-th RIS element. -/
def cascadedChannelMatrix {Lᵤ Lᵥ N M : ℕ} (hLr : Lᵤ + Lᵥ - 1 ≤ N)
    (u : Fin M → Fin Lᵤ → ℂ) (v : Fin M → Fin Lᵥ → ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun k m ↦ reflectedChannel hLr (u m) (v m) k

/-- Definitional formula for `cascadedChannelMatrix`. -/
theorem cascadedChannelMatrix_def {Lᵤ Lᵥ N M : ℕ} (hLr : Lᵤ + Lᵥ - 1 ≤ N)
    (u : Fin M → Fin Lᵤ → ℂ) (v : Fin M → Fin Lᵥ → ℂ) :
    cascadedChannelMatrix hLr u v =
      Matrix.of fun k m ↦ reflectedChannel hLr (u m) (v m) k := by
  rfl

/-- Entrywise evaluation of `cascadedChannelMatrix`. -/
@[simp, grind =]
theorem cascadedChannelMatrix_apply {Lᵤ Lᵥ N M : ℕ} (hLr : Lᵤ + Lᵥ - 1 ≤ N)
    (u : Fin M → Fin Lᵤ → ℂ) (v : Fin M → Fin Lᵥ → ℂ) (k : Fin N) (m : Fin M) :
    cascadedChannelMatrix hLr u v k m = reflectedChannel hLr (u m) (v m) k := by
  rfl

/-- The $m$-th column of `cascadedChannelMatrix hLr u v` equals
`reflectedChannel hLr (u m) (v m)`. -/
theorem cascadedChannelMatrix_col {Lᵤ Lᵥ N M : ℕ} (hLr : Lᵤ + Lᵥ - 1 ≤ N)
    (u : Fin M → Fin Lᵤ → ℂ) (v : Fin M → Fin Lᵥ → ℂ) (m : Fin M) :
    (cascadedChannelMatrix hLr u v).col m = reflectedChannel hLr (u m) (v m) := by
  ext k
  rfl

end BasebandChannels

/-! ### RIS Reflection Vector and Composite Channel -/

section CompositeChannel

/-- Unit-modulus constraint $|\phi_m| = 1$ for all $m \in \{0, \dots, M - 1\}$ on the RIS
reflection coefficient vector $\boldsymbol{\phi} \in \mathbb{C}^M$. -/
def IsUnitModulus {M : ℕ} (φ : Fin M → ℂ) : Prop :=
  ∀ m : Fin M, ‖φ m‖ = 1

/-- Definitional characterization of `IsUnitModulus`. -/
theorem isUnitModulus_def {M : ℕ} (φ : Fin M → ℂ) :
    IsUnitModulus φ ↔ ∀ m : Fin M, ‖φ m‖ = 1 := by
  rfl

/-- Pointwise norm characterization of `IsUnitModulus`. -/
@[simp, grind =]
theorem isUnitModulus_iff {M : ℕ} (φ : Fin M → ℂ) :
    IsUnitModulus φ ↔ ∀ m : Fin M, ‖φ m‖ = 1 := by
  rfl

/-- Embeds a phase-shift vector `θ : Fin M → Circle` on the unit circle into `Fin M → ℂ`. -/
def circleToPhase {M : ℕ} (θ : Fin M → Circle) : Fin M → ℂ :=
  fun m ↦ (θ m : ℂ)

/-- Definitional formula for `circleToPhase`. -/
theorem circleToPhase_def {M : ℕ} (θ : Fin M → Circle) :
    circleToPhase θ = fun m ↦ (θ m : ℂ) := by
  rfl

/-- Pointwise evaluation of `circleToPhase`. -/
@[simp, grind =]
theorem circleToPhase_apply {M : ℕ} (θ : Fin M → Circle) (m : Fin M) :
    circleToPhase θ m = (θ m : ℂ) := by
  rfl

/-- Every vector of unit-circle phase shifts satisfies `IsUnitModulus`. -/
theorem isUnitModulus_circleToPhase {M : ℕ} (θ : Fin M → Circle) :
    IsUnitModulus (circleToPhase θ) := by
  intro m
  exact Circle.norm_coe (θ m)

/-- Composite AP–UE baseband channel $\mathbf{h} = \mathbf{d} + \mathbf{R}\boldsymbol{\phi}
\in \mathbb{C}^N$ combining the direct link $\mathbf{d}$ and the RIS-reflected link
$\mathbf{R}\boldsymbol{\phi}$. -/
def compositeChannel {N M : ℕ} (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ)
    (φ : Fin M → ℂ) : Fin N → ℂ :=
  d + R.mulVec φ

/-- Definitional formula for `compositeChannel`. -/
theorem compositeChannel_def {N M : ℕ} (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ)
    (φ : Fin M → ℂ) :
    compositeChannel d R φ = d + R.mulVec φ := by
  rfl

/-- Pointwise evaluation of `compositeChannel`. -/
@[simp, grind =]
theorem compositeChannel_apply {N M : ℕ} (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ)
    (φ : Fin M → ℂ) (k : Fin N) :
    compositeChannel d R φ k = d k + (R.mulVec φ) k := by
  rfl

/-- Column-expansion identity for the composite channel:
$\mathbf{h} = \mathbf{d} + \sum_{m=0}^{M-1} \phi_m \mathbf{r}_m$, where $\mathbf{r}_m$ is the
$m$-th column of $\mathbf{R}$. -/
theorem compositeChannel_eq_add_sum {N M : ℕ} (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) :
    compositeChannel d R φ = d + ∑ m : Fin M, φ m • R.col m := by
  ext k
  simp [compositeChannel, Matrix.mulVec, dotProduct, mul_comm]

/-- Vanishing of the zero-padded composite channel beyond the maximum reflected delay spread
$L_r = L_u + L_v - 1$ whenever $L_d \le L_r \le N$: for all tap indices $k \ge L_r$,
$(\mathbf{d} + \mathbf{R}\boldsymbol{\phi})_k = 0$. -/
theorem compositeChannel_eq_zero_of_le {L_d Lᵤ Lᵥ N M : ℕ}
    (hLd : L_d ≤ N) (hLr : Lᵤ + Lᵥ - 1 ≤ N) (hLdr : L_d ≤ Lᵤ + Lᵥ - 1)
    (d_tilde : Fin L_d → ℂ) (u : Fin M → Fin Lᵤ → ℂ) (v : Fin M → Fin Lᵥ → ℂ)
    (φ : Fin M → ℂ) (k : Fin N) (hk : Lᵤ + Lᵥ - 1 ≤ (k : ℕ)) :
    compositeChannel (directChannel hLd d_tilde)
      (cascadedChannelMatrix hLr u v) φ k = 0 := by
  have hkd : L_d ≤ (k : ℕ) := hLdr.trans hk
  have hd : directChannel hLd d_tilde k = 0 := by
    rw [directChannel_apply]
    exact Pi.zeroPadLinearMap_apply_of_le d_tilde hkd
  have hR : ∀ m : Fin M, cascadedChannelMatrix hLr u v k m = 0 := fun m ↦ by
    rw [cascadedChannelMatrix_apply, reflectedChannel_apply]
    exact Pi.zeroPadLinearMap_apply_of_le (linearConv (u m) (v m)) hk
  rw [compositeChannel_apply, hd, zero_add, Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_zero fun m _ ↦ by rw [hR m, zero_mul]

end CompositeChannel

/-! ### Unnormalized $N$-Point DFT Matrix and Inversion / Parseval Identities -/

section DiscreteFourierTransform

/-- Unnormalized $N$-point discrete Fourier transform matrix $\mathbf{F} \in
\mathbb{C}^{N \times N}$ with entries $F_{n, k} = \exp(-2\pi i n k / N)$. -/
noncomputable def dftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n k : Fin N ↦
    Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (N : ℂ)))

/-- Definitional formula for `dftMatrix`. -/
theorem dftMatrix_def (N : ℕ) :
    dftMatrix N = Matrix.of fun n k : Fin N ↦
      Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (N : ℂ))) := by
  rfl

/-- Entrywise evaluation of `dftMatrix`. -/
theorem dftMatrix_apply (N : ℕ) (n k : Fin N) :
    dftMatrix N n k =
      Complex.exp (-2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (N : ℂ))) := by
  rfl

/-- Bridge relating the unnormalized DFT matrix `dftMatrix N` to the canonical normalized unitary
DFT matrix `Matrix.dftMatrix N`: $\mathbf{F} = \sqrt{N}\,\mathbf{F}_{\mathrm{unit}}$. -/
theorem dftMatrix_eq_smul_canonical (N : ℕ) [NeZero N] :
    dftMatrix N = (Real.sqrt N : ℂ) • Matrix.dftMatrix N := by
  have hsqrt : (Real.sqrt N : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
  ext n k
  rw [dftMatrix_apply, Matrix.smul_apply, Matrix.dftMatrix_apply, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul]
  congr 1
  ring

/-- Symmetry of the unnormalized DFT matrix: $\mathbf{F}^T = \mathbf{F}$. -/
theorem dftMatrix_transpose (N : ℕ) : (dftMatrix N)ᵀ = dftMatrix N := by
  ext n k
  simp [dftMatrix_apply, mul_comm]

/-- The $n$-th Fourier basis vector $\mathbf{f}_n \in \mathbb{C}^N$ with entries
$f_{n, k} = \exp(2\pi i n k / N)$, so that $\mathbf{f}_n^H$ is the $n$-th row of `dftMatrix N`. -/
noncomputable def dftVector (N : ℕ) (n k : Fin N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (N : ℂ)))

/-- Definitional formula for `dftVector`. -/
theorem dftVector_def (N : ℕ) (n : Fin N) :
    dftVector N n = fun k : Fin N ↦
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (N : ℂ))) := by
  rfl

/-- Entrywise evaluation of `dftVector`. -/
theorem dftVector_apply (N : ℕ) (n k : Fin N) :
    dftVector N n k =
      Complex.exp (2 * Real.pi * Complex.I * ((n : ℂ) * (k : ℂ) / (N : ℂ))) := by
  rfl

private lemma star_dftVector_eq (N : ℕ) (n k : Fin N) :
    star (dftVector N n k) = dftMatrix N n k := by
  rw [dftVector_apply, dftMatrix_apply, RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_natCast,
    Complex.conj_I]
  ring

/-- Inner-product evaluation with the conjugate-transposed Fourier basis vector:
$\mathbf{f}_n^H \mathbf{h} = (\mathbf{F}\mathbf{h})_n$. -/
theorem star_dftVector_dotProduct {N : ℕ} (n : Fin N) (h : Fin N → ℂ) :
    star (dftVector N n) ⬝ᵥ h = ((dftMatrix N).mulVec h) n := by
  simp only [dotProduct, Pi.star_apply, star_dftVector_eq, Matrix.mulVec]

private lemma finEquiv_eq_natCast {N : ℕ} [NeZero N] (m : Fin N) :
    ZMod.finEquiv N m = ((m : ℕ) : ZMod N) := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ M => exact (ZMod.natCast_zmod_val ((ZMod.finEquiv (M + 1)) m)).symm

/-- Bridge between matrix multiplication by `dftMatrix N` on `Fin N → ℂ` and Mathlib's
`ZMod.dft` (`𝓕`) via `ZMod.finEquiv N`. -/
theorem dftMatrix_mulVec_eq_zmodDft {N : ℕ} [NeZero N] (h : Fin N → ℂ) (n : Fin N) :
    ((dftMatrix N).mulVec h) n =
      ZMod.dft (fun j : ZMod N ↦ h ((ZMod.finEquiv N).symm j)) (ZMod.finEquiv N n) := by
  rw [ZMod.dft_apply]
  change ∑ k : Fin N, dftMatrix N n k * h k =
    ∑ j : ZMod N, ZMod.stdAddChar (-(j * ZMod.finEquiv N n)) •
      h ((ZMod.finEquiv N).symm j)
  refine Fintype.sum_equiv (ZMod.finEquiv N).toEquiv
    (fun k : Fin N ↦ dftMatrix N n k * h k)
    (fun j : ZMod N ↦ ZMod.stdAddChar (-(j * ZMod.finEquiv N n)) •
      h ((ZMod.finEquiv N).symm j))
    fun k ↦ ?_
  have hk1 : (ZMod.finEquiv N).toEquiv k = ((k : ℕ) : ZMod N) := finEquiv_eq_natCast k
  have hk2 : (ZMod.finEquiv N).symm ((ZMod.finEquiv N).toEquiv k) = k :=
    (ZMod.finEquiv N).symm_apply_apply k
  rw [hk2, hk1, finEquiv_eq_natCast n, smul_eq_mul]
  have harg : -(((k : ℕ) : ZMod N) * ((n : ℕ) : ZMod N)) =
      ((-((k : ℕ) * (n : ℕ) : ℤ)) : ZMod N) := by
    push_cast
    rfl
  rw [harg, ← Int.cast_neg, ZMod.stdAddChar_coe, dftMatrix_apply]
  congr 2
  push_cast
  ring

/-- Discrete Parseval–Plancherel identity for `dftMatrix N`:
$\sum_{n=0}^{N-1} \|(\mathbf{F}\mathbf{h})_n\|^2 = N \sum_{k=0}^{N-1} \|h_k\|^2$. -/
theorem sum_norm_dftMatrix_mulVec_sq {N : ℕ} [NeZero N] (h : Fin N → ℂ) :
    ∑ n : Fin N, ‖((dftMatrix N).mulVec h) n‖ ^ 2 = (N : ℝ) * ∑ k : Fin N, ‖h k‖ ^ 2 := by
  let Φ : ZMod N → ℂ := fun j ↦ h ((ZMod.finEquiv N).symm j)
  have h1 : ∑ n : Fin N, ‖((dftMatrix N).mulVec h) n‖ ^ 2 =
      ∑ m : ZMod N, ‖ZMod.dft Φ m‖ ^ 2 := by
    refine Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun n ↦ ?_
    rw [dftMatrix_mulVec_eq_zmodDft]
    rfl
  have h2 : ∑ j : ZMod N, ‖Φ j‖ ^ 2 = ∑ k : Fin N, ‖h k‖ ^ 2 := by
    refine Fintype.sum_equiv (ZMod.finEquiv N).symm.toEquiv _ _ fun j ↦ ?_
    rfl
  rw [h1, ZMod.sum_norm_dft_sq_eq Φ, h2]

private lemma dftMatrix_mulVec_single (N : ℕ) (j n : Fin N) :
    ((dftMatrix N).mulVec (Pi.single j (1 : ℂ))) n = dftMatrix N n j := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Unitary-up-to-scale left orthogonality of the unnormalized DFT matrix:
$\mathbf{F}^H \mathbf{F} = N \mathbf{I}_N$. -/
theorem dftMatrix_conjTranspose_mul_self (N : ℕ) [NeZero N] :
    (dftMatrix N)ᴴ * (dftMatrix N) = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  ext j k
  let f : Fin N → ℂ := Pi.single j 1
  let g : Fin N → ℂ := Pi.single k 1
  let Φf : ZMod N → ℂ := fun m ↦ f ((ZMod.finEquiv N).symm m)
  let Φg : ZMod N → ℂ := fun m ↦ g ((ZMod.finEquiv N).symm m)
  have hinner := ZMod.sum_inner_dft_eq Φf Φg
  have hlhs : ∑ m : ZMod N, ⟪ZMod.dft Φf m, ZMod.dft Φg m⟫_ℂ =
      ((dftMatrix N)ᴴ * (dftMatrix N)) j k := by
    have hsum : ∑ m : ZMod N, ⟪ZMod.dft Φf m, ZMod.dft Φg m⟫_ℂ =
        ∑ n : Fin N, ⟪((dftMatrix N).mulVec f) n, ((dftMatrix N).mulVec g) n⟫_ℂ := by
      refine (Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun n ↦ ?_).symm
      rw [dftMatrix_mulVec_eq_zmodDft, dftMatrix_mulVec_eq_zmodDft]
      rfl
    rw [hsum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [dftMatrix_mulVec_single, dftMatrix_mulVec_single, RCLike.inner_apply,
      Matrix.conjTranspose_apply, RCLike.star_def, mul_comm]
  have hrhs : (N : ℂ) * ∑ m : ZMod N, ⟪Φf m, Φg m⟫_ℂ =
      ((N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) j k := by
    have hsum : ∑ m : ZMod N, ⟪Φf m, Φg m⟫_ℂ = ∑ i : Fin N, ⟪f i, g i⟫_ℂ :=
      Fintype.sum_equiv (ZMod.finEquiv N).symm.toEquiv _ _ fun _ ↦ rfl
    rw [hsum]
    have hsingle : ∑ i : Fin N, ⟪f i, g i⟫_ℂ = if j = k then (1 : ℂ) else 0 := by
      rw [Finset.sum_eq_single j]
      · by_cases hjk : j = k
        · subst hjk
          simp [f, g]
        · simp [f, g, hjk]
      · intro i _ hij
        simp [f, hij]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    rw [hsingle, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  exact hlhs.symm.trans (hinner.trans hrhs)

/-- Unitary-up-to-scale right orthogonality of the unnormalized DFT matrix:
$\mathbf{F}\mathbf{F}^H = N \mathbf{I}_N$. -/
theorem dftMatrix_mul_conjTranspose_self (N : ℕ) [NeZero N] :
    (dftMatrix N) * (dftMatrix N)ᴴ = (N : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hT : ((dftMatrix N)ᴴ)ᵀ = (dftMatrix N)ᴴ := by
    simp only [Matrix.conjTranspose, ← Matrix.transpose_map, dftMatrix_transpose]
  have h := congrArg Matrix.transpose (dftMatrix_conjTranspose_mul_self N)
  rw [Matrix.transpose_mul, dftMatrix_transpose, hT, Matrix.transpose_smul,
    Matrix.transpose_one] at h
  exact h

/-- Exact DFT inversion formula on $\mathbb{C}^N$:
$\frac{1}{N} \mathbf{F}^H (\mathbf{F}\mathbf{h}) = \mathbf{h}$. -/
theorem inv_dftMatrix_conjTranspose_mulVec {N : ℕ} [NeZero N] (h : Fin N → ℂ) :
    (N : ℂ)⁻¹ • ((dftMatrix N)ᴴ.mulVec ((dftMatrix N).mulVec h)) = h := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Matrix.mulVec_mulVec, dftMatrix_conjTranspose_mul_self, Matrix.smul_mulVec,
    Matrix.one_mulVec, smul_smul, inv_mul_cancel₀ hN, one_smul]

end DiscreteFourierTransform

/-! ### Achievable Rate and Joint Optimization Problem -/

section AchievableRateAndOptimization

/-- Effective channel power gain $|(\mathbf{F}(\mathbf{d} + \mathbf{R}\boldsymbol{\phi}))_n|^2$
on subcarrier $n \in \{0, \dots, N - 1\}$. -/
noncomputable def subcarrierGain {N M : ℕ} (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ)
    (φ : Fin M → ℂ) (n : Fin N) : ℝ :=
  ‖((dftMatrix N).mulVec (compositeChannel d R φ)) n‖ ^ 2

/-- Definitional formula for `subcarrierGain`. -/
theorem subcarrierGain_def {N M : ℕ} (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ)
    (φ : Fin M → ℂ) :
    subcarrierGain d R φ = fun n : Fin N ↦
      ‖((dftMatrix N).mulVec (compositeChannel d R φ)) n‖ ^ 2 := by
  rfl

/-- Pointwise evaluation of `subcarrierGain`. -/
theorem subcarrierGain_apply {N M : ℕ} (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ)
    (φ : Fin M → ℂ) (n : Fin N) :
    subcarrierGain d R φ n = ‖((dftMatrix N).mulVec (compositeChannel d R φ)) n‖ ^ 2 := by
  rfl

/-- Expanded inner-product form of `subcarrierGain`:
$|(\mathbf{F}(\mathbf{d} + \mathbf{R}\boldsymbol{\phi}))_n|^2 =
|\mathbf{f}_n^H \mathbf{d} + \mathbf{f}_n^H \mathbf{R}\boldsymbol{\phi}|^2$. -/
theorem subcarrierGain_eq_norm_add {N M : ℕ} (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ)
    (φ : Fin M → ℂ) (n : Fin N) :
    subcarrierGain d R φ n =
      ‖star (dftVector N n) ⬝ᵥ d + star (dftVector N n) ⬝ᵥ R.mulVec φ‖ ^ 2 := by
  rw [subcarrierGain_apply, ← star_dftVector_dotProduct, compositeChannel_def, dotProduct_add]

/-- Nonnegativity of effective subcarrier channel gain. -/
theorem subcarrierGain_nonneg {N M : ℕ} (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ)
    (φ : Fin M → ℂ) (n : Fin N) :
    0 ≤ subcarrierGain d R φ n :=
  sq_nonneg _

/-- Total subcarrier channel gain across all $N$ subcarriers equals $N$ times the time-domain
composite channel energy:
$\sum_{n=0}^{N-1} |(\mathbf{F}\mathbf{h})_n|^2 = N \sum_{k=0}^{N-1} |h_k|^2$. -/
theorem sum_subcarrierGain_eq {N M : ℕ} [NeZero N] (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) :
    ∑ n : Fin N, subcarrierGain d R φ n =
      (N : ℝ) * ∑ k : Fin N, ‖compositeChannel d R φ k‖ ^ 2 :=
  sum_norm_dftMatrix_mulVec_sq (compositeChannel d R φ)

/-- Achievable spectral efficiency (in bits/s/Hz) of the RIS-enhanced OFDM system with $N$
subcarriers, cyclic prefix length $N_{\mathrm{CP}}$, receiver noise variance $\sigma_w^2$,
direct channel $\mathbf{d}$, cascaded reflected channel matrix $\mathbf{R}$, subcarrier power
allocation $\mathbf{p}$, and RIS reflection vector $\boldsymbol{\phi}$:
$R(\mathbf{p}, \boldsymbol{\phi}) = \frac{1}{N + N_{\mathrm{CP}}} \sum_{n=0}^{N-1}
\log_2\!\left(1 + \frac{|(\mathbf{F}(\mathbf{d} + \mathbf{R}\boldsymbol{\phi}))_n|^2 p_n}
{\sigma_w^2}\right)$. -/
noncomputable def achievableRate {M : ℕ} (N N_CP : ℕ) (σwSq : ℝ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (p : Fin N → ℝ) (φ : Fin M → ℂ) : ℝ :=
  ((N + N_CP : ℕ) : ℝ)⁻¹ *
    ∑ n : Fin N, Real.logb 2 (1 + subcarrierGain d R φ n * p n / σwSq)

/-- Definitional formula for `achievableRate`. -/
theorem achievableRate_def {M : ℕ} (N N_CP : ℕ) (σwSq : ℝ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) :
    achievableRate N N_CP σwSq d R = fun (p : Fin N → ℝ) (φ : Fin M → ℂ) ↦
      ((N + N_CP : ℕ) : ℝ)⁻¹ *
        ∑ n : Fin N, Real.logb 2 (1 + subcarrierGain d R φ n * p n / σwSq) := by
  rfl

/-- Pointwise evaluation of `achievableRate`. -/
@[simp, grind =]
theorem achievableRate_apply {M : ℕ} (N N_CP : ℕ) (σwSq : ℝ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (p : Fin N → ℝ) (φ : Fin M → ℂ) :
    achievableRate N N_CP σwSq d R p φ =
      ((N + N_CP : ℕ) : ℝ)⁻¹ *
        ∑ n : Fin N, Real.logb 2 (1 + subcarrierGain d R φ n * p n / σwSq) := by
  rfl

/-- Zero transmit power yields zero achievable rate. -/
theorem achievableRate_zero_power {M : ℕ} (N N_CP : ℕ) (σwSq : ℝ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (φ : Fin M → ℂ) :
    achievableRate N N_CP σwSq d R 0 φ = 0 := by
  simp [achievableRate]

/-- Nonnegativity of `achievableRate` for nonnegative subcarrier power allocations `p` and
nonnegative noise power `σwSq`. -/
theorem achievableRate_nonneg {M N : ℕ} (N_CP : ℕ) {σwSq : ℝ} (hσ : 0 ≤ σwSq)
    (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) {p : Fin N → ℝ}
    (hp : ∀ n : Fin N, 0 ≤ p n) (φ : Fin M → ℂ) :
    0 ≤ achievableRate N N_CP σwSq d R p φ := by
  rw [achievableRate_apply]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun n _ ↦ ?_)
  refine Real.logb_nonneg (by norm_num) ?_
  exact le_add_of_nonneg_right
    (div_nonneg (mul_nonneg (subcarrierGain_nonneg d R φ n) (hp n)) hσ)

/-- Monotonicity of `achievableRate` with respect to pointwise increases in nonnegative
subcarrier power allocations when $\sigma_w^2 > 0$. -/
theorem achievableRate_mono_power {M N : ℕ} (N_CP : ℕ) {σwSq : ℝ} (hσ : 0 < σwSq)
    (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) {p₁ p₂ : Fin N → ℝ}
    (hp₁ : ∀ n : Fin N, 0 ≤ p₁ n) (hp₁₂ : ∀ n : Fin N, p₁ n ≤ p₂ n) (φ : Fin M → ℂ) :
    achievableRate N N_CP σwSq d R p₁ φ ≤ achievableRate N N_CP σwSq d R p₂ φ := by
  rw [achievableRate_apply, achievableRate_apply]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine Real.logb_le_logb_of_le (by norm_num) ?_ ?_
  · exact add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (mul_nonneg (subcarrierGain_nonneg d R φ n) (hp₁ n)) hσ.le)
  · exact add_le_add_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hp₁₂ n) (subcarrierGain_nonneg d R φ n)) hσ.le) 1

/-- Feasibility predicate for the transmit power allocation $\mathbf{p} \in \mathbb{R}^N$ under
total downlink power budget $P_{\mathrm{DL}}$: $p_n \ge 0$ for all $n$ and
$\sum_{n=0}^{N-1} p_n \le P_{\mathrm{DL}}$. -/
def IsFeasiblePower {N : ℕ} (P_DL : ℝ) (p : Fin N → ℝ) : Prop :=
  (∀ n : Fin N, 0 ≤ p n) ∧ ∑ n : Fin N, p n ≤ P_DL

/-- Definitional characterization of `IsFeasiblePower`. -/
theorem isFeasiblePower_def {N : ℕ} (P_DL : ℝ) (p : Fin N → ℝ) :
    IsFeasiblePower P_DL p ↔ (∀ n : Fin N, 0 ≤ p n) ∧ ∑ n : Fin N, p n ≤ P_DL := by
  rfl

/-- Characterization of `IsFeasiblePower`. -/
@[simp, grind =]
theorem isFeasiblePower_iff {N : ℕ} (P_DL : ℝ) (p : Fin N → ℝ) :
    IsFeasiblePower P_DL p ↔ (∀ n : Fin N, 0 ≤ p n) ∧ ∑ n : Fin N, p n ≤ P_DL := by
  rfl

/-- Joint feasibility predicate for the pair $(\mathbf{p}, \boldsymbol{\phi}) \in
\mathbb{R}^N \times \mathbb{C}^M$ requiring `IsFeasiblePower P_DL p` and `IsUnitModulus φ`. -/
def IsJointFeasible {N M : ℕ} (P_DL : ℝ) (x : (Fin N → ℝ) × (Fin M → ℂ)) : Prop :=
  IsFeasiblePower P_DL x.1 ∧ IsUnitModulus x.2

/-- Definitional characterization of `IsJointFeasible`. -/
theorem isJointFeasible_def {N M : ℕ} (P_DL : ℝ) (x : (Fin N → ℝ) × (Fin M → ℂ)) :
    IsJointFeasible P_DL x ↔ IsFeasiblePower P_DL x.1 ∧ IsUnitModulus x.2 := by
  rfl

/-- Characterization of `IsJointFeasible`. -/
@[simp, grind =]
theorem isJointFeasible_iff {N M : ℕ} (P_DL : ℝ) (x : (Fin N → ℝ) × (Fin M → ℂ)) :
    IsJointFeasible P_DL x ↔ IsFeasiblePower P_DL x.1 ∧ IsUnitModulus x.2 := by
  rfl

/-- Sum-rate objective function
$\sum_{n=0}^{N-1} \log_2\!\left(1 + \frac{|(\mathbf{F}(\mathbf{d} +
\mathbf{R}\boldsymbol{\phi}))_n|^2 p_n}{\sigma_w^2}\right)$
for the joint transmit power allocation and RIS reflection optimization problem. -/
noncomputable def jointRateObjective {N M : ℕ} (σwSq : ℝ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (x : (Fin N → ℝ) × (Fin M → ℂ)) : ℝ :=
  ∑ n : Fin N, Real.logb 2 (1 + subcarrierGain d R x.2 n * x.1 n / σwSq)

/-- Definitional formula for `jointRateObjective`. -/
theorem jointRateObjective_def {N M : ℕ} (σwSq : ℝ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) :
    jointRateObjective σwSq d R = fun x : (Fin N → ℝ) × (Fin M → ℂ) ↦
      ∑ n : Fin N, Real.logb 2 (1 + subcarrierGain d R x.2 n * x.1 n / σwSq) := by
  rfl

/-- Pointwise evaluation of `jointRateObjective`. -/
@[simp, grind =]
theorem jointRateObjective_apply {N M : ℕ} (σwSq : ℝ) (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (x : (Fin N → ℝ) × (Fin M → ℂ)) :
    jointRateObjective σwSq d R x =
      ∑ n : Fin N, Real.logb 2 (1 + subcarrierGain d R x.2 n * x.1 n / σwSq) := by
  rfl

/-- Relation between `achievableRate` and `jointRateObjective`:
$R(\mathbf{p}, \boldsymbol{\phi}) = \frac{1}{N + N_{\mathrm{CP}}}
J(\mathbf{p}, \boldsymbol{\phi})$. -/
theorem achievableRate_eq_mul_jointRateObjective {M : ℕ} (N N_CP : ℕ) (σwSq : ℝ)
    (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) (p : Fin N → ℝ) (φ : Fin M → ℂ) :
    achievableRate N N_CP σwSq d R p φ =
      ((N + N_CP : ℕ) : ℝ)⁻¹ * jointRateObjective σwSq d R (p, φ) := by
  rfl

private lemma continuousOn_sum_univ {α : Type*} [TopologicalSpace α] {N : ℕ}
    {f : Fin N → α → ℝ} {S : Set α} (hf : ∀ n : Fin N, ContinuousOn (f n) S) :
    ContinuousOn (fun x ↦ ∑ n : Fin N, f n x) S := by
  have h : ∀ s : Finset (Fin N), ContinuousOn (fun x ↦ ∑ n ∈ s, f n x) S := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | @insert a s has ih =>
      simp_rw [Finset.sum_insert has]
      exact (hf a).add ih
  exact h Finset.univ

/-- Compactness of the joint feasible region
$\{(\mathbf{p}, \boldsymbol{\phi}) : \mathrm{IsFeasiblePower}(P_{\mathrm{DL}}, \mathbf{p}) \wedge
\mathrm{IsUnitModulus}(\boldsymbol{\phi})\}$ for any real power budget $P_{\mathrm{DL}}$. -/
theorem isCompact_jointFeasible (N M : ℕ) (P_DL : ℝ) :
    IsCompact {x : (Fin N → ℝ) × (Fin M → ℂ) | IsJointFeasible P_DL x} := by
  have hset : {x : (Fin N → ℝ) × (Fin M → ℂ) | IsJointFeasible P_DL x} =
      {p : Fin N → ℝ | IsFeasiblePower P_DL p} ×ˢ
        {φ : Fin M → ℂ | IsUnitModulus φ} := by
    ext x
    rfl
  rw [hset]
  refine IsCompact.prod ?_ ?_
  · have hbox : IsCompact (Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (0 : ℝ) P_DL) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hclosed : IsClosed {p : Fin N → ℝ | IsFeasiblePower P_DL p} := by
      have heq : {p : Fin N → ℝ | IsFeasiblePower P_DL p} =
          (⋂ n : Fin N, (fun p : Fin N → ℝ ↦ p n) ⁻¹' Set.Ici 0) ∩
            ((fun p : Fin N → ℝ ↦ ∑ n : Fin N, p n) ⁻¹' Set.Iic P_DL) := by
        ext p
        simp [IsFeasiblePower]
      rw [heq]
      refine IsClosed.inter
        (isClosed_iInter fun n ↦ isClosed_Ici.preimage (continuous_apply n)) ?_
      exact isClosed_Iic.preimage (by fun_prop)
    refine hbox.of_isClosed_subset hclosed fun p hp n _ ↦ ?_
    exact ⟨hp.1 n, (Finset.single_le_sum (fun k _ ↦ hp.1 k) (Finset.mem_univ n)).trans hp.2⟩
  · have hsphere : {φ : Fin M → ℂ | IsUnitModulus φ} =
        Set.pi Set.univ fun _ : Fin M ↦ Metric.sphere (0 : ℂ) 1 := by
      ext φ
      simp [IsUnitModulus]
    rw [hsphere]
    exact isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : ℂ) 1

private lemma continuous_subcarrierGain {N M : ℕ} (d : Fin N → ℂ)
    (R : Matrix (Fin N) (Fin M) ℂ) (n : Fin N) :
    Continuous (fun φ : Fin M → ℂ ↦ subcarrierGain d R φ n) := by
  have heq : (fun φ : Fin M → ℂ ↦ subcarrierGain d R φ n) =
      fun φ : Fin M → ℂ ↦
        ‖∑ k : Fin N, dftMatrix N n k * (d k + ∑ m : Fin M, R k m * φ m)‖ ^ 2 := by
    ext φ
    simp [subcarrierGain_apply, compositeChannel, Matrix.mulVec, dotProduct, dftMatrix_apply]
  rw [heq]
  fun_prop

/-- Nonemptiness of the joint feasible region whenever the downlink power budget satisfies
$P_{\mathrm{DL}} \ge 0$. -/
theorem jointFeasible_nonempty (N M : ℕ) {P_DL : ℝ} (hP : 0 ≤ P_DL) :
    {x : (Fin N → ℝ) × (Fin M → ℂ) | IsJointFeasible P_DL x}.Nonempty := by
  refine ⟨(fun _ ↦ 0, fun _ ↦ 1), ⟨fun _ ↦ le_rfl, ?_⟩, fun _ ↦ norm_one⟩
  simp [hP]

/-- Existence of a global maximizer for the joint sum-rate objective over the compact nonempty
feasible set whenever $P_{\mathrm{DL}} \ge 0$ and $\sigma_w^2 > 0$. -/
theorem exists_isMaxOn_jointRateObjective {N M : ℕ} {P_DL σwSq : ℝ}
    (hP : 0 ≤ P_DL) (hσ : 0 < σwSq) (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) :
    ∃ x ∈ {x : (Fin N → ℝ) × (Fin M → ℂ) | IsJointFeasible P_DL x},
      IsMaxOn (jointRateObjective σwSq d R)
        {x : (Fin N → ℝ) × (Fin M → ℂ) | IsJointFeasible P_DL x} x := by
  let S : Set ((Fin N → ℝ) × (Fin M → ℂ)) := {x | IsJointFeasible P_DL x}
  have hcomp : IsCompact S := isCompact_jointFeasible N M P_DL
  have hne : S.Nonempty := jointFeasible_nonempty N M hP
  have hcont : ContinuousOn (jointRateObjective σwSq d R) S := by
    refine continuousOn_sum_univ fun n ↦ ?_
    have harg : Continuous (fun x : (Fin N → ℝ) × (Fin M → ℂ) ↦
        1 + subcarrierGain d R x.2 n * x.1 n / σwSq) := by
      refine continuous_const.add (Continuous.div_const ?_ σwSq)
      exact ((continuous_subcarrierGain d R n).comp continuous_snd).mul
        ((continuous_apply n).comp continuous_fst)
    have hnz : ∀ x ∈ S, 1 + subcarrierGain d R x.2 n * x.1 n / σwSq ≠ 0 := by
      intro x hx
      have hpos : 0 < 1 + subcarrierGain d R x.2 n * x.1 n / σwSq := by
        refine lt_add_of_lt_of_nonneg zero_lt_one ?_
        exact div_nonneg (mul_nonneg (subcarrierGain_nonneg d R x.2 n) (hx.1.1 n)) hσ.le
      exact hpos.ne'
    exact (harg.continuousOn.log hnz).div_const (Real.log 2)
  exact hcomp.exists_isMaxOn hne hcont

/-- Existence of a global maximizer for the achievable spectral efficiency over the joint feasible
set whenever $N + N_{\mathrm{CP}} > 0$, $P_{\mathrm{DL}} \ge 0$, and $\sigma_w^2 > 0$. -/
theorem exists_isMaxOn_achievableRate {M : ℕ} (N N_CP : ℕ) (hN : 0 < N + N_CP)
    {P_DL σwSq : ℝ} (hP : 0 ≤ P_DL) (hσ : 0 < σwSq)
    (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) :
    ∃ x ∈ {x : (Fin N → ℝ) × (Fin M → ℂ) | IsJointFeasible P_DL x},
      IsMaxOn (fun x ↦ achievableRate N N_CP σwSq d R x.1 x.2)
        {x : (Fin N → ℝ) × (Fin M → ℂ) | IsJointFeasible P_DL x} x := by
  obtain ⟨xOpt, hxOpt, hmax⟩ := exists_isMaxOn_jointRateObjective hP hσ d R
  have hinv : 0 ≤ ((N + N_CP : ℕ) : ℝ)⁻¹ :=
    (inv_pos.mpr (Nat.cast_pos.mpr hN)).le
  refine ⟨xOpt, hxOpt, fun x hx ↦ ?_⟩
  change achievableRate N N_CP σwSq d R x.1 x.2 ≤
    achievableRate N N_CP σwSq d R xOpt.1 xOpt.2
  have hxeta : (x.1, x.2) = x := Prod.mk.eta
  have hxOpteta : (xOpt.1, xOpt.2) = xOpt := Prod.mk.eta
  rw [achievableRate_eq_mul_jointRateObjective, achievableRate_eq_mul_jointRateObjective,
    hxeta, hxOpteta]
  exact mul_le_mul_of_nonneg_left (hmax hx) hinv

/-- Unpacked existence of an optimal transmit power allocation $\mathbf{p}^\star$ and
unit-modulus RIS reflection vector $\boldsymbol{\phi}^\star$ maximizing the achievable rate
whenever $N + N_{\mathrm{CP}} > 0$, $P_{\mathrm{DL}} \ge 0$, and $\sigma_w^2 > 0$. -/
theorem exists_optimal_power_and_reflection {M : ℕ} (N N_CP : ℕ) (hN : 0 < N + N_CP)
    {P_DL σwSq : ℝ} (hP : 0 ≤ P_DL) (hσ : 0 < σwSq)
    (d : Fin N → ℂ) (R : Matrix (Fin N) (Fin M) ℂ) :
    ∃ pOpt : Fin N → ℝ, ∃ φOpt : Fin M → ℂ,
      IsFeasiblePower P_DL pOpt ∧ IsUnitModulus φOpt ∧
      ∀ (p : Fin N → ℝ) (φ : Fin M → ℂ),
        IsFeasiblePower P_DL p → IsUnitModulus φ →
        achievableRate N N_CP σwSq d R p φ ≤ achievableRate N N_CP σwSq d R pOpt φOpt := by
  obtain ⟨xOpt, hxOpt, hmax⟩ := exists_isMaxOn_achievableRate N N_CP hN hP hσ d R
  exact ⟨xOpt.1, xOpt.2, hxOpt.1, hxOpt.2, fun p φ hp hφ ↦ @hmax (p, φ) ⟨hp, hφ⟩⟩

/-- Concrete 2-subcarrier, 1-RIS-element frequency-selective channel benchmark verifying that a
$1$-tap direct channel $\tilde{\mathbf{d}} = [1]^T$, $1$-tap AP–RIS channel
$\mathbf{u}_0 = [1]^T$, $2$-tap RIS–UE channel $\mathbf{v}_0 = [1, 1]^T$, and unit-modulus
reflection $\phi_0 = 1$ produce composite channel $[2, 1]^T$ and subcarrier gains $9$ and $1$. -/
theorem benchmark_twoSubcarrier_subcarrierGain :
    let hLd : 1 ≤ 2 := by omega
    let hLr : 1 + 2 - 1 ≤ 2 := by omega
    let d := directChannel hLd (fun _ : Fin 1 ↦ (1 : ℂ))
    let R := cascadedChannelMatrix hLr
      (fun (_ : Fin 1) (_ : Fin 1) ↦ (1 : ℂ))
      (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℂ))
    let φ := circleToPhase (fun _ : Fin 1 ↦ (1 : Circle))
    subcarrierGain d R φ 0 = 9 ∧ subcarrierGain d R φ 1 = 1 := by
  intro hLd hLr d R φ
  have hcomp0 : compositeChannel d R φ 0 = 2 := by
    simp [d, R, φ, Matrix.mulVec, dotProduct]
    norm_num
  have hcomp1 : compositeChannel d R φ 1 = 1 := by
    simp [d, R, φ, Matrix.mulVec, dotProduct]
  have hdft0 : ((dftMatrix 2).mulVec (compositeChannel d R φ)) 0 = 3 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcomp0, hcomp1]
    simp [dftMatrix_apply]
    norm_num
  have hdft1 : ((dftMatrix 2).mulVec (compositeChannel d R φ)) 1 = 1 := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hcomp0, hcomp1]
    simp only [dftMatrix_apply, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div,
      Complex.exp_zero, one_mul, Fin.val_one, Nat.cast_one, mul_one, Nat.cast_ofNat]
    have hexp : (-2 * (Real.pi : ℂ) * Complex.I * (1 / 2)) = -(Real.pi * Complex.I) := by ring
    rw [hexp, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  constructor
  · rw [subcarrierGain_apply, hdft0]
    norm_num
  · rw [subcarrierGain_apply, hdft1]
    norm_num

end AchievableRateAndOptimization

end Papers.arxiv_2110_12799
