module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Yuanyuan Wang, Cunhua Pan,
   Kangda Zhi, Hong Ren, Kezhi Wang, "Reconfigurable Intelligent Surface aided Massive MIMO
   Systems with Low-Resolution DACs", arXiv:2103.08871 (v2), https://arxiv.org/abs/2103.08871.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.ArrayChannel.Defs
public import PaperLib.InformationTheory.Coding.SicOrder.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# Channel Geometry, RIS Reflection, and Cascaded Channel Model

This module formalizes the antenna steering vectors, diagonal RIS reflection matrix,
LoS and Rician fading channels, and cascaded BS-RIS-user channels from Section II
(Eqs. (1)–(4) and Eq. (8)) of Dai, Wang, Pan, Zhi, Ren, and Wang (`arXiv:2103.08871v2`).

## Main declarations

* `Papers.arxiv_2103_08871.ulaSteeringVec` — ULA steering vector
  (`InformationTheory.steeringVector`).
* `Papers.arxiv_2103_08871.risPhaseMatrix`,
  `Papers.arxiv_2103_08871.risReflectionMatrix` — diagonal RIS phase-shift and reflection
  matrices (`InformationTheory.phaseShiftDiag`).
* `Papers.arxiv_2103_08871.losChannelG`, `Papers.arxiv_2103_08871.losUserVec`,
  `Papers.arxiv_2103_08871.losChannelH` — LoS channel matrices.
* `Papers.arxiv_2103_08871.ricianChannelG`, `Papers.arxiv_2103_08871.ricianUserVecH`,
  `Papers.arxiv_2103_08871.ricianChannelH` — Rician fading channels
  (`InformationTheory.ricianChannel`).
* `Papers.arxiv_2103_08871.cascadedChannelFH`, `Papers.arxiv_2103_08871.cascadedChannelF`,
  `Papers.arxiv_2103_08871.cascadedUserRowH`,
  `Papers.arxiv_2103_08871.cascadedUserVecF` — cascaded channel
  $\mathbf{F}^H = \mathbf{H}^H \mathbf{\Phi} \mathbf{G}$ and $\mathbf{F} = (\mathbf{F}^H)^H$,
  with bridges to `InformationTheory.singleReflectChannel`.
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08871

open PaperLib
open scoped Matrix

/-! ### ULA Array Steering Vector -/

/-- The uniform linear array (ULA) steering vector of an `X`-element array with element
spacing-to-wavelength ratio `spacingRatio` and angle `ϑ`, expressed via
`InformationTheory.steeringVector`. -/
@[expose]
def ulaSteeringVec (X : ℕ) (spacingRatio ϑ : ℝ) : Fin X → ℂ :=
  InformationTheory.steeringVector (-(2 * spacingRatio * Real.sin ϑ)) X

/-- Entry evaluation of `ulaSteeringVec`. -/
@[simp]
theorem ulaSteeringVec_apply (X : ℕ) (spacingRatio ϑ : ℝ) (x : Fin X) :
    ulaSteeringVec X spacingRatio ϑ x =
      Complex.exp (2 * Real.pi * spacingRatio * (x : ℕ) * Real.sin ϑ * Complex.I) := by
  rw [ulaSteeringVec, InformationTheory.steeringVector_apply]
  congr 1
  push_cast
  ring

/-- The zeroth entry of a nonempty ULA steering vector equals `1`. -/
theorem ulaSteeringVec_zero {X : ℕ} [NeZero X] (spacingRatio ϑ : ℝ) :
    ulaSteeringVec X spacingRatio ϑ 0 = 1 :=
  InformationTheory.steeringVector_apply_zero _ X

/-- Every entry of `ulaSteeringVec` has unit modulus. -/
theorem norm_ulaSteeringVec_apply (X : ℕ) (spacingRatio ϑ : ℝ) (x : Fin X) :
    ‖ulaSteeringVec X spacingRatio ϑ x‖ = 1 :=
  InformationTheory.norm_steeringVector _ X x

/-- Each entry of `ulaSteeringVec` multiplied by its complex conjugate equals `1`. -/
theorem mul_star_ulaSteeringVec_apply (X : ℕ) (spacingRatio ϑ : ℝ) (x : Fin X) :
    ulaSteeringVec X spacingRatio ϑ x * star (ulaSteeringVec X spacingRatio ϑ x) = 1 :=
  InformationTheory.steeringVector_mul_star _ X x

/-- The complex conjugate of each entry of `ulaSteeringVec` multiplied by the entry equals `1`. -/
theorem star_mul_ulaSteeringVec_apply (X : ℕ) (spacingRatio ϑ : ℝ) (x : Fin X) :
    star (ulaSteeringVec X spacingRatio ϑ x) * ulaSteeringVec X spacingRatio ϑ x = 1 :=
  InformationTheory.star_mul_steeringVector _ X x

/-- The Hermitian inner product of an `X`-element ULA steering vector with itself equals `X`. -/
@[simp]
theorem star_dotProduct_ulaSteeringVec (X : ℕ) (spacingRatio ϑ : ℝ) :
    star (ulaSteeringVec X spacingRatio ϑ) ⬝ᵥ ulaSteeringVec X spacingRatio ϑ = (X : ℂ) := by
  simp only [dotProduct, Pi.star_apply, star_mul_ulaSteeringVec_apply,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-! ### RIS Reflection Matrix -/

/-- The diagonal RIS phase-shift matrix with unit reflection amplitudes and phase shifts `θ`,
expressed via `InformationTheory.phaseShiftDiag`. -/
@[expose]
def risPhaseMatrix {N : ℕ} (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  InformationTheory.phaseShiftDiag θ

/-- The diagonal RIS reflection coefficient matrix with amplitude efficiencies `ζ` and
phase shifts `θ`. -/
@[expose]
def risReflectionMatrix {N : ℕ} (ζ θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (fun n ↦ (ζ n : ℂ)) * InformationTheory.phaseShiftDiag θ

/-- Entry formula for `risReflectionMatrix`. -/
@[simp]
theorem risReflectionMatrix_apply {N : ℕ} (ζ θ : Fin N → ℝ) (i j : Fin N) :
    risReflectionMatrix ζ θ i j =
      if i = j then (ζ i : ℂ) * Complex.exp (θ i * Complex.I) else 0 := by
  rw [risReflectionMatrix, InformationTheory.phaseShiftDiag_def, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply]
  split_ifs
  · rw [mul_comm Complex.I]
  · rfl

/-- Entry formula for `risPhaseMatrix`. -/
@[simp]
theorem risPhaseMatrix_apply {N : ℕ} (θ : Fin N → ℝ) (i j : Fin N) :
    risPhaseMatrix θ i j = if i = j then Complex.exp (θ i * Complex.I) else 0 := by
  rw [risPhaseMatrix, InformationTheory.phaseShiftDiag_apply]
  split_ifs
  · rw [mul_comm Complex.I]
  · rfl

/-- Setting all reflection amplitudes to `1` specializes `risReflectionMatrix` to
`risPhaseMatrix`. -/
@[simp]
theorem risReflectionMatrix_ones {N : ℕ} (θ : Fin N → ℝ) :
    risReflectionMatrix (fun _ ↦ 1) θ = risPhaseMatrix θ := by
  simp [risReflectionMatrix, risPhaseMatrix]

/-- `risPhaseMatrix θ` is unimodular diagonal. -/
theorem isUnimodularDiag_risPhaseMatrix {N : ℕ} (θ : Fin N → ℝ) :
    InformationTheory.IsUnimodularDiag (risPhaseMatrix θ) :=
  InformationTheory.isUnimodularDiag_phaseShiftDiag θ

/-- Every diagonal entry of `risPhaseMatrix` has unit modulus. -/
theorem norm_risPhaseMatrix_diag {N : ℕ} (θ : Fin N → ℝ) (n : Fin N) :
    ‖risPhaseMatrix θ n n‖ = 1 :=
  (isUnimodularDiag_risPhaseMatrix θ).norm_diag n

/-- Conjugate transposition negates the RIS phase shifts. -/
theorem conjTranspose_risPhaseMatrix {N : ℕ} (θ : Fin N → ℝ) :
    (risPhaseMatrix θ)ᴴ = risPhaseMatrix (fun n ↦ -θ n) :=
  InformationTheory.phaseShiftDiag_conjTranspose θ

/-- `risPhaseMatrix θ` satisfies `(risPhaseMatrix θ)ᴴ * risPhaseMatrix θ = 1`. -/
@[simp]
theorem conjTranspose_risPhaseMatrix_mul_self {N : ℕ} (θ : Fin N → ℝ) :
    (risPhaseMatrix θ)ᴴ * risPhaseMatrix θ = 1 :=
  (isUnimodularDiag_risPhaseMatrix θ).conjTranspose_mul

/-- `risPhaseMatrix θ` satisfies `risPhaseMatrix θ * (risPhaseMatrix θ)ᴴ = 1`. -/
@[simp]
theorem risPhaseMatrix_mul_conjTranspose_self {N : ℕ} (θ : Fin N → ℝ) :
    risPhaseMatrix θ * (risPhaseMatrix θ)ᴴ = 1 :=
  (isUnimodularDiag_risPhaseMatrix θ).mul_conjTranspose

/-! ### LoS, Rician Fading, and Cascaded Channels -/

/-- The deterministic line-of-sight (LoS) BS-to-RIS channel matrix `a_N(φ_r) a_M(φ_t)ᴴ`. -/
@[expose]
def losChannelG (M N : ℕ) (spacingRatio φ_r φ_t : ℝ) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.vecMulVec (ulaSteeringVec N spacingRatio φ_r)
    (star (ulaSteeringVec M spacingRatio φ_t))

/-- Entry evaluation of `losChannelG`. -/
@[simp]
theorem losChannelG_apply (M N : ℕ) (spacingRatio φ_r φ_t : ℝ) (n : Fin N) (m : Fin M) :
    losChannelG M N spacingRatio φ_r φ_t n m =
      ulaSteeringVec N spacingRatio φ_r n * star (ulaSteeringVec M spacingRatio φ_t m) :=
  rfl

/-- Explicit exponential entry formula for `losChannelG`. -/
theorem losChannelG_apply_exp (M N : ℕ) (spacingRatio φ_r φ_t : ℝ) (n : Fin N) (m : Fin M) :
    losChannelG M N spacingRatio φ_r φ_t n m =
      Complex.exp (2 * Real.pi * spacingRatio *
        ((n : ℕ) * Real.sin φ_r - (m : ℕ) * Real.sin φ_t) * Complex.I) := by
  rw [losChannelG_apply, ulaSteeringVec_apply, ulaSteeringVec_apply,
    Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_natCast,
    Complex.conj_I, mul_neg]
  push_cast
  ring

/-- The deterministic LoS RIS-to-user channel vector `a_N(φ_k)`. -/
@[expose]
def losUserVec (N : ℕ) (spacingRatio φ_k : ℝ) : Fin N → ℂ :=
  ulaSteeringVec N spacingRatio φ_k

/-- Entry evaluation of `losUserVec`. -/
@[simp]
theorem losUserVec_apply (N : ℕ) (spacingRatio φ_k : ℝ) (n : Fin N) :
    losUserVec N spacingRatio φ_k n = ulaSteeringVec N spacingRatio φ_k n :=
  rfl

/-- The deterministic LoS RIS-to-users channel matrix with `k`-th column
`losUserVec N spacingRatio (φ_u k)`. -/
@[expose]
def losChannelH (N K : ℕ) (spacingRatio : ℝ) (φ_u : Fin K → ℝ) : Matrix (Fin N) (Fin K) ℂ :=
  Matrix.of fun n k ↦ losUserVec N spacingRatio (φ_u k) n

/-- Entry evaluation of `losChannelH`. -/
@[simp]
theorem losChannelH_apply (N K : ℕ) (spacingRatio : ℝ) (φ_u : Fin K → ℝ)
    (n : Fin N) (k : Fin K) :
    losChannelH N K spacingRatio φ_u n k = losUserVec N spacingRatio (φ_u k) n :=
  rfl

/-- The BS-to-RIS Rician fading channel matrix with path loss `ε` and Rician factor `K_G`,
expressed via `InformationTheory.ricianChannel`. -/
@[expose]
def ricianChannelG {M N : ℕ} (ε K_G : ℝ) (Gbar Gtilde : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin N) (Fin M) ℂ :=
  (Real.sqrt ε : ℂ) • InformationTheory.ricianChannel K_G Gbar Gtilde

/-- Entry evaluation of `ricianChannelG`. -/
@[simp]
theorem ricianChannelG_apply {M N : ℕ} (ε K_G : ℝ)
    (Gbar Gtilde : Matrix (Fin N) (Fin M) ℂ) (n : Fin N) (m : Fin M) :
    ricianChannelG ε K_G Gbar Gtilde n m =
      (Real.sqrt ε : ℂ) *
        ((Real.sqrt (K_G / (K_G + 1)) : ℂ) * Gbar n m +
          (Real.sqrt (1 / (K_G + 1)) : ℂ) * Gtilde n m) := by
  rw [ricianChannelG, InformationTheory.ricianChannel_def, add_comm 1 K_G]
  rfl

/-- The RIS-to-user Rician fading channel vector for a single user with path loss `β_k` and
Rician factor `K_k`. -/
@[expose]
def ricianUserVecH {N : ℕ} (β_k K_k : ℝ) (hbar_k htilde_k : Fin N → ℂ) : Fin N → ℂ :=
  (Real.sqrt β_k : ℂ) •
    ((Real.sqrt (K_k / (K_k + 1)) : ℂ) • hbar_k + (Real.sqrt (1 / (K_k + 1)) : ℂ) • htilde_k)

/-- Entry evaluation of `ricianUserVecH`. -/
@[simp]
theorem ricianUserVecH_apply {N : ℕ} (β_k K_k : ℝ)
    (hbar_k htilde_k : Fin N → ℂ) (n : Fin N) :
    ricianUserVecH β_k K_k hbar_k htilde_k n =
      (Real.sqrt β_k : ℂ) *
        ((Real.sqrt (K_k / (K_k + 1)) : ℂ) * hbar_k n +
          (Real.sqrt (1 / (K_k + 1)) : ℂ) * htilde_k n) :=
  rfl

/-- Conjugate transpose of the single-user RIS-to-user Rician channel vector. -/
theorem star_ricianUserVecH {N : ℕ} (β_k K_k : ℝ) (hbar_k htilde_k : Fin N → ℂ) :
    star (ricianUserVecH β_k K_k hbar_k htilde_k) =
      (Real.sqrt β_k : ℂ) •
        ((Real.sqrt (K_k / (K_k + 1)) : ℂ) • star hbar_k +
          (Real.sqrt (1 / (K_k + 1)) : ℂ) • star htilde_k) := by
  ext n
  simp [ricianUserVecH_apply]

/-- The RIS-to-users Rician fading channel matrix `H = [h_1, ..., h_K]`. -/
@[expose]
def ricianChannelH {N K : ℕ} (β K_u : Fin K → ℝ)
    (Hbar Htilde : Matrix (Fin N) (Fin K) ℂ) : Matrix (Fin N) (Fin K) ℂ :=
  Matrix.of fun n k ↦
    ricianUserVecH (β k) (K_u k) (fun r ↦ Hbar r k) (fun r ↦ Htilde r k) n

/-- Entry evaluation of `ricianChannelH`. -/
@[simp]
theorem ricianChannelH_apply {N K : ℕ} (β K_u : Fin K → ℝ)
    (Hbar Htilde : Matrix (Fin N) (Fin K) ℂ) (n : Fin N) (k : Fin K) :
    ricianChannelH β K_u Hbar Htilde n k =
      ricianUserVecH (β k) (K_u k) (fun r ↦ Hbar r k) (fun r ↦ Htilde r k) n :=
  rfl

/-- The `k`-th column of `ricianChannelH` equals `ricianUserVecH` for user `k`. -/
theorem ricianChannelH_col {N K : ℕ} (β K_u : Fin K → ℝ)
    (Hbar Htilde : Matrix (Fin N) (Fin K) ℂ) (k : Fin K) :
    (fun n ↦ ricianChannelH β K_u Hbar Htilde n k) =
      ricianUserVecH (β k) (K_u k) (fun r ↦ Hbar r k) (fun r ↦ Htilde r k) :=
  rfl

/-- The conjugate-transpose cascaded BS-RIS-user channel matrix `Fᴴ = Hᴴ * Φ * G`. -/
@[expose]
def cascadedChannelFH {M N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin K) (Fin M) ℂ :=
  Hᴴ * Φ * G

/-- The cascaded BS-RIS-user channel matrix `F = (Hᴴ * Φ * G)ᴴ`. -/
@[expose]
def cascadedChannelF {M N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) :
    Matrix (Fin M) (Fin K) ℂ :=
  (cascadedChannelFH H Φ G)ᴴ

/-- Conjugate-transposing `cascadedChannelF` recovers `cascadedChannelFH`. -/
@[simp]
theorem conjTranspose_cascadedChannelF {M N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) :
    (cascadedChannelF H Φ G)ᴴ = cascadedChannelFH H Φ G :=
  Matrix.conjTranspose_conjTranspose _

/-- Conjugate-transposing `cascadedChannelFH` yields `cascadedChannelF`. -/
@[simp]
theorem conjTranspose_cascadedChannelFH {M N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) :
    (cascadedChannelFH H Φ G)ᴴ = cascadedChannelF H Φ G :=
  rfl

/-- The `k`-th user's effective cascaded channel row vector `f_kᴴ = h_kᴴ * Φ * G`. -/
@[expose]
def cascadedUserRowH {M N : ℕ} (h_k : Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) : Fin M → ℂ :=
  Matrix.vecMul (star h_k) (Φ * G)

/-- The `k`-th user's effective cascaded channel column vector `f_k = (h_kᴴ * Φ * G)ᴴ`. -/
@[expose]
def cascadedUserVecF {M N : ℕ} (h_k : Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) : Fin M → ℂ :=
  star (cascadedUserRowH h_k Φ G)

/-- Conjugating `cascadedUserVecF` recovers `cascadedUserRowH`. -/
@[simp]
theorem star_cascadedUserVecF {M N : ℕ} (h_k : Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) :
    star (cascadedUserVecF h_k Φ G) = cascadedUserRowH h_k Φ G :=
  star_star _

/-- The `k`-th row of `cascadedChannelFH H Φ G` equals `cascadedUserRowH` for the `k`-th
column of `H`. -/
theorem cascadedChannelFH_row_eq_cascadedUserRowH {M N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (k : Fin K) :
    (cascadedChannelFH H Φ G) k = cascadedUserRowH (fun n ↦ H n k) Φ G := by
  ext m
  simp only [cascadedChannelFH, cascadedUserRowH, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The `k`-th column of `cascadedChannelF H Φ G` equals `cascadedUserVecF` for the `k`-th
column of `H`. -/
theorem cascadedChannelF_col_eq_cascadedUserVecF {M N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (k : Fin K) :
    (fun m ↦ cascadedChannelF H Φ G m k) = cascadedUserVecF (fun n ↦ H n k) Φ G := by
  ext m
  simp only [cascadedChannelF, Matrix.conjTranspose_apply, cascadedUserVecF, Pi.star_apply]
  rw [cascadedChannelFH_row_eq_cascadedUserRowH]

/-- The conjugate of the `k`-th row of `cascadedChannelFH H Φ G` equals `cascadedUserVecF` for
the `k`-th column of `H`. -/
theorem star_cascadedChannelFH_row {M N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (k : Fin K) :
    star ((cascadedChannelFH H Φ G) k) = cascadedUserVecF (fun n ↦ H n k) Φ G := by
  rw [cascadedChannelFH_row_eq_cascadedUserRowH]
  rfl

/-- Explicit double-sum entry expansion of `cascadedUserRowH`. -/
theorem cascadedUserRowH_apply {M N : ℕ} (h_k : Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (m : Fin M) :
    cascadedUserRowH h_k Φ G m =
      ∑ r : Fin N, ∑ s : Fin N, star (h_k r) * Φ r s * G s m := by
  simp only [cascadedUserRowH, Matrix.vecMul, dotProduct, Matrix.mul_apply, Pi.star_apply,
    Finset.mul_sum, mul_assoc]

/-- Explicit double-sum entry expansion of `cascadedUserVecF`. -/
theorem cascadedUserVecF_apply {M N : ℕ} (h_k : Fin N → ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (m : Fin M) :
    cascadedUserVecF h_k Φ G m =
      ∑ r : Fin N, ∑ s : Fin N, h_k r * star (Φ r s) * star (G s m) := by
  simp only [cascadedUserVecF, Pi.star_apply, cascadedUserRowH_apply, star_sum, star_mul',
    star_star]

/-- Explicit double-sum entry expansion of `cascadedChannelFH`. -/
theorem cascadedChannelFH_apply {M N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (k : Fin K) (m : Fin M) :
    cascadedChannelFH H Φ G k m =
      ∑ r : Fin N, ∑ s : Fin N, star (H r k) * Φ r s * G s m := by
  rw [← cascadedUserRowH_apply (fun n ↦ H n k) Φ G m,
    ← cascadedChannelFH_row_eq_cascadedUserRowH H Φ G k]

/-- Explicit double-sum entry expansion of `cascadedChannelF`. -/
theorem cascadedChannelF_apply {M N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (m : Fin M) (k : Fin K) :
    cascadedChannelF H Φ G m k =
      ∑ r : Fin N, ∑ s : Fin N, H r k * star (Φ r s) * star (G s m) := by
  rw [← cascadedUserVecF_apply (fun n ↦ H n k) Φ G m,
    ← cascadedChannelF_col_eq_cascadedUserVecF H Φ G k]

/-- The norm of the `(m, k)` entry of `cascadedChannelF` equals the norm of the `(k, m)` entry
of `cascadedChannelFH`. -/
theorem norm_cascadedChannelF_apply {M N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) (G : Matrix (Fin N) (Fin M) ℂ) (m : Fin M) (k : Fin K) :
    ‖cascadedChannelF H Φ G m k‖ = ‖cascadedChannelFH H Φ G k m‖ := by
  rw [cascadedChannelF, Matrix.conjTranspose_apply, norm_star]

/-- Single-sum entry expansion of `cascadedUserRowH` for a diagonal RIS phase matrix. -/
theorem cascadedUserRowH_risPhaseMatrix_apply {M N : ℕ} (h_k : Fin N → ℂ)
    (θ : Fin N → ℝ) (G : Matrix (Fin N) (Fin M) ℂ) (m : Fin M) :
    cascadedUserRowH h_k (risPhaseMatrix θ) G m =
      ∑ n : Fin N, star (h_k n) * Complex.exp (θ n * Complex.I) * G n m := by
  rw [cascadedUserRowH_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single n]
  · simp [risPhaseMatrix_apply]
  · intro s _ hs
    simp [risPhaseMatrix_apply, hs.symm]
  · intro hn
    exact absurd (Finset.mem_univ n) hn

/-- Single-sum entry expansion of `cascadedUserVecF` for a diagonal RIS phase matrix. -/
theorem cascadedUserVecF_risPhaseMatrix_apply {M N : ℕ} (h_k : Fin N → ℂ)
    (θ : Fin N → ℝ) (G : Matrix (Fin N) (Fin M) ℂ) (m : Fin M) :
    cascadedUserVecF h_k (risPhaseMatrix θ) G m =
      ∑ n : Fin N, h_k n * Complex.exp (-((θ n : ℂ) * Complex.I)) * star (G n m) := by
  rw [cascadedUserVecF, Pi.star_apply, cascadedUserRowH_risPhaseMatrix_apply]
  simp only [star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

/-- Single-sum entry expansion of `cascadedChannelFH` for a diagonal RIS phase matrix. -/
theorem cascadedChannelFH_risPhaseMatrix_apply {M N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ)
    (θ : Fin N → ℝ) (G : Matrix (Fin N) (Fin M) ℂ) (k : Fin K) (m : Fin M) :
    cascadedChannelFH H (risPhaseMatrix θ) G k m =
      ∑ n : Fin N, star (H n k) * Complex.exp (θ n * Complex.I) * G n m := by
  rw [← cascadedUserRowH_risPhaseMatrix_apply (fun n ↦ H n k) θ G m,
    ← cascadedChannelFH_row_eq_cascadedUserRowH H (risPhaseMatrix θ) G k]

/-- Single-sum entry expansion of `cascadedChannelF` for a diagonal RIS phase matrix. -/
theorem cascadedChannelF_risPhaseMatrix_apply {M N K : ℕ} (H : Matrix (Fin N) (Fin K) ℂ)
    (θ : Fin N → ℝ) (G : Matrix (Fin N) (Fin M) ℂ) (m : Fin M) (k : Fin K) :
    cascadedChannelF H (risPhaseMatrix θ) G m k =
      ∑ n : Fin N, H n k * Complex.exp (-((θ n : ℂ) * Complex.I)) * star (G n m) := by
  rw [← cascadedUserVecF_risPhaseMatrix_apply (fun n ↦ H n k) θ G m,
    ← cascadedChannelF_col_eq_cascadedUserVecF H (risPhaseMatrix θ) G k]

/-- For a diagonal RIS phase-shift matrix `risPhaseMatrix θ`, the `(k, m)` entry of
`cascadedChannelFH H (risPhaseMatrix θ) G` coincides with `InformationTheory.singleReflectChannel`
with zero direct link. -/
theorem cascadedChannelFH_risPhaseMatrix_eq_singleReflectChannel {M N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℂ) (θ : Fin N → ℝ) (G : Matrix (Fin N) (Fin M) ℂ)
    (k : Fin K) (m : Fin M) :
    cascadedChannelFH H (risPhaseMatrix θ) G k m =
      InformationTheory.singleReflectChannel 0 (fun n ↦ H n k) (fun n ↦ G n m)
        (risPhaseMatrix θ) := by
  rw [cascadedChannelFH_risPhaseMatrix_apply, InformationTheory.singleReflectChannel_def,
    zero_add]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [risPhaseMatrix_apply, ↓reduceIte]

/-- For a diagonal RIS phase-shift matrix `risPhaseMatrix θ`, the `(m, k)` entry of
`cascadedChannelF H (risPhaseMatrix θ) G` is the complex conjugate of
`InformationTheory.singleReflectChannel` with zero direct link. -/
theorem cascadedChannelF_risPhaseMatrix_eq_star_singleReflectChannel {M N K : ℕ}
    (H : Matrix (Fin N) (Fin K) ℂ) (θ : Fin N → ℝ) (G : Matrix (Fin N) (Fin M) ℂ)
    (m : Fin M) (k : Fin K) :
    cascadedChannelF H (risPhaseMatrix θ) G m k =
      star (InformationTheory.singleReflectChannel 0 (fun n ↦ H n k) (fun n ↦ G n m)
        (risPhaseMatrix θ)) := by
  rw [← cascadedChannelFH_risPhaseMatrix_eq_singleReflectChannel H θ G k m]
  rfl

end Papers.arxiv_2103_08871
