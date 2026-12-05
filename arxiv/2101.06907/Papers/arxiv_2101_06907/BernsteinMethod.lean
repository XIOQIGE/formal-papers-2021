module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sissi Xiaoxiao Wu, Sherry Xue-Ying Ni,
   Jiaying Li, Anthony Man-Cho So, "Quartic Perturbation-based Outage-constrained Robust Design
   in Two-hop One-way Relay Networks", arXiv:2101.06907 (v1), https://arxiv.org/abs/2101.06907.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.GaussianQuadraticBernstein
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2101_06907.GaussianRealification

import TauCeti.Analysis.Matrix.Realify

/-!
# Bernstein-Type Inequality Method for Quadratically Approximated Relay Outage

Section IV (`\label{sec:4}`, Eq. `(19)` and Problem `(20)`) of `arXiv:2101.06907v1`: degree-`≤ 2`
quadratic truncation `fQuad` of `quarticFormQ`, realified Gaussian representation
`s_ξ + v_ξ^T ξ + ξ^T R̄ ξ`, block matrices `K_1, K_2, K_3, K_4^{(1)}, K_4^{(2)}, R, R̄`,
Bernstein semidefinite safe approximation `IsB2Feasible`, automatic strict positivity `0 < δ`,
chance-constraint safety `IsB2Feasible.safe_of_admissible`, and concrete non-vacuity on
`unitRelayNetwork`.

## Main declarations

* `Papers.«arxiv-2101.06907».signalLinkQuad`, `Papers.«arxiv-2101.06907».noiseLinkQuad`,
  `Papers.«arxiv-2101.06907».fQuad`, `Papers.«arxiv-2101.06907».fQuad_eq_sub_a0Coeff`.
* `Papers.«arxiv-2101.06907».b2NominalFMat`, `Papers.«arxiv-2101.06907».b2NominalGMat`,
  `Papers.«arxiv-2101.06907».sXi`, `Papers.«arxiv-2101.06907».vXi`,
  `Papers.«arxiv-2101.06907».b2MatK1`, `Papers.«arxiv-2101.06907».b2MatK2`,
  `Papers.«arxiv-2101.06907».b2MatK3`, `Papers.«arxiv-2101.06907».b2MatK4_1`,
  `Papers.«arxiv-2101.06907».b2MatK4_2`, `Papers.«arxiv-2101.06907».b2MatR`,
  `Papers.«arxiv-2101.06907».b2MatRBar`.
* `Papers.«arxiv-2101.06907».b2MatK1_isSymm`, `Papers.«arxiv-2101.06907».b2MatK4_1_isSymm`,
  `Papers.«arxiv-2101.06907».b2MatK4_2_isSymm`, `Papers.«arxiv-2101.06907».b2MatK3_eq_transpose_K2`,
  `Papers.«arxiv-2101.06907».b2MatR_isSymm`, `Papers.«arxiv-2101.06907».b2MatRBar_eq_b2MatR`,
  `Papers.«arxiv-2101.06907».fQuad_eq_neg_b2Quad`.
* `Papers.«arxiv-2101.06907».IsB2Feasible`, `Papers.«arxiv-2101.06907».IsB2Feasible.delta_pos`,
  `Papers.«arxiv-2101.06907».IsB2Feasible.safe_of_admissible`,
  `Papers.«arxiv-2101.06907».unitRelayNetwork`,
  `Papers.«arxiv-2101.06907».unitRelayNetwork_isB2Feasible`,
  `Papers.«arxiv-2101.06907».exists_admissible_isB2Feasible`.

## Source correspondence

* `Outage_Constrained_BF.tex` (`\label{sec:4}`, `\label{2nd-chance}`,
  `\label{SNR_B2}`, `\label{main3}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06907

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder
open scoped Matrix.Norms.Frobenius NNReal

/-! ### 1. Quadratic truncation of the quartic outage polynomial -/

/-- Degree-`≤ 2` truncation of `signalLinkMatrix net x y` in `(x, y)` (`\label{sec:3}` Table II). -/
def signalLinkQuad {L : ℕ} (net : RelayNetwork L) (x y : Fin L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun k ℓ ↦
    let f0k := net.fBar k; let f0l := star (net.fBar ℓ)
    let g0k := star (net.gBar k); let g0l := net.gBar ℓ
    let df1 := net.eps * x k * f0l + f0k * ((net.eps : ℂ) * star (x ℓ))
    let dg1 := (net.eta : ℂ) * star (y k) * g0l + g0k * (net.eta * y ℓ)
    f0k * f0l * (g0k * g0l) + (f0k * f0l * dg1 + g0k * g0l * df1) +
      ((net.eta ^ 2 : ℝ) * (f0k * f0l) * (star (y k) * y ℓ) +
        (net.eps ^ 2 : ℝ) * (g0k * g0l) * (x k * star (x ℓ)) + df1 * dg1)

/-- Relay-noise link matrix `Σ ⊙ (g g^H)` in perturbation coordinates `y`. -/
def noiseLinkQuad {L : ℕ} (net : RelayNetwork L) (y : Fin L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.diagonal fun i ↦
    let g0 := net.gBar i
    (net.sigmaRelay i : ℂ) * ((‖g0‖ ^ 2 : ℝ) + (y i * star g0 + g0 * star (y i)) * net.eta +
      (net.eta ^ 2 : ℝ) * (y i * star (y i)))

@[simp] theorem signalLinkQuad_apply {L : ℕ} (net : RelayNetwork L) (x y : Fin L → ℂ)
    (k ℓ : Fin L) : signalLinkQuad net x y k ℓ =
      let f0k := net.fBar k; let f0l := star (net.fBar ℓ)
      let g0k := star (net.gBar k); let g0l := net.gBar ℓ
      let df1 := net.eps * x k * f0l + f0k * ((net.eps : ℂ) * star (x ℓ))
      let dg1 := (net.eta : ℂ) * star (y k) * g0l + g0k * (net.eta * y ℓ)
      f0k * f0l * (g0k * g0l) + (f0k * f0l * dg1 + g0k * g0l * df1) +
        ((net.eta ^ 2 : ℝ) * (f0k * f0l) * (star (y k) * y ℓ) +
          (net.eps ^ 2 : ℝ) * (g0k * g0l) * (x k * star (x ℓ)) + df1 * dg1) := by rfl

@[simp] theorem noiseLinkQuad_apply {L : ℕ} (net : RelayNetwork L) (y : Fin L → ℂ) (i j : Fin L) :
    noiseLinkQuad net y i j = if i = j then (net.sigmaRelay i : ℂ) * ((‖net.gBar i‖ ^ 2 : ℝ) +
      (y i * star (net.gBar i) + net.gBar i * star (y i)) * net.eta +
      (net.eta ^ 2 : ℝ) * (y i * star (y i))) else 0 := by
  simp [noiseLinkQuad, Matrix.diagonal_apply]

/-- Quadratic outage approximation `f_{quad}(W, x, y)` (`\label{2nd-chance}`). -/
def fQuad {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) (x y : Fin L → ℂ) : ℝ :=
  (⟪W, noiseLinkQuad net y - ((net.Pt / gamma : ℝ) : ℂ) • signalLinkQuad net x y⟫_ℂ).re +
    net.sigmaDest

@[simp] theorem fQuad_def {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) (x y : Fin L → ℂ) : fQuad net gamma W x y =
      (⟪W, noiseLinkQuad net y - ((net.Pt / gamma : ℝ) : ℂ) • signalLinkQuad net x y⟫_ℂ).re +
        net.sigmaDest := by rfl

/-- `noiseLinkQuad net y` agrees identically with `noiseLinkMatrix net y`. -/
theorem noiseLinkQuad_eq_noiseLinkMatrix {L : ℕ} (net : RelayNetwork L) (y : Fin L → ℂ) :
    noiseLinkQuad net y = noiseLinkMatrix net y := by
  ext i j; by_cases hij : i = j
  · subst hij; simp only [noiseLinkQuad_apply, noiseLinkMatrix_apply, ↓reduceIte,
      actualChannelG_apply]; apply Complex.ext
    · rw [← Complex.normSq_eq_norm_sq (net.gBar i + ↑net.eta * y i), Complex.normSq_add,
        Complex.normSq_eq_norm_sq (net.gBar i), Complex.normSq_mul, Complex.normSq_ofReal]
      simp only [Complex.star_def, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, map_mul, Complex.conj_ofReal]; ring
    · simp only [Complex.star_def, Complex.mul_im, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
  · simp [noiseLinkQuad_apply, noiseLinkMatrix_apply, hij]

@[simp] theorem signalLinkQuad_zero {L : ℕ} (net : RelayNetwork L) :
    signalLinkQuad net 0 0 = signalLinkMatrix net 0 0 := by
  ext k ℓ; simp [signalLinkQuad_apply, signalLinkMatrix_apply, actualChannelF_apply,
    actualChannelG_apply]

/-- Decomposition `fQuad(W, x, y) = Re ⟪W, M_{quad}(x, y)⟫_F - a_0(W)` matching Section III.B. -/
theorem fQuad_eq_sub_a0Coeff {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) (x y : Fin L → ℂ) :
    fQuad net gamma W x y =
      (⟪W, (noiseLinkQuad net y - noiseLinkMatrix net 0) -
        ((net.Pt / gamma : ℝ) : ℂ) • (signalLinkQuad net x y - signalLinkMatrix net 0 0)⟫_ℂ).re -
        a0Coeff net gamma W := by
  have hmat : (noiseLinkQuad net y - noiseLinkMatrix net 0) -
        ((net.Pt / gamma : ℝ) : ℂ) • (signalLinkQuad net x y - signalLinkMatrix net 0 0) =
      (noiseLinkQuad net y - ((net.Pt / gamma : ℝ) : ℂ) • signalLinkQuad net x y) -
        (noiseLinkMatrix net 0 - ((net.Pt / gamma : ℝ) : ℂ) • signalLinkMatrix net 0 0) := by
    rw [smul_sub]; abel
  rw [hmat, inner_sub_right, Complex.sub_re, a0Coeff_eq, fQuad_def]; ring

/-! ### 2. Section IV realified vectors and block matrices -/

/-- Nominal first-hop channel matrix `F = fBar fBar^H` (`\label{sec:4}`). -/
def b2NominalFMat {L : ℕ} (net : RelayNetwork L) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.vecMulVec net.fBar (star net.fBar)

/-- Nominal second-hop channel matrix `G = gBar^* (gBar^*)^H` (`\label{sec:4}`). -/
def b2NominalGMat {L : ℕ} (net : RelayNetwork L) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.vecMulVec (star net.gBar) net.gBar

@[simp] theorem b2NominalFMat_apply {L : ℕ} (net : RelayNetwork L) (i j : Fin L) :
    b2NominalFMat net i j = net.fBar i * star (net.fBar j) := by
  simp [b2NominalFMat, Matrix.vecMulVec_apply]

@[simp] theorem b2NominalGMat_apply {L : ℕ} (net : RelayNetwork L) (i j : Fin L) :
    b2NominalGMat net i j = star (net.gBar i) * net.gBar j := by
  simp [b2NominalGMat, Matrix.vecMulVec_apply]

/-- Constant term `s_ξ = s_0(ξ) = a_0(W)` in `(19)`. -/
def sXi {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (W : Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  a0Coeff net gamma W

@[simp] theorem sXi_def {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (W : Matrix (Fin L) (Fin L) ℂ) :
    sXi net gamma W = a0Coeff net gamma W := by rfl

/-- Explicit expression for `s_ξ = s_0(ξ)` matching `\label{SNR_B2}`. -/
theorem sXi_eq {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (W : Matrix (Fin L) (Fin L) ℂ) :
    sXi net gamma W = -net.sigmaDest - (⟪W, noiseLinkMatrix net 0⟫_ℂ).re +
        (net.Pt / gamma) * (⟪W, b2NominalFMat net ⊙ b2NominalGMat net⟫_ℂ).re := by
  have hFG : signalLinkMatrix net 0 0 = b2NominalFMat net ⊙ b2NominalGMat net := by
    ext i j; simp [signalLinkMatrix_apply, actualChannelF_apply, actualChannelG_apply,
      b2NominalFMat_apply, b2NominalGMat_apply]
  have hsmul : ⟪W, ((net.Pt / gamma : ℝ) : ℂ) • (b2NominalFMat net ⊙ b2NominalGMat net)⟫_ℂ =
      ((net.Pt / gamma : ℝ) : ℂ) * ⟪W, b2NominalFMat net ⊙ b2NominalGMat net⟫_ℂ := by
    simp only [Matrix.frobenius_inner_eq_sum_conj_mul, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [sXi_def, a0Coeff_eq, hFG, inner_sub_right, hsmul, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring

/-- Linear-term vector `v_ξ ∈ ℝ^{4L}` (`EuclideanSpace ℝ (PerturbIdx L)`) in `(19)`. -/
def vXi {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (W : Matrix (Fin L) (Fin L) ℂ) :
    EuclideanSpace ℝ (PerturbIdx L) :=
  WithLp.toLp 2 fun
    | Sum.inl (Sum.inl i) =>
        √2 * net.eps * (net.Pt / gamma) * (((W ⊙ (b2NominalGMat net).map star) *ᵥ net.fBar) i).re
    | Sum.inl (Sum.inr i) =>
        √2 * net.eps * (net.Pt / gamma) * (((W ⊙ (b2NominalGMat net).map star) *ᵥ net.fBar) i).im
    | Sum.inr (Sum.inl i) =>
        √2 * (-net.eta * (W i i).re * net.sigmaRelay i * (net.gBar i).re +
          net.eta * (net.Pt / gamma) * (((W.map star ⊙ b2NominalFMat net) *ᵥ net.gBar) i).re)
    | Sum.inr (Sum.inr i) =>
        √2 * (-net.eta * (W i i).re * net.sigmaRelay i * (net.gBar i).im +
          net.eta * (net.Pt / gamma) * (((W.map star ⊙ b2NominalFMat net) *ᵥ net.gBar) i).im)

@[simp] theorem vXi_apply_inl_inl {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) (i : Fin L) : vXi net gamma W (Sum.inl (Sum.inl i)) =
      √2 * net.eps * (net.Pt / gamma) *
        (((W ⊙ (b2NominalGMat net).map star) *ᵥ net.fBar) i).re := by rfl

@[simp] theorem vXi_apply_inl_inr {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) (i : Fin L) : vXi net gamma W (Sum.inl (Sum.inr i)) =
      √2 * net.eps * (net.Pt / gamma) *
        (((W ⊙ (b2NominalGMat net).map star) *ᵥ net.fBar) i).im := by rfl

@[simp] theorem vXi_apply_inr_inl {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) (i : Fin L) : vXi net gamma W (Sum.inr (Sum.inl i)) =
      √2 * (-net.eta * (W i i).re * net.sigmaRelay i * (net.gBar i).re +
        net.eta * (net.Pt / gamma) * (((W.map star ⊙ b2NominalFMat net) *ᵥ net.gBar) i).re) := by
  rfl

@[simp] theorem vXi_apply_inr_inr {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) (i : Fin L) : vXi net gamma W (Sum.inr (Sum.inr i)) =
      √2 * (-net.eta * (W i i).re * net.sigmaRelay i * (net.gBar i).im +
        net.eta * (net.Pt / gamma) * (((W.map star ⊙ b2NominalFMat net) *ᵥ net.gBar) i).im) := by
  rfl

/-- Block matrix `K_1` on `Fin L ⊕ Fin L` in `\label{sec:4}`. -/
def b2MatK1 {L : ℕ} (net : RelayNetwork L) (W : Matrix (Fin L) (Fin L) ℂ) :
    Matrix (Fin L ⊕ Fin L) (Fin L ⊕ Fin L) ℝ :=
  let M := W.map star ⊙ b2NominalGMat net
  Matrix.fromBlocks (M.map Complex.re) (M.map Complex.im) (-(M.map Complex.im)) (M.map Complex.re)

/-- Block matrix `K_4^{(1)}` on `Fin L ⊕ Fin L` in `\label{sec:4}`. -/
def b2MatK4_1 {L : ℕ} (net : RelayNetwork L) (W : Matrix (Fin L) (Fin L) ℂ) :
    Matrix (Fin L ⊕ Fin L) (Fin L ⊕ Fin L) ℝ :=
  let M := (W ⊙ Matrix.diagonal fun i ↦ (net.sigmaRelay i : ℂ)).map Complex.re
  Matrix.fromBlocks M 0 0 M

/-- Block matrix `K_4^{(2)}` on `Fin L ⊕ Fin L` in `\label{sec:4}`. -/
def b2MatK4_2 {L : ℕ} (net : RelayNetwork L) (W : Matrix (Fin L) (Fin L) ℂ) :
    Matrix (Fin L ⊕ Fin L) (Fin L ⊕ Fin L) ℝ :=
  let M := W ⊙ (b2NominalFMat net).map star
  Matrix.fromBlocks (M.map Complex.re) (M.map Complex.im) (-(M.map Complex.im)) (M.map Complex.re)

/-- Off-diagonal block matrix `K_2` on `Fin L ⊕ Fin L` in `\label{sec:4}`. -/
def b2MatK2 {L : ℕ} (net : RelayNetwork L) (W : Matrix (Fin L) (Fin L) ℂ) :
    Matrix (Fin L ⊕ Fin L) (Fin L ⊕ Fin L) ℝ :=
  let u1 := W *ᵥ fun i ↦ net.fBar i * star (net.gBar i)
  let u2 := W.map star *ᵥ fun i ↦ star (net.fBar i) * net.gBar i
  let P := W ⊙ Matrix.vecMulVec net.gBar net.fBar
  Matrix.fromBlocks (Matrix.diagonal (fun i ↦ (u1 i).re) + P.map Complex.re)
    (Matrix.diagonal (fun i ↦ (u2 i).im) + P.map Complex.im)
    (Matrix.diagonal (fun i ↦ (u1 i).im) + P.map Complex.im)
    (Matrix.diagonal (fun i ↦ (u2 i).re) - P.map Complex.re)

/-- Off-diagonal block matrix `K_3` on `Fin L ⊕ Fin L` in `\label{sec:4}`. -/
def b2MatK3 {L : ℕ} (net : RelayNetwork L) (W : Matrix (Fin L) (Fin L) ℂ) :
    Matrix (Fin L ⊕ Fin L) (Fin L ⊕ Fin L) ℝ :=
  let u1 := W *ᵥ fun i ↦ net.fBar i * star (net.gBar i)
  let u2 := W.map star *ᵥ fun i ↦ star (net.fBar i) * net.gBar i
  let Q := W.map star ⊙ Matrix.vecMulVec net.fBar net.gBar
  Matrix.fromBlocks (Matrix.diagonal (fun i ↦ (u1 i).re) + Q.map Complex.re)
    (Matrix.diagonal (fun i ↦ (u1 i).im) + Q.map Complex.im)
    (Matrix.diagonal (fun i ↦ (u2 i).im) + Q.map Complex.im)
    (Matrix.diagonal (fun i ↦ (u2 i).re) - Q.map Complex.re)

/-- Quadratic-term `4L × 4L` matrix `R` on `PerturbIdx L` in `\label{sec:4}`. -/
def b2MatR {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (W : Matrix (Fin L) (Fin L) ℂ) :
    Matrix (PerturbIdx L) (PerturbIdx L) ℝ :=
  (1 / 2 : ℝ) • Matrix.fromBlocks
    ((net.eps ^ 2 * (net.Pt / gamma)) • b2MatK1 net W)
    ((net.eps * net.eta * (net.Pt / gamma)) • b2MatK2 net W)
    ((net.eps * net.eta * (net.Pt / gamma)) • b2MatK3 net W)
    (-(net.eta ^ 2 • b2MatK4_1 net W) + (net.eta ^ 2 * (net.Pt / gamma)) • b2MatK4_2 net W)

/-- Symmetrized `4L × 4L` matrix `R̄ = (1 / 2) (R + Rᵀ)` on `PerturbIdx L` in `\label{sec:4}`. -/
def b2MatRBar {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (W : Matrix (Fin L) (Fin L) ℂ) :
    Matrix (PerturbIdx L) (PerturbIdx L) ℝ :=
  (1 / 2 : ℝ) • (b2MatR net gamma W + (b2MatR net gamma W)ᵀ)

/-! ### 3. Realification and symmetry identities -/

private lemma conj_entry_of_isHermitian {L : ℕ} {W : Matrix (Fin L) (Fin L) ℂ}
    (hW : W.IsHermitian) (k ℓ : Fin L) : starRingEnd ℂ (W ℓ k) = W k ℓ := by
  simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hW.eq k) ℓ

private lemma im_diag_eq_zero_of_isHermitian {L : ℕ} {W : Matrix (Fin L) (Fin L) ℂ}
    (hW : W.IsHermitian) (i : Fin L) : (W i i).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_entry_of_isHermitian hW i i)

private lemma isHermitian_hadamard_b2NominalGMat_star {L : ℕ} (net : RelayNetwork L)
    {W : Matrix (Fin L) (Fin L) ℂ} (hW : W.IsHermitian) :
    (W ⊙ (b2NominalGMat net).map star).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_hadamard, hW.eq, Matrix.hadamard_comm]
  congr 1; ext i j; simp [b2NominalGMat_apply, mul_comm]

private lemma isHermitian_star_hadamard_b2NominalFMat {L : ℕ} (net : RelayNetwork L)
    {W : Matrix (Fin L) (Fin L) ℂ} (hW : W.IsHermitian) :
    (W.map star ⊙ b2NominalFMat net).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_hadamard, Matrix.hadamard_comm]; congr 1
  · ext i j; simpa [Matrix.conjTranspose_apply] using (conj_entry_of_isHermitian hW j i).symm
  · ext i j; simp [b2NominalFMat_apply, mul_comm]

/-- `b2MatK1 net W` equals `(W ⊙ G^*).realify`. -/
theorem b2MatK1_eq_realify {L : ℕ} (net : RelayNetwork L) (W : Matrix (Fin L) (Fin L) ℂ) :
    b2MatK1 net W = (W ⊙ (b2NominalGMat net).map star).realify := by
  ext p q; rcases p with i | i <;> rcases q with j | j <;>
    simp [b2MatK1, b2NominalGMat_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- `b2MatK4_2 net W` equals `(W^* ⊙ F).realify`. -/
theorem b2MatK4_2_eq_realify {L : ℕ} (net : RelayNetwork L) (W : Matrix (Fin L) (Fin L) ℂ) :
    b2MatK4_2 net W = (W.map star ⊙ b2NominalFMat net).realify := by
  ext p q; rcases p with i | i <;> rcases q with j | j <;>
    simp [b2MatK4_2, b2NominalFMat_apply, Complex.mul_re, Complex.mul_im] <;> ring

/-- Block-diagonal form of `b2MatK4_1 net W`. -/
theorem b2MatK4_1_eq_fromBlocks_diagonal {L : ℕ} (net : RelayNetwork L)
    (W : Matrix (Fin L) (Fin L) ℂ) : b2MatK4_1 net W = Matrix.fromBlocks
      (Matrix.diagonal fun i ↦ (W i i).re * net.sigmaRelay i) 0 0
      (Matrix.diagonal fun i ↦ (W i i).re * net.sigmaRelay i) := by
  ext p q; rcases p with i | i <;> rcases q with j | j
  · by_cases hij : i = j <;> [subst hij; skip] <;> simp [b2MatK4_1, *]
  · simp [b2MatK4_1]
  · simp [b2MatK4_1]
  · by_cases hij : i = j <;> [subst hij; skip] <;> simp [b2MatK4_1, *]

/-- For Hermitian `W`, `b2MatK1 net W` is symmetric. -/
theorem b2MatK1_isSymm {L : ℕ} (net : RelayNetwork L) {W : Matrix (Fin L) (Fin L) ℂ}
    (hW : W.IsHermitian) : (b2MatK1 net W).IsSymm :=
  b2MatK1_eq_realify net W ▸ (isHermitian_hadamard_b2NominalGMat_star net hW).isSymm_realify

/-- `b2MatK4_1 net W` is symmetric for every `W`. -/
theorem b2MatK4_1_isSymm {L : ℕ} (net : RelayNetwork L) (W : Matrix (Fin L) (Fin L) ℂ) :
    (b2MatK4_1 net W).IsSymm := by
  rw [b2MatK4_1_eq_fromBlocks_diagonal, Matrix.IsSymm, Matrix.fromBlocks_transpose,
    Matrix.diagonal_transpose, Matrix.transpose_zero]

/-- For Hermitian `W`, `b2MatK4_2 net W` is symmetric. -/
theorem b2MatK4_2_isSymm {L : ℕ} (net : RelayNetwork L) {W : Matrix (Fin L) (Fin L) ℂ}
    (hW : W.IsHermitian) : (b2MatK4_2 net W).IsSymm :=
  b2MatK4_2_eq_realify net W ▸ (isHermitian_star_hadamard_b2NominalFMat net hW).isSymm_realify

/-- For Hermitian `W`, `b2MatK3 net W = (b2MatK2 net W)ᵀ`. -/
theorem b2MatK3_eq_transpose_K2 {L : ℕ} (net : RelayNetwork L) {W : Matrix (Fin L) (Fin L) ℂ}
    (hW : W.IsHermitian) : b2MatK3 net W = (b2MatK2 net W)ᵀ := by
  have hPQ : W.map star ⊙ Matrix.vecMulVec net.fBar net.gBar =
      (W ⊙ Matrix.vecMulVec net.gBar net.fBar)ᵀ := by
    ext i j; simp only [Matrix.hadamard_apply, Matrix.map_apply, Complex.star_def,
      Matrix.vecMulVec_apply, Matrix.transpose_apply, conj_entry_of_isHermitian hW j i]; ring
  unfold b2MatK3 b2MatK2; dsimp only; rw [Matrix.fromBlocks_transpose, hPQ]
  simp [Matrix.diagonal_transpose, Matrix.transpose_map]

/-- For Hermitian `W`, `b2MatR net gamma W` is symmetric. -/
theorem b2MatR_isSymm {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) {W : Matrix (Fin L) (Fin L) ℂ}
    (hW : W.IsHermitian) : (b2MatR net gamma W).IsSymm := by
  rw [Matrix.IsSymm, b2MatR, Matrix.transpose_smul, Matrix.fromBlocks_transpose,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_neg, Matrix.transpose_smul, Matrix.transpose_smul, (b2MatK1_isSymm net hW).eq,
    (b2MatK4_1_isSymm net W).eq, (b2MatK4_2_isSymm net hW).eq, b2MatK3_eq_transpose_K2 net hW,
    Matrix.transpose_transpose]

/-- `b2MatRBar net gamma W` is symmetric for every `W`. -/
theorem b2MatRBar_isSymm {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) : (b2MatRBar net gamma W).IsSymm := by
  rw [Matrix.IsSymm, b2MatRBar, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_transpose, add_comm]

/-- `b2MatRBar net gamma W` is Hermitian over `ℝ` for every `W`. -/
theorem b2MatRBar_isHermitian {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) : (b2MatRBar net gamma W).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact b2MatRBar_isSymm net gamma W

/-- For Hermitian `W`, `b2MatRBar net gamma W = b2MatR net gamma W`. -/
theorem b2MatRBar_eq_b2MatR {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    {W : Matrix (Fin L) (Fin L) ℂ} (hW : W.IsHermitian) :
    b2MatRBar net gamma W = b2MatR net gamma W := by
  rw [b2MatRBar, (b2MatR_isSymm net gamma hW).eq, ← two_smul ℝ (b2MatR net gamma W), smul_smul]
  norm_num

/-! ### 4. Exact equivalence between `fQuad` and the Section IV realified form -/

private lemma sum_elim_dotProduct {α β : Type*} [Fintype α] [Fintype β]
    (u1 v1 : α → ℝ) (u2 v2 : β → ℝ) :
    Sum.elim u1 u2 ⬝ᵥ Sum.elim v1 v2 = u1 ⬝ᵥ v1 + u2 ⬝ᵥ v2 := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma two_sum_mulVec_re_im_eq {L : ℕ} {M : Matrix (Fin L) (Fin L) ℂ}
    (hM : M.IsHermitian) (u z : Fin L → ℂ) :
    2 * (∑ i, (((M *ᵥ u) i).re * (z i).re + ((M *ᵥ u) i).im * (z i).im)) =
      (∑ k, ∑ ℓ, star (M k ℓ) * (z k * star (u ℓ) + u k * star (z ℓ))).re := by
  have h1 : (∑ k, ∑ ℓ, star (M k ℓ) * (z k * star (u ℓ) + u k * star (z ℓ))).re =
      (∑ k, ∑ ℓ, (star (M k ℓ) * (z k * star (u ℓ))).re) +
        ∑ k, ∑ ℓ, (M k ℓ * (u ℓ * star (z k))).re := by
    simp_rw [mul_add, Complex.re_sum, Complex.add_re, Finset.sum_add_distrib]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Complex.star_def, conj_entry_of_isHermitian hM k ℓ]
  rw [h1, ← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.im_sum, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

private lemma realify_complexVecToReal_quad_eq {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ)
    (z : Fin L → ℂ) :
    let ξz : Fin L ⊕ Fin L → ℝ := fun p ↦ (complexVecToReal L z) p
    ξz ⬝ᵥ (M.realify *ᵥ ξz) = 2 * (star z ⬝ᵥ (M *ᵥ z)).re := by
  intro ξz; have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hscale : ξz = √2 • Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im) := by
    ext p; cases p <;> simp [ξz]
  rw [hscale, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, hsq2]
  have hdot := Matrix.dotProduct_realify_mulVec M z
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im] at hdot; rw [hdot]

private lemma inner_vXi_eq {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    {W : Matrix (Fin L) (Fin L) ℂ} (hW : W.IsHermitian) (x y : Fin L → ℂ) :
    ⟪vXi net gamma W, perturbToReal L (x, y)⟫_ℝ =
      net.eps * (net.Pt / gamma) * (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) *
        (star (net.gBar k) * net.gBar ℓ) *
        (x k * star (net.fBar ℓ) + net.fBar k * star (x ℓ)))).re -
      net.eta * (∑ i, (starRingEnd ℂ (W i i) * (net.sigmaRelay i : ℂ) *
        (y i * star (net.gBar i) + net.gBar i * star (y i)))).re +
      net.eta * (net.Pt / gamma) * (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) *
        (net.fBar k * star (net.fBar ℓ)) *
        (star (y k) * net.gBar ℓ + star (net.gBar k) * y ℓ))).re := by
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hlhs : ⟪vXi net gamma W, perturbToReal L (x, y)⟫_ℝ =
      2 * net.eps * (net.Pt / gamma) *
        (∑ i, ((((W ⊙ (b2NominalGMat net).map star) *ᵥ net.fBar) i).re * (x i).re +
          (((W ⊙ (b2NominalGMat net).map star) *ᵥ net.fBar) i).im * (x i).im)) +
      (2 * (-net.eta) * (∑ i, (W i i).re * net.sigmaRelay i *
          ((net.gBar i).re * (y i).re + (net.gBar i).im * (y i).im)) +
      2 * net.eta * (net.Pt / gamma) *
        (∑ i, ((((W.map star ⊙ b2NominalFMat net) *ᵥ net.gBar) i).re * (y i).re +
          (((W.map star ⊙ b2NominalFMat net) *ᵥ net.gBar) i).im * (y i).im))) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fintype.sum_sum_type, vXi_apply_inl_inl, vXi_apply_inl_inr, vXi_apply_inr_inl,
      vXi_apply_inr_inr, perturbToReal_apply_inl_inl, perturbToReal_apply_inl_inr,
      perturbToReal_apply_inr_inl, perturbToReal_apply_inr_inr]; congr 1
    · rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      set c := ((W ⊙ (b2NominalGMat net).map star) *ᵥ net.fBar) i
      calc (√2 * (x i).re) * (√2 * net.eps * (net.Pt / gamma) * c.re) +
            (√2 * (x i).im) * (√2 * net.eps * (net.Pt / gamma) * c.im)
          = (√2 * √2) * net.eps * (net.Pt / gamma) * (c.re * (x i).re + c.im * (x i).im) := by ring
        _ = 2 * net.eps * (net.Pt / gamma) * (c.re * (x i).re + c.im * (x i).im) := by rw [hsq2]
    · rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      set a := ((W.map star ⊙ b2NominalFMat net) *ᵥ net.gBar) i
      calc (√2 * (y i).re) * (√2 * (-net.eta * (W i i).re * net.sigmaRelay i * (net.gBar i).re +
              net.eta * (net.Pt / gamma) * a.re)) +
            (√2 * (y i).im) * (√2 * (-net.eta * (W i i).re * net.sigmaRelay i * (net.gBar i).im +
              net.eta * (net.Pt / gamma) * a.im))
          = (√2 * √2) * (-net.eta) * ((W i i).re * net.sigmaRelay i *
              ((net.gBar i).re * (y i).re + (net.gBar i).im * (y i).im)) +
            (√2 * √2) * net.eta * (net.Pt / gamma) * (a.re * (y i).re + a.im * (y i).im) := by ring
        _ = 2 * -net.eta * ((W i i).re * net.sigmaRelay i *
              ((net.gBar i).re * (y i).re + (net.gBar i).im * (y i).im)) +
            2 * net.eta * (net.Pt / gamma) * (a.re * (y i).re + a.im * (y i).im) := by rw [hsq2]
  have hx_eq : 2 * (∑ i, ((((W ⊙ (b2NominalGMat net).map star) *ᵥ net.fBar) i).re * (x i).re +
        (((W ⊙ (b2NominalGMat net).map star) *ᵥ net.fBar) i).im * (x i).im)) =
      (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) * (star (net.gBar k) * net.gBar ℓ) *
        (x k * star (net.fBar ℓ) + net.fBar k * star (x ℓ)))).re := by
    rw [two_sum_mulVec_re_im_eq (isHermitian_hadamard_b2NominalGMat_star net hW) net.fBar x]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by
      simp [b2NominalGMat_apply]
  have hy_noise : 2 * (∑ i, (W i i).re * net.sigmaRelay i * ((net.gBar i).re * (y i).re +
        (net.gBar i).im * (y i).im)) =
      (∑ i, (starRingEnd ℂ (W i i) * (net.sigmaRelay i : ℂ) *
        (y i * star (net.gBar i) + net.gBar i * star (y i)))).re := by
    rw [Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have him := im_diag_eq_zero_of_isHermitian hW i
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, him]; ring
  have hy_sig : 2 * (∑ i, ((((W.map star ⊙ b2NominalFMat net) *ᵥ net.gBar) i).re * (y i).re +
        (((W.map star ⊙ b2NominalFMat net) *ᵥ net.gBar) i).im * (y i).im)) =
      (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) * (net.fBar k * star (net.fBar ℓ)) *
        (star (y k) * net.gBar ℓ + star (net.gBar k) * y ℓ))).re := by
    rw [two_sum_mulVec_re_im_eq (isHermitian_star_hadamard_b2NominalFMat net hW) net.gBar y]
    simp_rw [Complex.re_sum]; refine Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [← Complex.conj_re]; congr 1
    simp only [Matrix.hadamard_apply, Matrix.map_apply, b2NominalFMat_apply, Complex.star_def,
      map_mul, map_add, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [hlhs]
  linear_combination
    net.eps * (net.Pt / gamma) * hx_eq - net.eta * hy_noise + net.eta * (net.Pt / gamma) * hy_sig

private lemma quad_K2_eq {L : ℕ} (net : RelayNetwork L) {W : Matrix (Fin L) (Fin L) ℂ}
    (hW : W.IsHermitian) (x y : Fin L → ℂ) :
    let ξx : Fin L ⊕ Fin L → ℝ := fun p ↦ (complexVecToReal L x) p
    let ξy : Fin L ⊕ Fin L → ℝ := fun p ↦ (complexVecToReal L y) p
    ξx ⬝ᵥ (b2MatK2 net W *ᵥ ξy) =
      (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) * (x k * star (net.fBar ℓ) + net.fBar k * star (x ℓ)) *
        (star (y k) * net.gBar ℓ + star (net.gBar k) * y ℓ))).re := by
  intro ξx ξy; have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  let u1 : Fin L → ℂ := W *ᵥ fun i ↦ net.fBar i * star (net.gBar i)
  let u2 : Fin L → ℂ := W.map star *ᵥ fun i ↦ star (net.fBar i) * net.gBar i
  let Pmat : Matrix (Fin L) (Fin L) ℂ := W ⊙ Matrix.vecMulVec net.gBar net.fBar
  have hu2_conj (k : Fin L) : u2 k = starRingEnd ℂ (u1 k) := by
    simp only [u1, u2, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.star_def, map_sum,
      map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hξx : ξx = Sum.elim (fun i ↦ √2 * (x i).re) (fun i ↦ √2 * (x i).im) := by
    ext p; cases p <;> simp [ξx]
  have hξy : ξy = Sum.elim (fun i ↦ √2 * (y i).re) (fun i ↦ √2 * (y i).im) := by
    ext p; cases p <;> simp [ξy]
  have hlhs : ξx ⬝ᵥ (b2MatK2 net W *ᵥ ξy) =
      (∑ k, 2 * ((u1 k).re * (x k).re * (y k).re + (u2 k).im * (x k).re * (y k).im +
        (u1 k).im * (x k).im * (y k).re + (u2 k).re * (x k).im * (y k).im)) +
      ∑ k, ∑ ℓ, 2 * (((Pmat k ℓ).re * (x k).re * (y ℓ).re +
        (Pmat k ℓ).im * (x k).re * (y ℓ).im) +
        ((Pmat k ℓ).im * (x k).im * (y ℓ).re - (Pmat k ℓ).re * (x k).im * (y ℓ).im)) := by
    change ξx ⬝ᵥ (Matrix.fromBlocks (Matrix.diagonal (fun i ↦ (u1 i).re) + Pmat.map Complex.re)
        (Matrix.diagonal (fun i ↦ (u2 i).im) + Pmat.map Complex.im)
        (Matrix.diagonal (fun i ↦ (u1 i).im) + Pmat.map Complex.im)
        (Matrix.diagonal (fun i ↦ (u2 i).re) - Pmat.map Complex.re) *ᵥ ξy) = _
    rw [hξx, hξy, Matrix.fromBlocks_mulVec, sum_elim_dotProduct]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.add_mulVec, Matrix.sub_mulVec,
      dotProduct_add, dotProduct_sub]
    have hd (d vx vy : Fin L → ℝ) :
        (fun i ↦ √2 * vx i) ⬝ᵥ (Matrix.diagonal d *ᵥ fun i ↦ √2 * vy i) =
          ∑ k, 2 * (d k * vx k * vy k) := by
      simp only [Matrix.mulVec_diagonal, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by
        calc √2 * vx k * (d k * (√2 * vy k)) = (√2 * √2) * (d k * vx k * vy k) := by ring
          _ = 2 * (d k * vx k * vy k) := by rw [hsq2]
    have hm (M : Matrix (Fin L) (Fin L) ℝ) (vx vy : Fin L → ℝ) :
        (fun i ↦ √2 * vx i) ⬝ᵥ (M *ᵥ fun i ↦ √2 * vy i) =
          ∑ k, ∑ ℓ, 2 * (M k ℓ * vx k * vy ℓ) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by
        calc √2 * vx k * (M k ℓ * (√2 * vy ℓ)) = (√2 * √2) * (M k ℓ * vx k * vy ℓ) := by ring
          _ = 2 * (M k ℓ * vx k * vy ℓ) := by rw [hsq2]
    rw [hd, hd, hd, hd, hm, hm, hm, hm]
    have h1 : (∑ k, 2 * ((u1 k).re * (x k).re * (y k).re)) +
        (∑ k, 2 * ((u2 k).im * (x k).re * (y k).im)) +
        (∑ k, 2 * ((u1 k).im * (x k).im * (y k).re)) +
        (∑ k, 2 * ((u2 k).re * (x k).im * (y k).im)) =
        ∑ k, 2 * ((u1 k).re * (x k).re * (y k).re + (u2 k).im * (x k).re * (y k).im +
          (u1 k).im * (x k).im * (y k).re + (u2 k).re * (x k).im * (y k).im) := by
      simp only [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ k, ∑ ℓ, 2 * ((Pmat.map Complex.re) k ℓ * (x k).re * (y ℓ).re)) +
        (∑ k, ∑ ℓ, 2 * ((Pmat.map Complex.im) k ℓ * (x k).re * (y ℓ).im)) +
        (∑ k, ∑ ℓ, 2 * ((Pmat.map Complex.im) k ℓ * (x k).im * (y ℓ).re)) -
        (∑ k, ∑ ℓ, 2 * ((Pmat.map Complex.re) k ℓ * (x k).im * (y ℓ).im)) =
        ∑ k, ∑ ℓ, 2 * (((Pmat k ℓ).re * (x k).re * (y ℓ).re +
          (Pmat k ℓ).im * (x k).re * (y ℓ).im) +
          ((Pmat k ℓ).im * (x k).im * (y ℓ).re - (Pmat k ℓ).re * (x k).im * (y ℓ).im)) := by
      simp only [Matrix.map_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith [h1, h2]
  have hrhs_split : (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) *
        (x k * star (net.fBar ℓ) + net.fBar k * star (x ℓ)) *
        (star (y k) * net.gBar ℓ + star (net.gBar k) * y ℓ))).re =
      (∑ k, (u2 k * x k * star (y k) + u1 k * star (x k) * y k).re) +
      (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) * star (net.fBar ℓ) * star (net.gBar k) * x k * y ℓ +
        W k ℓ * net.fBar ℓ * net.gBar k * star (x k) * star (y ℓ)).re) := by
    have hexpand (k ℓ : Fin L) : (starRingEnd ℂ (W k ℓ) * (x k * star (net.fBar ℓ) +
          net.fBar k * star (x ℓ)) * (star (y k) * net.gBar ℓ + star (net.gBar k) * y ℓ)).re =
        (starRingEnd ℂ (W k ℓ) * (star (net.fBar ℓ) * net.gBar ℓ) * x k * star (y k)).re +
          (starRingEnd ℂ (W k ℓ) * (net.fBar k * star (net.gBar k)) * star (x ℓ) * y ℓ).re +
          (starRingEnd ℂ (W k ℓ) * star (net.fBar ℓ) * star (net.gBar k) * x k * y ℓ).re +
          (starRingEnd ℂ (W k ℓ) * net.fBar k * net.gBar ℓ * star (x ℓ) * star (y k)).re := by
      rw [← Complex.add_re, ← Complex.add_re, ← Complex.add_re]; congr 1; ring
    have hsw1 : (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) * (net.fBar k * star (net.gBar k)) *
          star (x ℓ) * y ℓ).re) =
        ∑ k, ∑ ℓ, (W k ℓ * (net.fBar ℓ * star (net.gBar ℓ)) * star (x k) * y k).re := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by
        rw [conj_entry_of_isHermitian hW k ℓ]
    have hsw2 : (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) * net.fBar k * net.gBar ℓ *
          star (x ℓ) * star (y k)).re) =
        ∑ k, ∑ ℓ, (W k ℓ * net.fBar ℓ * net.gBar k * star (x k) * star (y ℓ)).re := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by
        rw [conj_entry_of_isHermitian hW k ℓ]
    rw [Complex.re_sum]; simp_rw [Complex.re_sum, hexpand, Finset.sum_add_distrib]; rw [hsw1, hsw2]
    have hd1 : (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) * (star (net.fBar ℓ) * net.gBar ℓ) *
            x k * star (y k)).re) +
          (∑ k, ∑ ℓ, (W k ℓ * (net.fBar ℓ * star (net.gBar ℓ)) * star (x k) * y k).re) =
        ∑ k, (u2 k * x k * star (y k) + u1 k * star (x k) * y k).re := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [u1, u2, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.star_def,
        Finset.sum_mul, Complex.add_re, Complex.re_sum, ← Finset.sum_add_distrib]
    have hoff2 : (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) * star (net.fBar ℓ) * star (net.gBar k) *
            x k * y ℓ).re) +
          (∑ k, ∑ ℓ, (W k ℓ * net.fBar ℓ * net.gBar k * star (x k) * star (y ℓ)).re) =
        ∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) * star (net.fBar ℓ) * star (net.gBar k) * x k * y ℓ +
          W k ℓ * net.fBar ℓ * net.gBar k * star (x k) * star (y ℓ)).re := by
      simp only [Complex.add_re, Finset.sum_add_distrib]
    linarith [hd1, hoff2]
  rw [hlhs, hrhs_split]; congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [hu2_conj k]
    simp only [Complex.star_def, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]; ring
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hPkℓ : Pmat k ℓ = W k ℓ * (net.gBar k * net.fBar ℓ) := by
      simp [Pmat, Matrix.vecMulVec_apply]
    set P : ℂ := W k ℓ * (net.gBar k * net.fBar ℓ)
    have hP_conj : starRingEnd ℂ (W k ℓ) * star (net.fBar ℓ) * star (net.gBar k) =
        starRingEnd ℂ P := by simp only [P, Complex.star_def, map_mul]; ring
    rw [hPkℓ, hP_conj, show W k ℓ * net.fBar ℓ * net.gBar k = P by dsimp [P]; ring]
    simp only [Complex.star_def, Complex.add_re, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]; ring

private lemma quad_b2MatR_eq {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    {W : Matrix (Fin L) (Fin L) ℂ} (hW : W.IsHermitian) (x y : Fin L → ℂ) :
    let ξ := perturbToReal L (x, y)
    ⟪ξ, (b2MatR net gamma W).toEuclideanLin ξ⟫_ℝ =
      net.eps ^ 2 * (net.Pt / gamma) * (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) *
        (star (net.gBar k) * net.gBar ℓ) * (x k * star (x ℓ)))).re +
      net.eps * net.eta * (net.Pt / gamma) * (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) *
        (x k * star (net.fBar ℓ) + net.fBar k * star (x ℓ)) *
        (star (y k) * net.gBar ℓ + star (net.gBar k) * y ℓ))).re -
      net.eta ^ 2 * (∑ i, (starRingEnd ℂ (W i i) * (net.sigmaRelay i : ℂ) *
        (y i * star (y i)))).re +
      net.eta ^ 2 * (net.Pt / gamma) * (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) *
        (net.fBar k * star (net.fBar ℓ)) * (star (y k) * y ℓ))).re := by
  intro ξ; have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  let ξx : Fin L ⊕ Fin L → ℝ := fun p ↦ (complexVecToReal L x) p
  let ξy : Fin L ⊕ Fin L → ℝ := fun p ↦ (complexVecToReal L y) p
  have hξ_split : ξ.ofLp = Sum.elim ξx ξy := by
    ext idx; rcases idx with (i | i) | (i | i) <;> simp [ξ, ξx, ξy]
  have hblock : ⟪ξ, (b2MatR net gamma W).toEuclideanLin ξ⟫_ℝ =
      (1 / 2 : ℝ) * ((net.eps ^ 2 * (net.Pt / gamma)) * (ξx ⬝ᵥ (b2MatK1 net W *ᵥ ξx)) +
        2 * (net.eps * net.eta * (net.Pt / gamma)) * (ξx ⬝ᵥ (b2MatK2 net W *ᵥ ξy)) -
        net.eta ^ 2 * (ξy ⬝ᵥ (b2MatK4_1 net W *ᵥ ξy)) +
        (net.eta ^ 2 * (net.Pt / gamma)) * (ξy ⬝ᵥ (b2MatK4_2 net W *ᵥ ξy))) := by
    change ⟪ξ, WithLp.toLp 2 (b2MatR net gamma W *ᵥ ξ.ofLp)⟫_ℝ = _
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      show (WithLp.toLp 2 (b2MatR net gamma W *ᵥ ξ.ofLp)).ofLp =
        b2MatR net gamma W *ᵥ ξ.ofLp from rfl,
      dotProduct_comm, hξ_split, b2MatR, b2MatK3_eq_transpose_K2 net hW, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, Matrix.fromBlocks_mulVec, sum_elim_dotProduct]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.add_mulVec, Matrix.neg_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul]
    have htr_comm : ξy ⬝ᵥ ((b2MatK2 net W)ᵀ *ᵥ ξx) = ξx ⬝ᵥ (b2MatK2 net W *ᵥ ξy) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    rw [htr_comm]; ring
  have hK1 : ξx ⬝ᵥ (b2MatK1 net W *ᵥ ξx) =
      2 * (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) * (star (net.gBar k) * net.gBar ℓ) *
        (x k * star (x ℓ)))).re := by
    rw [b2MatK1_eq_realify, realify_complexVecToReal_quad_eq _ x]; congr 1
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp only [Matrix.hadamard_apply, Matrix.map_apply, b2NominalGMat_apply,
      ← conj_entry_of_isHermitian hW k ℓ, Complex.star_def, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]; ring_nf
  have hK4_1 : ξy ⬝ᵥ (b2MatK4_1 net W *ᵥ ξy) =
      2 * (∑ i, (starRingEnd ℂ (W i i) * (net.sigmaRelay i : ℂ) * (y i * star (y i)))).re := by
    have hξy : ξy = Sum.elim (fun i ↦ √2 * (y i).re) (fun i ↦ √2 * (y i).im) := by
      ext p; cases p <;> simp [ξy]
    rw [b2MatK4_1_eq_fromBlocks_diagonal, hξy, Matrix.fromBlocks_mulVec, sum_elim_dotProduct]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, zero_add,
      Matrix.mulVec_diagonal, dotProduct, Complex.re_sum]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have him := im_diag_eq_zero_of_isHermitian hW i
    calc √2 * (y i).re * ((W i i).re * net.sigmaRelay i * (√2 * (y i).re)) +
          √2 * (y i).im * ((W i i).re * net.sigmaRelay i * (√2 * (y i).im))
        = (√2 * √2) * ((W i i).re * net.sigmaRelay i * ((y i).re ^ 2 + (y i).im ^ 2)) := by ring
      _ = 2 * (starRingEnd ℂ (W i i) * (net.sigmaRelay i : ℂ) * (y i * star (y i))).re := by
          rw [hsq2]; simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.conj_re, Complex.conj_im, him]; ring
  have hK4_2 : ξy ⬝ᵥ (b2MatK4_2 net W *ᵥ ξy) =
      2 * (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) * (net.fBar k * star (net.fBar ℓ)) *
        (star (y k) * y ℓ))).re := by
    rw [b2MatK4_2_eq_realify, realify_complexVecToReal_quad_eq _ y]; congr 1
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.hadamard_apply,
      Matrix.map_apply, b2NominalFMat_apply, Finset.mul_sum, Complex.re_sum, Complex.star_def]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  rw [hblock, hK1, quad_K2_eq net hW x y, hK4_1, hK4_2]; ring

/-- For Hermitian `W`, `fQuad` equals the negation of the Section IV realified form
`s_ξ + ⟪v_ξ, ξ⟫ + ⟪ξ, R̄ ξ⟫` where `ξ = perturbToReal L (x, y)` (`\label{SNR_B2}`). -/
theorem fQuad_eq_neg_b2Quad {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    {W : Matrix (Fin L) (Fin L) ℂ} (hW : W.IsHermitian) (x y : Fin L → ℂ) :
    let ξ := perturbToReal L (x, y)
    fQuad net gamma W x y =
      -(sXi net gamma W + ⟪vXi net gamma W, ξ⟫_ℝ +
        ⟪ξ, (b2MatRBar net gamma W).toEuclideanLin ξ⟫_ℝ) := by
  intro ξ; rw [b2MatRBar_eq_b2MatR net gamma hW]
  have hf : fQuad net gamma W x y + sXi net gamma W =
      (⟪W, noiseLinkQuad net y - noiseLinkMatrix net 0⟫_ℂ).re -
        (⟪W, ((net.Pt / gamma : ℝ) : ℂ) •
          (signalLinkQuad net x y - signalLinkMatrix net 0 0)⟫_ℂ).re := by
    rw [sXi_def, fQuad_eq_sub_a0Coeff, inner_sub_right, Complex.sub_re]; ring
  have hnoise_diff : (⟪W, noiseLinkQuad net y - noiseLinkMatrix net 0⟫_ℂ).re =
      net.eta * (∑ i, (starRingEnd ℂ (W i i) * (net.sigmaRelay i : ℂ) *
        (y i * star (net.gBar i) + net.gBar i * star (y i)))).re +
      net.eta ^ 2 * (∑ i, (starRingEnd ℂ (W i i) * (net.sigmaRelay i : ℂ) *
        (y i * star (y i)))).re := by
    rw [Matrix.frobenius_inner_eq_sum_conj_mul, Complex.re_sum]
    have hdiag : (∑ i, (∑ j, starRingEnd ℂ (W i j) *
          (noiseLinkQuad net y - noiseLinkMatrix net 0) i j).re) =
        ∑ i, (starRingEnd ℂ (W i i) * (noiseLinkQuad net y i i - noiseLinkMatrix net 0 i i)).re :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Complex.re_sum, Finset.sum_eq_single i
          (fun j _ hj ↦ by simp [noiseLinkQuad_apply, noiseLinkMatrix_apply, hj.symm])
          (fun h ↦ absurd (Finset.mem_univ i) h)]; rfl
    rw [hdiag]; simp only [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [noiseLinkQuad_apply, noiseLinkMatrix_apply, ↓reduceIte, actualChannelG_apply,
      Pi.zero_apply, mul_zero, add_zero, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hsig_diff : (⟪W, ((net.Pt / gamma : ℝ) : ℂ) •
        (signalLinkQuad net x y - signalLinkMatrix net 0 0)⟫_ℂ).re =
      net.eps * (net.Pt / gamma) * (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) *
        (star (net.gBar k) * net.gBar ℓ) *
        (x k * star (net.fBar ℓ) + net.fBar k * star (x ℓ)))).re +
      net.eta * (net.Pt / gamma) * (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) *
        (net.fBar k * star (net.fBar ℓ)) *
        (star (y k) * net.gBar ℓ + star (net.gBar k) * y ℓ))).re +
      net.eps ^ 2 * (net.Pt / gamma) * (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) *
        (star (net.gBar k) * net.gBar ℓ) * (x k * star (x ℓ)))).re +
      net.eps * net.eta * (net.Pt / gamma) * (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) *
        (x k * star (net.fBar ℓ) + net.fBar k * star (x ℓ)) *
        (star (y k) * net.gBar ℓ + star (net.gBar k) * y ℓ))).re +
      net.eta ^ 2 * (net.Pt / gamma) * (∑ k, ∑ ℓ, (starRingEnd ℂ (W k ℓ) *
        (net.fBar k * star (net.fBar ℓ)) * (star (y k) * y ℓ))).re := by
    rw [Matrix.frobenius_inner_eq_sum_conj_mul, Complex.re_sum]
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.re_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    simp only [signalLinkQuad_apply, signalLinkMatrix_apply, actualChannelF_apply,
      actualChannelG_apply, Pi.zero_apply, mul_zero, add_zero, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  have hlin := inner_vXi_eq net gamma hW x y
  have hquad := quad_b2MatR_eq net gamma hW x y
  dsimp only [ξ] at *; linarith [hf, hnoise_diff, hsig_diff, hlin, hquad]

/-! ### 5. Bernstein semidefinite safe approximation `(20)` and chance-constraint safety -/

/-- Feasibility predicate for the Section IV Bernstein-type convex conic program `\label{main3}`
(Eq. `(20)`). -/
def IsB2Feasible {L : ℕ} (net : RelayNetwork L) (gamma rho : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) (lam delta : ℝ) : Prop :=
  W.PosSemidef ∧ 0 ≤ lam ∧
    (lam • (1 : Matrix (PerturbIdx L) (PerturbIdx L) ℝ) + b2MatRBar net gamma W).PosSemidef ∧
    Real.sqrt ((b2MatRBar net gamma W * b2MatRBar net gamma W).trace +
      ‖vXi net gamma W‖ ^ 2 / 2) ≤ delta ∧
    0 ≤ (b2MatRBar net gamma W).trace -
      2 * Real.sqrt (Real.log (1 / rho)) * delta + 2 * Real.log rho * lam + sXi net gamma W

@[simp] theorem isB2Feasible_iff {L : ℕ} (net : RelayNetwork L) (gamma rho : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) (lam delta : ℝ) :
    IsB2Feasible net gamma rho W lam delta ↔
      W.PosSemidef ∧ 0 ≤ lam ∧
        (lam • (1 : Matrix (PerturbIdx L) (PerturbIdx L) ℝ) + b2MatRBar net gamma W).PosSemidef ∧
        Real.sqrt ((b2MatRBar net gamma W * b2MatRBar net gamma W).trace +
          ‖vXi net gamma W‖ ^ 2 / 2) ≤ delta ∧
        0 ≤ (b2MatRBar net gamma W).trace -
          2 * Real.sqrt (Real.log (1 / rho)) * delta + 2 * Real.log rho * lam + sXi net gamma W :=
  Iff.rfl

private lemma entry_eq_zero_of_posSemidef_diag_eq_zero {L : ℕ} {W : Matrix (Fin L) (Fin L) ℂ}
    (hW : W.PosSemidef) {i : Fin L} (hii : W i i = 0) (j : Fin L) : W i j = 0 := by
  classical
  let S : Matrix (Fin L) (Fin L) ℂ := CFC.sqrt W
  have hsq : S * S = W := CFC.sqrt_mul_sqrt_self W hW.nonneg
  have hh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg W)).isHermitian.eq
  have hS_sym (k : Fin L) : S i k = starRingEnd ℂ (S k i) := by
    simpa [Matrix.conjTranspose_apply] using (congr_fun (congr_fun hh i) k).symm
  have hsum : ∑ k : Fin L, Complex.normSq (S k i) = 0 := by
    have hdiag := congrArg Complex.re (congr_fun (congr_fun hsq i) i)
    rw [hii, Complex.zero_re, Matrix.mul_apply, Complex.re_sum] at hdiag
    rw [← hdiag]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hS_sym k, mul_comm, Complex.mul_conj, Complex.ofReal_re]
  have hcol (k : Fin L) : S k i = 0 := Complex.normSq_eq_zero.mp (le_antisymm
    ((Finset.single_le_sum (f := fun m ↦ Complex.normSq (S m i))
      (fun _ _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ k)).trans_eq hsum)
    (Complex.normSq_nonneg _))
  rw [← hsq, Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [hS_sym k, hcol k, map_zero, zero_mul]

/-- Automatic strict positivity `0 < δ` for any feasible point `(W, λ, δ)` of Problem `(20)`
on an admissible relay network. -/
theorem IsB2Feasible.delta_pos {L : ℕ} {net : RelayNetwork L} (hnet : net.Admissible)
    {gamma rho : ℝ} (hgamma : 0 < gamma) (hrho0 : 0 < rho) (hrho1 : rho ≤ 1)
    {W : Matrix (Fin L) (Fin L) ℂ} {lam delta : ℝ}
    (hfeas : IsB2Feasible net gamma rho W lam delta) : 0 < delta := by
  rcases hfeas with ⟨hW, hlam0, _, hdelta, hmargin⟩
  have hR_herm := b2MatRBar_isHermitian net gamma W
  by_contra! hle
  have hdelta0 : delta = 0 := le_antisymm hle ((Real.sqrt_nonneg _).trans hdelta)
  have htr0 : (b2MatRBar net gamma W * b2MatRBar net gamma W).trace = 0 := by
    have hsq := Real.sqrt_le_iff.mp (hdelta.trans_eq hdelta0)
    exact le_antisymm (by linarith [sq_nonneg ‖vXi net gamma W‖]) hR_herm.trace_mul_self_nonneg
  have hRbar0 : b2MatRBar net gamma W = 0 := hR_herm.trace_mul_self_eq_zero_iff.mp htr0
  have hR0 : b2MatR net gamma W = 0 := by
    rw [← b2MatRBar_eq_b2MatR net gamma hW.isHermitian, hRbar0]
  have hK1_0 : b2MatK1 net W = 0 := by
    ext p q; have hpq := congr_fun (congr_fun hR0 (Sum.inl p)) (Sum.inl q)
    simp only [b2MatR, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, smul_eq_mul,
      Matrix.zero_apply] at hpq
    have hc2 : net.eps ^ 2 * (net.Pt / gamma) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hnet.eps_pos.ne') (div_pos hnet.pt_pos hgamma).ne'
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hpq).resolve_left (by norm_num))).resolve_left hc2
  have hWG0 : W ⊙ (b2NominalGMat net).map star = 0 :=
    Matrix.realify_injective (by rw [← b2MatK1_eq_realify, hK1_0, Matrix.realify_zero])
  have hFG_zero : ⟪W, b2NominalFMat net ⊙ b2NominalGMat net⟫_ℂ = 0 := by
    rw [Matrix.frobenius_inner_eq_sum_conj_mul]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hii := congr_fun (congr_fun hWG0 i) i
    simp only [Matrix.hadamard_apply, Matrix.map_apply, b2NominalGMat_apply, Matrix.zero_apply,
      star_mul, star_star] at hii
    rcases mul_eq_zero.mp hii with hWii | hg0
    · rw [entry_eq_zero_of_posSemidef_diag_eq_zero hW hWii j, map_zero, zero_mul]
    · simp [b2NominalFMat_apply, b2NominalGMat_apply, (mul_eq_zero.mp hg0).elim star_eq_zero.mp id]
  have hnoise_nn : 0 ≤ (⟪W, noiseLinkMatrix net 0⟫_ℂ).re := by
    rw [Matrix.frobenius_inner_eq_sum_conj_mul, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [Complex.re_sum, Finset.sum_eq_single i
      (fun j _ hj ↦ by simp [noiseLinkMatrix_apply, hj.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    have him := im_diag_eq_zero_of_isHermitian hW.isHermitian i
    have hWii_nn : 0 ≤ (W i i).re := by
      classical exact (RCLike.nonneg_iff.mp (hW.diag_nonneg (i := i))).1
    simp only [noiseLinkMatrix_apply, ↓reduceIte, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, him, neg_zero, mul_zero, sub_zero]
    exact mul_nonneg hWii_nn (mul_nonneg (hnet.sigmaRelay_pos i).le (sq_nonneg _))
  have hsXi_nn : 0 ≤ sXi net gamma W := by
    have hlog_le : Real.log rho ≤ 0 := Real.log_nonpos hrho0.le hrho1
    rw [hRbar0, Matrix.trace_zero, hdelta0, mul_zero] at hmargin
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : 2 * Real.log rho ≤ 0) hlam0]
  rw [sXi_eq, hFG_zero, Complex.zero_re, mul_zero, add_zero] at hsXi_nn
  linarith [hnet.sigmaDest_pos]

/-- **Section IV Bernstein safe approximation theorem**: every feasible tuple `(W, λ, δ)` of
Problem `(20)` satisfies `Pr_{(x, y) ~ CN(0, I)^2}{fQuad(W, x, y) ≥ 0} ≤ ρ`. -/
theorem IsB2Feasible.safe_of_admissible {L : ℕ} {net : RelayNetwork L} (hnet : net.Admissible)
    {gamma rho : ℝ} (hgamma : 0 < gamma) (hrho0 : 0 < rho) (hrho1 : rho ≤ 1)
    {W : Matrix (Fin L) (Fin L) ℂ} {lam delta : ℝ}
    (hfeas : IsB2Feasible net gamma rho W lam delta) :
    (channelPerturbMeasure L).real {p | 0 ≤ fQuad net gamma W p.1 p.2} ≤ rho := by
  have hd_pos : 0 < delta := hfeas.delta_pos hnet hgamma hrho0 hrho1
  rcases hfeas with ⟨hW, hlam0, hpsd, hdelta, hmargin⟩
  let A : Matrix (PerturbIdx L) (PerturbIdx L) ℝ := -b2MatRBar net gamma W
  let a : EuclideanSpace ℝ (PerturbIdx L) := -vXi net gamma W
  let t : ℝ := sXi net gamma W
  have hA : A.IsHermitian := (b2MatRBar_isHermitian net gamma W).neg
  have hlam : (lam • (1 : Matrix (PerturbIdx L) (PerturbIdx L) ℝ) - A).PosSemidef := by
    simpa [A, sub_neg_eq_add] using hpsd
  have hdelta' : Real.sqrt ((A * A).trace + ‖a‖ ^ 2 / 2) ≤ delta := by
    simpa [A, a, neg_mul_neg, norm_neg] using hdelta
  have ht : A.trace + 2 * Real.sqrt (Real.log (1 / rho)) * delta - 2 * Real.log rho * lam ≤ t := by
    rw [show A.trace = -(b2MatRBar net gamma W).trace from Matrix.trace_neg _]; linarith
  let S : Set (EuclideanSpace ℝ (PerturbIdx L)) := {ξ | t ≤ ⟪ξ, A.toEuclideanLin ξ⟫_ℝ + ⟪a, ξ⟫_ℝ}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const
    (((Continuous.inner continuous_id A.toEuclideanLin.toContinuousLinearMap.continuous).add
      (continuous_const.inner continuous_id)).measurable)
  have hpre : {p : (Fin L → ℂ) × (Fin L → ℂ) | 0 ≤ fQuad net gamma W p.1 p.2} =
      perturbToReal L ⁻¹' S := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, A, a, t,
      fQuad_eq_neg_b2Quad net gamma hW.isHermitian p.1 p.2, map_neg, LinearMap.neg_apply,
      inner_neg_right, inner_neg_left]; constructor <;> intro h <;> linarith
  have hlaw := hasLaw_perturbToReal L
  have hmeas_eq : (channelPerturbMeasure L).real (perturbToReal L ⁻¹' S) =
      (stdGaussian (EuclideanSpace ℝ (PerturbIdx L))).real S := by
    rw [measureReal_def, measureReal_def, ← hlaw.map_eq,
      Measure.map_apply_of_aemeasurable hlaw.aemeasurable hS_meas]
  rw [hpre, hmeas_eq]
  exact ProbabilityTheory.measureReal_quadForm_add_inner_ge_quantile_le
    hA a hrho0 hrho1 hlam0 hlam hdelta' (Or.inl hd_pos) ht

/-! ### 6. Concrete non-vacuity witness on an admissible relay network -/

/-- Concrete admissible single-relay network witnessing non-vacuity of `IsB2Feasible`. -/
def unitRelayNetwork : RelayNetwork 1 :=
  ⟨2, fun _ ↦ 1, fun _ ↦ 1, 1 / 10, 1 / 10, fun _ ↦ 1 / 4, 1 / 4⟩

/-- `unitRelayNetwork` satisfies `RelayNetwork.Admissible`. -/
theorem unitRelayNetwork_admissible : unitRelayNetwork.Admissible := by
  rw [RelayNetwork.admissible_iff]; exact ⟨by norm_num [unitRelayNetwork],
    by norm_num [unitRelayNetwork], by norm_num [unitRelayNetwork],
    fun _ ↦ by norm_num [unitRelayNetwork], by norm_num [unitRelayNetwork]⟩

/-- Concrete feasibility of `(W, λ, δ) = (10 • 1, 1, 3)` for `unitRelayNetwork` at `γ = 1` and
`ρ = 1 / 2`. -/
theorem unitRelayNetwork_isB2Feasible :
    IsB2Feasible unitRelayNetwork 1 (1 / 2) ((10 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 1 3 := by
  have hW_psd : ((10 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
    rw [show ((10 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) =
      Matrix.diagonal fun _ ↦ (10 : ℂ) by ext i j; fin_cases i; fin_cases j; simp]
    exact Matrix.PosSemidef.diagonal fun _ ↦ by norm_num
  have hR_val (p q : PerturbIdx 1) :
      b2MatRBar unitRelayNetwork 1 ((10 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) p q =
        match p, q with
        | Sum.inl (Sum.inl 0), Sum.inl (Sum.inl 0) => 1 / 10
        | Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 0) => 1 / 10
        | Sum.inl (Sum.inl 0), Sum.inr (Sum.inl 0) => 1 / 5
        | Sum.inr (Sum.inl 0), Sum.inl (Sum.inl 0) => 1 / 5
        | Sum.inr (Sum.inl 0), Sum.inr (Sum.inl 0) => 7 / 80
        | Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 0) => 7 / 80
        | _, _ => 0 := by
    rw [b2MatRBar_eq_b2MatR unitRelayNetwork 1 hW_psd.isHermitian]
    rcases p with (i | i) | (i | i) <;> rcases q with (j | j) | (j | j) <;>
      fin_cases i <;> fin_cases j <;>
      simp [b2MatR, b2MatK1, b2MatK2, b2MatK3, b2MatK4_1, b2MatK4_2, b2NominalFMat, b2NominalGMat,
        unitRelayNetwork, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply] <;> norm_num
  have hv_val (p : PerturbIdx 1) :
      vXi unitRelayNetwork 1 ((10 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) p =
        match p with
        | Sum.inl (Sum.inl 0) => √2 * 2 | Sum.inr (Sum.inl 0) => √2 * (7 / 4) | _ => 0 := by
    rcases p with (i | i) | (i | i) <;> fin_cases i <;>
      simp [vXi, b2NominalFMat, b2NominalGMat, unitRelayNetwork, Matrix.mulVec, dotProduct,
        Matrix.vecMulVec_apply] <;> ring
  refine ⟨hW_psd, by norm_num, ?_, ?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨by
      rw [one_smul]; exact Matrix.isHermitian_one.add (b2MatRBar_isHermitian _ _ _), fun z ↦ ?_⟩
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
      Matrix.add_apply, one_smul, Matrix.one_apply, hR_val]; norm_num
    nlinarith [sq_nonneg (z (Sum.inl (Sum.inl 0)) + z (Sum.inr (Sum.inl 0))),
      sq_nonneg (z (Sum.inl (Sum.inl 0))), sq_nonneg (z (Sum.inl (Sum.inr 0))),
      sq_nonneg (z (Sum.inr (Sum.inl 0))), sq_nonneg (z (Sum.inr (Sum.inr 0)))]
  · rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
    have htr2 : (b2MatRBar unitRelayNetwork 1 ((10 : ℂ) • 1) *
        b2MatRBar unitRelayNetwork 1 ((10 : ℂ) • 1)).trace ≤ 1 / 5 := by
      rw [(b2MatRBar_isHermitian _ _ _).trace_mul_self_eq_sum_sq]
      simp only [Fintype.sum_sum_type, Fin.sum_univ_one, hR_val]; norm_num
    have hvn : ‖vXi unitRelayNetwork 1 ((10 : ℂ) • 1)‖ ^ 2 ≤ 15 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [Fintype.sum_sum_type, Fin.sum_univ_one, hv_val, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    linarith
  · have htr1 : (b2MatRBar unitRelayNetwork 1 ((10 : ℂ) • 1)).trace = 3 / 8 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type, Fin.sum_univ_one, hR_val]
      norm_num
    have hsXi : sXi unitRelayNetwork 1 ((10 : ℂ) • 1) = 69 / 4 := by
      rw [sXi_eq]
      simp [unitRelayNetwork, noiseLinkMatrix_apply, b2NominalFMat_apply, b2NominalGMat_apply]
      norm_num
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)]
    have hsqrt_le : Real.sqrt (Real.log (1 / (1 / 2 : ℝ))) ≤ 1 := by
      rw [show (1 / (1 / 2 : ℝ)) = 2 by norm_num, Real.sqrt_le_one]; exact hlog2_le
    have hlog_half : -1 ≤ Real.log (1 / 2 : ℝ) := by rw [one_div, Real.log_inv]; linarith
    rw [htr1, hsXi]; nlinarith

/-- Non-vacuity and safety bundle on an admissible relay network: there exists an admissible
`net : RelayNetwork 1` and `(W, λ, δ)` satisfying `IsB2Feasible net 1 (1 / 2) W lam delta` with
`0 < δ` and guaranteed quadratic outage probability `≤ 1 / 2`. -/
theorem exists_admissible_isB2Feasible :
    ∃ (net : RelayNetwork 1) (W : Matrix (Fin 1) (Fin 1) ℂ) (lam delta : ℝ),
      net.Admissible ∧ IsB2Feasible net 1 (1 / 2) W lam delta ∧ 0 < delta ∧
        (channelPerturbMeasure 1).real {p | 0 ≤ fQuad net 1 W p.1 p.2} ≤ 1 / 2 :=
  ⟨unitRelayNetwork, (10 : ℂ) • 1, 1, 3, unitRelayNetwork_admissible,
    unitRelayNetwork_isB2Feasible,
    unitRelayNetwork_isB2Feasible.delta_pos unitRelayNetwork_admissible
      zero_lt_one (by norm_num) (by norm_num),
    unitRelayNetwork_isB2Feasible.safe_of_admissible unitRelayNetwork_admissible
      zero_lt_one (by norm_num) (by norm_num)⟩

end Papers.arxiv_2101_06907

end
