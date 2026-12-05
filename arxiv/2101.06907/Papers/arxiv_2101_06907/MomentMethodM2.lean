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

public import Papers.arxiv_2101_06907.BernsteinMethod
public import Papers.arxiv_2101_06907.MomentTheorem
public import Papers.arxiv_2101_06907.SystemModel
public import Papers.arxiv_2101_06907.TwoHopBasis

/-!
# Second-Order Moment Inequality Method for Quadratically Truncated Relay Outage

Section III.B (`\label{sec:3}`, Problem `(18)` `\label{main2_quad}`, Table II
`\label{tab:summary1}`)
of `arXiv:2101.06907v1`: quadratically truncated channel-perturbation matrix `M2Matrix` matching
`M_{quad}(x, y)`, orthonormal two-hop chaos basis expansion (`m2CoeffC`, `m2CoeffD`), exact
vectorized covariance matrix `U2Matrix` versus Table II's 9-term diagonal formula `U2TableMatrix`,
second-order moment SDR feasibility `IsM2Feasible`, automatic strict positivity `0 < a_0(W)`,
safe tractable approximation of `Pr(f_{quad}(W, x, y) ≥ 0) ≤ ρ`, and concrete non-vacuity on an
admissible two-relay complex-channel network.

## Main declarations

* `Papers.«arxiv-2101.06907».M2Matrix`, `Papers.«arxiv-2101.06907».M2Matrix_diag_eq`,
  `Papers.«arxiv-2101.06907».M2Matrix_offDiag_eq`, `Papers.«arxiv-2101.06907».M2Matrix_isHermitian`,
  `Papers.«arxiv-2101.06907».fQuad_eq_m2`.
* `Papers.«arxiv-2101.06907».m2CoeffC`, `Papers.«arxiv-2101.06907».m2DiagMode`,
  `Papers.«arxiv-2101.06907».m2CoeffD`, `Papers.«arxiv-2101.06907».m2OffDiagMode`,
  `Papers.«arxiv-2101.06907».M2Matrix_diag_eq_sum_twoHopBasis`,
  `Papers.«arxiv-2101.06907».M2Matrix_offDiag_eq_sum_twoHopBasis`.
* `Papers.«arxiv-2101.06907».U2TableMatrix`, `Papers.«arxiv-2101.06907».U2Matrix`,
  `Papers.«arxiv-2101.06907».matrixMomCov_M2Matrix_eq`,
  `Papers.«arxiv-2101.06907».U2Matrix_posSemidef`,
  `Papers.«arxiv-2101.06907».U2Matrix_sub_U2TableMatrix_apply`.
* `Papers.«arxiv-2101.06907».IsM2Feasible`, `Papers.«arxiv-2101.06907».isM2Feasible_def`,
  `Papers.«arxiv-2101.06907».integral_norm_sq_m2_eq`,
  `Papers.«arxiv-2101.06907».IsM2Feasible.a0Coeff_pos`,
  `Papers.«arxiv-2101.06907».IsM2Feasible.safe_of_admissible`,
  `Papers.«arxiv-2101.06907».sampleRelayNetwork_isM2Feasible`,
  `Papers.«arxiv-2101.06907».exists_admissible_isM2Feasible`.

## Source correspondence

* `Outage_Constrained_BF.tex` (`\label{sec:3}` Section III.B,
  `\label{2nd-chance}`, `\label{main2_quad}`, `\label{tab:summary1}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06907

open MeasureTheory MvPolynomial ProbabilityTheory Real
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder
open scoped Matrix.Norms.Frobenius NNReal

/-! ### 1. Quadratic perturbation matrix `M_{quad}(x, y)` and bridge to `fQuad` -/

/-- Quadratically truncated channel-perturbation matrix `M_{quad}(x, y)` (`\label{sec:3}`,
`\label{tab:summary1}`): degree-`1` and degree-`2` perturbation terms of
`noiseLinkQuad net y - (P_t / γ) • signalLinkQuad net x y`. -/
def M2Matrix {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (x y : Fin L → ℂ) :
    Matrix (Fin L) (Fin L) ℂ :=
  (noiseLinkQuad net y - noiseLinkMatrix net 0) -
    ((net.Pt / gamma : ℝ) : ℂ) • (signalLinkQuad net x y - signalLinkMatrix net 0 0)

/-- Diagonal entry `M_{quad}(x, y)_{(i, i)}` matching Table II (`\label{tab:summary1}`). -/
theorem M2Matrix_diag_eq {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (x y : Fin L → ℂ)
    (i : Fin L) :
    M2Matrix net gamma x y i i =
      (net.eta : ℂ) * (net.sigmaRelay i : ℂ) *
          (y i * star (net.gBar i) + net.gBar i * star (y i)) +
        (net.eta : ℂ) ^ 2 * (net.sigmaRelay i : ℂ) * (y i * star (y i)) -
        ((net.Pt / gamma : ℝ) : ℂ) *
          ((net.eta : ℂ) * net.fBar i * star (net.fBar i) *
              (star (y i) * net.gBar i + star (net.gBar i) * y i) +
            (net.eps : ℂ) * net.gBar i * star (net.gBar i) *
              (x i * star (net.fBar i) + net.fBar i * star (x i)) +
            (net.eta : ℂ) ^ 2 * net.fBar i * star (net.fBar i) * (y i * star (y i)) +
            (net.eps : ℂ) ^ 2 * net.gBar i * star (net.gBar i) * (x i * star (x i)) +
            (net.eps : ℂ) * (net.eta : ℂ) *
              (x i * star (net.fBar i) + net.fBar i * star (x i)) *
              (star (y i) * net.gBar i + star (net.gBar i) * y i)) := by
  simp only [M2Matrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, noiseLinkQuad_apply,
    noiseLinkMatrix_apply, signalLinkQuad_apply, signalLinkMatrix_apply, actualChannelF_apply,
    actualChannelG_apply, Pi.zero_apply, mul_zero, add_zero, ↓reduceIte]
  push_cast; ring

/-- Off-diagonal entry `M_{quad}(x, y)_{(k, ℓ)}` (`k ≠ ℓ`) matching Table II
(`\label{tab:summary1}`). -/
theorem M2Matrix_offDiag_eq {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (x y : Fin L → ℂ)
    {k ℓ : Fin L} (hkl : k ≠ ℓ) :
    M2Matrix net gamma x y k ℓ =
      -((net.Pt / gamma : ℝ) : ℂ) *
        ((net.eta : ℂ) * net.fBar k * star (net.fBar ℓ) *
            (star (y k) * net.gBar ℓ + star (net.gBar k) * y ℓ) +
          (net.eps : ℂ) * star (net.gBar k) * net.gBar ℓ *
            (x k * star (net.fBar ℓ) + net.fBar k * star (x ℓ)) +
          (net.eta : ℂ) ^ 2 * net.fBar k * star (net.fBar ℓ) * (star (y k) * y ℓ) +
          (net.eps : ℂ) ^ 2 * star (net.gBar k) * net.gBar ℓ * (x k * star (x ℓ)) +
          (net.eps : ℂ) * (net.eta : ℂ) *
            (x k * star (net.fBar ℓ) + net.fBar k * star (x ℓ)) *
            (star (y k) * net.gBar ℓ + star (net.gBar k) * y ℓ)) := by
  simp only [M2Matrix, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, noiseLinkQuad_apply,
    noiseLinkMatrix_apply, signalLinkQuad_apply, signalLinkMatrix_apply, actualChannelF_apply,
    actualChannelG_apply, Pi.zero_apply, mul_zero, add_zero, hkl, ↓reduceIte]
  push_cast; ring

/-- `M_{quad}(x, y)` is Hermitian for all channel perturbations `(x, y)`. -/
theorem M2Matrix_isHermitian {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (x y : Fin L → ℂ) :
    (M2Matrix net gamma x y).IsHermitian := by
  ext i j
  simp only [M2Matrix, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, noiseLinkQuad_apply, noiseLinkMatrix_apply, signalLinkQuad_apply,
    signalLinkMatrix_apply, actualChannelF_apply, actualChannelG_apply, Pi.zero_apply,
    mul_zero, add_zero]
  by_cases hij : j = i
  · subst hij
    simp only [↓reduceIte, Complex.star_def, map_sub, map_add, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
    push_cast; ring
  · have hij' : i ≠ j := Ne.symm hij
    simp only [hij, hij', ↓reduceIte, Complex.star_def, map_sub, map_add, map_mul, map_zero,
      RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
    push_cast; ring

/-- Exact Section III.B identity `f_{quad}(W, x, y) = Re ⟪W, M_{quad}(x, y)⟫_F - a_0(W)`. -/
theorem fQuad_eq_m2 {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) (x y : Fin L → ℂ) :
    fQuad net gamma W x y = (⟪W, M2Matrix net gamma x y⟫_ℂ).re - a0Coeff net gamma W := by
  simpa only [M2Matrix] using fQuad_eq_sub_a0Coeff net gamma W x y

private lemma im_frobenius_inner_eq_zero_of_isHermitian {L : ℕ}
    {W M : Matrix (Fin L) (Fin L) ℂ} (hW : W.IsHermitian) (hM : M.IsHermitian) :
    (⟪W, M⟫_ℂ).im = 0 := by
  have hconj : star (⟪W, M⟫_ℂ) = ⟪W, M⟫_ℂ := by
    simp only [Matrix.frobenius_inner_eq_sum_conj_mul, RCLike.star_def, map_sum, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hw : W j i = starRingEnd ℂ (W i j) := by
      simpa [Matrix.conjTranspose_apply, RCLike.star_def] using (congrFun (congrFun hW j) i).symm
    have hm : starRingEnd ℂ (M j i) = M i j := by
      simpa [Matrix.conjTranspose_apply, RCLike.star_def] using congrFun (congrFun hM i) j
    rw [hw, hm]
  have him := congrArg Complex.im hconj
  rw [Complex.star_def, Complex.conj_im] at him; linarith

/-! ### 2. Orthonormal two-hop basis decomposition (`m2CoeffC`, `m2CoeffD`) -/

/-- Diagonal chaos-expansion coefficients `C_1(i), …, C_9(i)` (`0..8`, matching `\label{sec:3}`
lines 442–450) together with the two centered quadratic diagonal coefficients (`9..10` for
`‖y_i‖^2 - 1` and `‖x_i‖^2 - 1`). -/
def m2CoeffC {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) : Fin 11 → Fin L → ℂ
  | ⟨0, _⟩, i => (net.eta : ℂ) * (net.sigmaRelay i : ℂ) * net.gBar i -
      ((net.Pt / gamma : ℝ) : ℂ) * (net.eta : ℂ) * ((‖net.fBar i‖ ^ 2 : ℝ) : ℂ) * net.gBar i
  | ⟨1, _⟩, i => (net.eta : ℂ) * (net.sigmaRelay i : ℂ) * star (net.gBar i) -
      ((net.Pt / gamma : ℝ) : ℂ) * (net.eta : ℂ) * ((‖net.fBar i‖ ^ 2 : ℝ) : ℂ) * star (net.gBar i)
  | ⟨2, _⟩, i => -((net.Pt / gamma : ℝ) : ℂ) * (net.eps : ℂ) * ((‖net.gBar i‖ ^ 2 : ℝ) : ℂ) *
      star (net.fBar i)
  | ⟨3, _⟩, i => -((net.Pt / gamma : ℝ) : ℂ) * (net.eps : ℂ) * ((‖net.gBar i‖ ^ 2 : ℝ) : ℂ) *
      net.fBar i
  | ⟨4, _⟩, i => -((net.Pt / gamma : ℝ) : ℂ) * (net.eps : ℂ) * (net.eta : ℂ) * star (net.fBar i) *
      net.gBar i
  | ⟨5, _⟩, i => -((net.Pt / gamma : ℝ) : ℂ) * (net.eps : ℂ) * (net.eta : ℂ) * star (net.fBar i) *
      star (net.gBar i)
  | ⟨6, _⟩, i => -((net.Pt / gamma : ℝ) : ℂ) * (net.eps : ℂ) * (net.eta : ℂ) * net.fBar i *
      net.gBar i
  | ⟨7, _⟩, i => -((net.Pt / gamma : ℝ) : ℂ) * (net.eps : ℂ) * (net.eta : ℂ) * net.fBar i *
      star (net.gBar i)
  | ⟨8, _⟩, i => (net.eta : ℂ) ^ 2 * (net.sigmaRelay i : ℂ) -
      ((net.Pt / gamma : ℝ) : ℂ) * ((net.eta : ℂ) ^ 2 * ((‖net.fBar i‖ ^ 2 : ℝ) : ℂ) +
        (net.eps : ℂ) ^ 2 * ((‖net.gBar i‖ ^ 2 : ℝ) : ℂ))
  | ⟨9, _⟩, i => (net.eta : ℂ) ^ 2 * (net.sigmaRelay i : ℂ) -
      ((net.Pt / gamma : ℝ) : ℂ) * (net.eta : ℂ) ^ 2 * ((‖net.fBar i‖ ^ 2 : ℝ) : ℂ)
  | ⟨10, _⟩, i => -((net.Pt / gamma : ℝ) : ℂ) * (net.eps : ℂ) ^ 2 * ((‖net.gBar i‖ ^ 2 : ℝ) : ℂ)

/-- Orthonormal two-hop basis modes indexed by `Fin 11` for diagonal entry `(i, i)` of
`M_{quad}(x, y)`. -/
def m2DiagMode {L : ℕ} (i : Fin L) : Fin 11 → HopBasisIdx L × HopBasisIdx L
  | ⟨0, _⟩ => (.const, .conj i)
  | ⟨1, _⟩ => (.const, .lin i)
  | ⟨2, _⟩ => (.lin i, .const)
  | ⟨3, _⟩ => (.conj i, .const)
  | ⟨4, _⟩ => (.lin i, .conj i)
  | ⟨5, _⟩ => (.lin i, .lin i)
  | ⟨6, _⟩ => (.conj i, .conj i)
  | ⟨7, _⟩ => (.conj i, .lin i)
  | ⟨8, _⟩ => (.const, .const)
  | ⟨9, _⟩ => (.const, .quadDiag i)
  | ⟨10, _⟩ => (.quadDiag i, .const)

/-- Off-diagonal chaos-expansion coefficients `D_1(k, ℓ), …, D_{10}(k, ℓ)` (`0..9`, matching
`\label{sec:3}` lines 458–467). -/
def m2CoeffD {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) : Fin 10 → Fin L → Fin L → ℂ
  | ⟨0, _⟩, k, ℓ =>
      -((net.Pt / gamma : ℝ) : ℂ) * (net.eta : ℂ) * net.fBar k * star (net.fBar ℓ) * net.gBar ℓ
  | ⟨1, _⟩, k, ℓ => -((net.Pt / gamma : ℝ) : ℂ) * (net.eta : ℂ) * net.fBar k *
      star (net.fBar ℓ) * star (net.gBar k)
  | ⟨2, _⟩, k, ℓ => -((net.Pt / gamma : ℝ) : ℂ) * (net.eps : ℂ) * star (net.gBar k) *
      net.gBar ℓ * star (net.fBar ℓ)
  | ⟨3, _⟩, k, ℓ =>
      -((net.Pt / gamma : ℝ) : ℂ) * (net.eps : ℂ) * star (net.gBar k) * net.gBar ℓ * net.fBar k
  | ⟨4, _⟩, _, ℓ =>
      -((net.Pt / gamma : ℝ) : ℂ) * (net.eps : ℂ) * (net.eta : ℂ) * star (net.fBar ℓ) * net.gBar ℓ
  | ⟨5, _⟩, k, ℓ => -((net.Pt / gamma : ℝ) : ℂ) * (net.eps : ℂ) * (net.eta : ℂ) *
      star (net.fBar ℓ) * star (net.gBar k)
  | ⟨6, _⟩, k, ℓ =>
      -((net.Pt / gamma : ℝ) : ℂ) * (net.eps : ℂ) * (net.eta : ℂ) * net.fBar k * net.gBar ℓ
  | ⟨7, _⟩, k, _ =>
      -((net.Pt / gamma : ℝ) : ℂ) * (net.eps : ℂ) * (net.eta : ℂ) * net.fBar k * star (net.gBar k)
  | ⟨8, _⟩, k, ℓ =>
      -((net.Pt / gamma : ℝ) : ℂ) * (net.eta : ℂ) ^ 2 * net.fBar k * star (net.fBar ℓ)
  | ⟨9, _⟩, k, ℓ =>
      -((net.Pt / gamma : ℝ) : ℂ) * (net.eps : ℂ) ^ 2 * star (net.gBar k) * net.gBar ℓ

/-- Orthonormal two-hop basis modes indexed by `Fin 10` for off-diagonal entry `(k, ℓ)` (`k ≠ ℓ`)
of `M_{quad}(x, y)`. -/
def m2OffDiagMode {L : ℕ} {k ℓ : Fin L} (hkl : k ≠ ℓ) : Fin 10 → HopBasisIdx L × HopBasisIdx L
  | ⟨0, _⟩ => (.const, .conj k)
  | ⟨1, _⟩ => (.const, .lin ℓ)
  | ⟨2, _⟩ => (.lin k, .const)
  | ⟨3, _⟩ => (.conj ℓ, .const)
  | ⟨4, _⟩ => (.lin k, .conj k)
  | ⟨5, _⟩ => (.lin k, .lin ℓ)
  | ⟨6, _⟩ => (.conj ℓ, .conj k)
  | ⟨7, _⟩ => (.conj ℓ, .lin ℓ)
  | ⟨8, _⟩ => (.const, .quadOff ⟨(ℓ, k), hkl.symm⟩)
  | ⟨9, _⟩ => (.quadOff ⟨(k, ℓ), hkl⟩, .const)

private lemma norm_sq_cast_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma sum_fin10 {M : Type*} [AddCommMonoid M] (f : Fin 10 → M) :
    ∑ n : Fin 10, f n = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl

private lemma sum_fin11 {M : Type*} [AddCommMonoid M] (f : Fin 11 → M) :
    ∑ m : Fin 11, f m = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]; rfl

/-- Expansion of diagonal entry `M_{quad}(x, y)_{(i, i)}` in the 11 orthonormal `twoHopBasis`
modes `m2DiagMode i`. -/
theorem M2Matrix_diag_eq_sum_twoHopBasis {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (p : (Fin L → ℂ) × (Fin L → ℂ)) (i : Fin L) :
    M2Matrix net gamma p.1 p.2 i i =
      ∑ m : Fin 11, m2CoeffC net gamma m i * twoHopBasis (m2DiagMode i m) p := by
  rw [M2Matrix_diag_eq, sum_fin11]
  simp only [m2CoeffC, m2DiagMode, twoHopBasis_apply, hopBasis_const, hopBasis_lin, hopBasis_conj,
    hopBasis_quadDiag, Complex.ofReal_sub, Complex.ofReal_one, norm_sq_cast_eq_mul_star]
  ring

/-- Expansion of off-diagonal entry `M_{quad}(x, y)_{(k, ℓ)}` (`k ≠ ℓ`) in the 10 orthonormal
`twoHopBasis` modes `m2OffDiagMode hkl`. -/
theorem M2Matrix_offDiag_eq_sum_twoHopBasis {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (p : (Fin L → ℂ) × (Fin L → ℂ)) {k ℓ : Fin L} (hkl : k ≠ ℓ) :
    M2Matrix net gamma p.1 p.2 k ℓ =
      ∑ n : Fin 10, m2CoeffD net gamma n k ℓ * twoHopBasis (m2OffDiagMode hkl n) p := by
  rw [M2Matrix_offDiag_eq net gamma p.1 p.2 hkl, sum_fin10]
  simp only [m2CoeffD, m2OffDiagMode, twoHopBasis_apply, hopBasis_const, hopBasis_lin,
    hopBasis_conj, hopBasis_quadOff]
  ring

/-! ### 3. Covariance matrices `U2TableMatrix` vs `U2Matrix` -/

/-- Shared 9-branch entrywise builder for `U^{quad}` (`\label{tab:summary1}`), parameterized by
the diagonal variance sum `diagSum i` on `i = j = k = ℓ`. -/
def u2EntryWithDiag {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (diagSum : Fin L → ℂ) (ij kl : Fin L × Fin L) : ℂ :=
  let i := ij.1; let j := ij.2; let k := kl.1; let ℓ := kl.2
  if i = j ∧ k = ℓ ∧ i = k then diagSum i
  else if i = j ∧ k = ℓ ∧ i ≠ k then m2CoeffC net gamma 8 i * star (m2CoeffC net gamma 8 k)
  else if i = j ∧ k ≠ ℓ ∧ i = k then
    m2CoeffC net gamma 0 i * star (m2CoeffD net gamma 0 i ℓ) +
      m2CoeffC net gamma 2 i * star (m2CoeffD net gamma 2 i ℓ) +
      m2CoeffC net gamma 4 i * star (m2CoeffD net gamma 4 i ℓ)
  else if i = j ∧ k ≠ ℓ ∧ i = ℓ then
    m2CoeffC net gamma 1 i * star (m2CoeffD net gamma 1 k i) +
      m2CoeffC net gamma 3 i * star (m2CoeffD net gamma 3 k i) +
      m2CoeffC net gamma 7 i * star (m2CoeffD net gamma 7 k i)
  else if i ≠ j ∧ k = ℓ ∧ i = k then
    m2CoeffD net gamma 0 i j * star (m2CoeffC net gamma 0 i) +
      m2CoeffD net gamma 2 i j * star (m2CoeffC net gamma 2 i) +
      m2CoeffD net gamma 4 i j * star (m2CoeffC net gamma 4 i)
  else if i ≠ j ∧ k = ℓ ∧ j = k then
    m2CoeffD net gamma 1 i j * star (m2CoeffC net gamma 1 j) +
      m2CoeffD net gamma 3 i j * star (m2CoeffC net gamma 3 j) +
      m2CoeffD net gamma 7 i j * star (m2CoeffC net gamma 7 j)
  else if i ≠ j ∧ k ≠ ℓ ∧ i = k ∧ j = ℓ then
    ∑ n : Fin 10, m2CoeffD net gamma n i j * star (m2CoeffD net gamma n i j)
  else if i ≠ j ∧ k ≠ ℓ ∧ i = k ∧ j ≠ ℓ then
    m2CoeffD net gamma 0 k j * star (m2CoeffD net gamma 0 k ℓ) +
      m2CoeffD net gamma 2 k j * star (m2CoeffD net gamma 2 k ℓ) +
      m2CoeffD net gamma 4 k j * star (m2CoeffD net gamma 4 k ℓ)
  else if i ≠ j ∧ k ≠ ℓ ∧ i ≠ k ∧ j = ℓ then
    m2CoeffD net gamma 1 i ℓ * star (m2CoeffD net gamma 1 k ℓ) +
      m2CoeffD net gamma 3 i ℓ * star (m2CoeffD net gamma 3 k ℓ) +
      m2CoeffD net gamma 7 i ℓ * star (m2CoeffD net gamma 7 k ℓ)
  else 0

/-- Table II (`\label{tab:summary1}`) formula for `U^{quad}` with the 9-term sum
`∑_{m=1}^9 C_m(i) C_m(i)^*` on `i = j = k = ℓ`. -/
def U2TableMatrix {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) :
    Matrix (Fin L × Fin L) (Fin L × Fin L) ℂ :=
  Matrix.of (u2EntryWithDiag net gamma fun i ↦ ∑ m : Fin 9,
    m2CoeffC net gamma (Fin.castAdd 2 m) i * star (m2CoeffC net gamma (Fin.castAdd 2 m) i))

/-- Exact vectorized covariance matrix
`U_{quad} = 𝔼[vec(M_{quad}(x, y)) vec(M_{quad}(x, y))^H]` (`\label{sec:3}`), including all 11
orthonormal diagonal modes on `i = j = k = ℓ`. -/
def U2Matrix {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) :
    Matrix (Fin L × Fin L) (Fin L × Fin L) ℂ :=
  Matrix.of (u2EntryWithDiag net gamma fun i ↦
    ∑ m : Fin 11, m2CoeffC net gamma m i * star (m2CoeffC net gamma m i))

/-- Exact identity `𝔼[vec(M_{quad}(p)) vec(M_{quad}(p))^H] = U2Matrix net gamma`. -/
theorem matrixMomCov_M2Matrix_eq {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) :
    matrixMomCov (fun p ↦ M2Matrix net gamma p.1 p.2) = U2Matrix net gamma := by
  ext ⟨i, j⟩ ⟨k, ℓ⟩; rw [matrixMomCov_apply]
  by_cases hij : i = j <;> by_cases hkl : k = ℓ
  · subst hij; subst hkl
    simp_rw [M2Matrix_diag_eq_sum_twoHopBasis]
    rw [integral_sum_twoHopBasis_mul_conj, sum_fin11]
    simp only [sum_fin11, m2DiagMode, Prod.mk.injEq, HopBasisIdx.lin.injEq, HopBasisIdx.conj.injEq,
      HopBasisIdx.quadDiag.injEq, reduceCtorEq, false_and, and_false, true_and, and_true,
      ↓reduceIte, add_zero, zero_add]
    by_cases hik : i = k
    · subst hik; simp [U2Matrix, u2EntryWithDiag, sum_fin11]
    · simp [U2Matrix, u2EntryWithDiag, hik]
  · subst hij
    have hpt : (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦
        M2Matrix net gamma p.1 p.2 i i * star (M2Matrix net gamma p.1 p.2 k ℓ)) =
        fun p ↦ (∑ m : Fin 11, m2CoeffC net gamma m i * twoHopBasis (m2DiagMode i m) p) *
          star (∑ n : Fin 10, m2CoeffD net gamma n k ℓ * twoHopBasis (m2OffDiagMode hkl n) p) := by
      ext p; rw [M2Matrix_diag_eq_sum_twoHopBasis, M2Matrix_offDiag_eq_sum_twoHopBasis _ _ _ hkl]
    rw [hpt, integral_sum_twoHopBasis_mul_conj, sum_fin11]
    simp only [sum_fin10, m2DiagMode, m2OffDiagMode, Prod.mk.injEq, HopBasisIdx.lin.injEq,
      HopBasisIdx.conj.injEq, reduceCtorEq, false_and, and_false, true_and, and_true, ↓reduceIte,
      add_zero, zero_add]
    by_cases hik : i = k
    · subst hik; simp [U2Matrix, u2EntryWithDiag, hkl]
    · by_cases hil : i = ℓ
      · subst hil; simp [U2Matrix, u2EntryWithDiag, hik, hkl]
      · simp [U2Matrix, u2EntryWithDiag, hkl, hik, hil]
  · subst hkl
    have hpt : (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦
        M2Matrix net gamma p.1 p.2 i j * star (M2Matrix net gamma p.1 p.2 k k)) =
        fun p ↦ (∑ n : Fin 10, m2CoeffD net gamma n i j * twoHopBasis (m2OffDiagMode hij n) p) *
          star (∑ m : Fin 11, m2CoeffC net gamma m k * twoHopBasis (m2DiagMode k m) p) := by
      ext p; rw [M2Matrix_offDiag_eq_sum_twoHopBasis _ _ _ hij, M2Matrix_diag_eq_sum_twoHopBasis]
    rw [hpt, integral_sum_twoHopBasis_mul_conj, sum_fin10]
    simp only [sum_fin11, m2DiagMode, m2OffDiagMode, Prod.mk.injEq, HopBasisIdx.lin.injEq,
      HopBasisIdx.conj.injEq, reduceCtorEq, false_and, and_false, true_and, and_true, ↓reduceIte,
      add_zero, zero_add]
    by_cases hik : i = k
    · subst hik; simp [U2Matrix, u2EntryWithDiag, hij, Ne.symm hij]
    · by_cases hjk : j = k
      · subst hjk; simp [U2Matrix, u2EntryWithDiag, hij]
      · simp [U2Matrix, u2EntryWithDiag, hij, hik, hjk]
  · have hpt : (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦
        M2Matrix net gamma p.1 p.2 i j * star (M2Matrix net gamma p.1 p.2 k ℓ)) =
        fun p ↦ (∑ n : Fin 10, m2CoeffD net gamma n i j * twoHopBasis (m2OffDiagMode hij n) p) *
          star (∑ m : Fin 10, m2CoeffD net gamma m k ℓ * twoHopBasis (m2OffDiagMode hkl m) p) := by
      ext p; rw [M2Matrix_offDiag_eq_sum_twoHopBasis _ _ _ hij,
        M2Matrix_offDiag_eq_sum_twoHopBasis _ _ _ hkl]
    rw [hpt, integral_sum_twoHopBasis_mul_conj, sum_fin10]
    simp only [sum_fin10, m2OffDiagMode, Prod.mk.injEq, HopBasisIdx.lin.injEq,
      HopBasisIdx.conj.injEq, HopBasisIdx.quadOff.injEq, Subtype.mk.injEq, reduceCtorEq,
      false_and, and_false, true_and, and_true, ↓reduceIte, add_zero, zero_add]
    by_cases hik : i = k <;> by_cases hjl : j = ℓ
    · subst hik; subst hjl; simp [U2Matrix, u2EntryWithDiag, hij, sum_fin10]
    · subst hik; simp [U2Matrix, u2EntryWithDiag, hij, hkl, hjl]
    · subst hjl; simp [U2Matrix, u2EntryWithDiag, hij, hkl, hik]
    · simp [U2Matrix, u2EntryWithDiag, hij, hkl, hik, hjl]

/-- Entrywise difference between the exact covariance matrix `U2Matrix` and Table II's
`U2TableMatrix`: zero everywhere except at `(i, i), (i, i)`, where it equals
`‖m2CoeffC net gamma 9 i‖^2 + ‖m2CoeffC net gamma 10 i‖^2`. -/
theorem U2Matrix_sub_U2TableMatrix_apply {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (ij kl : Fin L × Fin L) :
    U2Matrix net gamma ij kl - U2TableMatrix net gamma ij kl =
      if ij.1 = ij.2 ∧ ij = kl then
        ((‖m2CoeffC net gamma 9 ij.1‖ ^ 2 + ‖m2CoeffC net gamma 10 ij.1‖ ^ 2 : ℝ) : ℂ)
      else 0 := by
  rcases ij with ⟨i, j⟩; rcases kl with ⟨k, ℓ⟩
  by_cases hdiag : i = j ∧ (i, j) = (k, ℓ)
  · rcases hdiag with ⟨rfl, hpair⟩; injection hpair with hk hl; subst hk; subst hl
    simp only [U2Matrix, U2TableMatrix, Matrix.of_apply, u2EntryWithDiag, and_self, ↓reduceIte]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have h9 : (∑ m : Fin 9, m2CoeffC net gamma m.castSucc.castSucc i *
        star (m2CoeffC net gamma m.castSucc.castSucc i)) = ∑ m : Fin 9,
          m2CoeffC net gamma (Fin.castAdd 2 m) i *
            star (m2CoeffC net gamma (Fin.castAdd 2 m) i) := Finset.sum_congr rfl fun _ _ ↦ rfl
    have hlast1 : (Fin.last 9).castSucc = (9 : Fin 11) := rfl
    have hlast2 : Fin.last 10 = (10 : Fin 11) := rfl
    rw [h9, hlast1, hlast2, Complex.ofReal_add, norm_sq_cast_eq_mul_star, norm_sq_cast_eq_mul_star]
    ring
  · have hd' : ¬(i = j ∧ k = ℓ ∧ i = k) := by rintro ⟨rfl, rfl, rfl⟩; exact hdiag ⟨rfl, rfl⟩
    simp only [U2Matrix, U2TableMatrix, Matrix.of_apply, u2EntryWithDiag]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd', ite_eq_right_iff.mpr fun h ↦ absurd h hd',
      ite_eq_right_iff.mpr fun h ↦ absurd h hdiag, sub_self]

/-- Diagonal entry formula `U2Matrix net gamma (i, i) (i, i) = ∑ m : Fin 11, C_m(i) C_m(i)^*`. -/
theorem U2Matrix_diag_apply {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (i : Fin L) :
    U2Matrix net gamma (i, i) (i, i) =
      ∑ m : Fin 11, m2CoeffC net gamma m i * star (m2CoeffC net gamma m i) := by
  simp [U2Matrix, u2EntryWithDiag]

/-- Explicit lookup formula for `m2CoeffC net gamma m i` (`0..8` = Table II `C_1..C_9`, `9..10` =
centered `.quadDiag i` modes). -/
theorem m2CoeffC_eq {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (m : Fin 11) (i : Fin L) :
    m2CoeffC net gamma m i =
      let pg : ℂ := ((net.Pt / gamma : ℝ) : ℂ)
      let eps : ℂ := (net.eps : ℂ)
      let eta : ℂ := (net.eta : ℂ)
      let sig : ℂ := (net.sigmaRelay i : ℂ)
      let nf : ℂ := ((‖net.fBar i‖ ^ 2 : ℝ) : ℂ)
      let ng : ℂ := ((‖net.gBar i‖ ^ 2 : ℝ) : ℂ)
      if m = 0 then eta * sig * net.gBar i - pg * eta * nf * net.gBar i
      else if m = 1 then eta * sig * star (net.gBar i) - pg * eta * nf * star (net.gBar i)
      else if m = 2 then -pg * eps * ng * star (net.fBar i)
      else if m = 3 then -pg * eps * ng * net.fBar i
      else if m = 4 then -pg * eps * eta * star (net.fBar i) * net.gBar i
      else if m = 5 then -pg * eps * eta * star (net.fBar i) * star (net.gBar i)
      else if m = 6 then -pg * eps * eta * net.fBar i * net.gBar i
      else if m = 7 then -pg * eps * eta * net.fBar i * star (net.gBar i)
      else if m = 8 then eta ^ 2 * sig - pg * (eta ^ 2 * nf + eps ^ 2 * ng)
      else if m = 9 then eta ^ 2 * sig - pg * eta ^ 2 * nf
      else -pg * eps ^ 2 * ng := by
  fin_cases m <;> rfl

/-- Strict positivity of the missing diagonal variance `(U2Matrix - U2TableMatrix)_{(i,i),(i,i)}`
whenever `net.Admissible`, `0 < gamma`, and `net.gBar i ≠ 0`. -/
theorem U2Matrix_sub_U2TableMatrix_diag_re_pos {L : ℕ} {net : RelayNetwork L}
    (hnet : net.Admissible) {gamma : ℝ} (hgamma : 0 < gamma) {i : Fin L} (hg : net.gBar i ≠ 0) :
    0 < ((U2Matrix net gamma - U2TableMatrix net gamma) (i, i) (i, i)).re := by
  have hsub := congrArg Complex.re (U2Matrix_sub_U2TableMatrix_apply net gamma (i, i) (i, i))
  simp only [↓reduceIte, and_self, Complex.ofReal_re] at hsub
  have hc10_ne : m2CoeffC net gamma 10 i ≠ 0 := by
    dsimp [m2CoeffC]
    have h1 : ((net.Pt / gamma : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos hnet.pt_pos hgamma).ne'
    have h2 : (net.eps : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hnet.eps_pos.ne')
    have h3 : ((‖net.gBar i‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg))
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h1) h2) h3
  have hc10_pos : 0 < ‖m2CoeffC net gamma 10 i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc10_ne)
  simpa only [Matrix.sub_apply] using
    (add_pos_of_nonneg_of_pos (sq_nonneg _) hc10_pos).trans_eq hsub.symm

/-! ### 4. Problem `(18)` (`\label{main2_quad}`) and safe tractable approximation -/

private def m2PolyRe {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (i j : Fin L) :
    MvPolynomial (PerturbIdx L) ℝ :=
  if hij : i = j then sumTwoHopPolyRe Finset.univ (fun m ↦ m2CoeffC net gamma m i) (m2DiagMode i)
  else sumTwoHopPolyRe Finset.univ (fun n ↦ m2CoeffD net gamma n i j) (m2OffDiagMode hij)

private def m2PolyIm {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (i j : Fin L) :
    MvPolynomial (PerturbIdx L) ℝ :=
  if hij : i = j then sumTwoHopPolyIm Finset.univ (fun m ↦ m2CoeffC net gamma m i) (m2DiagMode i)
  else sumTwoHopPolyIm Finset.univ (fun n ↦ m2CoeffD net gamma n i j) (m2OffDiagMode hij)

private lemma m2Matrix_re_eq_eval {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (p : (Fin L → ℂ) × (Fin L → ℂ)) (i j : Fin L) :
    (M2Matrix net gamma p.1 p.2 i j).re =
      MvPolynomial.eval (perturbToReal L p).ofLp (m2PolyRe net gamma i j) := by
  unfold m2PolyRe; split_ifs with hij
  · subst hij; rw [eval_sumTwoHopPolyRe, ← M2Matrix_diag_eq_sum_twoHopBasis]
  · rw [eval_sumTwoHopPolyRe, ← M2Matrix_offDiag_eq_sum_twoHopBasis _ _ _ hij]

private lemma m2Matrix_im_eq_eval {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (p : (Fin L → ℂ) × (Fin L → ℂ)) (i j : Fin L) :
    (M2Matrix net gamma p.1 p.2 i j).im =
      MvPolynomial.eval (perturbToReal L p).ofLp (m2PolyIm net gamma i j) := by
  unfold m2PolyIm; split_ifs with hij
  · subst hij; rw [eval_sumTwoHopPolyIm, ← M2Matrix_diag_eq_sum_twoHopBasis]
  · rw [eval_sumTwoHopPolyIm, ← M2Matrix_offDiag_eq_sum_twoHopBasis _ _ _ hij]

private lemma totalDegree_m2PolyRe_le {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (i j : Fin L) :
    (m2PolyRe net gamma i j).totalDegree ≤ 4 := by
  unfold m2PolyRe; split_ifs with hij <;> exact totalDegree_sumTwoHopPolyRe_le _ _ _

private lemma totalDegree_m2PolyIm_le {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (i j : Fin L) :
    (m2PolyIm net gamma i j).totalDegree ≤ 4 := by
  unfold m2PolyIm; split_ifs with hij <;> exact totalDegree_sumTwoHopPolyIm_le _ _ _

/-- `U2Matrix net gamma` is positive semidefinite for all `net` and `gamma`. -/
theorem U2Matrix_posSemidef {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) :
    (U2Matrix net gamma).PosSemidef := by
  rw [← matrixMomCov_M2Matrix_eq]
  exact (matrixInner_moment_soc_safe (fun p ↦ M2Matrix net gamma p.1 p.2)
    (m2PolyRe net gamma) (m2PolyIm net gamma)
    (m2Matrix_re_eq_eval net gamma) (m2Matrix_im_eq_eval net gamma)
    (totalDegree_m2PolyRe_le net gamma) (totalDegree_m2PolyIm_le net gamma)).1

/-- Exact second-moment identity `𝔼[(Re ⟪W, M_{quad}(x, y)⟫_F)^2] = ‖U_{quad}^{1/2} vec(W)‖_2^2`
for Hermitian `W` (`\label{sec:3}` line 419). -/
theorem integral_norm_sq_m2_eq {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    {W : Matrix (Fin L) (Fin L) ℂ} (hW : W.IsHermitian) :
    ∫ p, ((⟪W, M2Matrix net gamma p.1 p.2⟫_ℂ).re) ^ 2 ∂channelPerturbMeasure L =
      ‖WithLp.toLp 2
        ((CFC.sqrt (U2Matrix net gamma)) *ᵥ (fun ij : Fin L × Fin L ↦ W ij.1 ij.2))‖ ^ 2 := by
  have hWim : ∀ p : (Fin L → ℂ) × (Fin L → ℂ), (⟪W, M2Matrix net gamma p.1 p.2⟫_ℂ).im = 0 :=
    fun p ↦ im_frobenius_inner_eq_zero_of_isHermitian hW (M2Matrix_isHermitian net gamma p.1 p.2)
  have hl2 := ((matrixInner_moment_soc_safe (fun p ↦ M2Matrix net gamma p.1 p.2)
    (m2PolyRe net gamma) (m2PolyIm net gamma)
    (m2Matrix_re_eq_eval net gamma) (m2Matrix_im_eq_eval net gamma)
    (totalDegree_m2PolyRe_le net gamma) (totalDegree_m2PolyIm_le net gamma)).2 W hWim).1
  rw [matrixMomCov_M2Matrix_eq] at hl2
  refine (integral_congr_ae (.of_forall fun p ↦ ?_)).trans hl2
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hWim p]; ring

/-- Feasibility predicate for the second-order moment inequality SDR problem (`\label{main2_quad}`,
Eq. `(18)`): `W ⪰ 0` and `c(ρ) ‖U_{quad}^{1/2} vec(W)‖_2 ≤ a_0(W)`. -/
def IsM2Feasible {L : ℕ} (net : RelayNetwork L) (gamma rho : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) : Prop :=
  W.PosSemidef ∧
    cRho rho *
      ‖WithLp.toLp 2
        ((CFC.sqrt (U2Matrix net gamma)) *ᵥ (fun ij : Fin L × Fin L ↦ W ij.1 ij.2))‖ ≤
      a0Coeff net gamma W

@[simp]
theorem isM2Feasible_def {L : ℕ} (net : RelayNetwork L) (gamma rho : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) :
    IsM2Feasible net gamma rho W ↔
      W.PosSemidef ∧
        cRho rho *
          ‖WithLp.toLp 2
            ((CFC.sqrt (U2Matrix net gamma)) *ᵥ (fun ij : Fin L × Fin L ↦ W ij.1 ij.2))‖ ≤
          a0Coeff net gamma W :=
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

private lemma allFiniteMemLp_sum {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S : Finset α) (f : α → Ω → ℂ)
    (hf : ∀ a ∈ S, AllFiniteMemLp (f a) μ) :
    AllFiniteMemLp (fun ω ↦ ∑ a ∈ S, f a ω) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using allFiniteMemLp_const μ 0
  | insert a S ha ih =>
    have hfn : (fun ω ↦ ∑ x ∈ insert a S, f x ω) = fun ω ↦ f a ω + ∑ x ∈ S, f x ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma allFiniteMemLp_m2Matrix_entry {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (i j : Fin L) :
    AllFiniteMemLp (fun p ↦ M2Matrix net gamma p.1 p.2 i j) (channelPerturbMeasure L) := by
  by_cases hij : i = j
  · subst hij
    simp_rw [M2Matrix_diag_eq_sum_twoHopBasis]
    exact allFiniteMemLp_sum Finset.univ _ fun m _ ↦
      (allFiniteMemLp_const _ _).mul (allFiniteMemLp_twoHopBasis L _)
  · simp_rw [M2Matrix_offDiag_eq_sum_twoHopBasis _ _ _ hij]
    exact allFiniteMemLp_sum Finset.univ _ fun n _ ↦
      (allFiniteMemLp_const _ _).mul (allFiniteMemLp_twoHopBasis L _)

private lemma integral_m2Entry_quadDiag_const {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (r s j : Fin L) :
    ∫ p, M2Matrix net gamma p.1 p.2 r s * star (twoHopBasis (.quadDiag j, .const) p)
        ∂channelPerturbMeasure L =
      if r = j ∧ s = j then m2CoeffC net gamma 10 j else 0 := by
  by_cases hrs : r = s
  · subst hrs
    have hpt : (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦
        M2Matrix net gamma p.1 p.2 r r * star (twoHopBasis (.quadDiag j, .const) p)) =
        fun p ↦ (∑ m : Fin 11, m2CoeffC net gamma m r * twoHopBasis (m2DiagMode r m) p) *
          star (∑ _ : Unit, (1 : ℂ) * twoHopBasis (.quadDiag j, .const) p) := by
      ext p; simp [M2Matrix_diag_eq_sum_twoHopBasis]
    rw [hpt, integral_sum_twoHopBasis_mul_conj, sum_fin11]
    by_cases hrj : r = j
    · subst hrj; simp [m2DiagMode]
    · simp [m2DiagMode, hrj]
  · have hpt : (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦
        M2Matrix net gamma p.1 p.2 r s * star (twoHopBasis (.quadDiag j, .const) p)) =
        fun p ↦ (∑ n : Fin 10, m2CoeffD net gamma n r s * twoHopBasis (m2OffDiagMode hrs n) p) *
          star (∑ _ : Unit, (1 : ℂ) * twoHopBasis (.quadDiag j, .const) p) := by
      ext p; simp [M2Matrix_offDiag_eq_sum_twoHopBasis _ _ _ hrs]
    rw [hpt, integral_sum_twoHopBasis_mul_conj, sum_fin10]
    have hnot : ¬(r = j ∧ s = j) := fun ⟨h1, h2⟩ ↦ hrs (h1.trans h2.symm)
    simp [m2OffDiagMode, hnot]

/-- Automatic strict positivity `0 < a_0(W)` for every feasible matrix `W` of Problem `(18)`
(`\label{main2_quad}`) on an admissible relay network. -/
theorem IsM2Feasible.a0Coeff_pos {L : ℕ} {net : RelayNetwork L} {gamma rho : ℝ}
    {W : Matrix (Fin L) (Fin L) ℂ} (hnet : net.Admissible) (hgamma : 0 < gamma)
    (hrho : 0 < rho) (hfeas : IsM2Feasible net gamma rho W) :
    0 < a0Coeff net gamma W := by
  rcases hfeas with ⟨hW, hsoc⟩
  have hc_pos : 0 < cRho rho := cRho_pos hrho
  have ha0_nn : 0 ≤ a0Coeff net gamma W := (mul_nonneg hc_pos.le (norm_nonneg _)).trans hsoc
  by_contra! hle
  have ha0_eq : a0Coeff net gamma W = 0 := le_antisymm hle ha0_nn
  have hnorm0 : ‖WithLp.toLp 2
      ((CFC.sqrt (U2Matrix net gamma)) *ᵥ (fun ij : Fin L × Fin L ↦ W ij.1 ij.2))‖ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (hsoc.trans_eq ha0_eq) hc_pos) (norm_nonneg _)
  have hWim : ∀ p : (Fin L → ℂ) × (Fin L → ℂ), (⟪W, M2Matrix net gamma p.1 p.2⟫_ℂ).im = 0 :=
    fun p ↦ im_frobenius_inner_eq_zero_of_isHermitian hW.isHermitian
      (M2Matrix_isHermitian net gamma p.1 p.2)
  have hl2 : ∫ p, ‖⟪W, M2Matrix net gamma p.1 p.2⟫_ℂ‖ ^ 2 ∂channelPerturbMeasure L = 0 := by
    have h1 := ((matrixInner_moment_soc_safe (fun p ↦ M2Matrix net gamma p.1 p.2)
      (m2PolyRe net gamma) (m2PolyIm net gamma)
      (m2Matrix_re_eq_eval net gamma) (m2Matrix_im_eq_eval net gamma)
      (totalDegree_m2PolyRe_le net gamma) (totalDegree_m2PolyIm_le net gamma)).2 W hWim).1
    rwa [matrixMomCov_M2Matrix_eq, hnorm0, sq, mul_zero] at h1
  have hnoise_nn : 0 ≤ (⟪W, noiseLinkMatrix net 0⟫_ℂ).re := by
    rw [Matrix.frobenius_inner_eq_sum_conj_mul, Complex.re_sum]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [Complex.re_sum, Finset.sum_eq_single i
      (fun j _ hj ↦ by simp [noiseLinkMatrix_apply, hj.symm])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    have him : (W i i).im = 0 := by
      have h1 := congrArg Complex.im (congr_fun (congr_fun hW.isHermitian i) i)
      simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_im] at h1; linarith
    have hWii_nn : 0 ≤ (W i i).re := by
      classical exact (RCLike.nonneg_iff.mp (hW.diag_nonneg (i := i))).1
    simp only [noiseLinkMatrix_apply, ↓reduceIte, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, him, neg_zero, mul_zero, sub_zero]
    exact mul_nonneg hWii_nn (mul_nonneg (hnet.sigmaRelay_pos i).le (sq_nonneg _))
  have hsmul : ⟪W, ((net.Pt / gamma : ℝ) : ℂ) • signalLinkMatrix net 0 0⟫_ℂ =
      ((net.Pt / gamma : ℝ) : ℂ) * ⟪W, signalLinkMatrix net 0 0⟫_ℂ := by
    simp only [Matrix.frobenius_inner_eq_sum_conj_mul, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsig_pos : 0 < (net.Pt / gamma) * (⟪W, signalLinkMatrix net 0 0⟫_ℂ).re := by
    have ha := a0Coeff_eq net gamma W
    rw [ha0_eq, inner_sub_right, hsmul, Complex.sub_re, Complex.re_ofReal_mul] at ha
    linarith [hnet.sigmaDest_pos]
  have hsig_ne : ⟪W, signalLinkMatrix net 0 0⟫_ℂ ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re, mul_zero] at hsig_pos; exact lt_irrefl 0 hsig_pos
  have hex : ∃ j k : Fin L, W j k ≠ 0 ∧ net.gBar j ≠ 0 := by
    by_contra! hall; apply hsig_ne
    rw [Matrix.frobenius_inner_eq_sum_conj_mul]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hWjk : W j k = 0
    · simp [hWjk]
    · simp [signalLinkMatrix_apply, actualChannelG_apply, hall j k hWjk]
  rcases hex with ⟨j, k, hWjk, hgj⟩
  have hWjj : W j j ≠ 0 := fun h0 ↦ hWjk (entry_eq_zero_of_posSemidef_diag_eq_zero hW h0 k)
  let F : (Fin L → ℂ) × (Fin L → ℂ) → ℂ := fun p ↦ ⟪W, M2Matrix net gamma p.1 p.2⟫_ℂ
  have hF_mem : AllFiniteMemLp F (channelPerturbMeasure L) := by
    have hfn : F = fun p ↦ ∑ r : Fin L, ∑ s : Fin L,
        star (W r s) * M2Matrix net gamma p.1 p.2 r s := by
      ext p; simp only [F, Matrix.frobenius_inner_eq_sum_conj_mul, RCLike.star_def]
    rw [hfn]
    exact allFiniteMemLp_sum Finset.univ _ fun r _ ↦
      allFiniteMemLp_sum Finset.univ _ fun s _ ↦
        (allFiniteMemLp_const _ _).mul (allFiniteMemLp_m2Matrix_entry net gamma r s)
  have hbessel := bessel_single_twoHopBasis_le hF_mem (.quadDiag j, .const)
  have hproj : ∫ p, F p * star (twoHopBasis (.quadDiag j, .const) p) ∂channelPerturbMeasure L =
      star (W j j) * m2CoeffC net gamma 10 j := by
    let wEntry : Fin L → Fin L → ℂ := fun r s ↦ star (W r s)
    have hφ : AllFiniteMemLp (twoHopBasis (L := L) (.quadDiag j, .const))
        (channelPerturbMeasure L) := allFiniteMemLp_twoHopBasis L _
    have hpt : (fun p ↦ F p * star (twoHopBasis (.quadDiag j, .const) p)) =
        fun p ↦ ∑ r : Fin L, ∑ s : Fin L,
          wEntry r s * (M2Matrix net gamma p.1 p.2 r s *
            star (twoHopBasis (.quadDiag j, .const) p)) := by
      ext p
      simp only [F, wEntry, Matrix.frobenius_inner_eq_sum_conj_mul, RCLike.star_def,
        Finset.sum_mul, mul_assoc]
    have hint (r s : Fin L) : Integrable
        (fun p ↦ wEntry r s * (M2Matrix net gamma p.1 p.2 r s *
          star (twoHopBasis (.quadDiag j, .const) p)))
        (channelPerturbMeasure L) :=
      ((allFiniteMemLp_m2Matrix_entry net gamma r s).mul hφ.star).integrable.const_mul _
    rw [hpt, integral_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun s _ ↦ hint r s]
    simp_rw [integral_finsetSum Finset.univ fun s _ ↦ hint _ s, integral_const_mul,
      integral_m2Entry_quadDiag_const, mul_ite, mul_zero, ite_and]
    simp [wEntry]
  rw [hproj, hl2] at hbessel
  have hprod0 : star (W j j) * m2CoeffC net gamma 10 j = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hbessel (sq_nonneg _)))
  have hc10_ne : m2CoeffC net gamma 10 j ≠ 0 := by
    dsimp [m2CoeffC]
    have h1 : ((net.Pt / gamma : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos hnet.pt_pos hgamma).ne'
    have h2 : (net.eps : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hnet.eps_pos.ne')
    have h3 : ((‖net.gBar j‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hgj))
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h1) h2) h3
  exact mul_ne_zero (star_ne_zero.mpr hWjj) hc10_ne hprod0

/-- **Section III.B Safe Tractable Approximation Theorem** (`\label{main2_quad}`, Eq. `(18)`):
every feasible matrix `W` of Problem `(18)` on an admissible relay network is positive semidefinite
and satisfies the quadratically truncated outage bound `Pr(f_{quad}(W, x, y) ≥ 0) ≤ ρ`. -/
theorem IsM2Feasible.safe_of_admissible {L : ℕ} {net : RelayNetwork L} {gamma rho : ℝ}
    {W : Matrix (Fin L) (Fin L) ℂ} (hnet : net.Admissible) (hgamma : 0 < gamma)
    (hrho : 0 < rho) (hfeas : IsM2Feasible net gamma rho W) :
    W.PosSemidef ∧
      (channelPerturbMeasure L).real {p | 0 ≤ fQuad net gamma W p.1 p.2} ≤ rho := by
  have ha0_pos : 0 < a0Coeff net gamma W := hfeas.a0Coeff_pos hnet hgamma hrho
  rcases hfeas with ⟨hW, hsoc⟩
  have hWim : ∀ p : (Fin L → ℂ) × (Fin L → ℂ), (⟪W, M2Matrix net gamma p.1 p.2⟫_ℂ).im = 0 :=
    fun p ↦ im_frobenius_inner_eq_zero_of_isHermitian hW.isHermitian
      (M2Matrix_isHermitian net gamma p.1 p.2)
  have hsafe := ((matrixInner_moment_soc_safe (fun p ↦ M2Matrix net gamma p.1 p.2)
    (m2PolyRe net gamma) (m2PolyIm net gamma)
    (m2Matrix_re_eq_eval net gamma) (m2Matrix_im_eq_eval net gamma)
    (totalDegree_m2PolyRe_le net gamma) (totalDegree_m2PolyIm_le net gamma)).2 W hWim).2
    hrho ha0_pos (by rwa [matrixMomCov_M2Matrix_eq])
  exact ⟨hW, by simpa only [fQuad_eq_m2] using hsafe⟩

/-! ### 5. Concrete two-relay complex-channel non-vacuity witness -/

/-- Concrete feasibility of `W = Matrix.diagonal ![10, 0]` for `sampleRelayNetwork` at `γ = 1` and
`ρ = 1 / 4`. -/
theorem sampleRelayNetwork_isM2Feasible :
    IsM2Feasible sampleRelayNetwork 1 (1 / 4) (Matrix.diagonal ![10, 0]) := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![10, 0]
  let vecW : Fin 2 × Fin 2 → ℂ := fun ij ↦ W ij.1 ij.2
  have hW_psd : W.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hexp : Real.exp (-8) < 1 / 4 := by
    rw [Real.exp_neg]
    have h9 : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 9) h9).trans_lt (by norm_num)
  have hc : cRho (1 / 4) = 2 := by
    rw [cRho_eq_inv_sqrt_of_gt hexp, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hnf : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; norm_num
  have hng : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; norm_num
  have ha0 : a0Coeff sampleRelayNetwork 1 W = 299 / 4 := by
    rw [a0Coeff_eq]
    simp only [Matrix.frobenius_inner_eq_sum_conj_mul, Fin.sum_univ_two, Fin.isValue, W,
      Matrix.diagonal_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      noiseLinkMatrix_apply, signalLinkMatrix_apply, actualChannelF_apply, actualChannelG_apply,
      Pi.zero_apply, mul_zero, add_zero, sampleRelayNetwork_Pt, sampleRelayNetwork_sigmaRelay,
      sampleRelayNetwork_sigmaDest, sampleRelayNetwork_fBar, sampleRelayNetwork_gBar,
      Matrix.cons_val_zero, Matrix.cons_val_one, hng, RCLike.star_def]
    norm_num [Complex.ext_iff]
  have hquad : (star vecW ⬝ᵥ (U2Matrix sampleRelayNetwork 1 *ᵥ vecW)).re ≤ 200 := by
    have hvec : star vecW ⬝ᵥ (U2Matrix sampleRelayNetwork 1 *ᵥ vecW) =
        (100 : ℂ) * U2Matrix sampleRelayNetwork 1 (0, 0) (0, 0) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
        vecW, W, Matrix.diagonal_apply, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num; ring
    rw [hvec]
    have hdiag : U2Matrix sampleRelayNetwork 1 (0, 0) (0, 0) =
        ∑ m : Fin 11, m2CoeffC sampleRelayNetwork 1 m 0 *
          star (m2CoeffC sampleRelayNetwork 1 m 0) := by
      simp [U2Matrix, u2EntryWithDiag]
    rw [hdiag, sum_fin11]
    simp only [m2CoeffC, sampleRelayNetwork_Pt, sampleRelayNetwork_eps, sampleRelayNetwork_eta,
      sampleRelayNetwork_sigmaRelay, sampleRelayNetwork_fBar, sampleRelayNetwork_gBar,
      Matrix.cons_val_zero, hnf, hng, Complex.ofReal_ofNat,
      Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      Complex.conj_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
    norm_num
  have hsq : ‖WithLp.toLp 2 ((CFC.sqrt (U2Matrix sampleRelayNetwork 1)) *ᵥ vecW)‖ ^ 2 ≤ 200 := by
    rw [cfcSqrt_norm_sq_eq_re_quad (U2Matrix_posSemidef sampleRelayNetwork 1) vecW]; exact hquad
  refine ⟨hW_psd, ?_⟩
  rw [hc, ha0]
  nlinarith [norm_nonneg (WithLp.toLp 2 ((CFC.sqrt (U2Matrix sampleRelayNetwork 1)) *ᵥ vecW))]

/-- Intended-domain non-vacuity and safety bundle on an admissible two-relay network: there exists
an admissible `net : RelayNetwork 2` and nonzero `W` satisfying `IsM2Feasible net 1 (1 / 4) W`,
`0 < a0Coeff net 1 W`, and `Pr(f_{quad}(W, x, y) ≥ 0) ≤ 1 / 4`. -/
theorem exists_admissible_isM2Feasible :
    ∃ (net : RelayNetwork 2) (W : Matrix (Fin 2) (Fin 2) ℂ),
      net.Admissible ∧ W ≠ 0 ∧ IsM2Feasible net 1 (1 / 4) W ∧
        0 < a0Coeff net 1 W ∧
        (channelPerturbMeasure 2).real {p | 0 ≤ fQuad net 1 W p.1 p.2} ≤ 1 / 4 :=
  ⟨sampleRelayNetwork, Matrix.diagonal ![10, 0], sampleRelayNetwork_admissible,
    fun h ↦ by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h,
    sampleRelayNetwork_isM2Feasible,
    sampleRelayNetwork_isM2Feasible.a0Coeff_pos sampleRelayNetwork_admissible zero_lt_one
      (by norm_num),
    (sampleRelayNetwork_isM2Feasible.safe_of_admissible sampleRelayNetwork_admissible zero_lt_one
      (by norm_num)).2⟩

end Papers.arxiv_2101_06907

end
