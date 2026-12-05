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

public import Papers.arxiv_2101_06907.Defs

import TauCeti.Analysis.Matrix.Sqrt

/-!
# System Matrices, Receiver SNR, Quartic Outage Polynomial, and SDR Relaxation

Channel-dependent matrices `(4)`–`(6)`, exact Gaussian expectation of the relay transmit power,
instantaneous receiver SNR ratio, quartic outage polynomial `Q(W, x, y)` in `(9)`, rank-one `(7)`
vs. semidefinite relaxation `(8)` equivalence and soundness, and nominal offset `a_0(W)`
for `arXiv:2101.06907v1` (Section II and Section III.A setup).

## Main declarations

* `Papers.«arxiv-2101.06907».signalLinkMatrix`, `Papers.«arxiv-2101.06907».noiseLinkMatrix`,
  `Papers.«arxiv-2101.06907».snrNumMatrix`, `Papers.«arxiv-2101.06907».snrDenMatrix`,
  `Papers.«arxiv-2101.06907».relayPowerMatrix`,
  `Papers.«arxiv-2101.06907».expectedRelayPowerMatrix`.
* `Papers.«arxiv-2101.06907».integral_frobenius_relayPowerMatrix`,
  `Papers.«arxiv-2101.06907».expectedRelayPower`,
  `Papers.«arxiv-2101.06907».expectedRelayPower_vecMulVec`,
  `Papers.«arxiv-2101.06907».expectedRelayPower_nonneg`.
* `Papers.«arxiv-2101.06907».relaySNR`, `Papers.«arxiv-2101.06907».relaySNR_eq_matrixRatio`.
* `Papers.«arxiv-2101.06907».quarticFormQ`, `Papers.«arxiv-2101.06907».quarticFormQ_vecMulVec`,
  `Papers.«arxiv-2101.06907».relaySNR_le_iff_quarticFormQ_nonneg`,
  `Papers.«arxiv-2101.06907».a0Coeff`, `Papers.«arxiv-2101.06907».a0Coeff_eq`.
* `Papers.«arxiv-2101.06907».IsOutageFeasibleVec`,
  `Papers.«arxiv-2101.06907».IsOutageFeasibleMat`,
  `Papers.«arxiv-2101.06907».isOutageFeasibleVec_iff_vecMulVec`,
  `Papers.«arxiv-2101.06907».sdr_relaxation_sound`.

## Source correspondence

* `Outage_Constrained_BF.tex` (`\label{sec:2}`, Eqs. `(4)`–`(9)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06907

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

private lemma frobenius_inner_vecMulVec_left {m : Type*} [Fintype m]
    (w : m → ℂ) (B : Matrix m m ℂ) :
    ⟪Matrix.vecMulVec w (star w), B⟫_ℂ = star w ⬝ᵥ (B *ᵥ w) := by
  simp only [Matrix.frobenius_inner_eq_sum_conj_mul, RCLike.star_def, Matrix.vecMulVec_apply,
    Pi.star_apply, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, dotProduct,
    Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma re_frobenius_inner_nonneg_of_posSemidef {m : Type*} [Fintype m]
    {A B : Matrix m m ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (⟪A, B⟫_ℂ).re := by
  classical
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hh : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq
  have hpsd : (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := by
    simpa only [hh] using hB.mul_mul_conjTranspose_same (CFC.sqrt A)
  have htr_eq : ⟪A, B⟫_ℂ = (CFC.sqrt A * B * CFC.sqrt A).trace := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hA.isHermitian.eq]
    calc (A * B).trace
        = ((CFC.sqrt A * CFC.sqrt A) * B).trace := by rw [hsq]
      _ = (CFC.sqrt A * (CFC.sqrt A * B)).trace := by rw [Matrix.mul_assoc]
      _ = ((CFC.sqrt A * B) * CFC.sqrt A).trace := Matrix.trace_mul_comm _ _
  rw [htr_eq]
  exact (RCLike.nonneg_iff.mp hpsd.trace_nonneg).1

/-! ### Channel-dependent system matrices (4)–(6) -/

/-- Signal-link matrix `(f f^H) ⊙ (g^* (g^*)^H)` with `(i, j)`-entry `f_i f_j^* g_i^* g_j`. -/
def signalLinkMatrix {L : ℕ} (net : RelayNetwork L) (x y : Fin L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun i j ↦
    actualChannelF net x i * star (actualChannelF net x j) *
      (star (actualChannelG net y i) * actualChannelG net y j)

/-- Relay-noise link matrix `Σ ⊙ (g g^H)` with `(i, i)`-entry `σ_i^2 |g_i|^2` and `0`
off-diagonal. -/
def noiseLinkMatrix {L : ℕ} (net : RelayNetwork L) (y : Fin L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.diagonal fun i ↦ ((net.sigmaRelay i * ‖actualChannelG net y i‖ ^ 2 : ℝ) : ℂ)

/-- SNR numerator matrix `A = (P_t / σ_v^2) ((f f^H) ⊙ (g^* (g^*)^H))` (`(4)`). -/
def snrNumMatrix {L : ℕ} (net : RelayNetwork L) (x y : Fin L → ℂ) :
    Matrix (Fin L) (Fin L) ℂ :=
  ((net.Pt / net.sigmaDest : ℝ) : ℂ) • signalLinkMatrix net x y

/-- SNR denominator matrix `C = (1 / σ_v^2) (Σ ⊙ (g g^H))` (`(5)`). -/
def snrDenMatrix {L : ℕ} (net : RelayNetwork L) (y : Fin L → ℂ) :
    Matrix (Fin L) (Fin L) ℂ :=
  ((1 / net.sigmaDest : ℝ) : ℂ) • noiseLinkMatrix net y

/-- Instantaneous relay power matrix `D = P_t I ⊙ (f f^H) + Σ` (`(6)`). -/
def relayPowerMatrix {L : ℕ} (net : RelayNetwork L) (x : Fin L → ℂ) :
    Matrix (Fin L) (Fin L) ℂ :=
  Matrix.diagonal fun i ↦ ((net.Pt * ‖actualChannelF net x i‖ ^ 2 + net.sigmaRelay i : ℝ) : ℂ)

/-- Expected relay power matrix `E[D] = P_t I ⊙ (fBar fBar^H + ε^2 I) + Σ`. -/
def expectedRelayPowerMatrix {L : ℕ} (net : RelayNetwork L) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.diagonal fun i ↦
    ((net.Pt * (‖net.fBar i‖ ^ 2 + net.eps ^ 2) + net.sigmaRelay i : ℝ) : ℂ)

@[simp]
theorem signalLinkMatrix_apply {L : ℕ} (net : RelayNetwork L) (x y : Fin L → ℂ) (i j : Fin L) :
    signalLinkMatrix net x y i j =
      actualChannelF net x i * star (actualChannelF net x j) *
        (star (actualChannelG net y i) * actualChannelG net y j) := by
  rfl

@[simp]
theorem noiseLinkMatrix_apply {L : ℕ} (net : RelayNetwork L) (y : Fin L → ℂ) (i j : Fin L) :
    noiseLinkMatrix net y i j =
      if i = j then ((net.sigmaRelay i * ‖actualChannelG net y i‖ ^ 2 : ℝ) : ℂ) else 0 := by
  simp [noiseLinkMatrix, Matrix.diagonal_apply]

@[simp]
theorem snrNumMatrix_apply {L : ℕ} (net : RelayNetwork L) (x y : Fin L → ℂ) (i j : Fin L) :
    snrNumMatrix net x y i j =
      ((net.Pt / net.sigmaDest : ℝ) : ℂ) * signalLinkMatrix net x y i j := by
  rfl

@[simp]
theorem snrDenMatrix_apply {L : ℕ} (net : RelayNetwork L) (y : Fin L → ℂ) (i j : Fin L) :
    snrDenMatrix net y i j = ((1 / net.sigmaDest : ℝ) : ℂ) * noiseLinkMatrix net y i j := by
  rfl

@[simp]
theorem relayPowerMatrix_apply {L : ℕ} (net : RelayNetwork L) (x : Fin L → ℂ) (i j : Fin L) :
    relayPowerMatrix net x i j =
      if i = j then ((net.Pt * ‖actualChannelF net x i‖ ^ 2 + net.sigmaRelay i : ℝ) : ℂ)
      else 0 := by
  simp [relayPowerMatrix, Matrix.diagonal_apply]

@[simp]
theorem expectedRelayPowerMatrix_apply {L : ℕ} (net : RelayNetwork L) (i j : Fin L) :
    expectedRelayPowerMatrix net i j =
      if i = j then ((net.Pt * (‖net.fBar i‖ ^ 2 + net.eps ^ 2) + net.sigmaRelay i : ℝ) : ℂ)
      else 0 := by
  simp [expectedRelayPowerMatrix, Matrix.diagonal_apply]

/-- `signalLinkMatrix net x y` is Hermitian and positive semidefinite. -/
theorem signalLinkMatrix_posSemidef {L : ℕ} (net : RelayNetwork L) (x y : Fin L → ℂ) :
    (signalLinkMatrix net x y).PosSemidef := by
  let u : Fin L → ℂ := fun i ↦ actualChannelF net x i * star (actualChannelG net y i)
  have heq : signalLinkMatrix net x y = Matrix.vecMulVec u (star u) := by
    ext i j
    simp only [signalLinkMatrix_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul, star_star,
      u]
    ring
  rw [heq]
  exact Matrix.posSemidef_vecMulVec_self_star u

/-- `noiseLinkMatrix net y` is positive semidefinite whenever `net.Admissible`. -/
theorem noiseLinkMatrix_posSemidef {L : ℕ} (net : RelayNetwork L) (hnet : net.Admissible)
    (y : Fin L → ℂ) :
    (noiseLinkMatrix net y).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  exact RCLike.ofReal_nonneg.mpr (mul_nonneg (hnet.sigmaRelay_pos i).le (sq_nonneg _))

/-- `expectedRelayPowerMatrix net` is positive semidefinite whenever `net.Admissible`. -/
theorem expectedRelayPowerMatrix_posSemidef {L : ℕ} (net : RelayNetwork L)
    (hnet : net.Admissible) :
    (expectedRelayPowerMatrix net).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  have h1 : 0 ≤ net.Pt := hnet.pt_pos.le
  have h2 : 0 ≤ ‖net.fBar i‖ ^ 2 + net.eps ^ 2 := by positivity
  have h3 : 0 ≤ net.sigmaRelay i := (hnet.sigmaRelay_pos i).le
  exact RCLike.ofReal_nonneg.mpr (add_nonneg (mul_nonneg h1 h2) h3)

/-- Entrywise Gaussian expectation of `relayPowerMatrix net x`. -/
theorem integral_relayPowerMatrix_entry {L : ℕ} (net : RelayNetwork L) (i j : Fin L) :
    ∫ x : Fin L → ℂ, relayPowerMatrix net x i j ∂stdComplexGaussian L =
      expectedRelayPowerMatrix net i j := by
  by_cases hij : i = j
  · subst hij
    have hfn : (fun x : Fin L → ℂ ↦ relayPowerMatrix net x i i) =
        fun x : Fin L → ℂ ↦
          (net.Pt : ℂ) * RCLike.ofReal (‖actualChannelF net x i‖ ^ 2) +
            (net.sigmaRelay i : ℂ) := by
      ext x
      simp [relayPowerMatrix_apply]
    have hint1 : Integrable
        (fun x : Fin L → ℂ ↦ (net.Pt : ℂ) * RCLike.ofReal (‖actualChannelF net x i‖ ^ 2))
        (stdComplexGaussian L) := by
      simpa only [RCLike.ofReal_eq_complex_ofReal] using
        (integrable_normSq_actualChannelF net i).ofReal.const_mul (net.Pt : ℂ)
    rw [hfn, integral_add
      (f := fun x : Fin L → ℂ ↦ (net.Pt : ℂ) * RCLike.ofReal (‖actualChannelF net x i‖ ^ 2))
      (g := fun _ : Fin L → ℂ ↦ (net.sigmaRelay i : ℂ)) hint1 (integrable_const _),
      integral_const_mul, _root_.integral_ofReal, integral_normSq_actualChannelF,
      integral_const, expectedRelayPowerMatrix_apply]
    simp
  · simp [relayPowerMatrix_apply, expectedRelayPowerMatrix_apply, hij]

/-- Exact Gaussian expectation of the SDR relay power Frobenius inner product:
$$\mathbb{E}_{x}[\langle D(x), W \rangle_F]
  = \bigl\langle P_t I \odot (\bar{f}\bar{f}^H + \varepsilon^2 I) + \Sigma,\, W \bigr\rangle_F.$$ -/
theorem integral_frobenius_relayPowerMatrix {L : ℕ} (net : RelayNetwork L)
    (W : Matrix (Fin L) (Fin L) ℂ) :
    ∫ x : Fin L → ℂ, ⟪relayPowerMatrix net x, W⟫_ℂ ∂stdComplexGaussian L =
      ⟪expectedRelayPowerMatrix net, W⟫_ℂ := by
  simp only [Matrix.frobenius_inner_eq_sum_conj_mul]
  have hint : ∀ i j : Fin L, Integrable
      (fun x : Fin L → ℂ ↦ starRingEnd ℂ (relayPowerMatrix net x i j) * W i j)
      (stdComplexGaussian L) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hint1 : Integrable
          (fun x : Fin L → ℂ ↦ (net.Pt : ℂ) * ((‖actualChannelF net x i‖ ^ 2 : ℝ) : ℂ))
          (stdComplexGaussian L) :=
        (integrable_normSq_actualChannelF net i).ofReal.const_mul (net.Pt : ℂ)
      have hfn : (fun x : Fin L → ℂ ↦ starRingEnd ℂ (relayPowerMatrix net x i i) * W i i) =
          fun x : Fin L → ℂ ↦
            ((net.Pt : ℂ) * ((‖actualChannelF net x i‖ ^ 2 : ℝ) : ℂ) +
              (net.sigmaRelay i : ℂ)) * W i i := by
        ext x
        simp [relayPowerMatrix_apply]
      rw [hfn]
      exact (hint1.add (integrable_const (net.sigmaRelay i : ℂ))).mul_const (W i i)
    · simp [relayPowerMatrix_apply, hij]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_mul_const, integral_conj, integral_relayPowerMatrix_entry]

/-- Expected relay transmit power objective `Re ⟪E[D], W⟫_F` in Problems `(7)` and `(8)`. -/
def expectedRelayPower {L : ℕ} (net : RelayNetwork L) (W : Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  (⟪expectedRelayPowerMatrix net, W⟫_ℂ).re

@[simp]
theorem expectedRelayPower_def {L : ℕ} (net : RelayNetwork L) (W : Matrix (Fin L) (Fin L) ℂ) :
    expectedRelayPower net W = (⟪expectedRelayPowerMatrix net, W⟫_ℂ).re := by
  rfl

/-- Expected relay power of a rank-one beamforming matrix `W = w w^H`. -/
theorem expectedRelayPower_vecMulVec {L : ℕ} (net : RelayNetwork L) (w : Fin L → ℂ) :
    expectedRelayPower net (Matrix.vecMulVec w (star w)) =
      ∑ ℓ, ‖w ℓ‖ ^ 2 * (net.Pt * (‖net.fBar ℓ‖ ^ 2 + net.eps ^ 2) + net.sigmaRelay ℓ) := by
  rw [expectedRelayPower_def]
  have hc : ⟪expectedRelayPowerMatrix net, Matrix.vecMulVec w (star w)⟫_ℂ =
      ∑ ℓ, ((‖w ℓ‖ ^ 2 *
        (net.Pt * (‖net.fBar ℓ‖ ^ 2 + net.eps ^ 2) + net.sigmaRelay ℓ) : ℝ) : ℂ) := by
    simp only [Matrix.frobenius_inner_eq_sum_conj_mul, RCLike.star_def,
      expectedRelayPowerMatrix_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    set c : ℝ := net.Pt * (‖net.fBar ℓ‖ ^ 2 + net.eps ^ 2) + net.sigmaRelay ℓ
    calc ∑ j : Fin L, starRingEnd ℂ (if ℓ = j then (c : ℂ) else 0) * (w ℓ * star (w j))
        = ∑ j : Fin L, (if ℓ = j then (c : ℂ) * (w ℓ * star (w j)) else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs <;> simp
      _ = (c : ℂ) * (w ℓ * star (w ℓ)) := by simp
      _ = (c : ℂ) * ((Complex.normSq (w ℓ) : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj]
      _ = ((‖w ℓ‖ ^ 2 * c : ℝ) : ℂ) := by rw [Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [hc, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Nonnegativity of `expectedRelayPower net W` for positive semidefinite `W` under
`net.Admissible`. -/
theorem expectedRelayPower_nonneg {L : ℕ} (net : RelayNetwork L)
    (hnet : net.Admissible) {W : Matrix (Fin L) (Fin L) ℂ} (hW : W.PosSemidef) :
    0 ≤ expectedRelayPower net W :=
  re_frobenius_inner_nonneg_of_posSemidef (expectedRelayPowerMatrix_posSemidef net hnet) hW

/-! ### Receiver SNR, quartic outage polynomial Q(W, x, y), and SDR relaxation (7)–(9) -/

/-- Instantaneous receiver SNR for beamforming vector `w ∈ ℂ^L` and channel perturbations `(x, y)`:
$$\mathrm{SNR}(w, x, y) =
  \frac{P_t \left|\sum_{\ell=1}^L w_\ell^* f_\ell g_\ell^*\right|^2}
    {\sum_{\ell=1}^L |w_\ell|^2 |g_\ell|^2 \sigma_\ell^2 + \sigma_v^2}.$$ -/
def relaySNR {L : ℕ} (net : RelayNetwork L) (w x y : Fin L → ℂ) : ℝ :=
  (net.Pt * ‖∑ ℓ, star (w ℓ) * actualChannelF net x ℓ * star (actualChannelG net y ℓ)‖ ^ 2) /
    (∑ ℓ, ‖w ℓ‖ ^ 2 * ‖actualChannelG net y ℓ‖ ^ 2 * net.sigmaRelay ℓ + net.sigmaDest)

@[simp]
theorem relaySNR_def {L : ℕ} (net : RelayNetwork L) (w x y : Fin L → ℂ) :
    relaySNR net w x y =
      (net.Pt * ‖∑ ℓ, star (w ℓ) * actualChannelF net x ℓ * star (actualChannelG net y ℓ)‖ ^ 2) /
        (∑ ℓ, ‖w ℓ‖ ^ 2 * ‖actualChannelG net y ℓ‖ ^ 2 * net.sigmaRelay ℓ + net.sigmaDest) := by
  rfl

/-- Positivity of the receiver SNR denominator under `net.Admissible`. -/
theorem relaySNR_den_pos {L : ℕ} (net : RelayNetwork L) (hnet : net.Admissible)
    (w y : Fin L → ℂ) :
    0 < ∑ ℓ, ‖w ℓ‖ ^ 2 * ‖actualChannelG net y ℓ‖ ^ 2 * net.sigmaRelay ℓ + net.sigmaDest := by
  have hsum : 0 ≤ ∑ ℓ, ‖w ℓ‖ ^ 2 * ‖actualChannelG net y ℓ‖ ^ 2 * net.sigmaRelay ℓ :=
    Finset.sum_nonneg fun ℓ _ ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (hnet.sigmaRelay_pos ℓ).le
  linarith [hnet.sigmaDest_pos]

private lemma re_dotProduct_signalLinkMatrix {L : ℕ} (net : RelayNetwork L)
    (w x y : Fin L → ℂ) :
    (star w ⬝ᵥ (signalLinkMatrix net x y *ᵥ w)).re =
      ‖∑ ℓ, star (w ℓ) * actualChannelF net x ℓ * star (actualChannelG net y ℓ)‖ ^ 2 := by
  set S : ℂ := ∑ ℓ, star (w ℓ) * actualChannelF net x ℓ * star (actualChannelG net y ℓ)
  have hc : star w ⬝ᵥ (signalLinkMatrix net x y *ᵥ w) = S * star S := by
    simp only [dotProduct, Matrix.mulVec, signalLinkMatrix_apply, S, Finset.mul_sum,
      star_sum, star_mul, star_star, Finset.sum_mul, Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hc, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma re_dotProduct_noiseLinkMatrix {L : ℕ} (net : RelayNetwork L)
    (w y : Fin L → ℂ) :
    (star w ⬝ᵥ (noiseLinkMatrix net y *ᵥ w)).re =
      ∑ ℓ, ‖w ℓ‖ ^ 2 * ‖actualChannelG net y ℓ‖ ^ 2 * net.sigmaRelay ℓ := by
  have hc : star w ⬝ᵥ (noiseLinkMatrix net y *ᵥ w) =
      ∑ ℓ, ((‖w ℓ‖ ^ 2 * ‖actualChannelG net y ℓ‖ ^ 2 * net.sigmaRelay ℓ : ℝ) : ℂ) := by
    simp only [dotProduct, noiseLinkMatrix, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    set c : ℝ := net.sigmaRelay ℓ * ‖actualChannelG net y ℓ‖ ^ 2
    calc star (w ℓ) * ((c : ℂ) * w ℓ)
        = (c : ℂ) * (w ℓ * star (w ℓ)) := by ring
      _ = (c : ℂ) * ((Complex.normSq (w ℓ) : ℝ) : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
      _ = ((‖w ℓ‖ ^ 2 * ‖actualChannelG net y ℓ‖ ^ 2 * net.sigmaRelay ℓ : ℝ) : ℂ) := by
          dsimp [c]; rw [Complex.normSq_eq_norm_sq]; push_cast; ring
  rw [hc, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Matrix ratio identity `SNR(w, x, y) = Re(w^H A w) / (Re(w^H C w) + 1)`. -/
theorem relaySNR_eq_matrixRatio {L : ℕ} (net : RelayNetwork L) (hnet : net.Admissible)
    (w x y : Fin L → ℂ) :
    relaySNR net w x y =
      (star w ⬝ᵥ (snrNumMatrix net x y *ᵥ w)).re /
        ((star w ⬝ᵥ (snrDenMatrix net y *ᵥ w)).re + 1) := by
  have hσv : net.sigmaDest ≠ 0 := hnet.sigmaDest_pos.ne'
  have hnum : (star w ⬝ᵥ (snrNumMatrix net x y *ᵥ w)).re =
      (net.Pt * ‖∑ ℓ, star (w ℓ) * actualChannelF net x ℓ * star (actualChannelG net y ℓ)‖ ^ 2) /
        net.sigmaDest := by
    rw [snrNumMatrix, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
      re_dotProduct_signalLinkMatrix]
    ring
  have hden : (star w ⬝ᵥ (snrDenMatrix net y *ᵥ w)).re =
      (∑ ℓ, ‖w ℓ‖ ^ 2 * ‖actualChannelG net y ℓ‖ ^ 2 * net.sigmaRelay ℓ) / net.sigmaDest := by
    rw [snrDenMatrix, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
      re_dotProduct_noiseLinkMatrix]
    ring
  rw [hnum, hden, relaySNR_def]
  field_simp [hσv]

/-- Quartic outage polynomial (`(9)`):
$$Q(W, x, y) = \sigma_v^2 + \mathrm{Re}\!\left(\Bigl\langle W,\;
  \Sigma \odot (g g^H) - \frac{P_t}{\gamma}
    \bigl((f f^H) \odot (g^* (g^*)^H)\bigr)\Bigr\rangle_F\right).$$ -/
def quarticFormQ {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) (x y : Fin L → ℂ) : ℝ :=
  net.sigmaDest +
    (⟪W, noiseLinkMatrix net y - ((net.Pt / gamma : ℝ) : ℂ) • signalLinkMatrix net x y⟫_ℂ).re

@[simp]
theorem quarticFormQ_def {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) (x y : Fin L → ℂ) :
    quarticFormQ net gamma W x y =
      net.sigmaDest +
        (⟪W, noiseLinkMatrix net y -
          ((net.Pt / gamma : ℝ) : ℂ) • signalLinkMatrix net x y⟫_ℂ).re := by
  rfl

/-- Exact rank-one identity `Q(w w^H, x, y) = σ_v^2 + ∑ |w_ℓ|^2 |g_ℓ|^2 σ_ℓ^2 -
(P_t / γ) |∑ w_ℓ^* f_ℓ g_ℓ^*|^2`. -/
theorem quarticFormQ_vecMulVec {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (w x y : Fin L → ℂ) :
    quarticFormQ net gamma (Matrix.vecMulVec w (star w)) x y =
      (∑ ℓ, ‖w ℓ‖ ^ 2 * ‖actualChannelG net y ℓ‖ ^ 2 * net.sigmaRelay ℓ + net.sigmaDest) -
        (net.Pt / gamma) *
          ‖∑ ℓ, star (w ℓ) * actualChannelF net x ℓ * star (actualChannelG net y ℓ)‖ ^ 2 := by
  rw [quarticFormQ_def, frobenius_inner_vecMulVec_left, Matrix.sub_mulVec, dotProduct_sub,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul, re_dotProduct_noiseLinkMatrix, re_dotProduct_signalLinkMatrix]
  ring

/-- Pointwise SNR outage equivalence for rank-one beamforming `W = w w^H`:
`SNR(w, x, y) ≤ γ ↔ Q(w w^H, x, y) ≥ 0`. -/
theorem relaySNR_le_iff_quarticFormQ_nonneg {L : ℕ} (net : RelayNetwork L)
    (hnet : net.Admissible) {gamma : ℝ} (hgamma : 0 < gamma) (w x y : Fin L → ℂ) :
    relaySNR net w x y ≤ gamma ↔ 0 ≤ quarticFormQ net gamma (Matrix.vecMulVec w (star w)) x y := by
  have hden : 0 < ∑ ℓ, ‖w ℓ‖ ^ 2 * ‖actualChannelG net y ℓ‖ ^ 2 * net.sigmaRelay ℓ +
      net.sigmaDest :=
    relaySNR_den_pos net hnet w y
  set num : ℝ :=
    net.Pt * ‖∑ ℓ, star (w ℓ) * actualChannelF net x ℓ * star (actualChannelG net y ℓ)‖ ^ 2
  set den : ℝ :=
    ∑ ℓ, ‖w ℓ‖ ^ 2 * ‖actualChannelG net y ℓ‖ ^ 2 * net.sigmaRelay ℓ + net.sigmaDest
  have hden_pos : 0 < den := hden
  rw [relaySNR_def, quarticFormQ_vecMulVec]
  change num / den ≤ gamma ↔
    0 ≤ den - (net.Pt / gamma) *
      ‖∑ ℓ, star (w ℓ) * actualChannelF net x ℓ * star (actualChannelG net y ℓ)‖ ^ 2
  have hterm : (net.Pt / gamma) *
      ‖∑ ℓ, star (w ℓ) * actualChannelF net x ℓ * star (actualChannelG net y ℓ)‖ ^ 2 =
      num / gamma := by
    dsimp [num]; ring
  rw [hterm, div_le_iff₀ hden_pos, sub_nonneg, div_le_iff₀ hgamma]
  constructor <;> intro h <;> linarith

/-- Nominal outage margin `a_0(W) = -Q(W, 0, 0)` used in Sections III–IV. -/
def a0Coeff {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (W : Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  -quarticFormQ net gamma W 0 0

@[simp]
theorem a0Coeff_def {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (W : Matrix (Fin L) (Fin L) ℂ) :
    a0Coeff net gamma W = -quarticFormQ net gamma W 0 0 := by
  rfl

/-- Explicit Frobenius inner product formula for `a_0(W)`. -/
theorem a0Coeff_eq {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (W : Matrix (Fin L) (Fin L) ℂ) :
    a0Coeff net gamma W =
      -net.sigmaDest -
        (⟪W, noiseLinkMatrix net 0 -
          ((net.Pt / gamma : ℝ) : ℂ) • signalLinkMatrix net 0 0⟫_ℂ).re := by
  rw [a0Coeff_def, quarticFormQ_def]
  ring

/-- Feasibility predicate for the rank-one outage-constrained beamforming problem (`(7)`):
`Pr{SNR(w, x, y) ≤ γ} ≤ ρ`. -/
def IsOutageFeasibleVec {L : ℕ} (net : RelayNetwork L) (gamma rho : ℝ)
    (w : Fin L → ℂ) : Prop :=
  (channelPerturbMeasure L).real {p | relaySNR net w p.1 p.2 ≤ gamma} ≤ rho

/-- Feasibility predicate for the SDR outage-constrained beamforming problem (`(8)`):
`W ⪰ 0` and `Pr{Q(W, x, y) ≥ 0} ≤ ρ`. -/
def IsOutageFeasibleMat {L : ℕ} (net : RelayNetwork L) (gamma rho : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) : Prop :=
  W.PosSemidef ∧ (channelPerturbMeasure L).real {p | 0 ≤ quarticFormQ net gamma W p.1 p.2} ≤ rho

@[simp]
theorem isOutageFeasibleVec_def {L : ℕ} (net : RelayNetwork L) (gamma rho : ℝ)
    (w : Fin L → ℂ) :
    IsOutageFeasibleVec net gamma rho w ↔
      (channelPerturbMeasure L).real {p | relaySNR net w p.1 p.2 ≤ gamma} ≤ rho :=
  Iff.rfl

@[simp]
theorem isOutageFeasibleMat_def {L : ℕ} (net : RelayNetwork L) (gamma rho : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) :
    IsOutageFeasibleMat net gamma rho W ↔
      W.PosSemidef ∧
        (channelPerturbMeasure L).real {p | 0 ≤ quarticFormQ net gamma W p.1 p.2} ≤ rho :=
  Iff.rfl

/-- Exact rank-one embedding of Problem `(7)` into Problem `(8)` via `W = w w^H`. -/
theorem isOutageFeasibleVec_iff_vecMulVec {L : ℕ} (net : RelayNetwork L)
    (hnet : net.Admissible) {gamma : ℝ} (hgamma : 0 < gamma) (rho : ℝ) (w : Fin L → ℂ) :
    IsOutageFeasibleVec net gamma rho w ↔
      IsOutageFeasibleMat net gamma rho (Matrix.vecMulVec w (star w)) := by
  simp only [isOutageFeasibleVec_def, isOutageFeasibleMat_def,
    Matrix.posSemidef_vecMulVec_self_star, true_and]
  have hset : {p : (Fin L → ℂ) × (Fin L → ℂ) | relaySNR net w p.1 p.2 ≤ gamma} =
      {p : (Fin L → ℂ) × (Fin L → ℂ) |
        0 ≤ quarticFormQ net gamma (Matrix.vecMulVec w (star w)) p.1 p.2} := by
    ext p
    exact relaySNR_le_iff_quarticFormQ_nonneg net hnet hgamma w p.1 p.2
  rw [hset]

/-- Semidefinite relaxation soundness: the optimal objective of Problem `(8)` is a lower bound on
the optimal objective of Problem `(7)` whenever Problem `(7)` is feasible. -/
theorem sdr_relaxation_sound {L : ℕ} (net : RelayNetwork L) (hnet : net.Admissible)
    {gamma : ℝ} (hgamma : 0 < gamma) (rho : ℝ)
    (hfeas : Nonempty {w : Fin L → ℂ // IsOutageFeasibleVec net gamma rho w}) :
    (⨅ W : {W : Matrix (Fin L) (Fin L) ℂ // IsOutageFeasibleMat net gamma rho W},
        expectedRelayPower net W.1) ≤
      ⨅ w : {w : Fin L → ℂ // IsOutageFeasibleVec net gamma rho w},
        expectedRelayPower net (Matrix.vecMulVec w.1 (star w.1)) := by
  have hbdd : BddBelow (Set.range fun W : {W : Matrix (Fin L) (Fin L) ℂ //
      IsOutageFeasibleMat net gamma rho W} ↦ expectedRelayPower net W.1) :=
    ⟨0, by rintro _ ⟨W, rfl⟩; exact expectedRelayPower_nonneg net hnet W.2.1⟩
  refine le_ciInf fun w ↦ ?_
  let W : {W : Matrix (Fin L) (Fin L) ℂ // IsOutageFeasibleMat net gamma rho W} :=
    ⟨Matrix.vecMulVec w.1 (star w.1),
      (isOutageFeasibleVec_iff_vecMulVec net hnet hgamma rho w.1).mp w.2⟩
  exact ciInf_le hbdd W

end Papers.arxiv_2101_06907

end
