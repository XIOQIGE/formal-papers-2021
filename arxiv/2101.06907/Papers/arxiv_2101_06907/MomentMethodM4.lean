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

public import Papers.arxiv_2101_06907.MomentTheorem
public import Papers.arxiv_2101_06907.SystemModel
public import Papers.arxiv_2101_06907.TwoHopBasis

/-!
# Fourth-Order Moment Inequality Method (M4)

Section III.A (`\label{sec:3}`, Problem `(16)` `\label{main2}`, Table I `\label{tab:summary}`) of
`arXiv:2101.06907v1`: the exact fourth-order perturbation matrix `M4Matrix`, its orthonormal
two-hop chaos basis expansion (`m4CoeffC`, `m4CoeffD`), exact vectorized covariance `U4Matrix` vs.
Table I's 9-term diagonal formula `U4TableMatrix`, automatic strict positivity of `a0Coeff` under
fourth-order SOC feasibility, safe tractable outage approximation under standard Lean axioms, and
a concrete two-relay complex-channel non-vacuity witness.

## Main declarations

* Perturbation matrix: `Papers.«arxiv-2101.06907».M4Matrix`,
  `Papers.«arxiv-2101.06907».M4Matrix_diag_eq`, `Papers.«arxiv-2101.06907».M4Matrix_offDiag_eq`,
  `Papers.«arxiv-2101.06907».M4Matrix_isHermitian`, `Papers.«arxiv-2101.06907».quarticFormQ_eq_m4`.
* Orthonormal basis expansion: `Papers.«arxiv-2101.06907».m4DiagMode`,
  `Papers.«arxiv-2101.06907».m4OffDiagMode`, `Papers.«arxiv-2101.06907».m4CoeffC`,
  `Papers.«arxiv-2101.06907».m4CoeffD`,
  `Papers.«arxiv-2101.06907».M4Matrix_diag_eq_sum_twoHopBasis`,
  `Papers.«arxiv-2101.06907».M4Matrix_offDiag_eq_sum_twoHopBasis`.
* Vectorized covariance matrices: `Papers.«arxiv-2101.06907».U4TableMatrix`,
  `Papers.«arxiv-2101.06907».U4Matrix`, `Papers.«arxiv-2101.06907».matrixMomCov_M4Matrix_eq`,
  `Papers.«arxiv-2101.06907».U4Matrix_posSemidef`,
  `Papers.«arxiv-2101.06907».U4Matrix_sub_U4TableMatrix_apply`,
  `Papers.«arxiv-2101.06907».U4Matrix_sub_U4TableMatrix_diag_re_pos`.
* Safe approximation & non-vacuity: `Papers.«arxiv-2101.06907».IsM4Feasible`,
  `Papers.«arxiv-2101.06907».integral_norm_sq_m4_eq`,
  `Papers.«arxiv-2101.06907».IsM4Feasible.a0Coeff_pos`,
  `Papers.«arxiv-2101.06907».IsM4Feasible.safe_of_admissible`,
  `Papers.«arxiv-2101.06907».sampleRelayNetwork_isM4Feasible`,
  `Papers.«arxiv-2101.06907».exists_admissible_isM4Feasible`.

## Source correspondence

* `Outage_Constrained_BF.tex` (`\label{sec:3}`, `\label{main2}`,
  `\label{tab:summary}`, lines 257–400).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06907

open MeasureTheory MvPolynomial ProbabilityTheory Real
open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder
open scoped Matrix.Norms.Frobenius

/-! ### 1. Exact fourth-order perturbation matrix `M4Matrix` -/

/-- Fourth-order perturbation matrix `M(x, y)` in Section III.A (`\label{tab:summary}`), satisfying
`Q(W, x, y) = Re ⟪W, M(x, y)⟫_F - a_0(W)`. -/
def M4Matrix {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (x y : Fin L → ℂ) :
    Matrix (Fin L) (Fin L) ℂ :=
  (noiseLinkMatrix net y - noiseLinkMatrix net 0) -
    ((net.Pt / gamma : ℝ) : ℂ) • (signalLinkMatrix net x y - signalLinkMatrix net 0 0)

/-- Matrix-level unfolding identity for `M4Matrix`. -/
theorem M4Matrix_def {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (x y : Fin L → ℂ) :
    M4Matrix net gamma x y =
      (noiseLinkMatrix net y - noiseLinkMatrix net 0) -
        ((net.Pt / gamma : ℝ) : ℂ) • (signalLinkMatrix net x y - signalLinkMatrix net 0 0) := by
  rfl

@[simp]
theorem M4Matrix_apply {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (x y : Fin L → ℂ)
    (i j : Fin L) :
    M4Matrix net gamma x y i j =
      (noiseLinkMatrix net y i j - noiseLinkMatrix net 0 i j) -
        ((net.Pt / gamma : ℝ) : ℂ) *
          (signalLinkMatrix net x y i j - signalLinkMatrix net 0 0 i j) := by
  rfl

private lemma ofReal_norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Explicit polynomial expansion of the diagonal entry `M(x, y)_{(i,i)}` matching Table I
(`\label{tab:summary}`, lines 298–305). -/
theorem M4Matrix_diag_eq {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (x y : Fin L → ℂ)
    (i : Fin L) :
    M4Matrix net gamma x y i i =
      (net.eta : ℂ) * (net.sigmaRelay i : ℂ) *
          (y i * star (net.gBar i) + net.gBar i * star (y i)) +
        (net.eta : ℂ) ^ 2 * (net.sigmaRelay i : ℂ) * (y i * star (y i)) -
        ((net.Pt / gamma : ℝ) : ℂ) *
          (((net.eta : ℂ) * net.fBar i * star (net.fBar i) *
                (star (y i) * net.gBar i + star (net.gBar i) * y i) +
              (net.eps : ℂ) * net.gBar i * star (net.gBar i) *
                (x i * star (net.fBar i) + net.fBar i * star (x i))) +
            ((net.eta : ℂ) ^ 2 * net.fBar i * star (net.fBar i) * (y i * star (y i)) +
              (net.eps : ℂ) ^ 2 * net.gBar i * star (net.gBar i) * (x i * star (x i)) +
              (net.eps : ℂ) * (net.eta : ℂ) *
                (x i * star (net.fBar i) + net.fBar i * star (x i)) *
                (star (y i) * net.gBar i + star (net.gBar i) * y i)) +
            ((net.eps : ℂ) * (net.eta : ℂ) ^ 2 *
                (x i * star (net.fBar i) + net.fBar i * star (x i)) * (y i * star (y i)) +
              (net.eta : ℂ) * (net.eps : ℂ) ^ 2 * (x i * star (x i)) *
                (star (y i) * net.gBar i + star (net.gBar i) * y i)) +
            (net.eps : ℂ) ^ 2 * (net.eta : ℂ) ^ 2 * (x i * star (x i)) * (y i * star (y i))) := by
  simp only [M4Matrix_apply, noiseLinkMatrix_apply, ↓reduceIte, signalLinkMatrix_apply,
    actualChannelF_apply, actualChannelG_apply, Pi.zero_apply, mul_zero, add_zero,
    Complex.ofReal_mul, ofReal_norm_sq_eq_mul_star, star_add, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  ring

/-- Explicit polynomial expansion of the off-diagonal entry `M(x, y)_{(k,ℓ)}` (`k ≠ ℓ`) matching
Table I (`\label{tab:summary}`, lines 314–319). -/
theorem M4Matrix_offDiag_eq {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (x y : Fin L → ℂ)
    {k ℓ : Fin L} (hkl : k ≠ ℓ) :
    M4Matrix net gamma x y k ℓ =
      -((net.Pt / gamma : ℝ) : ℂ) *
        (((net.eta : ℂ) * net.fBar k * star (net.fBar ℓ) *
              (star (y k) * net.gBar ℓ + star (net.gBar k) * y ℓ) +
            (net.eps : ℂ) * star (net.gBar k) * net.gBar ℓ *
              (x k * star (net.fBar ℓ) + net.fBar k * star (x ℓ))) +
          ((net.eta : ℂ) ^ 2 * net.fBar k * star (net.fBar ℓ) * (star (y k) * y ℓ) +
            (net.eps : ℂ) ^ 2 * star (net.gBar k) * net.gBar ℓ * (x k * star (x ℓ)) +
            (net.eps : ℂ) * (net.eta : ℂ) *
              (x k * star (net.fBar ℓ) + net.fBar k * star (x ℓ)) *
              (star (y k) * net.gBar ℓ + star (net.gBar k) * y ℓ)) +
          ((net.eps : ℂ) * (net.eta : ℂ) ^ 2 *
              (x k * star (net.fBar ℓ) + net.fBar k * star (x ℓ)) * (star (y k) * y ℓ) +
            (net.eta : ℂ) * (net.eps : ℂ) ^ 2 * (x k * star (x ℓ)) *
              (star (y k) * net.gBar ℓ + star (net.gBar k) * y ℓ)) +
          (net.eps : ℂ) ^ 2 * (net.eta : ℂ) ^ 2 * (x k * star (x ℓ)) * (star (y k) * y ℓ)) := by
  simp only [M4Matrix_apply, noiseLinkMatrix_apply, hkl, ↓reduceIte, sub_self, zero_sub,
    signalLinkMatrix_apply, actualChannelF_apply, actualChannelG_apply, Pi.zero_apply, mul_zero,
    add_zero, star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

private lemma noiseLinkMatrix_isHermitian {L : ℕ} (net : RelayNetwork L) (y : Fin L → ℂ) :
    (noiseLinkMatrix net y).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, noiseLinkMatrix_apply, RCLike.star_def]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- `M4Matrix net gamma x y` is Hermitian for all channel realizations `(x, y)`. -/
theorem M4Matrix_isHermitian {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (x y : Fin L → ℂ) :
    (M4Matrix net gamma x y).IsHermitian := by
  have hn := (noiseLinkMatrix_isHermitian net y).sub (noiseLinkMatrix_isHermitian net 0)
  have hs := (signalLinkMatrix_posSemidef net x y).isHermitian.sub
    (signalLinkMatrix_posSemidef net 0 0).isHermitian
  refine hn.sub ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hs.eq]

/-- Exact affine-linear decomposition `Q(W, x, y) = Re ⟪W, M4Matrix(x, y)⟫_F - a_0(W)`
(`\label{sec:3}`, lines 259–267). -/
theorem quarticFormQ_eq_m4 {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) (x y : Fin L → ℂ) :
    quarticFormQ net gamma W x y =
      (⟪W, M4Matrix net gamma x y⟫_ℂ).re - a0Coeff net gamma W := by
  set A := noiseLinkMatrix net y - ((net.Pt / gamma : ℝ) : ℂ) • signalLinkMatrix net x y
  set B := noiseLinkMatrix net 0 - ((net.Pt / gamma : ℝ) : ℂ) • signalLinkMatrix net 0 0
  have hM : M4Matrix net gamma x y = A - B := by
    ext i j; simp only [A, B, M4Matrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hsub : ⟪W, A - B⟫_ℂ = ⟪W, A⟫_ℂ - ⟪W, B⟫_ℂ := inner_sub_right W A B
  rw [quarticFormQ_def, a0Coeff_eq, hM, hsub, Complex.sub_re]
  ring

/-! ### 2. Orthonormal two-hop basis decomposition (`m4CoeffC`, `m4CoeffD`) -/

private def diagHop {L : ℕ} (i : Fin L) : Fin 4 → HopBasisIdx L
  | 0 => .const | 1 => .lin i | 2 => .conj i | 3 => .quadDiag i

private def offHop1 {L : ℕ} (k ℓ : Fin L) (hkl : k ≠ ℓ) : Fin 4 → HopBasisIdx L
  | 0 => .const | 1 => .lin k | 2 => .conj ℓ | 3 => .quadOff ⟨(k, ℓ), hkl⟩

private def offHop2 {L : ℕ} (k ℓ : Fin L) (hkl : k ≠ ℓ) : Fin 4 → HopBasisIdx L
  | 0 => .const | 1 => .conj k | 2 => .lin ℓ | 3 => .quadOff ⟨(ℓ, k), hkl.symm⟩

private def diagPair (m : Fin 16) : Fin 4 × Fin 4 :=
  if m = 0 then (0, 2) else if m = 1 then (0, 1) else if m = 2 then (1, 0)
  else if m = 3 then (2, 0) else if m = 4 then (1, 2) else if m = 5 then (1, 1)
  else if m = 6 then (2, 2) else if m = 7 then (2, 1) else if m = 8 then (0, 0)
  else if m = 9 then (0, 3) else if m = 10 then (3, 0) else if m = 11 then (3, 3)
  else if m = 12 then (1, 3) else if m = 13 then (2, 3) else if m = 14 then (3, 2)
  else (3, 1)

private def offPair : Fin 15 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (1, 0) | 3 => (2, 0)
  | 4 => (1, 1) | 5 => (1, 2) | 6 => (2, 1) | 7 => (2, 2)
  | 8 => (0, 3) | 9 => (3, 0) | 10 => (1, 3) | 11 => (2, 3)
  | 12 => (3, 1) | 13 => (3, 2) | 14 => (3, 3)

/-- Orthonormal two-hop basis mode indexed by `m : Fin 16` for `M4Matrix net gamma x y i i`
(`0..8` match Table I's `C_1..C_9`, and `9..15` are the 7 centered `.quadDiag i` modes). -/
def m4DiagMode {L : ℕ} (i : Fin L) (m : Fin 16) : HopBasisIdx L × HopBasisIdx L :=
  (diagHop i (diagPair m).1, diagHop i (diagPair m).2)

/-- Orthonormal two-hop basis mode indexed by `n : Fin 15` for `M4Matrix net gamma x y k ℓ`
(`k ≠ ℓ`), matching `D_1..D_{15}` in Table I. -/
def m4OffDiagMode {L : ℕ} (k ℓ : Fin L) (hkl : k ≠ ℓ) (n : Fin 15) :
    HopBasisIdx L × HopBasisIdx L :=
  (offHop1 k ℓ hkl (offPair n).1, offHop2 k ℓ hkl (offPair n).2)

/-- Diagonal perturbation coefficient table `m4CoeffC net gamma m i` (`m : Fin 16`): indices `0..8`
match `C_1(i)..C_9(i)` in Table I (lines 366–374), and `9..15` are the coefficients of the 7
orthonormal centered quadratic `.quadDiag i` modes. -/
def m4CoeffC {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (m : Fin 16) (i : Fin L) : ℂ :=
  let pg : ℂ := ((net.Pt / gamma : ℝ) : ℂ)
  let eps : ℂ := (net.eps : ℂ)
  let eta : ℂ := (net.eta : ℂ)
  let sig : ℂ := (net.sigmaRelay i : ℂ)
  let nf : ℂ := ((‖net.fBar i‖ ^ 2 : ℝ) : ℂ)
  let ng : ℂ := ((‖net.gBar i‖ ^ 2 : ℝ) : ℂ)
  if m = 0 then eta * sig * net.gBar i - pg * (eta * nf * net.gBar i + eta * eps ^ 2 * net.gBar i)
  else if m = 1 then
    eta * sig * star (net.gBar i) -
      pg * (eta * nf * star (net.gBar i) + eta * eps ^ 2 * star (net.gBar i))
  else if m = 2 then -pg * (eps * ng * star (net.fBar i) + eps * eta ^ 2 * star (net.fBar i))
  else if m = 3 then -pg * (eps * ng * net.fBar i + eps * eta ^ 2 * net.fBar i)
  else if m = 4 then -pg * eps * eta * star (net.fBar i) * net.gBar i
  else if m = 5 then -pg * eps * eta * star (net.fBar i) * star (net.gBar i)
  else if m = 6 then -pg * eps * eta * net.fBar i * net.gBar i
  else if m = 7 then -pg * eps * eta * net.fBar i * star (net.gBar i)
  else if m = 8 then eta ^ 2 * sig - pg * (eta ^ 2 * nf + eps ^ 2 * ng + eps ^ 2 * eta ^ 2)
  else if m = 9 then eta ^ 2 * sig - pg * (eta ^ 2 * nf + eps ^ 2 * eta ^ 2)
  else if m = 10 then -pg * (eps ^ 2 * ng + eps ^ 2 * eta ^ 2)
  else if m = 11 then -pg * eps ^ 2 * eta ^ 2
  else if m = 12 then -pg * eps * eta ^ 2 * star (net.fBar i)
  else if m = 13 then -pg * eps * eta ^ 2 * net.fBar i
  else if m = 14 then -pg * eta * eps ^ 2 * net.gBar i
  else -pg * eta * eps ^ 2 * star (net.gBar i)

/-- Off-diagonal perturbation coefficient table `m4CoeffD net gamma n k ℓ` (`n : Fin 15`), matching
`D_1(k, ℓ)..D_{15}(k, ℓ)` in Table I (lines 382–396). -/
def m4CoeffD {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (n : Fin 15) (k ℓ : Fin L) : ℂ :=
  let pg : ℂ := ((net.Pt / gamma : ℝ) : ℂ)
  let eps : ℂ := (net.eps : ℂ)
  let eta : ℂ := (net.eta : ℂ)
  match n with
  | 0 => -pg * eta * net.fBar k * star (net.fBar ℓ) * net.gBar ℓ
  | 1 => -pg * eta * net.fBar k * star (net.fBar ℓ) * star (net.gBar k)
  | 2 => -pg * eps * star (net.gBar k) * net.gBar ℓ * star (net.fBar ℓ)
  | 3 => -pg * eps * star (net.gBar k) * net.gBar ℓ * net.fBar k
  | 4 => -pg * eps * eta * star (net.fBar ℓ) * net.gBar ℓ
  | 5 => -pg * eps * eta * star (net.fBar ℓ) * star (net.gBar k)
  | 6 => -pg * eps * eta * net.fBar k * net.gBar ℓ
  | 7 => -pg * eps * eta * net.fBar k * star (net.gBar k)
  | 8 => -pg * eta ^ 2 * net.fBar k * star (net.fBar ℓ)
  | 9 => -pg * eps ^ 2 * star (net.gBar k) * net.gBar ℓ
  | 10 => -pg * eps * eta ^ 2 * star (net.fBar ℓ)
  | 11 => -pg * eps * eta ^ 2 * net.fBar k
  | 12 => -pg * eps ^ 2 * eta * net.gBar ℓ
  | 13 => -pg * eps ^ 2 * eta * star (net.gBar k)
  | 14 => -pg * eps ^ 2 * eta ^ 2

/-- Explicit lookup formula for each of the 16 diagonal basis modes `m4DiagMode i m`. -/
theorem m4DiagMode_eq {L : ℕ} (i : Fin L) (m : Fin 16) :
    m4DiagMode i m =
      if m = 0 then (.const, .conj i)
      else if m = 1 then (.const, .lin i)
      else if m = 2 then (.lin i, .const)
      else if m = 3 then (.conj i, .const)
      else if m = 4 then (.lin i, .conj i)
      else if m = 5 then (.lin i, .lin i)
      else if m = 6 then (.conj i, .conj i)
      else if m = 7 then (.conj i, .lin i)
      else if m = 8 then (.const, .const)
      else if m = 9 then (.const, .quadDiag i)
      else if m = 10 then (.quadDiag i, .const)
      else if m = 11 then (.quadDiag i, .quadDiag i)
      else if m = 12 then (.lin i, .quadDiag i)
      else if m = 13 then (.conj i, .quadDiag i)
      else if m = 14 then (.quadDiag i, .conj i)
      else (.quadDiag i, .lin i) := by
  fin_cases m <;> rfl

/-- Explicit lookup formula for each of the 15 off-diagonal basis modes
`m4OffDiagMode k ℓ hkl n`. -/
theorem m4OffDiagMode_eq {L : ℕ} (k ℓ : Fin L) (hkl : k ≠ ℓ) (n : Fin 15) :
    m4OffDiagMode k ℓ hkl n =
      match n with
      | 0 => (.const, .conj k)
      | 1 => (.const, .lin ℓ)
      | 2 => (.lin k, .const)
      | 3 => (.conj ℓ, .const)
      | 4 => (.lin k, .conj k)
      | 5 => (.lin k, .lin ℓ)
      | 6 => (.conj ℓ, .conj k)
      | 7 => (.conj ℓ, .lin ℓ)
      | 8 => (.const, .quadOff ⟨(ℓ, k), hkl.symm⟩)
      | 9 => (.quadOff ⟨(k, ℓ), hkl⟩, .const)
      | 10 => (.lin k, .quadOff ⟨(ℓ, k), hkl.symm⟩)
      | 11 => (.conj ℓ, .quadOff ⟨(ℓ, k), hkl.symm⟩)
      | 12 => (.quadOff ⟨(k, ℓ), hkl⟩, .conj k)
      | 13 => (.quadOff ⟨(k, ℓ), hkl⟩, .lin ℓ)
      | 14 => (.quadOff ⟨(k, ℓ), hkl⟩, .quadOff ⟨(ℓ, k), hkl.symm⟩) := by
  fin_cases n <;> rfl

/-- Explicit formula for `m4CoeffC net gamma m i` (`0..8` = Table I `C_1..C_9`, `9..15` = centered
quadratic modes). -/
theorem m4CoeffC_eq {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (m : Fin 16) (i : Fin L) :
    m4CoeffC net gamma m i =
      let pg : ℂ := ((net.Pt / gamma : ℝ) : ℂ)
      let eps : ℂ := (net.eps : ℂ)
      let eta : ℂ := (net.eta : ℂ)
      let sig : ℂ := (net.sigmaRelay i : ℂ)
      let nf : ℂ := ((‖net.fBar i‖ ^ 2 : ℝ) : ℂ)
      let ng : ℂ := ((‖net.gBar i‖ ^ 2 : ℝ) : ℂ)
      if m = 0 then
        eta * sig * net.gBar i - pg * (eta * nf * net.gBar i + eta * eps ^ 2 * net.gBar i)
      else if m = 1 then
        eta * sig * star (net.gBar i) -
          pg * (eta * nf * star (net.gBar i) + eta * eps ^ 2 * star (net.gBar i))
      else if m = 2 then -pg * (eps * ng * star (net.fBar i) + eps * eta ^ 2 * star (net.fBar i))
      else if m = 3 then -pg * (eps * ng * net.fBar i + eps * eta ^ 2 * net.fBar i)
      else if m = 4 then -pg * eps * eta * star (net.fBar i) * net.gBar i
      else if m = 5 then -pg * eps * eta * star (net.fBar i) * star (net.gBar i)
      else if m = 6 then -pg * eps * eta * net.fBar i * net.gBar i
      else if m = 7 then -pg * eps * eta * net.fBar i * star (net.gBar i)
      else if m = 8 then eta ^ 2 * sig - pg * (eta ^ 2 * nf + eps ^ 2 * ng + eps ^ 2 * eta ^ 2)
      else if m = 9 then eta ^ 2 * sig - pg * (eta ^ 2 * nf + eps ^ 2 * eta ^ 2)
      else if m = 10 then -pg * (eps ^ 2 * ng + eps ^ 2 * eta ^ 2)
      else if m = 11 then -pg * eps ^ 2 * eta ^ 2
      else if m = 12 then -pg * eps * eta ^ 2 * star (net.fBar i)
      else if m = 13 then -pg * eps * eta ^ 2 * net.fBar i
      else if m = 14 then -pg * eta * eps ^ 2 * net.gBar i
      else -pg * eta * eps ^ 2 * star (net.gBar i) := by
  rfl

/-- Explicit formula for `m4CoeffD net gamma n k ℓ` matching `D_1(k, ℓ)..D_{15}(k, ℓ)` in
Table I. -/
theorem m4CoeffD_eq {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (n : Fin 15) (k ℓ : Fin L) :
    m4CoeffD net gamma n k ℓ =
      let pg : ℂ := ((net.Pt / gamma : ℝ) : ℂ)
      let eps : ℂ := (net.eps : ℂ)
      let eta : ℂ := (net.eta : ℂ)
      match n with
      | 0 => -pg * eta * net.fBar k * star (net.fBar ℓ) * net.gBar ℓ
      | 1 => -pg * eta * net.fBar k * star (net.fBar ℓ) * star (net.gBar k)
      | 2 => -pg * eps * star (net.gBar k) * net.gBar ℓ * star (net.fBar ℓ)
      | 3 => -pg * eps * star (net.gBar k) * net.gBar ℓ * net.fBar k
      | 4 => -pg * eps * eta * star (net.fBar ℓ) * net.gBar ℓ
      | 5 => -pg * eps * eta * star (net.fBar ℓ) * star (net.gBar k)
      | 6 => -pg * eps * eta * net.fBar k * net.gBar ℓ
      | 7 => -pg * eps * eta * net.fBar k * star (net.gBar k)
      | 8 => -pg * eta ^ 2 * net.fBar k * star (net.fBar ℓ)
      | 9 => -pg * eps ^ 2 * star (net.gBar k) * net.gBar ℓ
      | 10 => -pg * eps * eta ^ 2 * star (net.fBar ℓ)
      | 11 => -pg * eps * eta ^ 2 * net.fBar k
      | 12 => -pg * eps ^ 2 * eta * net.gBar ℓ
      | 13 => -pg * eps ^ 2 * eta * star (net.gBar k)
      | 14 => -pg * eps ^ 2 * eta ^ 2 := by
  rfl

private lemma sum_fin16 {M : Type*} [AddCommMonoid M] (f : Fin 16 → M) :
    (∑ m : Fin 16, f m) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
        f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero]; abel

private lemma sum_fin15 {M : Type*} [AddCommMonoid M] (f : Fin 15 → M) :
    (∑ n : Fin 15, f n) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
        f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero]; abel

/-- Exact expansion of `M4Matrix net gamma p.1 p.2 i i` in the 16-mode orthonormal basis
`m4DiagMode i`. -/
theorem M4Matrix_diag_eq_sum_twoHopBasis {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (p : (Fin L → ℂ) × (Fin L → ℂ)) (i : Fin L) :
    M4Matrix net gamma p.1 p.2 i i =
      ∑ m : Fin 16, m4CoeffC net gamma m i * twoHopBasis (m4DiagMode i m) p := by
  rw [M4Matrix_diag_eq, sum_fin16]
  simp only [m4CoeffC, m4DiagMode, diagPair, diagHop, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    twoHopBasis_apply, hopBasis_const, hopBasis_lin, hopBasis_conj, hopBasis_quadDiag,
    Complex.ofReal_sub, Complex.ofReal_one, ofReal_norm_sq_eq_mul_star]
  ring

/-- Exact expansion of `M4Matrix net gamma p.1 p.2 k ℓ` (`k ≠ ℓ`) in the 15-mode orthonormal basis
`m4OffDiagMode k ℓ hkl`. -/
theorem M4Matrix_offDiag_eq_sum_twoHopBasis {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (p : (Fin L → ℂ) × (Fin L → ℂ)) {k ℓ : Fin L} (hkl : k ≠ ℓ) :
    M4Matrix net gamma p.1 p.2 k ℓ =
      ∑ n : Fin 15, m4CoeffD net gamma n k ℓ * twoHopBasis (m4OffDiagMode k ℓ hkl n) p := by
  rw [M4Matrix_offDiag_eq net gamma p.1 p.2 hkl, sum_fin15]
  simp only [m4CoeffD, m4OffDiagMode, offPair, offHop1, offHop2, twoHopBasis_apply, hopBasis_const,
    hopBasis_lin, hopBasis_conj, hopBasis_quadOff]
  ring

/-! ### 3. Covariance matrices `U4TableMatrix` vs. `U4Matrix` -/

private def u4EntryWithDiag {L : ℕ} (diagFn : Fin L → ℂ) (net : RelayNetwork L) (gamma : ℝ)
    (ij kl : Fin L × Fin L) : ℂ :=
  let i := ij.1; let j := ij.2; let k := kl.1; let ℓ := kl.2
  if i = j then
    if k = ℓ then
      if i = k then diagFn i
      else m4CoeffC net gamma 8 i * star (m4CoeffC net gamma 8 k)
    else if i = k then
      m4CoeffC net gamma 0 i * star (m4CoeffD net gamma 0 i ℓ) +
        m4CoeffC net gamma 2 i * star (m4CoeffD net gamma 2 i ℓ) +
        m4CoeffC net gamma 4 i * star (m4CoeffD net gamma 4 i ℓ)
    else if i = ℓ then
      m4CoeffC net gamma 1 i * star (m4CoeffD net gamma 1 k i) +
        m4CoeffC net gamma 3 i * star (m4CoeffD net gamma 3 k i) +
        m4CoeffC net gamma 7 i * star (m4CoeffD net gamma 7 k i)
    else 0
  else if k = ℓ then
    if i = k then
      m4CoeffD net gamma 0 i j * star (m4CoeffC net gamma 0 i) +
        m4CoeffD net gamma 2 i j * star (m4CoeffC net gamma 2 i) +
        m4CoeffD net gamma 4 i j * star (m4CoeffC net gamma 4 i)
    else if j = k then
      m4CoeffD net gamma 1 i j * star (m4CoeffC net gamma 1 j) +
        m4CoeffD net gamma 3 i j * star (m4CoeffC net gamma 3 j) +
        m4CoeffD net gamma 7 i j * star (m4CoeffC net gamma 7 j)
    else 0
  else if i = k then
    if j = ℓ then
      ∑ n : Fin 15, m4CoeffD net gamma n i j * star (m4CoeffD net gamma n i j)
    else
      m4CoeffD net gamma 0 k j * star (m4CoeffD net gamma 0 k ℓ) +
        m4CoeffD net gamma 2 k j * star (m4CoeffD net gamma 2 k ℓ) +
        m4CoeffD net gamma 4 k j * star (m4CoeffD net gamma 4 k ℓ)
  else if j = ℓ then
    m4CoeffD net gamma 1 i ℓ * star (m4CoeffD net gamma 1 k ℓ) +
      m4CoeffD net gamma 3 i ℓ * star (m4CoeffD net gamma 3 k ℓ) +
      m4CoeffD net gamma 7 i ℓ * star (m4CoeffD net gamma 7 k ℓ)
  else 0

/-- Table I formula for `U` (`\label{tab:summary}`, lines 328–341), using the 9-term sum
`∑ m : Fin 9` on the `(i, i), (i, i)` diagonal entries. -/
def U4TableMatrix {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) :
    Matrix (Fin L × Fin L) (Fin L × Fin L) ℂ :=
  Matrix.of (u4EntryWithDiag
    (fun i ↦ ∑ m : Fin 9,
      m4CoeffC net gamma (Fin.castLE (by decide) m) i *
        star (m4CoeffC net gamma (Fin.castLE (by decide) m) i))
    net gamma)

/-- Exact vectorized covariance matrix `U = 𝔼[vec(M(x, y)) vec(M(x, y))^H]`, using the full 16-term
orthonormal mode sum `∑ m : Fin 16` on the `(i, i), (i, i)` diagonal entries. -/
def U4Matrix {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) :
    Matrix (Fin L × Fin L) (Fin L × Fin L) ℂ :=
  Matrix.of (u4EntryWithDiag
    (fun i ↦ ∑ m : Fin 16, m4CoeffC net gamma m i * star (m4CoeffC net gamma m i))
    net gamma)

/-- Entrywise formula for Table I's `U4TableMatrix` (`\label{tab:summary}`, lines 328–341). -/
theorem U4TableMatrix_apply {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (ij kl : Fin L × Fin L) :
    U4TableMatrix net gamma ij kl =
      let i := ij.1; let j := ij.2; let k := kl.1; let ℓ := kl.2
      if i = j then
        if k = ℓ then
          if i = k then
            ∑ m : Fin 9,
              m4CoeffC net gamma (Fin.castLE (by decide) m) i *
                star (m4CoeffC net gamma (Fin.castLE (by decide) m) i)
          else m4CoeffC net gamma 8 i * star (m4CoeffC net gamma 8 k)
        else if i = k then
          m4CoeffC net gamma 0 i * star (m4CoeffD net gamma 0 i ℓ) +
            m4CoeffC net gamma 2 i * star (m4CoeffD net gamma 2 i ℓ) +
            m4CoeffC net gamma 4 i * star (m4CoeffD net gamma 4 i ℓ)
        else if i = ℓ then
          m4CoeffC net gamma 1 i * star (m4CoeffD net gamma 1 k i) +
            m4CoeffC net gamma 3 i * star (m4CoeffD net gamma 3 k i) +
            m4CoeffC net gamma 7 i * star (m4CoeffD net gamma 7 k i)
        else 0
      else if k = ℓ then
        if i = k then
          m4CoeffD net gamma 0 i j * star (m4CoeffC net gamma 0 i) +
            m4CoeffD net gamma 2 i j * star (m4CoeffC net gamma 2 i) +
            m4CoeffD net gamma 4 i j * star (m4CoeffC net gamma 4 i)
        else if j = k then
          m4CoeffD net gamma 1 i j * star (m4CoeffC net gamma 1 j) +
            m4CoeffD net gamma 3 i j * star (m4CoeffC net gamma 3 j) +
            m4CoeffD net gamma 7 i j * star (m4CoeffC net gamma 7 j)
        else 0
      else if i = k then
        if j = ℓ then
          ∑ n : Fin 15, m4CoeffD net gamma n i j * star (m4CoeffD net gamma n i j)
        else
          m4CoeffD net gamma 0 k j * star (m4CoeffD net gamma 0 k ℓ) +
            m4CoeffD net gamma 2 k j * star (m4CoeffD net gamma 2 k ℓ) +
            m4CoeffD net gamma 4 k j * star (m4CoeffD net gamma 4 k ℓ)
      else if j = ℓ then
        m4CoeffD net gamma 1 i ℓ * star (m4CoeffD net gamma 1 k ℓ) +
          m4CoeffD net gamma 3 i ℓ * star (m4CoeffD net gamma 3 k ℓ) +
          m4CoeffD net gamma 7 i ℓ * star (m4CoeffD net gamma 7 k ℓ)
      else 0 := by
  rfl

/-- Entrywise formula for the exact fourth-order covariance matrix `U4Matrix`. -/
theorem U4Matrix_apply {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (ij kl : Fin L × Fin L) :
    U4Matrix net gamma ij kl =
      let i := ij.1; let j := ij.2; let k := kl.1; let ℓ := kl.2
      if i = j then
        if k = ℓ then
          if i = k then
            ∑ m : Fin 16, m4CoeffC net gamma m i * star (m4CoeffC net gamma m i)
          else m4CoeffC net gamma 8 i * star (m4CoeffC net gamma 8 k)
        else if i = k then
          m4CoeffC net gamma 0 i * star (m4CoeffD net gamma 0 i ℓ) +
            m4CoeffC net gamma 2 i * star (m4CoeffD net gamma 2 i ℓ) +
            m4CoeffC net gamma 4 i * star (m4CoeffD net gamma 4 i ℓ)
        else if i = ℓ then
          m4CoeffC net gamma 1 i * star (m4CoeffD net gamma 1 k i) +
            m4CoeffC net gamma 3 i * star (m4CoeffD net gamma 3 k i) +
            m4CoeffC net gamma 7 i * star (m4CoeffD net gamma 7 k i)
        else 0
      else if k = ℓ then
        if i = k then
          m4CoeffD net gamma 0 i j * star (m4CoeffC net gamma 0 i) +
            m4CoeffD net gamma 2 i j * star (m4CoeffC net gamma 2 i) +
            m4CoeffD net gamma 4 i j * star (m4CoeffC net gamma 4 i)
        else if j = k then
          m4CoeffD net gamma 1 i j * star (m4CoeffC net gamma 1 j) +
            m4CoeffD net gamma 3 i j * star (m4CoeffC net gamma 3 j) +
            m4CoeffD net gamma 7 i j * star (m4CoeffC net gamma 7 j)
        else 0
      else if i = k then
        if j = ℓ then
          ∑ n : Fin 15, m4CoeffD net gamma n i j * star (m4CoeffD net gamma n i j)
        else
          m4CoeffD net gamma 0 k j * star (m4CoeffD net gamma 0 k ℓ) +
            m4CoeffD net gamma 2 k j * star (m4CoeffD net gamma 2 k ℓ) +
            m4CoeffD net gamma 4 k j * star (m4CoeffD net gamma 4 k ℓ)
      else if j = ℓ then
        m4CoeffD net gamma 1 i ℓ * star (m4CoeffD net gamma 1 k ℓ) +
          m4CoeffD net gamma 3 i ℓ * star (m4CoeffD net gamma 3 k ℓ) +
          m4CoeffD net gamma 7 i ℓ * star (m4CoeffD net gamma 7 k ℓ)
      else 0 := by
  rfl

private lemma diagHop_eq_diagHop {L : ℕ} (i k : Fin L) (u v : Fin 4) :
    diagHop i u = diagHop k v ↔ (u = 0 ∧ v = 0) ∨ (i = k ∧ u = v) := by
  fin_cases u <;> fin_cases v <;> simp [diagHop, eq_comm]

private lemma diagHop_eq_offHop1 {L : ℕ} (i k ℓ : Fin L) (hkl : k ≠ ℓ) (u v : Fin 4) :
    diagHop i u = offHop1 k ℓ hkl v ↔
      (u = 0 ∧ v = 0) ∨ (i = k ∧ u = 1 ∧ v = 1) ∨ (i = ℓ ∧ u = 2 ∧ v = 2) := by
  fin_cases u <;> fin_cases v <;> simp [diagHop, offHop1, eq_comm]

private lemma diagHop_eq_offHop2 {L : ℕ} (i k ℓ : Fin L) (hkl : k ≠ ℓ) (u v : Fin 4) :
    diagHop i u = offHop2 k ℓ hkl v ↔
      (u = 0 ∧ v = 0) ∨ (i = k ∧ u = 2 ∧ v = 1) ∨ (i = ℓ ∧ u = 1 ∧ v = 2) := by
  fin_cases u <;> fin_cases v <;> simp [diagHop, offHop2, eq_comm]

private lemma offHop1_eq_offHop1 {L : ℕ} (i j : Fin L) (hij : i ≠ j) (k ℓ : Fin L) (hkl : k ≠ ℓ)
    (u v : Fin 4) :
    offHop1 i j hij u = offHop1 k ℓ hkl v ↔
      (u = 0 ∧ v = 0) ∨ (i = k ∧ u = 1 ∧ v = 1) ∨ (j = ℓ ∧ u = 2 ∧ v = 2) ∨
        (i = k ∧ j = ℓ ∧ u = 3 ∧ v = 3) := by
  fin_cases u <;> fin_cases v <;> simp [offHop1]

private lemma offHop2_eq_offHop2 {L : ℕ} (i j : Fin L) (hij : i ≠ j) (k ℓ : Fin L) (hkl : k ≠ ℓ)
    (u v : Fin 4) :
    offHop2 i j hij u = offHop2 k ℓ hkl v ↔
      (u = 0 ∧ v = 0) ∨ (i = k ∧ u = 1 ∧ v = 1) ∨ (j = ℓ ∧ u = 2 ∧ v = 2) ∨
        (i = k ∧ j = ℓ ∧ u = 3 ∧ v = 3) := by
  fin_cases u <;> fin_cases v <;> simp [offHop2, and_comm]

private def diagPairInv : Fin 4 × Fin 4 → Fin 16
  | (0, 0) => 8 | (0, 1) => 1 | (0, 2) => 0 | (0, 3) => 9
  | (1, 0) => 2 | (1, 1) => 5 | (1, 2) => 4 | (1, 3) => 12
  | (2, 0) => 3 | (2, 1) => 7 | (2, 2) => 6 | (2, 3) => 13
  | (3, 0) => 10 | (3, 1) => 15 | (3, 2) => 14 | (3, 3) => 11

private def offPairInv : Fin 4 × Fin 4 → Fin 15
  | (0, 0) => 0 | (0, 1) => 0 | (0, 2) => 1 | (0, 3) => 8
  | (1, 0) => 2 | (1, 1) => 4 | (1, 2) => 5 | (1, 3) => 10
  | (2, 0) => 3 | (2, 1) => 6 | (2, 2) => 7 | (2, 3) => 11
  | (3, 0) => 9 | (3, 1) => 12 | (3, 2) => 13 | (3, 3) => 14

private lemma diagPair_injective : Function.Injective diagPair :=
  Function.LeftInverse.injective (by decide : ∀ m : Fin 16, diagPairInv (diagPair m) = m)

private lemma offPair_injective : Function.Injective offPair :=
  Function.LeftInverse.injective (by decide : ∀ n : Fin 15, offPairInv (offPair n) = n)

private lemma diagPair_eq_iff (m : Fin 16) (ab : Fin 4 × Fin 4) :
    diagPair m = ab ↔ m = diagPairInv ab :=
  ⟨by rintro rfl; revert m; decide, by rintro rfl; revert ab; decide⟩

private lemma offPair_ne_zero (n : Fin 15) : offPair n ≠ (0, 0) := by revert n; decide

private lemma offPair_eq_iff (n : Fin 15) {ab : Fin 4 × Fin 4} (hab : ab ≠ (0, 0)) :
    offPair n = ab ↔ n = offPairInv ab :=
  ⟨by rintro rfl; revert n; decide, by rintro rfl; revert hab; revert ab; decide⟩

private lemma m4DiagMode_eq_self {L : ℕ} (i : Fin L) (m n : Fin 16) :
    m4DiagMode i m = m4DiagMode i n ↔ m = n := by
  simp only [m4DiagMode, Prod.mk.injEq, diagHop_eq_diagHop, true_and]
  have h4 (u v : Fin 4) : (u = 0 ∧ v = 0 ∨ u = v) ↔ u = v :=
    ⟨by rintro (⟨rfl, rfl⟩ | rfl) <;> rfl, Or.inr⟩
  rw [h4, h4, ← Prod.ext_iff]; exact diagPair_injective.eq_iff

private lemma m4DiagMode_eq_ne {L : ℕ} {i k : Fin L} (hik : i ≠ k) (m n : Fin 16) :
    m4DiagMode i m = m4DiagMode k n ↔ m = 8 ∧ n = 8 := by
  simp only [m4DiagMode, Prod.mk.injEq, diagHop_eq_diagHop, hik, false_and, or_false]
  rw [and_and_and_comm, ← Prod.mk.injEq, ← Prod.mk.injEq, diagPair_eq_iff, diagPair_eq_iff]; rfl

private lemma m4OffDiagMode_eq_self {L : ℕ} {i j : Fin L} (hij : i ≠ j) (m n : Fin 15) :
    m4OffDiagMode i j hij m = m4OffDiagMode i j hij n ↔ m = n := by
  have h4 (u v : Fin 4) :
      ((u = 0 ∧ v = 0) ∨ (u = 1 ∧ v = 1) ∨ (u = 2 ∧ v = 2) ∨ (u = 3 ∧ v = 3)) ↔ u = v := by
    fin_cases u <;> fin_cases v <;> decide
  simp only [m4OffDiagMode, Prod.mk.injEq, offHop1_eq_offHop1, offHop2_eq_offHop2, true_and, h4,
    ← Prod.ext_iff]
  exact offPair_injective.eq_iff

private lemma pair_match_01 (a b : Fin 4 × Fin 4) (hb : b ≠ (0, 0)) :
    ((a.1 = 0 ∧ b.1 = 0 ∨ a.1 = 1 ∧ b.1 = 1) ∧ (a.2 = 0 ∧ b.2 = 0 ∨ a.2 = 2 ∧ b.2 = 1)) ↔
      (a = (0, 2) ∧ b = (0, 1)) ∨ (a = (1, 0) ∧ b = (1, 0)) ∨ (a = (1, 2) ∧ b = (1, 1)) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp at hb ⊢

private lemma pair_match_02 (a b : Fin 4 × Fin 4) (hb : b ≠ (0, 0)) :
    ((a.1 = 0 ∧ b.1 = 0 ∨ a.1 = 2 ∧ b.1 = 2) ∧ (a.2 = 0 ∧ b.2 = 0 ∨ a.2 = 1 ∧ b.2 = 2)) ↔
      (a = (0, 1) ∧ b = (0, 2)) ∨ (a = (2, 0) ∧ b = (2, 0)) ∨ (a = (2, 1) ∧ b = (2, 2)) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp at hb ⊢

private lemma pair_match_off_row (a b : Fin 4 × Fin 4) (ha : a ≠ (0, 0)) :
    ((a.1 = 0 ∧ b.1 = 0 ∨ a.1 = 1 ∧ b.1 = 1) ∧ (a.2 = 0 ∧ b.2 = 0 ∨ a.2 = 1 ∧ b.2 = 1)) ↔
      (a = (0, 1) ∧ b = (0, 1)) ∨ (a = (1, 0) ∧ b = (1, 0)) ∨ (a = (1, 1) ∧ b = (1, 1)) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp at ha ⊢

private lemma pair_match_off_col (a b : Fin 4 × Fin 4) (ha : a ≠ (0, 0)) :
    ((a.1 = 0 ∧ b.1 = 0 ∨ a.1 = 2 ∧ b.1 = 2) ∧ (a.2 = 0 ∧ b.2 = 0 ∨ a.2 = 2 ∧ b.2 = 2)) ↔
      (a = (0, 2) ∧ b = (0, 2)) ∨ (a = (2, 0) ∧ b = (2, 0)) ∨ (a = (2, 2) ∧ b = (2, 2)) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  fin_cases a1 <;> fin_cases a2 <;> fin_cases b1 <;> fin_cases b2 <;> simp at ha ⊢

private lemma m4DiagMode_eq_offDiag_left {L : ℕ} {k ℓ : Fin L} (hkl : k ≠ ℓ)
    (m : Fin 16) (n : Fin 15) :
    m4DiagMode k m = m4OffDiagMode k ℓ hkl n ↔
      (m = 0 ∧ n = 0) ∨ (m = 2 ∧ n = 2) ∨ (m = 4 ∧ n = 4) := by
  simp only [m4DiagMode, m4OffDiagMode, Prod.mk.injEq, diagHop_eq_offHop1, diagHop_eq_offHop2,
    true_and, hkl, false_and, or_false]
  rw [pair_match_01 _ _ (offPair_ne_zero n), diagPair_eq_iff, diagPair_eq_iff, diagPair_eq_iff,
    offPair_eq_iff n (by decide), offPair_eq_iff n (by decide), offPair_eq_iff n (by decide)]; rfl

private lemma m4DiagMode_eq_offDiag_right {L : ℕ} {k ℓ : Fin L} (hkl : k ≠ ℓ)
    (m : Fin 16) (n : Fin 15) :
    m4DiagMode ℓ m = m4OffDiagMode k ℓ hkl n ↔
      (m = 1 ∧ n = 1) ∨ (m = 3 ∧ n = 3) ∨ (m = 7 ∧ n = 7) := by
  simp only [m4DiagMode, m4OffDiagMode, Prod.mk.injEq, diagHop_eq_offHop1, diagHop_eq_offHop2,
    hkl.symm, false_and, true_and, false_or]
  rw [pair_match_02 _ _ (offPair_ne_zero n), diagPair_eq_iff, diagPair_eq_iff, diagPair_eq_iff,
    offPair_eq_iff n (by decide), offPair_eq_iff n (by decide), offPair_eq_iff n (by decide)]; rfl

private lemma m4DiagMode_ne_offDiag {L : ℕ} {i k ℓ : Fin L} (hkl : k ≠ ℓ) (hik : i ≠ k)
    (hil : i ≠ ℓ) (m : Fin 16) (n : Fin 15) :
    m4DiagMode i m ≠ m4OffDiagMode k ℓ hkl n := by
  simp only [ne_eq, m4DiagMode, m4OffDiagMode, Prod.mk.injEq, diagHop_eq_offHop1,
    diagHop_eq_offHop2, hik, hil, false_and, or_false]
  exact fun ⟨⟨_, hb1⟩, ⟨_, hb2⟩⟩ ↦ offPair_ne_zero n (Prod.ext hb1 hb2)

private lemma m4OffDiagMode_eq_row {L : ℕ} {k j ℓ : Fin L} (hkj : k ≠ j) (hkl : k ≠ ℓ)
    (hjℓ : j ≠ ℓ) (m n : Fin 15) :
    m4OffDiagMode k j hkj m = m4OffDiagMode k ℓ hkl n ↔
      (m = 0 ∧ n = 0) ∨ (m = 2 ∧ n = 2) ∨ (m = 4 ∧ n = 4) := by
  simp only [m4OffDiagMode, Prod.mk.injEq, offHop1_eq_offHop1, offHop2_eq_offHop2, true_and, hjℓ,
    false_and, or_false]
  rw [pair_match_off_row _ _ (offPair_ne_zero m),
    offPair_eq_iff m (by decide), offPair_eq_iff m (by decide), offPair_eq_iff m (by decide),
    offPair_eq_iff n (by decide), offPair_eq_iff n (by decide), offPair_eq_iff n (by decide)]; rfl

private lemma m4OffDiagMode_eq_col {L : ℕ} {i k ℓ : Fin L} (hiℓ : i ≠ ℓ) (hkℓ : k ≠ ℓ)
    (hik : i ≠ k) (m n : Fin 15) :
    m4OffDiagMode i ℓ hiℓ m = m4OffDiagMode k ℓ hkℓ n ↔
      (m = 1 ∧ n = 1) ∨ (m = 3 ∧ n = 3) ∨ (m = 7 ∧ n = 7) := by
  simp only [m4OffDiagMode, Prod.mk.injEq, offHop1_eq_offHop1, offHop2_eq_offHop2, hik, false_and,
    true_and, or_false, false_or]
  rw [pair_match_off_col _ _ (offPair_ne_zero m),
    offPair_eq_iff m (by decide), offPair_eq_iff m (by decide), offPair_eq_iff m (by decide),
    offPair_eq_iff n (by decide), offPair_eq_iff n (by decide), offPair_eq_iff n (by decide)]; rfl

private lemma m4OffDiagMode_ne_disjoint {L : ℕ} {i j k ℓ : Fin L} (hij : i ≠ j) (hkl : k ≠ ℓ)
    (hik : i ≠ k) (hjℓ : j ≠ ℓ) (m n : Fin 15) :
    m4OffDiagMode i j hij m ≠ m4OffDiagMode k ℓ hkl n := by
  simp only [ne_eq, m4OffDiagMode, Prod.mk.injEq, offHop1_eq_offHop1, offHop2_eq_offHop2, hik,
    hjℓ, false_and, or_false]
  exact fun ⟨⟨ha1, _⟩, ⟨ha2, _⟩⟩ ↦ offPair_ne_zero m (Prod.ext ha1 ha2)

private lemma sum_three_matches {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (f : α → β → ℂ) {a₁ a₂ a₃ : α} {b₁ b₂ b₃ : β}
    (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃) (ha23 : a₂ ≠ a₃) :
    (∑ a : α, ∑ b : β,
        if (a = a₁ ∧ b = b₁) ∨ (a = a₂ ∧ b = b₂) ∨ (a = a₃ ∧ b = b₃) then f a b else 0) =
      f a₁ b₁ + f a₂ b₂ + f a₃ b₃ := by
  have hrew (a : α) (b : β) :
      (if (a = a₁ ∧ b = b₁) ∨ (a = a₂ ∧ b = b₂) ∨ (a = a₃ ∧ b = b₃) then f a b else 0) =
        (if a = a₁ ∧ b = b₁ then f a b else 0) + (if a = a₂ ∧ b = b₂ then f a b else 0) +
          (if a = a₃ ∧ b = b₃ then f a b else 0) := by
    by_cases h1 : a = a₁ ∧ b = b₁
    · rcases h1 with ⟨rfl, rfl⟩; simp [ha12, ha13]
    · by_cases h2 : a = a₂ ∧ b = b₂
      · rcases h2 with ⟨rfl, rfl⟩; simp [h1, ha23]
      · by_cases h3 : a = a₃ ∧ b = b₃
        · rcases h3 with ⟨rfl, rfl⟩; simp [ha13.symm, ha23.symm]
        · simp [h1, h2, h3]
  simp_rw [hrew, Finset.sum_add_distrib, ite_and]; simp

/-- Exact identity `matrixMomCov (fun p ↦ M4Matrix net gamma p.1 p.2) = U4Matrix net gamma`,
confirming all 9 off-diagonal / cross-covariance branches of Table I and the 16-term diagonal
formula. -/
theorem matrixMomCov_M4Matrix_eq {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) :
    matrixMomCov (fun p ↦ M4Matrix net gamma p.1 p.2) = U4Matrix net gamma := by
  ext ⟨i, j⟩ ⟨k, ℓ⟩
  rw [matrixMomCov_apply]
  simp only [U4Matrix, Matrix.of_apply, u4EntryWithDiag]
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = ℓ
    · subst hkl
      simp only [↓reduceIte]
      simp_rw [M4Matrix_diag_eq_sum_twoHopBasis]
      rw [integral_sum_twoHopBasis_mul_conj]
      by_cases hik : i = k
      · subst hik; simp [m4DiagMode_eq_self]
      · simp [hik, m4DiagMode_eq_ne hik, ite_and]
    · simp only [↓reduceIte, hkl]
      simp_rw [M4Matrix_diag_eq_sum_twoHopBasis, M4Matrix_offDiag_eq_sum_twoHopBasis _ _ _ hkl]
      rw [integral_sum_twoHopBasis_mul_conj]
      by_cases hik : i = k
      · subst hik; simp only [↓reduceIte, m4DiagMode_eq_offDiag_left hkl]
        exact sum_three_matches _ (by decide) (by decide) (by decide)
      · by_cases hiℓ : i = ℓ
        · subst hiℓ; simp only [hik, ↓reduceIte, m4DiagMode_eq_offDiag_right hkl]
          exact sum_three_matches _ (by decide) (by decide) (by decide)
        · simp [hik, hiℓ, m4DiagMode_ne_offDiag hkl hik hiℓ]
  · by_cases hkl : k = ℓ
    · subst hkl
      simp only [hij, ↓reduceIte]
      simp_rw [M4Matrix_offDiag_eq_sum_twoHopBasis _ _ _ hij, M4Matrix_diag_eq_sum_twoHopBasis]
      rw [integral_sum_twoHopBasis_mul_conj]
      by_cases hik : i = k
      · subst hik
        have hswap (n : Fin 15) (m : Fin 16) :
            (m4OffDiagMode i j hij n = m4DiagMode i m) ↔
              (n = 0 ∧ m = 0) ∨ (n = 2 ∧ m = 2) ∨ (n = 4 ∧ m = 4) := by
          rw [eq_comm, m4DiagMode_eq_offDiag_left hij]; tauto
        simp only [↓reduceIte, hswap]
        exact sum_three_matches _ (by decide) (by decide) (by decide)
      · by_cases hjk : j = k
        · subst hjk
          have hswap (n : Fin 15) (m : Fin 16) :
              (m4OffDiagMode i j hij n = m4DiagMode j m) ↔
                (n = 1 ∧ m = 1) ∨ (n = 3 ∧ m = 3) ∨ (n = 7 ∧ m = 7) := by
            rw [eq_comm, m4DiagMode_eq_offDiag_right hij]; tauto
          simp only [hik, ↓reduceIte, hswap]
          exact sum_three_matches _ (by decide) (by decide) (by decide)
        · have hne (n : Fin 15) (m : Fin 16) : m4OffDiagMode i j hij n ≠ m4DiagMode k m :=
            (m4DiagMode_ne_offDiag hij (Ne.symm hik) (Ne.symm hjk) m n).symm
          simp [hik, hjk, hne]
    · simp only [hij, hkl, ↓reduceIte]
      simp_rw [M4Matrix_offDiag_eq_sum_twoHopBasis _ _ _ hij,
        M4Matrix_offDiag_eq_sum_twoHopBasis _ _ _ hkl]
      rw [integral_sum_twoHopBasis_mul_conj]
      by_cases hik : i = k
      · subst hik
        by_cases hjℓ : j = ℓ
        · subst hjℓ; simp [m4OffDiagMode_eq_self hij]
        · simp only [↓reduceIte, hjℓ, m4OffDiagMode_eq_row hij hkl hjℓ]
          exact sum_three_matches _ (by decide) (by decide) (by decide)
      · by_cases hjℓ : j = ℓ
        · subst hjℓ; simp only [hik, ↓reduceIte, m4OffDiagMode_eq_col hij hkl hik]
          exact sum_three_matches _ (by decide) (by decide) (by decide)
        · simp [hik, hjℓ, m4OffDiagMode_ne_disjoint hij hkl hik hjℓ]

/-- Exact entrywise discrepancy between `U4Matrix` and Table I's `U4TableMatrix`: zero everywhere
except on `(i, i), (i, i)`, where it equals the sum of `|m4CoeffC m i|^2` over `m = 9..15`. -/
theorem U4Matrix_sub_U4TableMatrix_apply {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (ij kl : Fin L × Fin L) :
    U4Matrix net gamma ij kl - U4TableMatrix net gamma ij kl =
      if ij.1 = ij.2 ∧ ij = kl then
        ∑ m ∈ Finset.univ.filter (fun m : Fin 16 ↦ 9 ≤ m.1),
          m4CoeffC net gamma m ij.1 * star (m4CoeffC net gamma m ij.1)
      else 0 := by
  rcases ij with ⟨i, j⟩; rcases kl with ⟨k, ℓ⟩
  simp only [U4Matrix, U4TableMatrix, Matrix.of_apply, u4EntryWithDiag]
  by_cases hij : i = j
  · subst hij
    by_cases hkl : k = ℓ
    · subst hkl
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte, and_self]
        let f : Fin 16 → ℂ := fun m ↦ m4CoeffC net gamma m i * star (m4CoeffC net gamma m i)
        have hsplit := Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset (Fin 16)) (fun m : Fin 16 ↦ 9 ≤ m.1) f
        have hlt : Finset.univ.filter (fun m : Fin 16 ↦ ¬ 9 ≤ m.1) =
            Finset.univ.map (Fin.castLEEmb (by decide : 9 ≤ 16)) := by
          ext m; fin_cases m <;> decide
        rw [hlt, Finset.sum_map] at hsplit
        change (∑ m : Fin 16, f m) - (∑ m : Fin 9, f (Fin.castLEEmb (by decide) m)) = _
        rw [← hsplit, add_sub_cancel_right]
      · have hne : ¬ ((i, i) = (k, k)) := fun h ↦ hik (Prod.mk.inj h).1
        simp [hik, hne]
    · have hne : ¬ ((i, i) = (k, ℓ)) := fun h ↦ hkl ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2)
      simp only [↓reduceIte, hkl, hne, and_false, sub_self]
  · simp [hij]

/-- Under `net.Admissible` and `0 < gamma`, the diagonal discrepancy
`Re (U4Matrix_{(i,i),(i,i)} - U4TableMatrix_{(i,i),(i,i)})` is strictly positive at every relay
`i`. -/
theorem U4Matrix_sub_U4TableMatrix_diag_re_pos {L : ℕ} {net : RelayNetwork L}
    (hnet : net.Admissible) {gamma : ℝ} (hgamma : 0 < gamma) (i : Fin L) :
    0 < (U4Matrix net gamma (i, i) (i, i) - U4TableMatrix net gamma (i, i) (i, i)).re := by
  rw [U4Matrix_sub_U4TableMatrix_apply]
  simp only [↓reduceIte, and_self, Complex.re_sum]
  have hnonneg (m : Fin 16) : 0 ≤ (m4CoeffC net gamma m i * star (m4CoeffC net gamma m i)).re := by
    rw [← ofReal_norm_sq_eq_mul_star, Complex.ofReal_re]; exact sq_nonneg _
  have h11_mem : (11 : Fin 16) ∈ Finset.univ.filter (fun m : Fin 16 ↦ 9 ≤ m.1) := by decide
  have h11_pos : 0 < (m4CoeffC net gamma 11 i * star (m4CoeffC net gamma 11 i)).re := by
    rw [← ofReal_norm_sq_eq_mul_star, Complex.ofReal_re]
    have hc : m4CoeffC net gamma 11 i =
        -((net.Pt / gamma * net.eps ^ 2 * net.eta ^ 2 : ℝ) : ℂ) := by
      simp only [m4CoeffC, Fin.isValue, ↓reduceIte]; push_cast; ring
    have hpos : 0 < net.Pt / gamma * net.eps ^ 2 * net.eta ^ 2 := by
      have := hnet.pt_pos; have := hnet.eps_pos; have := hnet.eta_pos; positivity
    rw [hc, norm_neg, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    exact pow_pos hpos 2
  exact lt_of_lt_of_le h11_pos (Finset.single_le_sum (fun m _ ↦ hnonneg m) h11_mem)

/-! ### 4. Fourth-order moment SOC problem `(16)` and safe approximation -/

private def m4PolyRe {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (i j : Fin L) :
    MvPolynomial (PerturbIdx L) ℝ :=
  if h : i = j then
    sumTwoHopPolyRe Finset.univ (fun m ↦ m4CoeffC net gamma m i) (m4DiagMode i)
  else
    sumTwoHopPolyRe Finset.univ (fun n ↦ m4CoeffD net gamma n i j) (m4OffDiagMode i j h)

private def m4PolyIm {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (i j : Fin L) :
    MvPolynomial (PerturbIdx L) ℝ :=
  if h : i = j then
    sumTwoHopPolyIm Finset.univ (fun m ↦ m4CoeffC net gamma m i) (m4DiagMode i)
  else
    sumTwoHopPolyIm Finset.univ (fun n ↦ m4CoeffD net gamma n i j) (m4OffDiagMode i j h)

private lemma eval_m4PolyRe {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (p : (Fin L → ℂ) × (Fin L → ℂ)) (i j : Fin L) :
    (M4Matrix net gamma p.1 p.2 i j).re =
      MvPolynomial.eval (perturbToReal L p).ofLp (m4PolyRe net gamma i j) := by
  dsimp only [m4PolyRe]; split_ifs with hij
  · subst hij; rw [eval_sumTwoHopPolyRe, M4Matrix_diag_eq_sum_twoHopBasis]
  · rw [eval_sumTwoHopPolyRe, M4Matrix_offDiag_eq_sum_twoHopBasis _ _ _ hij]

private lemma eval_m4PolyIm {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (p : (Fin L → ℂ) × (Fin L → ℂ)) (i j : Fin L) :
    (M4Matrix net gamma p.1 p.2 i j).im =
      MvPolynomial.eval (perturbToReal L p).ofLp (m4PolyIm net gamma i j) := by
  dsimp only [m4PolyIm]; split_ifs with hij
  · subst hij; rw [eval_sumTwoHopPolyIm, M4Matrix_diag_eq_sum_twoHopBasis]
  · rw [eval_sumTwoHopPolyIm, M4Matrix_offDiag_eq_sum_twoHopBasis _ _ _ hij]

private lemma totalDegree_m4PolyRe_le {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (i j : Fin L) :
    (m4PolyRe net gamma i j).totalDegree ≤ 4 := by
  dsimp only [m4PolyRe]; split_ifs with hij <;> exact totalDegree_sumTwoHopPolyRe_le _ _ _

private lemma totalDegree_m4PolyIm_le {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) (i j : Fin L) :
    (m4PolyIm net gamma i j).totalDegree ≤ 4 := by
  dsimp only [m4PolyIm]; split_ifs with hij <;> exact totalDegree_sumTwoHopPolyIm_le _ _ _

private lemma im_frobenius_inner_eq_zero_of_isHermitian {L : ℕ}
    {W M : Matrix (Fin L) (Fin L) ℂ} (hW : W.IsHermitian) (hM : M.IsHermitian) :
    (⟪W, M⟫_ℂ).im = 0 := by
  have hconj : star ⟪W, M⟫_ℂ = ⟪W, M⟫_ℂ := by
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

/-- `U4Matrix net gamma` is Hermitian positive semidefinite for all `net` and `gamma`. -/
theorem U4Matrix_posSemidef {L : ℕ} (net : RelayNetwork L) (gamma : ℝ) :
    (U4Matrix net gamma).PosSemidef := by
  rw [← matrixMomCov_M4Matrix_eq]
  exact (matrixInner_moment_soc_safe (fun p ↦ M4Matrix net gamma p.1 p.2)
    (m4PolyRe net gamma) (m4PolyIm net gamma)
    (eval_m4PolyRe net gamma) (eval_m4PolyIm net gamma)
    (totalDegree_m4PolyRe_le net gamma) (totalDegree_m4PolyIm_le net gamma)).1

/-- Exact second-moment identity `𝔼[‖⟪W, M(x, y)⟫_F‖^2] = ‖U_4^{1/2} vec(W)‖_2^2` for Hermitian
`W` (`\label{sec:3}`, line 269). -/
theorem integral_norm_sq_m4_eq {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    {W : Matrix (Fin L) (Fin L) ℂ} (hW : W.IsHermitian) :
    ∫ p, ‖⟪W, M4Matrix net gamma p.1 p.2⟫_ℂ‖ ^ 2 ∂channelPerturbMeasure L =
      ‖WithLp.toLp 2
        ((CFC.sqrt (U4Matrix net gamma)) *ᵥ (fun ij : Fin L × Fin L ↦ W ij.1 ij.2))‖ ^ 2 := by
  rw [← matrixMomCov_M4Matrix_eq]
  exact ((matrixInner_moment_soc_safe (fun p ↦ M4Matrix net gamma p.1 p.2)
    (m4PolyRe net gamma) (m4PolyIm net gamma)
    (eval_m4PolyRe net gamma) (eval_m4PolyIm net gamma)
    (totalDegree_m4PolyRe_le net gamma) (totalDegree_m4PolyIm_le net gamma)).2 W
      fun p ↦ im_frobenius_inner_eq_zero_of_isHermitian hW
        (M4Matrix_isHermitian net gamma p.1 p.2)).1

/-- Feasibility predicate for the fourth-order moment inequality SDR problem (`\label{main2}`,
Eq. `(16)`): `W ⪰ 0` and `c(ρ) ‖U_4^{1/2} vec(W)‖_2 ≤ a_0(W)`. -/
def IsM4Feasible {L : ℕ} (net : RelayNetwork L) (gamma rho : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) : Prop :=
  W.PosSemidef ∧
    cRho rho *
      ‖WithLp.toLp 2
        ((CFC.sqrt (U4Matrix net gamma)) *ᵥ (fun ij : Fin L × Fin L ↦ W ij.1 ij.2))‖ ≤
      a0Coeff net gamma W

@[simp]
theorem isM4Feasible_def {L : ℕ} (net : RelayNetwork L) (gamma rho : ℝ)
    (W : Matrix (Fin L) (Fin L) ℂ) :
    IsM4Feasible net gamma rho W ↔
      W.PosSemidef ∧
        cRho rho *
          ‖WithLp.toLp 2
            ((CFC.sqrt (U4Matrix net gamma)) *ᵥ (fun ij : Fin L × Fin L ↦ W ij.1 ij.2))‖ ≤
          a0Coeff net gamma W :=
  Iff.rfl

private lemma allFiniteMemLp_sum {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S : Finset α) {f : α → Ω → ℂ}
    (hf : ∀ a ∈ S, AllFiniteMemLp (f a) μ) :
    AllFiniteMemLp (fun ω ↦ ∑ a ∈ S, f a ω) μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using allFiniteMemLp_const μ 0
  | insert a S ha ih =>
    have hrew : (fun ω ↦ ∑ b ∈ insert a S, f b ω) = fun ω ↦ f a ω + ∑ b ∈ S, f b ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma allFiniteMemLp_M4Matrix_entry {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (r s : Fin L) :
    AllFiniteMemLp (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦ M4Matrix net gamma p.1 p.2 r s)
      (channelPerturbMeasure L) := by
  by_cases hrs : r = s
  · subst hrs; simp_rw [M4Matrix_diag_eq_sum_twoHopBasis]
    exact allFiniteMemLp_sum Finset.univ fun m _ ↦
      (allFiniteMemLp_const _ _).mul (allFiniteMemLp_twoHopBasis L _)
  · simp_rw [M4Matrix_offDiag_eq_sum_twoHopBasis _ _ _ hrs]
    exact allFiniteMemLp_sum Finset.univ fun n _ ↦
      (allFiniteMemLp_const _ _).mul (allFiniteMemLp_twoHopBasis L _)

private lemma exists_diag_ne_zero_of_posSemidef {L : ℕ} {W : Matrix (Fin L) (Fin L) ℂ}
    (hW : W.PosSemidef) (hW0 : W ≠ 0) : ∃ i : Fin L, W i i ≠ 0 := by
  classical
  by_contra hall; push Not at hall; apply hW0
  let S := CFC.sqrt W
  have hsq : S * S = W := CFC.sqrt_mul_sqrt_self W hW.nonneg
  have hh : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg W)).isHermitian.eq
  have hS0 : S = 0 := by
    ext k i
    have h1 : ((Sᴴ * S) i i).re = (W i i).re := by rw [hh, hsq]
    rw [hall i, Complex.zero_re, Matrix.mul_apply, Complex.re_sum] at h1
    have hterm (r : Fin L) : ((Sᴴ i r) * S r i).re = ‖S r i‖ ^ 2 := by
      rw [Matrix.conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj,
        Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    simp_rw [hterm] at h1
    have hk := Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ sq_nonneg ‖S r i‖) |>.mp h1
      k (Finset.mem_univ k)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk)
  rw [← hsq, hS0, zero_mul]

private lemma offHop1_ne_quadDiag {L : ℕ} (r s i : Fin L) (hrs : r ≠ s) (u : Fin 4) :
    offHop1 r s hrs u ≠ .quadDiag i := by
  fin_cases u <;> simp [offHop1]

private lemma integral_M4Matrix_entry_quadDiag {L : ℕ} (net : RelayNetwork L) (gamma : ℝ)
    (i r s : Fin L) :
    ∫ p : (Fin L → ℂ) × (Fin L → ℂ),
        M4Matrix net gamma p.1 p.2 r s *
          star (twoHopBasis (.quadDiag i, .quadDiag i) p) ∂channelPerturbMeasure L =
      if r = i ∧ s = i then m4CoeffC net gamma 11 i else 0 := by
  have hrew : (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦
      M4Matrix net gamma p.1 p.2 r s * star (twoHopBasis (.quadDiag i, .quadDiag i) p)) =
      fun p ↦ M4Matrix net gamma p.1 p.2 r s *
        star (∑ _ : Unit, (1 : ℂ) * twoHopBasis (m4DiagMode i 11) p) := by
    ext p; simp [m4DiagMode, diagPair, diagHop]
  rw [hrew]
  by_cases hrs : r = s
  · subst hrs; simp_rw [M4Matrix_diag_eq_sum_twoHopBasis]
    rw [integral_sum_twoHopBasis_mul_conj]
    by_cases hri : r = i
    · subst hri; simp [m4DiagMode_eq_self]
    · simp [hri, m4DiagMode_eq_ne hri]
  · simp_rw [M4Matrix_offDiag_eq_sum_twoHopBasis _ _ _ hrs]
    rw [integral_sum_twoHopBasis_mul_conj]
    have hne (n : Fin 15) : m4OffDiagMode r s hrs n ≠ m4DiagMode i 11 := fun h ↦
      offHop1_ne_quadDiag r s i hrs (offPair n).1
        (by simpa [m4OffDiagMode, m4DiagMode, diagPair, diagHop] using congrArg Prod.fst h)
    have hfalse : ¬ (r = i ∧ s = i) := fun ⟨h1, h2⟩ ↦ hrs (h1.trans h2.symm)
    simp [hfalse, hne]

/-- Every feasible point `W` of Problem `(16)` (`IsM4Feasible`) automatically satisfies
`0 < a0Coeff net gamma W` whenever `net.Admissible`, `0 < gamma`, and `0 < rho`. -/
theorem IsM4Feasible.a0Coeff_pos {L : ℕ} {net : RelayNetwork L} (hnet : net.Admissible)
    {gamma rho : ℝ} (hgamma : 0 < gamma) (hrho : 0 < rho)
    {W : Matrix (Fin L) (Fin L) ℂ} (hfeas : IsM4Feasible net gamma rho W) :
    0 < a0Coeff net gamma W := by
  rcases hfeas with ⟨hW, hsoc⟩
  have hc_pos : 0 < cRho rho := cRho_pos hrho
  let nrm : ℝ := ‖WithLp.toLp 2
    ((CFC.sqrt (U4Matrix net gamma)) *ᵥ (fun ij : Fin L × Fin L ↦ W ij.1 ij.2))‖
  have ha0_nn : 0 ≤ a0Coeff net gamma W := (mul_nonneg hc_pos.le (norm_nonneg _)).trans hsoc
  by_contra hnot_pos
  have ha0_zero : a0Coeff net gamma W = 0 := le_antisymm (not_lt.mp hnot_pos) ha0_nn
  have hnrm_zero : nrm = 0 := by nlinarith [norm_nonneg (WithLp.toLp 2
    ((CFC.sqrt (U4Matrix net gamma)) *ᵥ (fun ij : Fin L × Fin L ↦ W ij.1 ij.2)))]
  have hW_ne : W ≠ 0 := fun h0 ↦ by
    subst h0; rw [a0Coeff_eq, inner_zero_left, Complex.zero_re, sub_zero] at ha0_zero
    linarith [hnet.sigmaDest_pos]
  obtain ⟨i, hWii⟩ := exists_diag_ne_zero_of_posSemidef hW hW_ne
  let F : (Fin L → ℂ) × (Fin L → ℂ) → ℂ := fun p ↦ ⟪W, M4Matrix net gamma p.1 p.2⟫_ℂ
  have hF_lp : AllFiniteMemLp F (channelPerturbMeasure L) := by
    have hF_eq : F = fun p ↦ ∑ r : Fin L, ∑ s : Fin L,
        star (W r s) * M4Matrix net gamma p.1 p.2 r s := by
      ext p; dsimp only [F]
      simp only [Matrix.frobenius_inner_eq_sum_conj_mul, RCLike.star_def]
    rw [hF_eq]
    exact allFiniteMemLp_sum Finset.univ fun r _ ↦
      allFiniteMemLp_sum Finset.univ fun s _ ↦
        (allFiniteMemLp_const _ _).mul (allFiniteMemLp_M4Matrix_entry net gamma r s)
  have hl2 : ∫ p, ‖F p‖ ^ 2 ∂channelPerturbMeasure L = 0 := by
    rw [integral_norm_sq_m4_eq net gamma hW.isHermitian]; exact sq_eq_zero_iff.mpr hnrm_zero
  have hbessel := bessel_single_twoHopBasis_le hF_lp (.quadDiag i, .quadDiag i)
  rw [hl2] at hbessel
  have hproj0 : ∫ p, F p * star (twoHopBasis (.quadDiag i, .quadDiag i) p)
      ∂channelPerturbMeasure L = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hbessel (sq_nonneg _)))
  have hproj_eq : ∫ p, F p * star (twoHopBasis (.quadDiag i, .quadDiag i) p)
      ∂channelPerturbMeasure L = star (W i i) * m4CoeffC net gamma 11 i := by
    let φ := twoHopBasis (L := L) (.quadDiag i, .quadDiag i)
    have hpt : (fun p ↦ F p * star (φ p)) = fun p ↦ ∑ r : Fin L, ∑ s : Fin L,
        star (W r s) * (M4Matrix net gamma p.1 p.2 r s * star (φ p)) := by
      ext p; dsimp only [F]
      simp only [Matrix.frobenius_inner_eq_sum_conj_mul, RCLike.star_def, Finset.sum_mul, mul_assoc]
    have hint (r s : Fin L) : Integrable
        (fun p ↦ star (W r s) * (M4Matrix net gamma p.1 p.2 r s * star (φ p)))
        (channelPerturbMeasure L) :=
      ((allFiniteMemLp_M4Matrix_entry net gamma r s).mul
        (allFiniteMemLp_twoHopBasis L _).star).integrable.const_mul _
    change ∫ p, F p * star (φ p) ∂channelPerturbMeasure L = _
    rw [hpt, integral_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun s _ ↦ hint r s]
    have hinner (r : Fin L) :
        (∑ s : Fin L, ∫ p, star (W r s) * (M4Matrix net gamma p.1 p.2 r s * star (φ p))
          ∂channelPerturbMeasure L) =
          if r = i then star (W i i) * m4CoeffC net gamma 11 i else 0 := by
      trans (∑ s : Fin L, star (W r s) * if r = i ∧ s = i then m4CoeffC net gamma 11 i else 0)
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [integral_const_mul]; dsimp only [φ]; rw [integral_M4Matrix_entry_quadDiag]
      · by_cases hri : r = i
        · subst hri
          simp only [true_and, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
        · simp only [hri, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    trans (∑ r : Fin L, if r = i then star (W i i) * m4CoeffC net gamma 11 i else 0)
    · exact Finset.sum_congr rfl fun r _ ↦
        (integral_finsetSum Finset.univ fun s _ ↦ hint r s).trans (hinner r)
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hproj_eq] at hproj0
  have hc11_ne : m4CoeffC net gamma 11 i ≠ 0 := by
    have hc : m4CoeffC net gamma 11 i =
        -((net.Pt / gamma * net.eps ^ 2 * net.eta ^ 2 : ℝ) : ℂ) := by
      simp only [m4CoeffC, Fin.isValue, ↓reduceIte]; push_cast; ring
    have hpos : 0 < net.Pt / gamma * net.eps ^ 2 * net.eta ^ 2 := by
      have := hnet.pt_pos; have := hnet.eps_pos; have := hnet.eta_pos; positivity
    rw [hc, neg_ne_zero, Complex.ofReal_ne_zero]; exact hpos.ne'
  exact mul_ne_zero (star_ne_zero.mpr hWii) hc11_ne hproj0

/-- **Safe Approximation Theorem for Problem `(16)` (`\label{main2}`)**: if `net.Admissible`,
`0 < gamma`, `0 < rho`, and `W` satisfies `IsM4Feasible net gamma rho W`, then `W` is feasible for
the quartic SDR chance-constrained beamforming problem (`IsOutageFeasibleMat net gamma rho W`). -/
theorem IsM4Feasible.safe_of_admissible {L : ℕ} {net : RelayNetwork L} (hnet : net.Admissible)
    {gamma rho : ℝ} (hgamma : 0 < gamma) (hrho : 0 < rho)
    {W : Matrix (Fin L) (Fin L) ℂ} (hfeas : IsM4Feasible net gamma rho W) :
    IsOutageFeasibleMat net gamma rho W := by
  have ha0 : 0 < a0Coeff net gamma W := hfeas.a0Coeff_pos hnet hgamma hrho
  rcases hfeas with ⟨hW, hsoc⟩
  rw [← matrixMomCov_M4Matrix_eq] at hsoc
  have htail := ((matrixInner_moment_soc_safe (fun p ↦ M4Matrix net gamma p.1 p.2)
    (m4PolyRe net gamma) (m4PolyIm net gamma)
    (eval_m4PolyRe net gamma) (eval_m4PolyIm net gamma)
    (totalDegree_m4PolyRe_le net gamma) (totalDegree_m4PolyIm_le net gamma)).2 W
      fun p ↦ im_frobenius_inner_eq_zero_of_isHermitian hW.isHermitian
        (M4Matrix_isHermitian net gamma p.1 p.2)).2 hrho ha0 hsoc
  rw [isOutageFeasibleMat_def]
  exact ⟨hW, by simpa only [quarticFormQ_eq_m4] using htail⟩

/-! ### 5. Concrete two-relay complex-channel non-vacuity witness -/

/-- Concrete feasibility of `W = Matrix.diagonal ![10, 0]` for `sampleRelayNetwork` at `γ = 1` and
`ρ = 1 / 4`. -/
theorem sampleRelayNetwork_isM4Feasible :
    IsM4Feasible sampleRelayNetwork 1 (1 / 4) (Matrix.diagonal ![10, 0]) := by
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![10, 0]
  have hW_psd : W.PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hexp : Real.exp (-8) < 1 / 4 := by
    have h9 : (9 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp 8]
    rw [Real.exp_neg]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 9) h9).trans_lt (by norm_num)
  have hcRho : cRho (1 / 4) = 2 := by
    rw [cRho_eq_inv_sqrt_of_gt hexp, show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hnorm1 : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; norm_num
  have hnorm2 : ‖(1 : ℂ) - Complex.I‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; norm_num
  have ha0 : a0Coeff sampleRelayNetwork 1 W = 299 / 4 := by
    rw [a0Coeff_eq]
    simp only [Matrix.frobenius_inner_eq_sum_conj_mul, Fin.sum_univ_two, Fin.isValue, W,
      Matrix.diagonal_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      noiseLinkMatrix_apply, signalLinkMatrix_apply, actualChannelF_apply, actualChannelG_apply,
      Pi.zero_apply, mul_zero, add_zero, sampleRelayNetwork_Pt, sampleRelayNetwork_sigmaRelay,
      sampleRelayNetwork_sigmaDest, sampleRelayNetwork_fBar, sampleRelayNetwork_gBar,
      Matrix.cons_val_zero, hnorm2, RCLike.star_def]
    norm_num [Complex.ext_iff]
  let vecW : Fin 2 × Fin 2 → ℂ := fun ij ↦ W ij.1 ij.2
  have hquad_re : (star vecW ⬝ᵥ (U4Matrix sampleRelayNetwork 1 *ᵥ vecW)).re ≤ 200 := by
    have hvec : star vecW ⬝ᵥ (U4Matrix sampleRelayNetwork 1 *ᵥ vecW) =
        (100 : ℂ) * U4Matrix sampleRelayNetwork 1 (0, 0) (0, 0) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
        vecW, W, Matrix.diagonal_apply, Pi.star_apply, ↓reduceIte]
      norm_num; ring
    rw [hvec]
    have hdiag : U4Matrix sampleRelayNetwork 1 (0, 0) (0, 0) =
        ∑ m : Fin 16, m4CoeffC sampleRelayNetwork 1 m 0 *
          star (m4CoeffC sampleRelayNetwork 1 m 0) := by
      simp [U4Matrix, u4EntryWithDiag]
    rw [hdiag, sum_fin16]
    simp only [m4CoeffC, Fin.isValue, Fin.reduceEq, ↓reduceIte, sampleRelayNetwork_Pt,
      sampleRelayNetwork_eps, sampleRelayNetwork_eta, sampleRelayNetwork_sigmaRelay,
      sampleRelayNetwork_fBar, sampleRelayNetwork_gBar, Matrix.cons_val_zero, hnorm1, hnorm2,
      Complex.star_def, map_sub, map_add, map_mul, map_one]
    norm_num [Complex.ext_iff, map_div₀, map_ofNat]
  have hsq : ‖WithLp.toLp 2 ((CFC.sqrt (U4Matrix sampleRelayNetwork 1)) *ᵥ vecW)‖ ^ 2 ≤ 200 := by
    rw [cfcSqrt_norm_sq_eq_re_quad (U4Matrix_posSemidef sampleRelayNetwork 1) vecW]
    exact hquad_re
  rw [isM4Feasible_def]
  refine ⟨hW_psd, ?_⟩
  rw [hcRho, ha0]
  nlinarith [norm_nonneg (WithLp.toLp 2 ((CFC.sqrt (U4Matrix sampleRelayNetwork 1)) *ᵥ vecW))]

/-- Intended-domain non-vacuity and safety bundle on an admissible two-relay network: there exists
an admissible `net : RelayNetwork 2` and nonzero `W` satisfying `IsM4Feasible net 1 (1 / 4) W`,
`0 < a0Coeff net 1 W`, and `IsOutageFeasibleMat net 1 (1 / 4) W`. -/
theorem exists_admissible_isM4Feasible :
    ∃ (net : RelayNetwork 2) (W : Matrix (Fin 2) (Fin 2) ℂ),
      net.Admissible ∧ W ≠ 0 ∧ IsM4Feasible net 1 (1 / 4) W ∧
        0 < a0Coeff net 1 W ∧ IsOutageFeasibleMat net 1 (1 / 4) W :=
  ⟨sampleRelayNetwork, Matrix.diagonal ![10, 0], sampleRelayNetwork_admissible,
    fun h ↦ by simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h,
    sampleRelayNetwork_isM4Feasible,
    sampleRelayNetwork_isM4Feasible.a0Coeff_pos sampleRelayNetwork_admissible zero_lt_one
      (by norm_num),
    sampleRelayNetwork_isM4Feasible.safe_of_admissible sampleRelayNetwork_admissible zero_lt_one
      (by norm_num)⟩

end Papers.arxiv_2101_06907

end
