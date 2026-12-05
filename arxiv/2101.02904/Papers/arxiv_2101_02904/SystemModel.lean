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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# System Model and Sum-Rate Formulation for RIS-Aided Multi-User Systems

This module formalizes Section II of Ma, Guo, Zhang, Fang, and Yuan (`arXiv:2101.02904v1`):
the uniform linear array (ULA) steering vector, line-of-sight (LoS) and Rician fading channel
models, unit-modulus reconfigurable intelligent surface (RIS) phase-shift matrix, base-station
(BS) transmit power constraint, effective user channels, signal-to-interference-plus-noise
ratio (SINR), and the downlink sum-rate maximization objective `(P_1)`.

## Main declarations

- `ulaSteeringVector`, `halfWaveUlaSteeringVector`: ULA array response vector and unit-modulus
  properties.
- `losChannelGH`, `losUserChannelH`, `ricianChannelGH`, `ricianUserChannelH`: LoS and Rician
  BS-RIS and RIS-user channels.
- `IsUnitModulus`, `risPhaseMatrix`, `phaseVectorOfAngles`: RIS phase-shift constraints and
  diagonal reflection matrix.
- `vecNormSq`, `SatisfiesPowerConstraint`, `beamformingMatrix`: BS beamforming vectors and
  total transmit power constraint.
- `equivChannel`, `sinrOfChannels`, `sinr`, `sinrMaxBound`: effective user channels, SINR, and
  Cauchy-Schwarz SINR upper bound.
- `sumRateOfChannels`, `sumRate`: downlink achievable sum rate `(P_1)`.

## Source correspondence

- `Arxiv_MXY.tex` Section II-A (`\label{channel_model_G}`,
  `\label{channel_model_H}`, `\label{ULA}`, `\label{UL}`) and Section II-B (`\label{SINR_Ori}`,
  `\label{PSC}`, `\label{PC}`).
-/

public section

namespace Papers.arxiv_2101_02904

open scoped BigOperators Matrix ComplexConjugate

section GeometryAndChannels

/-- Uniform linear array (ULA) steering vector `a_M(ϱ)` with normalized element spacing
`dOverLambda = d / λ` and angle `ϱ`. -/
noncomputable def ulaSteeringVector (M : ℕ) (dOverLambda ϱ : ℝ) : Fin M → ℂ :=
  fun m ↦ Complex.exp (2 * Real.pi * dOverLambda * (m.1 : ℝ) * Real.sin ϱ * Complex.I)

/-- Half-wavelength ULA steering vector (`d / λ = 1 / 2`). -/
noncomputable def halfWaveUlaSteeringVector (M : ℕ) (ϱ : ℝ) : Fin M → ℂ :=
  ulaSteeringVector M (1 / 2) ϱ

theorem ulaSteeringVector_apply (M : ℕ) (dOverLambda ϱ : ℝ) (m : Fin M) :
    ulaSteeringVector M dOverLambda ϱ m =
      Complex.exp (2 * Real.pi * dOverLambda * (m.1 : ℝ) * Real.sin ϱ * Complex.I) := by
  unfold ulaSteeringVector
  rfl

@[simp]
theorem norm_ulaSteeringVector_apply (M : ℕ) (dOverLambda ϱ : ℝ) (m : Fin M) :
    ‖ulaSteeringVector M dOverLambda ϱ m‖ = 1 := by
  rw [ulaSteeringVector_apply]
  exact_mod_cast Complex.norm_exp_ofReal_mul_I
    (2 * Real.pi * dOverLambda * (m.1 : ℝ) * Real.sin ϱ)

/-- Line-of-sight (LoS) BS-to-RIS channel conjugate transpose `Ḡ^H = a_N^H(η) a_M(ϱ)`. -/
noncomputable def losChannelGH (M N : ℕ) (dOverLambda η ϱ : ℝ) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.vecMulVec (star (ulaSteeringVector N dOverLambda η))
    (ulaSteeringVector M dOverLambda ϱ)

/-- Line-of-sight (LoS) RIS-to-user conjugate transpose channel `h̄_{r,k}^H = a_N(ι_k)`. -/
noncomputable def losUserChannelH (N : ℕ) (dOverLambda ι : ℝ) : Fin N → ℂ :=
  ulaSteeringVector N dOverLambda ι

/-- Rician fading BS-to-RIS channel `G^H` with path-loss factor `d_G` and Rician factor `F_G`. -/
noncomputable def ricianChannelGH {M N : ℕ} (d_G F_G : ℝ)
    (G_barH G_tildeH : Matrix (Fin N) (Fin M) ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  (d_G : ℂ) • ((Real.sqrt (F_G / (F_G + 1)) : ℂ) • G_barH +
    (Real.sqrt (1 / (F_G + 1)) : ℂ) • G_tildeH)

/-- Rician fading RIS-to-user channel `h_{r,k}^H` with path-loss factor `d_rk` and Rician factor
`F_rk`. -/
noncomputable def ricianUserChannelH {N : ℕ} (d_rk F_rk : ℝ)
    (h_barH h_tildeH : Fin N → ℂ) : Fin N → ℂ :=
  (d_rk : ℂ) • ((Real.sqrt (F_rk / (F_rk + 1)) : ℂ) • h_barH +
    (Real.sqrt (1 / (F_rk + 1)) : ℂ) • h_tildeH)

end GeometryAndChannels

section RISAndBeamforming

/-- Unit-modulus constraint `|φ_n| = 1` for every reflecting element `n = 1, ..., N`. -/
def IsUnitModulus {N : ℕ} (φ : Fin N → ℂ) : Prop :=
  ∀ n : Fin N, ‖φ n‖ = 1

theorem isUnitModulus_iff {N : ℕ} (φ : Fin N → ℂ) :
    IsUnitModulus φ ↔ ∀ n : Fin N, ‖φ n‖ = 1 := by
  unfold IsUnitModulus
  exact Iff.rfl

/-- Diagonal RIS phase-shift matrix `Φ = diag(φ)`. -/
def risPhaseMatrix {N : ℕ} (φ : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal φ

@[simp]
theorem risPhaseMatrix_apply_same {N : ℕ} (φ : Fin N → ℂ) (n : Fin N) :
    risPhaseMatrix φ n n = φ n := by
  unfold risPhaseMatrix
  exact Matrix.diagonal_apply_eq φ n

@[simp]
theorem risPhaseMatrix_apply_ne {N : ℕ} (φ : Fin N → ℂ) {i j : Fin N} (hij : i ≠ j) :
    risPhaseMatrix φ i j = 0 := by
  unfold risPhaseMatrix
  exact Matrix.diagonal_apply_ne φ hij

/-- RIS phase-shift vector `φ_n = exp(j θ_n)` generated from phase angles `θ : Fin N → ℝ`. -/
noncomputable def phaseVectorOfAngles {N : ℕ} (θ : Fin N → ℝ) : Fin N → ℂ :=
  fun n ↦ Complex.exp ((θ n : ℂ) * Complex.I)

theorem phaseVectorOfAngles_apply {N : ℕ} (θ : Fin N → ℝ) (n : Fin N) :
    phaseVectorOfAngles θ n = Complex.exp ((θ n : ℂ) * Complex.I) := by
  unfold phaseVectorOfAngles
  rfl

theorem isUnitModulus_phaseVectorOfAngles {N : ℕ} (θ : Fin N → ℝ) :
    IsUnitModulus (phaseVectorOfAngles θ) := by
  intro n
  rw [phaseVectorOfAngles_apply]
  exact Complex.norm_exp_ofReal_mul_I (θ n)

theorem isUnitModulus_ulaSteeringVector (M : ℕ) (dOverLambda ϱ : ℝ) :
    IsUnitModulus (ulaSteeringVector M dOverLambda ϱ) :=
  fun m ↦ norm_ulaSteeringVector_apply M dOverLambda ϱ m

/-- Squared Euclidean norm `‖v‖^2 = ∑_m |v_m|^2` of a complex vector. -/
noncomputable def vecNormSq {M : ℕ} (v : Fin M → ℂ) : ℝ :=
  ∑ m : Fin M, ‖v m‖ ^ 2

theorem vecNormSq_def {M : ℕ} (v : Fin M → ℂ) :
    vecNormSq v = ∑ m : Fin M, ‖v m‖ ^ 2 := by
  unfold vecNormSq
  rfl

@[simp]
theorem vecNormSq_zero (M : ℕ) : vecNormSq (0 : Fin M → ℂ) = 0 := by
  simp [vecNormSq]

theorem vecNormSq_nonneg {M : ℕ} (v : Fin M → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem vecNormSq_eq_zero_iff {M : ℕ} (v : Fin M → ℂ) : vecNormSq v = 0 ↔ v = 0 := by
  rw [vecNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp [funext_iff]

/-- BS total transmit power constraint `∑_{k=1}^K ‖w_k‖^2 ≤ P_T`. -/
def SatisfiesPowerConstraint {M K : ℕ} (P_T : ℝ) (w : Fin K → Fin M → ℂ) : Prop :=
  ∑ k : Fin K, vecNormSq (w k) ≤ P_T

theorem satisfiesPowerConstraint_iff {M K : ℕ} (P_T : ℝ) (w : Fin K → Fin M → ℂ) :
    SatisfiesPowerConstraint P_T w ↔ ∑ k : Fin K, vecNormSq (w k) ≤ P_T := by
  unfold SatisfiesPowerConstraint
  exact Iff.rfl

theorem satisfiesPowerConstraint_zero {M K : ℕ} {P_T : ℝ} (hP : 0 ≤ P_T) :
    SatisfiesPowerConstraint P_T (0 : Fin K → Fin M → ℂ) := by
  simp [SatisfiesPowerConstraint, hP]

/-- Overall BS beamforming matrix `W = [w_1, ..., w_K] ∈ ℂ^{M × K}`. -/
def beamformingMatrix {M K : ℕ} (w : Fin K → Fin M → ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun m k ↦ w k m

@[simp]
theorem beamformingMatrix_apply {M K : ℕ} (w : Fin K → Fin M → ℂ) (m : Fin M) (k : Fin K) :
    beamformingMatrix w m k = w k m := by
  unfold beamformingMatrix
  rfl

end RISAndBeamforming

section EquivalentChannelAndSINR

/-- Equivalent BS-RIS-user channel vector `h_k = G Φ^H h_{r,k}` satisfying
`h_k^H = h_{r,k}^H Φ G^H`. -/
def equivChannel {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (φ : Fin N → ℂ) (k : Fin K) : Fin M → ℂ :=
  fun m ↦ ∑ n : Fin N, G m n * star (φ n) * h_r k n

theorem equivChannel_apply {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (φ : Fin N → ℂ) (k : Fin K) (m : Fin M) :
    equivChannel G h_r φ k m = ∑ n : Fin N, G m n * star (φ n) * h_r k n := by
  unfold equivChannel
  rfl

/-- Matrix-vector representation `h_k^H v = (h_{r,k}^H Φ G^H) v`. -/
theorem dotProduct_equivChannel_eq_matrix {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (φ : Fin N → ℂ) (k : Fin K) (v : Fin M → ℂ) :
    star (equivChannel G h_r φ k) ⬝ᵥ v =
      ((star (h_r k)) ᵥ* (risPhaseMatrix φ * Gᴴ)) ⬝ᵥ v := by
  simp only [dotProduct, Pi.star_apply, equivChannel_apply, Matrix.vecMul, Matrix.mul_apply,
    risPhaseMatrix, Matrix.diagonal_apply, ite_mul, zero_mul, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [star_mul', star_star]
  ring

/-- Downlink SINR `γ_k` for given user effective channels `h : Fin K → Fin M → ℂ` and noise
variance `σ₀Sq`. -/
noncomputable def sinrOfChannels {M K : ℕ} (h : Fin K → Fin M → ℂ) (σ₀Sq : ℝ)
    (w : Fin K → Fin M → ℂ) (k : Fin K) : ℝ :=
  ‖star (h k) ⬝ᵥ w k‖ ^ 2 /
    (∑ i ∈ Finset.univ.erase k, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq)

/-- Downlink SINR `γ_k` in the RIS-aided multi-user system (`\label{SINR_Ori}`). -/
noncomputable def sinr {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (w : Fin K → Fin M → ℂ)
    (φ : Fin N → ℂ) (k : Fin K) : ℝ :=
  sinrOfChannels (equivChannel G h_r φ) σ₀Sq w k

theorem sinr_eq_sinrOfChannels {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (w : Fin K → Fin M → ℂ)
    (φ : Fin N → ℂ) (k : Fin K) :
    sinr G h_r σ₀Sq w φ k = sinrOfChannels (equivChannel G h_r φ) σ₀Sq w k := by
  unfold sinr
  rfl

theorem sinrDenom_pos {M K : ℕ} (h : Fin K → Fin M → ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    (w : Fin K → Fin M → ℂ) (k : Fin K) :
    0 < ∑ i ∈ Finset.univ.erase k, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq := by
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.erase k, ‖star (h k) ⬝ᵥ w i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

theorem sinrOfChannels_nonneg {M K : ℕ} (h : Fin K → Fin M → ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    (w : Fin K → Fin M → ℂ) (k : Fin K) :
    0 ≤ sinrOfChannels h σ₀Sq w k :=
  div_nonneg (sq_nonneg _) (le_of_lt (sinrDenom_pos h hσ w k))

theorem sinr_nonneg {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) (w : Fin K → Fin M → ℂ)
    (φ : Fin N → ℂ) (k : Fin K) :
    0 ≤ sinr G h_r σ₀Sq w φ k :=
  sinrOfChannels_nonneg (equivChannel G h_r φ) hσ w k

/-- Identity `γ_k / (1 + γ_k) = |h_k^H w_k|^2 / (∑_{i=1}^K |h_k^H w_i|^2 + σ₀^2)`. -/
theorem sinrOfChannels_div_one_add {M K : ℕ} (h : Fin K → Fin M → ℂ) {σ₀Sq : ℝ}
    (hσ : 0 < σ₀Sq) (w : Fin K → Fin M → ℂ) (k : Fin K) :
    sinrOfChannels h σ₀Sq w k / (1 + sinrOfChannels h σ₀Sq w k) =
      ‖star (h k) ⬝ᵥ w k‖ ^ 2 / (∑ i : Fin K, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq) := by
  unfold sinrOfChannels
  set a : ℝ := ‖star (h k) ⬝ᵥ w k‖ ^ 2
  set b : ℝ := ∑ i ∈ Finset.univ.erase k, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq
  have hb : 0 < b := sinrDenom_pos h hσ w k
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hab : a + b = ∑ i : Fin K, ‖star (h k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun i : Fin K ↦ ‖star (h k) ⬝ᵥ w i‖ ^ 2) (Finset.mem_univ k)
    dsimp only [a, b]
    linarith
  rw [← hab, one_add_div hb0, add_comm b a, div_div_div_cancel_right₀ hb0]

/-- Cauchy-Schwarz inequality `|u^H v|^2 ≤ ‖u‖^2 ‖v‖^2` for finite complex vectors. -/
theorem norm_dotProduct_sq_le {M : ℕ} (u v : Fin M → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ vecNormSq u * vecNormSq v := by
  have h1 : ‖star u ⬝ᵥ v‖ ≤ ∑ m : Fin M, ‖u m‖ * ‖v m‖ := by
    calc
      ‖star u ⬝ᵥ v‖ = ‖∑ m : Fin M, star (u m) * v m‖ := rfl
      _ ≤ ∑ m : Fin M, ‖star (u m) * v m‖ := norm_sum_le _ _
      _ = ∑ m : Fin M, ‖u m‖ * ‖v m‖ := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [norm_mul, norm_star]
  have h2 : (∑ m : Fin M, ‖u m‖ * ‖v m‖) ^ 2 ≤
      (∑ m : Fin M, ‖u m‖ ^ 2) * (∑ m : Fin M, ‖v m‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m ↦ ‖u m‖) (fun m ↦ ‖v m‖)
  calc
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ m : Fin M, ‖u m‖ * ‖v m‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ vecNormSq u * vecNormSq v := h2

/-- Single-user SINR upper bound `γ_k^{max} = ‖h_k‖^2 P_T / σ₀^2` when all transmit power `P_T`
is allocated to user `k`. -/
noncomputable def sinrMaxBound {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq P_T : ℝ) (φ : Fin N → ℂ) (k : Fin K) : ℝ :=
  vecNormSq (equivChannel G h_r φ k) * P_T / σ₀Sq

theorem sinrMaxBound_def {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq P_T : ℝ) (φ : Fin N → ℂ) (k : Fin K) :
    sinrMaxBound G h_r σ₀Sq P_T φ k = vecNormSq (equivChannel G h_r φ k) * P_T / σ₀Sq := by
  unfold sinrMaxBound
  rfl

/-- Proof that `0 ≤ γ_k ≤ γ_k^{max}` for every power-feasible beamformer `W`. -/
theorem sinr_le_sinrMaxBound {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq)
    {w : Fin K → Fin M → ℂ} (hw : SatisfiesPowerConstraint P_T w)
    (φ : Fin N → ℂ) (k : Fin K) :
    sinr G h_r σ₀Sq w φ k ≤ sinrMaxBound G h_r σ₀Sq P_T φ k := by
  rw [sinr_eq_sinrOfChannels, sinrOfChannels, sinrMaxBound]
  have hdenom : σ₀Sq ≤
      ∑ i ∈ Finset.univ.erase k, ‖star (equivChannel G h_r φ k) ⬝ᵥ w i‖ ^ 2 + σ₀Sq := by
    have hsum : 0 ≤ ∑ i ∈ Finset.univ.erase k, ‖star (equivChannel G h_r φ k) ⬝ᵥ w i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hwk : vecNormSq (w k) ≤ P_T := by
    have hle : vecNormSq (w k) ≤ ∑ i : Fin K, vecNormSq (w i) :=
      Finset.single_le_sum (fun i _ ↦ vecNormSq_nonneg (w i)) (Finset.mem_univ k)
    exact le_trans hle hw
  have hnum : ‖star (equivChannel G h_r φ k) ⬝ᵥ w k‖ ^ 2 ≤
      vecNormSq (equivChannel G h_r φ k) * P_T := by
    calc
      ‖star (equivChannel G h_r φ k) ⬝ᵥ w k‖ ^ 2 ≤
          vecNormSq (equivChannel G h_r φ k) * vecNormSq (w k) :=
        norm_dotProduct_sq_le _ _
      _ ≤ vecNormSq (equivChannel G h_r φ k) * P_T :=
        mul_le_mul_of_nonneg_left hwk (vecNormSq_nonneg _)
  exact div_le_div₀ (mul_nonneg (vecNormSq_nonneg _) (le_trans (vecNormSq_nonneg (w k)) hwk))
    hnum hσ hdenom

/-- Achievable downlink sum rate `f_1 = ∑_{k=1}^K log(1 + γ_k)` for channels `h`. -/
noncomputable def sumRateOfChannels {M K : ℕ} (h : Fin K → Fin M → ℂ) (σ₀Sq : ℝ)
    (w : Fin K → Fin M → ℂ) : ℝ :=
  ∑ k : Fin K, Real.log (1 + sinrOfChannels h σ₀Sq w k)

/-- Achievable downlink sum rate `f_1(W, Φ) = ∑_{k=1}^K log(1 + γ_k)` (`(P_1)`). -/
noncomputable def sumRate {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (w : Fin K → Fin M → ℂ)
    (φ : Fin N → ℂ) : ℝ :=
  sumRateOfChannels (equivChannel G h_r φ) σ₀Sq w

theorem sumRate_eq_sumRateOfChannels {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (w : Fin K → Fin M → ℂ)
    (φ : Fin N → ℂ) :
    sumRate G h_r σ₀Sq w φ = sumRateOfChannels (equivChannel G h_r φ) σ₀Sq w := by
  unfold sumRate
  rfl

theorem sumRate_def {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) (σ₀Sq : ℝ) (w : Fin K → Fin M → ℂ)
    (φ : Fin N → ℂ) :
    sumRate G h_r σ₀Sq w φ = ∑ k : Fin K, Real.log (1 + sinr G h_r σ₀Sq w φ k) := by
  rfl

theorem sumRateOfChannels_nonneg {M K : ℕ} (h : Fin K → Fin M → ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq)
    (w : Fin K → Fin M → ℂ) :
    0 ≤ sumRateOfChannels h σ₀Sq w := by
  unfold sumRateOfChannels
  refine Finset.sum_nonneg fun k _ ↦ Real.log_nonneg ?_
  linarith [sinrOfChannels_nonneg h hσ w k]

theorem sumRate_nonneg {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq : ℝ} (hσ : 0 < σ₀Sq) (w : Fin K → Fin M → ℂ)
    (φ : Fin N → ℂ) :
    0 ≤ sumRate G h_r σ₀Sq w φ :=
  sumRateOfChannels_nonneg (equivChannel G h_r φ) hσ w

theorem sumRate_le_maxBound {M N K : ℕ} (G : Matrix (Fin M) (Fin N) ℂ)
    (h_r : Fin K → Fin N → ℂ) {σ₀Sq P_T : ℝ} (hσ : 0 < σ₀Sq)
    {w : Fin K → Fin M → ℂ} (hw : SatisfiesPowerConstraint P_T w)
    (φ : Fin N → ℂ) :
    sumRate G h_r σ₀Sq w φ ≤
      ∑ k : Fin K, Real.log (1 + sinrMaxBound G h_r σ₀Sq P_T φ k) := by
  rw [sumRate_eq_sumRateOfChannels, sumRateOfChannels]
  simp_rw [← sinr_eq_sinrOfChannels]
  refine Finset.sum_le_sum fun k _ ↦ Real.log_le_log ?_ ?_
  · linarith [sinr_nonneg G h_r hσ w φ k]
  · linarith [sinr_le_sinrMaxBound G h_r hσ hw φ k]

end EquivalentChannelAndSINR

end Papers.arxiv_2101_02904
