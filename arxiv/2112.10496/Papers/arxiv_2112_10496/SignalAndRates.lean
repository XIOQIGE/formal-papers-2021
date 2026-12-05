module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Koolivand, Mohammad Hossein
   Bahonar, Mohammad Sadegh Fazel, "Improving Energy Efficiency of Massive MIMO Relay Systems
   using Power Bisection Allocation for Cell-Edge Users", arXiv:2112.10496 (v1),
   https://arxiv.org/abs/2112.10496, DOI: https://doi.org/10.1109/IranianCEE.2019.8786368.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_10496.ChannelModel
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Hop Signal Propagation, Stochastic Expectations, and Achievable Sum-Rate Calculus

Formalization of deterministic and stochastic signal propagation, second-moment power/SINR
identities, achievable downlink rates, spectral efficiency, univariate monotonicity, derivatives,
strict concavity, and high-power saturation asymptotes in Section II-A (, , ) of Mohammad
Koolivand, Mohammad
Hossein Bahonar, and Mohammad Sadegh Fazel, *Improving Energy Efficiency of Massive MIMO Relay
Systems using Power Bisection Allocation for Cell-Edge Users* (`arXiv:2112.10496v1`), verified
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_10496.RelayChannel.bsTransmit`, `relayReceived`, `truncRelayReceived`,
  `relayTransmit`, `userReceived`, `integral_normSq_bsTransmit`, `integral_normSq_relayTransmit`,
  `userSinr`: two-hop signal vectors, transmit-power expectations, and user SINR.
- `Papers.arxiv_2112_10496.RelayChannel.userRate`, `sumRate`, `spectralEfficiency`,
  `strictConcaveOn_sumRate_relay`, `strictConcaveOn_sumRate_bs`, `sumRate_lt_relayAsymptote`,
  `sumRate_lt_bsAsymptote`: achievable rates, derivatives, strict concavity, and asymptotes.

## Source correspondence

Anchored to `bare_conf.tex` (`arXiv:2112.10496v1`, Section II-A):
- , , : `bsTransmit`, `relayReceived_eq`,
  `truncRelayReceived_eq`, `relayTransmit_eq`, `integral_normSq_bsTransmit`,
  `integral_normSq_relayTransmit`.
- : `userReceived_eq`, `userReceived_apply`, `userSinr`,
  `userSinr_eq_integral_ratio`, `userSinr_eq_rational`.
- , : `userRate`, `sumRate`, `spectralEfficiency`,
  `strictMono_sumRate_relay`, `strictMono_sumRate_bs`, `strictConcaveOn_sumRate_relay`,
  `strictConcaveOn_sumRate_bs`, `sumRate_lt_relayAsymptote`, `sumRate_lt_bsAsymptote`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_10496

open Complex Matrix MeasureTheory
open scoped ComplexConjugate ComplexOrder Matrix

section SignalPropagationAndExpectation

variable {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)

/-- BS transmitted signal vector `x_b = F_b · (J_K · s̃_b) ∈ ℂ^{N_b}`. -/
noncomputable def RelayChannel.bsTransmit (P_b : ℝ) (s_tilde : Fin K → ℂ) : Fin N_b → ℂ :=
  ch.bsPrecoder P_b *ᵥ (truncCols N_r K ch.users_le_relay *ᵥ s_tilde)

theorem RelayChannel.bsTransmit_def (P_b : ℝ) (s_tilde : Fin K → ℂ) : ch.bsTransmit P_b s_tilde =
    ch.bsPrecoder P_b *ᵥ (truncCols N_r K ch.users_le_relay *ᵥ s_tilde) := by rfl

/-- Relay received signal vector `y_r = H_BR · x_b + z_r ∈ ℂ^{N_r}`. -/
noncomputable def RelayChannel.relayReceived (P_b : ℝ) (s_tilde : Fin K → ℂ)
    (z_r : Fin N_r → ℂ) : Fin N_r → ℂ := ch.bsChannel *ᵥ ch.bsTransmit P_b s_tilde + z_r

theorem RelayChannel.relayReceived_def (P_b : ℝ) (s_tilde : Fin K → ℂ) (z_r : Fin N_r → ℂ) :
    ch.relayReceived P_b s_tilde z_r = ch.bsChannel *ᵥ ch.bsTransmit P_b s_tilde + z_r := by rfl

/-- Closed-form relay received signal `y_r = α_b · (J_K · s̃_b) + z_r`. -/
theorem RelayChannel.relayReceived_eq (P_b : ℝ) (s_tilde : Fin K → ℂ) (z_r : Fin N_r → ℂ) :
    ch.relayReceived P_b s_tilde z_r =
      (ch.bsPowerNorm P_b : ℂ) • (truncCols N_r K ch.users_le_relay *ᵥ s_tilde) + z_r := by
  rw [RelayChannel.relayReceived_def, RelayChannel.bsTransmit_def, RelayChannel.bsPrecoder_def,
    Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ch.bsChannel_mul_pinv,
    Matrix.one_mulVec]

/-- Truncated relay received signal `ỹ_r = J_Kᴴ · y_r ∈ ℂ^K`. -/
noncomputable def RelayChannel.truncRelayReceived (P_b : ℝ) (s_tilde : Fin K → ℂ)
    (z_r : Fin N_r → ℂ) : Fin K → ℂ :=
  (truncCols N_r K ch.users_le_relay)ᴴ *ᵥ ch.relayReceived P_b s_tilde z_r

theorem RelayChannel.truncRelayReceived_def (P_b : ℝ) (s_tilde : Fin K → ℂ) (z_r : Fin N_r → ℂ) :
    ch.truncRelayReceived P_b s_tilde z_r =
      (truncCols N_r K ch.users_le_relay)ᴴ *ᵥ ch.relayReceived P_b s_tilde z_r := by rfl

/-- Closed-form truncated relay received signal `ỹ_r = α_b · s̃_b + J_Kᴴ · z_r`. -/
theorem RelayChannel.truncRelayReceived_eq (P_b : ℝ) (s_tilde : Fin K → ℂ) (z_r : Fin N_r → ℂ) :
    ch.truncRelayReceived P_b s_tilde z_r =
      (ch.bsPowerNorm P_b : ℂ) • s_tilde + (truncCols N_r K ch.users_le_relay)ᴴ *ᵥ z_r := by
  rw [RelayChannel.truncRelayReceived_def, ch.relayReceived_eq, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, truncCols_conjTranspose_mul_self, Matrix.one_mulVec]

/-- Relay transmitted signal vector `x_r = W_r · ỹ_r ∈ ℂ^{N_r}`. -/
noncomputable def RelayChannel.relayTransmit (P_b P_r : ℝ) (s_tilde : Fin K → ℂ)
    (z_r : Fin N_r → ℂ) : Fin N_r → ℂ :=
  ch.relayPrecoder P_b P_r *ᵥ ch.truncRelayReceived P_b s_tilde z_r

theorem RelayChannel.relayTransmit_def (P_b P_r : ℝ) (s_tilde : Fin K → ℂ) (z_r : Fin N_r → ℂ) :
    ch.relayTransmit P_b P_r s_tilde z_r =
      ch.relayPrecoder P_b P_r *ᵥ ch.truncRelayReceived P_b s_tilde z_r := by rfl

/-- Closed-form relay transmitted signal `x_r = (α_b α_r) (H_RU† s̃_b) + α_r (H_RU† z̃_r)`. -/
theorem RelayChannel.relayTransmit_eq (P_b P_r : ℝ) (s_tilde : Fin K → ℂ) (z_r : Fin N_r → ℂ) :
    ch.relayTransmit P_b P_r s_tilde z_r =
      ((ch.bsPowerNorm P_b * ch.relayPowerNorm P_b P_r : ℝ) : ℂ) •
          (ch.relayUserChannel.pinv *ᵥ s_tilde) + (ch.relayPowerNorm P_b P_r : ℂ) •
          (ch.relayUserChannel.pinv *ᵥ ((truncCols N_r K ch.users_le_relay)ᴴ *ᵥ z_r)) := by
  rw [RelayChannel.relayTransmit_def, ch.truncRelayReceived_eq, Matrix.mulVec_add,
    RelayChannel.relayPrecoder_def, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
    smul_smul, mul_comm (ch.relayPowerNorm P_b P_r : ℂ) (ch.bsPowerNorm P_b : ℂ),
    ← Complex.ofReal_mul]

/-- User received signal vector `y_u = H_RU · x_r + z_u ∈ ℂ^K`. -/
noncomputable def RelayChannel.userReceived (P_b P_r : ℝ) (s_tilde : Fin K → ℂ)
    (z_r : Fin N_r → ℂ) (z_u : Fin K → ℂ) : Fin K → ℂ :=
  ch.relayUserChannel *ᵥ ch.relayTransmit P_b P_r s_tilde z_r + z_u

theorem RelayChannel.userReceived_def (P_b P_r : ℝ) (s_tilde : Fin K → ℂ) (z_r : Fin N_r → ℂ)
    (z_u : Fin K → ℂ) : ch.userReceived P_b P_r s_tilde z_r z_u =
      ch.relayUserChannel *ᵥ ch.relayTransmit P_b P_r s_tilde z_r + z_u := by rfl

/-- Closed-form user received signal vector `y_u = (α_b α_r) · s̃_b + α_r · z̃_r + z_u`. -/
theorem RelayChannel.userReceived_eq (P_b P_r : ℝ) (s_tilde : Fin K → ℂ) (z_r : Fin N_r → ℂ)
    (z_u : Fin K → ℂ) : ch.userReceived P_b P_r s_tilde z_r z_u =
      ((ch.bsPowerNorm P_b * ch.relayPowerNorm P_b P_r : ℝ) : ℂ) • s_tilde +
        (ch.relayPowerNorm P_b P_r : ℂ) •
          ((truncCols N_r K ch.users_le_relay)ᴴ *ᵥ z_r) + z_u := by
  rw [RelayChannel.userReceived_def, ch.relayTransmit_eq, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ch.relayUserChannel_mul_pinv, Matrix.one_mulVec, Matrix.one_mulVec]

/-- Per-user received signal `y_{u,k} = α_b α_r s̃_{b,k} + α_r z̃_{r,k} + z_{u,k}`. -/
theorem RelayChannel.userReceived_apply (P_b P_r : ℝ) (s_tilde : Fin K → ℂ) (z_r : Fin N_r → ℂ)
    (z_u : Fin K → ℂ) (k : Fin K) : ch.userReceived P_b P_r s_tilde z_r z_u k =
      ((ch.bsPowerNorm P_b * ch.relayPowerNorm P_b P_r : ℝ) : ℂ) * s_tilde k +
        (ch.relayPowerNorm P_b P_r : ℂ) *
          z_r ⟨k.1, lt_of_lt_of_le k.isLt ch.users_le_relay⟩ + z_u k := by
  rw [ch.userReceived_eq]; simp [conjTranspose_truncCols_mulVec_apply]

private lemma trace_realSmul_mul_conjTranspose_re {m n : ℕ} (r : ℝ)
    (M : Matrix (Fin m) (Fin n) ℂ) :
    (Matrix.trace (((r : ℂ) • M) * ((r : ℂ) • M)ᴴ)).re = r ^ 2 * (Matrix.trace (M * Mᴴ)).re := by
  rw [show ((r : ℂ) • M) * ((r : ℂ) • M)ᴴ = ((r ^ 2 : ℝ) : ℂ) • (M * Mᴴ) by
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow, ← sq],
    Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.ofReal_re]

private lemma cross_mulVec_apply_eq {m n p : ℕ} (A₁ : Matrix (Fin m) (Fin n) ℂ) (v₁ : Fin n → ℂ)
    (A₂ : Matrix (Fin m) (Fin p) ℂ) (v₂ : Fin p → ℂ) (i : Fin m) :
    (A₁ *ᵥ v₁) i * star ((A₂ *ᵥ v₂) i) =
      ∑ j : Fin n, ∑ l : Fin p, (A₁ i j * star (A₂ i l)) * (v₁ j * star (v₂ l)) := by
  simp only [Matrix.mulVec, dotProduct, Complex.star_def, map_sum, map_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma integrable_normSq_mulVec_apply {Ω : Type*} [MeasureSpace Ω] {μ : Measure Ω}
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) (v : Ω → Fin n → ℂ)
    (hint : ∀ j₁ j₂, Integrable (fun ω ↦ v ω j₁ * star (v ω j₂)) μ) (i : Fin m) :
    Integrable (fun ω ↦ Complex.normSq ((A *ᵥ v ω) i)) μ := by
  have hintC : Integrable (fun ω ↦ (Complex.normSq ((A *ᵥ v ω) i) : ℂ)) μ := by
    simp_rw [show ∀ ω, (Complex.normSq ((A *ᵥ v ω) i) : ℂ) = ∑ j₁ : Fin n, ∑ j₂ : Fin n,
        (A i j₁ * star (A i j₂)) * (v ω j₁ * star (v ω j₂)) from fun ω ↦ by
      rw [← Complex.mul_conj, ← Complex.star_def]; exact cross_mulVec_apply_eq A (v ω) A (v ω) i]
    exact integrable_finsetSum Finset.univ fun j₁ _ ↦
      integrable_finsetSum Finset.univ fun j₂ _ ↦ (hint j₁ j₂).const_mul _
  simpa using hintC.re

private lemma integral_sum_normSq_mulVec {Ω : Type*} [MeasureSpace Ω] {μ : Measure Ω} {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (v : Ω → Fin n → ℂ) (σ2 : ℝ)
    (hint : ∀ j₁ j₂, Integrable (fun ω ↦ v ω j₁ * star (v ω j₂)) μ)
    (hcov : ∀ j₁ j₂, ∫ ω, v ω j₁ * star (v ω j₂) ∂μ = if j₁ = j₂ then (σ2 : ℂ) else 0) :
    ∫ ω, (∑ i : Fin m, Complex.normSq ((A *ᵥ v ω) i)) ∂μ = σ2 * (Matrix.trace (A * Aᴴ)).re := by
  have hint_in : ∀ (i : Fin m) (j₁ : Fin n), Integrable (fun ω ↦ ∑ j₂ : Fin n,
      (A i j₁ * star (A i j₂)) * (v ω j₁ * star (v ω j₂))) μ :=
    fun i j₁ ↦ integrable_finsetSum Finset.univ fun j₂ _ ↦ (hint j₁ j₂).const_mul _
  have hc : (∫ ω, ((∑ i : Fin m, Complex.normSq ((A *ᵥ v ω) i) : ℝ) : ℂ) ∂μ) =
      ((σ2 * (Matrix.trace (A * Aᴴ)).re : ℝ) : ℂ) := by
    simp_rw [Complex.ofReal_sum, show ∀ ω, (∑ i : Fin m, (Complex.normSq ((A *ᵥ v ω) i) : ℂ)) =
        ∑ i : Fin m, ∑ j₁ : Fin n, ∑ j₂ : Fin n,
          (A i j₁ * star (A i j₂)) * (v ω j₁ * star (v ω j₂)) from fun ω ↦
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← Complex.mul_conj, ← Complex.star_def]
        exact cross_mulVec_apply_eq A (v ω) A (v ω) i]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum Finset.univ fun j₁ _ ↦ hint_in i j₁,
      show (∑ i : Fin m, ∫ ω, (∑ j₁ : Fin n, ∑ j₂ : Fin n,
          (A i j₁ * star (A i j₂)) * (v ω j₁ * star (v ω j₂))) ∂μ) =
          ∑ i : Fin m, ∑ j₁ : Fin n, (A i j₁ * star (A i j₁)) * (σ2 : ℂ) from
        Finset.sum_congr rfl fun i _ ↦ by
          rw [integral_finsetSum _ fun j₁ _ ↦ hint_in i j₁]
          refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
          rw [integral_finsetSum _ fun j₂ _ ↦ (hint j₁ j₂).const_mul _]
          simp_rw [MeasureTheory.integral_const_mul, hcov]; simp]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    push_cast; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hre := congrArg Complex.re hc
  rwa [integral_complex_ofReal, Complex.ofReal_re] at hre

private lemma integral_normSq_add_eq {Ω : Type*} [MeasureSpace Ω] {μ : Measure Ω} (u w : Ω → ℂ)
    (hu : Integrable (fun ω ↦ Complex.normSq (u ω)) μ)
    (hw : Integrable (fun ω ↦ Complex.normSq (w ω)) μ)
    (hcross : Integrable (fun ω ↦ u ω * star (w ω)) μ)
    (horth : ∫ ω, u ω * star (w ω) ∂μ = 0) :
    ∫ ω, Complex.normSq (u ω + w ω) ∂μ =
      (∫ ω, Complex.normSq (u ω) ∂μ) + ∫ ω, Complex.normSq (w ω) ∂μ := by
  have hre_orth : ∫ ω, RCLike.re (u ω * star (w ω)) ∂μ = 0 := by
    have hc := congrArg RCLike.re horth; rwa [← integral_re hcross, map_zero] at hc
  simp_rw [show ∀ ω, Complex.normSq (u ω + w ω) = Complex.normSq (u ω) + Complex.normSq (w ω) +
      2 * RCLike.re (u ω * star (w ω)) from fun ω ↦ by
    rw [Complex.normSq_add]; simp only [Complex.star_def, RCLike.re_eq_complex_re]]
  have hadd1 := integral_add (hu.add hw) (hcross.re.const_mul 2)
  simp only [Pi.add_apply] at hadd1
  rw [hadd1, integral_add hu hw, integral_const_mul, hre_orth, mul_zero, add_zero]

/-- Stochastic BS transmit power expectation identity on a probability space:
`∫ ω, ∑ i, ‖x_b(ω)_i‖^2 ∂μ = P_b` for `P_b ≥ 0`. -/
theorem RelayChannel.integral_normSq_bsTransmit {Ω : Type*} [MeasureSpace Ω]
    {μ : Measure Ω} {P_b : ℝ} (hPb : 0 ≤ P_b) (s_tilde : Ω → Fin K → ℂ)
    (hs_int : ∀ j₁ j₂, Integrable (fun ω ↦ s_tilde ω j₁ * star (s_tilde ω j₂)) μ)
    (hs_cov : ∀ j₁ j₂, ∫ ω, s_tilde ω j₁ * star (s_tilde ω j₂) ∂μ =
      if j₁ = j₂ then 1 else 0) :
    ∫ ω, (∑ i : Fin N_b, Complex.normSq (ch.bsTransmit P_b (s_tilde ω) i)) ∂μ = P_b := by
  let A : Matrix (Fin N_b) (Fin K) ℂ := (ch.bsPowerNorm P_b : ℂ) • ch.bsTruncPinv
  simp_rw [show ∀ ω, ch.bsTransmit P_b (s_tilde ω) = A *ᵥ s_tilde ω from fun ω ↦ by
    dsimp only [A]; rw [RelayChannel.bsTransmit_def, RelayChannel.bsPrecoder_def,
      RelayChannel.bsTruncPinv_def, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.smul_mulVec]]
  rw [integral_sum_normSq_mulVec A s_tilde 1 hs_int (by simpa using hs_cov), one_mul]
  dsimp only [A]; rw [trace_realSmul_mul_conjTranspose_re, ← RelayChannel.bsTraceConst_def,
    ch.bsPowerNorm_sq hPb, div_mul_cancel₀ P_b ch.bsTraceConst_pos.ne']

/-- Stochastic relay transmit power expectation identity on a probability space:
`∫ ω, ∑ i, ‖x_r(ω)_i‖^2 ∂μ = P_r` for `P_r ≥ 0`. -/
theorem RelayChannel.integral_normSq_relayTransmit {Ω : Type*} [MeasureSpace Ω]
    {μ : Measure Ω} (P_b : ℝ) {P_r : ℝ} (hPr : 0 ≤ P_r)
    (s_tilde : Ω → Fin K → ℂ) (z_r : Ω → Fin N_r → ℂ)
    (hs_int : ∀ j₁ j₂, Integrable (fun ω ↦ s_tilde ω j₁ * star (s_tilde ω j₂)) μ)
    (hs_cov : ∀ j₁ j₂, ∫ ω, s_tilde ω j₁ * star (s_tilde ω j₂) ∂μ = if j₁ = j₂ then 1 else 0)
    (hz_int : ∀ i₁ i₂, Integrable (fun ω ↦ z_r ω i₁ * star (z_r ω i₂)) μ)
    (hz_cov : ∀ i₁ i₂, ∫ ω, z_r ω i₁ * star (z_r ω i₂) ∂μ =
      if i₁ = i₂ then (ch.relayNoiseVar : ℂ) else 0)
    (hsz_int : ∀ j i, Integrable (fun ω ↦ s_tilde ω j * star (z_r ω i)) μ)
    (hsz_cov : ∀ j i, ∫ ω, s_tilde ω j * star (z_r ω i) ∂μ = 0) :
    ∫ ω, (∑ i : Fin N_r, Complex.normSq (ch.relayTransmit P_b P_r (s_tilde ω) (z_r ω) i)) ∂μ =
      P_r := by
  let Hpinv := ch.relayUserChannel.pinv; let J := truncCols N_r K ch.users_le_relay
  let A1 : Matrix (Fin N_r) (Fin K) ℂ :=
    ((ch.bsPowerNorm P_b * ch.relayPowerNorm P_b P_r : ℝ) : ℂ) • Hpinv
  let A2 : Matrix (Fin N_r) (Fin N_r) ℂ := (ch.relayPowerNorm P_b P_r : ℂ) • (Hpinv * Jᴴ)
  have hu_int := integrable_normSq_mulVec_apply A1 s_tilde hs_int
  have hw_int := integrable_normSq_mulVec_apply A2 z_r hz_int
  have huw_int : ∀ i, Integrable (fun ω ↦ (A1 *ᵥ s_tilde ω) i * star ((A2 *ᵥ z_r ω) i)) μ :=
    fun i ↦ by
      simp_rw [cross_mulVec_apply_eq A1 _ A2 _ i]
      exact integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun l _ ↦ (hsz_int j l).const_mul _
  have huw_orth : ∀ i, ∫ ω, (A1 *ᵥ s_tilde ω) i * star ((A2 *ᵥ z_r ω) i) ∂μ = 0 := fun i ↦ by
    simp_rw [cross_mulVec_apply_eq A1 _ A2 _ i]
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
      (hsz_int j l).const_mul _]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ (hsz_int j l).const_mul _]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [integral_const_mul, hsz_cov j l, mul_zero]
  have hadd_int : ∀ i, Integrable
      (fun ω ↦ Complex.normSq ((A1 *ᵥ s_tilde ω + A2 *ᵥ z_r ω) i)) μ := fun i ↦ by
    simp_rw [show ∀ ω, Complex.normSq ((A1 *ᵥ s_tilde ω + A2 *ᵥ z_r ω) i) =
        Complex.normSq ((A1 *ᵥ s_tilde ω) i) + Complex.normSq ((A2 *ᵥ z_r ω) i) +
          2 * ((A1 *ᵥ s_tilde ω) i * star ((A2 *ᵥ z_r ω) i)).re from fun ω ↦ by
      rw [Pi.add_apply, Complex.normSq_add]; simp only [Complex.star_def]]
    exact ((hu_int i).add (hw_int i)).add ((huw_int i).re.const_mul 2)
  simp_rw [show ∀ ω, ch.relayTransmit P_b P_r (s_tilde ω) (z_r ω) =
      A1 *ᵥ s_tilde ω + A2 *ᵥ z_r ω from fun ω ↦ by
    rw [ch.relayTransmit_eq]
    simp only [A1, A2, Hpinv, J, Matrix.smul_mulVec, Matrix.mulVec_mulVec]]
  rw [integral_finsetSum _ fun i _ ↦ hadd_int i,
    Finset.sum_congr rfl fun i _ ↦ by
      simpa only [Pi.add_apply] using
        integral_normSq_add_eq _ _ (hu_int i) (hw_int i) (huw_int i) (huw_orth i),
    Finset.sum_add_distrib, ← integral_finsetSum _ fun i _ ↦ hu_int i,
    ← integral_finsetSum _ fun i _ ↦ hw_int i,
    integral_sum_normSq_mulVec A1 s_tilde 1 hs_int (by simpa using hs_cov),
    integral_sum_normSq_mulVec A2 z_r ch.relayNoiseVar hz_int hz_cov]
  have hjj : (Hpinv * Jᴴ) * (Hpinv * Jᴴ)ᴴ = Hpinv * Hpinvᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc Hpinv Jᴴ,
      ← Matrix.mul_assoc Jᴴ J Hpinvᴴ, truncCols_conjTranspose_mul_self, Matrix.one_mul]
  dsimp only [A1, A2]
  rw [trace_realSmul_mul_conjTranspose_re, trace_realSmul_mul_conjTranspose_re, hjj,
    show 1 * ((ch.bsPowerNorm P_b * ch.relayPowerNorm P_b P_r) ^ 2 *
          (Matrix.trace (Hpinv * Hpinvᴴ)).re) +
        ch.relayNoiseVar * (ch.relayPowerNorm P_b P_r ^ 2 * (Matrix.trace (Hpinv * Hpinvᴴ)).re) =
      ch.relayPowerNorm P_b P_r ^ 2 * (ch.bsPowerNorm P_b ^ 2 + ch.relayNoiseVar) *
        (Matrix.trace (Hpinv * Hpinvᴴ)).re by ring]
  dsimp only [Hpinv]; exact ch.relayPowerNorm_sq_mul_trace P_b hPr

/-- Instantaneous received SINR of user `k`: `γ_{u,k} = (α_b^2 α_r^2) / (α_r^2 σ_r^2 + σ_u^2)`. -/
noncomputable def RelayChannel.userSinr (P_b P_r : ℝ) : ℝ :=
  (ch.bsPowerNorm P_b ^ 2 * ch.relayPowerNorm P_b P_r ^ 2) /
    (ch.relayPowerNorm P_b P_r ^ 2 * ch.relayNoiseVar + ch.userNoiseVar)

theorem RelayChannel.userSinr_def (P_b P_r : ℝ) :
    ch.userSinr P_b P_r = (ch.bsPowerNorm P_b ^ 2 * ch.relayPowerNorm P_b P_r ^ 2) /
      (ch.relayPowerNorm P_b P_r ^ 2 * ch.relayNoiseVar + ch.userNoiseVar) := by rfl

@[simp]
theorem RelayChannel.userSinr_zero_left (P_r : ℝ) : ch.userSinr 0 P_r = 0 := by
  rw [RelayChannel.userSinr_def, ch.bsPowerNorm_zero]; simp

@[simp]
theorem RelayChannel.userSinr_zero_right (P_b : ℝ) : ch.userSinr P_b 0 = 0 := by
  rw [RelayChannel.userSinr_def, ch.relayPowerNorm_zero]; simp

/-- Stochastic SINR identification on a probability space: for every user `k`, the ratio of
expected desired-signal power `∫ ω, ‖α_b α_r s̃_{b,k}(ω)‖^2 ∂μ` to expected effective noise power
`∫ ω, ‖α_r z̃_{r,k}(ω) + z_{u,k}(ω)‖^2 ∂μ` equals `ch.userSinr P_b P_r`. -/
theorem RelayChannel.userSinr_eq_integral_ratio {Ω : Type*} [MeasureSpace Ω]
    {μ : Measure Ω} (P_b P_r : ℝ)
    (s_tilde : Ω → Fin K → ℂ) (z_r : Ω → Fin N_r → ℂ) (z_u : Ω → Fin K → ℂ)
    (hs_var : ∀ k, ∫ ω, Complex.normSq (s_tilde ω k) ∂μ = 1)
    (hzr_int : ∀ i, Integrable (fun ω ↦ Complex.normSq (z_r ω i)) μ)
    (hzr_var : ∀ i, ∫ ω, Complex.normSq (z_r ω i) ∂μ = ch.relayNoiseVar)
    (hzu_int : ∀ k, Integrable (fun ω ↦ Complex.normSq (z_u ω k)) μ)
    (hzu_var : ∀ k, ∫ ω, Complex.normSq (z_u ω k) ∂μ = ch.userNoiseVar)
    (hzz_int : ∀ i k, Integrable (fun ω ↦ z_r ω i * star (z_u ω k)) μ)
    (hzz_orth : ∀ i k, ∫ ω, z_r ω i * star (z_u ω k) ∂μ = 0) (k : Fin K) :
    (∫ ω, Complex.normSq
        (((ch.bsPowerNorm P_b * ch.relayPowerNorm P_b P_r : ℝ) : ℂ) * s_tilde ω k) ∂μ) /
      (∫ ω, Complex.normSq
        ((ch.relayPowerNorm P_b P_r : ℂ) *
          z_r ω ⟨k.1, lt_of_lt_of_le k.isLt ch.users_le_relay⟩ + z_u ω k) ∂μ) =
      ch.userSinr P_b P_r := by
  let i_k : Fin N_r := ⟨k.1, lt_of_lt_of_le k.isLt ch.users_le_relay⟩
  have hsig : ∫ ω, Complex.normSq
      (((ch.bsPowerNorm P_b * ch.relayPowerNorm P_b P_r : ℝ) : ℂ) * s_tilde ω k) ∂μ =
      ch.bsPowerNorm P_b ^ 2 * ch.relayPowerNorm P_b P_r ^ 2 := by
    simp_rw [show ∀ ω, Complex.normSq
        (((ch.bsPowerNorm P_b * ch.relayPowerNorm P_b P_r : ℝ) : ℂ) * s_tilde ω k) =
        (ch.bsPowerNorm P_b ^ 2 * ch.relayPowerNorm P_b P_r ^ 2) * Complex.normSq (s_tilde ω k)
      from fun ω ↦ by rw [Complex.normSq_mul, Complex.normSq_ofReal]; ring]
    rw [MeasureTheory.integral_const_mul, hs_var k, mul_one]
  have hnz1_point : ∀ ω, Complex.normSq ((ch.relayPowerNorm P_b P_r : ℂ) * z_r ω i_k) =
      ch.relayPowerNorm P_b P_r ^ 2 * Complex.normSq (z_r ω i_k) := fun ω ↦ by
    rw [Complex.normSq_mul, Complex.normSq_ofReal]; ring
  have hnz : ∫ ω, Complex.normSq
      ((ch.relayPowerNorm P_b P_r : ℂ) * z_r ω i_k + z_u ω k) ∂μ =
      ch.relayPowerNorm P_b P_r ^ 2 * ch.relayNoiseVar + ch.userNoiseVar := by
    rw [integral_normSq_add_eq (fun ω ↦ (ch.relayPowerNorm P_b P_r : ℂ) * z_r ω i_k)
      (fun ω ↦ z_u ω k) (by simp_rw [hnz1_point]; exact (hzr_int i_k).const_mul _) (hzu_int k)
      (by simpa only [mul_assoc] using (hzz_int i_k k).const_mul (ch.relayPowerNorm P_b P_r : ℂ))
      (by simp_rw [mul_assoc]; rw [MeasureTheory.integral_const_mul, hzz_orth i_k k, mul_zero])]
    simp_rw [hnz1_point]; rw [MeasureTheory.integral_const_mul, hzr_var i_k, hzu_var k]
  rw [hsig, hnz, RelayChannel.userSinr_def]

/-- Exact rational reduction of `userSinr` in `(P_b, P_r)` for `P_b ≥ 0`, `P_r ≥ 0`:
`γ_{u,k}(P_b, P_r) = (P_b P_r) / (c_r σ_u^2 P_b + c_b σ_r^2 P_r + c_b c_r σ_r^2 σ_u^2)`. -/
theorem RelayChannel.userSinr_eq_rational {P_b P_r : ℝ} (hPb : 0 ≤ P_b) (hPr : 0 ≤ P_r) :
    ch.userSinr P_b P_r = (P_b * P_r) /
      (ch.relayTraceConst * ch.userNoiseVar * P_b + ch.bsTraceConst * ch.relayNoiseVar * P_r +
        ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar) := by
  rw [RelayChannel.userSinr_def, ch.bsPowerNorm_sq hPb, ch.relayPowerNorm_sq P_b hPr,
    ch.bsPowerNorm_sq hPb]
  have hcb := ch.bsTraceConst_pos; have hcr := ch.relayTraceConst_pos
  have hsr := ch.relayNoiseVar_pos; have hsu := ch.userNoiseVar_pos
  have hden1 : P_b / ch.bsTraceConst + ch.relayNoiseVar ≠ 0 := by positivity
  have hden2 : ch.relayTraceConst * ch.userNoiseVar * P_b +
      ch.bsTraceConst * ch.relayNoiseVar * P_r +
      ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar ≠ 0 := by
    positivity
  field_simp [hcb.ne', hcr.ne', hsr.ne', hsu.ne', hden1, hden2]; ring

/-- Non-negativity `0 ≤ γ_{u,k}(P_b, P_r)` of the user SINR for `P_b ≥ 0`, `P_r ≥ 0`. -/
theorem RelayChannel.userSinr_nonneg {P_b P_r : ℝ} (hPb : 0 ≤ P_b) (hPr : 0 ≤ P_r) :
    0 ≤ ch.userSinr P_b P_r := by
  have := ch.bsTraceConst_pos; have := ch.relayTraceConst_pos
  have := ch.relayNoiseVar_pos; have := ch.userNoiseVar_pos
  rw [ch.userSinr_eq_rational hPb hPr]; positivity

/-- Strict positivity `0 < γ_{u,k}(P_b, P_r)` of the user SINR for `P_b > 0`, `P_r > 0`. -/
theorem RelayChannel.userSinr_pos {P_b P_r : ℝ} (hPb : 0 < P_b) (hPr : 0 < P_r) :
    0 < ch.userSinr P_b P_r := by
  have := ch.bsTraceConst_pos; have := ch.relayTraceConst_pos
  have := ch.relayNoiseVar_pos; have := ch.userNoiseVar_pos
  rw [ch.userSinr_eq_rational hPb.le hPr.le]; positivity

end SignalPropagationAndExpectation

section AchievableRates

variable {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)

/-- Achievable downlink rate of user `k`:
`R_k(P_b, P_r) = (W / 2) * log_2(1 + γ_{u,k}(P_b, P_r))`. -/
noncomputable def RelayChannel.userRate (P_b P_r : ℝ) : ℝ :=
  (ch.bandwidth / 2) * Real.logb 2 (1 + ch.userSinr P_b P_r)

theorem RelayChannel.userRate_def (P_b P_r : ℝ) :
    ch.userRate P_b P_r = (ch.bandwidth / 2) * Real.logb 2 (1 + ch.userSinr P_b P_r) := by rfl

@[simp]
theorem RelayChannel.userRate_zero_left (P_r : ℝ) : ch.userRate 0 P_r = 0 := by
  rw [RelayChannel.userRate_def, ch.userSinr_zero_left, add_zero, Real.logb_one, mul_zero]

@[simp]
theorem RelayChannel.userRate_zero_right (P_b : ℝ) : ch.userRate P_b 0 = 0 := by
  rw [RelayChannel.userRate_def, ch.userSinr_zero_right, add_zero, Real.logb_one, mul_zero]

/-- Non-negativity `0 ≤ R_k(P_b, P_r)` of per-user rate for `P_b ≥ 0`, `P_r ≥ 0`. -/
theorem RelayChannel.userRate_nonneg {P_b P_r : ℝ} (hPb : 0 ≤ P_b) (hPr : 0 ≤ P_r) :
    0 ≤ ch.userRate P_b P_r := by
  rw [RelayChannel.userRate_def]
  exact mul_nonneg (div_nonneg ch.bandwidth_pos.le two_pos.le)
    (Real.logb_nonneg one_lt_two (by linarith [ch.userSinr_nonneg hPb hPr]))

/-- Strict positivity `0 < R_k(P_b, P_r)` of per-user rate for `P_b > 0`, `P_r > 0`. -/
theorem RelayChannel.userRate_pos {P_b P_r : ℝ} (hPb : 0 < P_b) (hPr : 0 < P_r) :
    0 < ch.userRate P_b P_r := by
  rw [RelayChannel.userRate_def]
  exact mul_pos (div_pos ch.bandwidth_pos two_pos)
    (Real.logb_pos one_lt_two (by linarith [ch.userSinr_pos hPb hPr]))

/-- Total downlink achievable sum rate `R_sum(P_b, P_r) = ∑_{k=1}^K R_k(P_b, P_r)`. -/
noncomputable def RelayChannel.sumRate (P_b P_r : ℝ) : ℝ := ∑ _k : Fin K, ch.userRate P_b P_r

theorem RelayChannel.sumRate_def (P_b P_r : ℝ) :
    ch.sumRate P_b P_r = ∑ _k : Fin K, ch.userRate P_b P_r := by rfl

/-- Closed-form sum rate `R_sum(P_b, P_r) = K * ((W / 2) * log_2(1 + γ_u(P_b, P_r)))`. -/
@[simp, grind =]
theorem RelayChannel.sumRate_eq_mul_userRate (P_b P_r : ℝ) :
    ch.sumRate P_b P_r = (K : ℝ) * ch.userRate P_b P_r := by
  rw [RelayChannel.sumRate_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

theorem RelayChannel.sumRate_zero_left (P_r : ℝ) : ch.sumRate 0 P_r = 0 := by
  rw [ch.sumRate_eq_mul_userRate, ch.userRate_zero_left, mul_zero]

theorem RelayChannel.sumRate_zero_right (P_b : ℝ) : ch.sumRate P_b 0 = 0 := by
  rw [ch.sumRate_eq_mul_userRate, ch.userRate_zero_right, mul_zero]

/-- Closed-form natural-logarithm representation of `sumRate` for `P_b ≥ 0`, `P_r ≥ 0`:
`R_sum(P_b, P_r) = ((K * W) / (2 * log 2)) * log(1 + γ_u(P_b, P_r))`. -/
theorem RelayChannel.sumRate_eq_mul_log {P_b P_r : ℝ} (hPb : 0 ≤ P_b) (hPr : 0 ≤ P_r) :
    ch.sumRate P_b P_r = ((K : ℝ) * ch.bandwidth / (2 * Real.log 2)) *
      Real.log ((P_b + ch.bsTraceConst * ch.relayNoiseVar) *
        (P_r + ch.relayTraceConst * ch.userNoiseVar) /
        (ch.relayTraceConst * ch.userNoiseVar * P_b +
          ch.bsTraceConst * ch.relayNoiseVar * P_r +
          ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar)) := by
  have := ch.bsTraceConst_pos; have := ch.relayTraceConst_pos
  have := ch.relayNoiseVar_pos; have := ch.userNoiseVar_pos
  rw [ch.sumRate_eq_mul_userRate, RelayChannel.userRate_def, Real.logb,
    ch.userSinr_eq_rational hPb hPr, one_add_div (by positivity),
    show ch.relayTraceConst * ch.userNoiseVar * P_b + ch.bsTraceConst * ch.relayNoiseVar * P_r +
        ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar + P_b * P_r =
      (P_b + ch.bsTraceConst * ch.relayNoiseVar) * (P_r + ch.relayTraceConst * ch.userNoiseVar)
      by ring]; ring

/-- Strict positivity `0 < R_sum(P_b, P_r)` for `P_b > 0`, `P_r > 0`. -/
theorem RelayChannel.sumRate_pos {P_b P_r : ℝ} (hPb : 0 < P_b) (hPr : 0 < P_r) :
    0 < ch.sumRate P_b P_r := by
  rw [ch.sumRate_eq_mul_userRate]; exact mul_pos (Nat.cast_pos.mpr ch.users_pos)
    (ch.userRate_pos hPb hPr)

/-- Non-negativity `0 ≤ R_sum(P_b, P_r)` for `P_b ≥ 0`, `P_r ≥ 0`. -/
theorem RelayChannel.sumRate_nonneg {P_b P_r : ℝ} (hPb : 0 ≤ P_b) (hPr : 0 ≤ P_r) :
    0 ≤ ch.sumRate P_b P_r := by
  rw [ch.sumRate_eq_mul_userRate]
  exact mul_nonneg (Nat.cast_nonneg K) (ch.userRate_nonneg hPb hPr)

/-- Joint continuity of `(P_b, P_r) ↦ R_sum(P_b, P_r)` on `[0, ∞) × [0, ∞)`. -/
theorem RelayChannel.continuousOn_sumRate :
    ContinuousOn (fun p : ℝ × ℝ ↦ ch.sumRate p.1 p.2) (Set.Ici 0 ×ˢ Set.Ici 0) := by
  have := ch.bsTraceConst_pos; have := ch.relayTraceConst_pos
  have := ch.relayNoiseVar_pos; have := ch.userNoiseVar_pos
  have hnum : ContinuousOn (fun p : ℝ × ℝ ↦
      (p.1 + ch.bsTraceConst * ch.relayNoiseVar) * (p.2 + ch.relayTraceConst * ch.userNoiseVar))
      (Set.Ici 0 ×ˢ Set.Ici 0) :=
    ((continuous_fst.add continuous_const).mul (continuous_snd.add continuous_const)).continuousOn
  have hden : ContinuousOn (fun p : ℝ × ℝ ↦
      ch.relayTraceConst * ch.userNoiseVar * p.1 + ch.bsTraceConst * ch.relayNoiseVar * p.2 +
        ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar)
      (Set.Ici 0 ×ˢ Set.Ici 0) :=
    (((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).add
      continuous_const).continuousOn
  have hfrac := hnum.div hden fun p ⟨(hx : 0 ≤ p.1), (hy : 0 ≤ p.2)⟩ ↦
    (show 0 < ch.relayTraceConst * ch.userNoiseVar * p.1 +
      ch.bsTraceConst * ch.relayNoiseVar * p.2 +
      ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar by positivity).ne'
  refine (continuousOn_const.mul (hfrac.log fun p ⟨(hx : 0 ≤ p.1), (hy : 0 ≤ p.2)⟩ ↦ ?_)).congr
    fun _ ⟨hx, hy⟩ ↦ ch.sumRate_eq_mul_log hx hy
  exact (div_pos (by positivity) (by positivity)).ne'

private lemma hasDerivWithinAt_log_ratio {C0 A B C : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    {g : ℝ → ℝ}
    (hg : ∀ x : ℝ, 0 ≤ x → g x = C0 * Real.log (A * (x + B) / (C * (x + B) + B * (A - C))))
    (hD : 0 < B * (A - C)) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt g
      (C0 * ((B * (A - C)) / ((x + B) * (C * (x + B) + B * (A - C))))) (Set.Ici 0) x := by
  set D := B * (A - C)
  have hxB : x + B ≠ 0 := (add_pos_of_nonneg_of_pos hx hB).ne'
  have hden : 0 < C * (x + B) + D := by positivity
  have hd1 : HasDerivAt (fun t ↦ t + B) 1 x := (hasDerivAt_id x).add_const B
  have hd2 : HasDerivAt (fun t ↦ C * (t + B) + D) C x := by
    simpa only [mul_one] using (hd1.const_mul C).add_const D
  have hd := (((hasDerivAt_const x (Real.log A)).add
    (by simpa only [one_div] using hd1.log hxB)).sub (hd2.log hden.ne')).const_mul C0
  rw [show C0 * (0 + (x + B)⁻¹ - C / (C * (x + B) + D)) =
    C0 * (D / ((x + B) * (C * (x + B) + D))) by field_simp [hxB, hden.ne']; ring] at hd
  have heq : Set.EqOn g (fun t ↦ C0 * (Real.log A + Real.log (t + B) -
      Real.log (C * (t + B) + D))) (Set.Ici 0) := fun t (ht : 0 ≤ t) ↦ by
    dsimp only; rw [hg t ht]
    have htB : 0 < t + B := add_pos_of_nonneg_of_pos ht hB
    have hdt : 0 < C * (t + B) + D := by positivity
    rw [Real.log_div (mul_pos hA htB).ne' hdt.ne', Real.log_mul hA.ne' htB.ne']
  exact hd.hasDerivWithinAt.congr heq (heq hx)

private lemma strictAntiOn_log_linear_ratio_deriv (C0 B C D : ℝ)
    (hC0 : 0 < C0) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) :
    StrictAntiOn (fun x ↦ C0 * (D / ((x + B) * (C * (x + B) + D)))) (Set.Ici 0) :=
  fun x (_ : 0 ≤ x) _ (_ : 0 ≤ _) hxy ↦ by
    dsimp only; have h1 : 0 < x + B := by positivity
    have h2 : 0 < C * (x + B) + D := by positivity
    exact mul_lt_mul_of_pos_left (div_lt_div_of_pos_left hD (mul_pos h1 h2)
      (mul_lt_mul'' (by linarith) (by nlinarith) h1.le h2.le)) hC0

include K N_r N_b in
/-- Within-`[0, ∞)` derivative of `P_r ↦ R_sum(P_b, P_r)` for fixed `P_b > 0`. -/
theorem RelayChannel.hasDerivWithinAt_sumRate_relay (ch : RelayChannel K N_r N_b)
    {P_b : ℝ} (hPb : 0 < P_b) {P_r : ℝ} (hPr : 0 ≤ P_r) :
    HasDerivWithinAt (fun x ↦ ch.sumRate P_b x)
      (((K : ℝ) * ch.bandwidth / (2 * Real.log 2)) *
        ((ch.relayTraceConst * ch.userNoiseVar * P_b) /
          ((P_r + ch.relayTraceConst * ch.userNoiseVar) *
            (ch.relayTraceConst * ch.userNoiseVar * P_b +
              ch.bsTraceConst * ch.relayNoiseVar * P_r +
              ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar))))
      (Set.Ici 0) P_r := by
  have hB := mul_pos ch.relayTraceConst_pos ch.userNoiseVar_pos
  have hC := mul_pos ch.bsTraceConst_pos ch.relayNoiseVar_pos
  have hd := hasDerivWithinAt_log_ratio (C0 := (K : ℝ) * ch.bandwidth / (2 * Real.log 2))
    (add_pos hPb hC) hB hC (g := fun x ↦ ch.sumRate P_b x)
    (fun x hx ↦ by rw [ch.sumRate_eq_mul_log hPb.le hx]; congr 3; ring)
    (by convert mul_pos hB hPb using 1; ring) hPr
  convert hd using 2; ring

include K N_r N_b in
/-- Derivative of `P_r ↦ R_sum(P_b, P_r)` on `(0, ∞)` for fixed `P_b > 0`. -/
theorem RelayChannel.hasDerivAt_sumRate_relay (ch : RelayChannel K N_r N_b)
    {P_b P_r : ℝ} (hPb : 0 < P_b) (hPr : 0 < P_r) :
    HasDerivAt (fun x ↦ ch.sumRate P_b x)
      (((K : ℝ) * ch.bandwidth / (2 * Real.log 2)) *
        ((ch.relayTraceConst * ch.userNoiseVar * P_b) /
          ((P_r + ch.relayTraceConst * ch.userNoiseVar) *
            (ch.relayTraceConst * ch.userNoiseVar * P_b +
              ch.bsTraceConst * ch.relayNoiseVar * P_r +
              ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar))))
      P_r :=
  (ch.hasDerivWithinAt_sumRate_relay hPb hPr.le).hasDerivAt (Ici_mem_nhds hPr)

include K N_r N_b in
/-- Strict concavity of `P_r ↦ R_sum(P_b, P_r)` on `[0, ∞)` for fixed `P_b > 0`. -/
theorem RelayChannel.strictConcaveOn_sumRate_relay (ch : RelayChannel K N_r N_b)
    {P_b : ℝ} (hPb : 0 < P_b) :
    StrictConcaveOn ℝ (Set.Ici 0) (fun P_r ↦ ch.sumRate P_b P_r) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    (fun x hx ↦ (ch.hasDerivWithinAt_sumRate_relay hPb hx).continuousWithinAt) ?_
  rw [interior_Ici]; have hB := mul_pos ch.relayTraceConst_pos ch.userNoiseVar_pos
  refine ((strictAntiOn_log_linear_ratio_deriv _ _ _ _
    (div_pos (mul_pos (Nat.cast_pos.mpr ch.users_pos) ch.bandwidth_pos)
      (mul_pos two_pos (Real.log_pos one_lt_two)))
    hB (mul_pos ch.bsTraceConst_pos ch.relayNoiseVar_pos) (mul_pos hB hPb)).mono
    Set.Ioi_subset_Ici_self).congr fun x (hx : 0 < x) ↦ ?_
  rw [(ch.hasDerivAt_sumRate_relay hPb hx).deriv]; dsimp only; ring

include K N_r N_b in
/-- Within-`[0, ∞)` derivative of `P_b ↦ R_sum(P_b, P_r)` for fixed `P_r > 0`. -/
theorem RelayChannel.hasDerivWithinAt_sumRate_bs (ch : RelayChannel K N_r N_b)
    {P_r : ℝ} (hPr : 0 < P_r) {P_b : ℝ} (hPb : 0 ≤ P_b) :
    HasDerivWithinAt (fun x ↦ ch.sumRate x P_r)
      (((K : ℝ) * ch.bandwidth / (2 * Real.log 2)) *
        ((ch.bsTraceConst * ch.relayNoiseVar * P_r) /
          ((P_b + ch.bsTraceConst * ch.relayNoiseVar) *
            (ch.relayTraceConst * ch.userNoiseVar * P_b +
              ch.bsTraceConst * ch.relayNoiseVar * P_r +
              ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar))))
      (Set.Ici 0) P_b := by
  have hB := mul_pos ch.bsTraceConst_pos ch.relayNoiseVar_pos
  have hC := mul_pos ch.relayTraceConst_pos ch.userNoiseVar_pos
  have hd := hasDerivWithinAt_log_ratio (C0 := (K : ℝ) * ch.bandwidth / (2 * Real.log 2))
    (add_pos hPr hC) hB hC (g := fun x ↦ ch.sumRate x P_r)
    (fun x hx ↦ by
      rw [ch.sumRate_eq_mul_log hx hPr.le]; congr 2; rw [mul_comm (x + _) _]; congr 1; ring)
    (by convert mul_pos hB hPr using 1; ring) hPb
  convert hd using 2; ring

include K N_r N_b in
/-- Derivative of `P_b ↦ R_sum(P_b, P_r)` on `(0, ∞)` for fixed `P_r > 0`. -/
theorem RelayChannel.hasDerivAt_sumRate_bs (ch : RelayChannel K N_r N_b)
    {P_b P_r : ℝ} (hPb : 0 < P_b) (hPr : 0 < P_r) :
    HasDerivAt (fun x ↦ ch.sumRate x P_r)
      (((K : ℝ) * ch.bandwidth / (2 * Real.log 2)) *
        ((ch.bsTraceConst * ch.relayNoiseVar * P_r) /
          ((P_b + ch.bsTraceConst * ch.relayNoiseVar) *
            (ch.relayTraceConst * ch.userNoiseVar * P_b +
              ch.bsTraceConst * ch.relayNoiseVar * P_r +
              ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar))))
      P_b :=
  (ch.hasDerivWithinAt_sumRate_bs hPr hPb.le).hasDerivAt (Ici_mem_nhds hPb)

include K N_r N_b in
/-- Strict concavity of `P_b ↦ R_sum(P_b, P_r)` on `[0, ∞)` for fixed `P_r > 0`. -/
theorem RelayChannel.strictConcaveOn_sumRate_bs (ch : RelayChannel K N_r N_b)
    {P_r : ℝ} (hPr : 0 < P_r) :
    StrictConcaveOn ℝ (Set.Ici 0) (fun P_b ↦ ch.sumRate P_b P_r) := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    (fun x hx ↦ (ch.hasDerivWithinAt_sumRate_bs hPr hx).continuousWithinAt) ?_
  rw [interior_Ici]; have hB := mul_pos ch.bsTraceConst_pos ch.relayNoiseVar_pos
  refine ((strictAntiOn_log_linear_ratio_deriv _ _ _ _
    (div_pos (mul_pos (Nat.cast_pos.mpr ch.users_pos) ch.bandwidth_pos)
      (mul_pos two_pos (Real.log_pos one_lt_two)))
    hB (mul_pos ch.relayTraceConst_pos ch.userNoiseVar_pos) (mul_pos hB hPr)).mono
    Set.Ioi_subset_Ici_self).congr fun x (hx : 0 < x) ↦ ?_
  rw [(ch.hasDerivAt_sumRate_bs hx hPr).deriv]; dsimp only; ring

/-- Strict monotonicity of `P_r ↦ R_sum(P_b, P_r)` on `[0, ∞)` for fixed `P_b > 0`. -/
theorem RelayChannel.strictMono_sumRate_relay {P_b : ℝ} (hPb : 0 < P_b) :
    StrictMonoOn (fun P_r ↦ ch.sumRate P_b P_r) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x hx ↦ (ch.hasDerivWithinAt_sumRate_relay hPb hx).continuousWithinAt) fun x hx ↦ ?_
  have hx' : 0 < x := by rwa [interior_Ici] at hx
  rw [(ch.hasDerivAt_sumRate_relay hPb hx').deriv]
  have := ch.bsTraceConst_pos; have := ch.relayTraceConst_pos
  have := ch.relayNoiseVar_pos; have := ch.userNoiseVar_pos
  have : (0 : ℝ) < K := Nat.cast_pos.mpr ch.users_pos
  have := ch.bandwidth_pos; have := Real.log_pos one_lt_two; positivity

/-- Strict monotonicity of `P_b ↦ R_sum(P_b, P_r)` on `[0, ∞)` for fixed `P_r > 0`. -/
theorem RelayChannel.strictMono_sumRate_bs {P_r : ℝ} (hPr : 0 < P_r) :
    StrictMonoOn (fun P_b ↦ ch.sumRate P_b P_r) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x hx ↦ (ch.hasDerivWithinAt_sumRate_bs hPr hx).continuousWithinAt) fun x hx ↦ ?_
  have hx' : 0 < x := by rwa [interior_Ici] at hx
  rw [(ch.hasDerivAt_sumRate_bs hx' hPr).deriv]
  have := ch.bsTraceConst_pos; have := ch.relayTraceConst_pos
  have := ch.relayNoiseVar_pos; have := ch.userNoiseVar_pos
  have : (0 : ℝ) < K := Nat.cast_pos.mpr ch.users_pos
  have := ch.bandwidth_pos; have := Real.log_pos one_lt_two; positivity

/-- Downlink spectral efficiency `SE(P_b, P_r) = R_sum(P_b, P_r) / W` (bits/s/Hz). -/
noncomputable def RelayChannel.spectralEfficiency (P_b P_r : ℝ) : ℝ :=
  ch.sumRate P_b P_r / ch.bandwidth

theorem RelayChannel.spectralEfficiency_def (P_b P_r : ℝ) :
    ch.spectralEfficiency P_b P_r = ch.sumRate P_b P_r / ch.bandwidth := by rfl

/-- Bandwidth-free closed form `SE(P_b, P_r) = (K / 2) * log_2(1 + γ_u(P_b, P_r))`. -/
theorem RelayChannel.spectralEfficiency_eq_mul_logb (P_b P_r : ℝ) :
    ch.spectralEfficiency P_b P_r = ((K : ℝ) / 2) * Real.logb 2 (1 + ch.userSinr P_b P_r) := by
  rw [RelayChannel.spectralEfficiency_def, ch.sumRate_eq_mul_userRate, RelayChannel.userRate_def]
  have hW : ch.bandwidth ≠ 0 := ch.bandwidth_pos.ne'; field_simp [hW]

/-- Strict monotonicity of `P_r ↦ SE(P_b, P_r)` on `[0, ∞)` for fixed `P_b > 0`. -/
theorem RelayChannel.strictMono_spectralEfficiency_relay {P_b : ℝ} (hPb : 0 < P_b) :
    StrictMonoOn (fun P_r ↦ ch.spectralEfficiency P_b P_r) (Set.Ici 0) := fun _ hx _ hy hxy ↦ by
  dsimp only; rw [RelayChannel.spectralEfficiency_def, RelayChannel.spectralEfficiency_def]
  exact div_lt_div_of_pos_right (ch.strictMono_sumRate_relay hPb hx hy hxy) ch.bandwidth_pos

/-- Strict monotonicity of `P_b ↦ SE(P_b, P_r)` on `[0, ∞)` for fixed `P_r > 0`. -/
theorem RelayChannel.strictMono_spectralEfficiency_bs {P_r : ℝ} (hPr : 0 < P_r) :
    StrictMonoOn (fun P_b ↦ ch.spectralEfficiency P_b P_r) (Set.Ici 0) := fun _ hx _ hy hxy ↦ by
  dsimp only; rw [RelayChannel.spectralEfficiency_def, RelayChannel.spectralEfficiency_def]
  exact div_lt_div_of_pos_right (ch.strictMono_sumRate_bs hPr hx hy hxy) ch.bandwidth_pos

/-- Strict relay-power saturation bound: for `P_b > 0` and `P_r ≥ 0`, `R_sum(P_b, P_r)` is
strictly bounded above by the BS-to-relay single-hop capacity asymptote as `P_r → ∞`. -/
theorem RelayChannel.sumRate_lt_relayAsymptote {P_b P_r : ℝ} (hPb : 0 < P_b) (hPr : 0 ≤ P_r) :
    ch.sumRate P_b P_r < ((K : ℝ) * ch.bandwidth / 2) *
      Real.logb 2 (1 + P_b / (ch.bsTraceConst * ch.relayNoiseVar)) := by
  have := ch.bsTraceConst_pos; have := ch.relayTraceConst_pos
  have := ch.relayNoiseVar_pos; have := ch.userNoiseVar_pos
  have hsinr : ch.userSinr P_b P_r < P_b / (ch.bsTraceConst * ch.relayNoiseVar) := by
    rw [ch.userSinr_eq_rational hPb.le hPr, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [show 0 < P_b * (ch.relayTraceConst * ch.userNoiseVar * P_b +
      ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar) by positivity]
  rw [ch.sumRate_eq_mul_userRate, RelayChannel.userRate_def, ← mul_assoc, ← mul_div_assoc]
  exact mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two
    (add_pos_of_pos_of_nonneg one_pos (ch.userSinr_nonneg hPb.le hPr)) (add_lt_add_right hsinr 1))
    (div_pos (mul_pos (Nat.cast_pos.mpr ch.users_pos) ch.bandwidth_pos) two_pos)

/-- Relay-power saturation bound on `[0, ∞) × [0, ∞)` (including `P_b = 0`). -/
theorem RelayChannel.sumRate_le_relayAsymptote {P_b P_r : ℝ} (hPb : 0 ≤ P_b) (hPr : 0 ≤ P_r) :
    ch.sumRate P_b P_r ≤ ((K : ℝ) * ch.bandwidth / 2) *
      Real.logb 2 (1 + P_b / (ch.bsTraceConst * ch.relayNoiseVar)) := by
  rcases hPb.eq_or_lt with rfl | hPb'; · simp
  exact (ch.sumRate_lt_relayAsymptote hPb' hPr).le

/-- Strict BS-power saturation bound: for `P_b ≥ 0` and `P_r > 0`, `R_sum(P_b, P_r)` is
strictly bounded above by the relay-to-user single-hop capacity asymptote as `P_b → ∞`. -/
theorem RelayChannel.sumRate_lt_bsAsymptote {P_b P_r : ℝ} (hPb : 0 ≤ P_b) (hPr : 0 < P_r) :
    ch.sumRate P_b P_r < ((K : ℝ) * ch.bandwidth / 2) *
      Real.logb 2 (1 + P_r / (ch.relayTraceConst * ch.userNoiseVar)) := by
  have := ch.bsTraceConst_pos; have := ch.relayTraceConst_pos
  have := ch.relayNoiseVar_pos; have := ch.userNoiseVar_pos
  have hsinr : ch.userSinr P_b P_r < P_r / (ch.relayTraceConst * ch.userNoiseVar) := by
    rw [ch.userSinr_eq_rational hPb hPr.le, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [show 0 < P_r * (ch.bsTraceConst * ch.relayNoiseVar * P_r +
      ch.bsTraceConst * ch.relayTraceConst * ch.relayNoiseVar * ch.userNoiseVar) by positivity]
  rw [ch.sumRate_eq_mul_userRate, RelayChannel.userRate_def, ← mul_assoc, ← mul_div_assoc]
  exact mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two
    (add_pos_of_pos_of_nonneg one_pos (ch.userSinr_nonneg hPb hPr.le)) (add_lt_add_right hsinr 1))
    (div_pos (mul_pos (Nat.cast_pos.mpr ch.users_pos) ch.bandwidth_pos) two_pos)

/-- BS-power saturation bound on `[0, ∞) × [0, ∞)` (including `P_r = 0`). -/
theorem RelayChannel.sumRate_le_bsAsymptote {P_b P_r : ℝ} (hPb : 0 ≤ P_b) (hPr : 0 ≤ P_r) :
    ch.sumRate P_b P_r ≤ ((K : ℝ) * ch.bandwidth / 2) *
      Real.logb 2 (1 + P_r / (ch.relayTraceConst * ch.userNoiseVar)) := by
  rcases hPr.eq_or_lt with rfl | hPr'; · simp
  exact (ch.sumRate_lt_bsAsymptote hPb hPr').le

end AchievableRates

end Papers.arxiv_2112_10496
