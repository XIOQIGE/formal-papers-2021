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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Massive MIMO AF Relay Downlink Channel Geometry and Zero-Forcing Normalizations

Formalization of the two-hop channel matrices, Moore–Penrose pseudoinverse precoding, and
transmit power normalization constants in Section II-A of
Mohammad Koolivand, Mohammad Hossein Bahonar, and Mohammad Sadegh Fazel, *Improving Energy
Efficiency of Massive MIMO Relay Systems using Power Bisection Allocation for Cell-Edge Users*
(`arXiv:2112.10496v1`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2112_10496.RelayChannel`, `Papers.arxiv_2112_10496.antennaRatio_le_bs`:
  complex two-hop MIMO AF relay channel with large/small-scale fading (`bsChannel`,
  `relayUserChannel`), noise variances, full row rank, and antenna-ratio order `N_r ≤ N_b`.
- `Papers.arxiv_2112_10496.truncCols`, `Papers.arxiv_2112_10496.RelayChannel.bsTraceConst`,
  `Papers.arxiv_2112_10496.RelayChannel.relayTraceConst`: column-selection inclusion `J_K`
  and positive trace constants `c_b`, `c_r`.
- `Papers.arxiv_2112_10496.RelayChannel.bsPowerNorm`,
  `Papers.arxiv_2112_10496.RelayChannel.relayPowerNorm`,
  `Papers.arxiv_2112_10496.RelayChannel.bsPrecoder`,
  `Papers.arxiv_2112_10496.RelayChannel.relayPrecoder`,
  `Papers.arxiv_2112_10496.RelayChannel.bsPowerNorm_sq_mul_trace`,
  `Papers.arxiv_2112_10496.RelayChannel.relayPowerNorm_sq_mul_trace`: BS and relay ZF
  normalizations `α_b`, `α_r`, precoders `F_b`, `W_r`, and trace power identities.
- `Papers.arxiv_2112_10496.sampleRelayChannel`,
  `Papers.arxiv_2112_10496.relayUserChannel_rightMul_ne_leftScale`,
  `Papers.arxiv_2112_10496.not_exists_rightDiag_eq_leftScale`: `K = 2, N_r = 3, N_b = 6`
  channel witness and right-diagonal factorization counterexamples.

## Source correspondence

Anchored to `bare_conf.tex` (`arXiv:2112.10496v1`, Section II-A):
- , : `RelayChannel`, `antennaRatio_le_bs`, `bsChannel`,
  `relayUserChannel`.
- : `bsPrecoder`, `bsPowerNorm`, `bsTraceConst`, `bsPowerNorm_sq_mul_trace`.
- : `relayPrecoder`, `relayPowerNorm`, `relayTraceConst`,
  `trace_pinv_mul_conjTranspose_eq_trace_inv`, `relayPowerNorm_sq_mul_trace`.

## Formalization Notes

- In `bare_conf.tex` line 170, the relay-to-user channel factorization is written as right
  multiplication `H_RU = G_RU * D^{1/2}`; since `D` holds per-user large-scale fading gains for
  `K` users and `G_RU` is `K × N_r`, conformable per-user row scaling acts on the left as
  `Matrix.diagonal (fun k ↦ (√(d_RU k) : ℂ)) * G_RU` (`not_exists_rightDiag_eq_leftScale`).
-/

public section

namespace Papers.arxiv_2112_10496

open Complex Matrix
open scoped ComplexConjugate ComplexOrder Matrix

section ChannelGeometry

/-- Complex two-hop half-duplex AF massive MIMO relay downlink channel with `K` single-antenna
users, `N_r` relay antennas (`K ≤ N_r`), and `N_b` BS antennas (`N_r ≤ N_b`). -/
structure RelayChannel (K N_r N_b : ℕ) where
  /-- Positive number of users (`K ≥ 1`). -/
  users_pos : 0 < K
  /-- Relay antenna count dominates user count (`K ≤ N_r`). -/
  users_le_relay : K ≤ N_r
  /-- BS antenna count dominates relay antenna count (`N_r ≤ N_b`). -/
  relay_le_bs : N_r ≤ N_b
  /-- BS-to-relay large-scale log-normal fading gain `d_BR > 0`. -/
  bsRelayGain : ℝ
  bsRelayGain_pos : 0 < bsRelayGain
  /-- BS-to-relay small-scale fading matrix `G_BR ∈ ℂ^{N_r × N_b}`. -/
  bsRelaySmall : Matrix (Fin N_r) (Fin N_b) ℂ
  /-- Per-user relay-to-user large-scale fading gains `d_{RU,k} > 0`. -/
  relayUserGain : Fin K → ℝ
  relayUserGain_pos : ∀ k, 0 < relayUserGain k
  /-- Relay-to-user small-scale fading matrix `G_RU ∈ ℂ^{K × N_r}`. -/
  relayUserSmall : Matrix (Fin K) (Fin N_r) ℂ
  /-- Full row-rank / right-invertibility of `G_BR` (`vecMul` injective). -/
  bsRelay_fullRank : Function.Injective bsRelaySmall.vecMul
  /-- Full row-rank / right-invertibility of `G_RU` (`vecMul` injective). -/
  relayUser_fullRank : Function.Injective relayUserSmall.vecMul
  /-- Relay AWGN variance `σ_r^2 > 0`. -/
  relayNoiseVar : ℝ
  relayNoiseVar_pos : 0 < relayNoiseVar
  /-- User AWGN variance `σ_u^2 > 0`. -/
  userNoiseVar : ℝ
  userNoiseVar_pos : 0 < userNoiseVar
  /-- Transmission bandwidth `W > 0`. -/
  bandwidth : ℝ
  bandwidth_pos : 0 < bandwidth

/-- Antenna scaling relation: if `N_b = α * N_r` with `α ≥ 1`, then `N_r ≤ N_b`. -/
theorem antennaRatio_le_bs {N_r N_b : ℕ} {α : ℝ} (hα : 1 ≤ α) (hrel : (N_b : ℝ) = α * N_r) :
    N_r ≤ N_b := by
  exact_mod_cast (calc
    (N_r : ℝ) = 1 * N_r := (one_mul _).symm
    _ ≤ α * N_r := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg N_r)
    _ = N_b := hrel.symm)

namespace RelayChannel

variable {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)

/-- Composite BS-to-relay channel matrix `H_BR = √d_BR · G_BR ∈ ℂ^{N_r × N_b}`. -/
noncomputable def bsChannel : Matrix (Fin N_r) (Fin N_b) ℂ :=
  (√ch.bsRelayGain : ℂ) • ch.bsRelaySmall

theorem bsChannel_def : ch.bsChannel = (√ch.bsRelayGain : ℂ) • ch.bsRelaySmall := by rfl

@[simp]
theorem bsChannel_apply (i : Fin N_r) (j : Fin N_b) :
    ch.bsChannel i j = (√ch.bsRelayGain : ℂ) * ch.bsRelaySmall i j := by
  rw [bsChannel_def, Matrix.smul_apply, smul_eq_mul]

/-- Composite relay-to-user channel matrix `H_RU = diag(√d_{RU,1}, …, √d_{RU,K}) · G_RU`
in `ℂ^{K × N_r}`. -/
noncomputable def relayUserChannel : Matrix (Fin K) (Fin N_r) ℂ :=
  Matrix.diagonal (fun k ↦ (√(ch.relayUserGain k) : ℂ)) * ch.relayUserSmall

theorem relayUserChannel_def :
    ch.relayUserChannel =
      Matrix.diagonal (fun k ↦ (√(ch.relayUserGain k) : ℂ)) * ch.relayUserSmall := by rfl

@[simp, grind =]
theorem relayUserChannel_apply (k : Fin K) (j : Fin N_r) :
    ch.relayUserChannel k j = (√(ch.relayUserGain k) : ℂ) * ch.relayUserSmall k j := by
  rw [relayUserChannel_def, Matrix.diagonal_mul]

/-- Right-invertibility of `bsChannel` from full row rank of `bsRelaySmall` and `d_BR > 0`. -/
theorem bsChannel_vecMul_injective : Function.Injective ch.bsChannel.vecMul := by
  intro u v huv
  have hsqrt : (√ch.bsRelayGain : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ch.bsRelayGain_pos).ne'
  have h1 : u ᵥ* ch.bsChannel = v ᵥ* ch.bsChannel := huv
  rw [bsChannel_def, Matrix.vecMul_smul, Matrix.vecMul_smul] at h1
  exact ch.bsRelay_fullRank (smul_right_injective (Fin N_b → ℂ) hsqrt h1)

/-- Right-invertibility of `relayUserChannel` from full row rank of `relayUserSmall` and
`d_{RU,k} > 0`. -/
theorem relayUserChannel_vecMul_injective : Function.Injective ch.relayUserChannel.vecMul := by
  intro u v huv
  have h1 : u ᵥ* ch.relayUserChannel = v ᵥ* ch.relayUserChannel := huv
  rw [relayUserChannel_def, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul] at h1
  have huv' := ch.relayUser_fullRank h1
  ext k
  have hk := congrFun huv' k
  simp only [Matrix.vecMul_diagonal] at hk
  have hsqrt : (√(ch.relayUserGain k) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (ch.relayUserGain_pos k)).ne'
  exact mul_right_cancel₀ hsqrt hk

/-- Right inverse identity `H_BR * H_BR† = I_{N_r}` for BS zero-forcing precoding. -/
@[simp]
theorem bsChannel_mul_pinv : ch.bsChannel * ch.bsChannel.pinv = 1 := by
  have hpinv := Matrix.pinv_eq_of_vecMul_injective ch.bsChannel_vecMul_injective
  have hunit := (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective ch.bsChannel).mpr
    ch.bsChannel_vecMul_injective
  rw [hpinv, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]

/-- Right inverse identity `H_RU * H_RU† = I_K` for relay zero-forcing beamforming. -/
@[simp]
theorem relayUserChannel_mul_pinv : ch.relayUserChannel * ch.relayUserChannel.pinv = 1 := by
  have hpinv := Matrix.pinv_eq_of_vecMul_injective ch.relayUserChannel_vecMul_injective
  have hunit :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective ch.relayUserChannel).mpr
      ch.relayUserChannel_vecMul_injective
  rw [hpinv, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]

end RelayChannel

/-- Canonical column-selection / zero-padding inclusion matrix `J_K ∈ ℂ^{N_r × K}` (`K ≤ N_r`),
mapping `s̃_b ∈ ℂ^K` to `s_b = (s̃_b; 0_{(N_r - K) × 1}) ∈ ℂ^{N_r}`. -/
def truncCols (N_r K : ℕ) (_hK : K ≤ N_r) : Matrix (Fin N_r) (Fin K) ℂ :=
  Matrix.of fun i j ↦ if (i : ℕ) = j then 1 else 0

theorem truncCols_def (N_r K : ℕ) (hK : K ≤ N_r) :
    truncCols N_r K hK =
      Matrix.of fun (i : Fin N_r) (j : Fin K) ↦ if (i : ℕ) = j then (1 : ℂ) else 0 := by rfl

@[simp, grind =]
theorem truncCols_apply (N_r K : ℕ) (hK : K ≤ N_r) (i : Fin N_r) (j : Fin K) :
    truncCols N_r K hK i j = if (i : ℕ) = j then 1 else 0 := by rfl

/-- Orthonormality of the columns of `truncCols`: `J_Kᴴ * J_K = I_K`. -/
@[simp]
theorem truncCols_conjTranspose_mul_self (N_r K : ℕ) (hK : K ≤ N_r) :
    (truncCols N_r K hK)ᴴ * truncCols N_r K hK = 1 := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, truncCols_apply, Matrix.one_apply]
  let i₀ : Fin N_r := ⟨j₁.1, lt_of_lt_of_le j₁.isLt hK⟩
  rw [Finset.sum_eq_single i₀]
  · simp only [i₀]
    by_cases h : j₁ = j₂
    · subst h; simp
    · simp [h, show (j₁ : ℕ) ≠ (j₂ : ℕ) from fun hv ↦ h (Fin.ext hv)]
  · intro i _ hi; simp [show (i : ℕ) ≠ (j₁ : ℕ) from fun hv ↦ hi (Fin.ext hv)]
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

/-- Block covariance identity `J_K * J_Kᴴ = diag(I_K, 0_{(N_r - K) × (N_r - K)})`. -/
theorem truncCols_mul_conjTranspose (N_r K : ℕ) (hK : K ≤ N_r) :
    truncCols N_r K hK * (truncCols N_r K hK)ᴴ =
      Matrix.diagonal (fun i : Fin N_r ↦ if (i : ℕ) < K then (1 : ℂ) else 0) := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, truncCols_apply,
    Matrix.diagonal_apply]
  by_cases hi₁ : (i₁ : ℕ) < K
  · let j₀ : Fin K := ⟨i₁.1, hi₁⟩
    rw [Finset.sum_eq_single j₀]
    · simp only [j₀, hi₁, ↓reduceIte]
      by_cases h : i₁ = i₂
      · subst h; simp
      · simp [h, show (i₂ : ℕ) ≠ (i₁ : ℕ) from fun hv ↦ h (Fin.ext hv.symm)]
    · intro j _ hj; simp [show (i₁ : ℕ) ≠ (j : ℕ) from fun hv ↦ hj (Fin.ext hv.symm)]
    · intro hj; exact absurd (Finset.mem_univ j₀) hj
  · rw [Finset.sum_eq_zero fun j _ ↦ by
      simp [show (i₁ : ℕ) ≠ (j : ℕ) from fun hv ↦ hi₁ (hv ▸ j.isLt)]]
    by_cases h : i₁ = i₂
    · subst h; simp [hi₁]
    · simp [h]

/-- Zero-padding action of `truncCols` on a `K`-dimensional vector `v`. -/
theorem truncCols_mulVec_apply {N_r K : ℕ} (hK : K ≤ N_r) (v : Fin K → ℂ) (i : Fin N_r) :
    (truncCols N_r K hK *ᵥ v) i = if h : (i : ℕ) < K then v ⟨i.1, h⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct, truncCols_apply]
  by_cases h : (i : ℕ) < K
  · let j₀ : Fin K := ⟨i.1, h⟩
    rw [Finset.sum_eq_single j₀]
    · simp [j₀, h]
    · intro j _ hj; simp [show (i : ℕ) ≠ (j : ℕ) from fun hv ↦ hj (Fin.ext hv.symm)]
    · intro hj; exact absurd (Finset.mem_univ j₀) hj
  · simp only [h, ↓reduceDIte]
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp [show (i : ℕ) ≠ (j : ℕ) from fun hv ↦ h (hv ▸ j.isLt)]

/-- Extraction of the first `K` coordinates via `(truncCols N_r K hK)ᴴ *ᵥ w`. -/
theorem conjTranspose_truncCols_mulVec_apply {N_r K : ℕ} (hK : K ≤ N_r) (w : Fin N_r → ℂ)
    (j : Fin K) :
    ((truncCols N_r K hK)ᴴ *ᵥ w) j = w ⟨j.1, lt_of_lt_of_le j.isLt hK⟩ := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, truncCols_apply]
  let i₀ : Fin N_r := ⟨j.1, lt_of_lt_of_le j.isLt hK⟩
  rw [Finset.sum_eq_single i₀]
  · simp [i₀]
  · intro i _ hi; simp [show (i : ℕ) ≠ (j : ℕ) from fun hv ↦ hi (Fin.ext hv)]
  · intro hi; exact absurd (Finset.mem_univ i₀) hi

end ChannelGeometry

section TraceAndNormalizations

variable {K N_r N_b : ℕ} (ch : RelayChannel K N_r N_b)

/-- First `K` columns `H̃_BR† := H_BR† * J_K ∈ ℂ^{N_b × K}` of the BS pseudoinverse. -/
noncomputable def RelayChannel.bsTruncPinv : Matrix (Fin N_b) (Fin K) ℂ :=
  ch.bsChannel.pinv * truncCols N_r K ch.users_le_relay

theorem RelayChannel.bsTruncPinv_def :
    ch.bsTruncPinv = ch.bsChannel.pinv * truncCols N_r K ch.users_le_relay := by rfl

/-- BS zero-forcing trace constant `c_b := Re(tr(H̃_BR† (H̃_BR†)ᴴ))`. -/
noncomputable def RelayChannel.bsTraceConst : ℝ :=
  (Matrix.trace (ch.bsTruncPinv * ch.bsTruncPinvᴴ)).re

theorem RelayChannel.bsTraceConst_def :
    ch.bsTraceConst = (Matrix.trace (ch.bsTruncPinv * ch.bsTruncPinvᴴ)).re := by rfl

/-- Relay zero-forcing trace constant `c_r := Re(tr((H_RU H_RUᴴ)⁻¹))`. -/
noncomputable def RelayChannel.relayTraceConst : ℝ :=
  (Matrix.trace (ch.relayUserChannel * ch.relayUserChannelᴴ)⁻¹).re

theorem RelayChannel.relayTraceConst_def :
    ch.relayTraceConst = (Matrix.trace (ch.relayUserChannel * ch.relayUserChannelᴴ)⁻¹).re := by
  rfl

private lemma trace_mul_conjTranspose_re_eq_sum_normSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (Matrix.trace (A * Aᴴ)).re = ∑ i : Fin m, ∑ j : Fin n, Complex.normSq (A i j) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

private lemma trace_mul_conjTranspose_re_pos_of_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℂ}
    (hA : A ≠ 0) : 0 < (Matrix.trace (A * Aᴴ)).re := by
  rw [trace_mul_conjTranspose_re_eq_sum_normSq]
  obtain ⟨i₀, j₀, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra h; push Not at h; exact hA (Matrix.ext h)
  exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
      ⟨j₀, Finset.mem_univ j₀, Complex.normSq_pos.mpr hij⟩⟩

/-- Entrywise Frobenius norm-squared representation of `bsTraceConst`. -/
theorem RelayChannel.bsTraceConst_eq_sum_normSq :
    ch.bsTraceConst = ∑ i : Fin N_b, ∑ j : Fin K, Complex.normSq (ch.bsTruncPinv i j) :=
  trace_mul_conjTranspose_re_eq_sum_normSq ch.bsTruncPinv

/-- Strict positivity `0 < c_b` of the BS trace constant. -/
theorem RelayChannel.bsTraceConst_pos : 0 < ch.bsTraceConst := by
  rw [RelayChannel.bsTraceConst_def]
  refine trace_mul_conjTranspose_re_pos_of_ne_zero fun hzero ↦ ?_
  have hmul : ch.bsChannel * ch.bsTruncPinv = truncCols N_r K ch.users_le_relay := by
    rw [RelayChannel.bsTruncPinv_def, ← Matrix.mul_assoc, ch.bsChannel_mul_pinv, Matrix.one_mul]
  rw [hzero, Matrix.mul_zero] at hmul
  have h00 := congrArg (fun M : Matrix (Fin N_r) (Fin K) ℂ ↦
    M ⟨0, lt_of_lt_of_le ch.users_pos ch.users_le_relay⟩ ⟨0, ch.users_pos⟩) hmul
  simp at h00

/-- Cyclic trace identity `tr(H_RU† (H_RU†)ᴴ) = tr((H_RU H_RUᴴ)⁻¹)`. -/
theorem RelayChannel.trace_pinv_mul_conjTranspose_eq_trace_inv :
    Matrix.trace (ch.relayUserChannel.pinv * ch.relayUserChannel.pinvᴴ) =
      Matrix.trace (ch.relayUserChannel * ch.relayUserChannelᴴ)⁻¹ := by
  have hpinv := Matrix.pinv_eq_of_vecMul_injective ch.relayUserChannel_vecMul_injective
  set S : Matrix (Fin K) (Fin K) ℂ := ch.relayUserChannel * ch.relayUserChannelᴴ
  have hunit := (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective
    ch.relayUserChannel).mpr ch.relayUserChannel_vecMul_injective
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hSH : S.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self ch.relayUserChannel
  have hinvH : S⁻¹.IsHermitian := by
    have h1 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hdet
    have h2 : (S⁻¹)ᴴ * S = 1 := by
      have h2' : (S⁻¹)ᴴ * Sᴴ = 1 := by
        simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] using
          congrArg Matrix.conjTranspose h1
      rwa [hSH.eq] at h2'
    calc (S⁻¹)ᴴ = (S⁻¹)ᴴ * (S * S⁻¹) := by rw [h1, Matrix.mul_one]
      _ = ((S⁻¹)ᴴ * S) * S⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = S⁻¹ := by rw [h2, Matrix.one_mul]
  rw [hpinv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hinvH.eq]
  calc Matrix.trace (ch.relayUserChannelᴴ * S⁻¹ * (S⁻¹ * ch.relayUserChannel))
      = Matrix.trace (ch.relayUserChannelᴴ * (S⁻¹ * S⁻¹) * ch.relayUserChannel) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (ch.relayUserChannel * (ch.relayUserChannelᴴ * (S⁻¹ * S⁻¹))) :=
          Matrix.trace_mul_comm _ _
    _ = Matrix.trace (S * S⁻¹ * S⁻¹) := by simp only [S, Matrix.mul_assoc]
    _ = Matrix.trace S⁻¹ := by rw [Matrix.mul_nonsing_inv S hdet, Matrix.one_mul]

/-- Entrywise Frobenius norm-squared representation of `relayTraceConst`. -/
theorem RelayChannel.relayTraceConst_eq_sum_normSq :
    ch.relayTraceConst =
      ∑ i : Fin N_r, ∑ j : Fin K, Complex.normSq (ch.relayUserChannel.pinv i j) := by
  rw [RelayChannel.relayTraceConst_def, ← ch.trace_pinv_mul_conjTranspose_eq_trace_inv]
  exact trace_mul_conjTranspose_re_eq_sum_normSq ch.relayUserChannel.pinv

/-- Strict positivity `0 < c_r` of the relay trace constant. -/
theorem RelayChannel.relayTraceConst_pos : 0 < ch.relayTraceConst := by
  rw [RelayChannel.relayTraceConst_def, ← ch.trace_pinv_mul_conjTranspose_eq_trace_inv]
  refine trace_mul_conjTranspose_re_pos_of_ne_zero fun hzero ↦ ?_
  have hmul := ch.relayUserChannel_mul_pinv
  rw [hzero, Matrix.mul_zero] at hmul
  have h00 := congrArg (fun M : Matrix (Fin K) (Fin K) ℂ ↦ M ⟨0, ch.users_pos⟩ ⟨0, ch.users_pos⟩)
    hmul
  simp at h00

/-- BS power normalization factor `α_b(P_b) = √(P_b / c_b)`. -/
noncomputable def RelayChannel.bsPowerNorm (P_b : ℝ) : ℝ := √(P_b / ch.bsTraceConst)

theorem RelayChannel.bsPowerNorm_def (P_b : ℝ) :
    ch.bsPowerNorm P_b = √(P_b / ch.bsTraceConst) := by rfl

/-- Non-negativity `0 ≤ α_b(P_b)` of the BS power normalization factor. -/
theorem RelayChannel.bsPowerNorm_nonneg (P_b : ℝ) : 0 ≤ ch.bsPowerNorm P_b := by
  rw [RelayChannel.bsPowerNorm_def]; exact Real.sqrt_nonneg _

@[simp]
theorem RelayChannel.bsPowerNorm_zero : ch.bsPowerNorm 0 = 0 := by
  rw [RelayChannel.bsPowerNorm_def, zero_div, Real.sqrt_zero]

/-- Square identity `α_b(P_b)^2 = P_b / c_b` for `P_b ≥ 0`. -/
@[simp, grind =]
theorem RelayChannel.bsPowerNorm_sq {P_b : ℝ} (hPb : 0 ≤ P_b) :
    ch.bsPowerNorm P_b ^ 2 = P_b / ch.bsTraceConst := by
  rw [RelayChannel.bsPowerNorm_def]
  exact Real.sq_sqrt (div_nonneg hPb ch.bsTraceConst_pos.le)

/-- Strict positivity `0 < α_b(P_b)` for `P_b > 0`. -/
theorem RelayChannel.bsPowerNorm_pos {P_b : ℝ} (hPb : 0 < P_b) : 0 < ch.bsPowerNorm P_b := by
  rw [RelayChannel.bsPowerNorm_def]
  exact Real.sqrt_pos.mpr (div_pos hPb ch.bsTraceConst_pos)

/-- Relay amplification factor `α_r(P_b, P_r) = √(P_r / ((α_b(P_b)^2 + σ_r^2) * c_r))`. -/
noncomputable def RelayChannel.relayPowerNorm (P_b P_r : ℝ) : ℝ :=
  √(P_r / ((ch.bsPowerNorm P_b ^ 2 + ch.relayNoiseVar) * ch.relayTraceConst))

theorem RelayChannel.relayPowerNorm_def (P_b P_r : ℝ) :
    ch.relayPowerNorm P_b P_r =
      √(P_r / ((ch.bsPowerNorm P_b ^ 2 + ch.relayNoiseVar) * ch.relayTraceConst)) := by rfl

/-- Non-negativity `0 ≤ α_r(P_b, P_r)` of the relay amplification factor. -/
theorem RelayChannel.relayPowerNorm_nonneg (P_b P_r : ℝ) : 0 ≤ ch.relayPowerNorm P_b P_r := by
  rw [RelayChannel.relayPowerNorm_def]; exact Real.sqrt_nonneg _

@[simp]
theorem RelayChannel.relayPowerNorm_zero (P_b : ℝ) : ch.relayPowerNorm P_b 0 = 0 := by
  rw [RelayChannel.relayPowerNorm_def, zero_div, Real.sqrt_zero]

/-- Square identity `α_r(P_b, P_r)^2 = P_r / ((α_b(P_b)^2 + σ_r^2) * c_r)` for `P_r ≥ 0`. -/
@[simp, grind =]
theorem RelayChannel.relayPowerNorm_sq (P_b : ℝ) {P_r : ℝ} (hPr : 0 ≤ P_r) :
    ch.relayPowerNorm P_b P_r ^ 2 =
      P_r / ((ch.bsPowerNorm P_b ^ 2 + ch.relayNoiseVar) * ch.relayTraceConst) := by
  rw [RelayChannel.relayPowerNorm_def]
  have hden : 0 < (ch.bsPowerNorm P_b ^ 2 + ch.relayNoiseVar) * ch.relayTraceConst :=
    mul_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) ch.relayNoiseVar_pos) ch.relayTraceConst_pos
  exact Real.sq_sqrt (div_nonneg hPr hden.le)

/-- Strict positivity `0 < α_r(P_b, P_r)` for `P_r > 0`. -/
theorem RelayChannel.relayPowerNorm_pos (P_b : ℝ) {P_r : ℝ} (hPr : 0 < P_r) :
    0 < ch.relayPowerNorm P_b P_r := by
  rw [RelayChannel.relayPowerNorm_def]
  have hden : 0 < (ch.bsPowerNorm P_b ^ 2 + ch.relayNoiseVar) * ch.relayTraceConst :=
    mul_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) ch.relayNoiseVar_pos) ch.relayTraceConst_pos
  exact Real.sqrt_pos.mpr (div_pos hPr hden)

/-- BS zero-forcing precoder matrix `F_b = α_b(P_b) · H_BR† ∈ ℂ^{N_b × N_r}`. -/
noncomputable def RelayChannel.bsPrecoder (P_b : ℝ) : Matrix (Fin N_b) (Fin N_r) ℂ :=
  (ch.bsPowerNorm P_b : ℂ) • ch.bsChannel.pinv

theorem RelayChannel.bsPrecoder_def (P_b : ℝ) :
    ch.bsPrecoder P_b = (ch.bsPowerNorm P_b : ℂ) • ch.bsChannel.pinv := by rfl

/-- Relay zero-forcing beamforming matrix `W_r = α_r(P_b, P_r) · H_RU† ∈ ℂ^{N_r × K}`. -/
noncomputable def RelayChannel.relayPrecoder (P_b P_r : ℝ) : Matrix (Fin N_r) (Fin K) ℂ :=
  (ch.relayPowerNorm P_b P_r : ℂ) • ch.relayUserChannel.pinv

theorem RelayChannel.relayPrecoder_def (P_b P_r : ℝ) :
    ch.relayPrecoder P_b P_r = (ch.relayPowerNorm P_b P_r : ℂ) • ch.relayUserChannel.pinv := by
  rfl

private lemma trace_realSmul_mul_conjTranspose_re {m n : ℕ} (r : ℝ)
    (M : Matrix (Fin m) (Fin n) ℂ) :
    (Matrix.trace (((r : ℂ) • M) * ((r : ℂ) • M)ᴴ)).re =
      r ^ 2 * (Matrix.trace (M * Mᴴ)).re := by
  have hmat : ((r : ℂ) • M) * ((r : ℂ) • M)ᴴ = ((r ^ 2 : ℝ) : ℂ) • (M * Mᴴ) := by
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow, ← sq]
  rw [hmat, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.ofReal_re]

/-- BS transmit power trace identity: `Re(tr(F_b · (J_K J_Kᴴ) · F_bᴴ)) = P_b` for `P_b ≥ 0`. -/
theorem RelayChannel.bsPowerNorm_sq_mul_trace {P_b : ℝ} (hPb : 0 ≤ P_b) :
    (Matrix.trace (ch.bsPrecoder P_b *
      (truncCols N_r K ch.users_le_relay * (truncCols N_r K ch.users_le_relay)ᴴ) *
      (ch.bsPrecoder P_b)ᴴ)).re = P_b := by
  set J := truncCols N_r K ch.users_le_relay
  have hmat : ch.bsPrecoder P_b * (J * Jᴴ) * (ch.bsPrecoder P_b)ᴴ =
      ((ch.bsPowerNorm P_b : ℂ) • ch.bsTruncPinv) *
        ((ch.bsPowerNorm P_b : ℂ) • ch.bsTruncPinv)ᴴ := by
    simp only [RelayChannel.bsPrecoder_def, RelayChannel.bsTruncPinv_def,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, J]
  rw [hmat, trace_realSmul_mul_conjTranspose_re, ← RelayChannel.bsTraceConst_def,
    ch.bsPowerNorm_sq hPb, div_mul_cancel₀ P_b ch.bsTraceConst_pos.ne']

/-- Relay transmit power trace identity:
`(α_r^2 · (α_b^2 + σ_r^2)) · Re(tr(H_RU† (H_RU†)ᴴ)) = P_r` for `P_r ≥ 0`. -/
theorem RelayChannel.relayPowerNorm_sq_mul_trace (P_b : ℝ) {P_r : ℝ} (hPr : 0 ≤ P_r) :
    ch.relayPowerNorm P_b P_r ^ 2 * (ch.bsPowerNorm P_b ^ 2 + ch.relayNoiseVar) *
      (Matrix.trace (ch.relayUserChannel.pinv * ch.relayUserChannel.pinvᴴ)).re = P_r := by
  rw [ch.trace_pinv_mul_conjTranspose_eq_trace_inv, ← RelayChannel.relayTraceConst_def,
    ch.relayPowerNorm_sq P_b hPr]
  have hden1 : ch.bsPowerNorm P_b ^ 2 + ch.relayNoiseVar ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) ch.relayNoiseVar_pos).ne'
  have hden2 : ch.relayTraceConst ≠ 0 := ch.relayTraceConst_pos.ne'
  field_simp [hden1, hden2]

end TraceAndNormalizations

section ErrataAndWitnesses

/-- Right-invertibility criterion for rectangular matrices: if `A * R = 1`, then `A.vecMul` is
injective. -/
theorem vecMul_injective_of_rightInv {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin m) ℂ) (hAR : A * R = 1) :
    Function.Injective A.vecMul := by
  intro u v huv
  have h1 : (u ᵥ* A) ᵥ* R = (v ᵥ* A) ᵥ* R := congrArg (fun w ↦ w ᵥ* R) huv
  rwa [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, hAR, Matrix.vecMul_one, Matrix.vecMul_one]
    at h1

/-- Concrete non-degenerate `K = 2, N_r = 3, N_b = 6` complex MIMO AF relay channel with complex
entries and unequal per-user gains, witnessing joint satisfiability of `RelayChannel`. -/
noncomputable def sampleRelayChannel : RelayChannel 2 3 6 where
  users_pos := by decide
  users_le_relay := by decide
  relay_le_bs := by decide
  bsRelayGain := 1 / 4
  bsRelayGain_pos := by norm_num
  bsRelaySmall := Matrix.of fun i j ↦
    if (i : ℕ) = j then (1 + Complex.I) else if (i : ℕ) + 3 = j then 1 else 0
  relayUserGain := fun k ↦ if k = 0 then 1 else 1 / 4
  relayUserGain_pos := fun k ↦ by fin_cases k <;> norm_num
  relayUserSmall := Matrix.of fun i j ↦
    if (i : ℕ) = j then (1 + Complex.I) else if (j : ℕ) = 2 then (1 - Complex.I) else 0
  bsRelay_fullRank := by
    refine vecMul_injective_of_rightInv _ (Matrix.of fun j i ↦
      if (j : ℕ) = i then (1 + Complex.I)⁻¹ else 0) ?_
    have hne : (1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
    ext i₁ i₂; fin_cases i₁ <;> fin_cases i₂ <;> simp [Matrix.mul_apply, Fin.sum_univ_six, hne]
  relayUser_fullRank := by
    refine vecMul_injective_of_rightInv _ (Matrix.of fun j i ↦
      if (j : ℕ) = i then (1 + Complex.I)⁻¹ else 0) ?_
    have hne : (1 + Complex.I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
    ext i₁ i₂; fin_cases i₁ <;> fin_cases i₂ <;> simp [Matrix.mul_apply, Fin.sum_univ_three, hne]
  relayNoiseVar := 1 / 10
  relayNoiseVar_pos := by norm_num
  userNoiseVar := 1 / 20
  userNoiseVar_pos := by norm_num
  bandwidth := 1
  bandwidth_pos := by norm_num

@[simp] theorem sampleRelayChannel_bsRelayGain :
    sampleRelayChannel.bsRelayGain = 1 / 4 := by rfl

@[simp] theorem sampleRelayChannel_bsRelaySmall :
    sampleRelayChannel.bsRelaySmall = Matrix.of (fun (i : Fin 3) (j : Fin 6) ↦
      if (i : ℕ) = j then (1 + Complex.I) else if (i : ℕ) + 3 = j then 1 else 0) := by rfl

@[simp] theorem sampleRelayChannel_relayUserGain :
    sampleRelayChannel.relayUserGain = fun k : Fin 2 ↦ if k = 0 then 1 else 1 / 4 := by rfl

@[simp] theorem sampleRelayChannel_relayUserSmall :
    sampleRelayChannel.relayUserSmall = Matrix.of (fun (i : Fin 2) (j : Fin 3) ↦
      if (i : ℕ) = j then (1 + Complex.I) else if (j : ℕ) = 2 then (1 - Complex.I) else 0) := by rfl

@[simp] theorem sampleRelayChannel_relayNoiseVar :
    sampleRelayChannel.relayNoiseVar = 1 / 10 := by rfl

@[simp] theorem sampleRelayChannel_userNoiseVar :
    sampleRelayChannel.userNoiseVar = 1 / 20 := by rfl

@[simp] theorem sampleRelayChannel_bandwidth :
    sampleRelayChannel.bandwidth = 1 := by rfl

/-- Compiled-source discrepancy witness: for `K = 2` users and `N_r = 3` relay antennas with
per-user large-scale gains `(1, 4)` and small-scale matrix `G_RU`, left multiplication
`diag(1, 2) * G_RU` scales user rows by `(1, 2)`, whereas right multiplication by an `N_r × N_r`
diagonal matrix `G_RU * diag(1, 2, 1)` scales relay antenna columns and disagrees at `(1, 2)`. -/
theorem relayUserChannel_rightMul_ne_leftScale :
    let G_RU : Matrix (Fin 2) (Fin 3) ℂ :=
      Matrix.of fun i j ↦ if (i : ℕ) = j ∨ (j : ℕ) = 2 then 1 else 0
    let D_user : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ if i = 0 then 1 else 2
    let D_ant : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal fun j ↦ if j = 1 then 2 else 1
    (D_user * G_RU) 1 2 ≠ (G_RU * D_ant) 1 2 ∧
      (D_user * G_RU) 1 2 = 2 ∧ (G_RU * D_ant) 1 2 = 1 := by
  intro G_RU D_user D_ant
  refine ⟨fun h ↦ by simp [G_RU, D_user, D_ant, Matrix.mul_apply, Fin.sum_univ_three] at h,
    by simp [G_RU, D_user, Matrix.mul_apply],
    by simp [G_RU, D_ant, Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- Impossibility of right-diagonal factorization on `sampleRelayChannel`: no `3 × 3` diagonal
matrix `Matrix.diagonal d` satisfies `G_RU * Matrix.diagonal d = H_RU` on `sampleRelayChannel`. -/
theorem not_exists_rightDiag_eq_leftScale :
    ¬ ∃ d : Fin 3 → ℂ,
      sampleRelayChannel.relayUserSmall * Matrix.diagonal d =
        sampleRelayChannel.relayUserChannel := by
  rintro ⟨d, hd⟩
  have h02 := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℂ ↦ M 0 2) hd
  have h12 := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℂ ↦ M 1 2) hd
  simp only [Matrix.mul_diagonal, RelayChannel.relayUserChannel_apply, sampleRelayChannel,
    Matrix.of_apply] at h02 h12
  norm_num at h02 h12
  have hne : (1 - Complex.I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  have hd2 : d 2 = 1 := mul_left_cancel₀ hne (by simpa using h02)
  rw [hd2, mul_one] at h12
  have hre := congrArg Complex.re h12
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [hsqrt4] at hre

end ErrataAndWitnesses

end Papers.arxiv_2112_10496
