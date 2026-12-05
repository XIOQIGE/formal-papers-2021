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

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Two-Hop Relay Network Carrier, Signal Equations, and Perturbation Law

Foundational carrier definitions, instantaneous two-hop signal transmission equations `(1)`–`(3)`,
second-order signal and noise expectations, and proper complex Gaussian channel perturbation laws
for `arXiv:2101.06907v1` (Section II).

## Main declarations

* `Papers.«arxiv-2101.06907».RelayNetwork`, `Papers.«arxiv-2101.06907».RelayNetwork.Admissible`,
  `Papers.«arxiv-2101.06907».sampleRelayNetwork`.
* `Papers.«arxiv-2101.06907».relayReceivedSignal`,
  `Papers.«arxiv-2101.06907».relayTransmitSignal`,
  `Papers.«arxiv-2101.06907».destReceivedSignal`.
* `Papers.«arxiv-2101.06907».expected_relayTransmitPower_eq`,
  `Papers.«arxiv-2101.06907».expected_destReceived_normSq_eq`.
* `Papers.«arxiv-2101.06907».stdComplexGaussian`,
  `Papers.«arxiv-2101.06907».channelPerturbMeasure`,
  `Papers.«arxiv-2101.06907».actualChannelF`,
  `Papers.«arxiv-2101.06907».actualChannelG`,
  `Papers.«arxiv-2101.06907».integral_normSq_actualChannelF`,
  `Papers.«arxiv-2101.06907».integral_normSq_actualChannelG`.

## Source correspondence

* `Outage_Constrained_BF.tex` (`\label{sec:2}`, Eqs. `(1)`–`(3)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06907

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder Matrix MatrixOrder Matrix.Norms.Frobenius

/-! ### Network parameters -/

/-- Parameters of a two-hop one-way amplify-and-forward relay network with `L` relays: transmit
power `P_t`, nominal channels `fBar, gBar : Fin L → ℂ`, Gaussian CSI error scales `eps, eta`,
relay noise variances `sigmaRelay`, and destination noise variance `sigmaDest`. -/
@[ext]
structure RelayNetwork (L : ℕ) where
  /-- Transmitter average signal power `P_t`. -/
  Pt : ℝ
  /-- Estimated transmitter-to-relay channel vector `fBar ∈ ℂ^L`. -/
  fBar : Fin L → ℂ
  /-- Estimated relay-to-receiver channel vector `gBar ∈ ℂ^L`. -/
  gBar : Fin L → ℂ
  /-- Transmitter-to-relay CSI error standard deviation parameter `ε`. -/
  eps : ℝ
  /-- Relay-to-receiver CSI error standard deviation parameter `η`. -/
  eta : ℝ
  /-- Relay white noise variances `σ_ℓ^2` for `ℓ ∈ Fin L`. -/
  sigmaRelay : Fin L → ℝ
  /-- Destination white noise variance `σ_v^2`. -/
  sigmaDest : ℝ

/-- Strict positivity of transmit power, CSI error scales, and noise variances. -/
def RelayNetwork.Admissible {L : ℕ} (net : RelayNetwork L) : Prop :=
  0 < net.Pt ∧ 0 < net.eps ∧ 0 < net.eta ∧
    (∀ ℓ, 0 < net.sigmaRelay ℓ) ∧ 0 < net.sigmaDest

@[simp]
theorem RelayNetwork.admissible_iff {L : ℕ} (net : RelayNetwork L) :
    net.Admissible ↔ 0 < net.Pt ∧ 0 < net.eps ∧ 0 < net.eta ∧
      (∀ ℓ, 0 < net.sigmaRelay ℓ) ∧ 0 < net.sigmaDest :=
  Iff.rfl

theorem RelayNetwork.Admissible.pt_pos {L : ℕ} {net : RelayNetwork L}
    (h : net.Admissible) : 0 < net.Pt :=
  h.1

theorem RelayNetwork.Admissible.eps_pos {L : ℕ} {net : RelayNetwork L}
    (h : net.Admissible) : 0 < net.eps :=
  h.2.1

theorem RelayNetwork.Admissible.eta_pos {L : ℕ} {net : RelayNetwork L}
    (h : net.Admissible) : 0 < net.eta :=
  h.2.2.1

theorem RelayNetwork.Admissible.sigmaRelay_pos {L : ℕ} {net : RelayNetwork L}
    (h : net.Admissible) (ℓ : Fin L) : 0 < net.sigmaRelay ℓ :=
  h.2.2.2.1 ℓ

theorem RelayNetwork.Admissible.sigmaDest_pos {L : ℕ} {net : RelayNetwork L}
    (h : net.Admissible) : 0 < net.sigmaDest :=
  h.2.2.2.2

/-- Concrete two-relay network instance witnessing non-vacuity of `RelayNetwork.Admissible`. -/
def sampleRelayNetwork : RelayNetwork 2 where
  Pt := 2
  fBar := ![1 + Complex.I, 2 - Complex.I]
  gBar := ![1 - Complex.I, 1 + 2 * Complex.I]
  eps := 1 / 10
  eta := 1 / 10
  sigmaRelay := ![1 / 4, 1 / 4]
  sigmaDest := 1 / 4

@[simp] theorem sampleRelayNetwork_Pt : sampleRelayNetwork.Pt = 2 := by rfl
@[simp] theorem sampleRelayNetwork_fBar :
    sampleRelayNetwork.fBar = ![1 + Complex.I, 2 - Complex.I] := by rfl
@[simp] theorem sampleRelayNetwork_gBar :
    sampleRelayNetwork.gBar = ![1 - Complex.I, 1 + 2 * Complex.I] := by rfl
@[simp] theorem sampleRelayNetwork_eps : sampleRelayNetwork.eps = 1 / 10 := by rfl
@[simp] theorem sampleRelayNetwork_eta : sampleRelayNetwork.eta = 1 / 10 := by rfl
@[simp] theorem sampleRelayNetwork_sigmaRelay :
    sampleRelayNetwork.sigmaRelay = ![1 / 4, 1 / 4] := by rfl
@[simp] theorem sampleRelayNetwork_sigmaDest : sampleRelayNetwork.sigmaDest = 1 / 4 := by rfl

/-- The concrete two-relay network `sampleRelayNetwork` satisfies `RelayNetwork.Admissible`. -/
theorem sampleRelayNetwork_admissible : sampleRelayNetwork.Admissible := by
  refine ⟨?_, ?_, ?_, fun ℓ ↦ ?_, ?_⟩
  · norm_num [sampleRelayNetwork]
  · norm_num [sampleRelayNetwork]
  · norm_num [sampleRelayNetwork]
  · fin_cases ℓ <;> norm_num [sampleRelayNetwork]
  · norm_num [sampleRelayNetwork]

/-! ### Instantaneous signal model (1)–(3) and second-order expectations -/

/-- Received signal vector at the `L` relays: `r(t) = f s(t) + n(t)`. -/
def relayReceivedSignal {L : ℕ} (f n : Fin L → ℂ) (s : ℂ) : Fin L → ℂ :=
  fun ℓ ↦ f ℓ * s + n ℓ

/-- Amplify-and-forward relay output `x(t) = Diag(w) r(t)`. -/
def relayTransmitSignal {L : ℕ} (w r : Fin L → ℂ) : Fin L → ℂ :=
  fun ℓ ↦ w ℓ * r ℓ

/-- Received signal at the destination: `y(t) = g^H x(t) + v(t)`. -/
def destReceivedSignal {L : ℕ} (g x : Fin L → ℂ) (v : ℂ) : ℂ :=
  (∑ ℓ, star (g ℓ) * x ℓ) + v

@[simp]
theorem relayReceivedSignal_apply {L : ℕ} (f n : Fin L → ℂ) (s : ℂ) (ℓ : Fin L) :
    relayReceivedSignal f n s ℓ = f ℓ * s + n ℓ := by
  rfl

@[simp]
theorem relayTransmitSignal_apply {L : ℕ} (w r : Fin L → ℂ) (ℓ : Fin L) :
    relayTransmitSignal w r ℓ = w ℓ * r ℓ := by
  rfl

@[simp]
theorem destReceivedSignal_def {L : ℕ} (g x : Fin L → ℂ) (v : ℂ) :
    destReceivedSignal g x v = (∑ ℓ, star (g ℓ) * x ℓ) + v := by
  rfl

/-- Instantaneous expected relay transmit power over signal `s(t)` and relay noise `n(t)`:
$$\mathbb{E}_{s,n}\!\left[\|\mathrm{Diag}(w)(f s + n)\|_2^2\right]
  = \sum_{\ell=1}^L |w_\ell|^2 \bigl(P_t |f_\ell|^2 + \sigma_\ell^2\bigr).$$ -/
theorem expected_relayTransmitPower_eq {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (s : Ω → ℂ) (n : Ω → Fin L → ℂ) (f w : Fin L → ℂ)
    (Pt : ℝ) (sigmaRelay : Fin L → ℝ)
    (hs_sq : ∫ ω, ‖s ω‖ ^ 2 ∂P = Pt)
    (hn_sq : ∀ ℓ, ∫ ω, ‖n ω ℓ‖ ^ 2 ∂P = sigmaRelay ℓ)
    (hsn_cross : ∀ ℓ, ∫ ω, s ω * star (n ω ℓ) ∂P = 0)
    (hs_int : Integrable (fun ω ↦ ‖s ω‖ ^ 2) P)
    (hn_int : ∀ ℓ, Integrable (fun ω ↦ ‖n ω ℓ‖ ^ 2) P)
    (hsn_int : ∀ ℓ, Integrable (fun ω ↦ s ω * star (n ω ℓ)) P) :
    ∫ ω, ∑ ℓ, ‖relayTransmitSignal w (relayReceivedSignal f (n ω) (s ω)) ℓ‖ ^ 2 ∂P =
      ∑ ℓ, ‖w ℓ‖ ^ 2 * (Pt * ‖f ℓ‖ ^ 2 + sigmaRelay ℓ) := by
  have hterm_eq : ∀ ℓ ω,
      ‖relayTransmitSignal w (relayReceivedSignal f (n ω) (s ω)) ℓ‖ ^ 2 =
        ‖w ℓ‖ ^ 2 * (‖f ℓ‖ ^ 2 * ‖s ω‖ ^ 2 + ‖n ω ℓ‖ ^ 2 +
          2 * (f ℓ * (s ω * star (n ω ℓ))).re) := fun ℓ ω ↦ by
    simp only [relayTransmitSignal_apply, relayReceivedSignal_apply, norm_mul, mul_pow]
    congr 1
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hterm_int : ∀ ℓ, Integrable
      (fun ω ↦ ‖relayTransmitSignal w (relayReceivedSignal f (n ω) (s ω)) ℓ‖ ^ 2) P := fun ℓ ↦ by
    simp_rw [hterm_eq ℓ]
    refine ((hs_int.const_mul (‖f ℓ‖ ^ 2)).add (hn_int ℓ)).add ?_ |>.const_mul (‖w ℓ‖ ^ 2)
    exact ((hsn_int ℓ).const_mul (f ℓ)).re.const_mul 2
  rw [integral_finsetSum Finset.univ fun ℓ _ ↦ hterm_int ℓ]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp_rw [hterm_eq ℓ]
  have hint1 : Integrable (fun ω ↦ ‖f ℓ‖ ^ 2 * ‖s ω‖ ^ 2) P := hs_int.const_mul (‖f ℓ‖ ^ 2)
  have hint2 : Integrable (fun ω ↦ ‖n ω ℓ‖ ^ 2) P := hn_int ℓ
  have hint3 : Integrable (fun ω ↦ 2 * (f ℓ * (s ω * star (n ω ℓ))).re) P :=
    ((hsn_int ℓ).const_mul (f ℓ)).re.const_mul 2
  rw [integral_const_mul,
    integral_add (f := fun ω ↦ ‖f ℓ‖ ^ 2 * ‖s ω‖ ^ 2 + ‖n ω ℓ‖ ^ 2)
      (g := fun ω ↦ 2 * (f ℓ * (s ω * star (n ω ℓ))).re) (hint1.add hint2) hint3,
    integral_add (f := fun ω ↦ ‖f ℓ‖ ^ 2 * ‖s ω‖ ^ 2) (g := fun ω ↦ ‖n ω ℓ‖ ^ 2) hint1 hint2,
    integral_const_mul, hs_sq, hn_sq ℓ, integral_const_mul, ← RCLike.re_eq_complex_re,
    integral_re ((hsn_int ℓ).const_mul (f ℓ)), integral_const_mul, hsn_cross ℓ]
  simp [mul_comm Pt]

/-- Instantaneous expected received signal power at the destination over `s(t)`, `n(t)`, and
`v(t)`:
$$\mathbb{E}_{s,n,v}[|y(t)|^2]
  = P_t \left|\sum_{\ell=1}^L w_\ell f_\ell \overline{g_\ell}\right|^2
    + \sum_{\ell=1}^L |w_\ell|^2 |g_\ell|^2 \sigma_\ell^2 + \sigma_v^2.$$ -/
theorem expected_destReceived_normSq_eq {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (s v : Ω → ℂ) (n : Ω → Fin L → ℂ) (f g w : Fin L → ℂ)
    (Pt sigmaDest : ℝ) (sigmaRelay : Fin L → ℝ)
    (hs_sq : ∫ ω, ‖s ω‖ ^ 2 ∂P = Pt)
    (hv_sq : ∫ ω, ‖v ω‖ ^ 2 ∂P = sigmaDest)
    (hn_cov : ∀ k ℓ, ∫ ω, n ω k * star (n ω ℓ) ∂P = if k = ℓ then (sigmaRelay k : ℂ) else 0)
    (hsn_cross : ∀ ℓ, ∫ ω, s ω * star (n ω ℓ) ∂P = 0)
    (hsv_cross : ∫ ω, s ω * star (v ω) ∂P = 0)
    (hnv_cross : ∀ ℓ, ∫ ω, n ω ℓ * star (v ω) ∂P = 0)
    (hs_int : Integrable (fun ω ↦ ‖s ω‖ ^ 2) P)
    (hv_int : Integrable (fun ω ↦ ‖v ω‖ ^ 2) P)
    (hn_int : ∀ k ℓ, Integrable (fun ω ↦ n ω k * star (n ω ℓ)) P)
    (hsn_int : ∀ ℓ, Integrable (fun ω ↦ s ω * star (n ω ℓ)) P)
    (hsv_int : Integrable (fun ω ↦ s ω * star (v ω)) P)
    (hnv_int : ∀ ℓ, Integrable (fun ω ↦ n ω ℓ * star (v ω)) P) :
    ∫ ω, ‖destReceivedSignal g (relayTransmitSignal w (relayReceivedSignal f (n ω) (s ω)))
        (v ω)‖ ^ 2 ∂P =
      Pt * ‖∑ ℓ, star (g ℓ) * w ℓ * f ℓ‖ ^ 2 +
        (∑ ℓ, ‖w ℓ‖ ^ 2 * ‖g ℓ‖ ^ 2 * sigmaRelay ℓ + sigmaDest) := by
  let α : ℂ := ∑ ℓ, star (g ℓ) * w ℓ * f ℓ
  let β : Fin L → ℂ := fun ℓ ↦ star (g ℓ) * w ℓ
  have hy_split : ∀ ω,
      destReceivedSignal g (relayTransmitSignal w (relayReceivedSignal f (n ω) (s ω))) (v ω) =
        α * s ω + (∑ ℓ, β ℓ * n ω ℓ) + v ω := fun ω ↦ by
    simp only [destReceivedSignal_def, relayTransmitSignal_apply, relayReceivedSignal_apply,
      mul_add, Finset.sum_add_distrib]
    have hsum1 : (∑ ℓ, star (g ℓ) * (w ℓ * (f ℓ * s ω))) = α * s ω := by
      simp only [α, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      ring
    have hsum2 : (∑ ℓ, star (g ℓ) * (w ℓ * n ω ℓ)) = ∑ ℓ, β ℓ * n ω ℓ := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      ring
    rw [hsum1, hsum2]
  have hnorm_split : ∀ ω,
      ‖destReceivedSignal g (relayTransmitSignal w (relayReceivedSignal f (n ω) (s ω))) (v ω)‖ ^ 2 =
        ‖α‖ ^ 2 * ‖s ω‖ ^ 2 + ‖v ω‖ ^ 2 +
          (∑ k, ∑ ℓ, (β k * star (β ℓ)) * (n ω k * star (n ω ℓ))).re +
          2 * (α * (∑ ℓ, star (β ℓ) * (s ω * star (n ω ℓ)))).re +
          2 * (α * (s ω * star (v ω))).re +
          2 * (∑ ℓ, β ℓ * (n ω ℓ * star (v ω))).re := fun ω ↦ by
    rw [hy_split ω, ← Complex.normSq_eq_norm_sq]
    set N := ∑ ℓ, β ℓ * n ω ℓ
    have hN_sq : Complex.normSq N =
        (∑ k, ∑ ℓ, (β k * star (β ℓ)) * (n ω k * star (n ω ℓ))).re := by
      have h1 : ((Complex.normSq N : ℝ) : ℂ) = N * star N := by
        rw [Complex.star_def, Complex.mul_conj]
      have h2 : N * star N =
          ∑ k, ∑ ℓ, (β k * star (β ℓ)) * (n ω k * star (n ω ℓ)) := by
        simp only [N, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ ?_
        ring
      have h3 := congrArg Complex.re (h1.trans h2)
      simpa [Complex.re_sum] using h3
    have h1 : Complex.normSq (α * s ω + N + v ω) =
        Complex.normSq (α * s ω + N) + Complex.normSq (v ω) +
          2 * ((α * s ω + N) * star (v ω)).re := by
      simpa only [Complex.star_def] using Complex.normSq_add (α * s ω + N) (v ω)
    have h2 : Complex.normSq (α * s ω + N) =
        Complex.normSq (α * s ω) + Complex.normSq N + 2 * (α * s ω * star N).re := by
      simpa only [Complex.star_def] using Complex.normSq_add (α * s ω) N
    have hcross1 : α * s ω * star N = α * ∑ ℓ, star (β ℓ) * (s ω * star (n ω ℓ)) := by
      simp only [N, star_sum, star_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; ring
    have hcross2 : (α * s ω + N) * star (v ω) =
        α * (s ω * star (v ω)) + ∑ ℓ, β ℓ * (n ω ℓ * star (v ω)) := by
      simp only [N, add_mul, Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; ring
    rw [h1, h2, hN_sq, hcross1, hcross2, Complex.normSq_mul α (s ω), Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.add_re, mul_add]
    ring
  simp_rw [hnorm_split]
  have hint_s : Integrable (fun ω ↦ ‖α‖ ^ 2 * ‖s ω‖ ^ 2) P := hs_int.const_mul (‖α‖ ^ 2)
  have hint_N : Integrable (fun ω ↦
      (∑ k, ∑ ℓ, (β k * star (β ℓ)) * (n ω k * star (n ω ℓ))).re) P := by
    refine Integrable.re (integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun ℓ _ ↦ (hn_int k ℓ).const_mul _)
  have hint_sn : Integrable (fun ω ↦ 2 * (α * ∑ ℓ, star (β ℓ) * (s ω * star (n ω ℓ))).re) P := by
    refine Integrable.const_mul (Integrable.re (Integrable.const_mul ?_ α)) 2
    exact integrable_finsetSum Finset.univ fun ℓ _ ↦ (hsn_int ℓ).const_mul _
  have hint_sv : Integrable (fun ω ↦ 2 * (α * (s ω * star (v ω))).re) P :=
    ((hsv_int.const_mul α).re).const_mul 2
  have hint_nv : Integrable (fun ω ↦ 2 * (∑ ℓ, β ℓ * (n ω ℓ * star (v ω))).re) P :=
    (Integrable.re (integrable_finsetSum Finset.univ fun ℓ _ ↦
      (hnv_int ℓ).const_mul _)).const_mul 2
  rw [integral_add
      (f := fun ω ↦ ‖α‖ ^ 2 * ‖s ω‖ ^ 2 + ‖v ω‖ ^ 2 +
        (∑ k, ∑ ℓ, (β k * star (β ℓ)) * (n ω k * star (n ω ℓ))).re +
        2 * (α * (∑ ℓ, star (β ℓ) * (s ω * star (n ω ℓ)))).re +
        2 * (α * (s ω * star (v ω))).re)
      (g := fun ω ↦ 2 * (∑ ℓ, β ℓ * (n ω ℓ * star (v ω))).re)
      ((((hint_s.add hv_int).add hint_N).add hint_sn).add hint_sv) hint_nv,
    integral_add
      (f := fun ω ↦ ‖α‖ ^ 2 * ‖s ω‖ ^ 2 + ‖v ω‖ ^ 2 +
        (∑ k, ∑ ℓ, (β k * star (β ℓ)) * (n ω k * star (n ω ℓ))).re +
        2 * (α * (∑ ℓ, star (β ℓ) * (s ω * star (n ω ℓ)))).re)
      (g := fun ω ↦ 2 * (α * (s ω * star (v ω))).re)
      (((hint_s.add hv_int).add hint_N).add hint_sn) hint_sv,
    integral_add
      (f := fun ω ↦ ‖α‖ ^ 2 * ‖s ω‖ ^ 2 + ‖v ω‖ ^ 2 +
        (∑ k, ∑ ℓ, (β k * star (β ℓ)) * (n ω k * star (n ω ℓ))).re)
      (g := fun ω ↦ 2 * (α * (∑ ℓ, star (β ℓ) * (s ω * star (n ω ℓ)))).re)
      ((hint_s.add hv_int).add hint_N) hint_sn,
    integral_add
      (f := fun ω ↦ ‖α‖ ^ 2 * ‖s ω‖ ^ 2 + ‖v ω‖ ^ 2)
      (g := fun ω ↦ (∑ k, ∑ ℓ, (β k * star (β ℓ)) * (n ω k * star (n ω ℓ))).re)
      (hint_s.add hv_int) hint_N,
    integral_add (f := fun ω ↦ ‖α‖ ^ 2 * ‖s ω‖ ^ 2) (g := fun ω ↦ ‖v ω‖ ^ 2) hint_s hv_int]
  rw [integral_const_mul, hs_sq, hv_sq]
  have hN_int_eq :
      ∫ ω, (∑ k, ∑ ℓ, (β k * star (β ℓ)) * (n ω k * star (n ω ℓ))).re ∂P =
        ∑ ℓ, ‖w ℓ‖ ^ 2 * ‖g ℓ‖ ^ 2 * sigmaRelay ℓ := by
    rw [← RCLike.re_eq_complex_re,
      integral_re (integrable_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun ℓ _ ↦ (hn_int k ℓ).const_mul _),
      integral_finsetSum Finset.univ fun k _ ↦
        integrable_finsetSum Finset.univ fun ℓ _ ↦ (hn_int k ℓ).const_mul _]
    simp_rw [integral_finsetSum Finset.univ fun ℓ _ ↦ (hn_int _ ℓ).const_mul _,
      integral_const_mul, hn_cov, mul_ite, mul_zero, RCLike.re_eq_complex_re, Complex.re_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [Finset.sum_eq_single ℓ (fun x _ hx ↦ by simp [hx.symm])
      (fun h ↦ absurd (Finset.mem_univ ℓ) h)]
    simp only [ite_true, β, star_mul, star_star]
    rw [show star (g ℓ) * w ℓ * (star (w ℓ) * g ℓ) * ↑(sigmaRelay ℓ) =
        ↑(sigmaRelay ℓ) * ((w ℓ * star (w ℓ)) * (g ℓ * star (g ℓ))) by ring,
      Complex.star_def, Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    ring
  have hsn_zero : ∫ ω, 2 * (α * ∑ ℓ, star (β ℓ) * (s ω * star (n ω ℓ))).re ∂P = 0 := by
    rw [integral_const_mul, ← RCLike.re_eq_complex_re,
      integral_re ((integrable_finsetSum Finset.univ fun ℓ _ ↦
        (hsn_int ℓ).const_mul _).const_mul α),
      integral_const_mul,
      integral_finsetSum Finset.univ fun ℓ _ ↦ (hsn_int ℓ).const_mul _]
    simp_rw [integral_const_mul, hsn_cross, mul_zero, Finset.sum_const_zero, mul_zero,
      RCLike.re_eq_complex_re, Complex.zero_re, mul_zero]
  have hsv_zero : ∫ ω, 2 * (α * (s ω * star (v ω))).re ∂P = 0 := by
    rw [integral_const_mul, ← RCLike.re_eq_complex_re,
      integral_re (hsv_int.const_mul α), integral_const_mul, hsv_cross, mul_zero,
      RCLike.re_eq_complex_re, Complex.zero_re, mul_zero]
  have hnv_zero : ∫ ω, 2 * (∑ ℓ, β ℓ * (n ω ℓ * star (v ω))).re ∂P = 0 := by
    rw [integral_const_mul, ← RCLike.re_eq_complex_re,
      integral_re (integrable_finsetSum Finset.univ fun ℓ _ ↦ (hnv_int ℓ).const_mul _),
      integral_finsetSum Finset.univ fun ℓ _ ↦ (hnv_int ℓ).const_mul _]
    simp_rw [integral_const_mul, hnv_cross, mul_zero, Finset.sum_const_zero,
      RCLike.re_eq_complex_re, Complex.zero_re, mul_zero]
  rw [hN_int_eq, hsn_zero, hsv_zero, hnv_zero, add_zero, add_zero, add_zero]
  dsimp [α]
  ring

/-! ### Channel perturbation law and actual channel realizations -/

/-- Standard proper complex Gaussian distribution `CN(0, I_L)` on `Fin L → ℂ`. -/
def stdComplexGaussian (L : ℕ) : Measure (Fin L → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure (0 : Fin L → ℂ) (1 : Matrix (Fin L) (Fin L) ℂ)

@[simp]
theorem stdComplexGaussian_def (L : ℕ) :
    stdComplexGaussian L =
      TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin L → ℂ) (1 : Matrix (Fin L) (Fin L) ℂ) := by
  rfl

instance instIsProbabilityMeasureStdComplexGaussian (L : ℕ) :
    IsProbabilityMeasure (stdComplexGaussian L) :=
  TauCeti.Probability.isProbabilityMeasure_properComplexGaussianMeasure 0 1

/-- Independent standard complex Gaussian perturbation measure on `(x, y) ∈ (Fin L → ℂ)^2`. -/
def channelPerturbMeasure (L : ℕ) : Measure ((Fin L → ℂ) × (Fin L → ℂ)) :=
  (stdComplexGaussian L).prod (stdComplexGaussian L)

@[simp]
theorem channelPerturbMeasure_def (L : ℕ) :
    channelPerturbMeasure L = (stdComplexGaussian L).prod (stdComplexGaussian L) := by
  rfl

instance instIsProbabilityMeasureChannelPerturbMeasure (L : ℕ) :
    IsProbabilityMeasure (channelPerturbMeasure L) :=
  Measure.prod.instIsProbabilityMeasure (stdComplexGaussian L) (stdComplexGaussian L)

/-- Actual transmitter-to-relay channel `f = fBar + ε x`. -/
def actualChannelF {L : ℕ} (net : RelayNetwork L) (x : Fin L → ℂ) : Fin L → ℂ :=
  fun ℓ ↦ net.fBar ℓ + net.eps * x ℓ

/-- Actual relay-to-receiver channel `g = gBar + η y`. -/
def actualChannelG {L : ℕ} (net : RelayNetwork L) (y : Fin L → ℂ) : Fin L → ℂ :=
  fun ℓ ↦ net.gBar ℓ + net.eta * y ℓ

@[simp]
theorem actualChannelF_apply {L : ℕ} (net : RelayNetwork L) (x : Fin L → ℂ) (ℓ : Fin L) :
    actualChannelF net x ℓ = net.fBar ℓ + net.eps * x ℓ := by
  rfl

@[simp]
theorem actualChannelG_apply {L : ℕ} (net : RelayNetwork L) (y : Fin L → ℂ) (ℓ : Fin L) :
    actualChannelG net y ℓ = net.gBar ℓ + net.eta * y ℓ := by
  rfl

private lemma integrable_normSq_affine_stdComplexGaussian (L : ℕ) (c : ℂ) (r : ℝ) (i : Fin L) :
    Integrable (fun z : Fin L → ℂ ↦ ‖c + r * z i‖ ^ 2) (stdComplexGaussian L) := by
  have h1 := TauCeti.Probability.memLp_apply_properComplexGaussianMeasure
    (0 : Fin L → ℂ) (1 : Matrix (Fin L) (Fin L) ℂ) i 2 (by simp)
  have hconst : MemLp (fun _ : Fin L → ℂ ↦ c) 2 (stdComplexGaussian L) :=
    memLp_const c
  have hlin : MemLp (fun z : Fin L → ℂ ↦ c + r * z i) 2 (stdComplexGaussian L) :=
    hconst.add (h1.const_mul (r : ℂ))
  have hmul : Integrable (fun z : Fin L → ℂ ↦ (c + r * z i) * star (c + r * z i))
      (stdComplexGaussian L) :=
    hlin.integrable_mul hlin.star
  simpa only [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hmul.re

private lemma integral_normSq_affine_stdComplexGaussian (L : ℕ) (c : ℂ) (r : ℝ) (i : Fin L) :
    ∫ z : Fin L → ℂ, ‖c + r * z i‖ ^ 2 ∂stdComplexGaussian L = ‖c‖ ^ 2 + r ^ 2 := by
  rw [stdComplexGaussian_def]
  have h1 : MemLp (fun z : Fin L → ℂ ↦ z i) 2
      (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin L → ℂ) (1 : Matrix (Fin L) (Fin L) ℂ)) :=
    TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 1 i 2 (by simp)
  have hz_int : Integrable (fun z : Fin L → ℂ ↦ z i)
      (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin L → ℂ) (1 : Matrix (Fin L) (Fin L) ℂ)) :=
    h1.integrable one_le_two
  have hz_normSq : Integrable (fun z : Fin L → ℂ ↦ ‖z i‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin L → ℂ) (1 : Matrix (Fin L) (Fin L) ℂ)) := by
    simpa only [Pi.zero_apply, sub_zero] using
      TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin L → ℂ) (1 : Matrix (Fin L) (Fin L) ℂ) i
  have hsplit : (fun z : Fin L → ℂ ↦ ‖c + r * z i‖ ^ 2) =
      fun z : Fin L → ℂ ↦ (‖c‖ ^ 2 + r ^ 2 * ‖z i‖ ^ 2) + 2 * r * (star c * z i).re := by
    ext z
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_eq_norm_sq, Complex.normSq_mul (r : ℂ) (z i),
      Complex.normSq_ofReal, Complex.normSq_eq_norm_sq]
    have hre : (c * starRingEnd ℂ ((r : ℂ) * z i)).re = r * (star c * z i).re := by
      simp only [map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hre]
    ring
  have hint1 : Integrable (fun _ : Fin L → ℂ ↦ ‖c‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) :=
    integrable_const _
  have hint2 : Integrable (fun z : Fin L → ℂ ↦ r ^ 2 * ‖z i‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) :=
    hz_normSq.const_mul _
  have hint3 : Integrable (fun z : Fin L → ℂ ↦ 2 * r * (star c * z i).re)
      (TauCeti.Probability.properComplexGaussianMeasure 0 1) :=
    ((hz_int.const_mul (star c)).re).const_mul _
  rw [hsplit,
    integral_add (f := fun z : Fin L → ℂ ↦ ‖c‖ ^ 2 + r ^ 2 * ‖z i‖ ^ 2)
      (g := fun z : Fin L → ℂ ↦ 2 * r * (star c * z i).re)
      (hint1.add hint2) hint3,
    integral_add (f := fun _ : Fin L → ℂ ↦ ‖c‖ ^ 2)
      (g := fun z : Fin L → ℂ ↦ r ^ 2 * ‖z i‖ ^ 2) hint1 hint2,
    integral_const, integral_const_mul, integral_const_mul, ← RCLike.re_eq_complex_re,
    integral_re (hz_int.const_mul (star c)), integral_const_mul]
  have hz_mean : ∫ z : Fin L → ℂ, z i ∂
      TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin L → ℂ) (1 : Matrix (Fin L) (Fin L) ℂ) = 0 := by
    have hproj : (fun z : Fin L → ℂ ↦ z i) =
        (ContinuousLinearMap.proj i : (Fin L → ℂ) →L[ℝ] ℂ) := rfl
    have hint_id : Integrable (fun z : Fin L → ℂ ↦ z)
        (TauCeti.Probability.properComplexGaussianMeasure 0 1) :=
      integrable_pi_iff.mpr fun j ↦
        (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 1 j 2 (by simp)).integrable
          one_le_two
    rw [hproj, ContinuousLinearMap.integral_comp_comm _ hint_id,
      TauCeti.Probability.integral_id_properComplexGaussianMeasure]
    simp
  have hz_var : ∫ z : Fin L → ℂ, ‖z i‖ ^ 2 ∂
      TauCeti.Probability.properComplexGaussianMeasure
        (0 : Fin L → ℂ) (1 : Matrix (Fin L) (Fin L) ℂ) = 1 := by
    simpa only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re] using
      TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin L → ℂ) Matrix.PosSemidef.one i
  simp [hz_mean, hz_var]

/-- Integrability of `‖f_i(x)‖^2` under `stdComplexGaussian L`. -/
theorem integrable_normSq_actualChannelF {L : ℕ} (net : RelayNetwork L) (i : Fin L) :
    Integrable (fun x : Fin L → ℂ ↦ ‖actualChannelF net x i‖ ^ 2) (stdComplexGaussian L) :=
  integrable_normSq_affine_stdComplexGaussian L (net.fBar i) net.eps i

/-- Integrability of `‖g_i(y)‖^2` under `stdComplexGaussian L`. -/
theorem integrable_normSq_actualChannelG {L : ℕ} (net : RelayNetwork L) (i : Fin L) :
    Integrable (fun y : Fin L → ℂ ↦ ‖actualChannelG net y i‖ ^ 2) (stdComplexGaussian L) :=
  integrable_normSq_affine_stdComplexGaussian L (net.gBar i) net.eta i

/-- Exact second moment `∫ x, ‖f_i(x)‖^2 = ‖fBar_i‖^2 + ε^2` under `stdComplexGaussian L`. -/
theorem integral_normSq_actualChannelF {L : ℕ} (net : RelayNetwork L) (i : Fin L) :
    ∫ x : Fin L → ℂ, ‖actualChannelF net x i‖ ^ 2 ∂stdComplexGaussian L =
      ‖net.fBar i‖ ^ 2 + net.eps ^ 2 :=
  integral_normSq_affine_stdComplexGaussian L (net.fBar i) net.eps i

/-- Exact second moment `∫ y, ‖g_i(y)‖^2 = ‖gBar_i‖^2 + η^2` under `stdComplexGaussian L`. -/
theorem integral_normSq_actualChannelG {L : ℕ} (net : RelayNetwork L) (i : Fin L) :
    ∫ y : Fin L → ℂ, ‖actualChannelG net y i‖ ^ 2 ∂stdComplexGaussian L =
      ‖net.gBar i‖ ^ 2 + net.eta ^ 2 :=
  integral_normSq_affine_stdComplexGaussian L (net.gBar i) net.eta i

end Papers.arxiv_2101_06907

end
