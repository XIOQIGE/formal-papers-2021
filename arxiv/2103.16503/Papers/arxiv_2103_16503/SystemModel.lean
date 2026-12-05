module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sapna Thapar, Deepak Mishra, Ravikant
   Saini, "Decoding Orders and Power Allocation for Untrusted NOMA: A Secrecy Perspective",
   arXiv:2103.16503 (v1), https://arxiv.org/abs/2103.16503, DOI:
   https://doi.org/10.1109/WCNC45663.2020.9120802. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.GaussianChannel
public import PaperLib.InformationTheory.ChannelCapacity.NomaChannel
public import PaperLib.Probability.Distributions.RayleighFading.Beamforming
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import TauCeti.Probability.Distributions.Exponential.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Downlink Untrusted NOMA System Model, Fading Laws, and Decoding Orders

This module formalizes Section II-A and Section II-B (Algorithm 1) of `arXiv:2103.16503v1`,
covering the downlink untrusted non-orthogonal multiple access (NOMA) physical model over complex
Rayleigh fading and additive white Gaussian noise (AWGN) channels, together with single-user and
system-level successive interference cancellation (SIC) decoding orders.

## Main declarations

- `Papers.arxiv_2103_16503.nomaPathLossMean`: Mean channel power gain $\lambda_n = L_p d_n^{-e}$.
- `Papers.arxiv_2103_16503.IsSortedChannelGains`: Positivity and strict decreasing order of
  sorted channel power gains $|h_1|^2 > |h_2|^2 > |h_3|^2 > 0$.
- `Papers.arxiv_2103_16503.IsValidPowerAlloc`: Power allocation constraints $0 < \alpha_n < 1$
  and $\sum_{n \in \mathcal{N}} \alpha_n = 1$.
- `Papers.arxiv_2103_16503.nomaTransmittedSignal`,
  `Papers.arxiv_2103_16503.nomaReceivedSignal`, and
  `Papers.arxiv_2103_16503.normSq_receivedUserTerm_eq`: Complex baseband superposition-coded
  transmitted signal $x = \sum_{n \in \mathcal{N}} \sqrt{\alpha_n P_t}\, x_n$ (Eq. 1), received
  signal $y_n = h_n x + w_n$ (Eq. 2), and received per-user power identity, bridged to
  `InformationTheory.NomaChannel.superposedSignal` and
  `InformationTheory.NomaChannel.normSq_receivedTerm_eq`.
- `Papers.arxiv_2103_16503.hasLaw_normSq_of_rayleighChannel`,
  `Papers.arxiv_2103_16503.ae_normSq_pos_of_rayleighChannel`, and
  `Papers.arxiv_2103_16503.integral_normSq_of_rayleighChannel`: Exponential distribution
  $\mathrm{Exp}(\lambda_n^{-1})$, almost-sure positivity, and mean $\lambda_n$ of $|h_n|^2$ for
  complex Rayleigh fading `ProbabilityTheory.complexScalarRayleighLaw`.
- `Papers.arxiv_2103_16503.integral_awgn_zero`,
  `Papers.arxiv_2103_16503.integral_normSq_awgn`, and
  `Papers.arxiv_2103_16503.isSortedChannelGains_normSq_sampleSortedComplexChannels`: Zero mean
  and variance $\sigma^2$ of proper complex AWGN noise `InformationTheory.complexGaussian1D 0 σSq`,
  plus a concrete sorted complex channel realization.
- `Papers.arxiv_2103_16503.nomaTransmitSNR`: Base-station transmit SNR $\rho_t = P_t / \sigma^2$.
- `Papers.arxiv_2103_16503.UserDecodingOrder` and
  `Papers.arxiv_2103_16503.SystemDecodingOrder`: Permutation representations of single-user and
  system-wide SIC decoding orders, matrix forms (`decodingOrderMatrix`, `decodingOrderEntry1`),
  single-user enumeration $\mathbb{P} = \{P_1, \dots, P_6\}$ (`userPermEquiv`), Algorithm 1
  enumeration $\mathbb{D} = \{\mathcal{D}_1, \dots, \mathcal{D}_{216}\}$ (`algo1Equiv`),
  conventional order $\mathcal{D}_{216}$ (`conventionalDecodingOrder`), and proposed sub-optimal
  order $\mathcal{D}_{10}$ (`suboptimalDecodingOrder`).

## Source correspondence

- Section II-A (``): `nomaPathLossMean`, `IsSortedChannelGains`,
  `IsValidPowerAlloc`, Equation (1) (`nomaTransmittedSignal`), Equation (2)
  (`nomaReceivedSignal`), `nomaReceivedSignal_eq_superposedSignal`,
  `normSq_receivedUserTerm_eq`, `hasLaw_normSq_of_rayleighChannel`,
  `integral_normSq_of_rayleighChannel`, `integral_awgn_zero`, `integral_normSq_awgn`,
  `sampleSortedComplexChannels`, `isSortedChannelGains_normSq_sampleSortedComplexChannels`, and
  `nomaTransmitSNR`.
- Section II-B, Algorithm 1 (``), and Fig. 2(a)–(b):
  `UserDecodingOrder`, `SystemDecodingOrder`, `decodingOrderMatrix`, `decodingOrderEntry1`,
  `userPerm`, `userPermEquiv`, `algo1SystemDecodingOrder`, `algo1Equiv`,
  `conventionalDecodingOrder`, `suboptimalDecodingOrder`,
  `decodingOrderEntry1_conventionalDecodingOrder`, and
  `decodingOrderEntry1_suboptimalDecodingOrder`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for source discrepancies in Sections III–V.
-/

public section

namespace Papers.arxiv_2103_16503

open PaperLib
open scoped BigOperators

/-! ### Section II-A: Physical Downlink NOMA Transmission, Fading, and AWGN Model -/

/-- Mean exponential channel power gain $\lambda_n = L_p d_n^{-e}$ at distance $d_n$ from the base
station with path loss constant $L_p$ and path loss exponent $e$. -/
noncomputable def nomaPathLossMean (Lp d e : ℝ) : ℝ :=
  Lp * d ^ (-e)

theorem nomaPathLossMean_def (Lp d e : ℝ) :
    nomaPathLossMean Lp d e = Lp * d ^ (-e) := by
  unfold nomaPathLossMean; rfl

/-- The mean channel power gain is strictly positive for positive path loss constant $L_p > 0$ and
positive distance $d > 0$. -/
theorem nomaPathLossMean_pos {Lp d : ℝ} (hLp : 0 < Lp) (hd : 0 < d) (e : ℝ) :
    0 < nomaPathLossMean Lp d e :=
  mul_pos hLp (Real.rpow_pos_of_pos hd (-e))

/-- For positive path loss constant $L_p > 0$ and positive path loss exponent $e > 0$, the mean
channel power gain strictly decreases with distance $0 < d_1 < d_2$. -/
theorem nomaPathLossMean_strictAnti {Lp d₁ d₂ e : ℝ} (hLp : 0 < Lp) (he : 0 < e)
    (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    nomaPathLossMean Lp d₂ e < nomaPathLossMean Lp d₁ e := by
  rw [nomaPathLossMean_def, nomaPathLossMean_def]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_neg hd₁ hd (neg_lt_zero.mpr he)) hLp

/-- Standing channel ordering hypothesis: all user channel power gains are strictly positive and
sorted in strictly decreasing order $g(0) > g(1) > \dots > g(N-1) > 0$. -/
def IsSortedChannelGains {N : ℕ} (g : Fin N → ℝ) : Prop :=
  (∀ n, 0 < g n) ∧ StrictAnti g

theorem isSortedChannelGains_def {N : ℕ} (g : Fin N → ℝ) :
    IsSortedChannelGains g = ((∀ n, 0 < g n) ∧ StrictAnti g) := by
  unfold IsSortedChannelGains; rfl

@[simp, grind =]
theorem isSortedChannelGains_iff {N : ℕ} (g : Fin N → ℝ) :
    IsSortedChannelGains g ↔ (∀ n, 0 < g n) ∧ StrictAnti g :=
  Iff.rfl

/-- Every user's channel power gain is strictly positive under `IsSortedChannelGains`. -/
theorem IsSortedChannelGains.pos {N : ℕ} {g : Fin N → ℝ} (hg : IsSortedChannelGains g)
    (n : Fin N) : 0 < g n :=
  hg.1 n

/-- Every user's channel power gain is nonnegative under `IsSortedChannelGains`. -/
theorem IsSortedChannelGains.nonneg {N : ℕ} {g : Fin N → ℝ} (hg : IsSortedChannelGains g)
    (n : Fin N) : 0 ≤ g n :=
  le_of_lt (hg.pos n)

/-- The channel power gain profile is strictly antitone under `IsSortedChannelGains`. -/
theorem IsSortedChannelGains.strictAnti {N : ℕ} {g : Fin N → ℝ} (hg : IsSortedChannelGains g) :
    StrictAnti g :=
  hg.2

/-- A weaker user $n > m$ has strictly smaller channel power gain $g(n) < g(m)$. -/
theorem IsSortedChannelGains.lt_of_lt {N : ℕ} {g : Fin N → ℝ} (hg : IsSortedChannelGains g)
    {m n : Fin N} (hmn : m < n) : g n < g m :=
  hg.2 hmn

/-- Under `IsSortedChannelGains`, every user's channel power gain $g(m)$ is bounded above by the
strongest user's channel power gain $g(0)$. -/
theorem IsSortedChannelGains.le_zero {N : ℕ} [NeZero N] {g : Fin N → ℝ}
    (hg : IsSortedChannelGains g) (m : Fin N) :
    g m ≤ g 0 := by
  rcases eq_or_lt_of_le (Fin.zero_le m) with h | h
  · rw [← h]
  · exact le_of_lt (hg.lt_of_lt h)

/-- Explicit characterization of sorted positive channel power gains for a 3-user NOMA system:
$0 < g(2) < g(1) < g(0)$. -/
theorem isSortedChannelGains_fin3_iff (g : Fin 3 → ℝ) :
    IsSortedChannelGains g ↔ 0 < g 2 ∧ g 2 < g 1 ∧ g 1 < g 0 := by
  constructor
  · intro hg
    exact ⟨hg.pos 2, hg.lt_of_lt (by decide), hg.lt_of_lt (by decide)⟩
  · rintro ⟨h2, h21, h10⟩
    refine ⟨?_, ?_⟩
    · intro n
      fin_cases n <;> (dsimp; linarith)
    · intro m n hmn
      fin_cases m <;> fin_cases n <;> dsimp at hmn ⊢
      · exact False.elim (lt_irrefl _ hmn)
      · exact h10
      · linarith
      · exact False.elim (not_lt_of_gt (by decide) hmn)
      · exact False.elim (lt_irrefl _ hmn)
      · exact h21
      · exact False.elim (not_lt_of_gt (by decide) hmn)
      · exact False.elim (not_lt_of_gt (by decide) hmn)
      · exact False.elim (lt_irrefl _ hmn)

/-- Valid base-station power allocation vector $\alpha$: each user receives a strictly positive
fraction $0 < \alpha_n < 1$ and the total allocated fraction sums to $\sum_{n} \alpha_n = 1$. -/
def IsValidPowerAlloc {N : ℕ} (α : Fin N → ℝ) : Prop :=
  (∀ n, 0 < α n ∧ α n < 1) ∧ ∑ n : Fin N, α n = 1

theorem isValidPowerAlloc_def {N : ℕ} (α : Fin N → ℝ) :
    IsValidPowerAlloc α = ((∀ n, 0 < α n ∧ α n < 1) ∧ ∑ n : Fin N, α n = 1) := by
  unfold IsValidPowerAlloc; rfl

@[simp, grind =]
theorem isValidPowerAlloc_iff {N : ℕ} (α : Fin N → ℝ) :
    IsValidPowerAlloc α ↔ (∀ n, 0 < α n ∧ α n < 1) ∧ ∑ n : Fin N, α n = 1 :=
  Iff.rfl

/-- Every user's power allocation coefficient $\alpha_n$ is strictly positive under
`IsValidPowerAlloc`. -/
theorem IsValidPowerAlloc.pos {N : ℕ} {α : Fin N → ℝ} (hα : IsValidPowerAlloc α) (n : Fin N) :
    0 < α n :=
  (hα.1 n).1

/-- Every user's power allocation coefficient $\alpha_n$ is nonnegative under
`IsValidPowerAlloc`. -/
theorem IsValidPowerAlloc.nonneg {N : ℕ} {α : Fin N → ℝ} (hα : IsValidPowerAlloc α) (n : Fin N) :
    0 ≤ α n :=
  le_of_lt (hα.pos n)

/-- Every user's power allocation coefficient $\alpha_n$ is strictly less than $1$ under
`IsValidPowerAlloc`. -/
theorem IsValidPowerAlloc.lt_one {N : ℕ} {α : Fin N → ℝ} (hα : IsValidPowerAlloc α) (n : Fin N) :
    α n < 1 :=
  (hα.1 n).2

/-- The power allocation coefficients sum to $1$ under `IsValidPowerAlloc`. -/
theorem IsValidPowerAlloc.sum_eq_one {N : ℕ} {α : Fin N → ℝ} (hα : IsValidPowerAlloc α) :
    ∑ n : Fin N, α n = 1 :=
  hα.2

/-- For a 3-user NOMA system, power allocation validity is equivalent to strict positivity of each
$\alpha_n$ together with $\alpha_0 + \alpha_1 + \alpha_2 = 1$. -/
theorem isValidPowerAlloc_fin3_iff (α : Fin 3 → ℝ) :
    IsValidPowerAlloc α ↔ (∀ n, 0 < α n) ∧ α 0 + α 1 + α 2 = 1 := by
  rw [isValidPowerAlloc_iff, Fin.sum_univ_three]
  constructor
  · rintro ⟨h, hsum⟩
    exact ⟨fun n ↦ (h n).1, hsum⟩
  · rintro ⟨hpos, hsum⟩
    refine ⟨fun n ↦ ⟨hpos n, ?_⟩, hsum⟩
    have h0 : 0 < α 0 := hpos 0
    have h1 : 0 < α 1 := hpos 1
    have h2 : 0 < α 2 := hpos 2
    fin_cases n <;> (dsimp; linarith)

/-- Superposition-coded complex baseband signal
$x = \sum_{n \in \mathcal{N}} \sqrt{\alpha_n P_t}\, x_n$ transmitted by the base station (Eq. 1).
-/
noncomputable def nomaTransmittedSignal {N : ℕ} (α : Fin N → ℝ) (Pt : ℝ) (x : Fin N → ℂ) : ℂ :=
  ∑ n : Fin N, ((Real.sqrt (α n * Pt) : ℝ) : ℂ) * x n

theorem nomaTransmittedSignal_def {N : ℕ} (α : Fin N → ℝ) (Pt : ℝ) (x : Fin N → ℂ) :
    nomaTransmittedSignal α Pt x = ∑ n : Fin N, ((Real.sqrt (α n * Pt) : ℝ) : ℂ) * x n := by
  unfold nomaTransmittedSignal; rfl

/-- Complex baseband signal $y_n = h_n x + w_n$ received at user $U_n$ over complex channel gain
coefficient $h_n$ with complex additive receiver noise $w_n$ (Eq. 2). -/
def nomaReceivedSignal (h x w : ℂ) : ℂ :=
  h * x + w

theorem nomaReceivedSignal_def (h x w : ℂ) :
    nomaReceivedSignal h x w = h * x + w := by
  unfold nomaReceivedSignal; rfl

/-- Expansion of the received signal at user $U_n$ in terms of the individual superimposed complex
user messages. -/
theorem nomaReceivedSignal_nomaTransmittedSignal {N : ℕ} (h : ℂ) (α : Fin N → ℝ) (Pt : ℝ)
    (x : Fin N → ℂ) (w : ℂ) :
    nomaReceivedSignal h (nomaTransmittedSignal α Pt x) w =
      (∑ n : Fin N, h * ((Real.sqrt (α n * Pt) : ℝ) : ℂ) * x n) + w := by
  rw [nomaReceivedSignal_def, nomaTransmittedSignal_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Canonical `PaperLib` bridge: `nomaReceivedSignal` applied to `nomaTransmittedSignal` equals
`InformationTheory.NomaChannel.superposedSignal` with uniform channel gain `h` and per-user
power `α n * Pt`. -/
theorem nomaReceivedSignal_eq_superposedSignal {N : ℕ} (h : ℂ) (α : Fin N → ℝ) (Pt : ℝ)
    (x : Fin N → ℂ) (w : ℂ) :
    nomaReceivedSignal h (nomaTransmittedSignal α Pt x) w =
      InformationTheory.NomaChannel.superposedSignal
        Finset.univ (fun _ ↦ h) (fun n ↦ α n * Pt) x w := by
  rw [nomaReceivedSignal_nomaTransmittedSignal,
    InformationTheory.NomaChannel.superposedSignal_def]

/-- Instantaneous received signal power of a single user term under unit-energy message symbol
`Complex.normSq (x n) = 1` equals `α n * Pt * Complex.normSq h`. -/
theorem normSq_receivedUserTerm_eq {N : ℕ} (h : ℂ) {α : Fin N → ℝ} {Pt : ℝ}
    (x : Fin N → ℂ) (n : Fin N) (hα : 0 ≤ α n) (hPt : 0 ≤ Pt)
    (hx : Complex.normSq (x n) = 1) :
    Complex.normSq (h * ((Real.sqrt (α n * Pt) : ℝ) : ℂ) * x n) =
      (α n * Pt) * Complex.normSq h :=
  InformationTheory.NomaChannel.normSq_receivedTerm_eq h (x n) (mul_nonneg hα hPt) hx

/-- Canonical Rayleigh fading law: if a complex channel coefficient $h$ follows
`ProbabilityTheory.complexScalarRayleighLaw (nomaPathLossMean Lp d e)` with $L_p > 0$ and $d > 0$,
then its channel power gain $|h|^2 = \mathrm{Complex.normSq}(h)$ follows the exponential
distribution `expMeasure (nomaPathLossMean Lp d e)⁻¹`. -/
theorem hasLaw_normSq_of_rayleighChannel {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {h : Ω → ℂ} {Lp d e : ℝ}
    (hLp : 0 < Lp) (hd : 0 < d)
    (hh : ProbabilityTheory.HasLaw h
      (ProbabilityTheory.complexScalarRayleighLaw (nomaPathLossMean Lp d e)) P) :
    ProbabilityTheory.HasLaw (fun ω ↦ Complex.normSq (h ω))
      (ProbabilityTheory.expMeasure (nomaPathLossMean Lp d e)⁻¹) P := by
  have hsq : (fun ω ↦ Complex.normSq (h ω)) = fun ω ↦ ‖h ω‖ ^ 2 := by
    funext ω
    exact Complex.normSq_eq_norm_sq (h ω)
  rw [hsq]
  exact ProbabilityTheory.hasLaw_norm_sq_of_complexScalarRayleigh hh
    (nomaPathLossMean_pos hLp hd e)

/-- Almost-sure positivity of the Rayleigh fading channel power gain $|h|^2 > 0$. -/
theorem ae_normSq_pos_of_rayleighChannel {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {h : Ω → ℂ} {Lp d e : ℝ}
    (hLp : 0 < Lp) (hd : 0 < d)
    (hh : ProbabilityTheory.HasLaw h
      (ProbabilityTheory.complexScalarRayleighLaw (nomaPathLossMean Lp d e)) P) :
    ∀ᵐ ω ∂P, 0 < Complex.normSq (h ω) :=
  TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hasLaw_normSq_of_rayleighChannel hLp hd hh)

/-- The expected channel power gain $\mathbb{E}[|h|^2]$ of a complex scalar Rayleigh fading channel
with mean parameter $\lambda = L_p d^{-e}$ equals $\lambda$. -/
theorem integral_normSq_of_rayleighChannel {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {h : Ω → ℂ} {Lp d e : ℝ}
    (hLp : 0 < Lp) (hd : 0 < d)
    (hh : ProbabilityTheory.HasLaw h
      (ProbabilityTheory.complexScalarRayleighLaw (nomaPathLossMean Lp d e)) P) :
    ∫ ω, Complex.normSq (h ω) ∂P = nomaPathLossMean Lp d e := by
  have hlaw := hasLaw_normSq_of_rayleighChannel hLp hd hh
  rw [hlaw.integral_eq, TauCeti.Probability.integral_id_expMeasure
    (inv_pos.mpr (nomaPathLossMean_pos hLp hd e)), inv_inv]

/-- Zero mean of proper complex additive white Gaussian receiver noise
$w_n \sim \mathcal{CN}(0, \sigma^2)$. -/
theorem integral_awgn_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {w : Ω → ℂ} {σSq : ℝ}
    (hw : ProbabilityTheory.HasLaw w (InformationTheory.complexGaussian1D 0 σSq) P) :
    ∫ ω, w ω ∂P = 0 := by
  rw [hw.integral_eq, InformationTheory.integral_id_complexGaussian1D]

/-- Second moment (noise power) $\mathbb{E}[|w_n|^2] = \sigma^2$ of proper complex additive white
Gaussian receiver noise $w_n \sim \mathcal{CN}(0, \sigma^2)$ for $\sigma^2 \ge 0$. -/
theorem integral_normSq_awgn {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {w : Ω → ℂ} {σSq : ℝ} (hσ : 0 ≤ σSq)
    (hw : ProbabilityTheory.HasLaw w (InformationTheory.complexGaussian1D 0 σSq) P) :
    ∫ ω, Complex.normSq (w ω) ∂P = σSq := by
  have hsq : (fun ω ↦ Complex.normSq (w ω)) = (fun z : ℂ ↦ ‖z‖ ^ 2) ∘ w := by
    funext ω
    exact Complex.normSq_eq_norm_sq (w ω)
  rw [hsq, hw.integral_comp (f := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop),
    InformationTheory.integral_norm_sq_complexGaussian1D hσ]

/-- Concrete sorted complex channel vector $(2, 1 + i, 1)$ with power gains $4 > 2 > 1 > 0$. -/
def sampleSortedComplexChannels : Fin 3 → ℂ :=
  ![(2 : ℂ), 1 + Complex.I, 1]

/-- The channel power gains `Complex.normSq (sampleSortedComplexChannels n)` satisfy
`IsSortedChannelGains`. -/
theorem isSortedChannelGains_normSq_sampleSortedComplexChannels :
    IsSortedChannelGains (fun n ↦ Complex.normSq (sampleSortedComplexChannels n)) := by
  rw [isSortedChannelGains_fin3_iff]
  simp only [sampleSortedComplexChannels, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Complex.normSq_ofNat,
    Complex.normSq_one]
  have hmid : Complex.normSq (1 + Complex.I) = 2 := by
    rw [Complex.normSq_apply]
    norm_num
  rw [hmid]
  norm_num

/-- Base-station transmit signal-to-noise ratio $\rho_t = P_t / \sigma^2$. -/
noncomputable def nomaTransmitSNR (Pt σSq : ℝ) : ℝ :=
  Pt / σSq

theorem nomaTransmitSNR_def (Pt σSq : ℝ) :
    nomaTransmitSNR Pt σSq = Pt / σSq := by
  unfold nomaTransmitSNR; rfl

/-- The base-station transmit SNR $\rho_t = P_t / \sigma^2$ is strictly positive when transmit power
$P_t > 0$ and noise variance $\sigma^2 > 0$. -/
theorem nomaTransmitSNR_pos {Pt σSq : ℝ} (hPt : 0 < Pt) (hσ : 0 < σSq) :
    0 < nomaTransmitSNR Pt σSq :=
  div_pos hPt hσ

/-! ### Section II-B: Decoding Order Representation and Algorithm 1 -/

/-- A single-user SIC decoding order for $N$-user NOMA is a permutation $p$ of `Fin N`, where
$p(k) = n$ means user $U_n$ is decoded at stage $k$ and $p^{-1}(n) = k$ is the stage at which
user $U_n$ is decoded. -/
abbrev UserDecodingOrder (N : ℕ) := Equiv.Perm (Fin N)

/-- A system decoding order $\mathcal{D}$ for $N$-user untrusted NOMA assigns an independent
single-user SIC decoding order $\mathcal{D}(m)$ to each receiver $U_m$. -/
abbrev SystemDecodingOrder (N : ℕ) := Fin N → Equiv.Perm (Fin N)

/-- Matrix representation $D_{km} = D_m(k)$ of a system decoding order $D$, where row $k$ is the
SIC decoding stage and column $m$ is the decoding order followed by receiver $U_m$. -/
@[expose] def decodingOrderMatrix {N : ℕ} (D : SystemDecodingOrder N) :
    Matrix (Fin N) (Fin N) (Fin N) :=
  Matrix.of (fun k m ↦ D m k)

theorem decodingOrderMatrix_def {N : ℕ} (D : SystemDecodingOrder N) :
    decodingOrderMatrix D = Matrix.of (fun k m ↦ D m k) :=
  rfl

@[simp, grind =]
theorem decodingOrderMatrix_apply {N : ℕ} (D : SystemDecodingOrder N) (k m : Fin N) :
    decodingOrderMatrix D k m = D m k :=
  rfl

/-- 1-indexed user label $D_{km} \in \{1, \dots, N\}$ decoded by receiver $U_m$ at stage $k$. -/
@[expose] def decodingOrderEntry1 {N : ℕ} (D : SystemDecodingOrder N) (k m : Fin N) : ℕ :=
  (D m k).val + 1

theorem decodingOrderEntry1_def {N : ℕ} (D : SystemDecodingOrder N) (k m : Fin N) :
    decodingOrderEntry1 D k m = (D m k).val + 1 :=
  rfl

@[simp, grind =]
theorem decodingOrderEntry1_apply {N : ℕ} (D : SystemDecodingOrder N) (k m : Fin N) :
    decodingOrderEntry1 D k m = (D m k).val + 1 :=
  rfl

/-- The six single-user SIC decoding order permutations $\mathbb{P} = \{P_1, \dots, P_6\}$ for
3-user NOMA, indexed 0-based by `z : Fin 6` in the lexicographic order
`![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]` (corresponding in
1-indexed user labels to $[1,2,3]^T, [1,3,2]^T, [2,1,3]^T, [2,3,1]^T, [3,1,2]^T, [3,2,1]^T$). -/
@[expose] def userPerm : Fin 6 → Equiv.Perm (Fin 3)
  | ⟨0, _⟩ =>
    { toFun := ![0, 1, 2]
      invFun := ![0, 1, 2]
      left_inv := by decide
      right_inv := by decide }
  | ⟨1, _⟩ =>
    { toFun := ![0, 2, 1]
      invFun := ![0, 2, 1]
      left_inv := by decide
      right_inv := by decide }
  | ⟨2, _⟩ =>
    { toFun := ![1, 0, 2]
      invFun := ![1, 0, 2]
      left_inv := by decide
      right_inv := by decide }
  | ⟨3, _⟩ =>
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := by decide
      right_inv := by decide }
  | ⟨4, _⟩ =>
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := by decide
      right_inv := by decide }
  | ⟨5, _⟩ =>
    { toFun := ![2, 1, 0]
      invFun := ![2, 1, 0]
      left_inv := by decide
      right_inv := by decide }

/-- Inverse index mapping each single-user decoding order permutation on `Fin 3` to its index in
`Fin 6`. -/
@[expose] def userPermIndex (p : Equiv.Perm (Fin 3)) : Fin 6 :=
  if p 0 = 0 then
    if p 1 = 1 then 0 else 1
  else if p 0 = 1 then
    if p 1 = 0 then 2 else 3
  else
    if p 1 = 0 then 4 else 5

theorem userPermIndex_def (p : Equiv.Perm (Fin 3)) :
    userPermIndex p =
      if p 0 = 0 then
        if p 1 = 1 then 0 else 1
      else if p 0 = 1 then
        if p 1 = 0 then 2 else 3
      else
        if p 1 = 0 then 4 else 5 :=
  rfl

/-- Bijection between `Fin 6` and the single-user decoding order permutations
`Equiv.Perm (Fin 3)`. -/
@[expose] def userPermEquiv : Fin 6 ≃ Equiv.Perm (Fin 3) where
  toFun := userPerm
  invFun := userPermIndex
  left_inv := by decide
  right_inv := by decide

@[simp, grind =]
theorem userPermEquiv_apply (z : Fin 6) :
    userPermEquiv z = userPerm z :=
  rfl

@[simp, grind =]
theorem userPermEquiv_symm_apply (p : Equiv.Perm (Fin 3)) :
    userPermEquiv.symm p = userPermIndex p :=
  rfl

@[simp]
theorem userPermIndex_userPerm (z : Fin 6) :
    userPermIndex (userPerm z) = z :=
  userPermEquiv.left_inv z

@[simp]
theorem userPerm_userPermIndex (p : Equiv.Perm (Fin 3)) :
    userPerm (userPermIndex p) = p :=
  userPermEquiv.right_inv p

/-- There are $3! = 6$ possible single-user decoding orders in 3-user NOMA. -/
theorem card_userDecodingOrder_three :
    Fintype.card (UserDecodingOrder 3) = 6 := by
  decide

/-- The system decoding order $\mathcal{D}_o$ generated at step `o : Fin 216` (0-indexed,
corresponding to 1-indexed $o + 1 \in \{1, \dots, 216\}$), where outer index `o.val / 36` selects
$D_3$ (`m = 2`), middle index `(o.val / 6) % 6` selects $D_2$ (`m = 1`), and inner index
`o.val % 6` selects $D_1$ (`m = 0`). -/
@[expose] def algo1SystemDecodingOrder (o : Fin 216) : SystemDecodingOrder 3 :=
  ![userPerm ⟨o.val % 6, Nat.mod_lt _ (by decide)⟩,
    userPerm ⟨(o.val / 6) % 6, Nat.mod_lt _ (by decide)⟩,
    userPerm ⟨o.val / 36, by omega⟩]

theorem algo1SystemDecodingOrder_def (o : Fin 216) :
    algo1SystemDecodingOrder o =
      ![userPerm ⟨o.val % 6, Nat.mod_lt _ (by decide)⟩,
        userPerm ⟨(o.val / 6) % 6, Nat.mod_lt _ (by decide)⟩,
        userPerm ⟨o.val / 36, by omega⟩] :=
  rfl

/-- The 0-based enumeration index `o : Fin 216` of a 3-user system decoding order `D`. -/
@[expose] def algo1Index (D : SystemDecodingOrder 3) : Fin 216 :=
  ⟨36 * (userPermIndex (D 2)).val + 6 * (userPermIndex (D 1)).val + (userPermIndex (D 0)).val, by
    have h0 := (userPermIndex (D 0)).isLt
    have h1 := (userPermIndex (D 1)).isLt
    have h2 := (userPermIndex (D 2)).isLt
    omega⟩

theorem algo1Index_def (D : SystemDecodingOrder 3) :
    (algo1Index D).val =
      36 * (userPermIndex (D 2)).val + 6 * (userPermIndex (D 1)).val +
        (userPermIndex (D 0)).val :=
  rfl

/-- Bijection between the enumeration indices `Fin 216` and all 3-user system decoding orders
`SystemDecodingOrder 3`. -/
@[expose] def algo1Equiv : Fin 216 ≃ SystemDecodingOrder 3 where
  toFun := algo1SystemDecodingOrder
  invFun := algo1Index
  left_inv o := by
    apply Fin.ext
    have h0 : (userPermIndex (algo1SystemDecodingOrder o 0)).val = o.val % 6 := by
      change (userPermIndex (userPerm ⟨o.val % 6, _⟩)).val = o.val % 6
      rw [userPermIndex_userPerm]
    have h1 : (userPermIndex (algo1SystemDecodingOrder o 1)).val = (o.val / 6) % 6 := by
      change (userPermIndex (userPerm ⟨(o.val / 6) % 6, _⟩)).val = (o.val / 6) % 6
      rw [userPermIndex_userPerm]
    have h2 : (userPermIndex (algo1SystemDecodingOrder o 2)).val = o.val / 36 := by
      change (userPermIndex (userPerm ⟨o.val / 36, _⟩)).val = o.val / 36
      rw [userPermIndex_userPerm]
    rw [algo1Index_def, h0, h1, h2]
    omega
  right_inv D := by
    funext m
    have h0 := (userPermIndex (D 0)).isLt
    have h1 := (userPermIndex (D 1)).isLt
    have h2 := (userPermIndex (D 2)).isLt
    fin_cases m
    · change userPerm ⟨(algo1Index D).val % 6, _⟩ = D 0
      have hm : (⟨(algo1Index D).val % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
          userPermIndex (D 0) := by
        apply Fin.ext
        dsimp [algo1Index]
        omega
      rw [hm, userPerm_userPermIndex]
    · change userPerm ⟨((algo1Index D).val / 6) % 6, _⟩ = D 1
      have hm : (⟨((algo1Index D).val / 6) % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) =
          userPermIndex (D 1) := by
        apply Fin.ext
        dsimp [algo1Index]
        omega
      rw [hm, userPerm_userPermIndex]
    · change userPerm ⟨(algo1Index D).val / 36, _⟩ = D 2
      have hm : (⟨(algo1Index D).val / 36, by omega⟩ : Fin 6) =
          userPermIndex (D 2) := by
        apply Fin.ext
        dsimp [algo1Index]
        omega
      rw [hm, userPerm_userPermIndex]

@[simp, grind =]
theorem algo1Equiv_apply (o : Fin 216) :
    algo1Equiv o = algo1SystemDecodingOrder o :=
  rfl

@[simp, grind =]
theorem algo1Equiv_symm_apply (D : SystemDecodingOrder 3) :
    algo1Equiv.symm D = algo1Index D :=
  rfl

/-- The total number of system decoding orders for a 3-user untrusted NOMA system is
$3! \times 3! \times 3! = 216$. -/
theorem card_systemDecodingOrder_three :
    Fintype.card (SystemDecodingOrder 3) = 216 := by
  rw [← Fintype.card_congr algo1Equiv, Fintype.card_fin]

/-- The 216-step enumeration `algo1SystemDecodingOrder` generates the complete set $\mathbb{D}$ of
all 3-user system decoding orders. -/
theorem image_algo1SystemDecodingOrder :
    Finset.univ.image algo1SystemDecodingOrder = Finset.univ := by
  ext D
  simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
  exact ⟨algo1Index D, algo1Equiv.right_inv D⟩

/-- The conventional single-user SIC decoding order $P_6 = [3, 2, 1]^T$ (`![2, 1, 0]` in 0-based
indices), which decodes users in increasing order of channel power gain (weakest user $U_3$ first,
then $U_2$, and strongest user $U_1$ last). -/
@[expose] def conventionalUserOrder : Equiv.Perm (Fin 3) :=
  userPerm 5

theorem conventionalUserOrder_def : conventionalUserOrder = userPerm 5 :=
  rfl

@[simp, grind =] theorem conventionalUserOrder_apply_zero : conventionalUserOrder 0 = 2 := rfl
@[simp, grind =] theorem conventionalUserOrder_apply_one : conventionalUserOrder 1 = 1 := rfl
@[simp, grind =] theorem conventionalUserOrder_apply_two : conventionalUserOrder 2 = 0 := rfl

@[simp, grind =]
theorem conventionalUserOrder_symm_apply_zero : conventionalUserOrder.symm 0 = 2 := rfl

@[simp, grind =]
theorem conventionalUserOrder_symm_apply_one : conventionalUserOrder.symm 1 = 1 := rfl

@[simp, grind =]
theorem conventionalUserOrder_symm_apply_two : conventionalUserOrder.symm 2 = 0 := rfl

/-- The conventional 3-user system decoding order
$\mathcal{D}_{216} = [[3, 2, 1]^T, [3, 2, 1]^T, [3, 2, 1]^T]$, in which every receiver decodes
from weakest to strongest user (Fig. 2(a)). -/
@[expose] def conventionalDecodingOrder : SystemDecodingOrder 3 :=
  fun _ ↦ conventionalUserOrder

theorem conventionalDecodingOrder_def :
    conventionalDecodingOrder = fun _ ↦ conventionalUserOrder :=
  rfl

@[simp, grind =]
theorem conventionalDecodingOrder_apply (m : Fin 3) :
    conventionalDecodingOrder m = conventionalUserOrder :=
  rfl

/-- The conventional system decoding order $\mathcal{D}_{216}$ appears at 0-based index `215`
(1-based index $216$) of `algo1SystemDecodingOrder`. -/
theorem algo1SystemDecodingOrder_215 :
    algo1SystemDecodingOrder ⟨215, by decide⟩ = conventionalDecodingOrder := by
  funext m; fin_cases m <;> rfl

/-- Explicit 1-indexed matrix entries of $\mathcal{D}_{216}$ matching Fig. 2(a). -/
theorem decodingOrderEntry1_conventionalDecodingOrder :
    (∀ m : Fin 3, decodingOrderEntry1 conventionalDecodingOrder 0 m = 3) ∧
    (∀ m : Fin 3, decodingOrderEntry1 conventionalDecodingOrder 1 m = 2) ∧
    (∀ m : Fin 3, decodingOrderEntry1 conventionalDecodingOrder 2 m = 1) := by
  decide

/-- The proposed sub-optimal 3-user system decoding order
$\mathcal{D}_{10} = [[2, 3, 1]^T, [1, 3, 2]^T, [1, 2, 3]^T]$ (`![userPerm 3, userPerm 1,
userPerm 0]`, Fig. 2(b)), in which each user decodes its own signal at the final stage and decodes
the other two users' signals in decreasing order of channel gain during the first two stages. -/
@[expose] def suboptimalDecodingOrder : SystemDecodingOrder 3 :=
  ![userPerm 3, userPerm 1, userPerm 0]

theorem suboptimalDecodingOrder_def :
    suboptimalDecodingOrder = ![userPerm 3, userPerm 1, userPerm 0] :=
  rfl

@[simp, grind =]
theorem suboptimalDecodingOrder_zero : suboptimalDecodingOrder 0 = userPerm 3 := rfl

@[simp, grind =]
theorem suboptimalDecodingOrder_one : suboptimalDecodingOrder 1 = userPerm 1 := rfl

@[simp, grind =]
theorem suboptimalDecodingOrder_two : suboptimalDecodingOrder 2 = userPerm 0 := rfl

/-- The proposed sub-optimal system decoding order $\mathcal{D}_{10}$ appears at 0-based index `9`
(1-based index $10$) of `algo1SystemDecodingOrder`. -/
theorem algo1SystemDecodingOrder_9 :
    algo1SystemDecodingOrder ⟨9, by decide⟩ = suboptimalDecodingOrder := by
  funext m; fin_cases m <;> rfl

/-- Explicit 1-indexed matrix entries of $\mathcal{D}_{10}$ matching Fig. 2(b):
column $1$ is $[2, 3, 1]^T$, column $2$ is $[1, 3, 2]^T$, and column $3$ is $[1, 2, 3]^T$. -/
theorem decodingOrderEntry1_suboptimalDecodingOrder :
    (decodingOrderEntry1 suboptimalDecodingOrder 0 0 = 2 ∧
      decodingOrderEntry1 suboptimalDecodingOrder 1 0 = 3 ∧
      decodingOrderEntry1 suboptimalDecodingOrder 2 0 = 1) ∧
    (decodingOrderEntry1 suboptimalDecodingOrder 0 1 = 1 ∧
      decodingOrderEntry1 suboptimalDecodingOrder 1 1 = 3 ∧
      decodingOrderEntry1 suboptimalDecodingOrder 2 1 = 2) ∧
    (decodingOrderEntry1 suboptimalDecodingOrder 0 2 = 1 ∧
      decodingOrderEntry1 suboptimalDecodingOrder 1 2 = 2 ∧
      decodingOrderEntry1 suboptimalDecodingOrder 2 2 = 3) := by
  decide

end Papers.arxiv_2103_16503

end
