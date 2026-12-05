module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang X. Vu, Symeon Chatzinotas, Van-Dinh
   Nguyen, Dinh Thai Hoang, Diep N. Nguyen, Marco Di Renzo, Bjorn Ottersten, "Machine
   Learning-Enabled Joint Antenna Selection and Precoding Design: From Offline Complexity to
   Online Performance", arXiv:2101.07004 (v1), https://arxiv.org/abs/2101.07004. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Matrix.Basic

/-!
# System Model and Joint Optimization Problems P0 and P1

This module formalizes Section II (System Model) and the opening optimization formulations
`P0` and `P1(A)` of Section III of Vu et al. (`arXiv:2101.07004v1`):

- Channel estimation time `tauCsi` ($\tau_{\mathrm{csi}} = K(\lfloor N/M \rfloor + 1)$) and
  effective bandwidth `effectiveBandwidth`
  ($\bar{B} = B(1 - (\tau_{\mathrm{csi}} + \tau_{\mathrm{pro}})/T)$).
- Collection of $M$-element antenna subsets `antennaSubsets N M` of cardinality $\binom{N}{M}$,
  and active channel vectors `activeChannel h A hA k`
  ($\mathbf{h}_{k,\mathcal{A}} \in \mathbb{C}^{1 \times M}$).
- Received signal (eq:y_k), SINR, effective achievable rate (eq:R_k), and Remark 1 monotonicity
  with respect to channel estimation and processing times.
- Joint antenna selection and precoding design problem `P0` (eq:OP:0), inner precoding problem
  `P1(A)` (eq:OP:1), and the two-level decomposition equivalence `P0` $\leftrightarrow$
  $\max_{\mathcal{A} \in \boldsymbol{\mathcal{A}}} \mathrm{P1}(\mathcal{A})$ (eq:OP:0 AS).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_07004

/-- Channel estimation time in channel uses: $\tau_{\mathrm{csi}} = K(\lfloor N / M \rfloor + 1)$
(Section II, p. 3). -/
def tauCsi (N M K : ℕ) : ℕ :=
  K * (N / M + 1)

lemma tauCsi_def (N M K : ℕ) : tauCsi N M K = K * (N / M + 1) := by rfl

/-- Effective bandwidth scaling factor $\bar{B} = B\left(1 - \frac{\tau_{\mathrm{csi}} +
\tau_{\mathrm{pro}}}{T}\right)$ (Section II–III, eqs. (2) and (5)). -/
def effectiveBandwidth (B T τ_csi τ_pro : ℝ) : ℝ :=
  B * (1 - (τ_csi + τ_pro) / T)

lemma effectiveBandwidth_def (B T τ_csi τ_pro : ℝ) :
    effectiveBandwidth B T τ_csi τ_pro = B * (1 - (τ_csi + τ_pro) / T) := by rfl

/-- The collection $\boldsymbol{\mathcal{A}}$ of all $M$-element antenna subsets of $[N]$
(Section II). -/
def antennaSubsets (N M : ℕ) : Finset (Finset (Fin N)) :=
  Finset.powersetCard M (Finset.univ : Finset (Fin N))

lemma mem_antennaSubsets {N M : ℕ} {A : Finset (Fin N)} :
    A ∈ antennaSubsets N M ↔ A.card = M := by
  simp [antennaSubsets]

/-- Every antenna subset $\mathcal{A} \in \boldsymbol{\mathcal{A}}$ has cardinality $M$. -/
theorem card_mem_antennaSubsets {N M : ℕ} {A : Finset (Fin N)} (hA : A ∈ antennaSubsets N M) :
    A.card = M :=
  (mem_antennaSubsets).mp hA

/-- The total number of candidate antenna subsets is $|\boldsymbol{\mathcal{A}}| = \binom{N}{M}$
(Section II). -/
theorem card_antennaSubsets (N M : ℕ) :
    (antennaSubsets N M).card = Nat.choose N M := by
  simp [antennaSubsets]

/-- Concrete example from Section III-B: for $N = 20$ and $M = 8$, there are
$\binom{20}{8} = 125{,}970$ candidate antenna subsets. -/
theorem card_antennaSubsets_20_8 :
    (antennaSubsets 20 8).card = 125970 := by
  rw [card_antennaSubsets]
  decide

/-- The active channel row vector $\mathbf{h}_{k,\mathcal{A}} \in \mathbb{C}^{1 \times M}$
formed by restricting $\mathbf{h}_k \in \mathbb{C}^{1 \times N}$ to the $M$ selected antennas
$a_1 < \dots < a_M$ in $\mathcal{A}$ (Section II). -/
def activeChannel {N M K : ℕ} (h : Fin K → Fin N → ℂ)
    (A : Finset (Fin N)) (hA : A.card = M) (k : Fin K) : Fin M → ℂ :=
  fun m => h k (A.orderEmbOfFin hA m)

@[simp]
lemma activeChannel_apply {N M K : ℕ} (h : Fin K → Fin N → ℂ)
    (A : Finset (Fin N)) (hA : A.card = M) (k : Fin K) (m : Fin M) :
    activeChannel h A hA k m = h k (A.orderEmbOfFin hA m) := by rfl

/-- Complex row-by-column inner product $\mathbf{h} \mathbf{w} = \sum_{m=1}^M h_m w_m$ for
$\mathbf{h} \in \mathbb{C}^{1 \times M}$ and $\mathbf{w} \in \mathbb{C}^{M \times 1}$. -/
def channelProj {M : ℕ} (h w : Fin M → ℂ) : ℂ :=
  dotProduct h w

lemma channelProj_def {M : ℕ} (h w : Fin M → ℂ) :
    channelProj h w = ∑ m : Fin M, h m * w m := by rfl

/-- Received signal at user $k$:
$y_{k,\mathcal{A}} = \mathbf{h}_{k,\mathcal{A}}\mathbf{w}_{k,\mathcal{A}} x_k +
\sum_{i \neq k} \mathbf{h}_{k,\mathcal{A}}\mathbf{w}_{i,\mathcal{A}} x_i + n_k$ (eq:y_k). -/
def receivedSignal {M K : ℕ} (hA w : Fin K → Fin M → ℂ) (x : Fin K → ℂ) (n : Fin K → ℂ)
    (k : Fin K) : ℂ :=
  channelProj (hA k) (w k) * x k +
    ∑ i ∈ Finset.univ.erase k, channelProj (hA k) (w i) * x i + n k

lemma receivedSignal_eq_sum {M K : ℕ} (hA w : Fin K → Fin M → ℂ) (x n : Fin K → ℂ) (k : Fin K) :
    receivedSignal hA w x n k =
      (∑ i : Fin K, channelProj (hA k) (w i) * x i) + n k := by
  unfold receivedSignal
  rw [Finset.add_sum_erase Finset.univ (fun i => channelProj (hA k) (w i) * x i)
    (Finset.mem_univ k)]

/-- Desired signal power $|\mathbf{h}_{k,\mathcal{A}}\mathbf{w}_{k,\mathcal{A}}|^2$ for user $k$. -/
def signalPower {M K : ℕ} (hA w : Fin K → Fin M → ℂ) (k : Fin K) : ℝ :=
  ‖channelProj (hA k) (w k)‖ ^ 2

lemma signalPower_def {M K : ℕ} (hA w : Fin K → Fin M → ℂ) (k : Fin K) :
    signalPower hA w k = ‖channelProj (hA k) (w k)‖ ^ 2 := by rfl

lemma signalPower_nonneg {M K : ℕ} (hA w : Fin K → Fin M → ℂ) (k : Fin K) :
    0 ≤ signalPower hA w k :=
  sq_nonneg _

/-- Inter-user interference plus noise power
$\sum_{i \neq k} |\mathbf{h}_{k,\mathcal{A}}\mathbf{w}_{i,\mathcal{A}}|^2 + \sigma^2$. -/
def interferencePlusNoise {M K : ℕ} (hA w : Fin K → Fin M → ℂ) (σ_sq : ℝ) (k : Fin K) : ℝ :=
  (∑ i ∈ Finset.univ.erase k, ‖channelProj (hA k) (w i)‖ ^ 2) + σ_sq

lemma interferencePlusNoise_def {M K : ℕ} (hA w : Fin K → Fin M → ℂ) (σ_sq : ℝ) (k : Fin K) :
    interferencePlusNoise hA w σ_sq k =
      (∑ i ∈ Finset.univ.erase k, ‖channelProj (hA k) (w i)‖ ^ 2) + σ_sq := by rfl

lemma interferencePlusNoise_pos {M K : ℕ} (hA w : Fin K → Fin M → ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    (k : Fin K) : 0 < interferencePlusNoise hA w σ_sq k := by
  unfold interferencePlusNoise
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.erase k, ‖channelProj (hA k) (w i)‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Total received power including desired signal, interference, and noise:
$\sigma^2 + \sum_{i=1}^K |\mathbf{h}_{k,\mathcal{A}}\mathbf{w}_{i,\mathcal{A}}|^2$. -/
lemma signal_add_interferencePlusNoise {M K : ℕ} (hA w : Fin K → Fin M → ℂ) (σ_sq : ℝ)
    (k : Fin K) :
    signalPower hA w k + interferencePlusNoise hA w σ_sq k =
      (∑ i : Fin K, ‖channelProj (hA k) (w i)‖ ^ 2) + σ_sq := by
  unfold signalPower interferencePlusNoise
  rw [← add_assoc,
    Finset.add_sum_erase Finset.univ (fun i => ‖channelProj (hA k) (w i)‖ ^ 2)
      (Finset.mem_univ k)]

/-- Signal-to-interference-plus-noise ratio (SINR) of user $k$:
$\mathrm{SINR}_k = \frac{|\mathbf{h}_{k,\mathcal{A}}\mathbf{w}_{k,\mathcal{A}}|^2}
{\sum_{i \neq k} |\mathbf{h}_{k,\mathcal{A}}\mathbf{w}_{i,\mathcal{A}}|^2 + \sigma^2}$. -/
def sinr {M K : ℕ} (hA w : Fin K → Fin M → ℂ) (σ_sq : ℝ) (k : Fin K) : ℝ :=
  signalPower hA w k / interferencePlusNoise hA w σ_sq k

lemma sinr_def {M K : ℕ} (hA w : Fin K → Fin M → ℂ) (σ_sq : ℝ) (k : Fin K) :
    sinr hA w σ_sq k = signalPower hA w k / interferencePlusNoise hA w σ_sq k := by rfl

lemma sinr_nonneg {M K : ℕ} (hA w : Fin K → Fin M → ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq) (k : Fin K) :
    0 ≤ sinr hA w σ_sq k :=
  div_nonneg (signalPower_nonneg hA w k) (le_of_lt (interferencePlusNoise_pos hA w hσ k))

/-- Squared Euclidean norm $\|\mathbf{w}_k\|_2^2 = \sum_{m=1}^M |w_{k,m}|^2$ of a precoding
vector. -/
def vecNormSq {M : ℕ} (w : Fin M → ℂ) : ℝ :=
  ∑ m : Fin M, ‖w m‖ ^ 2

lemma vecNormSq_def {M : ℕ} (w : Fin M → ℂ) :
    vecNormSq w = ∑ m : Fin M, ‖w m‖ ^ 2 := by rfl

lemma vecNormSq_nonneg {M : ℕ} (w : Fin M → ℂ) : 0 ≤ vecNormSq w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma vecNormSq_eq_zero_iff {M : ℕ} (w : Fin M → ℂ) : vecNormSq w = 0 ↔ w = 0 := by
  constructor
  · intro h
    ext m
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖w i‖)).mp h m
      (Finset.mem_univ m)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsum)
  · rintro rfl
    simp [vecNormSq]

/-- Total transmit power $\sum_{k=1}^K \|\mathbf{w}_{k,\mathcal{A}}\|^2$ (Section II). -/
def totalTransmitPower {M K : ℕ} (w : Fin K → Fin M → ℂ) : ℝ :=
  ∑ k : Fin K, vecNormSq (w k)

lemma totalTransmitPower_def {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    totalTransmitPower w = ∑ k : Fin K, vecNormSq (w k) := by rfl

lemma totalTransmitPower_nonneg {M K : ℕ} (w : Fin K → Fin M → ℂ) :
    0 ≤ totalTransmitPower w :=
  Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _

/-- Effective achievable rate of user $k$:
$R_k(\mathcal{A}) = \bar{B} \log_2(1 + \mathrm{SINR}_k)$ (eq:R_k). -/
def effectiveRate {M K : ℕ} (Bbar : ℝ) (hA w : Fin K → Fin M → ℂ) (σ_sq : ℝ) (k : Fin K) : ℝ :=
  Bbar * Real.logb 2 (1 + sinr hA w σ_sq k)

lemma effectiveRate_def {M K : ℕ} (Bbar : ℝ) (hA w : Fin K → Fin M → ℂ) (σ_sq : ℝ) (k : Fin K) :
    effectiveRate Bbar hA w σ_sq k = Bbar * Real.logb 2 (1 + sinr hA w σ_sq k) := by rfl

lemma logb_two_one_add_sinr_nonneg {M K : ℕ} (hA w : Fin K → Fin M → ℂ) {σ_sq : ℝ}
    (hσ : 0 < σ_sq) (k : Fin K) :
    0 ≤ Real.logb 2 (1 + sinr hA w σ_sq k) := by
  apply Real.logb_nonneg (by norm_num)
  linarith [sinr_nonneg hA w hσ k]

/-- Effective system sum rate $\sum_{k=1}^K R_k(\mathcal{A})$ (objective of P0 and P1). -/
def effectiveSumRate {M K : ℕ} (Bbar : ℝ) (hA w : Fin K → Fin M → ℂ) (σ_sq : ℝ) : ℝ :=
  ∑ k : Fin K, effectiveRate Bbar hA w σ_sq k

lemma effectiveSumRate_eq_mul_sum {M K : ℕ} (Bbar : ℝ) (hA w : Fin K → Fin M → ℂ) (σ_sq : ℝ) :
    effectiveSumRate Bbar hA w σ_sq =
      Bbar * ∑ k : Fin K, Real.logb 2 (1 + sinr hA w σ_sq k) := by
  simp [effectiveSumRate, effectiveRate, Finset.mul_sum]

/-- **Remark 1** (Section II, eq:R_k): Spending more time on either channel estimation
($\tau_{\mathrm{csi}}$) or computational processing ($\tau_{\mathrm{pro}}$) degrades
(does not increase) the effective achievable rate $R_k(\mathcal{A})$. -/
theorem remark1_effectiveRate_antitone_overhead {M K : ℕ}
    {B T τ_csi₁ τ_csi₂ τ_pro₁ τ_pro₂ σ_sq : ℝ}
    (hB : 0 ≤ B) (hT : 0 < T) (hσ : 0 < σ_sq)
    (hτ : τ_csi₁ + τ_pro₁ ≤ τ_csi₂ + τ_pro₂)
    (hA w : Fin K → Fin M → ℂ) (k : Fin K) :
    effectiveRate (effectiveBandwidth B T τ_csi₂ τ_pro₂) hA w σ_sq k ≤
      effectiveRate (effectiveBandwidth B T τ_csi₁ τ_pro₁) hA w σ_sq k := by
  unfold effectiveRate effectiveBandwidth
  apply mul_le_mul_of_nonneg_right _ (logb_two_one_add_sinr_nonneg hA w hσ k)
  apply mul_le_mul_of_nonneg_left _ hB
  have hdiv : (τ_csi₁ + τ_pro₁) / T ≤ (τ_csi₂ + τ_pro₂) / T :=
    div_le_div_of_nonneg_right hτ (le_of_lt hT)
  linarith

/-- Strict version of **Remark 1**: if $B > 0$, $T > 0$, $\sigma^2 > 0$, and user $k$ has
positive desired signal power $|\mathbf{h}_{k,\mathcal{A}}\mathbf{w}_{k,\mathcal{A}}|^2 > 0$,
then strictly larger overhead $\tau_{\mathrm{csi}} + \tau_{\mathrm{pro}}$ yields a strictly
smaller effective rate. -/
theorem remark1_effectiveRate_strictAnti_overhead {M K : ℕ}
    {B T τ_csi₁ τ_csi₂ τ_pro₁ τ_pro₂ σ_sq : ℝ}
    (hB : 0 < B) (hT : 0 < T) (hσ : 0 < σ_sq)
    (hτ : τ_csi₁ + τ_pro₁ < τ_csi₂ + τ_pro₂)
    (hA w : Fin K → Fin M → ℂ) (k : Fin K)
    (hsig : 0 < signalPower hA w k) :
    effectiveRate (effectiveBandwidth B T τ_csi₂ τ_pro₂) hA w σ_sq k <
      effectiveRate (effectiveBandwidth B T τ_csi₁ τ_pro₁) hA w σ_sq k := by
  unfold effectiveRate effectiveBandwidth
  have hsinr : 0 < sinr hA w σ_sq k :=
    div_pos hsig (interferencePlusNoise_pos hA w hσ k)
  have hlog : 0 < Real.logb 2 (1 + sinr hA w σ_sq k) :=
    Real.logb_pos (by norm_num) (by linarith)
  apply mul_lt_mul_of_pos_right _ hlog
  apply mul_lt_mul_of_pos_left _ hB
  have hdiv : (τ_csi₁ + τ_pro₁) / T < (τ_csi₂ + τ_pro₂) / T :=
    div_lt_div_of_pos_right hτ hT
  linarith

/-! ### Optimization Problems P0 (eq:OP:0) and P1(A) (eq:OP:1) -/

/-- Feasibility of precoding vectors `w` for Problem `P1(A)` (eq:OP:1, constraints (5a)–(5b))
for a fixed active channel matrix `hA : Fin K → Fin M → ℂ`. -/
def IsFeasibleP1 {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA : Fin K → Fin M → ℂ) (w : Fin K → Fin M → ℂ) : Prop :=
  (∀ k : Fin K, η k ≤ effectiveRate Bbar hA w σ_sq k) ∧
    totalTransmitPower w ≤ P_tot

lemma isFeasibleP1_iff {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA w : Fin K → Fin M → ℂ) :
    IsFeasibleP1 Bbar σ_sq P_tot η hA w ↔
      (∀ k : Fin K, η k ≤ effectiveRate Bbar hA w σ_sq k) ∧
        totalTransmitPower w ≤ P_tot := by rfl

/-- A candidate antenna subset $\mathcal{A} \in \boldsymbol{\mathcal{A}}$ paired with its
cardinality proof. -/
abbrev AntennaSubset (N M : ℕ) := {A : Finset (Fin N) // A.card = M}

/-- Feasibility of a pair `(A, w)` for the joint optimization problem `P0` (eq:OP:0). -/
def IsFeasibleP0 {N M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (h : Fin K → Fin N → ℂ) (A : AntennaSubset N M) (w : Fin K → Fin M → ℂ) : Prop :=
  IsFeasibleP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2) w

lemma isFeasibleP0_iff {N M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (h : Fin K → Fin N → ℂ) (A : AntennaSubset N M) (w : Fin K → Fin M → ℂ) :
    IsFeasibleP0 Bbar σ_sq P_tot η h A w ↔
      IsFeasibleP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2) w := by rfl

/-- Upper bound on the achievable sum rate of any feasible precoder of `P1`:
$\bar{B} \sum_{k=1}^K \log_2(1 + P_{\mathrm{tot}} \|\mathbf{h}_{k,\mathcal{A}}\|^2 / \sigma^2)$. -/
def p1SumRateUpperBound {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (hA : Fin K → Fin M → ℂ) : ℝ :=
  Bbar * ∑ k : Fin K, Real.logb 2 (1 + P_tot * vecNormSq (hA k) / σ_sq)

lemma p1SumRateUpperBound_def {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (hA : Fin K → Fin M → ℂ) :
    p1SumRateUpperBound Bbar σ_sq P_tot hA =
      Bbar * ∑ k : Fin K, Real.logb 2 (1 + P_tot * vecNormSq (hA k) / σ_sq) := by rfl

/-- Cauchy–Schwarz bound $|\mathbf{h}\mathbf{w}|^2 \le \|\mathbf{h}\|^2 \|\mathbf{w}\|^2$. -/
theorem norm_channelProj_sq_le {M : ℕ} (h w : Fin M → ℂ) :
    ‖channelProj h w‖ ^ 2 ≤ vecNormSq h * vecNormSq w := by
  have h1 : ‖channelProj h w‖ ≤ ∑ m : Fin M, ‖h m‖ * ‖w m‖ := by
    calc ‖channelProj h w‖ = ‖∑ m : Fin M, h m * w m‖ := rfl
      _ ≤ ∑ m : Fin M, ‖h m * w m‖ := norm_sum_le _ _
      _ = ∑ m : Fin M, ‖h m‖ * ‖w m‖ := by simp
  have h2 : (∑ m : Fin M, ‖h m‖ * ‖w m‖) ^ 2 ≤
      (∑ m : Fin M, ‖h m‖ ^ 2) * (∑ m : Fin M, ‖w m‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m => ‖h m‖) (fun m => ‖w m‖)
  have hnn : 0 ≤ ‖channelProj h w‖ := norm_nonneg _
  unfold vecNormSq
  nlinarith

/-- Every feasible precoder for `P1` has effective sum rate bounded above by
`p1SumRateUpperBound`. -/
theorem effectiveSumRate_le_upperBound {M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 ≤ Bbar) (hσ : 0 < σ_sq) {η : Fin K → ℝ}
    {hA w : Fin K → Fin M → ℂ} (hw : IsFeasibleP1 Bbar σ_sq P_tot η hA w) :
    effectiveSumRate Bbar hA w σ_sq ≤ p1SumRateUpperBound Bbar σ_sq P_tot hA := by
  rw [effectiveSumRate_eq_mul_sum, p1SumRateUpperBound]
  apply mul_le_mul_of_nonneg_left _ hB
  apply Finset.sum_le_sum
  intro k _
  apply Real.logb_le_logb_of_le (by norm_num)
  · linarith [sinr_nonneg hA w hσ k]
  · gcongr
    have hw_le : vecNormSq (w k) ≤ P_tot := by
      calc vecNormSq (w k)
          ≤ ∑ j : Fin K, vecNormSq (w j) :=
            Finset.single_le_sum (fun j _ => vecNormSq_nonneg (w j)) (Finset.mem_univ k)
        _ = totalTransmitPower w := rfl
        _ ≤ P_tot := hw.2
    have hsig : signalPower hA w k ≤ P_tot * vecNormSq (hA k) := by
      calc signalPower hA w k = ‖channelProj (hA k) (w k)‖ ^ 2 := rfl
        _ ≤ vecNormSq (hA k) * vecNormSq (w k) := norm_channelProj_sq_le (hA k) (w k)
        _ ≤ vecNormSq (hA k) * P_tot :=
            mul_le_mul_of_nonneg_left hw_le (vecNormSq_nonneg _)
        _ = P_tot * vecNormSq (hA k) := mul_comm _ _
    have hden : σ_sq ≤ interferencePlusNoise hA w σ_sq k := by
      unfold interferencePlusNoise
      have : 0 ≤ ∑ i ∈ Finset.univ.erase k, ‖channelProj (hA k) (w i)‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    calc sinr hA w σ_sq k
        = signalPower hA w k / interferencePlusNoise hA w σ_sq k := rfl
      _ ≤ signalPower hA w k / σ_sq :=
          div_le_div_of_nonneg_left (signalPower_nonneg hA w k) hσ hden
      _ ≤ P_tot * vecNormSq (hA k) / σ_sq :=
          div_le_div_of_nonneg_right hsig (le_of_lt hσ)

/-- Optimal value of inner precoding problem `P1(A)` defined as `sSup` over feasible precoders. -/
def optValP1 {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA : Fin K → Fin M → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ w, IsFeasibleP1 Bbar σ_sq P_tot η hA w ∧
    r = effectiveSumRate Bbar hA w σ_sq}

lemma optValP1_def {M K : ℕ} (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (hA : Fin K → Fin M → ℂ) :
    optValP1 Bbar σ_sq P_tot η hA =
      sSup {r : ℝ | ∃ w, IsFeasibleP1 Bbar σ_sq P_tot η hA w ∧
        r = effectiveSumRate Bbar hA w σ_sq} := by rfl

/-- Optimal value of joint problem `P0` defined as `sSup` over all feasible `(A, w)`. -/
def optValP0 {N K : ℕ} (M : ℕ) (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (h : Fin K → Fin N → ℂ) : ℝ :=
  sSup {r : ℝ | ∃ (A : AntennaSubset N M) (w : Fin K → Fin M → ℂ),
    IsFeasibleP0 Bbar σ_sq P_tot η h A w ∧
      r = effectiveSumRate Bbar (activeChannel h A.1 A.2) w σ_sq}

lemma optValP0_def {N K : ℕ} (M : ℕ) (Bbar σ_sq P_tot : ℝ) (η : Fin K → ℝ)
    (h : Fin K → Fin N → ℂ) :
    optValP0 M Bbar σ_sq P_tot η h =
      sSup {r : ℝ | ∃ (A : AntennaSubset N M) (w : Fin K → Fin M → ℂ),
        IsFeasibleP0 Bbar σ_sq P_tot η h A w ∧
          r = effectiveSumRate Bbar (activeChannel h A.1 A.2) w σ_sq} := by rfl

/-- **Two-level Decomposition Equivalence (eq:OP:0 AS)**: Maximizing `P0` jointly over
$(\mathcal{A}, \{\mathbf{w}_{k,\mathcal{A}}\})$ is equivalent to the outer maximization
$\max_{\mathcal{A} \in \boldsymbol{\mathcal{A}}} \mathrm{P1}(\mathcal{A})$ over feasible
antenna subsets. -/
theorem optValP0_eq_sSup_optValP1 {N M K : ℕ} {Bbar σ_sq P_tot : ℝ}
    (hB : 0 ≤ Bbar) (hσ : 0 < σ_sq) (η : Fin K → ℝ) (h : Fin K → Fin N → ℂ)
    (hfeas : ∃ (A : AntennaSubset N M) (w : Fin K → Fin M → ℂ),
      IsFeasibleP0 Bbar σ_sq P_tot η h A w) :
    optValP0 M Bbar σ_sq P_tot η h =
      sSup {v : ℝ | ∃ A : AntennaSubset N M,
        (∃ w, IsFeasibleP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2) w) ∧
          v = optValP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2)} := by
  let S₀ : Set ℝ := {r : ℝ | ∃ (A : AntennaSubset N M) (w : Fin K → Fin M → ℂ),
    IsFeasibleP0 Bbar σ_sq P_tot η h A w ∧
      r = effectiveSumRate Bbar (activeChannel h A.1 A.2) w σ_sq}
  let S₁ : Set ℝ := {v : ℝ | ∃ A : AntennaSubset N M,
    (∃ w, IsFeasibleP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2) w) ∧
      v = optValP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2)}
  have hS₀_ne : S₀.Nonempty := by
    rcases hfeas with ⟨A, w, hAw⟩
    exact ⟨effectiveSumRate Bbar (activeChannel h A.1 A.2) w σ_sq, A, w, hAw, rfl⟩
  have hS₁_ne : S₁.Nonempty := by
    rcases hfeas with ⟨A, w, hAw⟩
    exact ⟨optValP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2), A, ⟨w, hAw⟩, rfl⟩
  have hP1_bdd : ∀ A : AntennaSubset N M,
      BddAbove {r : ℝ | ∃ w, IsFeasibleP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2) w ∧
        r = effectiveSumRate Bbar (activeChannel h A.1 A.2) w σ_sq} := by
    intro A
    refine ⟨p1SumRateUpperBound Bbar σ_sq P_tot (activeChannel h A.1 A.2), ?_⟩
    rintro r ⟨w, hw, rfl⟩
    exact effectiveSumRate_le_upperBound hB hσ hw
  let U : ℝ := Finset.univ.sup' (by
      rcases hfeas with ⟨A, _, _⟩
      exact ⟨A, Finset.mem_univ A⟩)
    (fun A : AntennaSubset N M => p1SumRateUpperBound Bbar σ_sq P_tot (activeChannel h A.1 A.2))
  have hS₀_bdd : BddAbove S₀ := by
    refine ⟨U, ?_⟩
    rintro r ⟨A, w, hAw, rfl⟩
    exact (effectiveSumRate_le_upperBound hB hσ hAw).trans
      (Finset.le_sup' (f := fun A : AntennaSubset N M =>
        p1SumRateUpperBound Bbar σ_sq P_tot (activeChannel h A.1 A.2)) (Finset.mem_univ A))
  have hS₁_bdd : BddAbove S₁ := by
    refine ⟨U, ?_⟩
    rintro v ⟨A, ⟨w₀, hw₀⟩, rfl⟩
    have hne : {r : ℝ | ∃ w, IsFeasibleP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2) w ∧
        r = effectiveSumRate Bbar (activeChannel h A.1 A.2) w σ_sq}.Nonempty :=
      ⟨effectiveSumRate Bbar (activeChannel h A.1 A.2) w₀ σ_sq, w₀, hw₀, rfl⟩
    refine (csSup_le hne ?_).trans
      (Finset.le_sup' (f := fun A : AntennaSubset N M =>
        p1SumRateUpperBound Bbar σ_sq P_tot (activeChannel h A.1 A.2)) (Finset.mem_univ A))
    rintro r ⟨w, hw, rfl⟩
    exact effectiveSumRate_le_upperBound hB hσ hw
  apply le_antisymm
  · refine csSup_le hS₀_ne ?_
    rintro r ⟨A, w, hAw, rfl⟩
    have hr_le : effectiveSumRate Bbar (activeChannel h A.1 A.2) w σ_sq ≤
        optValP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2) :=
      le_csSup (hP1_bdd A) ⟨w, hAw, rfl⟩
    exact hr_le.trans (le_csSup hS₁_bdd ⟨A, ⟨w, hAw⟩, rfl⟩)
  · refine csSup_le hS₁_ne ?_
    rintro v ⟨A, ⟨w₀, hw₀⟩, rfl⟩
    have hne : {r : ℝ | ∃ w, IsFeasibleP1 Bbar σ_sq P_tot η (activeChannel h A.1 A.2) w ∧
        r = effectiveSumRate Bbar (activeChannel h A.1 A.2) w σ_sq}.Nonempty :=
      ⟨effectiveSumRate Bbar (activeChannel h A.1 A.2) w₀ σ_sq, w₀, hw₀, rfl⟩
    refine csSup_le hne ?_
    rintro r ⟨w, hw, rfl⟩
    exact le_csSup hS₀_bdd ⟨A, w, hw, rfl⟩

end Papers.arxiv_2101_07004

end
