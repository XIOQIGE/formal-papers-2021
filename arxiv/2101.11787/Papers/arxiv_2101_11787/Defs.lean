module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh HajiAkhondi-Meybodi, Arash
   Mohammadi, Jamshid Abouei, Ming Hou, Konstantinos N. Plataniotis, "Joint Transmission Scheme
   and Coded Content Placement in Cluster-centric UAV-aided Cellular Networks", arXiv:2101.11787
   (updated 2021-07-15), https://arxiv.org/abs/2101.11787. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Zipf.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic

/-!
# System Model, Content Popularity, Wireless Links, and Transmission Scheme

This module formalizes the foundational network model, finite Zipf content popularity law,
three-tier content classification, femtocell wireless channel and received-signal-strength
coverage relations, and coordinated multi-point / Unmanned Aerial Vehicle transmission selection
for the Cluster-centric and Coded UAV-aided Femtocaching (CCUF) framework of
HajiAkhondi-Meybodi, Mohammadi, Abouei, Hou, and Plataniotis (`arXiv:2101.11787`,
`Parastoo_IoT_vf.tex`). All definitions and theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_11787.downloadTime` and `Papers.arxiv_2101_11787.slotTime`: total file
  download duration $T = N_s \delta_t$ and discrete slot timestamps $t_n = n \delta_t$.
* `Papers.arxiv_2101_11787.zipfPopularity`: finite Zipf request probability $p_l$ built on
  `TauCeti.Probability.finiteZipfMeasure`, together with normalization, positivity, uniform
  specialization at $\gamma = 0$, and rank monotonicity.
* `Papers.arxiv_2101_11787.popularCount`, `Papers.arxiv_2101_11787.mediocreCount`,
  `Papers.arxiv_2101_11787.popularTier`, `Papers.arxiv_2101_11787.mediocreTier`, and
  `Papers.arxiv_2101_11787.nonPopularTier`: popular and mediocre cache allocations
  $N_p = \lfloor \alpha C_f \rfloor$ and $N_a = N_s (C_f - \lfloor \alpha C_f \rfloor)$, their
  Conventional CCUF ($\alpha = 0$) and Uncoded UUF ($\alpha = 1$) specializations, and the
  pairwise disjoint three-tier partition of `Finset.Icc 1 N_c`.
* `Papers.arxiv_2101_11787.literalMediocreRange` and
  `Papers.arxiv_2101_11787.literalMediocreRange_discrepancy_example`: the unshifted interval
  $\lfloor \alpha C_f \rfloor + 1 \le l \le N_a$ and a concrete witness where $N_a > 0$ while the
  unshifted interval is empty.
* `Papers.arxiv_2101_11787.refPathLossDb`, `Papers.arxiv_2101_11787.fapPathLossDb`,
  `Papers.arxiv_2101_11787.fapChannelGainSq`, `Papers.arxiv_2101_11787.fapSinr`,
  `Papers.arxiv_2101_11787.rssiDb`, and `Papers.arxiv_2101_11787.InFapCoverage`: femtocell
  path loss, fading-attenuated channel power gain, signal-to-interference-plus-noise ratio, and
  received-signal-strength coverage area in $\mathbb{R}^2$.
* `Papers.arxiv_2101_11787.IsCellCore`, `Papers.arxiv_2101_11787.IsCellEdge`,
  `Papers.arxiv_2101_11787.IsLowSpeedUser`, `Papers.arxiv_2101_11787.IsHighSpeedUser`,
  `Papers.arxiv_2101_11787.TransmissionMode`,
  `Papers.arxiv_2101_11787.indoorTransmissionMode`, and
  `Papers.arxiv_2101_11787.ccufTransmissionMode`: indoor and outdoor user classification and
  exact transmission mode routing across Single Transmission, Joint Transmission, Parallel
  Transmission, UAV delivery, and main-server fallback.

## Source correspondence

* Section II (`Parastoo_IoT_vf.tex`, line 108): `downloadTime`, `slotTime`,
  `slotTime_eq_downloadTime`, `slotTime_strictMono`.
* Subsection II-A (`Parastoo_IoT_vf.tex`, Eq. (1), lines 125–131, 279, 340, and 479–486):
  `zipfPopularity`, `zipfPopularity_eq_div_sum`, `sum_zipfPopularity_eq_one`, `popularCount`,
  `mediocreCount`, `popularTier`, `mediocreTier`, `nonPopularTier`,
  `popularTier_union_mediocreTier_union_nonPopularTier`, `sum_zipfPopularity_tiers_eq_one`.
* Subsection II-B and Remark 1 (`Parastoo_IoT_vf.tex`, Eqs. (2)–(3) and Eq. (20), lines 143–153
  and 315–321): `refPathLossDb`, `fapPathLossDb`, `fapChannelGainSq`, `fapSinr`, `rssiDb`,
  `InFapCoverage`.
* Subsection II-B, Remark 2, and Algorithm 1 (`Parastoo_IoT_vf.tex`, line 392 and lines 416–435):
  `IsCellCore`, `IsCellEdge`, `IsLowSpeedUser`, `IsHighSpeedUser`, `TransmissionMode`,
  `indoorTransmissionMode`, `ccufTransmissionMode`.

## Formalization notes

* Mediocre content index upper bound (`Parastoo_IoT_vf.tex`, Subsection II-A line 131, Subsection
  II-B line 158, and Eq. (28) vs. Eq. (22) and line 279): lines 131 and 158 write the mediocre
  index range as $\lfloor \alpha C_f \rfloor + 1 \le l \le N_s (C_f - \lfloor \alpha C_f \rfloor)$,
  whereas line 279 defines $N_a = N_s (C_f - \lfloor \alpha C_f \rfloor)$ as the cardinality of
  mediocre contents and Eq. (22) sums mediocre contents over $N_p + 1 \le l \le N_a + N_p$.
  Whenever $(N_s + 1) \lfloor \alpha C_f \rfloor \ge N_s C_f$ with $\lfloor \alpha C_f \rfloor <
  C_f$ (for example $N_s = 7$, $C_f = 10$, $\alpha = 9/10$), the unshifted upper limit $N_a$ is at
  most $N_p$, making `literalMediocreRange` empty even though $N_a > 0$; `mediocreTier` uses the
  shifted upper endpoint $N_p + N_a$ (capped at $N_c$) from Eq. (22).
* Remark 1 Eq. (20) RSSI sign convention: Remark 1 prints
  $\mathrm{RSSI}_p(\mathrm{dB}) = \mathrm{RSSI}(d_0) + 10 \eta \log_{10}(d / d_0) + X_\sigma$
  with a `+` sign; `rssiDb` transcribes this formula verbatim without asserting distance decay.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_11787

/-! ### System Time Discretization -/

/-- Total download duration $T = N_s \delta_t$ for a content file fragmented into $N_s$ encoded
segments over time slots of duration $\delta_t$. -/
def downloadTime (N_s : ℕ) (δ_t : ℝ) : ℝ :=
  (N_s : ℝ) * δ_t

/-- Definitional expansion of `downloadTime`. -/
theorem downloadTime_def (N_s : ℕ) (δ_t : ℝ) :
    downloadTime N_s δ_t = (N_s : ℝ) * δ_t := by
  rfl

/-- Evaluation of `downloadTime` as the product of the segment count and slot duration. -/
@[simp, grind =]
theorem downloadTime_apply (N_s : ℕ) (δ_t : ℝ) :
    downloadTime N_s δ_t = (N_s : ℝ) * δ_t := by
  rfl

/-- Total download duration is nonnegative whenever the time-slot duration is nonnegative. -/
theorem downloadTime_nonneg {N_s : ℕ} {δ_t : ℝ} (hδ : 0 ≤ δ_t) :
    0 ≤ downloadTime N_s δ_t := by
  rw [downloadTime_def]
  exact mul_nonneg (Nat.cast_nonneg N_s) hδ

/-- Total download duration is strictly positive when both segment count and slot duration are
strictly positive. -/
theorem downloadTime_pos {N_s : ℕ} {δ_t : ℝ} (hN : 0 < N_s) (hδ : 0 < δ_t) :
    0 < downloadTime N_s δ_t := by
  rw [downloadTime_def]
  exact mul_pos (Nat.cast_pos.mpr hN) hδ

/-- Elapsed time $t_n = n \delta_t$ at discrete time slot $n$ with slot interval $\delta_t$. -/
def slotTime (n : ℕ) (δ_t : ℝ) : ℝ :=
  (n : ℝ) * δ_t

/-- Definitional expansion of `slotTime`. -/
theorem slotTime_def (n : ℕ) (δ_t : ℝ) :
    slotTime n δ_t = (n : ℝ) * δ_t := by
  rfl

/-- Evaluation of `slotTime` at slot index `n` and slot duration `δ_t`. -/
@[simp, grind =]
theorem slotTime_apply (n : ℕ) (δ_t : ℝ) :
    slotTime n δ_t = (n : ℝ) * δ_t := by
  rfl

/-- Consecutive time slots are separated by exactly one slot interval $\delta_t$. -/
theorem slotTime_succ (n : ℕ) (δ_t : ℝ) :
    slotTime (n + 1) δ_t = slotTime n δ_t + δ_t := by
  simp only [slotTime_apply, Nat.cast_add, Nat.cast_one]
  ring

/-- At the final segment slot $n = N_s$, the slot timestamp equals the full download duration. -/
theorem slotTime_eq_downloadTime (N_s : ℕ) (δ_t : ℝ) :
    slotTime N_s δ_t = downloadTime N_s δ_t := by
  rfl

/-- For positive slot duration $\delta_t > 0$, `slotTime` is strictly increasing in the slot
index. -/
theorem slotTime_strictMono {δ_t : ℝ} (hδ : 0 < δ_t) :
    StrictMono (fun n ↦ slotTime n δ_t) := by
  intro m n hmn
  simp only [slotTime_apply]
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hmn) hδ

/-- Comparison of slot timestamps is equivalent to comparison of slot indices when
$\delta_t > 0$. -/
theorem slotTime_lt_slotTime_iff {m n : ℕ} {δ_t : ℝ} (hδ : 0 < δ_t) :
    slotTime m δ_t < slotTime n δ_t ↔ m < n :=
  (slotTime_strictMono hδ).lt_iff_lt

/-- Any slot index $n \le N_s$ has timestamp at most the total download time when
$\delta_t \ge 0$. -/
theorem slotTime_le_downloadTime {n N_s : ℕ} {δ_t : ℝ} (hn : n ≤ N_s) (hδ : 0 ≤ δ_t) :
    slotTime n δ_t ≤ downloadTime N_s δ_t := by
  simp only [slotTime_apply, downloadTime_apply]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hδ

/-! ### Finite Zipf Content Popularity Law -/

/-- Request probability $p_l$ of the $l$-th ranked multimedia file in a library of size $N_c$ with
Zipf popularity skewness exponent $\gamma$, defined as the real singleton mass of
`TauCeti.Probability.finiteZipfMeasure`. -/
def zipfPopularity (N_c : ℕ) (γ : ℝ) (l : ℕ) : ℝ :=
  (TauCeti.Probability.finiteZipfMeasure N_c γ).real {l}

/-- Definitional expansion of `zipfPopularity` via `TauCeti.Probability.finiteZipfMeasure`. -/
theorem zipfPopularity_def (N_c : ℕ) (γ : ℝ) (l : ℕ) :
    zipfPopularity N_c γ l = (TauCeti.Probability.finiteZipfMeasure N_c γ).real {l} := by
  rfl

/-- Inside the library support $\{1, \ldots, N_c\}$, `zipfPopularity` evaluates to
$l^{-\gamma}$ divided by `TauCeti.Probability.finiteZipfNormalizer`. -/
@[simp, grind =]
theorem zipfPopularity_apply_of_mem {N_c : ℕ} (γ : ℝ) {l : ℕ} (hl : l ∈ Finset.Icc 1 N_c) :
    zipfPopularity N_c γ l =
      (l : ℝ) ^ (-γ) / TauCeti.Probability.finiteZipfNormalizer N_c γ := by
  rw [zipfPopularity_def, TauCeti.Probability.finiteZipfMeasure_real_singleton, ite_eq_left hl]

/-- Outside the library support $\{1, \ldots, N_c\}$, `zipfPopularity` is zero. -/
@[simp, grind =]
theorem zipfPopularity_apply_of_notMem {N_c : ℕ} (γ : ℝ) {l : ℕ} (hl : l ∉ Finset.Icc 1 N_c) :
    zipfPopularity N_c γ l = 0 := by
  rw [zipfPopularity_def, TauCeti.Probability.finiteZipfMeasure_real_singleton, ite_eq_right hl]

/-- Explicit finite-sum ratio formula $p_l = l^{-\gamma} / \sum_{r=1}^{N_c} r^{-\gamma}$ for every
file rank $l \in \{1, \ldots, N_c\}$. -/
theorem zipfPopularity_eq_div_sum {N_c : ℕ} (γ : ℝ) {l : ℕ} (hl : l ∈ Finset.Icc 1 N_c) :
    zipfPopularity N_c γ l = (l : ℝ) ^ (-γ) / ∑ r ∈ Finset.Icc 1 N_c, (r : ℝ) ^ (-γ) := by
  rw [zipfPopularity_apply_of_mem γ hl, TauCeti.Probability.finiteZipfNormalizer_def]

/-- Content request probabilities under `zipfPopularity` are nonnegative for all parameters. -/
theorem zipfPopularity_nonneg (N_c : ℕ) (γ : ℝ) (l : ℕ) :
    0 ≤ zipfPopularity N_c γ l := by
  rw [zipfPopularity_def]
  exact MeasureTheory.measureReal_nonneg

/-- Strict positivity of `zipfPopularity` holds if and only if the file rank lies in
$\{1, \ldots, N_c\}$. -/
theorem zipfPopularity_pos_iff (N_c : ℕ) (γ : ℝ) (l : ℕ) :
    0 < zipfPopularity N_c γ l ↔ l ∈ Finset.Icc 1 N_c := by
  by_cases hl : l ∈ Finset.Icc 1 N_c
  · rw [zipfPopularity_apply_of_mem γ hl]
    obtain ⟨hl₁, hlN⟩ := Finset.mem_Icc.mp hl
    have hpos : 0 < (l : ℝ) ^ (-γ) / TauCeti.Probability.finiteZipfNormalizer N_c γ :=
      div_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hl₁) (-γ))
        (TauCeti.Probability.finiteZipfNormalizer_pos (hl₁.trans hlN) γ)
    exact iff_of_true hpos hl
  · rw [zipfPopularity_apply_of_notMem γ hl]
    exact iff_of_false (lt_irrefl 0) hl

/-- `zipfPopularity` vanishes if and only if the file index lies outside $\{1, \ldots, N_c\}$. -/
theorem zipfPopularity_eq_zero_iff (N_c : ℕ) (γ : ℝ) (l : ℕ) :
    zipfPopularity N_c γ l = 0 ↔ l ∉ Finset.Icc 1 N_c := by
  by_cases hl : l ∈ Finset.Icc 1 N_c
  · exact ⟨fun h0 ↦ absurd ((zipfPopularity_pos_iff N_c γ l).mpr hl)
        (by rw [h0]; exact lt_irrefl 0),
      fun hnot ↦ absurd hl hnot⟩
  · exact ⟨fun _ ↦ hl, fun _ ↦ zipfPopularity_apply_of_notMem γ hl⟩

/-- Over a nonempty library $N_c > 0$, the Zipf request probabilities sum to $1$. -/
theorem sum_zipfPopularity_eq_one {N_c : ℕ} (hN : 0 < N_c) (γ : ℝ) :
    ∑ l ∈ Finset.Icc 1 N_c, zipfPopularity N_c γ l = 1 := by
  have hcongr : ∑ l ∈ Finset.Icc 1 N_c, zipfPopularity N_c γ l =
      ∑ l ∈ Finset.Icc 1 N_c,
        (l : ℝ) ^ (-γ) / TauCeti.Probability.finiteZipfNormalizer N_c γ :=
    Finset.sum_congr rfl fun l hl ↦ zipfPopularity_apply_of_mem γ hl
  rw [hcongr, ← Finset.sum_div, ← TauCeti.Probability.finiteZipfNormalizer_def]
  exact div_self (TauCeti.Probability.finiteZipfNormalizer_pos hN γ).ne'

/-- For any finite set of file indices $S$ and any nonempty library $N_c > 0$, the cumulative Zipf
request probability over $S$ is at most $1$. -/
theorem sum_zipfPopularity_le_one {N_c : ℕ} (hN : 0 < N_c) (γ : ℝ) (S : Finset ℕ) :
    ∑ l ∈ S, zipfPopularity N_c γ l ≤ 1 := by
  calc ∑ l ∈ S, zipfPopularity N_c γ l
      = ∑ l ∈ S.filter (· ∈ Finset.Icc 1 N_c), zipfPopularity N_c γ l := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hl : l ∈ Finset.Icc 1 N_c
        · rw [ite_eq_left hl]
        · rw [ite_eq_right hl, zipfPopularity_apply_of_notMem γ hl]
    _ ≤ ∑ l ∈ Finset.Icc 1 N_c, zipfPopularity N_c γ l := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun l _ _ ↦ zipfPopularity_nonneg N_c γ l
        intro l hl
        exact (Finset.mem_filter.mp hl).2
    _ = 1 := sum_zipfPopularity_eq_one hN γ

/-- Every individual file request probability is at most $1$. -/
theorem zipfPopularity_le_one (N_c : ℕ) (γ : ℝ) (l : ℕ) :
    zipfPopularity N_c γ l ≤ 1 := by
  rcases Nat.eq_zero_or_pos N_c with rfl | hN
  · have hl : l ∉ Finset.Icc 1 0 := by simp
    rw [zipfPopularity_apply_of_notMem γ hl]
    exact zero_le_one
  · simpa using sum_zipfPopularity_le_one hN γ {l}

/-- At zero skewness $\gamma = 0$, `zipfPopularity` reduces to the uniform law $1 / N_c$ on
$\{1, \ldots, N_c\}$. -/
theorem zipfPopularity_zero_skewness {N_c l : ℕ} (hl : l ∈ Finset.Icc 1 N_c) :
    zipfPopularity N_c 0 l = 1 / (N_c : ℝ) := by
  rw [zipfPopularity_apply_of_mem 0 hl, neg_zero, Real.rpow_zero,
    TauCeti.Probability.finiteZipfNormalizer_zero_right]

/-- For nonnegative skewness $\gamma \ge 0$, `zipfPopularity` is antitone with respect to the file
rank inside $\{1, \ldots, N_c\}$. -/
theorem zipfPopularity_antitone {N_c l₁ l₂ : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl₁ : 1 ≤ l₁) (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ ≤ N_c) :
    zipfPopularity N_c γ l₂ ≤ zipfPopularity N_c γ l₁ := by
  have hm₁ : l₁ ∈ Finset.Icc 1 N_c := Finset.mem_Icc.mpr ⟨hl₁, hl₁₂.trans hl₂⟩
  have hm₂ : l₂ ∈ Finset.Icc 1 N_c := Finset.mem_Icc.mpr ⟨hl₁.trans hl₁₂, hl₂⟩
  rw [zipfPopularity_apply_of_mem γ hm₁, zipfPopularity_apply_of_mem γ hm₂]
  apply div_le_div_of_nonneg_right _ (TauCeti.Probability.finiteZipfNormalizer_nonneg N_c γ)
  have hl₁_pos : 0 < (l₁ : ℝ) := Nat.cast_pos.mpr hl₁
  rw [Real.rpow_neg (Nat.cast_nonneg l₁), Real.rpow_neg (Nat.cast_nonneg l₂)]
  exact inv_anti₀ (Real.rpow_pos_of_pos hl₁_pos γ)
    (Real.rpow_le_rpow hl₁_pos.le (Nat.cast_le.mpr hl₁₂) hγ)

/-- For strictly positive skewness $\gamma > 0$, higher-ranked files (smaller rank index) have
strictly larger request probability than lower-ranked files inside $\{1, \ldots, N_c\}$. -/
theorem zipfPopularity_strictAnti {N_c l₁ l₂ : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hl₁ : 1 ≤ l₁) (hl₁₂ : l₁ < l₂) (hl₂ : l₂ ≤ N_c) :
    zipfPopularity N_c γ l₂ < zipfPopularity N_c γ l₁ := by
  have hm₁ : l₁ ∈ Finset.Icc 1 N_c := Finset.mem_Icc.mpr ⟨hl₁, hl₁₂.le.trans hl₂⟩
  have hm₂ : l₂ ∈ Finset.Icc 1 N_c := Finset.mem_Icc.mpr ⟨hl₁.trans hl₁₂.le, hl₂⟩
  have hN : 0 < N_c := hl₁.trans (hl₁₂.le.trans hl₂)
  rw [zipfPopularity_apply_of_mem γ hm₁, zipfPopularity_apply_of_mem γ hm₂]
  apply div_lt_div_of_pos_right _ (TauCeti.Probability.finiteZipfNormalizer_pos hN γ)
  have hl₁_pos : 0 < (l₁ : ℝ) := Nat.cast_pos.mpr hl₁
  rw [Real.rpow_neg (Nat.cast_nonneg l₁), Real.rpow_neg (Nat.cast_nonneg l₂)]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hl₁_pos γ)
    (Real.rpow_lt_rpow hl₁_pos.le (Nat.cast_lt.mpr hl₁₂) hγ)

/-! ### Three-Tier Content Classification and Cache Partition -/

/-- Number of popular files $N_p = \lfloor \alpha C_f \rfloor$ stored completely in each femtocell
access point of storage capacity $C_f$ under uncoded cache fraction $\alpha$. -/
def popularCount (α : ℝ) (C_f : ℕ) : ℕ :=
  ⌊α * (C_f : ℝ)⌋₊

/-- Definitional expansion of `popularCount`. -/
theorem popularCount_def (α : ℝ) (C_f : ℕ) :
    popularCount α C_f = ⌊α * (C_f : ℝ)⌋₊ := by
  rfl

/-- Evaluation of `popularCount` as $\lfloor \alpha C_f \rfloor_+$. -/
@[simp, grind =]
theorem popularCount_apply (α : ℝ) (C_f : ℕ) :
    popularCount α C_f = ⌊α * (C_f : ℝ)⌋₊ := by
  rfl

/-- Number of mediocre files $N_a = N_s (C_f - \lfloor \alpha C_f \rfloor)$ whose $N_s$ encoded
segments are distributed across an inter-cluster of femtocell access points. -/
def mediocreCount (N_s : ℕ) (α : ℝ) (C_f : ℕ) : ℕ :=
  N_s * (C_f - popularCount α C_f)

/-- Definitional expansion of `mediocreCount`. -/
theorem mediocreCount_def (N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    mediocreCount N_s α C_f = N_s * (C_f - popularCount α C_f) := by
  rfl

/-- Evaluation of `mediocreCount` in terms of `N_s`, `C_f`, and `popularCount`. -/
@[simp, grind =]
theorem mediocreCount_apply (N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    mediocreCount N_s α C_f = N_s * (C_f - ⌊α * (C_f : ℝ)⌋₊) := by
  rfl

/-- Whenever $\alpha \le 1$, the number of completely cached popular files cannot exceed the cache
capacity $C_f$. -/
theorem popularCount_le_cacheSize {α : ℝ} (hα : α ≤ 1) (C_f : ℕ) :
    popularCount α C_f ≤ C_f := by
  rw [popularCount_def]
  apply Nat.floor_le_of_le
  calc α * (C_f : ℝ) ≤ 1 * (C_f : ℝ) := mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg C_f)
    _ = (C_f : ℝ) := one_mul (C_f : ℝ)

/-- Under the Conventional CCUF specialization ($\alpha = 0$), zero files are cached uncoded. -/
theorem popularCount_zero (C_f : ℕ) :
    popularCount 0 C_f = 0 := by
  simp

/-- Under the Conventional CCUF specialization ($\alpha = 0$), all $C_f$ cache slots hold coded
segments, yielding $N_s C_f$ mediocre files. -/
theorem mediocreCount_zero (N_s C_f : ℕ) :
    mediocreCount N_s 0 C_f = N_s * C_f := by
  rw [mediocreCount_def, popularCount_zero, Nat.sub_zero]

/-- Under the Uncoded UAV-aided Femtocaching specialization ($\alpha = 1$), all $C_f$ cache slots
store complete popular files. -/
theorem popularCount_one (C_f : ℕ) :
    popularCount 1 C_f = C_f := by
  simp

/-- Under the Uncoded UAV-aided Femtocaching specialization ($\alpha = 1$), zero cache capacity is
allocated to coded mediocre files. -/
theorem mediocreCount_one (N_s C_f : ℕ) :
    mediocreCount N_s 1 C_f = 0 := by
  rw [mediocreCount_def, popularCount_one, Nat.sub_self, mul_zero]

/-- `popularCount` is monotone with respect to the uncoded cache fraction $\alpha$. -/
theorem popularCount_mono {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (C_f : ℕ) :
    popularCount α₁ C_f ≤ popularCount α₂ C_f := by
  rw [popularCount_def, popularCount_def]
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg C_f))

/-- `mediocreCount` is antitone with respect to the uncoded cache fraction $\alpha$. -/
theorem mediocreCount_antitone (N_s : ℕ) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (C_f : ℕ) :
    mediocreCount N_s α₂ C_f ≤ mediocreCount N_s α₁ C_f := by
  rw [mediocreCount_def, mediocreCount_def]
  exact Nat.mul_le_mul_left N_s (Nat.sub_le_sub_left (popularCount_mono hα C_f) C_f)

/-- When each file has at least one segment ($1 \le N_s$) and $\alpha \le 1$, an inter-cluster
caches at least $C_f$ distinct popular and mediocre files in total. -/
theorem cacheSize_le_popularCount_add_mediocreCount {N_s C_f : ℕ} {α : ℝ}
    (hN : 1 ≤ N_s) (hα : α ≤ 1) :
    C_f ≤ popularCount α C_f + mediocreCount N_s α C_f := by
  have hp : popularCount α C_f ≤ C_f := popularCount_le_cacheSize hα C_f
  have hm : 1 * (C_f - popularCount α C_f) ≤ N_s * (C_f - popularCount α C_f) :=
    Nat.mul_le_mul_right (C_f - popularCount α C_f) hN
  rw [mediocreCount_def]
  omega

/-- When files are fragmented into $N_s \ge 2$ segments and at least one cache slot is reserved
for coded placement ($\lfloor \alpha C_f \rfloor < C_f$), the total number of distinct popular and
mediocre files strictly exceeds the single-node cache capacity $C_f$. -/
theorem cacheSize_lt_popularCount_add_mediocreCount {N_s C_f : ℕ} {α : ℝ}
    (hN : 2 ≤ N_s) (hp : popularCount α C_f < C_f) :
    C_f < popularCount α C_f + mediocreCount N_s α C_f := by
  have hm : 2 * (C_f - popularCount α C_f) ≤ N_s * (C_f - popularCount α C_f) :=
    Nat.mul_le_mul_right (C_f - popularCount α C_f) hN
  rw [mediocreCount_def]
  omega

/-- Tier of popular content indices $\{1, \ldots, \min(N_p, N_c)\}$ within a library of size
$N_c$. -/
def popularTier (N_c : ℕ) (α : ℝ) (C_f : ℕ) : Finset ℕ :=
  Finset.Icc 1 (min (popularCount α C_f) N_c)

/-- Definitional expansion of `popularTier`. -/
theorem popularTier_def (N_c : ℕ) (α : ℝ) (C_f : ℕ) :
    popularTier N_c α C_f = Finset.Icc 1 (min (popularCount α C_f) N_c) := by
  rfl

/-- Membership characterization for `popularTier`. -/
@[simp, grind =]
theorem mem_popularTier_iff {N_c : ℕ} {α : ℝ} {C_f l : ℕ} :
    l ∈ popularTier N_c α C_f ↔ 1 ≤ l ∧ l ≤ popularCount α C_f ∧ l ≤ N_c := by
  rw [popularTier_def, Finset.mem_Icc, le_min_iff]

/-- Tier of mediocre content indices $\{N_p + 1, \ldots, \min(N_p + N_a, N_c)\}$ within a library
of size $N_c$. -/
def mediocreTier (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) : Finset ℕ :=
  Finset.Icc (popularCount α C_f + 1) (min (popularCount α C_f + mediocreCount N_s α C_f) N_c)

/-- Definitional expansion of `mediocreTier`. -/
theorem mediocreTier_def (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    mediocreTier N_c N_s α C_f =
      Finset.Icc (popularCount α C_f + 1)
        (min (popularCount α C_f + mediocreCount N_s α C_f) N_c) := by
  rfl

/-- Membership characterization for `mediocreTier`. -/
@[simp, grind =]
theorem mem_mediocreTier_iff {N_c N_s : ℕ} {α : ℝ} {C_f l : ℕ} :
    l ∈ mediocreTier N_c N_s α C_f ↔
      popularCount α C_f + 1 ≤ l ∧
        l ≤ popularCount α C_f + mediocreCount N_s α C_f ∧ l ≤ N_c := by
  rw [mediocreTier_def, Finset.mem_Icc, le_min_iff]

/-- Tier of non-popular content indices $\{N_p + N_a + 1, \ldots, N_c\}$ not stored in the
femtocell inter-cluster caches. -/
def nonPopularTier (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) : Finset ℕ :=
  Finset.Icc (popularCount α C_f + mediocreCount N_s α C_f + 1) N_c

/-- Definitional expansion of `nonPopularTier`. -/
theorem nonPopularTier_def (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    nonPopularTier N_c N_s α C_f =
      Finset.Icc (popularCount α C_f + mediocreCount N_s α C_f + 1) N_c := by
  rfl

/-- Membership characterization for `nonPopularTier`. -/
@[simp, grind =]
theorem mem_nonPopularTier_iff {N_c N_s : ℕ} {α : ℝ} {C_f l : ℕ} :
    l ∈ nonPopularTier N_c N_s α C_f ↔
      popularCount α C_f + mediocreCount N_s α C_f + 1 ≤ l ∧ l ≤ N_c := by
  rw [nonPopularTier_def, Finset.mem_Icc]

/-- Every popular-tier file index belongs to the library $\{1, \ldots, N_c\}$. -/
theorem popularTier_subset_Icc (N_c : ℕ) (α : ℝ) (C_f : ℕ) :
    popularTier N_c α C_f ⊆ Finset.Icc 1 N_c := by
  intro l hl
  rw [mem_popularTier_iff] at hl
  exact Finset.mem_Icc.mpr ⟨hl.1, hl.2.2⟩

/-- Every mediocre-tier file index belongs to the library $\{1, \ldots, N_c\}$. -/
theorem mediocreTier_subset_Icc (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    mediocreTier N_c N_s α C_f ⊆ Finset.Icc 1 N_c := by
  intro l hl
  rw [mem_mediocreTier_iff] at hl
  exact Finset.mem_Icc.mpr ⟨by omega, hl.2.2⟩

/-- Every non-popular-tier file index belongs to the library $\{1, \ldots, N_c\}$. -/
theorem nonPopularTier_subset_Icc (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    nonPopularTier N_c N_s α C_f ⊆ Finset.Icc 1 N_c := by
  intro l hl
  rw [mem_nonPopularTier_iff] at hl
  exact Finset.mem_Icc.mpr ⟨by omega, hl.2⟩

/-- `popularTier` and `mediocreTier` are disjoint for all parameter values. -/
theorem disjoint_popularTier_mediocreTier (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    Disjoint (popularTier N_c α C_f) (mediocreTier N_c N_s α C_f) := by
  rw [Finset.disjoint_left]
  intro l hp hm
  rw [mem_popularTier_iff] at hp
  rw [mem_mediocreTier_iff] at hm
  omega

/-- `popularTier` and `nonPopularTier` are disjoint for all parameter values. -/
theorem disjoint_popularTier_nonPopularTier (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    Disjoint (popularTier N_c α C_f) (nonPopularTier N_c N_s α C_f) := by
  rw [Finset.disjoint_left]
  intro l hp hn
  rw [mem_popularTier_iff] at hp
  rw [mem_nonPopularTier_iff] at hn
  omega

/-- `mediocreTier` and `nonPopularTier` are disjoint for all parameter values. -/
theorem disjoint_mediocreTier_nonPopularTier (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    Disjoint (mediocreTier N_c N_s α C_f) (nonPopularTier N_c N_s α C_f) := by
  rw [Finset.disjoint_left]
  intro l hm hn
  rw [mem_mediocreTier_iff] at hm
  rw [mem_nonPopularTier_iff] at hn
  omega

/-- The union of the popular and mediocre tiers is the contiguous cached prefix
$\{1, \ldots, \min(N_p + N_a, N_c)\}$. -/
theorem popularTier_union_mediocreTier_eq_Icc (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    popularTier N_c α C_f ∪ mediocreTier N_c N_s α C_f =
      Finset.Icc 1 (min (popularCount α C_f + mediocreCount N_s α C_f) N_c) := by
  ext l
  simp only [Finset.mem_union, mem_popularTier_iff, mem_mediocreTier_iff, Finset.mem_Icc,
    le_min_iff]
  omega

/-- The popular, mediocre, and non-popular tiers partition the entire multimedia library
$\{1, \ldots, N_c\}$. -/
theorem popularTier_union_mediocreTier_union_nonPopularTier (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    popularTier N_c α C_f ∪ mediocreTier N_c N_s α C_f ∪ nonPopularTier N_c N_s α C_f =
      Finset.Icc 1 N_c := by
  ext l
  simp only [Finset.mem_union, mem_popularTier_iff, mem_mediocreTier_iff, mem_nonPopularTier_iff,
    Finset.mem_Icc]
  omega

/-- When $N_p \le N_c$, the cardinality of `popularTier` is exactly `popularCount α C_f`. -/
theorem card_popularTier {N_c C_f : ℕ} {α : ℝ} (hN : popularCount α C_f ≤ N_c) :
    (popularTier N_c α C_f).card = popularCount α C_f := by
  rw [popularTier_def, min_eq_left hN, Nat.card_Icc]
  omega

/-- When $N_p + N_a \le N_c$, the cardinality of `mediocreTier` is exactly
`mediocreCount N_s α C_f`. -/
theorem card_mediocreTier {N_c N_s C_f : ℕ} {α : ℝ}
    (hN : popularCount α C_f + mediocreCount N_s α C_f ≤ N_c) :
    (mediocreTier N_c N_s α C_f).card = mediocreCount N_s α C_f := by
  rw [mediocreTier_def, min_eq_left hN, Nat.card_Icc]
  omega

/-- The cardinality of `nonPopularTier` is $N_c - (N_p + N_a)$. -/
theorem card_nonPopularTier (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    (nonPopularTier N_c N_s α C_f).card =
      N_c - (popularCount α C_f + mediocreCount N_s α C_f) := by
  rw [nonPopularTier_def, Nat.card_Icc]
  omega

/-- When $N_p + N_a \le N_c$ and $\alpha \le 1$, the popular tier has size at most $C_f$ and the
mediocre tier has size $N_s (C_f - |T_{\mathrm{pop}}|)$. -/
theorem card_tiers_of_le {N_c N_s C_f : ℕ} {α : ℝ} (hα : α ≤ 1)
    (hN : popularCount α C_f + mediocreCount N_s α C_f ≤ N_c) :
    (popularTier N_c α C_f).card = popularCount α C_f ∧
      (popularTier N_c α C_f).card ≤ C_f ∧
      (mediocreTier N_c N_s α C_f).card = mediocreCount N_s α C_f ∧
      (nonPopularTier N_c N_s α C_f).card =
        N_c - (popularCount α C_f + mediocreCount N_s α C_f) := by
  have hpN : popularCount α C_f ≤ N_c := le_trans (Nat.le_add_right _ _) hN
  refine ⟨card_popularTier hpN, ?_, card_mediocreTier hN, card_nonPopularTier N_c N_s α C_f⟩
  rw [card_popularTier hpN]
  exact popularCount_le_cacheSize hα C_f

/-- Over any nonempty library $N_c > 0$, the Zipf probabilities across the popular, mediocre, and
non-popular tiers sum to $1$. -/
theorem sum_zipfPopularity_tiers_eq_one {N_c : ℕ} (hN : 0 < N_c)
    (N_s : ℕ) (α : ℝ) (C_f : ℕ) (γ : ℝ) :
    (∑ l ∈ popularTier N_c α C_f, zipfPopularity N_c γ l) +
        (∑ l ∈ mediocreTier N_c N_s α C_f, zipfPopularity N_c γ l) +
        (∑ l ∈ nonPopularTier N_c N_s α C_f, zipfPopularity N_c γ l) = 1 := by
  have hdisj₁ : Disjoint (popularTier N_c α C_f) (mediocreTier N_c N_s α C_f) :=
    disjoint_popularTier_mediocreTier N_c N_s α C_f
  have hdisj₂ :
      Disjoint (popularTier N_c α C_f ∪ mediocreTier N_c N_s α C_f)
        (nonPopularTier N_c N_s α C_f) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_popularTier_nonPopularTier N_c N_s α C_f,
        disjoint_mediocreTier_nonPopularTier N_c N_s α C_f⟩
  rw [← Finset.sum_union hdisj₁, ← Finset.sum_union hdisj₂,
    popularTier_union_mediocreTier_union_nonPopularTier]
  exact sum_zipfPopularity_eq_one hN γ

/-- Unshifted mediocre index interval $\{\lfloor \alpha C_f \rfloor + 1, \ldots, N_a\}$ using the
count $N_a$ rather than $N_p + N_a$ as the upper endpoint. -/
def literalMediocreRange (N_s : ℕ) (α : ℝ) (C_f : ℕ) : Finset ℕ :=
  Finset.Icc (popularCount α C_f + 1) (mediocreCount N_s α C_f)

/-- Definitional expansion of `literalMediocreRange`. -/
theorem literalMediocreRange_def (N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    literalMediocreRange N_s α C_f =
      Finset.Icc (popularCount α C_f + 1) (mediocreCount N_s α C_f) := by
  rfl

/-- Membership characterization for `literalMediocreRange`. -/
@[simp, grind =]
theorem mem_literalMediocreRange_iff {N_s : ℕ} {α : ℝ} {C_f l : ℕ} :
    l ∈ literalMediocreRange N_s α C_f ↔
      popularCount α C_f + 1 ≤ l ∧ l ≤ mediocreCount N_s α C_f := by
  rw [literalMediocreRange_def, Finset.mem_Icc]

/-- The unshifted interval `literalMediocreRange` collapses to the empty set whenever
$N_a \le N_p$. -/
theorem literalMediocreRange_eq_empty_iff (N_s : ℕ) (α : ℝ) (C_f : ℕ) :
    literalMediocreRange N_s α C_f = ∅ ↔ mediocreCount N_s α C_f ≤ popularCount α C_f := by
  rw [literalMediocreRange_def, Finset.Icc_eq_empty_iff]
  omega

/-- Concrete discrepancy witness on valid CCUF parameters ($N_s = 7$, $C_f = 10$,
$\alpha = 9 / 10 \in (0, 1)$): `mediocreCount` equals $7 > 0$ (and `mediocreTier` over a library
of size $N_c = 40724$ has cardinality $7$), yet the unshifted interval `literalMediocreRange` is
empty. -/
theorem literalMediocreRange_discrepancy_example :
    0 < (9 / 10 : ℝ) ∧ (9 / 10 : ℝ) < 1 ∧
      popularCount (9 / 10 : ℝ) 10 = 9 ∧
      mediocreCount 7 (9 / 10 : ℝ) 10 = 7 ∧
      0 < mediocreCount 7 (9 / 10 : ℝ) 10 ∧
      literalMediocreRange 7 (9 / 10 : ℝ) 10 = ∅ ∧
      (mediocreTier 40724 7 (9 / 10 : ℝ) 10).card = 7 := by
  have hprod : (9 / 10 : ℝ) * (10 : ℕ) = (9 : ℕ) := by norm_num
  have hp : popularCount (9 / 10 : ℝ) 10 = 9 := by
    rw [popularCount_def, hprod, Nat.floor_natCast]
  have hm : mediocreCount 7 (9 / 10 : ℝ) 10 = 7 := by
    rw [mediocreCount_def, hp]
  have hempty : literalMediocreRange 7 (9 / 10 : ℝ) 10 = ∅ := by
    rw [literalMediocreRange_eq_empty_iff, hp, hm]
    omega
  have htier : (mediocreTier 40724 7 (9 / 10 : ℝ) 10).card = 7 := by
    rw [card_mediocreTier (by rw [hp, hm]; omega), hm]
  refine ⟨by norm_num, by norm_num, hp, hm, ?_, hempty, htier⟩
  rw [hm]
  omega

/-! ### Femtocell Wireless Channel, Path Loss, SINR, and RSSI Coverage -/

private lemma logb_ten_strictMonoOn : StrictMonoOn (Real.logb 10) (Set.Ioi 0) :=
  Real.strictMonoOn_logb (by norm_num : (1 : ℝ) < 10)

private lemma logb_ten_lt_logb_ten {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.logb 10 x < Real.logb 10 y :=
  logb_ten_strictMonoOn hx (hx.trans hxy) hxy

/-- Free-space reference path loss $\mathcal{L}_0 = 20 \log_{10}(4 \pi f_c d_0 / c)$ in decibels at
reference distance $d_0$, carrier frequency $f_c$, and propagation speed $c$. -/
def refPathLossDb (f_c d_0 c : ℝ) : ℝ :=
  20 * Real.logb 10 (4 * Real.pi * f_c * d_0 / c)

/-- Definitional expansion of `refPathLossDb`. -/
theorem refPathLossDb_def (f_c d_0 c : ℝ) :
    refPathLossDb f_c d_0 c = 20 * Real.logb 10 (4 * Real.pi * f_c * d_0 / c) := by
  rfl

/-- Evaluation of `refPathLossDb`. -/
@[simp, grind =]
theorem refPathLossDb_apply (f_c d_0 c : ℝ) :
    refPathLossDb f_c d_0 c = 20 * Real.logb 10 (4 * Real.pi * f_c * d_0 / c) := by
  rfl

/-- For positive reference distance $d_0 > 0$ and propagation speed $c > 0$, `refPathLossDb` is
strictly increasing in the positive carrier frequency $f_c$. -/
theorem refPathLossDb_strictMono_freq {f₁ f₂ d_0 c : ℝ}
    (hf₁ : 0 < f₁) (hf : f₁ < f₂) (hd : 0 < d_0) (hc : 0 < c) :
    refPathLossDb f₁ d_0 c < refPathLossDb f₂ d_0 c := by
  simp only [refPathLossDb_apply]
  have hpi : 0 < 4 * Real.pi := by positivity
  have hx : 0 < 4 * Real.pi * f₁ * d_0 / c := by positivity
  have hlt : 4 * Real.pi * f₁ * d_0 / c < 4 * Real.pi * f₂ * d_0 / c := by
    apply div_lt_div_of_pos_right _ hc
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hf hpi) hd
  linarith [logb_ten_lt_logb_ten hx hlt]

/-- Log-distance path loss $\mathcal{L}_0 + 10 \eta \log_{10}(d) + \chi_\sigma$ (in decibels)
between a femtocell access point and a ground user at distance $d$ with path-loss exponent $\eta$
and shadowing term $\chi_\sigma$. -/
def fapPathLossDb (L_0 η d χ_σ : ℝ) : ℝ :=
  L_0 + 10 * η * Real.logb 10 d + χ_σ

/-- Definitional expansion of `fapPathLossDb`. -/
theorem fapPathLossDb_def (L_0 η d χ_σ : ℝ) :
    fapPathLossDb L_0 η d χ_σ = L_0 + 10 * η * Real.logb 10 d + χ_σ := by
  rfl

/-- Evaluation of `fapPathLossDb`. -/
@[simp, grind =]
theorem fapPathLossDb_apply (L_0 η d χ_σ : ℝ) :
    fapPathLossDb L_0 η d χ_σ = L_0 + 10 * η * Real.logb 10 d + χ_σ := by
  rfl

/-- At unit distance $d = 1$, the log-distance term vanishes and `fapPathLossDb` reduces to
$\mathcal{L}_0 + \chi_\sigma$. -/
theorem fapPathLossDb_one_dist (L_0 η χ_σ : ℝ) :
    fapPathLossDb L_0 η 1 χ_σ = L_0 + χ_σ := by
  simp

/-- For positive path-loss exponent $\eta > 0$, `fapPathLossDb` is strictly increasing with
positive link distance $d$. -/
theorem fapPathLossDb_strictMono_dist {L_0 η d₁ d₂ χ_σ : ℝ}
    (hη : 0 < η) (hd₁ : 0 < d₁) (hd : d₁ < d₂) :
    fapPathLossDb L_0 η d₁ χ_σ < fapPathLossDb L_0 η d₂ χ_σ := by
  simp only [fapPathLossDb_apply]
  have h10η : 0 < 10 * η := by positivity
  have hlog : Real.logb 10 d₁ < Real.logb 10 d₂ := logb_ten_lt_logb_ten hd₁ hd
  linarith [mul_lt_mul_of_pos_left hlog h10η]

/-- On the planar network domain `EuclideanSpace ℝ (Fin 2)`, `fapPathLossDb` is strictly
increasing in the Euclidean distance `dist p_f p_g` from the femtocell access point $p_f$ whenever
$\eta > 0$ and the closer user is not co-located with $p_f$. -/
theorem fapPathLossDb_lt_of_dist_lt {p_f p₁ p₂ : EuclideanSpace ℝ (Fin 2)} {L_0 η χ_σ : ℝ}
    (hη : 0 < η) (hp₁ : p₁ ≠ p_f) (hd : dist p_f p₁ < dist p_f p₂) :
    fapPathLossDb L_0 η (dist p_f p₁) χ_σ < fapPathLossDb L_0 η (dist p_f p₂) χ_σ :=
  fapPathLossDb_strictMono_dist hη (dist_pos.mpr hp₁.symm) hd

/-- Composite fading-and-path-loss channel power gain $|\tilde{\mathcal{H}}_{i,j}|^2 =
|h_{i,j}|^2 / \mathcal{L}_{i,j}$ for complex small-scale fading coefficient $h$ and path loss
$L$. -/
def fapChannelGainSq (h : ℂ) (L : ℝ) : ℝ :=
  Complex.normSq h / L

/-- Definitional expansion of `fapChannelGainSq`. -/
theorem fapChannelGainSq_def (h : ℂ) (L : ℝ) :
    fapChannelGainSq h L = Complex.normSq h / L := by
  rfl

/-- Evaluation of `fapChannelGainSq`. -/
@[simp, grind =]
theorem fapChannelGainSq_apply (h : ℂ) (L : ℝ) :
    fapChannelGainSq h L = Complex.normSq h / L := by
  rfl

/-- For nonnegative path loss $L \ge 0$, `fapChannelGainSq h L` coincides with the squared complex
modulus of $\tilde{\mathcal{H}} = h / \sqrt{L}$. -/
theorem normSq_div_sqrt_eq_fapChannelGainSq (h : ℂ) {L : ℝ} (hL : 0 ≤ L) :
    Complex.normSq (h / (Real.sqrt L : ℂ)) = fapChannelGainSq h L := by
  rw [map_div₀, Complex.normSq_ofReal, Real.mul_self_sqrt hL, fapChannelGainSq_def]

/-- `fapChannelGainSq` is nonnegative whenever $L \ge 0$. -/
theorem fapChannelGainSq_nonneg (h : ℂ) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ fapChannelGainSq h L := by
  rw [fapChannelGainSq_def]
  exact div_nonneg (Complex.normSq_nonneg h) hL

/-- `fapChannelGainSq` is strictly positive when the fading coefficient is nonzero and $L > 0$. -/
theorem fapChannelGainSq_pos {h : ℂ} {L : ℝ} (hh : h ≠ 0) (hL : 0 < L) :
    0 < fapChannelGainSq h L := by
  rw [fapChannelGainSq_def]
  exact div_pos (Complex.normSq_pos.mpr hh) hL

/-- Signal-to-interference-plus-noise ratio
$\mathcal{S}_{i,j} = P_i |\tilde{\mathcal{H}}_{i,j}|^2 / (I + N_0)$ on the link from femtocell
access point $f_i$ to ground user $GU_j$. -/
def fapSinr (P_i : ℝ) (h : ℂ) (L I N_0 : ℝ) : ℝ :=
  P_i * fapChannelGainSq h L / (I + N_0)

/-- Definitional expansion of `fapSinr`. -/
theorem fapSinr_def (P_i : ℝ) (h : ℂ) (L I N_0 : ℝ) :
    fapSinr P_i h L I N_0 = P_i * fapChannelGainSq h L / (I + N_0) := by
  rfl

/-- Evaluation of `fapSinr` in terms of transmit power, complex fading gain, path loss,
interference, and noise power. -/
@[simp, grind =]
theorem fapSinr_apply (P_i : ℝ) (h : ℂ) (L I N_0 : ℝ) :
    fapSinr P_i h L I N_0 = P_i * (Complex.normSq h / L) / (I + N_0) := by
  rfl

/-- `fapSinr` is nonnegative under nonnegative transmit power, path loss, interference, and noise
power. -/
theorem fapSinr_nonneg {P_i : ℝ} (h : ℂ) {L I N_0 : ℝ}
    (hP : 0 ≤ P_i) (hL : 0 ≤ L) (hI : 0 ≤ I) (hN : 0 ≤ N_0) :
    0 ≤ fapSinr P_i h L I N_0 := by
  rw [fapSinr_def]
  exact div_nonneg (mul_nonneg hP (fapChannelGainSq_nonneg h hL)) (add_nonneg hI hN)

/-- `fapSinr` is strictly positive when transmit power, path loss, and thermal noise are positive,
interference is nonnegative, and the fading coefficient is nonzero. -/
theorem fapSinr_pos {P_i : ℝ} {h : ℂ} {L I N_0 : ℝ}
    (hP : 0 < P_i) (hh : h ≠ 0) (hL : 0 < L) (hI : 0 ≤ I) (hN : 0 < N_0) :
    0 < fapSinr P_i h L I N_0 := by
  rw [fapSinr_def]
  exact div_pos (mul_pos hP (fapChannelGainSq_pos hh hL)) (by linarith)

/-- `fapSinr` is monotone in the femtocell transmit power $P_i$. -/
theorem fapSinr_mono_power {P₁ P₂ : ℝ} {h : ℂ} {L I N_0 : ℝ}
    (hP : P₁ ≤ P₂) (hL : 0 ≤ L) (hI : 0 ≤ I) (hN : 0 ≤ N_0) :
    fapSinr P₁ h L I N_0 ≤ fapSinr P₂ h L I N_0 := by
  rw [fapSinr_def, fapSinr_def]
  apply div_le_div_of_nonneg_right _ (add_nonneg hI hN)
  exact mul_le_mul_of_nonneg_right hP (fapChannelGainSq_nonneg h hL)

/-- `fapSinr` is antitone with respect to positive path loss $L$. -/
theorem fapSinr_antitone_pathLoss {P_i : ℝ} {h : ℂ} {L₁ L₂ I N_0 : ℝ}
    (hP : 0 ≤ P_i) (hL₁ : 0 < L₁) (hL : L₁ ≤ L₂) (hI : 0 ≤ I) (hN : 0 ≤ N_0) :
    fapSinr P_i h L₂ I N_0 ≤ fapSinr P_i h L₁ I N_0 := by
  simp only [fapSinr_apply]
  apply div_le_div_of_nonneg_right _ (add_nonneg hI hN)
  apply mul_le_mul_of_nonneg_left _ hP
  exact div_le_div_of_nonneg_left (Complex.normSq_nonneg h) hL₁ hL

/-- `fapSinr` is antitone with respect to co-channel interference $I$ when noise power is positive
and interference is nonnegative. -/
theorem fapSinr_antitone_interference {P_i : ℝ} {h : ℂ} {L I₁ I₂ N_0 : ℝ}
    (hP : 0 ≤ P_i) (hL : 0 ≤ L) (hI₁ : 0 ≤ I₁) (hI : I₁ ≤ I₂) (hN : 0 < N_0) :
    fapSinr P_i h L I₂ N_0 ≤ fapSinr P_i h L I₁ N_0 := by
  rw [fapSinr_def, fapSinr_def]
  exact div_le_div_of_nonneg_left
    (mul_nonneg hP (fapChannelGainSq_nonneg h hL)) (by linarith) (by linarith)

/-- Received signal strength indicator $\mathrm{RSSI}(d_0) + 10 \eta \log_{10}(d / d_0) + X_\sigma$
in decibels at distance $d$ relative to reference distance $d_0$ and multipath fading realization
$X_\sigma$. -/
def rssiDb (rssi_d0 η d d_0 X_σ : ℝ) : ℝ :=
  rssi_d0 + 10 * η * Real.logb 10 (d / d_0) + X_σ

/-- Definitional expansion of `rssiDb`. -/
theorem rssiDb_def (rssi_d0 η d d_0 X_σ : ℝ) :
    rssiDb rssi_d0 η d d_0 X_σ = rssi_d0 + 10 * η * Real.logb 10 (d / d_0) + X_σ := by
  rfl

/-- Evaluation of `rssiDb`. -/
@[simp, grind =]
theorem rssiDb_apply (rssi_d0 η d d_0 X_σ : ℝ) :
    rssiDb rssi_d0 η d d_0 X_σ = rssi_d0 + 10 * η * Real.logb 10 (d / d_0) + X_σ := by
  rfl

/-- At the nonzero reference distance $d = d_0$, `rssiDb` equals $\mathrm{RSSI}(d_0) + X_\sigma$. -/
theorem rssiDb_self_dist (rssi_d0 η : ℝ) {d_0 : ℝ} (hd₀ : d_0 ≠ 0) (X_σ : ℝ) :
    rssiDb rssi_d0 η d_0 d_0 X_σ = rssi_d0 + X_σ := by
  simp [div_self hd₀]

/-- `rssiDb` is monotone in the multipath/shadowing offset $X_\sigma$. -/
theorem rssiDb_mono_fading (rssi_d0 η d d_0 : ℝ) {X₁ X₂ : ℝ} (hX : X₁ ≤ X₂) :
    rssiDb rssi_d0 η d d_0 X₁ ≤ rssiDb rssi_d0 η d d_0 X₂ := by
  simp only [rssiDb_apply]
  linarith

/-- Coverage predicate stating that planar location $p \in \mathbb{R}^2$ lies inside the
received-signal-strength transmission area of a femtocell access point at $p_f \in \mathbb{R}^2$
above threshold `rssi_th`. -/
def InFapCoverage (p p_f : EuclideanSpace ℝ (Fin 2))
    (rssi_d0 η d_0 X_σ rssi_th : ℝ) : Prop :=
  rssi_th < rssiDb rssi_d0 η (dist p p_f) d_0 X_σ

/-- Definitional expansion of `InFapCoverage`. -/
theorem inFapCoverage_def (p p_f : EuclideanSpace ℝ (Fin 2))
    (rssi_d0 η d_0 X_σ rssi_th : ℝ) :
    InFapCoverage p p_f rssi_d0 η d_0 X_σ rssi_th ↔
      rssi_th < rssiDb rssi_d0 η (dist p p_f) d_0 X_σ := by
  rfl

/-- Threshold characterization of `InFapCoverage`. -/
@[simp, grind =]
theorem inFapCoverage_iff (p p_f : EuclideanSpace ℝ (Fin 2))
    (rssi_d0 η d_0 X_σ rssi_th : ℝ) :
    InFapCoverage p p_f rssi_d0 η d_0 X_σ rssi_th ↔
      rssi_th < rssi_d0 + 10 * η * Real.logb 10 (dist p p_f / d_0) + X_σ := by
  rfl

/-- `InFapCoverage` is symmetric in the Euclidean distance between $p$ and $p_f$. -/
theorem inFapCoverage_comm (p p_f : EuclideanSpace ℝ (Fin 2))
    (rssi_d0 η d_0 X_σ rssi_th : ℝ) :
    InFapCoverage p p_f rssi_d0 η d_0 X_σ rssi_th ↔
      InFapCoverage p_f p rssi_d0 η d_0 X_σ rssi_th := by
  simp only [inFapCoverage_iff, dist_comm]

/-- Lowering the reception threshold `rssi_th` preserves `InFapCoverage`. -/
theorem InFapCoverage.mono_threshold {p p_f : EuclideanSpace ℝ (Fin 2)}
    {rssi_d0 η d_0 X_σ rssi_th₁ rssi_th₂ : ℝ} (hth : rssi_th₂ ≤ rssi_th₁)
    (hcov : InFapCoverage p p_f rssi_d0 η d_0 X_σ rssi_th₁) :
    InFapCoverage p p_f rssi_d0 η d_0 X_σ rssi_th₂ :=
  hth.trans_lt hcov

/-- Increasing the fading/shadowing realization $X_\sigma$ preserves `InFapCoverage`. -/
theorem InFapCoverage.mono_fading {p p_f : EuclideanSpace ℝ (Fin 2)}
    {rssi_d0 η d_0 X₁ X₂ rssi_th : ℝ} (hX : X₁ ≤ X₂)
    (hcov : InFapCoverage p p_f rssi_d0 η d_0 X₁ rssi_th) :
    InFapCoverage p p_f rssi_d0 η d_0 X₂ rssi_th :=
  lt_of_lt_of_le hcov (rssiDb_mono_fading rssi_d0 η (dist p p_f) d_0 hX)

/-! ### Indoor / Outdoor CoMP and Velocity-Threshold Transmission Scheme -/

/-- Predicate classifying a ground user as a cell-core user of its serving femtocell access point
when its long-term averaged SINR strictly exceeds the threshold $\mathcal{S}_{\mathrm{th}}$. -/
def IsCellCore (sinrAvg sinrTh : ℝ) : Prop :=
  sinrTh < sinrAvg

/-- Definitional expansion of `IsCellCore`. -/
theorem isCellCore_def (sinrAvg sinrTh : ℝ) :
    IsCellCore sinrAvg sinrTh ↔ sinrTh < sinrAvg := by
  rfl

/-- Evaluation of `IsCellCore`. -/
@[simp, grind =]
theorem isCellCore_iff (sinrAvg sinrTh : ℝ) :
    IsCellCore sinrAvg sinrTh ↔ sinrTh < sinrAvg := by
  rfl

/-- Predicate classifying a ground user as a cell-edge user of its serving femtocell access point
when its long-term averaged SINR is at most the threshold $\mathcal{S}_{\mathrm{th}}$. -/
def IsCellEdge (sinrAvg sinrTh : ℝ) : Prop :=
  sinrAvg ≤ sinrTh

/-- Definitional expansion of `IsCellEdge`. -/
theorem isCellEdge_def (sinrAvg sinrTh : ℝ) :
    IsCellEdge sinrAvg sinrTh ↔ sinrAvg ≤ sinrTh := by
  rfl

/-- Evaluation of `IsCellEdge`. -/
@[simp, grind =]
theorem isCellEdge_iff (sinrAvg sinrTh : ℝ) :
    IsCellEdge sinrAvg sinrTh ↔ sinrAvg ≤ sinrTh := by
  rfl

/-- Cell-core and cell-edge classifications are exact logical complements. -/
theorem isCellCore_iff_not_isCellEdge (sinrAvg sinrTh : ℝ) :
    IsCellCore sinrAvg sinrTh ↔ ¬ IsCellEdge sinrAvg sinrTh := by
  simp only [isCellCore_iff, isCellEdge_iff, not_le]

/-- Cell-edge classification holds if and only if the user is not in the cell core. -/
theorem isCellEdge_iff_not_isCellCore (sinrAvg sinrTh : ℝ) :
    IsCellEdge sinrAvg sinrTh ↔ ¬ IsCellCore sinrAvg sinrTh := by
  simp only [isCellCore_iff, isCellEdge_iff, not_lt]

/-- Every user link is either cell-core or cell-edge. -/
theorem isCellCore_or_isCellEdge (sinrAvg sinrTh : ℝ) :
    IsCellCore sinrAvg sinrTh ∨ IsCellEdge sinrAvg sinrTh := by
  simp only [isCellCore_iff, isCellEdge_iff]
  exact lt_or_ge sinrTh sinrAvg

/-- Predicate classifying an outdoor ground user as a Low-Speed User (LSU) when its speed $v$ is
strictly below the threshold $v_{\mathrm{th}}$. -/
def IsLowSpeedUser (v v_th : ℝ) : Prop :=
  v < v_th

/-- Definitional expansion of `IsLowSpeedUser`. -/
theorem isLowSpeedUser_def (v v_th : ℝ) :
    IsLowSpeedUser v v_th ↔ v < v_th := by
  rfl

/-- Evaluation of `IsLowSpeedUser`. -/
@[simp, grind =]
theorem isLowSpeedUser_iff (v v_th : ℝ) :
    IsLowSpeedUser v v_th ↔ v < v_th := by
  rfl

/-- Predicate classifying an outdoor ground user as a High-Speed User (HSU) when its speed $v$ is
at least the threshold $v_{\mathrm{th}}$. -/
def IsHighSpeedUser (v v_th : ℝ) : Prop :=
  v_th ≤ v

/-- Definitional expansion of `IsHighSpeedUser`. -/
theorem isHighSpeedUser_def (v v_th : ℝ) :
    IsHighSpeedUser v v_th ↔ v_th ≤ v := by
  rfl

/-- Evaluation of `IsHighSpeedUser`. -/
@[simp, grind =]
theorem isHighSpeedUser_iff (v v_th : ℝ) :
    IsHighSpeedUser v v_th ↔ v_th ≤ v := by
  rfl

/-- Low-Speed User and High-Speed User classifications are exact logical complements. -/
theorem isLowSpeedUser_iff_not_isHighSpeedUser (v v_th : ℝ) :
    IsLowSpeedUser v v_th ↔ ¬ IsHighSpeedUser v v_th := by
  simp only [isLowSpeedUser_iff, isHighSpeedUser_iff, not_le]

/-- High-Speed User classification holds if and only if the user is not a Low-Speed User. -/
theorem isHighSpeedUser_iff_not_isLowSpeedUser (v v_th : ℝ) :
    IsHighSpeedUser v v_th ↔ ¬ IsLowSpeedUser v v_th := by
  simp only [isLowSpeedUser_iff, isHighSpeedUser_iff, not_lt]

/-- Every outdoor ground user is either a Low-Speed User or a High-Speed User. -/
theorem isLowSpeedUser_or_isHighSpeedUser (v v_th : ℝ) :
    IsLowSpeedUser v v_th ∨ IsHighSpeedUser v v_th := by
  simp only [isLowSpeedUser_iff, isHighSpeedUser_iff]
  exact lt_or_ge v v_th

/-- Content delivery mode selected by the cluster-centric UAV-aided cellular transmission
scheme. -/
inductive TransmissionMode where
  /-- Single Transmission (ST) served by a single femtocell access point. -/
  | singleTransmission
  /-- Joint Transmission (JT) served collaboratively by neighboring femtocell access points in an
  inter-cluster. -/
  | jointTransmission
  /-- Parallel Transmission (PT) in which femtocell access points in an inter-cluster transmit
  distinct encoded segments to a stationary user. -/
  | parallelTransmission
  /-- Air-to-ground delivery by the Unmanned Aerial Vehicle covering an outdoor intra-cluster. -/
  | uavTransmission
  /-- Delivery via the main server when a requested content is cached neither as popular nor as
  mediocre in the inter-cluster. -/
  | uncachedServer
  deriving DecidableEq, Repr

/-- Indoor femtocell inter-cluster transmission mode selector:
* popular content for a cell-core user uses `singleTransmission`;
* popular content for a cell-edge user uses `jointTransmission`;
* mediocre content for a mobile user (`isStationary = false`) uses `singleTransmission`;
* mediocre content for a stationary user (`isStationary = true`) uses `parallelTransmission`;
* all remaining requests fall back to `uncachedServer`. -/
def indoorTransmissionMode (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) (sinrAvg sinrTh : ℝ)
    (isStationary : Bool) (l : ℕ) : TransmissionMode :=
  if l ∈ popularTier N_c α C_f then
    if sinrTh < sinrAvg then .singleTransmission else .jointTransmission
  else if l ∈ mediocreTier N_c N_s α C_f then
    if isStationary then .parallelTransmission else .singleTransmission
  else
    .uncachedServer

/-- Definitional expansion of `indoorTransmissionMode`. -/
theorem indoorTransmissionMode_def (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) (sinrAvg sinrTh : ℝ)
    (isStationary : Bool) (l : ℕ) :
    indoorTransmissionMode N_c N_s α C_f sinrAvg sinrTh isStationary l =
      if l ∈ popularTier N_c α C_f then
        if sinrTh < sinrAvg then .singleTransmission else .jointTransmission
      else if l ∈ mediocreTier N_c N_s α C_f then
        if isStationary then .parallelTransmission else .singleTransmission
      else
        .uncachedServer := by
  rfl

/-- A popular content requested by a cell-core indoor user is served via Single Transmission,
whether mobile or stationary. -/
@[simp, grind =]
theorem indoorTransmissionMode_popular_core {N_c N_s : ℕ} {α : ℝ} {C_f : ℕ}
    {sinrAvg sinrTh : ℝ} (isStationary : Bool) {l : ℕ}
    (hl : l ∈ popularTier N_c α C_f) (hc : sinrTh < sinrAvg) :
    indoorTransmissionMode N_c N_s α C_f sinrAvg sinrTh isStationary l =
      .singleTransmission := by
  rw [indoorTransmissionMode_def, ite_eq_left hl, ite_eq_left hc]

/-- A popular content requested by a cell-edge indoor user is served via Joint Transmission,
whether mobile or stationary. -/
@[simp, grind =]
theorem indoorTransmissionMode_popular_edge {N_c N_s : ℕ} {α : ℝ} {C_f : ℕ}
    {sinrAvg sinrTh : ℝ} (isStationary : Bool) {l : ℕ}
    (hl : l ∈ popularTier N_c α C_f) (he : sinrAvg ≤ sinrTh) :
    indoorTransmissionMode N_c N_s α C_f sinrAvg sinrTh isStationary l =
      .jointTransmission := by
  rw [indoorTransmissionMode_def, ite_eq_left hl, ite_eq_right (not_lt.mpr he)]

/-- A mediocre content requested by a mobile indoor user (`isStationary = false`) is served via
Single Transmission regardless of cell-core or cell-edge link quality. -/
@[simp, grind =]
theorem indoorTransmissionMode_mediocre_mobile {N_c N_s : ℕ} {α : ℝ} {C_f : ℕ}
    (sinrAvg sinrTh : ℝ) {l : ℕ} (hl : l ∈ mediocreTier N_c N_s α C_f) :
    indoorTransmissionMode N_c N_s α C_f sinrAvg sinrTh false l = .singleTransmission := by
  have hnotPop : l ∉ popularTier N_c α C_f :=
    Finset.disjoint_right.mp (disjoint_popularTier_mediocreTier N_c N_s α C_f) hl
  rw [indoorTransmissionMode_def, ite_eq_right hnotPop, ite_eq_left hl]
  rfl

/-- A mediocre content requested by a stationary indoor user (`isStationary = true`) is served via
Parallel Transmission across the inter-cluster. -/
@[simp, grind =]
theorem indoorTransmissionMode_mediocre_stationary {N_c N_s : ℕ} {α : ℝ} {C_f : ℕ}
    (sinrAvg sinrTh : ℝ) {l : ℕ} (hl : l ∈ mediocreTier N_c N_s α C_f) :
    indoorTransmissionMode N_c N_s α C_f sinrAvg sinrTh true l = .parallelTransmission := by
  have hnotPop : l ∉ popularTier N_c α C_f :=
    Finset.disjoint_right.mp (disjoint_popularTier_mediocreTier N_c N_s α C_f) hl
  rw [indoorTransmissionMode_def, ite_eq_right hnotPop, ite_eq_left hl]
  rfl

/-- Any non-popular content request in the indoor environment is routed to `uncachedServer`. -/
@[simp, grind =]
theorem indoorTransmissionMode_nonPopular {N_c N_s : ℕ} {α : ℝ} {C_f : ℕ}
    (sinrAvg sinrTh : ℝ) (isStationary : Bool) {l : ℕ}
    (hl : l ∈ nonPopularTier N_c N_s α C_f) :
    indoorTransmissionMode N_c N_s α C_f sinrAvg sinrTh isStationary l = .uncachedServer := by
  have hnotPop : l ∉ popularTier N_c α C_f :=
    Finset.disjoint_right.mp (disjoint_popularTier_nonPopularTier N_c N_s α C_f) hl
  have hnotMed : l ∉ mediocreTier N_c N_s α C_f :=
    Finset.disjoint_right.mp (disjoint_mediocreTier_nonPopularTier N_c N_s α C_f) hl
  rw [indoorTransmissionMode_def, ite_eq_right hnotPop, ite_eq_right hnotMed]

/-- Indoor requests are supported exclusively by femtocell access points (and main-server cache-miss
fallback), never by a UAV. -/
theorem indoorTransmissionMode_ne_uavTransmission (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ)
    (sinrAvg sinrTh : ℝ) (isStationary : Bool) (l : ℕ) :
    indoorTransmissionMode N_c N_s α C_f sinrAvg sinrTh isStationary l ≠ .uavTransmission := by
  rw [indoorTransmissionMode_def]
  split_ifs <;> decide

/-- Exact characterization of Joint Transmission in the indoor selector: JT is chosen if and only
if the requested content is popular and the user is a cell-edge user. -/
theorem indoorTransmissionMode_eq_jointTransmission_iff (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ)
    (sinrAvg sinrTh : ℝ) (isStationary : Bool) (l : ℕ) :
    indoorTransmissionMode N_c N_s α C_f sinrAvg sinrTh isStationary l = .jointTransmission ↔
      l ∈ popularTier N_c α C_f ∧ IsCellEdge sinrAvg sinrTh := by
  rw [indoorTransmissionMode_def, isCellEdge_iff]
  by_cases hp : l ∈ popularTier N_c α C_f
  · rw [ite_eq_left hp]
    by_cases hc : sinrTh < sinrAvg
    · rw [ite_eq_left hc]
      exact ⟨fun h ↦ TransmissionMode.noConfusion h, fun h ↦ absurd h.2 (not_le.mpr hc)⟩
    · rw [ite_eq_right hc]
      exact ⟨fun _ ↦ ⟨hp, not_lt.mp hc⟩, fun _ ↦ rfl⟩
  · rw [ite_eq_right hp]
    refine ⟨fun h ↦ ?_, fun h ↦ absurd h.1 hp⟩
    exfalso
    split_ifs at h

/-- For a mobile user requesting a cached content ($l \in T_{\mathrm{pop}} \cup T_{\mathrm{med}}$),
`indoorTransmissionMode` selects Joint Transmission when the user is cell-edge and requests popular
content, and Single Transmission in all other cached cases. -/
theorem indoorTransmissionMode_cached_mobile_eq {N_c N_s : ℕ} {α : ℝ} {C_f : ℕ}
    (sinrAvg sinrTh : ℝ) {l : ℕ}
    (hl : l ∈ popularTier N_c α C_f ∪ mediocreTier N_c N_s α C_f) :
    indoorTransmissionMode N_c N_s α C_f sinrAvg sinrTh false l =
      if sinrAvg ≤ sinrTh ∧ l ∈ popularTier N_c α C_f then
        TransmissionMode.jointTransmission
      else
        TransmissionMode.singleTransmission := by
  rcases Finset.mem_union.mp hl with hp | hm
  · by_cases he : sinrAvg ≤ sinrTh
    · rw [indoorTransmissionMode_popular_edge false hp he, ite_eq_left ⟨he, hp⟩]
    · rw [indoorTransmissionMode_popular_core false hp (not_le.mp he),
        ite_eq_right (fun h ↦ he h.1)]
  · have hnotPop : l ∉ popularTier N_c α C_f :=
      Finset.disjoint_right.mp (disjoint_popularTier_mediocreTier N_c N_s α C_f) hm
    rw [indoorTransmissionMode_mediocre_mobile sinrAvg sinrTh hm,
      ite_eq_right (fun h ↦ hnotPop h.2)]

/-- Unified CCUF transmission mode selector across indoor (`isIndoor = true`) and outdoor
(`isIndoor = false`) environments:
* indoor users follow `indoorTransmissionMode`;
* outdoor High-Speed Users ($v \ge v_{\mathrm{th}}$) are served by the intra-cluster UAV
  (`uavTransmission`);
* outdoor Low-Speed Users ($v < v_{\mathrm{th}}$) follow the exact indoor femtocell inter-cluster
  scheme `indoorTransmissionMode`. -/
def ccufTransmissionMode (isIndoor : Bool) (v v_th : ℝ) (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ)
    (sinrAvg sinrTh : ℝ) (isStationary : Bool) (l : ℕ) : TransmissionMode :=
  if isIndoor then
    indoorTransmissionMode N_c N_s α C_f sinrAvg sinrTh isStationary l
  else if v_th ≤ v then
    .uavTransmission
  else
    indoorTransmissionMode N_c N_s α C_f sinrAvg sinrTh isStationary l

/-- Definitional expansion of `ccufTransmissionMode`. -/
theorem ccufTransmissionMode_def (isIndoor : Bool) (v v_th : ℝ) (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ)
    (sinrAvg sinrTh : ℝ) (isStationary : Bool) (l : ℕ) :
    ccufTransmissionMode isIndoor v v_th N_c N_s α C_f sinrAvg sinrTh isStationary l =
      if isIndoor then
        indoorTransmissionMode N_c N_s α C_f sinrAvg sinrTh isStationary l
      else if v_th ≤ v then
        .uavTransmission
      else
        indoorTransmissionMode N_c N_s α C_f sinrAvg sinrTh isStationary l := by
  rfl

/-- For indoor users (`isIndoor = true`), `ccufTransmissionMode` coincides with
`indoorTransmissionMode` regardless of velocity. -/
@[simp, grind =]
theorem ccufTransmissionMode_indoor (v v_th : ℝ) (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ)
    (sinrAvg sinrTh : ℝ) (isStationary : Bool) (l : ℕ) :
    ccufTransmissionMode true v v_th N_c N_s α C_f sinrAvg sinrTh isStationary l =
      indoorTransmissionMode N_c N_s α C_f sinrAvg sinrTh isStationary l := by
  rfl

/-- Outdoor High-Speed Users ($v \ge v_{\mathrm{th}}$) are routed to `uavTransmission`. -/
@[simp, grind =]
theorem ccufTransmissionMode_outdoor_hsu {v v_th : ℝ} (hv : v_th ≤ v)
    (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) (sinrAvg sinrTh : ℝ) (isStationary : Bool) (l : ℕ) :
    ccufTransmissionMode false v v_th N_c N_s α C_f sinrAvg sinrTh isStationary l =
      .uavTransmission := by
  rw [ccufTransmissionMode_def]
  simp [hv]

/-- Outdoor Low-Speed Users ($v < v_{\mathrm{th}}$) are served by `indoorTransmissionMode`. -/
@[simp, grind =]
theorem ccufTransmissionMode_outdoor_lsu {v v_th : ℝ} (hv : v < v_th)
    (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) (sinrAvg sinrTh : ℝ) (isStationary : Bool) (l : ℕ) :
    ccufTransmissionMode false v v_th N_c N_s α C_f sinrAvg sinrTh isStationary l =
      indoorTransmissionMode N_c N_s α C_f sinrAvg sinrTh isStationary l := by
  rw [ccufTransmissionMode_def]
  simp [not_le.mpr hv]

/-- Outdoor Low-Speed Users ($v < v_{\mathrm{th}}$) experience the exact same transmission mode as
indoor users with identical content and link parameters. -/
theorem ccufTransmissionMode_outdoor_eq_indoor_of_lsu {v v_th : ℝ} (hv : v < v_th)
    (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) (sinrAvg sinrTh : ℝ) (isStationary : Bool) (l : ℕ) :
    ccufTransmissionMode false v v_th N_c N_s α C_f sinrAvg sinrTh isStationary l =
      ccufTransmissionMode true v v_th N_c N_s α C_f sinrAvg sinrTh isStationary l := by
  rw [ccufTransmissionMode_outdoor_lsu hv, ccufTransmissionMode_indoor]

/-- `ccufTransmissionMode` selects `uavTransmission` if and only if the user is outdoors and is a
High-Speed User ($v \ge v_{\mathrm{th}}$). -/
theorem ccufTransmissionMode_eq_uavTransmission_iff (isIndoor : Bool) (v v_th : ℝ)
    (N_c N_s : ℕ) (α : ℝ) (C_f : ℕ) (sinrAvg sinrTh : ℝ) (isStationary : Bool) (l : ℕ) :
    ccufTransmissionMode isIndoor v v_th N_c N_s α C_f sinrAvg sinrTh isStationary l =
        .uavTransmission ↔
      isIndoor = false ∧ IsHighSpeedUser v v_th := by
  cases isIndoor
  · by_cases hv : v_th ≤ v
    · rw [ccufTransmissionMode_outdoor_hsu hv]
      simp [isHighSpeedUser_iff, hv]
    · rw [ccufTransmissionMode_outdoor_lsu (not_le.mp hv)]
      exact ⟨fun h ↦ absurd h
          (indoorTransmissionMode_ne_uavTransmission N_c N_s α C_f sinrAvg sinrTh isStationary l),
        fun h ↦ absurd (isHighSpeedUser_iff v v_th |>.mp h.2) hv⟩
  · rw [ccufTransmissionMode_indoor]
    exact ⟨fun h ↦ absurd h
        (indoorTransmissionMode_ne_uavTransmission N_c N_s α C_f sinrAvg sinrTh isStationary l),
      fun h ↦ Bool.noConfusion h.1⟩

end Papers.arxiv_2101_11787
