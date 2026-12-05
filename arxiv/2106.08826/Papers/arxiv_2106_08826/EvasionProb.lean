module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Beasley, "A discrete optimisation
   approach for target path planning whilst evading sensors", arXiv:2106.08826 (June 2021, rev.
   September 2021), https://arxiv.org/abs/2106.08826. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Cdf

/-!
# Sensor Detection and Evasion Probabilities

Formalization of the probabilistic sensor detection and evasion core of J. E. Beasley,
*A discrete optimisation approach for target path planning whilst evading sensors*
(`arXiv:2106.08826`, `report.tex`), covering:

- Miss probability validity (`Papers.arxiv_2106_08826.IsValidMissProb`) and out-of-range sensor
  behavior (`Papers.arxiv_2106_08826.IsOutsideDetectRange`).
- Exact-subset detection probability (`Papers.arxiv_2106_08826.subsetDetectProb`) and vertex
  evasion probability (`Papers.arxiv_2106_08826.evasionProbAt`) for detection threshold `Ω`,
  together with explicit bridges to `TauCeti.Probability.poissonBinomialWeight`,
  `TauCeti.Probability.poissonBinomialMeasure`, and `ProbabilityTheory.cdf`
  (`Papers.arxiv_2106_08826.sensorDetectUnitProb`,
  `Papers.arxiv_2106_08826.subsetDetectProb_eq_poissonBinomialWeight`,
  `Papers.arxiv_2106_08826.evasionProbAt_eq_poissonBinomialMeasure_real_Iio`,
  `Papers.arxiv_2106_08826.evasionProbAt_succ_eq_poissonBinomialMeasure_real_Iic`,
  `Papers.arxiv_2106_08826.evasionProbAt_succ_eq_cdf_poissonBinomialMeasure`).
- Closed-form evaluations at thresholds `Ω = 0, 1, 2`, including Equation `(qdef)`
  (`Papers.arxiv_2106_08826.evasionProbAt_two`), and general threshold-step recursion
  (`Papers.arxiv_2106_08826.evasionProbAt_succ`).
- Total probability identity (`Papers.arxiv_2106_08826.sum_subsetDetectProb_eq_one`), `[0, 1]`
  probability bounds, positivity, and threshold saturation when fewer than `Ω` sensors can detect
  at a vertex (`Papers.arxiv_2106_08826.evasionProbAt_eq_one_of_card_lt`,
  `Papers.arxiv_2106_08826.evasionProbAt_eq_one_of_detect_card_lt`).
- Monotonicity of evasion probability in the detection threshold `Ω`
  (`Papers.arxiv_2106_08826.evasionProbAt_le_of_omega_le`) and in sensor miss probabilities `q`
  (`Papers.arxiv_2106_08826.evasionProbAt_le_of_missProb_le`), proving $Q_v^c(\Omega) \ge
  Q_v(\Omega)$ under sensor confusion $q_{sv}^c \ge q_{sv}$.
- Logarithmic linearisation of the path probability of evading detection (`PED`) and nonnegativity
  of the confusion log-ratio (`Papers.arxiv_2106_08826.log_ped_eq_sum_log`,
  `Papers.arxiv_2106_08826.log_evasionProbAt_div_nonneg`).
- Concrete 2-sensor witness values (`![1/2, 1/3]`), sensor-confusion witness, out-of-range
  saturation witness, and sharpness counterexamples without `[0, 1]` miss-probability bounds.

## Main declarations

- `Papers.arxiv_2106_08826.IsValidMissProb`,
  `Papers.arxiv_2106_08826.IsOutsideDetectRange`
- `Papers.arxiv_2106_08826.subsetDetectProb`,
  `Papers.arxiv_2106_08826.sum_subsetDetectProb_eq_one`
- `Papers.arxiv_2106_08826.evasionProbAt`,
  `Papers.arxiv_2106_08826.evasionProbAt_zero`,
  `Papers.arxiv_2106_08826.evasionProbAt_one`,
  `Papers.arxiv_2106_08826.evasionProbAt_two`,
  `Papers.arxiv_2106_08826.evasionProbAt_nonneg`,
  `Papers.arxiv_2106_08826.evasionProbAt_le_one`,
  `Papers.arxiv_2106_08826.evasionProbAt_eq_one_of_card_lt`,
  `Papers.arxiv_2106_08826.evasionProbAt_le_of_omega_le`,
  `Papers.arxiv_2106_08826.evasionProbAt_le_of_missProb_le`
- `Papers.arxiv_2106_08826.sensorDetectUnitProb`,
  `Papers.arxiv_2106_08826.subsetDetectProb_eq_poissonBinomialWeight`,
  `Papers.arxiv_2106_08826.evasionProbAt_eq_poissonBinomialMeasure_real_Iio`,
  `Papers.arxiv_2106_08826.evasionProbAt_succ_eq_poissonBinomialMeasure_real_Iic`,
  `Papers.arxiv_2106_08826.evasionProbAt_succ_eq_cdf_poissonBinomialMeasure`
- `Papers.arxiv_2106_08826.log_evasionProbAt_nonpos`,
  `Papers.arxiv_2106_08826.log_evasionProbAt_div_nonneg`,
  `Papers.arxiv_2106_08826.log_ped_eq_sum_log`
- `Papers.arxiv_2106_08826.twoSensorMissProb`,
  `Papers.arxiv_2106_08826.evasionProbAt_twoSensorMissProb_one`,
  `Papers.arxiv_2106_08826.evasionProbAt_twoSensorMissProb_two`

## Source correspondence

Corresponds to `report.tex` (`arXiv:2106.08826`):

- Section 4 (`\label{sec4}`, lines 1268–1324): miss probabilities $q_{sv}$, out-of-range condition
  $d_{sv} = 0 \implies q_{sv} = 1$, $Q_v(\Omega)$, Equation `(qdef)` (`\label{qdef}`, line 1286),
  and logarithmic linearisation of $PED$ (Equations `\label{prob1n1}`).
- Section 5 (`\label{sec5}`, lines 1452–1507): sensor confusion miss probabilities $q_{sv}^c \ge
  q_{sv}$ and induced evasion probability dominance $Q_v^c(\Omega) \ge Q_v(\Omega)$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_08826

section MissProbability

variable {σ V : Type*}

/-- Every sensor-vertex pair `(s, v)` has a valid miss probability `q s v ∈ [0, 1]`. -/
def IsValidMissProb (q : σ → V → ℝ) : Prop :=
  ∀ s v, 0 ≤ q s v ∧ q s v ≤ 1

lemma isValidMissProb_def (q : σ → V → ℝ) :
    IsValidMissProb q = (∀ s v, 0 ≤ q s v ∧ q s v ≤ 1) := rfl

@[simp, grind =]
lemma isValidMissProb_iff (q : σ → V → ℝ) :
    IsValidMissProb q ↔ ∀ s v, 0 ≤ q s v ∧ q s v ≤ 1 := Iff.rfl

lemma IsValidMissProb.nonneg {q : σ → V → ℝ} (hq : IsValidMissProb q) (s : σ) (v : V) :
    0 ≤ q s v :=
  (hq s v).1

lemma IsValidMissProb.le_one {q : σ → V → ℝ} (hq : IsValidMissProb q) (s : σ) (v : V) :
    q s v ≤ 1 :=
  (hq s v).2

lemma IsValidMissProb.one_sub_nonneg {q : σ → V → ℝ} (hq : IsValidMissProb q) (s : σ) (v : V) :
    0 ≤ 1 - q s v :=
  sub_nonneg.mpr (hq.le_one s v)

lemma IsValidMissProb.one_sub_le_one {q : σ → V → ℝ} (hq : IsValidMissProb q) (s : σ) (v : V) :
    1 - q s v ≤ 1 :=
  sub_le_self _ (hq.nonneg s v)

lemma IsValidMissProb.mem_Icc {q : σ → V → ℝ} (hq : IsValidMissProb q) (s : σ) (v : V) :
    q s v ∈ Set.Icc (0 : ℝ) 1 :=
  hq s v

/-- The constant-`1` miss-probability assignment (zero detection everywhere) is valid. -/
lemma isValidMissProb_const_one : IsValidMissProb (fun (_ : σ) (_ : V) ↦ (1 : ℝ)) :=
  fun _ _ ↦ ⟨zero_le_one, le_rfl⟩

/-- The constant-`0` miss-probability assignment (perfect detection everywhere) is valid. -/
lemma isValidMissProb_const_zero : IsValidMissProb (fun (_ : σ) (_ : V) ↦ (0 : ℝ)) :=
  fun _ _ ↦ ⟨le_rfl, zero_le_one⟩

/-- Outside the normal detection range (`d s v = false`), the miss probability is `1`. -/
def IsOutsideDetectRange (d : σ → V → Bool) (q : σ → V → ℝ) : Prop :=
  ∀ s v, d s v = false → q s v = 1

lemma isOutsideDetectRange_def (d : σ → V → Bool) (q : σ → V → ℝ) :
    IsOutsideDetectRange d q = (∀ s v, d s v = false → q s v = 1) := rfl

@[simp, grind =]
lemma isOutsideDetectRange_iff (d : σ → V → Bool) (q : σ → V → ℝ) :
    IsOutsideDetectRange d q ↔ ∀ s v, d s v = false → q s v = 1 := Iff.rfl

lemma IsOutsideDetectRange.eq_one {d : σ → V → Bool} {q : σ → V → ℝ}
    (hd : IsOutsideDetectRange d q) {s : σ} {v : V} (hs : d s v = false) :
    q s v = 1 :=
  hd s v hs

lemma IsOutsideDetectRange.detectProb_eq_zero {d : σ → V → Bool} {q : σ → V → ℝ}
    (hd : IsOutsideDetectRange d q) {s : σ} {v : V} (hs : d s v = false) :
    1 - q s v = 0 := by
  rw [hd s v hs, sub_self]

lemma IsOutsideDetectRange.detect_of_lt_one {d : σ → V → Bool} {q : σ → V → ℝ}
    (hd : IsOutsideDetectRange d q) {s : σ} {v : V} (hs : q s v < 1) :
    d s v = true := by
  cases h : d s v
  · exact absurd (hd s v h) hs.ne
  · rfl

/-- Increasing miss probabilities under sensor confusion preserves out-of-range miss probability
`1`. -/
theorem IsOutsideDetectRange.monotone_confusion {d : σ → V → Bool} {q q' : σ → V → ℝ}
    (hd : IsOutsideDetectRange d q) (hq' : IsValidMissProb q') (hle : ∀ s v, q s v ≤ q' s v) :
    IsOutsideDetectRange d q' := by
  intro s v hs
  exact le_antisymm (hq'.le_one s v) (by rw [← hd s v hs]; exact hle s v)

end MissProbability

section SubsetAndEvasion

variable {σ V : Type*} [Fintype σ] [DecidableEq σ]

/-- Probability that an agent at vertex `v` is detected by the exact sensor subset `S` and
missed by all sensors in `Finset.univ \ S`, assuming independent sensor detections. -/
def subsetDetectProb (q : σ → V → ℝ) (v : V) (S : Finset σ) : ℝ :=
  (∏ s ∈ S, (1 - q s v)) * ∏ s ∈ Finset.univ \ S, q s v

lemma subsetDetectProb_def (q : σ → V → ℝ) (v : V) (S : Finset σ) :
    subsetDetectProb q v S = (∏ s ∈ S, (1 - q s v)) * ∏ s ∈ Finset.univ \ S, q s v := rfl

@[simp, grind =]
lemma subsetDetectProb_empty (q : σ → V → ℝ) (v : V) :
    subsetDetectProb q v ∅ = ∏ s : σ, q s v := by
  rw [subsetDetectProb_def, Finset.prod_empty, one_mul, Finset.sdiff_empty]

@[simp, grind =]
lemma subsetDetectProb_univ (q : σ → V → ℝ) (v : V) :
    subsetDetectProb q v Finset.univ = ∏ s : σ, (1 - q s v) := by
  rw [subsetDetectProb_def, Finset.sdiff_self, Finset.prod_empty, mul_one]

@[simp, grind =]
lemma subsetDetectProb_singleton (q : σ → V → ℝ) (v : V) (s : σ) :
    subsetDetectProb q v {s} = (1 - q s v) * ∏ r ∈ Finset.univ.erase s, q r v := by
  rw [subsetDetectProb_def, Finset.prod_singleton, Finset.sdiff_singleton_eq_erase]

/-- Under valid miss probabilities, every exact-subset detection probability is nonnegative. -/
theorem subsetDetectProb_nonneg {q : σ → V → ℝ} (hq : IsValidMissProb q) (v : V) (S : Finset σ) :
    0 ≤ subsetDetectProb q v S := by
  rw [subsetDetectProb_def]
  exact mul_nonneg (Finset.prod_nonneg fun s _ ↦ hq.one_sub_nonneg s v)
    (Finset.prod_nonneg fun s _ ↦ hq.nonneg s v)

/-- Under valid miss probabilities, every exact-subset detection probability is at most `1`. -/
theorem subsetDetectProb_le_one {q : σ → V → ℝ} (hq : IsValidMissProb q) (v : V) (S : Finset σ) :
    subsetDetectProb q v S ≤ 1 := by
  rw [subsetDetectProb_def]
  have ha₁ : ∏ s ∈ S, (1 - q s v) ≤ 1 :=
    Finset.prod_le_one₀ (fun s _ ↦ hq.one_sub_nonneg s v) (fun s _ ↦ hq.one_sub_le_one s v)
  have hb₀ : 0 ≤ ∏ s ∈ Finset.univ \ S, q s v :=
    Finset.prod_nonneg fun s _ ↦ hq.nonneg s v
  have hb₁ : ∏ s ∈ Finset.univ \ S, q s v ≤ 1 :=
    Finset.prod_le_one₀ (fun s _ ↦ hq.nonneg s v) (fun s _ ↦ hq.le_one s v)
  exact (mul_le_of_le_one_left hb₀ ha₁).trans hb₁

lemma subsetDetectProb_eq_zero_of_mem_eq_one {q : σ → V → ℝ} {v : V} {S : Finset σ} {s : σ}
    (hs : s ∈ S) (hq : q s v = 1) :
    subsetDetectProb q v S = 0 := by
  rw [subsetDetectProb_def, Finset.prod_eq_zero hs (by rw [hq, sub_self]), zero_mul]

lemma subsetDetectProb_eq_zero_of_mem_outsideDetectRange {d : σ → V → Bool} {q : σ → V → ℝ}
    (hd : IsOutsideDetectRange d q) {v : V} {S : Finset σ} {s : σ}
    (hs : s ∈ S) (hds : d s v = false) :
    subsetDetectProb q v S = 0 :=
  subsetDetectProb_eq_zero_of_mem_eq_one hs (hd.eq_one hds)

lemma subsetDetectProb_eq_zero_of_notMem_eq_zero {q : σ → V → ℝ} {v : V} {S : Finset σ} {s : σ}
    (hs : s ∉ S) (hq : q s v = 0) :
    subsetDetectProb q v S = 0 := by
  have hsDiff : s ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hs⟩
  rw [subsetDetectProb_def, Finset.prod_eq_zero hsDiff hq, mul_zero]

/-- The exact-subset detection probabilities sum to `1` over all subsets of sensors. -/
theorem sum_subsetDetectProb_eq_one (q : σ → V → ℝ) (v : V) :
    ∑ S : Finset σ, subsetDetectProb q v S = 1 := by
  have hprod : ∏ s : σ, ((1 - q s v) + q s v) =
      ∑ S ∈ (Finset.univ : Finset σ).powerset,
        (∏ s ∈ S, (1 - q s v)) * ∏ s ∈ Finset.univ \ S, q s v :=
    Finset.prod_add (fun s ↦ 1 - q s v) (fun s ↦ q s v) Finset.univ
  have hlhs : ∏ s : σ, ((1 - q s v) + q s v) = 1 := by
    refine Finset.prod_eq_one fun s _ ↦ ?_
    ring
  rw [hlhs, Finset.powerset_univ] at hprod
  simpa [subsetDetectProb_def] using hprod.symm

/-- Congruence of `subsetDetectProb` with respect to miss probabilities at vertex `v`. -/
lemma subsetDetectProb_congr {q₁ q₂ : σ → V → ℝ} {v : V}
    (h : ∀ s : σ, q₁ s v = q₂ s v) (S : Finset σ) :
    subsetDetectProb q₁ v S = subsetDetectProb q₂ v S := by
  rw [subsetDetectProb_def, subsetDetectProb_def]
  congr 1
  · exact Finset.prod_congr rfl fun s _ ↦ by rw [h s]
  · exact Finset.prod_congr rfl fun s _ ↦ h s

/-- Probability `Q_v(Ω)` that an agent at vertex `v` evades detection, i.e., is detected by
strictly fewer than `Ω` sensors. -/
def evasionProbAt (q : σ → V → ℝ) (Ω : ℕ) (v : V) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset σ ↦ S.card < Ω), subsetDetectProb q v S

lemma evasionProbAt_def (q : σ → V → ℝ) (Ω : ℕ) (v : V) :
    evasionProbAt q Ω v =
      ∑ S ∈ Finset.univ.filter (fun S : Finset σ ↦ S.card < Ω), subsetDetectProb q v S := rfl

/-- Congruence of `evasionProbAt` with respect to miss probabilities at vertex `v`. -/
lemma evasionProbAt_congr {q₁ q₂ : σ → V → ℝ} {v : V}
    (h : ∀ s : σ, q₁ s v = q₂ s v) (Ω : ℕ) :
    evasionProbAt q₁ Ω v = evasionProbAt q₂ Ω v := by
  rw [evasionProbAt_def, evasionProbAt_def]
  exact Finset.sum_congr rfl fun S _ ↦ subsetDetectProb_congr h S

/-- At detection threshold `Ω = 0`, no sensor subset has size `< 0`, so `Q_v(0) = 0`. -/
@[simp, grind =]
theorem evasionProbAt_zero (q : σ → V → ℝ) (v : V) :
    evasionProbAt q 0 v = 0 := by
  rw [evasionProbAt_def]
  simp

/-- Threshold-step recursion expressing `Q_v(Ω + 1)` as `Q_v(Ω)` plus the probability that
exactly `Ω` sensors detect an agent at `v`. -/
theorem evasionProbAt_succ (q : σ → V → ℝ) (Ω : ℕ) (v : V) :
    evasionProbAt q (Ω + 1) v =
      evasionProbAt q Ω v + ∑ S ∈ Finset.univ.powersetCard Ω, subsetDetectProb q v S := by
  have hdisj : Disjoint (Finset.univ.filter (fun S : Finset σ ↦ S.card < Ω))
      (Finset.univ.powersetCard Ω) := by
    rw [Finset.disjoint_left]
    intro S hlt heq
    rw [Finset.mem_filter] at hlt
    rw [Finset.mem_powersetCard] at heq
    exact hlt.2.ne heq.2
  have hunion : Finset.univ.filter (fun S : Finset σ ↦ S.card < Ω + 1) =
      Finset.univ.filter (fun S : Finset σ ↦ S.card < Ω) ∪ Finset.univ.powersetCard Ω := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_powersetCard, Finset.subset_univ]
    omega
  rw [evasionProbAt_def, evasionProbAt_def, hunion, Finset.sum_union hdisj]

/-- At detection threshold `Ω = 1`, evasion requires all sensors to miss: `Q_v(1) = ∏ s, q_{sv}`. -/
@[simp, grind =]
theorem evasionProbAt_one (q : σ → V → ℝ) (v : V) :
    evasionProbAt q 1 v = ∏ s : σ, q s v := by
  rw [evasionProbAt_succ, evasionProbAt_zero, zero_add, Finset.powersetCard_zero,
    Finset.sum_singleton, subsetDetectProb_empty]

/-- Equation `(qdef)`: closed-form expression for `Q_v(2)`, the probability that an agent at
vertex `v` is detected by at most one sensor. -/
@[simp, grind =]
theorem evasionProbAt_two (q : σ → V → ℝ) (v : V) :
    evasionProbAt q 2 v =
      (∏ s : σ, q s v) + ∑ s : σ, (1 - q s v) * ∏ r ∈ Finset.univ.erase s, q r v := by
  rw [evasionProbAt_succ, evasionProbAt_one, Finset.powersetCard_one, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact subsetDetectProb_singleton q v s

/-- Under `IsOutsideDetectRange d q`, `evasionProbAt q 2 v` restricts its detection-sum term to
sensors whose detection area covers `v`. -/
theorem evasionProbAt_two_of_isOutsideDetectRange {d : σ → V → Bool} {q : σ → V → ℝ}
    (hd : IsOutsideDetectRange d q) (v : V) :
    evasionProbAt q 2 v = (∏ s : σ, q s v) +
      ∑ s ∈ Finset.univ.filter (fun s : σ ↦ d s v = true),
        (1 - q s v) * ∏ r ∈ Finset.univ.erase s, q r v := by
  rw [evasionProbAt_two]
  congr 1
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hns ↦ ?_
  have hfalse : d s v = false := by
    cases h : d s v
    · rfl
    · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, h⟩) hns
  rw [hd.detectProb_eq_zero hfalse, zero_mul]

/-- Under valid miss probabilities, `Q_v(Ω)` is nonnegative. -/
theorem evasionProbAt_nonneg {q : σ → V → ℝ} (hq : IsValidMissProb q) (Ω : ℕ) (v : V) :
    0 ≤ evasionProbAt q Ω v := by
  rw [evasionProbAt_def]
  exact Finset.sum_nonneg fun S _ ↦ subsetDetectProb_nonneg hq v S

/-- Under valid miss probabilities, `Q_v(Ω)` is at most `1`. -/
theorem evasionProbAt_le_one {q : σ → V → ℝ} (hq : IsValidMissProb q) (Ω : ℕ) (v : V) :
    evasionProbAt q Ω v ≤ 1 := by
  rw [evasionProbAt_def, ← sum_subsetDetectProb_eq_one q v]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun S _ _ ↦ subsetDetectProb_nonneg hq v S

lemma evasionProbAt_mem_Icc {q : σ → V → ℝ} (hq : IsValidMissProb q) (Ω : ℕ) (v : V) :
    evasionProbAt q Ω v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨evasionProbAt_nonneg hq Ω v, evasionProbAt_le_one hq Ω v⟩

/-- If the total number of sensors is strictly less than `Ω`, evasion probability at `v` is `1`. -/
theorem evasionProbAt_eq_one_of_card_univ_lt {q : σ → V → ℝ} {Ω : ℕ}
    (hΩ : Fintype.card σ < Ω) (v : V) :
    evasionProbAt q Ω v = 1 := by
  rw [evasionProbAt_def, ← sum_subsetDetectProb_eq_one q v]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact lt_of_le_of_lt (Finset.card_le_univ S) hΩ

/-- If strictly fewer than `Ω` sensors have miss probability `< 1` at `v`, then `Q_v(Ω) = 1`. -/
theorem evasionProbAt_eq_one_of_card_lt {q : σ → V → ℝ} (hq : IsValidMissProb q) {Ω : ℕ} {v : V}
    (hcard : (Finset.univ.filter (fun s : σ ↦ q s v < 1)).card < Ω) :
    evasionProbAt q Ω v = 1 := by
  rw [evasionProbAt_def, ← sum_subsetDetectProb_eq_one q v]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hns ↦ ?_
  have hge : Ω ≤ S.card := by
    rw [Finset.mem_filter] at hns
    push Not at hns
    exact hns (Finset.mem_univ S)
  have hnotSub : ¬ S ⊆ Finset.univ.filter (fun s : σ ↦ q s v < 1) := fun hsub ↦
    (hcard.trans_le hge).not_ge (Finset.card_le_card hsub)
  rw [Finset.not_subset] at hnotSub
  rcases hnotSub with ⟨s, hsS, hsNot⟩
  rw [Finset.mem_filter] at hsNot
  push Not at hsNot
  have hgeOne : 1 ≤ q s v := hsNot (Finset.mem_univ s)
  exact subsetDetectProb_eq_zero_of_mem_eq_one hsS (le_antisymm (hq.le_one s v) hgeOne)

/-- If strictly fewer than `Ω` sensors can detect at vertex `v` (`d s v = true`), then
`Q_v(Ω) = 1` even under probabilistic detection. -/
theorem evasionProbAt_eq_one_of_detect_card_lt {d : σ → V → Bool} {q : σ → V → ℝ}
    (hq : IsValidMissProb q) (hd : IsOutsideDetectRange d q) {Ω : ℕ} {v : V}
    (hcard : (Finset.univ.filter (fun s : σ ↦ d s v = true)).card < Ω) :
    evasionProbAt q Ω v = 1 := by
  refine evasionProbAt_eq_one_of_card_lt hq ?_
  refine lt_of_le_of_lt (Finset.card_le_card ?_) hcard
  intro s hs
  rw [Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, hd.detect_of_lt_one hs.2⟩

/-- Increasing the detection threshold `Ω` cannot decrease the evasion probability `Q_v(Ω)`. -/
theorem evasionProbAt_le_of_omega_le {q : σ → V → ℝ} (hq : IsValidMissProb q)
    {Ω₁ Ω₂ : ℕ} (hΩ : Ω₁ ≤ Ω₂) (v : V) :
    evasionProbAt q Ω₁ v ≤ evasionProbAt q Ω₂ v := by
  rw [evasionProbAt_def, evasionProbAt_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ ↦ subsetDetectProb_nonneg hq v S
  intro S hS
  rw [Finset.mem_filter] at hS ⊢
  exact ⟨hS.1, lt_of_lt_of_le hS.2 hΩ⟩

/-- If `Ω ≥ 1` and every sensor has positive miss probability at `v`, then `Q_v(Ω) > 0`. -/
theorem evasionProbAt_pos_of_pos {q : σ → V → ℝ} (hq : IsValidMissProb q)
    {Ω : ℕ} (hΩ : 1 ≤ Ω) {v : V} (hpos : ∀ s : σ, 0 < q s v) :
    0 < evasionProbAt q Ω v := by
  have hprod : 0 < evasionProbAt q 1 v := by
    rw [evasionProbAt_one]
    exact Finset.prod_pos fun s _ ↦ hpos s
  exact lt_of_lt_of_le hprod (evasionProbAt_le_of_omega_le hq hΩ v)

end SubsetAndEvasion

section Monotonicity

variable {σ V : Type*} [Fintype σ] [DecidableEq σ]

private lemma subsetDetectProb_split_notMem {q : σ → V → ℝ} {v : V} {s₀ : σ} {T : Finset σ}
    (hs₀ : s₀ ∉ T) :
    subsetDetectProb q v T = q s₀ v *
      ((∏ s ∈ T, (1 - q s v)) * ∏ s ∈ (Finset.univ.erase s₀) \ T, q s v) := by
  have hdiff : Finset.univ \ T = insert s₀ ((Finset.univ.erase s₀) \ T) := by
    ext r
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    rcases eq_or_ne r s₀ with rfl | hne
    · simp [hs₀]
    · simp [hne]
  have hnot : s₀ ∉ (Finset.univ.erase s₀) \ T := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  rw [subsetDetectProb_def, hdiff, Finset.prod_insert hnot]
  ring

private lemma subsetDetectProb_split_insert {q : σ → V → ℝ} {v : V} {s₀ : σ} {T : Finset σ}
    (hs₀ : s₀ ∉ T) :
    subsetDetectProb q v (insert s₀ T) = (1 - q s₀ v) *
      ((∏ s ∈ T, (1 - q s v)) * ∏ s ∈ (Finset.univ.erase s₀) \ T, q s v) := by
  have hdiff : Finset.univ \ insert s₀ T = (Finset.univ.erase s₀) \ T := by
    ext r
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [subsetDetectProb_def, Finset.prod_insert hs₀, hdiff]
  ring

private lemma subsetDetectProb_pair_add {q : σ → V → ℝ} {v : V} {s₀ : σ} {T : Finset σ}
    (hs₀ : s₀ ∉ T) :
    subsetDetectProb q v T + subsetDetectProb q v (insert s₀ T) =
      (∏ s ∈ T, (1 - q s v)) * ∏ s ∈ (Finset.univ.erase s₀) \ T, q s v := by
  rw [subsetDetectProb_split_notMem hs₀, subsetDetectProb_split_insert hs₀]
  ring

/-- Expansion of `evasionProbAt q (k + 1) v` isolating a single sensor `s₀`: the contribution from
subsets of `Finset.univ.erase s₀` of cardinality `< k` is independent of `q s₀ v`, while the
coefficient of `q s₀ v` comes from subsets of cardinality `k`. -/
theorem evasionProbAt_succ_split_sensor (q : σ → V → ℝ) (k : ℕ) (v : V) (s₀ : σ) :
    evasionProbAt q (k + 1) v =
      (∑ T ∈ (Finset.univ.erase s₀).powerset.filter (fun T : Finset σ ↦ T.card < k),
        (∏ s ∈ T, (1 - q s v)) * ∏ s ∈ (Finset.univ.erase s₀) \ T, q s v) +
      q s₀ v * ∑ T ∈ (Finset.univ.erase s₀).powersetCard k,
        (∏ s ∈ T, (1 - q s v)) * ∏ s ∈ (Finset.univ.erase s₀) \ T, q s v := by
  let U : Finset σ := Finset.univ.erase s₀
  let w : Finset σ → ℝ := fun T ↦ (∏ s ∈ T, (1 - q s v)) * ∏ s ∈ U \ T, q s v
  have hsplit : evasionProbAt q (k + 1) v =
      (∑ S ∈ (Finset.univ.filter (fun S : Finset σ ↦ S.card < k + 1)).filter (fun S ↦ s₀ ∈ S),
        subsetDetectProb q v S) +
      (∑ S ∈ (Finset.univ.filter (fun S : Finset σ ↦ S.card < k + 1)).filter (fun S ↦ s₀ ∉ S),
        subsetDetectProb q v S) := by
    rw [evasionProbAt_def, Finset.sum_filter_add_sum_filter_not]
  have hmem : ∑ S ∈ (Finset.univ.filter (fun S : Finset σ ↦ S.card < k + 1)).filter
        (fun S ↦ s₀ ∈ S), subsetDetectProb q v S =
      ∑ T ∈ U.powerset.filter (fun T : Finset σ ↦ T.card < k),
        subsetDetectProb q v (insert s₀ T) := by
    symm
    refine Finset.sum_bij (fun T _ ↦ insert s₀ T) ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      have hs₀T : s₀ ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_insert_self s₀ T⟩
      rw [Finset.card_insert_of_notMem hs₀T]
      exact Nat.add_lt_add_right hT.2 1
    · intro T₁ hT₁ T₂ hT₂ heq
      rw [Finset.mem_filter, Finset.mem_powerset] at hT₁ hT₂
      have h1 : s₀ ∉ T₁ := fun h ↦ (Finset.mem_erase.mp (hT₁.1 h)).1 rfl
      have h2 : s₀ ∉ T₂ := fun h ↦ (Finset.mem_erase.mp (hT₂.1 h)).1 rfl
      have her := congrArg (fun S ↦ S.erase s₀) heq
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using her
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_filter] at hS
      refine ⟨S.erase s₀, ?_, Finset.insert_erase hS.2⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro r hr
        rw [Finset.mem_erase] at hr ⊢
        exact ⟨hr.1, Finset.mem_univ r⟩
      · have hcard : (S.erase s₀).card + 1 = S.card := Finset.card_erase_add_one hS.2
        omega
    · intro _ _
      rfl
  have hnotMemSet :
      (Finset.univ.filter (fun S : Finset σ ↦ S.card < k + 1)).filter (fun S ↦ s₀ ∉ S) =
        U.powerset.filter (fun T : Finset σ ↦ T.card < k) ∪ U.powersetCard k := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_powerset, Finset.mem_powersetCard, U]
    constructor
    · rintro ⟨hlt, hns⟩
      have hsub : T ⊆ Finset.univ.erase s₀ := fun r hr ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hns (heq ▸ hr), Finset.mem_univ r⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
      · exact Or.inl ⟨hsub, hlt'⟩
      · exact Or.inr ⟨hsub, heq⟩
    · rintro (⟨hsub, hlt⟩ | ⟨hsub, heq⟩)
      · exact ⟨Nat.lt_succ_of_lt hlt, fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl⟩
      · exact ⟨heq ▸ Nat.lt_succ_self k, fun h ↦ (Finset.mem_erase.mp (hsub h)).1 rfl⟩
  have hdisj : Disjoint (U.powerset.filter (fun T : Finset σ ↦ T.card < k))
      (U.powersetCard k) := by
    rw [Finset.disjoint_left]
    intro T hlt heq
    rw [Finset.mem_filter] at hlt
    rw [Finset.mem_powersetCard] at heq
    exact hlt.2.ne heq.2
  have hnotMem : ∑ S ∈ (Finset.univ.filter (fun S : Finset σ ↦ S.card < k + 1)).filter
        (fun S ↦ s₀ ∉ S), subsetDetectProb q v S =
      (∑ T ∈ U.powerset.filter (fun T : Finset σ ↦ T.card < k), subsetDetectProb q v T) +
      ∑ T ∈ U.powersetCard k, subsetDetectProb q v T := by
    rw [hnotMemSet, Finset.sum_union hdisj]
  have hpair : ∑ T ∈ U.powerset.filter (fun T : Finset σ ↦ T.card < k),
        (subsetDetectProb q v T + subsetDetectProb q v (insert s₀ T)) =
      ∑ T ∈ U.powerset.filter (fun T : Finset σ ↦ T.card < k), w T := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    have hs₀T : s₀ ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
    exact subsetDetectProb_pair_add hs₀T
  have htail : ∑ T ∈ U.powersetCard k, subsetDetectProb q v T =
      q s₀ v * ∑ T ∈ U.powersetCard k, w T := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.mem_powersetCard] at hT
    have hs₀T : s₀ ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
    exact subsetDetectProb_split_notMem hs₀T
  rw [hsplit, hmem, hnotMem]
  calc
    (∑ T ∈ U.powerset.filter (fun T : Finset σ ↦ T.card < k),
        subsetDetectProb q v (insert s₀ T)) +
      ((∑ T ∈ U.powerset.filter (fun T : Finset σ ↦ T.card < k), subsetDetectProb q v T) +
        ∑ T ∈ U.powersetCard k, subsetDetectProb q v T)
      = ((∑ T ∈ U.powerset.filter (fun T : Finset σ ↦ T.card < k), subsetDetectProb q v T) +
          ∑ T ∈ U.powerset.filter (fun T : Finset σ ↦ T.card < k),
            subsetDetectProb q v (insert s₀ T)) +
        ∑ T ∈ U.powersetCard k, subsetDetectProb q v T := by
          rw [← add_assoc, add_comm
            (∑ T ∈ U.powerset.filter (fun T : Finset σ ↦ T.card < k),
              subsetDetectProb q v (insert s₀ T))]
    _ = (∑ T ∈ U.powerset.filter (fun T : Finset σ ↦ T.card < k),
          (subsetDetectProb q v T + subsetDetectProb q v (insert s₀ T))) +
        ∑ T ∈ U.powersetCard k, subsetDetectProb q v T := by
          rw [← Finset.sum_add_distrib]
    _ = (∑ T ∈ U.powerset.filter (fun T : Finset σ ↦ T.card < k), w T) +
        q s₀ v * ∑ T ∈ U.powersetCard k, w T := by
          rw [hpair, htail]

private lemma evasionProbAt_le_of_eq_ne {q₁ q₂ : σ → V → ℝ} {v : V} {s₀ : σ} (Ω : ℕ)
    (hbound : ∀ s, s ≠ s₀ → 0 ≤ q₁ s v ∧ q₁ s v ≤ 1)
    (heq : ∀ s, s ≠ s₀ → q₁ s v = q₂ s v)
    (hle : q₁ s₀ v ≤ q₂ s₀ v) :
    evasionProbAt q₁ Ω v ≤ evasionProbAt q₂ Ω v := by
  cases Ω with
  | zero =>
      rw [evasionProbAt_zero, evasionProbAt_zero]
  | succ k =>
      rw [evasionProbAt_succ_split_sensor q₁ k v s₀, evasionProbAt_succ_split_sensor q₂ k v s₀]
      have hterm : ∀ T ⊆ Finset.univ.erase s₀,
          (∏ s ∈ T, (1 - q₁ s v)) * ∏ s ∈ (Finset.univ.erase s₀) \ T, q₁ s v =
          (∏ s ∈ T, (1 - q₂ s v)) * ∏ s ∈ (Finset.univ.erase s₀) \ T, q₂ s v := by
        intro T hT
        congr 1
        · refine Finset.prod_congr rfl fun s hs ↦ ?_
          have hne : s ≠ s₀ := (Finset.mem_erase.mp (hT hs)).1
          rw [heq s hne]
        · refine Finset.prod_congr rfl fun s hs ↦ ?_
          have hne : s ≠ s₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hs).1).1
          rw [heq s hne]
      have hsum1 :
          ∑ T ∈ (Finset.univ.erase s₀).powerset.filter (fun T : Finset σ ↦ T.card < k),
            (∏ s ∈ T, (1 - q₁ s v)) * ∏ s ∈ (Finset.univ.erase s₀) \ T, q₁ s v =
          ∑ T ∈ (Finset.univ.erase s₀).powerset.filter (fun T : Finset σ ↦ T.card < k),
            (∏ s ∈ T, (1 - q₂ s v)) * ∏ s ∈ (Finset.univ.erase s₀) \ T, q₂ s v :=
        Finset.sum_congr rfl fun T hT ↦
          hterm T (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)
      have hsum2 :
          ∑ T ∈ (Finset.univ.erase s₀).powersetCard k,
            (∏ s ∈ T, (1 - q₁ s v)) * ∏ s ∈ (Finset.univ.erase s₀) \ T, q₁ s v =
          ∑ T ∈ (Finset.univ.erase s₀).powersetCard k,
            (∏ s ∈ T, (1 - q₂ s v)) * ∏ s ∈ (Finset.univ.erase s₀) \ T, q₂ s v :=
        Finset.sum_congr rfl fun T hT ↦ hterm T (Finset.mem_powersetCard.mp hT).1
      have hnonneg : 0 ≤ ∑ T ∈ (Finset.univ.erase s₀).powersetCard k,
          (∏ s ∈ T, (1 - q₁ s v)) * ∏ s ∈ (Finset.univ.erase s₀) \ T, q₁ s v := by
        refine Finset.sum_nonneg fun T hT ↦ ?_
        have hTsub : T ⊆ Finset.univ.erase s₀ := (Finset.mem_powersetCard.mp hT).1
        refine mul_nonneg (Finset.prod_nonneg fun s hs ↦ ?_) (Finset.prod_nonneg fun s hs ↦ ?_)
        · have hne : s ≠ s₀ := (Finset.mem_erase.mp (hTsub hs)).1
          exact sub_nonneg.mpr (hbound s hne).2
        · have hne : s ≠ s₀ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hs).1).1
          exact (hbound s hne).1
      rw [← hsum1, ← hsum2]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hle hnonneg) _

/-- Monotonicity of evasion probability with respect to sensor miss probabilities (Section 5):
if sensor confusion increases miss probabilities (`q s v ≤ q' s v` for all `s`), then
`Q_v(Ω) ≤ Q_v^c(Ω)` for every detection threshold `Ω`. -/
theorem evasionProbAt_le_of_missProb_le {q q' : σ → V → ℝ}
    (hq : IsValidMissProb q) (hq' : IsValidMissProb q') {v : V}
    (hle : ∀ s : σ, q s v ≤ q' s v) (Ω : ℕ) :
    evasionProbAt q Ω v ≤ evasionProbAt q' Ω v := by
  let qMix : Finset σ → σ → V → ℝ := fun t s w ↦ if s ∈ t then q' s w else q s w
  have hstep : ∀ t : Finset σ, evasionProbAt q Ω v ≤ evasionProbAt (qMix t) Ω v := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
        have hzero : qMix ∅ = q := funext fun s ↦ funext fun w ↦ by simp [qMix]
        rw [hzero]
    | @insert s₀ t hs₀ ih =>
        refine ih.trans (evasionProbAt_le_of_eq_ne (s₀ := s₀) Ω ?_ ?_ ?_)
        · intro s _
          by_cases hs : s ∈ t
          · simp only [qMix, hs, ↓reduceIte]
            exact hq' s v
          · simp only [qMix, hs, ↓reduceIte]
            exact hq s v
        · intro s hne
          simp [qMix, hne]
        · simp [qMix, hs₀, hle s₀]
  have huniv : qMix Finset.univ = q' := funext fun s ↦ funext fun w ↦ by simp [qMix]
  rw [← huniv]
  exact hstep Finset.univ

end Monotonicity

section LogarithmicPED

variable {σ V : Type*} [Fintype σ] [DecidableEq σ]

/-- Under valid miss probabilities, `Real.log (Q_v(Ω)) ≤ 0`. -/
theorem log_evasionProbAt_nonpos {q : σ → V → ℝ} (hq : IsValidMissProb q) (Ω : ℕ) (v : V) :
    Real.log (evasionProbAt q Ω v) ≤ 0 :=
  Real.log_nonpos (evasionProbAt_nonneg hq Ω v) (evasionProbAt_le_one hq Ω v)

/-- Under sensor confusion `q ≤ q'` with positive baseline evasion probability `0 < Q_v(Ω)`,
`Real.log (Q_v(Ω)) ≤ Real.log (Q_v^c(Ω))`. -/
theorem log_evasionProbAt_le_log {q q' : σ → V → ℝ}
    (hq : IsValidMissProb q) (hq' : IsValidMissProb q') {v : V}
    (hle : ∀ s : σ, q s v ≤ q' s v) {Ω : ℕ} (hpos : 0 < evasionProbAt q Ω v) :
    Real.log (evasionProbAt q Ω v) ≤ Real.log (evasionProbAt q' Ω v) :=
  Real.log_le_log hpos (evasionProbAt_le_of_missProb_le hq hq' hle Ω)

/-- Under sensor confusion `q ≤ q'` with positive baseline evasion probability `0 < Q_v(Ω)`,
the confusion log-ratio `Real.log (Q_v^c(Ω) / Q_v(Ω))` is nonnegative. -/
theorem log_evasionProbAt_div_nonneg {q q' : σ → V → ℝ}
    (hq : IsValidMissProb q) (hq' : IsValidMissProb q') {v : V}
    (hle : ∀ s : σ, q s v ≤ q' s v) {Ω : ℕ} (hpos : 0 < evasionProbAt q Ω v) :
    0 ≤ Real.log (evasionProbAt q' Ω v / evasionProbAt q Ω v) :=
  Real.log_nonneg ((one_le_div hpos).mpr (evasionProbAt_le_of_missProb_le hq hq' hle Ω))

/-- Logarithmic linearisation of the path probability of evading detection (`PED`): for binary
occupancy variables `x a v t ∈ {0, 1}` with positive evasion probabilities at occupied
`(a, v, t)`, `Real.log PED` equals `∑ t, ∑ a, ∑ v, Real.log (Q_v(Ω)) * x a v t`. -/
theorem log_ped_eq_sum_log {α τ : Type*} [Fintype α] [Fintype τ] [Fintype V]
    {q : σ → V → ℝ} {Ω : ℕ} {x : α → V → τ → ℝ}
    (hbin : ∀ a v t, x a v t = 0 ∨ x a v t = 1)
    (hpos : ∀ a v t, x a v t = 1 → 0 < evasionProbAt q Ω v) :
    Real.log (∏ t : τ, ∏ a : α, ∏ v : V, if x a v t = 1 then evasionProbAt q Ω v else 1) =
      ∑ t : τ, ∑ a : α, ∑ v : V, Real.log (evasionProbAt q Ω v) * x a v t := by
  have htermPos : ∀ t : τ, ∀ a : α, ∀ v : V,
      0 < if x a v t = 1 then evasionProbAt q Ω v else 1 := by
    intro t a v
    split_ifs with hx
    · exact hpos a v t hx
    · exact zero_lt_one
  have hinnerPos : ∀ t : τ, ∀ a : α,
      (∏ v : V, if x a v t = 1 then evasionProbAt q Ω v else 1) ≠ 0 := fun t a ↦
    (Finset.prod_pos fun v _ ↦ htermPos t a v).ne'
  have hmidPos : ∀ t : τ,
      (∏ a : α, ∏ v : V, if x a v t = 1 then evasionProbAt q Ω v else 1) ≠ 0 := fun t ↦
    (Finset.prod_pos fun a _ ↦ Finset.prod_pos fun v _ ↦ htermPos t a v).ne'
  rw [Real.log_prod fun t _ ↦ hmidPos t]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Real.log_prod fun a _ ↦ hinnerPos t a]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Real.log_prod fun v _ ↦ (htermPos t a v).ne']
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rcases hbin a v t with hx | hx
  · simp [hx]
  · simp [hx]

/-- Exponential recovery of `PED` from its logarithmic linearisation under binary occupancy and
positive evasion probabilities at occupied `(a, v, t)`. -/
theorem ped_eq_exp_sum_log {α τ : Type*} [Fintype α] [Fintype τ] [Fintype V]
    {q : σ → V → ℝ} {Ω : ℕ} {x : α → V → τ → ℝ}
    (hbin : ∀ a v t, x a v t = 0 ∨ x a v t = 1)
    (hpos : ∀ a v t, x a v t = 1 → 0 < evasionProbAt q Ω v) :
    (∏ t : τ, ∏ a : α, ∏ v : V, if x a v t = 1 then evasionProbAt q Ω v else 1) =
      Real.exp (∑ t : τ, ∑ a : α, ∑ v : V, Real.log (evasionProbAt q Ω v) * x a v t) := by
  have hpedPos :
      0 < ∏ t : τ, ∏ a : α, ∏ v : V, if x a v t = 1 then evasionProbAt q Ω v else 1 := by
    refine Finset.prod_pos fun t _ ↦ Finset.prod_pos fun a _ ↦ Finset.prod_pos fun v _ ↦ ?_
    split_ifs with hx
    · exact hpos a v t hx
    · exact zero_lt_one
  rw [← log_ped_eq_sum_log hbin hpos, Real.exp_log hpedPos]

end LogarithmicPED

section PoissonBinomialBridge

variable {σ V : Type*}

/-- Sensor detection-probability profile `s ↦ 1 - q s v` in `unitInterval` at vertex `v` under
valid miss probabilities `hq : IsValidMissProb q`. -/
def sensorDetectUnitProb {q : σ → V → ℝ} (hq : IsValidMissProb q) (v : V) (s : σ) :
    unitInterval :=
  ⟨1 - q s v, ⟨hq.one_sub_nonneg s v, hq.one_sub_le_one s v⟩⟩

lemma sensorDetectUnitProb_def {q : σ → V → ℝ} (hq : IsValidMissProb q) (v : V) (s : σ) :
    sensorDetectUnitProb hq v s =
      ⟨1 - q s v, ⟨hq.one_sub_nonneg s v, hq.one_sub_le_one s v⟩⟩ := rfl

@[simp, grind =]
lemma coe_sensorDetectUnitProb {q : σ → V → ℝ} (hq : IsValidMissProb q) (v : V) (s : σ) :
    (sensorDetectUnitProb hq v s : ℝ) = 1 - q s v := rfl

lemma coe_symm_sensorDetectUnitProb {q : σ → V → ℝ} (hq : IsValidMissProb q) (v : V) (s : σ) :
    (unitInterval.symm (sensorDetectUnitProb hq v s) : ℝ) = q s v := by
  rw [unitInterval.coe_symm_eq, coe_sensorDetectUnitProb, sub_sub_cancel]

/-- Exact-subset detection probability `subsetDetectProb q v S` equals the canonical
`TauCeti.Probability.poissonBinomialWeight` evaluated at `sensorDetectUnitProb hq v`. -/
theorem subsetDetectProb_eq_poissonBinomialWeight [Fintype σ] [DecidableEq σ] {q : σ → V → ℝ}
    (hq : IsValidMissProb q) (v : V) (S : Finset σ) :
    subsetDetectProb q v S =
      (TauCeti.Probability.poissonBinomialWeight (sensorDetectUnitProb hq v) S : ℝ) := by
  rw [subsetDetectProb_def, TauCeti.Probability.poissonBinomialWeight_def, NNReal.coe_mul,
    NNReal.coe_prod, NNReal.coe_prod, Finset.compl_eq_univ_sdiff]
  have h1 : (∏ s ∈ S, (1 - q s v)) =
      ∏ i ∈ S, (unitInterval.toNNReal (sensorDetectUnitProb hq v i) : ℝ) := by
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [unitInterval.coe_toNNReal, coe_sensorDetectUnitProb]
  have h2 : (∏ s ∈ Finset.univ \ S, q s v) =
      ∏ i ∈ Finset.univ \ S,
        (unitInterval.toNNReal (unitInterval.symm (sensorDetectUnitProb hq v i)) : ℝ) := by
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [unitInterval.coe_toNNReal, coe_symm_sensorDetectUnitProb]
  rw [h1, h2]

/-- Vertex evasion probability `evasionProbAt q Ω v` (`Q_v(Ω)`) equals the probability
`(poissonBinomialMeasure (sensorDetectUnitProb hq v)).real (Set.Iio Ω)` that strictly fewer than
`Ω` independent sensors detect an agent at vertex `v`. -/
theorem evasionProbAt_eq_poissonBinomialMeasure_real_Iio [Fintype σ] [DecidableEq σ]
    {q : σ → V → ℝ} (hq : IsValidMissProb q) (Ω : ℕ) (v : V) :
    evasionProbAt q Ω v =
      (TauCeti.Probability.poissonBinomialMeasure (sensorDetectUnitProb hq v)).real
        (Set.Iio Ω) := by
  rw [evasionProbAt_def, MeasureTheory.measureReal_def,
    TauCeti.Probability.poissonBinomialMeasure_apply,
    ENNReal.toReal_sum (fun S _ ↦ ENNReal.coe_ne_top)]
  refine Finset.sum_congr (by ext S; simp) fun S _ ↦ ?_
  rw [ENNReal.coe_toReal, subsetDetectProb_eq_poissonBinomialWeight hq v S]

/-- For threshold `k + 1`, `evasionProbAt q (k + 1) v` equals the cumulative Poisson-binomial
mass `(poissonBinomialMeasure (sensorDetectUnitProb hq v)).real (Set.Iic k)`. -/
theorem evasionProbAt_succ_eq_poissonBinomialMeasure_real_Iic [Fintype σ] [DecidableEq σ]
    {q : σ → V → ℝ} (hq : IsValidMissProb q) (k : ℕ) (v : V) :
    evasionProbAt q (k + 1) v =
      (TauCeti.Probability.poissonBinomialMeasure (sensorDetectUnitProb hq v)).real
        (Set.Iic k) := by
  rw [evasionProbAt_eq_poissonBinomialMeasure_real_Iio hq (k + 1) v]
  have hset : Set.Iio (k + 1) = Set.Iic k := by
    ext m
    simp only [Set.mem_Iio, Set.mem_Iic]
    omega
  rw [hset]

/-- For threshold `k + 1`, `evasionProbAt q (k + 1) v` equals `ProbabilityTheory.cdf` of the
real-cast Poisson-binomial law evaluated at `(k : ℝ)`. -/
theorem evasionProbAt_succ_eq_cdf_poissonBinomialMeasure [Fintype σ] [DecidableEq σ]
    {q : σ → V → ℝ} (hq : IsValidMissProb q) (k : ℕ) (v : V) :
    evasionProbAt q (k + 1) v =
      ProbabilityTheory.cdf
        ((TauCeti.Probability.poissonBinomialMeasure (sensorDetectUnitProb hq v)).map
          (Nat.cast : ℕ → ℝ)) (k : ℝ) := by
  rw [evasionProbAt_succ_eq_poissonBinomialMeasure_real_Iic hq k v,
    TauCeti.Probability.poissonBinomialMeasure_real_Iic,
    TauCeti.Probability.cdf_map_cast_poissonBinomialMeasure _ (Nat.cast_nonneg k),
    Nat.floor_natCast]

end PoissonBinomialBridge

section ConcreteWitnesses

private lemma evasionProbAt_two_fin_two {V : Type*} (q : Fin 2 → V → ℝ) (v : V) :
    evasionProbAt q 2 v =
      q 0 v * q 1 v + ((1 - q 0 v) * q 1 v + (1 - q 1 v) * q 0 v) := by
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [evasionProbAt_two, Fin.prod_univ_two, Fin.sum_univ_two, he0, he1,
    Finset.prod_singleton, Finset.prod_singleton]

/-- Concrete 2-sensor miss-probability profile `q = ![1/2, 1/3]`. -/
noncomputable def twoSensorMissProb : Fin 2 → Unit → ℝ :=
  fun s _ ↦ (![(1 / 2 : ℝ), 1 / 3]) s

/-- The 2-sensor profile `![1/2, 1/3]` satisfies `IsValidMissProb`. -/
theorem isValidMissProb_twoSensorMissProb : IsValidMissProb twoSensorMissProb := by
  intro s _
  fin_cases s <;> simp [twoSensorMissProb] <;> norm_num

/-- On the 2-sensor profile `![1/2, 1/3]`, `Q_v(1) = 1/6`. -/
theorem evasionProbAt_twoSensorMissProb_one :
    evasionProbAt twoSensorMissProb 1 () = 1 / 6 := by
  rw [evasionProbAt_one, Fin.prod_univ_two]
  simp [twoSensorMissProb]
  norm_num

/-- On the 2-sensor profile `![1/2, 1/3]`, `Q_v(2) = 2/3`. -/
theorem evasionProbAt_twoSensorMissProb_two :
    evasionProbAt twoSensorMissProb 2 () = 2 / 3 := by
  rw [evasionProbAt_two_fin_two]
  simp [twoSensorMissProb]
  norm_num

/-- Concrete confused 2-sensor profile `q^c = ![3/4, 2/3] ≥ ![1/2, 1/3]`, verifying strict
evasion-probability increase at `Ω = 1` (`1/6 < 1/2`) and `Ω = 2` (`2/3 < 11/12`). -/
theorem evasionProbAt_twoSensor_confusion_witness :
    let q' : Fin 2 → Unit → ℝ := fun s _ ↦ (![(3 / 4 : ℝ), 2 / 3]) s
    IsValidMissProb q' ∧
      (∀ s, twoSensorMissProb s () ≤ q' s ()) ∧
      evasionProbAt q' 1 () = 1 / 2 ∧
      evasionProbAt q' 2 () = 11 / 12 ∧
      evasionProbAt twoSensorMissProb 1 () < evasionProbAt q' 1 () ∧
      evasionProbAt twoSensorMissProb 2 () < evasionProbAt q' 2 () := by
  intro q'
  have hvalid : IsValidMissProb q' := by
    intro s _
    fin_cases s <;> simp [q'] <;> norm_num
  have hle : ∀ s, twoSensorMissProb s () ≤ q' s () := by
    intro s
    fin_cases s <;> simp [twoSensorMissProb, q'] <;> norm_num
  have h1 : evasionProbAt q' 1 () = 1 / 2 := by
    rw [evasionProbAt_one, Fin.prod_univ_two]
    simp [q']
    norm_num
  have h2 : evasionProbAt q' 2 () = 11 / 12 := by
    rw [evasionProbAt_two_fin_two]
    simp [q']
    norm_num
  refine ⟨hvalid, hle, h1, h2, ?_, ?_⟩
  · rw [evasionProbAt_twoSensorMissProb_one, h1]
    norm_num
  · rw [evasionProbAt_twoSensorMissProb_two, h2]
    norm_num

/-- Out-of-range detection witness: when sensor `0` is in range (`q 0 = 1/2`) and sensor `1` is
out of range (`d 1 = false`, `q 1 = 1`), `Q_v(2) = 1` by
`evasionProbAt_eq_one_of_detect_card_lt`. -/
theorem twoSensorOutsideDetectRange_witness :
    let d : Fin 2 → Unit → Bool := fun s _ ↦ (![true, false]) s
    let q : Fin 2 → Unit → ℝ := fun s _ ↦ (![(1 / 2 : ℝ), 1]) s
    IsValidMissProb q ∧ IsOutsideDetectRange d q ∧ evasionProbAt q 2 () = 1 := by
  intro d q
  have hq : IsValidMissProb q := by
    intro s _
    fin_cases s
    · simp [q]
      norm_num
    · simp [q]
  have hd : IsOutsideDetectRange d q := by
    intro s _ hs
    fin_cases s
    · simp [d] at hs
    · simp [q]
  have hcard : (Finset.univ.filter (fun s : Fin 2 ↦ d s () = true)).card < 2 := by
    have hfilt : Finset.univ.filter (fun s : Fin 2 ↦ d s () = true) = {0} := by
      ext s
      fin_cases s <;> simp [d]
    rw [hfilt, Finset.card_singleton]
    norm_num
  exact ⟨hq, hd, evasionProbAt_eq_one_of_detect_card_lt hq hd hcard⟩

/-- Sharpness counterexample: dropping `IsValidMissProb` breaks the `≤ 1` bound, monotonicity in
`Ω`, and monotonicity in `q` (for `q = ![2, 0] ≤ ![2, 1] = q'`). -/
theorem evasionProbAt_sharpness_invalidMissProb :
    let q : Fin 2 → Unit → ℝ := fun s _ ↦ (![(2 : ℝ), 0]) s
    let q' : Fin 2 → Unit → ℝ := fun s _ ↦ (![(2 : ℝ), 1]) s
    ¬ IsValidMissProb q ∧
      1 < evasionProbAt q 2 () ∧
      evasionProbAt q 3 () < evasionProbAt q 2 () ∧
      (∀ s, q s () ≤ q' s ()) ∧
      evasionProbAt q' 2 () < evasionProbAt q 2 () := by
  intro q q'
  have hnot : ¬ IsValidMissProb q := by
    intro h
    have h0 := (h 0 ()).2
    simp [q] at h0
  have hq2 : evasionProbAt q 2 () = 2 := by
    rw [evasionProbAt_two_fin_two]
    simp [q]
  have hq3 : evasionProbAt q 3 () = 1 :=
    evasionProbAt_eq_one_of_card_univ_lt (by simp) ()
  have hle : ∀ s, q s () ≤ q' s () := by
    intro s
    fin_cases s <;> simp [q, q']
  have hq'2 : evasionProbAt q' 2 () = 1 := by
    rw [evasionProbAt_two_fin_two]
    simp [q']
  refine ⟨hnot, ?_, ?_, hle, ?_⟩ <;> linarith

end ConcreteWitnesses

end Papers.arxiv_2106_08826
