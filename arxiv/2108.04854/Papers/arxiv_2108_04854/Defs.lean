module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jackson P. Lautier, Vladimir Pozdnyakov, and Jun Yan, "Estimating a discrete distribution
subject to random left-truncation with an application to structured finance" (published as
"Estimating a distribution function for discrete data subject to random truncation with an
application to structured finance", https://doi.org/10.1016/j.ecosta.2023.05.005),
arXiv:2108.04854, https://arxiv.org/abs/2108.04854. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ConditionalProbability

/-!
# Discrete Random Left-Truncation: Supports, Population Quantities, and Standing Assumptions

This module establishes the finite integer supports, observable trapezoid, population
distribution quantities, standing support and endpoint-positivity assumptions, and conditional
left-truncation measure API for discrete lifetimes subject to random left-truncation.

## Main declarations

- **Supports and trapezoid**: `xSupport`, `ySupport`, `yTestSupport`, `trapezoid`, with membership,
  cardinality, and inclusion lemmas (`mem_xSupport`, `mem_ySupport`, `mem_yTestSupport`,
  `mem_trapezoid`, `card_xSupport`, `card_ySupport`, `card_yTestSupport`,
  `ySupport_subset_xSupport`).
- **Population quantities**: `pmfX`, `pmfY`, `cdfX`, `survX`, `tailX`, `cdfY`, `truncEvent`,
  `truncProb`, `leftTruncLaw`, `jointCondPmf`, `margXCondPmf`, `margYCondPmf`, `atRiskProb`,
  `jointAtRiskProb`, `crossHazardProb`, `crossRevHazardProb`, `hazardRate`, `revHazardRate`.
- **Standing assumptions**: `IsLeftTruncSupport`, `isLeftTruncSupport_iff`, and support/positivity
  lemmas (`IsLeftTruncSupport.add_one_le_omega`, `IsLeftTruncSupport.sum_pmfX`,
  `IsLeftTruncSupport.sum_pmfY`, `IsLeftTruncSupport.pmfX_eq_zero_of_notMem`,
  `IsLeftTruncSupport.pmfY_eq_zero_of_notMem`, `IsLeftTruncSupport.measureReal_eq_sum_pmfX`,
  `IsLeftTruncSupport.measureReal_eq_sum_pmfY`, `IsLeftTruncSupport.tailX_pos`,
  `IsLeftTruncSupport.cdfY_pos`, `IsLeftTruncSupport.cdfY_pos_of_mem_xSupport`,
  `IsLeftTruncSupport.tailX_pos_of_mem_ySupport`).
- **Truncation law properties**: `truncProb_pos`, `truncEvent_measure_ne_zero`,
  `isProbabilityMeasure_leftTruncLaw`, `leftTruncLaw_apply_real`,
  `leftTruncLaw_trapezoid_compl_eq_zero`, and `leftTruncLaw_ae_mem_trapezoid`.

## Source correspondence

- `arXiv:2108.04854`, Section 1 (``): discrete finite timelines
  `{\Delta + 1, ..., \omega}` and `{\Delta + 1, ..., \Delta + m}` with `\Delta + m \le \omega`.
- `arXiv:2108.04854`, Section 2 (``): standing positivity assumptions, trapezoid
  `A` (``), conditional law `H_*` and pmf `h_*`
  (``), marginals `f_*`, `g_*`, at-risk probability `C(x)`
  (``), hazard rate `\lambda(x)` (``), and reverse hazard
  rate `\beta(y)` (``).
- `arXiv:2108.04854`, Section 3 (``) and Appendix B (``):
  joint at-risk probability `c(u, v)` (``) and cross probabilities `r(u, v)`
  (``) and `s(u, v)` (``).

## Formalization Notes

None.
-/

public section

open scoped ENNReal
open MeasureTheory Set

namespace Papers.arxiv_2108_04854

/-! ### Supports and trapezoid -/

/-- The finite integer support `{\Delta + 1, ..., \omega}` of the lifetime variable `X`. -/
def xSupport (Δ ω : ℕ) : Finset ℕ :=
  Finset.Icc (Δ + 1) ω

/-- The finite integer support `{\Delta + 1, ..., \Delta + m}` of the truncation variable `Y`. -/
def ySupport (Δ m : ℕ) : Finset ℕ :=
  Finset.Icc (Δ + 1) (Δ + m)

/-- The non-degenerate test support `{\Delta + 2, ..., \Delta + m}` obtained by dropping the
left endpoint `\Delta + 1` where `\beta(\Delta + 1) = 1`. -/
def yTestSupport (Δ m : ℕ) : Finset ℕ :=
  Finset.Icc (Δ + 2) (Δ + m)

/-- The discrete trapezoid `A = {(u, v) : u \in xSupport \Delta \omega,
v \in ySupport \Delta m, v \le u}` supporting the left-truncated joint law `H_*`. -/
def trapezoid (Δ m ω : ℕ) : Finset (ℕ × ℕ) :=
  (xSupport Δ ω ×ˢ ySupport Δ m).filter fun p ↦ p.2 ≤ p.1

lemma xSupport_def (Δ ω : ℕ) : xSupport Δ ω = Finset.Icc (Δ + 1) ω := by rfl
lemma ySupport_def (Δ m : ℕ) : ySupport Δ m = Finset.Icc (Δ + 1) (Δ + m) := by rfl
lemma yTestSupport_def (Δ m : ℕ) : yTestSupport Δ m = Finset.Icc (Δ + 2) (Δ + m) := by rfl
lemma trapezoid_def (Δ m ω : ℕ) :
    trapezoid Δ m ω = (xSupport Δ ω ×ˢ ySupport Δ m).filter fun p ↦ p.2 ≤ p.1 := by rfl

@[simp, grind =]
lemma mem_xSupport {Δ ω x : ℕ} : x ∈ xSupport Δ ω ↔ Δ + 1 ≤ x ∧ x ≤ ω := by
  simp [xSupport]

@[simp, grind =]
lemma mem_ySupport {Δ m y : ℕ} : y ∈ ySupport Δ m ↔ Δ + 1 ≤ y ∧ y ≤ Δ + m := by
  simp [ySupport]

@[simp, grind =]
lemma mem_yTestSupport {Δ m y : ℕ} : y ∈ yTestSupport Δ m ↔ Δ + 2 ≤ y ∧ y ≤ Δ + m := by
  simp [yTestSupport]

@[simp, grind =]
lemma mem_trapezoid {Δ m ω : ℕ} {p : ℕ × ℕ} :
    p ∈ trapezoid Δ m ω ↔ (Δ + 1 ≤ p.1 ∧ p.1 ≤ ω) ∧ (Δ + 1 ≤ p.2 ∧ p.2 ≤ Δ + m) ∧ p.2 ≤ p.1 := by
  simp [trapezoid, and_assoc]

/-- Cardinality of the lifetime support `xSupport Δ ω`. -/
@[simp]
lemma card_xSupport (Δ ω : ℕ) : (xSupport Δ ω).card = ω - Δ := by
  simp [xSupport, Nat.card_Icc]

/-- Cardinality of the truncation support `ySupport Δ m`. -/
@[simp]
lemma card_ySupport (Δ m : ℕ) : (ySupport Δ m).card = m := by
  simp only [ySupport, Nat.card_Icc]
  omega

/-- Cardinality of the non-degenerate test support `yTestSupport Δ m`. -/
@[simp]
lemma card_yTestSupport (Δ m : ℕ) : (yTestSupport Δ m).card = m - 1 := by
  simp only [yTestSupport, Nat.card_Icc]
  omega

/-- Every point of `yTestSupport Δ m` lies in `ySupport Δ m`. -/
lemma yTestSupport_subset_ySupport (Δ m : ℕ) : yTestSupport Δ m ⊆ ySupport Δ m := by
  intro y hy
  simp only [mem_yTestSupport, mem_ySupport] at hy ⊢
  exact ⟨by omega, hy.2⟩

/-- When `Δ + m ≤ ω`, the support of `Y` is contained in the support of `X`. -/
lemma ySupport_subset_xSupport {Δ m ω : ℕ} (h : Δ + m ≤ ω) : ySupport Δ m ⊆ xSupport Δ ω := by
  intro y hy
  simp only [mem_ySupport, mem_xSupport] at hy ⊢
  exact ⟨hy.1, hy.2.trans h⟩

/-! ### Population quantities -/

/-- Probability mass function `f(u) = \Pr(X = u)` of the lifetime law `μX`. -/
noncomputable def pmfX (μX : Measure ℕ) (u : ℕ) : ℝ := μX.real {u}

/-- Probability mass function `g(v) = \Pr(Y = v)` of the truncation law `μY`. -/
noncomputable def pmfY (μY : Measure ℕ) (v : ℕ) : ℝ := μY.real {v}

/-- Cumulative distribution function `F(x) = \Pr(X \le x)` of the lifetime law `μX`. -/
noncomputable def cdfX (μX : Measure ℕ) (x : ℕ) : ℝ := μX.real (Set.Iic x)

/-- Survival function `S(x) = \Pr(X > x)` of the lifetime law `μX`. -/
noncomputable def survX (μX : Measure ℕ) (x : ℕ) : ℝ := μX.real (Set.Ioi x)

/-- Upper tail probability `\Pr(X \ge x)` of the lifetime law `μX`. -/
noncomputable def tailX (μX : Measure ℕ) (x : ℕ) : ℝ := μX.real (Set.Ici x)

/-- Cumulative distribution function `G(y) = \Pr(Y \le y)` of the truncation law `μY`. -/
noncomputable def cdfY (μY : Measure ℕ) (y : ℕ) : ℝ := μY.real (Set.Iic y)

/-- The observability (non-truncation) event `{(u, v) \in \mathbb{N}^2 : v \le u}`. -/
def truncEvent : Set (ℕ × ℕ) := {p | p.2 ≤ p.1}

/-- The non-truncation probability `\alpha = \Pr(Y \le X)` under `μX \otimes μY`. -/
noncomputable def truncProb (μX μY : Measure ℕ) : ℝ := (μX.prod μY).real truncEvent

/-- The conditional joint distribution `H_* = \mathcal{L}((X, Y) \mid Y \le X)`. -/
noncomputable def leftTruncLaw (μX μY : Measure ℕ) : Measure (ℕ × ℕ) :=
  ProbabilityTheory.cond (μX.prod μY) truncEvent

/-- Joint conditional probability mass function `h_*(u, v) = \Pr(X = u, Y = v \mid Y \le X)`. -/
noncomputable def jointCondPmf (μX μY : Measure ℕ) (u v : ℕ) : ℝ :=
  (leftTruncLaw μX μY).real {(u, v)}

/-- First conditional marginal pmf `f_*(u) = \Pr(X = u \mid Y \le X)`. -/
noncomputable def margXCondPmf (μX μY : Measure ℕ) (u : ℕ) : ℝ :=
  (leftTruncLaw μX μY).real {p | p.1 = u}

/-- Second conditional marginal pmf `g_*(v) = \Pr(Y = v \mid Y \le X)`. -/
noncomputable def margYCondPmf (μX μY : Measure ℕ) (v : ℕ) : ℝ :=
  (leftTruncLaw μX μY).real {p | p.2 = v}

/-- The at-risk probability `C(x) = \Pr(Y \le x \le X \mid Y \le X)`. -/
noncomputable def atRiskProb (μX μY : Measure ℕ) (x : ℕ) : ℝ :=
  (leftTruncLaw μX μY).real {p | p.2 ≤ x ∧ x ≤ p.1}

/-- The joint at-risk probability `c(u, v) = \Pr(Y \le u \le X, Y \le v \le X \mid Y \le X)`. -/
noncomputable def jointAtRiskProb (μX μY : Measure ℕ) (u v : ℕ) : ℝ :=
  (leftTruncLaw μX μY).real {p | p.2 ≤ u ∧ u ≤ p.1 ∧ p.2 ≤ v ∧ v ≤ p.1}

/-- The cross probability `r(u, v) = \Pr(X = \max(u, v), Y \le \min(u, v) \mid Y \le X)`. -/
noncomputable def crossHazardProb (μX μY : Measure ℕ) (u v : ℕ) : ℝ :=
  (leftTruncLaw μX μY).real {p | p.1 = max u v ∧ p.2 ≤ min u v}

/-- The reverse cross probability `s(u, v) = \Pr(Y = \min(u, v), \max(u, v) \le X \mid Y \le X)`. -/
noncomputable def crossRevHazardProb (μX μY : Measure ℕ) (u v : ℕ) : ℝ :=
  (leftTruncLaw μX μY).real {p | p.2 = min u v ∧ max u v ≤ p.1}

/-- The discrete hazard rate `\lambda(x) = \Pr(X = x) / \Pr(X \ge x)`. -/
noncomputable def hazardRate (μX : Measure ℕ) (x : ℕ) : ℝ := pmfX μX x / tailX μX x

/-- The discrete reverse hazard rate `\beta(y) = \Pr(Y = y) / \Pr(Y \le y)`. -/
noncomputable def revHazardRate (μY : Measure ℕ) (y : ℕ) : ℝ := pmfY μY y / cdfY μY y

lemma pmfX_def (μX : Measure ℕ) (u : ℕ) : pmfX μX u = μX.real {u} := by rfl
lemma pmfY_def (μY : Measure ℕ) (v : ℕ) : pmfY μY v = μY.real {v} := by rfl
lemma cdfX_def (μX : Measure ℕ) (x : ℕ) : cdfX μX x = μX.real (Set.Iic x) := by rfl
lemma survX_def (μX : Measure ℕ) (x : ℕ) : survX μX x = μX.real (Set.Ioi x) := by rfl
lemma tailX_def (μX : Measure ℕ) (x : ℕ) : tailX μX x = μX.real (Set.Ici x) := by rfl
lemma cdfY_def (μY : Measure ℕ) (y : ℕ) : cdfY μY y = μY.real (Set.Iic y) := by rfl
lemma truncEvent_def : truncEvent = {p : ℕ × ℕ | p.2 ≤ p.1} := by rfl

@[simp, grind =]
lemma mem_truncEvent {p : ℕ × ℕ} : p ∈ truncEvent ↔ p.2 ≤ p.1 := by
  simp [truncEvent]

lemma truncProb_def (μX μY : Measure ℕ) : truncProb μX μY = (μX.prod μY).real truncEvent := by rfl
lemma leftTruncLaw_def (μX μY : Measure ℕ) :
    leftTruncLaw μX μY = ProbabilityTheory.cond (μX.prod μY) truncEvent := by rfl
lemma jointCondPmf_def (μX μY : Measure ℕ) (u v : ℕ) :
    jointCondPmf μX μY u v = (leftTruncLaw μX μY).real {(u, v)} := by rfl
lemma margXCondPmf_def (μX μY : Measure ℕ) (u : ℕ) :
    margXCondPmf μX μY u = (leftTruncLaw μX μY).real {p | p.1 = u} := by rfl
lemma margYCondPmf_def (μX μY : Measure ℕ) (v : ℕ) :
    margYCondPmf μX μY v = (leftTruncLaw μX μY).real {p | p.2 = v} := by rfl
lemma atRiskProb_def (μX μY : Measure ℕ) (x : ℕ) :
    atRiskProb μX μY x = (leftTruncLaw μX μY).real {p | p.2 ≤ x ∧ x ≤ p.1} := by rfl
lemma jointAtRiskProb_def (μX μY : Measure ℕ) (u v : ℕ) :
    jointAtRiskProb μX μY u v =
      (leftTruncLaw μX μY).real {p | p.2 ≤ u ∧ u ≤ p.1 ∧ p.2 ≤ v ∧ v ≤ p.1} := by rfl
lemma crossHazardProb_def (μX μY : Measure ℕ) (u v : ℕ) :
    crossHazardProb μX μY u v =
      (leftTruncLaw μX μY).real {p | p.1 = max u v ∧ p.2 ≤ min u v} := by rfl
lemma crossRevHazardProb_def (μX μY : Measure ℕ) (u v : ℕ) :
    crossRevHazardProb μX μY u v =
      (leftTruncLaw μX μY).real {p | p.2 = min u v ∧ max u v ≤ p.1} := by rfl
lemma hazardRate_def (μX : Measure ℕ) (x : ℕ) :
    hazardRate μX x = pmfX μX x / tailX μX x := by rfl
lemma revHazardRate_def (μY : Measure ℕ) (y : ℕ) :
    revHazardRate μY y = pmfY μY y / cdfY μY y := by rfl

/-! ### Standing support assumptions -/

/-- Standing support and endpoint-positivity assumptions for discrete random left-truncation:
`X` is supported on `{\Delta + 1, ..., \omega}`, `Y` is supported on
`{\Delta + 1, ..., \Delta + m}` with `0 < m` and `\Delta + m \le \omega`, and both endpoints of
each support have strictly positive probability mass. -/
structure IsLeftTruncSupport (Δ m ω : ℕ) (μX μY : Measure ℕ) : Prop where
  /-- The truncation support has at least one point. -/
  hm_pos : 0 < m
  /-- The upper endpoint of `Y` does not exceed the upper endpoint of `X`. -/
  hm_le : Δ + m ≤ ω
  /-- `μX` assigns zero mass outside `xSupport Δ ω`. -/
  hX_supp : μX (xSupport Δ ω : Set ℕ)ᶜ = 0
  /-- `μY` assigns zero mass outside `ySupport Δ m`. -/
  hY_supp : μY (ySupport Δ m : Set ℕ)ᶜ = 0
  /-- The lower endpoint `Δ + 1` of `X` has strictly positive mass. -/
  hX_bot_pos : 0 < μX.real {Δ + 1}
  /-- The upper endpoint `ω` of `X` has strictly positive mass. -/
  hX_top_pos : 0 < μX.real {ω}
  /-- The lower endpoint `Δ + 1` of `Y` has strictly positive mass. -/
  hY_bot_pos : 0 < μY.real {Δ + 1}
  /-- The upper endpoint `Δ + m` of `Y` has strictly positive mass. -/
  hY_top_pos : 0 < μY.real {Δ + m}

@[simp, grind =]
lemma isLeftTruncSupport_iff {Δ m ω : ℕ} {μX μY : Measure ℕ} :
    IsLeftTruncSupport Δ m ω μX μY ↔
      0 < m ∧ Δ + m ≤ ω ∧ μX (xSupport Δ ω : Set ℕ)ᶜ = 0 ∧ μY (ySupport Δ m : Set ℕ)ᶜ = 0 ∧
        0 < μX.real {Δ + 1} ∧ 0 < μX.real {ω} ∧ 0 < μY.real {Δ + 1} ∧ 0 < μY.real {Δ + m} := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

private lemma measureReal_eq_sum_singleton_of_compl_eq_zero {μ : Measure ℕ} [IsFiniteMeasure μ]
    {A : Finset ℕ} (hA : μ (A : Set ℕ)ᶜ = 0) (s : Set ℕ) :
    μ.real s = ∑ u ∈ A, s.indicator (fun k ↦ μ.real {k}) u := by
  classical
  have hdiff : s \ (s ∩ (A : Set ℕ)) ⊆ (A : Set ℕ)ᶜ := fun _ hx hmem ↦ hx.2 ⟨hx.1, hmem⟩
  have hnull : μ.real (s \ (s ∩ (A : Set ℕ))) = 0 := by
    rw [Measure.real, measure_mono_null hdiff hA, ENNReal.toReal_zero]
  rw [← measureReal_eq_measureReal_of_null_sdiff Set.inter_subset_left hnull]
  have hfin : (s ∩ (A : Set ℕ)) = ((A.filter (· ∈ s) : Finset ℕ) : Set ℕ) := by
    ext x
    simp [and_comm]
  rw [hfin, ← sum_measureReal_singleton, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ s <;> simp [hu]

namespace IsLeftTruncSupport

lemma add_one_le_omega {Δ m ω : ℕ} {μX μY : Measure ℕ} (h : IsLeftTruncSupport Δ m ω μX μY) :
    Δ + 1 ≤ ω := by
  have := h.hm_pos
  have := h.hm_le
  omega

lemma pmfX_eq_zero_of_notMem {Δ m ω : ℕ} {μX μY : Measure ℕ}
    (h : IsLeftTruncSupport Δ m ω μX μY) {u : ℕ} (hu : u ∉ xSupport Δ ω) :
    pmfX μX u = 0 := by
  have hsub : ({u} : Set ℕ) ⊆ (xSupport Δ ω : Set ℕ)ᶜ := by
    simpa [Set.singleton_subset_iff] using hu
  rw [pmfX_def, Measure.real, measure_mono_null hsub h.hX_supp, ENNReal.toReal_zero]

lemma pmfY_eq_zero_of_notMem {Δ m ω : ℕ} {μX μY : Measure ℕ}
    (h : IsLeftTruncSupport Δ m ω μX μY) {v : ℕ} (hv : v ∉ ySupport Δ m) :
    pmfY μY v = 0 := by
  have hsub : ({v} : Set ℕ) ⊆ (ySupport Δ m : Set ℕ)ᶜ := by
    simpa [Set.singleton_subset_iff] using hv
  rw [pmfY_def, Measure.real, measure_mono_null hsub h.hY_supp, ENNReal.toReal_zero]

lemma measureReal_eq_sum_pmfX {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsFiniteMeasure μX]
    (h : IsLeftTruncSupport Δ m ω μX μY) (s : Set ℕ) :
    μX.real s = ∑ u ∈ xSupport Δ ω, s.indicator (pmfX μX) u :=
  measureReal_eq_sum_singleton_of_compl_eq_zero h.hX_supp s

lemma measureReal_eq_sum_pmfY {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsFiniteMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) (s : Set ℕ) :
    μY.real s = ∑ v ∈ ySupport Δ m, s.indicator (pmfY μY) v :=
  measureReal_eq_sum_singleton_of_compl_eq_zero h.hY_supp s

lemma sum_pmfX {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsProbabilityMeasure μX]
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    ∑ u ∈ xSupport Δ ω, pmfX μX u = 1 := by
  have := h.measureReal_eq_sum_pmfX Set.univ
  simpa using this.symm

lemma sum_pmfY {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsProbabilityMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    ∑ v ∈ ySupport Δ m, pmfY μY v = 1 := by
  have := h.measureReal_eq_sum_pmfY Set.univ
  simpa using this.symm

lemma tailX_pos {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsFiniteMeasure μX]
    (h : IsLeftTruncSupport Δ m ω μX μY) {x : ℕ} (hx : x ≤ ω) :
    0 < tailX μX x := by
  have hsub : ({ω} : Set ℕ) ⊆ Set.Ici x := by simpa [Set.singleton_subset_iff] using hx
  exact h.hX_top_pos.trans_le (measureReal_mono hsub)

lemma cdfY_pos {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsFiniteMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) {y : ℕ} (hy : Δ + 1 ≤ y) :
    0 < cdfY μY y := by
  have hsub : ({Δ + 1} : Set ℕ) ⊆ Set.Iic y := by simpa [Set.singleton_subset_iff] using hy
  exact h.hY_bot_pos.trans_le (measureReal_mono hsub)

lemma cdfY_pos_of_mem_xSupport {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsFiniteMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) {x : ℕ} (hx : x ∈ xSupport Δ ω) :
    0 < cdfY μY x :=
  h.cdfY_pos (mem_xSupport.mp hx).1

lemma tailX_pos_of_mem_ySupport {Δ m ω : ℕ} {μX μY : Measure ℕ} [IsFiniteMeasure μX]
    (h : IsLeftTruncSupport Δ m ω μX μY) {y : ℕ} (hy : y ∈ ySupport Δ m) :
    0 < tailX μX y :=
  h.tailX_pos ((mem_ySupport.mp hy).2.trans h.hm_le)

end IsLeftTruncSupport

/-! ### Truncation law properties -/

/-- Under the standing support assumptions, the non-truncation probability `\Pr(Y \le X)` is
strictly positive (bounded below by `\Pr(X = \omega)\Pr(Y = \Delta + 1)`). -/
lemma truncProb_pos {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    0 < truncProb μX μY := by
  have hle : Δ + 1 ≤ ω := h.add_one_le_omega
  have hsub : ({ω} : Set ℕ) ×ˢ ({Δ + 1} : Set ℕ) ⊆ truncEvent := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    simp only [Set.mem_singleton_iff] at hu hv
    simpa [truncEvent_def, hu, hv] using hle
  have hprod_pos : 0 < (μX.prod μY).real (({ω} : Set ℕ) ×ˢ ({Δ + 1} : Set ℕ)) := by
    rw [measureReal_prod_prod]
    exact mul_pos h.hX_top_pos h.hY_bot_pos
  exact hprod_pos.trans_le (measureReal_mono hsub)

/-- Under the standing support assumptions, the non-truncation event has nonzero product measure. -/
lemma truncEvent_measure_ne_zero {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    (μX.prod μY) truncEvent ≠ 0 :=
  (measureReal_ne_zero_iff (measure_ne_top _ _)).mp (truncProb_pos h).ne'

/-- Under the standing support assumptions, `leftTruncLaw μX μY` is a probability measure. -/
lemma isProbabilityMeasure_leftTruncLaw {Δ m ω : ℕ} {μX μY : Measure ℕ}
    [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    IsProbabilityMeasure (leftTruncLaw μX μY) :=
  ProbabilityTheory.cond_isProbabilityMeasure (truncEvent_measure_ne_zero h)

/-- Real-valued measure evaluation formula for the left-truncated conditional law `H_*`. -/
lemma leftTruncLaw_apply_real {μX μY : Measure ℕ} (s : Set (ℕ × ℕ)) :
    (leftTruncLaw μX μY).real s =
      (μX.prod μY).real (truncEvent ∩ s) / truncProb μX μY := by
  have hms : MeasurableSet truncEvent := .of_discrete
  rw [leftTruncLaw_def, truncProb_def, Measure.real, Measure.real, Measure.real,
    ProbabilityTheory.cond_apply hms, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]

/-- Under the standing support assumptions, `leftTruncLaw μX μY` assigns zero mass to the
complement of the discrete trapezoid `trapezoid Δ m ω`. -/
lemma leftTruncLaw_trapezoid_compl_eq_zero {Δ m ω : ℕ} {μX μY : Measure ℕ} [SFinite μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    leftTruncLaw μX μY (trapezoid Δ m ω : Set (ℕ × ℕ))ᶜ = 0 := by
  have hms : MeasurableSet truncEvent := .of_discrete
  rw [leftTruncLaw_def, ProbabilityTheory.cond_apply hms]
  have hsub : truncEvent ∩ (trapezoid Δ m ω : Set (ℕ × ℕ))ᶜ ⊆
      ((xSupport Δ ω : Set ℕ)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (ySupport Δ m : Set ℕ)ᶜ) := by
    rintro ⟨u, v⟩ ⟨hvu, hnot⟩
    rw [mem_truncEvent] at hvu
    by_cases hu : u ∈ xSupport Δ ω
    · right
      refine ⟨Set.mem_univ u, fun hv ↦ hnot ?_⟩
      simp only [Finset.mem_coe, mem_trapezoid, mem_xSupport, mem_ySupport] at hu hv ⊢
      exact ⟨hu, hv, hvu⟩
    · left
      exact ⟨hu, Set.mem_univ v⟩
  have hnull1 : (μX.prod μY) ((xSupport Δ ω : Set ℕ)ᶜ ×ˢ Set.univ) = 0 := by
    rw [Measure.prod_prod, h.hX_supp, zero_mul]
  have hnull2 : (μX.prod μY) (Set.univ ×ˢ (ySupport Δ m : Set ℕ)ᶜ) = 0 := by
    rw [Measure.prod_prod, h.hY_supp, mul_zero]
  have hnull : (μX.prod μY) (truncEvent ∩ (trapezoid Δ m ω : Set (ℕ × ℕ))ᶜ) = 0 :=
    measure_mono_null hsub (measure_union_null hnull1 hnull2)
  simp [hnull]

/-- Under the standing support assumptions, a draw from `leftTruncLaw μX μY` lies in the discrete
trapezoid `trapezoid Δ m ω` almost surely. -/
lemma leftTruncLaw_ae_mem_trapezoid {Δ m ω : ℕ} {μX μY : Measure ℕ} [SFinite μY]
    (h : IsLeftTruncSupport Δ m ω μX μY) :
    ∀ᵐ p ∂leftTruncLaw μX μY, p ∈ trapezoid Δ m ω := by
  rw [ae_iff]
  exact leftTruncLaw_trapezoid_compl_eq_zero h

end Papers.arxiv_2108_04854
