module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Wörz, Jan-Hendrik Lorenz, "Evidence
   for Long-Tails in SLS Algorithms", arXiv:2107.00378, https://arxiv.org/abs/2107.00378.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Density
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi
public import TauCeti.Probability.Distributions.LogNormal.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Cdf
import TauCeti.Probability.Cdf.Density
import TauCeti.Probability.Density

/-!
# Core Definitions for Long-Tailed Runtime Distributions and Restarts

This module formalizes the foundational probability-theoretic definitions from
Florian Wörz and Jan-Hendrik Lorenz, *Evidence for Long-Tails in SLS Algorithms*
(`arXiv:2107.00378`), Sections 2, 4, and 5, under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2107_00378.restartedRuntime`,
  `Papers.arxiv_2107_00378.expectedRuntime`,
  `Papers.arxiv_2107_00378.expectedRestartedRuntime`,
  `Papers.arxiv_2107_00378.RestartsUseful`,
  `Papers.arxiv_2107_00378.RestartsUsefulRV` (Definition ``,
  `main.tex:304-319`): the restarted runtime random variable `X_t` on the i.i.d. product
  space `ℕ → ℝ`, its expected runtime in `ℝ≥0∞`, and usefulness of fixed-cutoff restarts.
* `Papers.arxiv_2107_00378.IsRealPDF`, `Papers.arxiv_2107_00378.survivalFunction`,
  `Papers.arxiv_2107_00378.empiricalCDF`, `Papers.arxiv_2107_00378.empiricalSurvival`
  (Definition ``, `main.tex:322-342`; empirical CDF, `main.tex:352-360`;
  survival function, `main.tex:717`): real probability density functions, survival functions, and
  empirical distribution / survival functions, together with canonical bridges to Mathlib's
  `ProbabilityTheory.cdf`, `MeasureTheory.HasPDF`, and TauCeti's `Measure.quantile`.
* `Papers.arxiv_2107_00378.threeParamLogNormalMeasure`,
  `Papers.arxiv_2107_00378.IsThreeParamLogNormal` (`main.tex:345-349`): the three-parameter
  lognormal distribution with shape `σ = √v`, scale `m`, and location `γ > 0`.
* `Papers.arxiv_2107_00378.IsLongTailed`, `Papers.arxiv_2107_00378.IsLongTailedRV`
  (Definition ``, `main.tex:933-941`): long-tailed distributions.
* `Papers.arxiv_2107_00378.hazardRate` (Definition ``,
  `main.tex:1036-1043`): the hazard rate function `f(t) / (1 - F(t))`.
* `Papers.arxiv_2107_00378.restartRatio`, `Papers.arxiv_2107_00378.restartRatioReal`
  (Theorem ``, `main.tex:965-972`): the restart functional `R(p, X)` in
  `ℝ≥0∞` (covering both finite and infinite expectations) and in `ℝ`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2107_00378

/-! ### Restarted Runtime Process and Usefulness of Restarts -/

/-- The event that run `n` is the first independent trial finishing within cutoff time `t`. -/
def firstSuccessEvent (t : ℝ) (n : ℕ) : Set (ℕ → ℝ) :=
  {ω | (∀ k < n, t < ω k) ∧ ω n ≤ t}

/-- Membership characterization for `firstSuccessEvent`. -/
theorem mem_firstSuccessEvent_iff {t : ℝ} {n : ℕ} {ω : ℕ → ℝ} :
    ω ∈ firstSuccessEvent t n ↔ (∀ k < n, t < ω k) ∧ ω n ≤ t := by
  rfl

/-- Every `firstSuccessEvent t n` is measurable in the product σ-algebra on `ℕ → ℝ`. -/
@[measurability]
theorem measurableSet_firstSuccessEvent (t : ℝ) (n : ℕ) :
    MeasurableSet (firstSuccessEvent t n) := by
  have heq : firstSuccessEvent t n =
      (⋂ k ∈ Finset.range n, (fun ω : ℕ → ℝ ↦ ω k) ⁻¹' Ioi t) ∩
        ((fun ω : ℕ → ℝ ↦ ω n) ⁻¹' Iic t) := by
    ext ω
    simp [firstSuccessEvent, Finset.mem_range]
  rw [heq]
  refine (Finset.measurableSet_biInter _ fun k _ ↦ ?_).inter ?_
  · exact measurableSet_Ioi.preimage (measurable_pi_apply k)
  · exact measurableSet_Iic.preimage (measurable_pi_apply n)

/-- Distinct first-success events are pairwise disjoint. -/
theorem pairwise_disjoint_firstSuccessEvent (t : ℝ) :
    Pairwise (Function.onFun Disjoint (firstSuccessEvent t)) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro ω hm hn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · exact not_lt_of_ge hm.2 (hn.1 m hlt)
  · exact not_lt_of_ge hn.2 (hm.1 n hgt)

/-- The union of `firstSuccessEvent t n` is the set of sequences having some trial `≤ t`. -/
theorem iUnion_firstSuccessEvent (t : ℝ) :
    (⋃ n : ℕ, firstSuccessEvent t n) = {ω : ℕ → ℝ | ∃ n : ℕ, ω n ≤ t} := by
  classical
  ext ω
  simp only [mem_iUnion, Set.mem_ofPred_eq, firstSuccessEvent]
  constructor
  · rintro ⟨n, _, hn⟩
    exact ⟨n, hn⟩
  · intro h
    exact ⟨Nat.find h, fun k hk ↦ not_le.mp (Nat.find_min h hk), Nat.find_spec h⟩

/-- The runtime `X_t` of an algorithm restarted after cutoff time `t` on a sequence `ω : ℕ → ℝ`
of independent trial runtimes (Definition ``, `main.tex:304-319`).
If trial `n` is the first trial with `ω n ≤ t`, the total elapsed runtime is `n * t + ω n`;
if no trial finishes within time `t`, the runtime is `∞`. -/
def restartedRuntime (t : ℝ) (ω : ℕ → ℝ) : ℝ≥0∞ :=
  let _ := Classical.dec (∃ n : ℕ, ω n ≤ t)
  if h : ∃ n : ℕ, ω n ≤ t then
    (Nat.find h : ℝ≥0∞) * ENNReal.ofReal t + ENNReal.ofReal (ω (Nat.find h))
  else
    ⊤

/-- On `firstSuccessEvent t n`, `restartedRuntime t ω` equals `n * t + ω n`. -/
theorem restartedRuntime_eq_of_mem_firstSuccessEvent {t : ℝ} {n : ℕ} {ω : ℕ → ℝ}
    (hω : ω ∈ firstSuccessEvent t n) :
    restartedRuntime t ω = (n : ℝ≥0∞) * ENNReal.ofReal t + ENNReal.ofReal (ω n) := by
  classical
  have hex : ∃ k : ℕ, ω k ≤ t := ⟨n, hω.2⟩
  have hfind : Nat.find hex = n := by
    refine le_antisymm (Nat.find_min' hex hω.2) ?_
    by_contra hlt
    exact not_lt_of_ge (Nat.find_spec hex) (hω.1 _ (not_le.mp hlt))
  simp [restartedRuntime, hex, hfind]

/-- When no trial finishes within cutoff `t`, `restartedRuntime t ω = ⊤`. -/
theorem restartedRuntime_eq_top_of_forall_gt {t : ℝ} {ω : ℕ → ℝ} (hω : ∀ n : ℕ, t < ω n) :
    restartedRuntime t ω = ⊤ := by
  classical
  have hnot : ¬ ∃ n : ℕ, ω n ≤ t := fun ⟨n, hn⟩ ↦ not_lt_of_ge hn (hω n)
  simp [restartedRuntime, hnot]

/-- The restarted runtime random variable `restartedRuntime t` is measurable. -/
@[fun_prop]
theorem measurable_restartedRuntime (t : ℝ) : Measurable (restartedRuntime t) := by
  have heq : restartedRuntime t = fun ω ↦
      (∑' n : ℕ, (firstSuccessEvent t n).indicator
        (fun ω ↦ (n : ℝ≥0∞) * ENNReal.ofReal t + ENNReal.ofReal (ω n)) ω) +
      (⋃ n : ℕ, firstSuccessEvent t n)ᶜ.indicator (fun _ ↦ (⊤ : ℝ≥0∞)) ω := by
    ext ω
    by_cases hmem : ω ∈ ⋃ n : ℕ, firstSuccessEvent t n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
      have htsum : (∑' k : ℕ, (firstSuccessEvent t k).indicator
          (fun ω ↦ (k : ℝ≥0∞) * ENNReal.ofReal t + ENNReal.ofReal (ω k)) ω) =
          (n : ℝ≥0∞) * ENNReal.ofReal t + ENNReal.ofReal (ω n) := by
        rw [tsum_eq_single n]
        · simp [indicator_of_mem hn]
        · intro k hkn
          have hnot : ω ∉ firstSuccessEvent t k :=
            Set.disjoint_left.mp (pairwise_disjoint_firstSuccessEvent t hkn.symm) hn
          simp [indicator_of_notMem hnot]
      rw [htsum, indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), add_zero,
        restartedRuntime_eq_of_mem_firstSuccessEvent hn]
    · have hnot : ∀ k : ℕ, ω ∉ firstSuccessEvent t k := by
        intro k hk
        exact hmem (mem_iUnion.mpr ⟨k, hk⟩)
      have hgt : ∀ k : ℕ, t < ω k := by
        rw [iUnion_firstSuccessEvent] at hmem
        intro k
        by_contra hle
        exact hmem ⟨k, not_lt.mp hle⟩
      have htsum : (∑' k : ℕ, (firstSuccessEvent t k).indicator
          (fun ω ↦ (k : ℝ≥0∞) * ENNReal.ofReal t + ENNReal.ofReal (ω k)) ω) = 0 := by
        simp [indicator_of_notMem (hnot _)]
      rw [htsum, zero_add, indicator_of_mem hmem, restartedRuntime_eq_top_of_forall_gt hgt]
  rw [heq]
  refine Measurable.add ?_ ?_
  · have hsup : (fun ω : ℕ → ℝ ↦ ∑' n : ℕ, (firstSuccessEvent t n).indicator
        (fun ω ↦ (n : ℝ≥0∞) * ENNReal.ofReal t + ENNReal.ofReal (ω n)) ω) =
        fun ω ↦ ⨆ N : ℕ, ∑ n ∈ Finset.range N, (firstSuccessEvent t n).indicator
          (fun ω ↦ (n : ℝ≥0∞) * ENNReal.ofReal t + ENNReal.ofReal (ω n)) ω := by
      ext ω
      exact ENNReal.tsum_eq_iSup_nat
    rw [hsup]
    refine Measurable.iSup fun N ↦ Finset.measurable_sum (Finset.range N) fun n _ ↦ ?_
    refine Measurable.indicator ?_ (measurableSet_firstSuccessEvent t n)
    exact measurable_const.add (ENNReal.measurable_ofReal.comp (measurable_pi_apply n))
  · exact measurable_const.indicator
      (MeasurableSet.iUnion (measurableSet_firstSuccessEvent t)).compl

/-- The expected runtime `E[X]` of a nonnegative runtime distribution `μ` in `ℝ≥0∞`. -/
def expectedRuntime (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal x ∂μ

/-- Evaluation formula for `expectedRuntime`. -/
theorem expectedRuntime_eq_lintegral (μ : Measure ℝ) :
    expectedRuntime μ = ∫⁻ x, ENNReal.ofReal x ∂μ := by
  rfl

/-- The expected runtime `E[X_t]` of restarting independent trials from law `μ` after cutoff `t`. -/
def expectedRestartedRuntime (μ : Measure ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, restartedRuntime t ω ∂(Measure.infinitePi (fun _ : ℕ ↦ μ))

/-- Evaluation formula for `expectedRestartedRuntime`. -/
theorem expectedRestartedRuntime_eq_lintegral (μ : Measure ℝ) (t : ℝ) :
    expectedRestartedRuntime μ t =
      ∫⁻ ω, restartedRuntime t ω ∂(Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  rfl

/-- Restarts are *useful* for a runtime distribution `μ` if there exists a cutoff `t > 0`
strictly reducing the expected runtime: `E[X_t] < E[X]`
(Definition ``, `main.tex:304-319`). -/
def RestartsUseful (μ : Measure ℝ) : Prop :=
  ∃ t > 0, expectedRestartedRuntime μ t < expectedRuntime μ

/-- Characterization of `RestartsUseful` in terms of `expectedRestartedRuntime` and
`expectedRuntime`. -/
theorem restartsUseful_iff {μ : Measure ℝ} :
    RestartsUseful μ ↔ ∃ t > 0, expectedRestartedRuntime μ t < expectedRuntime μ := by
  rfl

/-- Random-variable form of `RestartsUseful`: restarts are useful for a runtime random variable
`X : Ω → ℝ` under probability measure `P`. -/
def RestartsUsefulRV {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  RestartsUseful (P.map X)

/-- Unfolding characterization of `RestartsUsefulRV`. -/
theorem restartsUsefulRV_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} :
    RestartsUsefulRV P X ↔ RestartsUseful (P.map X) := by
  rfl

/-- For a measurable random variable `X : Ω → ℝ`, `expectedRuntime (P.map X)` equals the
Lebesgue integral of `ENNReal.ofReal ∘ X` under `P`. -/
theorem expectedRuntime_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X P) :
    expectedRuntime (P.map X) = ∫⁻ ω, ENNReal.ofReal (X ω) ∂P := by
  rw [expectedRuntime, lintegral_map' ENNReal.measurable_ofReal.aemeasurable hX]

/-- A probability measure supported on `(0, ∞)` has strictly positive expected runtime. -/
theorem expectedRuntime_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (hpos : ∀ᵐ x ∂μ, 0 < x) :
    0 < expectedRuntime μ := by
  rw [expectedRuntime, pos_iff_ne_zero]
  intro hzero
  rw [lintegral_eq_zero_iff ENNReal.measurable_ofReal] at hzero
  have hbot : ∀ᵐ x ∂μ, False := by
    filter_upwards [hpos, hzero] with x hx hzx
    exact (ENNReal.ofReal_pos.mpr hx).ne' hzx
  rw [ae_iff] at hbot
  simp [measure_univ] at hbot

/-- For an almost surely nonnegative probability measure `μ`, finite `expectedRuntime μ` is
equivalent to `Integrable id μ`. -/
theorem expectedRuntime_lt_top_iff_integrable {μ : Measure ℝ} (hnn : ∀ᵐ x ∂μ, 0 ≤ x) :
    expectedRuntime μ < ⊤ ↔ Integrable id μ := by
  rw [expectedRuntime]
  constructor
  · intro hlt
    refine ⟨aestronglyMeasurable_id, ?_⟩
    change HasFiniteIntegral (fun x : ℝ ↦ x) μ
    rw [hasFiniteIntegral_iff_ofReal hnn]
    exact hlt
  · intro hint
    have hfin : HasFiniteIntegral (fun x : ℝ ↦ x) μ := hint.hasFiniteIntegral
    exact (hasFiniteIntegral_iff_ofReal hnn).mp hfin

/-- For an integrable almost surely nonnegative measure `μ`, `expectedRuntime μ` equals
`ENNReal.ofReal (∫ x, x ∂μ)`. -/
theorem expectedRuntime_eq_ofReal_integral {μ : Measure ℝ} (hnn : ∀ᵐ x ∂μ, 0 ≤ x)
    (hint : Integrable id μ) :
    expectedRuntime μ = ENNReal.ofReal (∫ x, x ∂μ) := by
  rw [expectedRuntime]
  have h := ofReal_integral_eq_lintegral_ofReal hint hnn
  simpa only [id_eq] using h.symm

/-- For an integrable almost surely positive probability measure `μ`, its Bochner expectation is
strictly positive. -/
theorem integral_id_pos_of_ae_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) (hint : Integrable id μ) :
    0 < ∫ x, x ∂μ := by
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x := hpos.mono fun _ hx ↦ hx.le
  have hlt := expectedRuntime_pos hpos
  rw [expectedRuntime_eq_ofReal_integral hnn hint, ENNReal.ofReal_pos] at hlt
  exact hlt

/-! ### CDF, Quantile, Real PDF, Survival Function, and Empirical CDF -/

/-- A function `f : ℝ → ℝ` is a probability density function (pdf) of a real-valued law `μ`
(Definition ``, `main.tex:336-340`) if it is nonnegative, integrable,
and satisfies `cdf μ t = ∫ u in Iic t, f u` for every `t : ℝ`. -/
def IsRealPDF (μ : Measure ℝ) (f : ℝ → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ∀ t : ℝ, cdf μ t = ∫ u in Iic t, f u

/-- Unfolding characterization of `IsRealPDF`. -/
theorem isRealPDF_iff {μ : Measure ℝ} {f : ℝ → ℝ} :
    IsRealPDF μ f ↔
      (∀ x, 0 ≤ f x) ∧ Integrable f volume ∧ ∀ t : ℝ, cdf μ t = ∫ u in Iic t, f u := by
  rfl

/-- A real PDF is everywhere nonnegative. -/
theorem IsRealPDF.nonneg {μ : Measure ℝ} {f : ℝ → ℝ} (hf : IsRealPDF μ f) (x : ℝ) :
    0 ≤ f x :=
  hf.1 x

/-- A real PDF is integrable with respect to Lebesgue measure. -/
theorem IsRealPDF.integrable {μ : Measure ℝ} {f : ℝ → ℝ} (hf : IsRealPDF μ f) :
    Integrable f volume :=
  hf.2.1

/-- A real PDF integrates over `(-∞, t]` to `cdf μ t`. -/
theorem IsRealPDF.cdf_eq {μ : Measure ℝ} {f : ℝ → ℝ} (hf : IsRealPDF μ f) (t : ℝ) :
    cdf μ t = ∫ u in Iic t, f u :=
  hf.2.2 t

/-- Pushing forward an almost surely positive random variable yields an almost surely positive
distribution on `ℝ`. -/
theorem ae_pos_map_of_ae_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hpos : ∀ᵐ ω ∂P, 0 < X ω) :
    ∀ᵐ x ∂P.map X, 0 < x := by
  rw [ae_map_iff hX (measurableSet_Ioi (a := (0 : ℝ)))]
  exact hpos

/-- Bridge between Definition `` (`IsRealPDF`) and Lebesgue density
representation `μ = volume.withDensity (ENNReal.ofReal ∘ f)`. -/
theorem isRealPDF_iff_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_meas : AEMeasurable f volume) :
    IsRealPDF μ f ↔ μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) := by
  constructor
  · rintro ⟨_, hf_int, hcdf⟩
    set ν : Measure ℝ := volume.withDensity (fun t ↦ ENNReal.ofReal (f t))
    have hIic : ∀ t : ℝ, ν (Iic t) = μ (Iic t) := by
      intro t
      rw [withDensity_apply _ measurableSet_Iic,
        ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_nn),
        ← hcdf t, ofReal_cdf]
    have hν_prob : IsProbabilityMeasure ν := by
      constructor
      have htend_μ : Tendsto (fun n : ℕ ↦ μ (Iic (n : ℝ))) atTop (𝓝 (μ univ)) := by
        have hU : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
          ext x
          simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
          exact exists_nat_ge x
        rw [← hU]
        exact tendsto_measure_iUnion_atTop (monotone_nat_of_le_succ fun n ↦
          Iic_subset_Iic.mpr (by exact_mod_cast Nat.le_succ n))
      have htend_ν : Tendsto (fun n : ℕ ↦ ν (Iic (n : ℝ))) atTop (𝓝 (ν univ)) := by
        have hU : (⋃ n : ℕ, Iic (n : ℝ)) = univ := by
          ext x
          simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
          exact exists_nat_ge x
        rw [← hU]
        exact tendsto_measure_iUnion_atTop (monotone_nat_of_le_succ fun n ↦
          Iic_subset_Iic.mpr (by exact_mod_cast Nat.le_succ n))
      have hsame : (fun n : ℕ ↦ ν (Iic (n : ℝ))) = (fun n : ℕ ↦ μ (Iic (n : ℝ))) :=
        funext fun n ↦ hIic n
      rw [hsame] at htend_ν
      rw [tendsto_nhds_unique htend_ν htend_μ, measure_univ]
    exact (Measure.ext_of_Iic μ ν fun t ↦ (hIic t).symm)
  · intro hμ
    have hf_int : Integrable f volume :=
      integrable_of_eq_withDensity hμ hf_meas (ae_of_all _ hf_nn)
    refine ⟨hf_nn, hf_int, fun t ↦ ?_⟩
    rw [cdf_eq_real, hμ,
      measureReal_withDensity_ofReal (ae_of_all _ hf_nn) measurableSet_Iic hf_meas.restrict]

/-- Any `IsRealPDF` law `μ` equals `volume.withDensity (ENNReal.ofReal ∘ f)`. -/
theorem IsRealPDF.eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : IsRealPDF μ f) :
    μ = volume.withDensity (fun t ↦ ENNReal.ofReal (f t)) :=
  (isRealPDF_iff_eq_withDensity hf.1 hf.2.1.aemeasurable).mp hf

/-- Any `IsRealPDF` law is atomless. -/
theorem IsRealPDF.nullSingletonClass {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : IsRealPDF μ f) : NullSingletonClass μ := by
  rw [hf.eq_withDensity]
  infer_instance

/-- Any `IsRealPDF` law has continuous CDF. -/
theorem IsRealPDF.continuous_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hf : IsRealPDF μ f) : Continuous (cdf μ) := by
  have : NullSingletonClass μ := hf.nullSingletonClass
  exact Measure.continuous_cdf_of_noAtoms μ

/-- Any random variable whose law satisfies `IsRealPDF` has a Mathlib `HasPDF`. -/
theorem IsRealPDF.hasPDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    [IsProbabilityMeasure P] (hX : AEMeasurable X P) {f : ℝ → ℝ}
    (hf : IsRealPDF (P.map X) f) : HasPDF X P volume := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  exact hasPDF_of_hasLaw_withDensity (hf.2.1.aemeasurable.ennreal_ofReal)
    ⟨hX, hf.eq_withDensity⟩

/-- For a random variable `X : Ω → ℝ`, the Mathlib CDF of its law equals `P.real {ω | X ω ≤ t}`
(Definition ``, `main.tex:331`). -/
theorem cdf_map_eq_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (t : ℝ) :
    cdf (P.map X) t = P.real {ω | X ω ≤ t} := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [cdf_eq_real, Measure.real, Measure.map_apply_of_aemeasurable hX measurableSet_Iic]
  rfl

/-- The survival function `S(x) := 1 - F(x)` of a distribution `μ` (`main.tex:717`). -/
def survivalFunction (μ : Measure ℝ) (x : ℝ) : ℝ :=
  1 - cdf μ x

/-- Evaluation formula for `survivalFunction`. -/
theorem survivalFunction_eq_one_sub_cdf (μ : Measure ℝ) (x : ℝ) :
    survivalFunction μ x = 1 - cdf μ x := by
  rfl

/-- For a probability measure `μ`, `survivalFunction μ x = μ.real (Ioi x)`. -/
theorem survivalFunction_eq_measureReal_Ioi {μ : Measure ℝ} [IsProbabilityMeasure μ] (x : ℝ) :
    survivalFunction μ x = μ.real (Ioi x) := by
  rw [survivalFunction, cdf_eq_real, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

/-- For a random variable `X : Ω → ℝ`, `survivalFunction (P.map X) x = P.real {ω | x < X ω}`. -/
theorem survivalFunction_map_eq_prob_gt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (x : ℝ) :
    survivalFunction (P.map X) x = P.real {ω | x < X ω} := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  rw [survivalFunction_eq_measureReal_Ioi, Measure.real,
    Measure.map_apply_of_aemeasurable hX measurableSet_Ioi]
  rfl

/-- The survival function is nonnegative. -/
theorem survivalFunction_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ survivalFunction μ x :=
  sub_nonneg.mpr (cdf_le_one μ x)

/-- The survival function is at most `1`. -/
theorem survivalFunction_le_one (μ : Measure ℝ) (x : ℝ) : survivalFunction μ x ≤ 1 := by
  rw [survivalFunction]
  linarith [cdf_nonneg μ x]

/-- The survival function is antitone. -/
theorem antitone_survivalFunction (μ : Measure ℝ) : Antitone (survivalFunction μ) :=
  fun _ _ h ↦ sub_le_sub_left (monotone_cdf μ h) 1

/-- The empirical cumulative distribution function `F̂_n(t) = (1/n) ∑ 1_{x_i ≤ t}` of a sample
`(x_1, ..., x_n)` (`main.tex:352-360`). -/
def empiricalCDF {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, if x i ≤ t then (1 : ℝ) else 0

/-- The empirical survival function `Ŝ_n(t) = 1 - F̂_n(t)` (`main.tex:717`). -/
def empiricalSurvival {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  1 - empiricalCDF x t

/-- The empirical survival function equals `1 - empiricalCDF x t`. -/
theorem empiricalSurvival_eq_one_sub {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    empiricalSurvival x t = 1 - empiricalCDF x t := by
  rfl

/-- The empirical CDF equals the proportion of sample entries at most `t`. -/
theorem empiricalCDF_eq_card_div {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    empiricalCDF x t = ((Finset.univ.filter (fun i : Fin n ↦ x i ≤ t)).card : ℝ) / n := by
  classical
  rw [empiricalCDF, one_div_mul_eq_div, Finset.sum_boole]

/-- The empirical CDF is nonnegative. -/
theorem empiricalCDF_nonneg {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : 0 ≤ empiricalCDF x t := by
  rw [empiricalCDF_eq_card_div]
  positivity

/-- The empirical CDF is at most `1`. -/
theorem empiricalCDF_le_one {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : empiricalCDF x t ≤ 1 := by
  rw [empiricalCDF_eq_card_div]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hn)]
    exact_mod_cast (Finset.card_filter_le Finset.univ (fun i : Fin n ↦ x i ≤ t)).trans
      (by simp)

/-- The empirical CDF is monotone in `t`. -/
theorem monotone_empiricalCDF {n : ℕ} (x : Fin n → ℝ) : Monotone (empiricalCDF x) := by
  intro s t hst
  rw [empiricalCDF_eq_card_div, empiricalCDF_eq_card_div]
  have hsub : Finset.univ.filter (fun i : Fin n ↦ x i ≤ s) ⊆
      Finset.univ.filter (fun i : Fin n ↦ x i ≤ t) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans hst
  have hle := Finset.card_le_card hsub
  gcongr

/-- For a nonempty sample, the empirical CDF tends to `0` at `-∞`. -/
theorem tendsto_empiricalCDF_atBot {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    Tendsto (empiricalCDF x) atBot (𝓝 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot m] with t ht
  symm
  rw [empiricalCDF_eq_card_div]
  have hempty : Finset.univ.filter (fun i : Fin n ↦ x i ≤ t) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro i _
    exact not_le.mpr (ht.trans_le (Finset.inf'_le x (Finset.mem_univ i)))
  simp [hempty]

/-- For a nonempty sample, the empirical CDF tends to `1` at `+∞`. -/
theorem tendsto_empiricalCDF_atTop {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    Tendsto (empiricalCDF x) atTop (𝓝 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop M] with t ht
  symm
  rw [empiricalCDF_eq_card_div]
  have huniv : Finset.univ.filter (fun i : Fin n ↦ x i ≤ t) = Finset.univ := by
    rw [Finset.filter_eq_self]
    intro i _
    exact (Finset.le_sup' x (Finset.mem_univ i)).trans ht
  rw [huniv, Finset.card_univ, Fintype.card_fin, div_self (Nat.cast_ne_zero.mpr hn.ne')]

/-! ### Three-Parameter Lognormal Distribution -/

/-- The three-parameter lognormal distribution with scale `m : ℝ`, squared shape `v : ℝ≥0`,
and location parameter `γ : ℝ` (`main.tex:345-349`), obtained by shifting `logNormalMeasure m v`
by `+ γ`. -/
def threeParamLogNormalMeasure (m : ℝ) (v : ℝ≥0) (γ : ℝ) : Measure ℝ :=
  (logNormalMeasure m v).map (· + γ)

/-- Characterization of `threeParamLogNormalMeasure` as a shifted `logNormalMeasure`. -/
theorem threeParamLogNormalMeasure_eq (m : ℝ) (v : ℝ≥0) (γ : ℝ) :
    threeParamLogNormalMeasure m v γ = (logNormalMeasure m v).map (· + γ) := by
  rfl

/-- Every three-parameter lognormal measure is a probability measure. -/
instance isProbabilityMeasure_threeParamLogNormalMeasure (m : ℝ) (v : ℝ≥0) (γ : ℝ) :
    IsProbabilityMeasure (threeParamLogNormalMeasure m v γ) :=
  (Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable fun x : ℝ ↦ x + γ).aemeasurable).mpr inferInstance

/-- A random variable with law `threeParamLogNormalMeasure m v γ` exceeds `γ` almost surely. -/
theorem ae_gt_threeParamLogNormalMeasure (m : ℝ) (v : ℝ≥0) (γ : ℝ) :
    ∀ᵐ x ∂threeParamLogNormalMeasure m v γ, γ < x := by
  have hm : AEMeasurable (fun x : ℝ ↦ x + γ) (logNormalMeasure m v) :=
    (by fun_prop : Measurable fun x : ℝ ↦ x + γ).aemeasurable
  rw [threeParamLogNormalMeasure, ae_map_iff hm (measurableSet_Ioi (a := γ))]
  filter_upwards [ae_pos_logNormalMeasure m v] with x hx
  linarith

/-- For `γ ≥ 0`, a three-parameter lognormal law is supported on `(0, ∞)`. -/
theorem ae_pos_threeParamLogNormalMeasure (m : ℝ) (v : ℝ≥0) {γ : ℝ} (hγ : 0 ≤ γ) :
    ∀ᵐ x ∂threeParamLogNormalMeasure m v γ, 0 < x :=
  (ae_gt_threeParamLogNormalMeasure m v γ).mono fun _ hx ↦ hγ.trans_lt hx

/-- A positive random variable `X` is *(three-parameter) lognormally distributed* with parameters
`v > 0` (`σ²`), `γ > 0`, and `m : ℝ` (`main.tex:345-349`) if `X > γ` a.s. and `log(X - γ)` is
normally distributed with mean `m` and variance `v`. -/
def IsThreeParamLogNormal (μ : Measure ℝ) (m : ℝ) (v : ℝ≥0) (γ : ℝ) : Prop :=
  0 < v ∧ 0 < γ ∧ μ = threeParamLogNormalMeasure m v γ

/-- Unfolding characterization of `IsThreeParamLogNormal`. -/
theorem isThreeParamLogNormal_iff {μ : Measure ℝ} {m : ℝ} {v : ℝ≥0} {γ : ℝ} :
    IsThreeParamLogNormal μ m v γ ↔
      0 < v ∧ 0 < γ ∧ μ = threeParamLogNormalMeasure m v γ := by
  rfl

/-- Characterization of `IsThreeParamLogNormal` matching `main.tex:345-349`:
`log(X - γ) ~ N(m, v)` with `X > γ` almost surely. -/
theorem isThreeParamLogNormal_iff_map_log_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {m : ℝ} {v : ℝ≥0} {γ : ℝ} :
    IsThreeParamLogNormal μ m v γ ↔
      0 < v ∧ 0 < γ ∧ (∀ᵐ x ∂μ, γ < x) ∧
        μ.map (fun x ↦ Real.log (x - γ)) = gaussianReal m v := by
  have hm_add : Measurable (fun x : ℝ ↦ x + γ) := by fun_prop
  have hm_log : Measurable (fun x : ℝ ↦ Real.log (x - γ)) := by fun_prop
  constructor
  · rintro ⟨hv, hγ, rfl⟩
    refine ⟨hv, hγ, ae_gt_threeParamLogNormalMeasure m v γ, ?_⟩
    rw [threeParamLogNormalMeasure, logNormalMeasure_map_exp,
      Measure.map_map hm_log hm_add, Measure.map_map (hm_log.comp hm_add) Real.measurable_exp]
    have hcomp : (((fun x ↦ Real.log (x - γ)) ∘ fun x ↦ x + γ) ∘ Real.exp) = id := by
      ext y
      simp [Function.comp_apply]
    rw [hcomp, Measure.map_id]
  · rintro ⟨hv, hγ, hgt, hlog⟩
    refine ⟨hv, hγ, ?_⟩
    rw [threeParamLogNormalMeasure, logNormalMeasure_map_exp, ← hlog,
      Measure.map_map Real.measurable_exp hm_log,
      Measure.map_map hm_add (Real.measurable_exp.comp hm_log)]
    have hae : ((fun x ↦ x + γ) ∘ Real.exp ∘ fun x ↦ Real.log (x - γ)) =ᵐ[μ] id := by
      filter_upwards [hgt] with x hx
      simp [Function.comp_apply, Real.exp_log (sub_pos.mpr hx)]
    rw [Measure.map_congr hae, Measure.map_id]

/-- A three-parameter lognormal measure has finite expectation `γ + exp (m + v / 2)`. -/
theorem integrable_id_threeParamLogNormalMeasure (m : ℝ) (v : ℝ≥0) (γ : ℝ) :
    Integrable id (threeParamLogNormalMeasure m v γ) := by
  have hm : AEMeasurable (fun x : ℝ ↦ x + γ) (logNormalMeasure m v) :=
    (by fun_prop : Measurable fun x : ℝ ↦ x + γ).aemeasurable
  rw [threeParamLogNormalMeasure, integrable_map_measure aestronglyMeasurable_id hm]
  have h1 : Integrable (fun x : ℝ ↦ x) (logNormalMeasure m v) := by
    simpa using integrable_pow_logNormalMeasure m v 1
  exact h1.add (integrable_const γ)

/-- The mean of `threeParamLogNormalMeasure m v γ` is `exp (m + v / 2) + γ`. -/
theorem integral_id_threeParamLogNormalMeasure (m : ℝ) (v : ℝ≥0) (γ : ℝ) :
    ∫ x, x ∂threeParamLogNormalMeasure m v γ = Real.exp (m + (v : ℝ) / 2) + γ := by
  have hm : AEMeasurable (fun x : ℝ ↦ x + γ) (logNormalMeasure m v) :=
    (by fun_prop : Measurable fun x : ℝ ↦ x + γ).aemeasurable
  rw [threeParamLogNormalMeasure, integral_map hm (by fun_prop)]
  have h1 : Integrable (fun x : ℝ ↦ x) (logNormalMeasure m v) := by
    simpa using integrable_pow_logNormalMeasure m v 1
  rw [integral_add h1 (integrable_const γ), integral_id_logNormalMeasure, integral_const]
  simp

/-! ### Long-Tailed Distributions, Hazard Rate, and Restart Functional -/

/-- A distribution `μ` on `ℝ` is *long-tailed* (Definition ``,
`main.tex:933-941`) if `μ.real (Ioi x) > 0` for all `x > 0` and
`lim_{x → ∞} μ.real (Ioi (x + y)) / μ.real (Ioi x) = 1` for all `y > 0`. -/
def IsLongTailed (μ : Measure ℝ) : Prop :=
  (∀ x > 0, 0 < μ.real (Ioi x)) ∧
  ∀ y > 0, Tendsto (fun x : ℝ ↦ μ.real (Ioi (x + y)) / μ.real (Ioi x)) atTop (𝓝 1)

/-- Unfolding characterization of `IsLongTailed`. -/
theorem isLongTailed_iff {μ : Measure ℝ} :
    IsLongTailed μ ↔
      (∀ x > 0, 0 < μ.real (Ioi x)) ∧
      ∀ y > 0, Tendsto (fun x : ℝ ↦ μ.real (Ioi (x + y)) / μ.real (Ioi x)) atTop (𝓝 1) := by
  rfl

/-- Random-variable form of Definition `` (`main.tex:933-941`). -/
def IsLongTailedRV {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  IsLongTailed (P.map X)

/-- Unfolding characterization of `IsLongTailedRV` in terms of `IsLongTailed`. -/
theorem isLongTailedRV_iff_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} :
    IsLongTailedRV P X ↔ IsLongTailed (P.map X) := by
  rfl

/-- For a measurable random variable `X`, `IsLongTailedRV P X` matches Definition
`` verbatim in terms of `P.real {ω | x < X ω}`. -/
theorem isLongTailedRV_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) :
    IsLongTailedRV P X ↔
      (∀ x > 0, 0 < P.real {ω | x < X ω}) ∧
      ∀ y > 0, Tendsto (fun x : ℝ ↦ P.real {ω | x + y < X ω} / P.real {ω | x < X ω})
        atTop (𝓝 1) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  simp only [IsLongTailedRV, IsLongTailed, ← survivalFunction_eq_measureReal_Ioi,
    survivalFunction_map_eq_prob_gt hX]

/-- Characterization of `IsLongTailed` via the CDF `1 - cdf μ`. -/
theorem isLongTailed_iff_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    IsLongTailed μ ↔
      (∀ x > 0, cdf μ x < 1) ∧
      ∀ y > 0, Tendsto (fun x : ℝ ↦ (1 - cdf μ (x + y)) / (1 - cdf μ x)) atTop (𝓝 1) := by
  simp only [IsLongTailed, ← survivalFunction_eq_measureReal_Ioi, survivalFunction, sub_pos]

/-- For a long-tailed probability measure `μ`, `cdf μ x < 1` holds for every `x : ℝ`. -/
theorem IsLongTailed.cdf_lt_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : IsLongTailed μ) (x : ℝ) : cdf μ x < 1 := by
  have h1 : cdf μ (max x 1) < 1 := (isLongTailed_iff_cdf.mp h).1 (max x 1) (by positivity)
  exact (monotone_cdf μ (le_max_left x 1)).trans_lt h1

/-- Shifting a long-tailed probability distribution by any constant `γ : ℝ` preserves
`IsLongTailed`. -/
theorem IsLongTailed.map_add_const {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : IsLongTailed μ) (γ : ℝ) : IsLongTailed (μ.map (· + γ)) := by
  have hmap : ∀ x : ℝ, (μ.map (· + γ)).real (Ioi x) = μ.real (Ioi (x - γ)) := by
    intro x
    rw [Measure.real, Measure.map_apply (by fun_prop : Measurable fun z : ℝ ↦ z + γ)
      measurableSet_Ioi, Measure.real]
    congr 2
    ext z
    simp
  refine ⟨fun x _ ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hmap x, ← survivalFunction_eq_measureReal_Ioi, survivalFunction, sub_pos]
    exact h.cdf_lt_one (x - γ)
  · simp_rw [hmap]
    have hcomp : Tendsto (fun x : ℝ ↦ μ.real (Ioi ((x - γ) + y)) / μ.real (Ioi (x - γ)))
        atTop (𝓝 1) :=
      (h.2 y hy).comp (tendsto_atTop_add_const_right atTop (-γ) tendsto_id)
    refine hcomp.congr fun x ↦ ?_
    ring_nf

/-- The hazard rate function `r(t) := f(t) / (1 - F(t))` (Definition ``,
`main.tex:1036-1043`). -/
def hazardRate (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  f t / (1 - cdf μ t)

/-- Unfolding formula for `hazardRate`. -/
theorem hazardRate_apply (μ : Measure ℝ) (f : ℝ → ℝ) (t : ℝ) :
    hazardRate μ f t = f t / (1 - cdf μ t) := by
  rfl

/-- For a nonnegative density `f`, the hazard rate is nonnegative everywhere. -/
theorem hazardRate_nonneg {μ : Measure ℝ} {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (t : ℝ) :
    0 ≤ hazardRate μ f t :=
  div_nonneg (hf t) (sub_nonneg.mpr (cdf_le_one μ t))

/-- The restart functional `R(p, X)` in `ℝ≥0∞` from Theorem ``
(`main.tex:969-970`), uniformly handling both finite and infinite `expectedRuntime μ`
(with `c / ⊤ = 0` in `ℝ≥0∞`). -/
def restartRatio (μ : Measure ℝ) (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 - p) * μ.quantile p) / expectedRuntime μ +
    ENNReal.ofReal (∫ u in (0 : ℝ)..p, μ.quantile u) / expectedRuntime μ

/-- The real-valued restart functional `R(p, X)` from Theorem `` and
Lemma `` (`main.tex:969-970, 985-987`) for finite-mean laws. -/
def restartRatioReal (μ : Measure ℝ) (p : ℝ) : ℝ :=
  (1 - p) * (μ.quantile p / ∫ x, x ∂μ) + (∫ u in (0 : ℝ)..p, μ.quantile u) / ∫ x, x ∂μ

/-- Evaluation formula for `restartRatioReal`. -/
theorem restartRatioReal_eq (μ : Measure ℝ) (p : ℝ) :
    restartRatioReal μ p =
      (1 - p) * (μ.quantile p / ∫ x, x ∂μ) + (∫ u in (0 : ℝ)..p, μ.quantile u) / ∫ x, x ∂μ := by
  rfl

/-- For a positive probability measure `μ` with finite mean, `restartRatio μ p` equals
`ENNReal.ofReal (restartRatioReal μ p)` for every `p ∈ (0, 1)`. -/
theorem restartRatio_eq_ofReal_restartRatioReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 < x) (hint : Integrable id μ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    restartRatio μ p = ENNReal.ofReal (restartRatioReal μ p) := by
  have hnn : ∀ᵐ x ∂μ, 0 ≤ x := hpos.mono fun _ hx ↦ hx.le
  have hEpos : 0 < ∫ x, x ∂μ := integral_id_pos_of_ae_pos hpos hint
  have hq0 : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ μ.quantile u := fun u hu ↦
    ordConnected_Ici.quantile_mem hnn hu.1 hu.2
  have hqp : 0 ≤ μ.quantile p := hq0 p ⟨hp0, hp1⟩
  have hint_nonneg : 0 ≤ ∫ u in (0 : ℝ)..p, μ.quantile u := by
    rw [intervalIntegral.integral_of_le hp0.le]
    refine setIntegral_nonneg measurableSet_Ioc fun u hu ↦ ?_
    exact hq0 u ⟨hu.1, hu.2.trans_lt hp1⟩
  have h1 : 0 ≤ (1 - p) * μ.quantile p := mul_nonneg (by linarith) hqp
  rw [restartRatio, restartRatioReal, expectedRuntime_eq_ofReal_integral hnn hint,
    ← ENNReal.ofReal_div_of_pos hEpos, ← ENNReal.ofReal_div_of_pos hEpos,
    ← ENNReal.ofReal_add (div_nonneg h1 hEpos.le) (div_nonneg hint_nonneg hEpos.le),
    mul_div_assoc]

/-- When `expectedRuntime μ = ⊤`, `restartRatio μ p = 0` (`main.tex:1078`). -/
theorem restartRatio_eq_zero_of_expectedRuntime_eq_top {μ : Measure ℝ}
    (hinf : expectedRuntime μ = ⊤) (p : ℝ) :
    restartRatio μ p = 0 := by
  simp [restartRatio, hinf]

end Papers.arxiv_2107_00378
