module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Soize, "Stochastic elliptic
   operators defined by non-gaussian random fields with uncertain spectrum", arXiv:2106.07706,
   https://arxiv.org/abs/2106.07706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07706.SpectralSampling

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Spectral Measure Discretization, Narrow Convergence, and Dimensionless Rescaling

This module proves the spectral measure properties, midpoint Riemann-sum narrow convergence,
coarse-grid interior-zero counterexample, and dimensionless spectral rescaling identities from
Subsections 3.1–3.3 of Christian Soize, *Stochastic elliptic operators defined by non-gaussian
random fields with uncertain spectrum* (`arXiv:2106.07706v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07706.isCompact_spectralClosedBox`,
  `Papers.arxiv_2106_07706.IsAdmissibleSpectralDensity.k_pos`,
  `Papers.arxiv_2106_07706.IsAdmissibleSpectralDensity.vanish_outside_spectralClosedBox`,
  `Papers.arxiv_2106_07706.IsAdmissibleSpectralDensity.vanish_on_frontier_spectralOpenBox`,
  `Papers.arxiv_2106_07706.IsAdmissibleSpectralDensity.integrable_s`,
  `Papers.arxiv_2106_07706.IsAdmissibleSpectralDensity.integral_spectralClosedBox_eq_one`,
  `Papers.arxiv_2106_07706.IsAdmissibleSpectralDensity.even_s`,
  `Papers.arxiv_2106_07706.IsAdmissibleSpectralDensity.spectralCorrelation_zero`,
  `Papers.arxiv_2106_07706.spatialCorrelationLength_nonneg`: spectral box compactness and
  structural consequences of spectral density admissibility.
* `Papers.arxiv_2106_07706.integral_finset_sum_dirac`,
  `Papers.arxiv_2106_07706.discretizedSpectralMeasure_real_univ`,
  `Papers.arxiv_2106_07706.tendsto_discretizedSpectralMeasure`,
  `Papers.arxiv_2106_07706.tendsto_spectralSampleMass`,
  `Papers.arxiv_2106_07706.exists_spectralSampleMass_approx_one`,
  `Papers.arxiv_2106_07706.spectralSampleMass_pos_of_pos_on_openBox`: midpoint grid bounds,
  narrow convergence of `m_G^ν` to `m_G`, and convergence of the total mass `η_ν → 1`.
* `Papers.arxiv_2106_07706.isAdmissibleSpectralDensity_interiorZero`,
  `Papers.arxiv_2106_07706.spectralSampleMass_interiorZero_one_eq_zero`: admissible spectral
  density whose coarse midpoint sample mass vanishes at `ν_s = 2` (`ν̂_s = 1`).
* `Papers.arxiv_2106_07706.IsAdmissibleSpectralDensity.integral_dimensionlessDensity_eq_one`,
  `Papers.arxiv_2106_07706.unitSampleWeight_dimensionlessDensity`,
  `Papers.arxiv_2106_07706.map_dimensionlessDiscretizedMeasure`: dimensionless spectral density
  normalization, weight invariance, and pushforward identity.

## Source correspondence

* `manuscriptArXiv.tex` (`arXiv:2106.07706v1`):
  `\label{eq:eq19}`, `\label{eq:eq34plus}`.

## Formalization Notes

* In `\label{lemma:4}` (`arXiv:2106.07706v1`), strict positivity `η_ν > 0` holds eventually as
  `ν_s → ∞` under `\label{hypothesis:2}` (and for every even `ν_s ≥ 2` when `s > 0` on `𝕂`),
  whereas topological support `closure (support s) = 𝕂̅` alone permits interior zeros at coarse
  midpoint nodes (`spectralSampleMass_interiorZero_one_eq_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2106_07706

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Matrix

/-! ### 1. Spectral Support Boxes and Admissible Spectral Density Consequences -/

/-- Inclusion of the open spectral box `𝕂` in the closed spectral box `𝕂̅`. -/
theorem spectralOpenBox_subset_spectralClosedBox (K : Fin 3 → ℝ) :
    spectralOpenBox K ⊆ spectralClosedBox K := fun k hk ↦
  (mem_spectralClosedBox_iff K k).mpr fun j ↦
    Ioo_subset_Icc_self ((mem_spectralOpenBox_iff K k).mp hk j)

/-- Openness of the spectral box `𝕂 = ∏_{j=1}³ (-K_j, K_j)`. -/
theorem isOpen_spectralOpenBox (K : Fin 3 → ℝ) : IsOpen (spectralOpenBox K) := by
  rw [show spectralOpenBox K = ⋂ j : Fin 3, (fun k : Space3 ↦ k j) ⁻¹' Ioo (-K j) (K j) by
    ext k; simp [mem_spectralOpenBox_iff]]
  exact isOpen_iInter_of_finite fun j ↦
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j)

/-- Closedness of the spectral box `𝕂̅ = ∏_{j=1}³ [-K_j, K_j]`. -/
theorem isClosed_spectralClosedBox (K : Fin 3 → ℝ) : IsClosed (spectralClosedBox K) := by
  rw [show spectralClosedBox K = ⋂ j : Fin 3, (fun k : Space3 ↦ k j) ⁻¹' Icc (-K j) (K j) by
    ext k; simp [mem_spectralClosedBox_iff]]
  exact isClosed_iInter fun j ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j)

/-- Compactness of the closed spectral box `𝕂̅ = ∏_{j=1}³ [-K_j, K_j]`. -/
theorem isCompact_spectralClosedBox (K : Fin 3 → ℝ) : IsCompact (spectralClosedBox K) := by
  have hEq : spectralClosedBox K =
      (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).symm '' (Set.univ.pi fun j ↦ Icc (-K j) (K j)) := by
    ext k
    exact ⟨fun hk ↦ ⟨k.ofLp, fun j _ ↦ (mem_spectralClosedBox_iff K k).mp hk j, rfl⟩,
      fun ⟨x, hx, hxk⟩ ↦ hxk ▸ (mem_spectralClosedBox_iff K _).mpr fun j ↦ hx j trivial⟩
  exact hEq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).symm.continuous

/-- Strict positivity `0 < K_j` of the spectral cutoffs of an admissible spectral density. -/
theorem IsAdmissibleSpectralDensity.k_pos {Kmin Kmax K : Fin 3 → ℝ} {s : Space3 → ℝ}
    (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) (j : Fin 3) : 0 < K j :=
  lt_of_lt_of_le (hs.kMin_pos j) (hs.k_mem j).1

/-- An admissible spectral density vanishes identically outside `𝕂̅`. -/
theorem IsAdmissibleSpectralDensity.vanish_outside_spectralClosedBox {Kmin Kmax K : Fin 3 → ℝ}
    {s : Space3 → ℝ} (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) {k : Space3}
    (hk : k ∉ spectralClosedBox K) : s k = 0 := by
  by_contra hne; exact hk (hs.tsupport_eq ▸ subset_closure hne)

/-- An admissible spectral density vanishes outside the open spectral box `𝕂`. -/
theorem IsAdmissibleSpectralDensity.vanish_outside_spectralOpenBox {Kmin Kmax K : Fin 3 → ℝ}
    {s : Space3 → ℝ} (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) {k : Space3}
    (hk : k ∉ spectralOpenBox K) : s k = 0 := by
  rw [mem_spectralOpenBox_iff] at hk; push Not at hk
  rcases hk with ⟨j₀, hj₀⟩
  let sgn : ℝ := if k j₀ ≤ -K j₀ then -1 else 1
  let seq : ℕ → Space3 := fun n ↦ k + (sgn / ((n : ℝ) + 1)) • EuclideanSpace.single j₀ (1 : ℝ)
  have h0 : Tendsto (fun n : ℕ ↦ sgn / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have htend : Tendsto seq atTop (𝓝 k) := by
    simpa [seq] using tendsto_const_nhds.add (h0.smul_const (EuclideanSpace.single j₀ (1 : ℝ)))
  have hzero : ∀ n : ℕ, s (seq n) = 0 := fun n ↦ hs.vanish_outside_spectralClosedBox fun hmem ↦ by
    have hjmem := (mem_spectralClosedBox_iff K _).mp hmem j₀
    have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hcoord : seq n j₀ = k j₀ + sgn / ((n : ℝ) + 1) := by simp [seq]
    rw [hcoord, Set.mem_Icc] at hjmem; dsimp [sgn] at hjmem
    split_ifs at hjmem with hle
    · rw [neg_div] at hjmem; linarith
    · have hge : K j₀ ≤ k j₀ := by
        by_contra hlt; exact hj₀ ⟨not_le.mp hle, not_le.mp hlt⟩
      linarith
  exact tendsto_nhds_unique ((hs.continuous_s.tendsto k).comp htend)
    (Tendsto.congr (fun n ↦ (hzero n).symm) tendsto_const_nhds)

/-- Boundary vanishing `s(k) = 0` for all `k ∈ ∂𝕂` on the frontier of the open spectral box. -/
theorem IsAdmissibleSpectralDensity.vanish_on_frontier_spectralOpenBox {Kmin Kmax K : Fin 3 → ℝ}
    {s : Space3 → ℝ} (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) {k : Space3}
    (hk : k ∈ frontier (spectralOpenBox K)) : s k = 0 := by
  rw [frontier, (isOpen_spectralOpenBox K).interior_eq] at hk
  exact hs.vanish_outside_spectralOpenBox hk.2

/-- Compact topological support of an admissible spectral density. -/
theorem IsAdmissibleSpectralDensity.hasCompactSupport_s {Kmin Kmax K : Fin 3 → ℝ}
    {s : Space3 → ℝ} (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) : HasCompactSupport s := by
  rw [HasCompactSupport, tsupport, hs.tsupport_eq]; exact isCompact_spectralClosedBox K

/-- Lebesgue integrability on `ℝ³` of an admissible spectral density. -/
theorem IsAdmissibleSpectralDensity.integrable_s {Kmin Kmax K : Fin 3 → ℝ} {s : Space3 → ℝ}
    (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) : Integrable s volume :=
  hs.continuous_s.integrable_of_hasCompactSupport hs.hasCompactSupport_s

/-- Unit spectral mass `∫_{𝕂̅} s(k) dk = 1` over the compact support box `𝕂̅`. -/
theorem IsAdmissibleSpectralDensity.integral_spectralClosedBox_eq_one {Kmin Kmax K : Fin 3 → ℝ}
    {s : Space3 → ℝ} (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) :
    ∫ k in spectralClosedBox K, s k = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hk ↦
    hs.vanish_outside_spectralClosedBox hk]
  exact hs.integral_eq_one

/-- Even symmetry `s(-k) = s(k)` deduced by composing the three coordinate sign flips. -/
theorem IsAdmissibleSpectralDensity.even_s {Kmin Kmax K : Fin 3 → ℝ} {s : Space3 → ℝ}
    (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) (k : Space3) : s (-k) = s k := by
  have hflip : quadrantFlip 0 (quadrantFlip 1 (quadrantFlip 2 k)) = -k := by
    ext j; fin_cases j <;> simp [quadrantFlip_def]
  rw [← hflip, hs.quadrant_symm, hs.quadrant_symm, hs.quadrant_symm]

/-- Integral representation `∫_{ℝ³} cos(k · ζ) m_G(dk) = ρ_G(ζ)` against the spectral measure. -/
theorem IsAdmissibleSpectralDensity.integral_cos_spectralFiniteMeasure {Kmin Kmax K : Fin 3 → ℝ}
    {s : Space3 → ℝ} (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) (ζ : Space3) :
    ∫ k : Space3, Real.cos (inner ℝ k ζ)
      ∂(spectralFiniteMeasure s hs.integrable_s : Measure Space3) = spectralCorrelation s ζ := by
  have hmeas : Measurable fun k : Space3 ↦ ENNReal.ofReal (s k) :=
    ENNReal.measurable_ofReal.comp hs.continuous_s.measurable
  rw [spectralFiniteMeasure_toMeasure, spectralCorrelation_def,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦ by
    simp [ENNReal.toReal_ofReal (hs.nonneg k), mul_comm])

/-- Zero-lag correlation normalization `ρ_G(0) = 1`. -/
theorem IsAdmissibleSpectralDensity.spectralCorrelation_zero {Kmin Kmax K : Fin 3 → ℝ}
    {s : Space3 → ℝ} (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) :
    spectralCorrelation s 0 = 1 := by
  rw [spectralCorrelation_def]; simpa using hs.integral_eq_one

/-- Nonnegativity `0 ≤ L_{cj}` of the directional spatial correlation length. -/
theorem spatialCorrelationLength_nonneg (s : Space3 → ℝ) (j : Fin 3) :
    0 ≤ spatialCorrelationLength s j := by
  rw [spatialCorrelationLength_def]
  exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ abs_nonneg _

/-! ### 2. Midpoint Spectral Sampling Grid and Narrow Convergence -/

/-- Strict positivity `0 < Δ_j` of the coordinate spectral sampling step for `ν̂_s ≥ 1`. -/
theorem spectralStep_pos {K : Fin 3 → ℝ} {νh : ℕ} (hK : ∀ j : Fin 3, 0 < K j) (hνh : 0 < νh)
    (j : Fin 3) : 0 < spectralStep K νh j := by
  rw [spectralStep_def]; have := hK j; positivity

/-- Strict positivity `0 < Δ` of the spectral cell volume for `ν̂_s ≥ 1`. -/
theorem spectralStepVol_pos {K : Fin 3 → ℝ} {νh : ℕ} (hK : ∀ j : Fin 3, 0 < K j)
    (hνh : 0 < νh) : 0 < spectralStepVol K νh := by
  rw [spectralStepVol_def]; exact Finset.prod_pos fun j _ ↦ spectralStep_pos hK hνh j

/-- Dimensionless midpoint coordinates lie strictly inside `(-1, 1)`. -/
theorem unitGridCoord_mem_Ioo {νh : ℕ} (b : Fin (2 * νh)) :
    unitGridCoord νh b ∈ Ioo (-1 : ℝ) 1 := by
  have hb2 := b.2
  have hνh : 0 < νh := by omega
  have hνhR : (0 : ℝ) < νh := Nat.cast_pos.mpr hνh
  have hb_lt : (b.1 : ℝ) + 1 ≤ 2 * (νh : ℝ) := by exact_mod_cast hb2
  rw [unitGridCoord_def, Set.mem_Ioo]
  have hpos : 0 < ((b.1 : ℝ) + 1 / 2) * (2 / (2 * (νh : ℝ))) := by positivity
  have hdiv : ((b.1 : ℝ) + 1 / 2) * (2 / (2 * (νh : ℝ))) < 2 := by
    calc ((b.1 : ℝ) + 1 / 2) * (2 / (2 * (νh : ℝ)))
        = ((b.1 : ℝ) + 1 / 2) / (νh : ℝ) := by field_simp
      _ < (2 * (νh : ℝ)) / (νh : ℝ) := div_lt_div_of_pos_right (by linarith) hνhR
      _ = 2 := by field_simp
  exact ⟨by linarith, by linarith⟩

/-- Every dimensionless midpoint sampling node `τ_β` belongs to the unit closed box `[-1, 1]³`. -/
theorem unitGridPoint_mem_closedBox {νh : ℕ} (β : SpectralGrid νh) :
    unitGridPoint νh β ∈ spectralClosedBox (fun _ ↦ 1) :=
  (mem_spectralClosedBox_iff _ _).mpr fun j ↦
    unitGridPoint_apply νh β j ▸ Ioo_subset_Icc_self (unitGridCoord_mem_Ioo (β j))

/-- Every physical midpoint sampling node `k_β` lies strictly inside the open spectral box `𝕂`. -/
theorem spectralGridPoint_mem_spectralOpenBox {K : Fin 3 → ℝ} {νh : ℕ}
    (hK : ∀ j : Fin 3, 0 < K j) (β : SpectralGrid νh) :
    spectralGridPoint K νh β ∈ spectralOpenBox K :=
  (mem_spectralOpenBox_iff K _).mpr fun j ↦ by
    rw [spectralGridPoint_apply_eq_mul_unitGridCoord]
    have hτ := unitGridCoord_mem_Ioo (β j)
    exact ⟨by nlinarith [hK j, hτ.1], by nlinarith [hK j, hτ.2]⟩

/-- Integrability and evaluation of any function against a finite nonnegative linear combination
of Dirac point masses on `ℝ³`. -/
theorem integral_finset_sum_dirac {ι : Type*} (S : Finset ι) (w : ι → ℝ≥0)
    (pt : ι → Space3) (f : Space3 → ℝ) :
    Integrable f (∑ i ∈ S, w i • Measure.dirac (pt i)) ∧
      ∫ k : Space3, f k ∂(∑ i ∈ S, w i • Measure.dirac (pt i)) =
        ∑ i ∈ S, (w i : ℝ) * f (pt i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hint_a : Integrable f (w a • Measure.dirac (pt a)) :=
      (integrable_dirac (a := pt a) (by simp)).smul_measure ENNReal.coe_ne_top
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine ⟨hint_a.add_measure ih.1, ?_⟩
    rw [integral_add_measure hint_a ih.1, ih.2, integral_smul_nnreal_measure, integral_dirac,
      NNReal.smul_def, smul_eq_mul]

/-- Integration against `discretizedSpectralMeasure` evaluates the weighted midpoint sum. -/
theorem integral_discretizedSpectralMeasure {K : Fin 3 → ℝ} {s : Space3 → ℝ}
    (hK : ∀ j : Fin 3, 0 ≤ K j) (hs : ∀ k : Space3, 0 ≤ s k) (νh : ℕ) (f : Space3 → ℝ) :
    ∫ k : Space3, f k ∂(discretizedSpectralMeasure K s νh : Measure Space3) =
      ∑ β : SpectralGrid νh, spectralSampleWeight K s νh β * f (spectralGridPoint K νh β) := by
  have hw_nn : ∀ β : SpectralGrid νh, 0 ≤ spectralSampleWeight K s νh β := fun β ↦ by
    rw [spectralSampleWeight_def, spectralStepVol_def]
    refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (hs _)
    rw [spectralStep_def]; exact div_nonneg (mul_nonneg zero_le_two (hK j)) (by positivity)
  have hmeas : (discretizedSpectralMeasure K s νh : Measure Space3) =
      ∑ β : SpectralGrid νh, Real.toNNReal (spectralSampleWeight K s νh β) •
        Measure.dirac (spectralGridPoint K νh β) := by
    rw [discretizedSpectralMeasure_def, FiniteMeasure.toMeasure_sum]
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [FiniteMeasure.toMeasure_smul, diracFiniteMeasure_toMeasure]
  rw [hmeas, (integral_finset_sum_dirac Finset.univ _ _ f).2]
  exact Finset.sum_congr rfl fun β _ ↦ by rw [Real.coe_toNNReal _ (hw_nn β)]

/-- Total mass identity `m_G^ν(ℝ³) = η_ν` for the discretized spectral measure. -/
theorem discretizedSpectralMeasure_real_univ {K : Fin 3 → ℝ} {s : Space3 → ℝ}
    (hK : ∀ j : Fin 3, 0 ≤ K j) (hs : ∀ k : Space3, 0 ≤ s k) (νh : ℕ) :
    (discretizedSpectralMeasure K s νh : Measure Space3).real univ =
      spectralSampleMass K s νh := by
  have hint := integral_discretizedSpectralMeasure hK hs νh (fun _ ↦ (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one] at hint
  rw [hint, spectralSampleMass_def]

private def spectralCell1D (K : Fin 3 → ℝ) (νh : ℕ) (j : Fin 3) (b : Fin (2 * νh)) : Set ℝ :=
  Ioc (-K j + (b.1 : ℝ) * spectralStep K νh j) (-K j + ((b.1 : ℝ) + 1) * spectralStep K νh j)

private def spectralCell3D (K : Fin 3 → ℝ) (νh : ℕ) (β : SpectralGrid νh) : Set Space3 :=
  {k : Space3 | ∀ j : Fin 3, k j ∈ spectralCell1D K νh j (β j)}

private lemma measurableSet_spectralCell3D (K : Fin 3 → ℝ) (νh : ℕ) (β : SpectralGrid νh) :
    MeasurableSet (spectralCell3D K νh β) := by
  rw [show spectralCell3D K νh β =
      ⋂ j : Fin 3, (fun k : Space3 ↦ k j) ⁻¹' spectralCell1D K νh j (β j) by
    ext k; simp [spectralCell3D]]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Ioc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).measurable

private lemma disjoint_spectralCell3D (K : Fin 3 → ℝ) {νh : ℕ}
    (hK : ∀ j : Fin 3, 0 < K j) {β₁ β₂ : SpectralGrid νh} (hne : β₁ ≠ β₂) :
    Disjoint (spectralCell3D K νh β₁) (spectralCell3D K νh β₂) := by
  have hb2 := (β₁ 0).2
  have hνh : 0 < νh := by omega
  rw [Set.disjoint_left]; intro k hk₁ hk₂
  have hex : ∃ j : Fin 3, β₁ j ≠ β₂ j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨j, hj⟩
  have hstep : 0 < spectralStep K νh j := spectralStep_pos hK hνh j
  have h₁ := hk₁ j; have h₂ := hk₂ j
  simp only [spectralCell1D, Set.mem_Ioc] at h₁ h₂
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
  · have hle : (β₁ j : ℝ) + 1 ≤ (β₂ j : ℝ) := by exact_mod_cast hlt
    nlinarith
  · have hle : (β₂ j : ℝ) + 1 ≤ (β₁ j : ℝ) := by exact_mod_cast hgt
    nlinarith

private lemma spectralOpenBox_subset_iUnion_spectralCell3D {K : Fin 3 → ℝ} {νh : ℕ}
    (hK : ∀ j : Fin 3, 0 < K j) (hνh : 0 < νh) :
    spectralOpenBox K ⊆ ⋃ β : SpectralGrid νh, spectralCell3D K νh β := by
  intro k hk; rw [mem_spectralOpenBox_iff] at hk
  have hex : ∀ j : Fin 3, ∃ b : Fin (2 * νh), k j ∈ spectralCell1D K νh j b := fun j ↦ by
    have hstep : 0 < spectralStep K νh j := spectralStep_pos hK hνh j
    have hN : ((2 * νh : ℕ) : ℝ) * spectralStep K νh j = 2 * K j := by
      rw [Nat.cast_mul, Nat.cast_ofNat, spectralStep_def]
      have : (νh : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hνh.ne'
      field_simp
    let u : ℝ := (k j + K j) / spectralStep K νh j
    have hu_pos : 0 < u := div_pos (by linarith [(hk j).1]) hstep
    have hu_lt : u < (2 * νh : ℕ) := (div_lt_iff₀ hstep).mpr (by linarith [(hk j).2, hN])
    let m : ℕ := ⌈u⌉₊ - 1
    have hceil_pos : 1 ≤ ⌈u⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hu_pos).ne'
    have hceil_le : ⌈u⌉₊ ≤ 2 * νh := Nat.ceil_le.mpr hu_lt.le
    refine ⟨⟨m, by omega⟩, ?_⟩
    simp only [spectralCell1D, Set.mem_Ioc]
    have hm_cast : (m : ℝ) + 1 = (⌈u⌉₊ : ℝ) := by exact_mod_cast (show m + 1 = ⌈u⌉₊ by omega)
    have hu_le : u ≤ (m : ℝ) + 1 := hm_cast ▸ Nat.le_ceil u
    have hm_lt_u : (m : ℝ) < u := by linarith [Nat.ceil_lt_add_one hu_pos.le, hm_cast]
    have hkj : k j = -K j + u * spectralStep K νh j := by
      dsimp [u]; rw [div_mul_cancel₀ _ hstep.ne']; ring
    constructor <;> nlinarith
  choose β hβ using hex
  exact Set.mem_iUnion.mpr ⟨β, hβ⟩

private lemma volume_spectralCell3D {K : Fin 3 → ℝ} {νh : ℕ} (hK : ∀ j : Fin 3, 0 ≤ K j)
    (β : SpectralGrid νh) :
    volume (spectralCell3D K νh β) = ENNReal.ofReal (spectralStepVol K νh) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)
  have hpre : spectralCell3D K νh β = (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹'
      (Set.univ.pi fun j : Fin 3 ↦ spectralCell1D K νh j (β j)) := by ext k; simp [spectralCell3D]
  have hms : MeasurableSet (Set.univ.pi fun j : Fin 3 ↦ spectralCell1D K νh j (β j)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  rw [hpre, hmp.measure_preimage hms.nullMeasurableSet,
    MeasureTheory.volume_pi_pi, spectralStepVol_def,
    ENNReal.ofReal_prod_of_nonneg fun j _ ↦ by
      rw [spectralStep_def]; exact div_nonneg (mul_nonneg zero_le_two (hK j)) (by positivity)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [spectralCell1D, Real.volume_Ioc]; ring_nf

private lemma spectralCell3D_subset_spectralClosedBox {K : Fin 3 → ℝ} {νh : ℕ}
    (hK : ∀ j : Fin 3, 0 < K j) (β : SpectralGrid νh) :
    spectralCell3D K νh β ⊆ spectralClosedBox K := by
  have hb2 := (β 0).2
  have hνh : 0 < νh := by omega
  intro k hk; rw [mem_spectralClosedBox_iff]; intro j
  have hstep : 0 < spectralStep K νh j := spectralStep_pos hK hνh j
  have hN : (2 * (νh : ℝ)) * spectralStep K νh j = 2 * K j := by
    rw [spectralStep_def]
    have : (νh : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hνh.ne'
    field_simp
  have hb_le : ((β j).1 : ℝ) + 1 ≤ 2 * (νh : ℝ) := by exact_mod_cast (β j).2
  have hkj := hk j; simp only [spectralCell1D, Set.mem_Ioc] at hkj
  have hbn : (0 : ℝ) ≤ ((β j).1 : ℝ) * spectralStep K νh j := by positivity
  exact ⟨by linarith [hkj.1], by nlinarith [hkj.2]⟩

private lemma norm_sub_spectralGridPoint_le {K : Fin 3 → ℝ} {νh : ℕ}
    (hK : ∀ j : Fin 3, 0 < K j) {β : SpectralGrid νh} {k : Space3}
    (hk : k ∈ spectralCell3D K νh β) :
    ‖k - spectralGridPoint K νh β‖ ≤ (∑ j : Fin 3, K j) / (νh : ℝ) := by
  have hb2 := (β 0).2
  have hνhR : (0 : ℝ) < νh := Nat.cast_pos.mpr (by omega)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ ↦ (hK j).le) hνhR.le, ?_⟩
  have hcoord : ∀ j : Fin 3, |k j - spectralGridPoint K νh β j| ≤ K j / (νh : ℝ) := fun j ↦ by
    have hkj := hk j; simp only [spectralCell1D, Set.mem_Ioc] at hkj
    have hstep_eq : spectralStep K νh j = K j / (νh : ℝ) := by rw [spectralStep_def]; field_simp
    have hpos : 0 < K j / (νh : ℝ) := div_pos (hK j) hνhR
    rw [spectralGridPoint_apply, abs_le]; constructor <;> nlinarith [hkj.1, hkj.2, hstep_eq]
  calc ∑ j : Fin 3, ‖(k - spectralGridPoint K νh β) j‖ ^ 2
      = ∑ j : Fin 3, |k j - spectralGridPoint K νh β j| ^ 2 := by simp [Real.norm_eq_abs]
    _ ≤ ∑ j : Fin 3, (K j / (νh : ℝ)) ^ 2 := Finset.sum_le_sum fun j _ ↦
        sq_le_sq' (by linarith [abs_nonneg (k j - spectralGridPoint K νh β j), hcoord j])
          (hcoord j)
    _ ≤ ((∑ j : Fin 3, K j) / (νh : ℝ)) ^ 2 := by
        rw [Fin.sum_univ_three, Fin.sum_univ_three, div_pow, div_pow, div_pow, div_pow,
          ← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith [hK 0, hK 1, hK 2]) (sq_nonneg _)

/-- Narrow convergence `m_G^ν → m_G` of the midpoint-discretized spectral measures as `ν̂_s → ∞`. -/
theorem tendsto_discretizedSpectralMeasure {Kmin Kmax K : Fin 3 → ℝ} {s : Space3 → ℝ}
    (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) :
    Tendsto (fun νh : ℕ ↦ discretizedSpectralMeasure K s νh) atTop
      (𝓝 (spectralFiniteMeasure s hs.integrable_s)) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  let g : Space3 → ℝ := fun k ↦ s k * f k
  have hKpos := hs.k_pos
  have hKnn : ∀ j : Fin 3, 0 ≤ K j := fun j ↦ (hKpos j).le
  have hg_cont : Continuous g := hs.continuous_s.mul f.continuous
  have hg_int : Integrable g volume :=
    hg_cont.integrable_of_hasCompactSupport hs.hasCompactSupport_s.mul_right
  have hrhs : ∫ k : Space3, f k ∂(spectralFiniteMeasure s hs.integrable_s : Measure Space3) =
      ∫ k : Space3, g k := by
    have hmeas : Measurable fun k : Space3 ↦ ENNReal.ofReal (s k) :=
      ENNReal.measurable_ofReal.comp hs.continuous_s.measurable
    rw [spectralFiniteMeasure_toMeasure, integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦ by
      simp [g, ENNReal.toReal_ofReal (hs.nonneg k)])
  rw [hrhs, Metric.tendsto_atTop]; intro ε hε
  let V : ℝ := ∏ j : Fin 3, (2 * K j)
  have hVpos : 0 < V := Finset.prod_pos fun j _ ↦ mul_pos zero_lt_two (hKpos j)
  let ε' : ℝ := ε / (2 * V)
  have huc : UniformContinuousOn g (spectralClosedBox K) :=
    (isCompact_spectralClosedBox K).uniformContinuousOn_of_continuous hg_cont.continuousOn
  rcases Metric.uniformContinuousOn_iff.mp huc ε' (div_pos hε (mul_pos zero_lt_two hVpos)) with
    ⟨δ, hδ, hδ_uc⟩
  rcases exists_nat_gt ((∑ j : Fin 3, K j) / δ) with ⟨N₀, hN₀⟩
  refine ⟨max 1 N₀, fun νh hνh_ge ↦ ?_⟩
  have hνh_pos : 0 < νh := lt_of_lt_of_le zero_lt_one ((le_max_left 1 N₀).trans hνh_ge)
  have hmesh_lt : (∑ j : Fin 3, K j) / (νh : ℝ) < δ := by
    have hN₀_le : (N₀ : ℝ) ≤ (νh : ℝ) := by exact_mod_cast ((le_max_right 1 N₀).trans hνh_ge)
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hνh_pos)]
    nlinarith [(div_lt_iff₀ hδ).mp hN₀]
  have hlhs : ∫ k : Space3, f k ∂(discretizedSpectralMeasure K s νh : Measure Space3) =
      ∑ β : SpectralGrid νh, spectralStepVol K νh * g (spectralGridPoint K νh β) := by
    rw [integral_discretizedSpectralMeasure hKnn hs.nonneg νh]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [spectralSampleWeight_def]; dsimp [g]; ring
  have hint_split : ∫ k : Space3, g k =
      ∑ β : SpectralGrid νh, ∫ k in spectralCell3D K νh β, g k := by
    have hvan : ∀ k ∉ (⋃ β ∈ (Finset.univ : Finset (SpectralGrid νh)), spectralCell3D K νh β),
        g k = 0 := fun k hk_not ↦ by
      have hk_open : k ∉ spectralOpenBox K := fun hk_in ↦
        hk_not (by simpa using spectralOpenBox_subset_iUnion_spectralCell3D hKpos hνh_pos hk_in)
      simp [g, hs.vanish_outside_spectralOpenBox hk_open]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan,
      integral_biUnion_finset Finset.univ (fun β _ ↦ measurableSet_spectralCell3D K νh β)
        (fun _ _ _ _ hne ↦ disjoint_spectralCell3D K hKpos hne) (fun _ _ ↦ hg_int.integrableOn)]
  rw [hlhs, hint_split, Real.dist_eq, ← Finset.sum_sub_distrib]
  have hcell_bound : ∀ β : SpectralGrid νh,
      |spectralStepVol K νh * g (spectralGridPoint K νh β) -
          ∫ k in spectralCell3D K νh β, g k| ≤ ε' * spectralStepVol K νh := fun β ↦ by
    have hvol := volume_spectralCell3D hKnn β
    have hlt_top : volume (spectralCell3D K νh β) < ⊤ := hvol ▸ ENNReal.ofReal_lt_top
    have hstep_pos : 0 < spectralStepVol K νh := spectralStepVol_pos hKpos hνh_pos
    have hconst : spectralStepVol K νh * g (spectralGridPoint K νh β) =
        ∫ _ in spectralCell3D K νh β, g (spectralGridPoint K νh β) := by
      rw [setIntegral_const, Measure.real, hvol, ENNReal.toReal_ofReal hstep_pos.le, smul_eq_mul]
    rw [hconst, ← integral_sub (integrableOn_const hlt_top.ne) hg_int.integrableOn]
    have hpt_closed : spectralGridPoint K νh β ∈ spectralClosedBox K :=
      spectralOpenBox_subset_spectralClosedBox K (spectralGridPoint_mem_spectralOpenBox hKpos β)
    have hnorm := norm_setIntegral_le_of_norm_le_const (C := ε')
      (f := fun k ↦ g (spectralGridPoint K νh β) - g k) hlt_top fun k hk ↦ by
      rw [← dist_eq_norm]
      exact (hδ_uc _ hpt_closed k (spectralCell3D_subset_spectralClosedBox hKpos β hk)
        (by rw [dist_comm, dist_eq_norm]
            exact (norm_sub_spectralGridPoint_le hKpos hk).trans_lt hmesh_lt)).le
    simpa [Real.norm_eq_abs, Measure.real, hvol, ENNReal.toReal_ofReal hstep_pos.le,
      mul_comm] using hnorm
  have hvol_sum : ((2 * νh) ^ 3 : ℝ) * spectralStepVol K νh = V := by
    have : (νh : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hνh_pos.ne'
    rw [spectralStepVol_def]; dsimp [V]
    rw [Fin.prod_univ_three, Fin.prod_univ_three, spectralStep_def, spectralStep_def,
      spectralStep_def]; field_simp
  calc |∑ β : SpectralGrid νh,
          (spectralStepVol K νh * g (spectralGridPoint K νh β) -
            ∫ k in spectralCell3D K νh β, g k)|
      ≤ ∑ _β : SpectralGrid νh, ε' * spectralStepVol K νh :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ ↦ hcell_bound β)
    _ = ε' * (((2 * νh) ^ 3 : ℝ) * spectralStepVol K νh) := by
        rw [Finset.sum_const, Finset.card_univ, card_spectralGrid, nsmul_eq_mul]; push_cast; ring
    _ = ε / 2 := by rw [hvol_sum]; dsimp [ε']; field_simp
    _ < ε := half_lt_self hε

/-- Convergence `η_ν → 1` of the total discretized spectral mass as `ν̂_s → ∞`. -/
theorem tendsto_spectralSampleMass {Kmin Kmax K : Fin 3 → ℝ} {s : Space3 → ℝ}
    (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) :
    Tendsto (fun νh : ℕ ↦ spectralSampleMass K s νh) atTop (𝓝 1) := by
  have ht := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_discretizedSpectralMeasure hs)) (BoundedContinuousFunction.const Space3 (1 : ℝ))
  have hlhs : (fun νh : ℕ ↦ ∫ k : Space3, (BoundedContinuousFunction.const Space3 (1 : ℝ)) k
      ∂(discretizedSpectralMeasure K s νh : Measure Space3)) =
      fun νh : ℕ ↦ spectralSampleMass K s νh := by
    ext νh; change ∫ _ : Space3, (1 : ℝ) ∂_ = _
    rw [integral_const, smul_eq_mul, mul_one,
      discretizedSpectralMeasure_real_univ (fun j ↦ (hs.k_pos j).le) hs.nonneg νh]
  have hrhs : ∫ k : Space3, (BoundedContinuousFunction.const Space3 (1 : ℝ)) k
      ∂(spectralFiniteMeasure s hs.integrable_s : Measure Space3) = 1 := by
    change ∫ _ : Space3, (1 : ℝ) ∂_ = 1
    simpa [hs.spectralCorrelation_zero] using hs.integral_cos_spectralFiniteMeasure 0
  rwa [hlhs, hrhs] at ht

/-- For any tolerance `ε_s > 0`, choosing `ν̂_s` sufficiently large guarantees both
`|η_ν - 1| ≤ ε_s` and strict positivity `0 < η_ν`. -/
theorem exists_spectralSampleMass_approx_one {Kmin Kmax K : Fin 3 → ℝ} {s : Space3 → ℝ}
    (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) {εs : ℝ} (hεs : 0 < εs) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ νh : ℕ, N ≤ νh →
      |spectralSampleMass K s νh - 1| ≤ εs ∧ 0 < spectralSampleMass K s νh := by
  rcases Metric.tendsto_atTop.mp (tendsto_spectralSampleMass hs) (min εs (1 / 2))
    (lt_min hεs (by positivity)) with ⟨N₀, hN₀⟩
  refine ⟨max 1 N₀, le_max_left 1 N₀, fun νh hνh ↦ ?_⟩
  have hdist := hN₀ νh ((le_max_right 1 N₀).trans hνh)
  rw [Real.dist_eq] at hdist
  exact ⟨hdist.le.trans (min_le_left _ _),
    by linarith [(abs_lt.mp (hdist.trans_le (min_le_right _ _))).1]⟩

/-- Unconditional strict positivity `0 < η_ν` for every `ν̂_s ≥ 1` whenever `s` is strictly
positive throughout the open spectral box `𝕂`. -/
theorem spectralSampleMass_pos_of_pos_on_openBox {K : Fin 3 → ℝ} {s : Space3 → ℝ}
    (hK : ∀ j : Fin 3, 0 < K j) (hs_pos : ∀ k ∈ spectralOpenBox K, 0 < s k) {νh : ℕ}
    (hνh : 0 < νh) : 0 < spectralSampleMass K s νh := by
  rw [spectralSampleMass_def]
  exact Finset.sum_pos (fun β _ ↦ by
      rw [spectralSampleWeight_def]
      exact mul_pos (spectralStepVol_pos hK hνh)
        (hs_pos _ (spectralGridPoint_mem_spectralOpenBox hK β)))
    ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩

/-! ### 3. Coarse-Grid Interior-Zero Counterexample for Spectral Mass Positivity -/

/-- One-dimensional normalized smooth-cutoff polynomial factor on `[-1, 1]` vanishing at the
coarse midpoint coordinates `±1 / 2`. -/
def interiorZero1DFactor (t : ℝ) : ℝ :=
  (315 / 13 : ℝ) * max (1 - t ^ 2) 0 ^ 2 * (t ^ 2 - 1 / 4) ^ 2

theorem interiorZero1DFactor_def (t : ℝ) :
    interiorZero1DFactor t = (315 / 13 : ℝ) * max (1 - t ^ 2) 0 ^ 2 * (t ^ 2 - 1 / 4) ^ 2 := by
  unfold interiorZero1DFactor; rfl

/-- Separable 3D spectral density on `[-1, 1]³` vanishing at all `8` midpoint nodes when `ν_s = 2`
(`ν̂_s = 1`). -/
def interiorZeroSpectralDensity (k : Space3) : ℝ :=
  ∏ j : Fin 3, interiorZero1DFactor (k j)

theorem interiorZeroSpectralDensity_def (k : Space3) :
    interiorZeroSpectralDensity k = ∏ j : Fin 3, interiorZero1DFactor (k j) := by
  unfold interiorZeroSpectralDensity; rfl

@[simp]
theorem interiorZeroSpectralDensity_apply (k : Space3) :
    interiorZeroSpectralDensity k = ∏ j : Fin 3, interiorZero1DFactor (k j) := by
  unfold interiorZeroSpectralDensity; rfl

/-- Lebesgue integral on `Space3 = EuclideanSpace ℝ (Fin 3)` equals the product integral on
`Fin 3 → ℝ`. -/
theorem integral_space3_eq_pi (F : Space3 → ℝ) :
    ∫ k : Space3, F k = ∫ x : Fin 3 → ℝ, F (WithLp.toLp 2 x) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 3)
  simpa using hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding
    (fun x : Fin 3 → ℝ ↦ F (WithLp.toLp 2 x))

private lemma interiorZero1DFactor_eq_zero_of_lt {t : ℝ} (ht : 1 < |t|) :
    interiorZero1DFactor t = 0 := by
  have ht2 : 1 < t ^ 2 := by have := sq_lt_sq.mpr (by simpa using ht : |1| < |t|); linarith
  rw [interiorZero1DFactor_def, max_eq_right (by linarith)]; ring

private lemma interiorZero1DFactor_pos_of_mem {t : ℝ} (ht : |t| < 1) (hne : |t| ≠ 1 / 2) :
    0 < interiorZero1DFactor t := by
  have ht2 : t ^ 2 < 1 := by have := sq_lt_sq.mpr (by simpa using ht : |t| < |1|); linarith
  have hmax : 0 < max (1 - t ^ 2) 0 := lt_max_of_lt_left (by linarith)
  have hsub : t ^ 2 - 1 / 4 ≠ 0 := fun heq ↦ hne (by
    have hsq : |t| ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg t])
  rw [interiorZero1DFactor_def]
  exact mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hmax)) (sq_pos_of_ne_zero hsub)

private lemma integral_interiorZero1DFactor : ∫ t : ℝ, interiorZero1DFactor t = 1 := by
  have hvan : ∀ t ∉ Icc (-1 : ℝ) 1, interiorZero1DFactor t = 0 := fun t ht ↦
    interiorZero1DFactor_eq_zero_of_lt (not_le.mp fun hle ↦ ht (abs_le.mp hle))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  let p0 : ℝ → ℝ := fun u ↦
    (315 / 13 : ℝ) * (u ^ 8 - 5 / 2 * u ^ 6 + 33 / 16 * u ^ 4 - 5 / 8 * u ^ 2 + 1 / 16)
  let F : ℝ → ℝ := fun x ↦
    (315 / 13 : ℝ) * (x ^ 9 / 9 - 5 / 14 * x ^ 7 + 33 / 80 * x ^ 5 - 5 / 24 * x ^ 3 + 1 / 16 * x)
  have hcongr : ∫ u in (-1 : ℝ)..1, interiorZero1DFactor u = ∫ u in (-1 : ℝ)..1, p0 u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    rw [interiorZero1DFactor_def, max_eq_left (by linarith)]; dsimp [p0]; ring
  have hd : ∀ u ∈ uIcc (-1 : ℝ) 1, HasDerivAt F (p0 u) u := fun u _ ↦ by
    refine ((((hasDerivAt_pow 9 u).div_const 9).fun_sub
      (((hasDerivAt_pow 7 u).const_mul (5 / 14 : ℝ)))).fun_add
      (((hasDerivAt_pow 5 u).const_mul (33 / 80 : ℝ))) |>.fun_sub
      (((hasDerivAt_pow 3 u).const_mul (5 / 24 : ℝ))) |>.fun_add
      ((hasDerivAt_id u).const_mul (1 / 16 : ℝ)) |>.const_mul (315 / 13 : ℝ)).congr_deriv ?_
    dsimp [p0]; ring
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by dsimp [p0]; fun_prop) _ _)]
  dsimp [F]; norm_num

/-- The separable density `interiorZeroSpectralDensity` satisfies all admissibility conditions
on `[-1, 1]³` (`K_j^min = 1 / 2`, `K_j^max = 2`, `K_j = 1`). -/
theorem isAdmissibleSpectralDensity_interiorZero :
    IsAdmissibleSpectralDensity (fun _ ↦ 1 / 2) (fun _ ↦ 2) (fun _ ↦ 1)
      interiorZeroSpectralDensity where
  kMin_pos _ := by norm_num
  kMin_lt_kMax _ := by norm_num
  k_mem _ := ⟨by norm_num, by norm_num⟩
  nonneg _ := Finset.prod_nonneg fun _ _ ↦ by unfold interiorZero1DFactor; positivity
  continuous_s := by unfold interiorZeroSpectralDensity interiorZero1DFactor; fun_prop
  tsupport_eq := by
    apply Subset.antisymm
    · refine closure_minimal (fun k hk ↦ (mem_spectralClosedBox_iff _ k).mpr fun j ↦ ?_)
        (isClosed_spectralClosedBox _)
      by_contra hj; apply hk; rw [interiorZeroSpectralDensity_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ j)
        (interiorZero1DFactor_eq_zero_of_lt (not_le.mp fun hle ↦ hj (abs_le.mp hle)))
    · intro k hk; rw [mem_spectralClosedBox_iff] at hk
      let seq : ℕ → Space3 := fun n ↦ (1 - 1 / ((n : ℝ) + 2)) • k
      have htend : Tendsto seq atTop (𝓝 k) := by
        have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa [seq] using h1.smul_const k
      have hev_coord : ∀ j : Fin 3, ∀ᶠ n : ℕ in atTop, interiorZero1DFactor (seq n j) ≠ 0 := by
        intro j
        have hkj : |k j| ≤ 1 := abs_le.mpr (hk j)
        have hlt1 : ∀ n : ℕ, |seq n j| < 1 := fun n ↦ by
          have hsp : 0 < 1 - 1 / ((n : ℝ) + 2) :=
            sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
          have hsl : 1 - 1 / ((n : ℝ) + 2) < 1 := sub_lt_self 1 (by positivity)
          have habs : |seq n j| = (1 - 1 / ((n : ℝ) + 2)) * |k j| := by
            change |(1 - 1 / ((n : ℝ) + 2)) * k j| = _; rw [abs_mul, abs_of_pos hsp]
          nlinarith [abs_nonneg (k j)]
        by_cases hhalf : |k j| = 1 / 2
        · refine Filter.Eventually.of_forall fun n ↦
            (interiorZero1DFactor_pos_of_mem (hlt1 n) ?_).ne'
          have hsp : 0 < 1 - 1 / ((n : ℝ) + 2) :=
            sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
          have hsl : 1 - 1 / ((n : ℝ) + 2) < 1 := sub_lt_self 1 (by positivity)
          have habs : |seq n j| = (1 - 1 / ((n : ℝ) + 2)) * (1 / 2) := by
            change |(1 - 1 / ((n : ℝ) + 2)) * k j| = _; rw [abs_mul, abs_of_pos hsp, hhalf]
          linarith
        · have htend_abs : Tendsto (fun n : ℕ ↦ |seq n j|) atTop (𝓝 |k j|) :=
            (continuous_abs.comp
              (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j)).continuousAt.tendsto.comp htend
          filter_upwards [htend_abs.eventually_ne hhalf] with n hne
          exact (interiorZero1DFactor_pos_of_mem (hlt1 n) hne).ne'
      refine mem_closure_of_tendsto htend ?_
      filter_upwards [Filter.eventually_all.mpr hev_coord] with n hn
      rw [Function.mem_support, interiorZeroSpectralDensity_apply]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hn j
  integral_eq_one := by
    rw [integral_space3_eq_pi, show (fun x : Fin 3 → ℝ ↦ interiorZeroSpectralDensity
        (WithLp.toLp 2 x)) = fun x : Fin 3 → ℝ ↦ ∏ j : Fin 3, interiorZero1DFactor (x j) by
      ext x; simp [interiorZeroSpectralDensity_apply],
      MeasureTheory.integral_fintype_prod_volume_eq_pow, integral_interiorZero1DFactor]
    norm_num
  quadrant_symm j k := by
    simp only [interiorZeroSpectralDensity_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [interiorZero1DFactor_def]
    · simp [quadrantFlip_apply_ne hij]
  integrable_corr j := by
    have hvan1d : ∀ ζ t : ℝ, t ∉ Icc (-1 : ℝ) 1 →
        Real.cos (ζ * t) * interiorZero1DFactor t = 0 := fun ζ t ht ↦ by
      rw [interiorZero1DFactor_eq_zero_of_lt (not_le.mp fun hle ↦ ht (abs_le.mp hle)), mul_zero]
    let g1 : ℝ → ℝ := fun ζ ↦ ∫ t in (-1 : ℝ)..1, Real.cos (ζ * t) * interiorZero1DFactor t
    have h1d_eq : ∀ ζ : ℝ, spectralCorrelation interiorZeroSpectralDensity
        (ζ • EuclideanSpace.single j (1 : ℝ)) = g1 ζ := fun ζ ↦ by
      rw [spectralCorrelation_def, integral_space3_eq_pi]
      let fj : Fin 3 → ℝ → ℝ := fun i u ↦
        if i = j then Real.cos (ζ * u) * interiorZero1DFactor u else interiorZero1DFactor u
      have hfn : (fun x : Fin 3 → ℝ ↦
          Real.cos (inner ℝ (WithLp.toLp 2 x) (ζ • EuclideanSpace.single j (1 : ℝ))) *
            interiorZeroSpectralDensity (WithLp.toLp 2 x)) =
          fun x ↦ ∏ i : Fin 3, fj i (x i) := by
        ext x
        have hi : inner ℝ (WithLp.toLp 2 x) (ζ • EuclideanSpace.single j (1 : ℝ)) = ζ * x j := by
          rw [inner_smul_right, EuclideanSpace.inner_single_right]; simp
        rw [hi, interiorZeroSpectralDensity_apply,
          ← Finset.mul_prod_erase Finset.univ (fun i ↦ fj i (x i)) (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ (fun i ↦ interiorZero1DFactor (x i))
            (Finset.mem_univ j)]
        have her : ∏ i ∈ Finset.univ.erase j, fj i (x i) =
            ∏ i ∈ Finset.univ.erase j, interiorZero1DFactor (x i) :=
          Finset.prod_congr rfl fun i hi' ↦ by simp [fj, Finset.ne_of_mem_erase hi']
        have hj0 : fj j (x j) = Real.cos (ζ * x j) * interiorZero1DFactor (x j) := by simp [fj]
        rw [hj0, her, mul_assoc]
      rw [hfn, MeasureTheory.integral_fintype_prod_volume_eq_prod,
        ← Finset.mul_prod_erase Finset.univ (fun i ↦ ∫ u : ℝ, fj i u) (Finset.mem_univ j)]
      have herI : ∏ i ∈ Finset.univ.erase j, (∫ u : ℝ, fj i u) = 1 :=
        Finset.prod_eq_one fun i hi' ↦ by
          have hne := Finset.ne_of_mem_erase hi'
          simpa [fj, hne] using integral_interiorZero1DFactor
      have hjI : (∫ u : ℝ, fj j u) = ∫ u : ℝ, Real.cos (ζ * u) * interiorZero1DFactor u := by
        simp [fj]
      rw [hjI, herI, mul_one, ← setIntegral_eq_integral_of_forall_compl_eq_zero (hvan1d ζ),
        MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have hg1_cont : Continuous g1 := by
      dsimp [g1]; unfold interiorZero1DFactor
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (by fun_prop) (-1) 1
    rw [show (fun ζ : ℝ ↦ |spectralCorrelation interiorZeroSpectralDensity
        (ζ • EuclideanSpace.single j (1 : ℝ))|) = fun ζ ↦ |g1 ζ| by
      ext ζ; exact congrArg abs (h1d_eq ζ),
      show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm]
    refine IntegrableOn.union
      ((hg1_cont.abs.continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self) ?_
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
      8000).mono' hg1_cont.abs.measurable.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun ζ hζ ↦ ?_
    have hζ_pos : 0 < ζ := zero_lt_one.trans hζ
    have hζ_ne : ζ ≠ 0 := hζ_pos.ne'
    let p0 : ℝ → ℝ := fun u ↦
      (315 / 13 : ℝ) * (u ^ 8 - 5 / 2 * u ^ 6 + 33 / 16 * u ^ 4 - 5 / 8 * u ^ 2 + 1 / 16)
    let p1 : ℝ → ℝ := fun u ↦
      (315 / 13 : ℝ) * (8 * u ^ 7 - 15 * u ^ 5 + 33 / 4 * u ^ 3 - 5 / 4 * u)
    let p2 : ℝ → ℝ := fun u ↦
      (315 / 13 : ℝ) * (56 * u ^ 6 - 75 * u ^ 4 + 99 / 4 * u ^ 2 - 5 / 4)
    let Q : ℝ → ℝ := fun u ↦ p0 u * Real.sin (ζ * u) / ζ + p1 u * Real.cos (ζ * u) / ζ ^ 2
    have hg1_p0 : g1 ζ = ∫ u in (-1 : ℝ)..1, Real.cos (ζ * u) * p0 u := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
      have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
      rw [interiorZero1DFactor_def, max_eq_left (by linarith)]; dsimp [p0]; ring
    have hdQ : ∀ u ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt Q (Real.cos (ζ * u) * p0 u + Real.cos (ζ * u) * p2 u / ζ ^ 2) u := fun u _ ↦ by
      have hp0 : HasDerivAt p0 (p1 u) u :=
        ((((hasDerivAt_pow 8 u).fun_sub ((hasDerivAt_pow 6 u).const_mul (5 / 2 : ℝ))).fun_add
          ((hasDerivAt_pow 4 u).const_mul (33 / 16 : ℝ)) |>.fun_sub
          ((hasDerivAt_pow 2 u).const_mul (5 / 8 : ℝ)) |>.add_const (1 / 16 : ℝ)).const_mul
          (315 / 13 : ℝ)).congr_deriv (by dsimp [p1]; ring)
      have hp1 : HasDerivAt p1 (p2 u) u :=
        ((((hasDerivAt_pow 7 u).const_mul (8 : ℝ)).fun_sub
          ((hasDerivAt_pow 5 u).const_mul (15 : ℝ))).fun_add
          ((hasDerivAt_pow 3 u).const_mul (33 / 4 : ℝ)) |>.fun_sub
          ((hasDerivAt_id u).const_mul (5 / 4 : ℝ)) |>.const_mul
          (315 / 13 : ℝ)).congr_deriv (by dsimp [p2]; ring)
      have hsin : HasDerivAt (fun x ↦ Real.sin (ζ * x)) (Real.cos (ζ * u) * ζ) u := by
        simpa [mul_one] using ((hasDerivAt_id u).const_mul ζ).sin
      have hcos : HasDerivAt (fun x ↦ Real.cos (ζ * x)) (-Real.sin (ζ * u) * ζ) u := by
        simpa [mul_one] using ((hasDerivAt_id u).const_mul ζ).cos
      exact (((hp0.fun_mul hsin).div_const ζ).fun_add
        ((hp1.fun_mul hcos).div_const (ζ ^ 2))).congr_deriv (by field_simp; ring)
    have hint_p0 : IntervalIntegrable (fun u ↦ Real.cos (ζ * u) * p0 u) volume (-1) 1 :=
      Continuous.intervalIntegrable (by dsimp [p0]; fun_prop) _ _
    have hint_p2 : IntervalIntegrable (fun u ↦ Real.cos (ζ * u) * p2 u / ζ ^ 2) volume (-1) 1 :=
      Continuous.intervalIntegrable (by dsimp [p2]; fun_prop) _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdQ (hint_p0.add hint_p2)
    have hQ_end : Q 1 - Q (-1) = 0 := by
      have hp0_1 : p0 1 = 0 := by dsimp [p0]; norm_num
      have hp0_m1 : p0 (-1) = 0 := by dsimp [p0]; norm_num
      have hp1_1 : p1 1 = 0 := by dsimp [p1]; norm_num
      have hp1_m1 : p1 (-1) = 0 := by dsimp [p1]; norm_num
      dsimp [Q]; rw [hp0_1, hp0_m1, hp1_1, hp1_m1]; ring
    rw [intervalIntegral.integral_add hint_p0 hint_p2, hQ_end,
      intervalIntegral.integral_div] at hftc
    have hg1_ibp : g1 ζ = -(∫ u in (-1 : ℝ)..1, Real.cos (ζ * u) * p2 u) / ζ ^ 2 := by
      rw [hg1_p0, neg_div]; linarith
    have hbnd_p2 : ‖∫ u in (-1 : ℝ)..1, Real.cos (ζ * u) * p2 u‖ ≤ 4000 * |1 - (-1 : ℝ)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ ?_
      have hu' : u ∈ Icc (-1 : ℝ) 1 :=
        Ioc_subset_Icc_self (uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1) ▸ hu)
      have hu2 : 0 ≤ u ^ 2 ∧ u ^ 2 ≤ 1 := ⟨sq_nonneg u, by nlinarith [hu'.1, hu'.2]⟩
      have hu4 : 0 ≤ u ^ 4 ∧ u ^ 4 ≤ 1 := ⟨by positivity, by nlinarith [hu2.1, hu2.2]⟩
      have hu6 : 0 ≤ u ^ 6 ∧ u ^ 6 ≤ 1 := ⟨by positivity, by nlinarith [hu2.1, hu2.2, hu4.2]⟩
      have hp2_le : |p2 u| ≤ 4000 := abs_le.mpr
        ⟨by dsimp [p2]; linarith, by dsimp [p2]; linarith⟩
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [abs_cos_le_one (ζ * u), abs_nonneg (p2 u)]
    rw [Real.norm_eq_abs, abs_abs, hg1_ibp, neg_div, abs_neg, abs_div,
      abs_of_pos (sq_pos_of_pos hζ_pos), Real.rpow_neg hζ_pos.le, Real.rpow_ofNat,
      ← div_eq_mul_inv]
    rw [Real.norm_eq_abs] at hbnd_p2
    exact div_le_div_of_nonneg_right (by norm_num at hbnd_p2; exact hbnd_p2) (sq_nonneg _)

/-- At the coarse even grid size `ν_s = 2` (`ν̂_s = 1`), the admissible density
`interiorZeroSpectralDensity` has zero midpoint sample mass `η_8 = 0`. -/
theorem spectralSampleMass_interiorZero_one_eq_zero :
    spectralSampleMass (fun _ ↦ 1) interiorZeroSpectralDensity 1 = 0 := by
  rw [spectralSampleMass_def]
  refine Finset.sum_eq_zero fun β _ ↦ ?_
  rw [spectralSampleWeight_def, interiorZeroSpectralDensity_apply]
  have hzero : interiorZero1DFactor (spectralGridPoint (fun _ ↦ 1) 1 β 0) = 0 := by
    have hb2 := (β 0).2
    have hb : (β 0).1 = 0 ∨ (β 0).1 = 1 := by omega
    rw [spectralGridPoint_apply, spectralStep_def, interiorZero1DFactor_def]
    rcases hb with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  rw [Fin.prod_univ_three, hzero, zero_mul, zero_mul, mul_zero]

/-! ### 4. Dimensionless Spectral Density and Rescaling Identities -/

/-- Inverse scaling relation `s(k) = (K₁ K₂ K₃)⁻¹ χ(k₁ / K₁, k₂ / K₂, k₃ / K₃)`. -/
theorem s_eq_inv_prod_mul_dimensionlessDensity {K : Fin 3 → ℝ} (hK : ∀ j : Fin 3, K j ≠ 0)
    (s : Space3 → ℝ) (k : Space3) :
    s k = (∏ j : Fin 3, K j)⁻¹ *
      dimensionlessDensity K s (WithLp.toLp 2 fun j : Fin 3 ↦ k j / K j) := by
  rw [dimensionlessDensity_apply]
  have hvec : (WithLp.toLp 2 fun j : Fin 3 ↦ K j * (k j / K j)) = k := by
    ext j; simp [mul_div_cancel₀ _ (hK j)]
  rw [hvec, ← mul_assoc, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hK j), one_mul]

/-- Nonnegativity `0 ≤ χ(τ)` of the dimensionless spectral density. -/
theorem IsAdmissibleSpectralDensity.dimensionlessDensity_nonneg {Kmin Kmax K : Fin 3 → ℝ}
    {s : Space3 → ℝ} (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) (τ : Space3) :
    0 ≤ dimensionlessDensity K s τ := by
  rw [dimensionlessDensity_apply]
  exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ (hs.k_pos j).le) (hs.nonneg _)

/-- Continuity of the dimensionless spectral density `χ` on `ℝ³`. -/
theorem IsAdmissibleSpectralDensity.continuous_dimensionlessDensity {Kmin Kmax K : Fin 3 → ℝ}
    {s : Space3 → ℝ} (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) :
    Continuous (dimensionlessDensity K s) := by
  rw [show dimensionlessDensity K s = fun τ ↦
      (∏ j : Fin 3, K j) * s ((PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).symm
        (fun j ↦ K j * τ j)) by ext τ; rw [dimensionlessDensity_apply]; rfl]
  exact continuous_const.mul (hs.continuous_s.comp
    ((PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun j ↦ continuous_const.mul (PiLp.continuous_apply 2 _ j))))

/-- Quadrant symmetry `χ(τ_{{-j}}) = χ(τ)` of the dimensionless spectral density. -/
theorem IsAdmissibleSpectralDensity.dimensionlessDensity_quadrant_symm {Kmin Kmax K : Fin 3 → ℝ}
    {s : Space3 → ℝ} (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) (j : Fin 3) (τ : Space3) :
    dimensionlessDensity K s (quadrantFlip j τ) = dimensionlessDensity K s τ := by
  rw [dimensionlessDensity_apply, dimensionlessDensity_apply]
  have hflip : (WithLp.toLp 2 fun i : Fin 3 ↦ K i * quadrantFlip j τ i) =
      quadrantFlip j (WithLp.toLp 2 fun i : Fin 3 ↦ K i * τ i) := by
    ext i; by_cases hij : i = j
    · subst hij; simp
    · simp [quadrantFlip_apply_ne hij]
  rw [hflip, hs.quadrant_symm]

/-- Evenness `χ(-τ) = χ(τ)` of the dimensionless spectral density. -/
theorem IsAdmissibleSpectralDensity.dimensionlessDensity_even {Kmin Kmax K : Fin 3 → ℝ}
    {s : Space3 → ℝ} (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) (τ : Space3) :
    dimensionlessDensity K s (-τ) = dimensionlessDensity K s τ := by
  rw [dimensionlessDensity_apply, dimensionlessDensity_apply, show
    (WithLp.toLp 2 fun j : Fin 3 ↦ K j * (-τ) j) = -(WithLp.toLp 2 fun j : Fin 3 ↦ K j * τ j) by
      ext j; simp [mul_neg], hs.even_s]

/-- Topological support `closure (support χ) = [-1, 1]³` of the dimensionless spectral density. -/
theorem IsAdmissibleSpectralDensity.tsupport_dimensionlessDensity {Kmin Kmax K : Fin 3 → ℝ}
    {s : Space3 → ℝ} (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) :
    closure (Function.support (dimensionlessDensity K s)) = spectralClosedBox (fun _ ↦ 1) := by
  have hKpos := hs.k_pos
  have hKne : ∀ j : Fin 3, K j ≠ 0 := fun j ↦ (hKpos j).ne'
  let scaleHomeo : Space3 ≃ₜ Space3 :=
    { toFun := fun τ ↦ WithLp.toLp 2 fun j ↦ K j * τ j
      invFun := fun k ↦ WithLp.toLp 2 fun j ↦ k j / K j
      left_inv := fun τ ↦ by ext j; simp [mul_div_cancel_left₀ _ (hKne j)]
      right_inv := fun k ↦ by ext j; simp [mul_div_cancel₀ _ (hKne j)]
      continuous_toFun := (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun j ↦ continuous_const.mul (PiLp.continuous_apply 2 _ j))
      continuous_invFun := (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun j ↦ (PiLp.continuous_apply 2 _ j).div_const _) }
  have hscale : ∀ τ : Space3, scaleHomeo τ = WithLp.toLp 2 fun j ↦ K j * τ j := fun _ ↦ rfl
  have hsupp : Function.support (dimensionlessDensity K s) =
      scaleHomeo ⁻¹' Function.support s := by
    ext τ
    have hprod : ∏ j : Fin 3, K j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hKne j
    simp [Function.mem_support, dimensionlessDensity_apply, hprod, hscale]
  rw [hsupp, ← scaleHomeo.preimage_closure, hs.tsupport_eq]
  ext τ
  simp only [Set.mem_preimage, mem_spectralClosedBox_iff, hscale, Set.mem_Icc]
  exact forall_congr' fun j ↦
    ⟨fun h ↦ ⟨by nlinarith [hKpos j, h.1], by nlinarith [hKpos j, h.2]⟩,
      fun h ↦ ⟨by nlinarith [hKpos j, h.1], by nlinarith [hKpos j, h.2]⟩⟩

/-- Unit total integral `∫_{ℝ³} χ(τ) dτ = 1` of the dimensionless spectral density. -/
theorem IsAdmissibleSpectralDensity.integral_dimensionlessDensity_eq_one {Kmin Kmax K : Fin 3 → ℝ}
    {s : Space3 → ℝ} (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) :
    ∫ τ : Space3, dimensionlessDensity K s τ = 1 := by
  have hKpos := hs.k_pos
  rw [integral_space3_eq_pi, show (fun x : Fin 3 → ℝ ↦ dimensionlessDensity K s (WithLp.toLp 2 x))
      = fun x : Fin 3 → ℝ ↦ (∏ j : Fin 3, K j) * s (WithLp.toLp 2 fun j ↦ K j * x j) by
    ext x; simp [dimensionlessDensity_apply], integral_const_mul]
  let μs : Measure (Fin 3 → ℝ) := ENNReal.ofReal (∏ j : Fin 3, K j) •
    (volume : Measure (Fin 3 → ℝ)).map (fun x (j : Fin 3) ↦ K j * x j)
  have hμs : μs = (volume : Measure (Fin 3 → ℝ)) := by
    refine (Measure.pi_eq (μ := fun _ : Fin 3 ↦ (volume : Measure ℝ)) fun A _ ↦ ?_).symm
    have h1d : ∀ j : Fin 3, (volume : Measure ℝ).map (K j * ·) =
        ENNReal.ofReal (K j)⁻¹ • (volume : Measure ℝ) := fun j ↦ by
      simpa [abs_inv, abs_of_pos (hKpos j)] using Real.map_volume_mul_left (hKpos j).ne'
    have : ∀ j : Fin 3, SigmaFinite ((volume : Measure ℝ).map (K j * ·)) := fun j ↦ by
      rw [h1d j, show ENNReal.ofReal (K j)⁻¹ • (volume : Measure ℝ) =
        Real.toNNReal (K j)⁻¹ • (volume : Measure ℝ) by rfl]
      infer_instance
    have hmap_pi : (volume : Measure (Fin 3 → ℝ)).map (fun x (j : Fin 3) ↦ K j * x j) =
        Measure.pi fun j : Fin 3 ↦ (volume : Measure ℝ).map (K j * ·) :=
      Measure.pi_map_pi fun _ ↦ (measurable_const.mul measurable_id).aemeasurable
    simp only [μs, smul_apply, smul_eq_mul, hmap_pi, Measure.pi_pi]
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (hKpos j).le, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [h1d j, smul_apply, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (hKpos j).le,
      mul_inv_cancel₀ (hKpos j).ne', ENNReal.ofReal_one, one_mul]
  have hint_eq : ∫ y : Fin 3 → ℝ, s (WithLp.toLp 2 y) =
      (∏ j : Fin 3, K j) * ∫ x : Fin 3 → ℝ, s (WithLp.toLp 2 fun j ↦ K j * x j) := by
    have hmeas_s : AEStronglyMeasurable (fun y : Fin 3 → ℝ ↦ s (WithLp.toLp 2 y))
        ((volume : Measure (Fin 3 → ℝ)).map (fun x (j : Fin 3) ↦ K j * x j)) :=
      (hs.continuous_s.comp
        (PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).symm.continuous).measurable.aestronglyMeasurable
    have hmeas_sc : AEMeasurable (fun x : Fin 3 → ℝ ↦ fun j : Fin 3 ↦ K j * x j) volume :=
      (by fun_prop : Measurable fun x : Fin 3 → ℝ ↦ fun j : Fin 3 ↦ K j * x j).aemeasurable
    calc ∫ y : Fin 3 → ℝ, s (WithLp.toLp 2 y)
        = ∫ y : Fin 3 → ℝ, s (WithLp.toLp 2 y) ∂μs := by rw [hμs]
      _ = (∏ j : Fin 3, K j) * ∫ x : Fin 3 → ℝ, s (WithLp.toLp 2 fun j ↦ K j * x j) := by
          dsimp [μs]
          rw [integral_smul_measure, integral_map hmeas_sc hmeas_s, smul_eq_mul,
            ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ (hKpos j).le)]
  rw [← hint_eq, ← integral_space3_eq_pi, hs.integral_eq_one]

/-- Unit integral `∫_{[-1, 1]³} χ(τ) dτ = 1` over the dimensionless closed box. -/
theorem IsAdmissibleSpectralDensity.integral_unitClosedBox_dimensionlessDensity_eq_one
    {Kmin Kmax K : Fin 3 → ℝ} {s : Space3 → ℝ}
    (hs : IsAdmissibleSpectralDensity Kmin Kmax K s) :
    ∫ τ in spectralClosedBox (fun _ ↦ 1), dimensionlessDensity K s τ = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦ by
    by_contra hne; exact hτ (hs.tsupport_dimensionlessDensity ▸ subset_closure hne)]
  exact hs.integral_dimensionlessDensity_eq_one

/-- Exact equality `χ_β^Δ = s_β^Δ` between dimensionless and physical midpoint weights. -/
theorem unitSampleWeight_dimensionlessDensity (K : Fin 3 → ℝ) (s : Space3 → ℝ) (νh : ℕ)
    (β : SpectralGrid νh) :
    unitSampleWeight (dimensionlessDensity K s) νh β = spectralSampleWeight K s νh β := by
  rw [unitSampleWeight_def, dimensionlessDensity_apply, spectralSampleWeight_def,
    spectralStepVol_def, show (WithLp.toLp 2 fun j : Fin 3 ↦ K j * unitGridPoint νh β j) =
      spectralGridPoint K νh β by
    ext j; rw [WithLp.ofLp_toLp, unitGridPoint_apply, spectralGridPoint_apply_eq_mul_unitGridCoord],
    Fin.prod_univ_three, Fin.prod_univ_three, spectralStep_def, spectralStep_def, spectralStep_def]
  ring

/-- Equality of total sample masses `∑_{β ∈ ℬ} χ_β^Δ = η_ν`. -/
theorem sum_unitSampleWeight_dimensionlessDensity (K : Fin 3 → ℝ) (s : Space3 → ℝ) (νh : ℕ) :
    ∑ β : SpectralGrid νh, unitSampleWeight (dimensionlessDensity K s) νh β =
      spectralSampleMass K s νh := by
  rw [spectralSampleMass_def]
  exact Finset.sum_congr rfl fun β _ ↦ unitSampleWeight_dimensionlessDensity K s νh β

/-- Pushforward of the dimensionless discretized spectral measure `μ_G^ν` under
`τ ↦ (K₁ τ₁, K₂ τ₂, K₃ τ₃)` equals `m_G^ν`. -/
theorem map_dimensionlessDiscretizedMeasure (K : Fin 3 → ℝ) (s : Space3 → ℝ) (νh : ℕ) :
    (dimensionlessDiscretizedMeasure (dimensionlessDensity K s) νh).map
        (fun τ : Space3 ↦ WithLp.toLp 2 fun j : Fin 3 ↦ K j * τ j) =
      discretizedSpectralMeasure K s νh := by
  let scale : Space3 → Space3 := fun τ ↦ WithLp.toLp 2 fun j : Fin 3 ↦ K j * τ j
  have hscale_meas : Measurable scale :=
    ((PiLp.homeomorph 2 (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun j ↦ continuous_const.mul (PiLp.continuous_apply 2 _ j))).measurable
  apply FiniteMeasure.toMeasure_injective
  rw [FiniteMeasure.toMeasure_map, dimensionlessDiscretizedMeasure_def,
    discretizedSpectralMeasure_def, FiniteMeasure.toMeasure_sum, FiniteMeasure.toMeasure_sum,
    Measure.map_finset_sum hscale_meas.aemeasurable]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hpt : scale (unitGridPoint νh β) = spectralGridPoint K νh β := by
    ext j; rw [spectralGridPoint_apply_eq_mul_unitGridCoord]; simp [scale]
  rw [FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_smul, diracFiniteMeasure_toMeasure,
    diracFiniteMeasure_toMeasure, Measure.map_smul _ hscale_meas.aemeasurable,
    Measure.map_dirac, hpt, unitSampleWeight_dimensionlessDensity]

end Papers.arxiv_2106_07706

end
