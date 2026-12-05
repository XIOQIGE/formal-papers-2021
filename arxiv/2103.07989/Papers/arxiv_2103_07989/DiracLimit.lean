module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Rachinskii, Samiha Rouf, "Dynamics
   of SIR model with heterogeneous response to intervention policy", arXiv:2103.07989,
   https://arxiv.org/abs/2103.07989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2103_07989.EndemicContinuum

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Singular Dirac Limit of Endemic Equilibria and Truncated Gaussian Verification

This submodule builds on `EndemicContinuum` to formalize §3.4, §4 (`\label{density}`), and
Appendix 6.3 of Dmitrii Rachinskii and Samiha Rouf (`arXiv:2103.07989v1`), under standard Lean
axioms: probability measures of Preisach densities and Dirac convergence (`preisachProbMeasure`,
`diracProbMeasure`, `tendsto_preisachProbMeasure_dirac_iff`), uniform envelope concentration,
endpoint limits (`tendsto_endemicContinuumI_zero_dirac`, `tendsto_endemicContinuumI_one_dirac`),
Proposition 3 (`proposition_three`, `proposition_three_nhds_zero`), and weak convergence of the
truncated Gaussian family (`tendsto_preisachProbMeasure_truncatedGaussianDensity`,
`truncatedGaussianDensity_proposition_three_regimes`).

## Source correspondence

- Source file: `Paper_copy.tex` (`arXiv:2103.07989v1`).
- §3.4 (`\label{sigma}`, `\label{pre'}`, `\label{p2}`), §4 (`\label{density}`), and Appendix 6.3
  (`\label{c1}`–`\label{c4}`, `\label{I*0}`, `\label{I*1}`).

## Formalization notes

- Lines 1025 and 1034 (`arXiv:2103.07989v1`) print `I_{int} \le \rho(1 - 1 / R_0^{nat})` and
  `I_{nat} \le \rho(1 - 1 / R_0^{nat})` in Case 3 of `\label{I*0}` and `\label{I*1}` instead of
  `\ge` (cf. line 994). We formalize the repaired `\ge` condition and prove
  `exists_counterexample_diracLimit_case3_le_typo` refuting the literal printed third branch.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2103_07989

/-! ### 1. Canonical Probability Measures of Preisach Densities and Dirac Convergence -/

/-- Measure on `ℝ × ℝ` supported on `preisachTriangle` with density `q`. -/
noncomputable def preisachMeasure (q : ℝ × ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict preisachTriangle).withDensity (fun α ↦ ENNReal.ofReal (q α))

theorem preisachMeasure_def (q : ℝ × ℝ → ℝ) : preisachMeasure q =
    (volume.restrict preisachTriangle).withDensity (fun α ↦ ENNReal.ofReal (q α)) := by rfl

/-- Every `IsPreisachDensity` induces a probability measure on `ℝ × ℝ`. -/
theorem isProbabilityMeasure_preisachMeasure {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    IsProbabilityMeasure (preisachMeasure q) := ⟨by
  rw [preisachMeasure_def, MeasureTheory.withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hq.integrableOn
      ((ae_restrict_mem measurableSet_preisachTriangle).mono fun α hα ↦ (hq.2.1 α hα).le),
    hq.2.2.2, ENNReal.ofReal_one]⟩

/-- Canonical `ProbabilityMeasure (ℝ × ℝ)` associated with a Preisach density `q` on `Π`. -/
noncomputable def preisachProbMeasure {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    ProbabilityMeasure (ℝ × ℝ) := ⟨preisachMeasure q, isProbabilityMeasure_preisachMeasure hq⟩

@[simp, grind =]
theorem coe_preisachProbMeasure {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    (preisachProbMeasure hq : Measure (ℝ × ℝ)) = preisachMeasure q := by rfl

/-- Integrating `f : (ℝ × ℝ) →ᵇ ℝ` against `preisachProbMeasure hq` agrees with `∫_Π q(α) f(α)`. -/
theorem integral_preisachProbMeasure {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (f : (ℝ × ℝ) →ᵇ ℝ) : ∫ α, f α ∂(preisachProbMeasure hq : Measure (ℝ × ℝ)) =
      ∫ α in preisachTriangle, q α * f α := by
  rw [coe_preisachProbMeasure, preisachMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hq.1.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle fun α hα ↦ ?_
  rw [ENNReal.toReal_ofReal (hq.2.1 α hα).le, smul_eq_mul]

/-- Canonical Dirac `ProbabilityMeasure (ℝ × ℝ)` concentrated at `α_star`. -/
noncomputable def diracProbMeasure (α_star : ℝ × ℝ) : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨Measure.dirac α_star, Measure.dirac.isProbabilityMeasure⟩

@[simp, grind =]
theorem coe_diracProbMeasure (α_star : ℝ × ℝ) :
    (diracProbMeasure α_star : Measure (ℝ × ℝ)) = Measure.dirac α_star := by rfl

/-- Weak convergence to `diracProbMeasure α_star` via integrals of bounded continuous functions. -/
theorem tendsto_preisachProbMeasure_dirac_iff {ι : Type*} {F : Filter ι}
    {q : ι → ℝ × ℝ → ℝ} (hq : ∀ i, IsPreisachDensity (q i)) (α_star : ℝ × ℝ) :
    Tendsto (fun i ↦ preisachProbMeasure (hq i)) F (𝓝 (diracProbMeasure α_star)) ↔
      ∀ f : (ℝ × ℝ) →ᵇ ℝ,
        Tendsto (fun i ↦ ∫ α in preisachTriangle, q i α * f α) F (𝓝 (f α_star)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  exact forall_congr' fun f ↦ by
    simp only [integral_preisachProbMeasure (hq _) f, coe_diracProbMeasure, integral_dirac]

/-- The right-sided zero-limit filter on `{σ : ℝ // 0 < σ}` is nontrivial (`NeBot`). -/
theorem neBot_comap_pos_nhds_zero :
    Filter.NeBot (Filter.comap (Subtype.val : {σ : ℝ // 0 < σ} → ℝ) (𝓝 (0 : ℝ))) := by
  rw [Filter.comap_neBot_iff]; intro t ht
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨⟨ε / 2, half_pos hε⟩, hsub ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; exact half_lt_self hε

/-! ### 2. Portmanteau Set-Integral Convergence and Uniform Envelope Concentration -/

private lemma preisachProbMeasure_apply_eq_ofReal {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) :
    (preisachProbMeasure hq : Measure (ℝ × ℝ)) E =
      ENNReal.ofReal (∫ α in E ∩ preisachTriangle, q α) := by
  rw [coe_preisachProbMeasure, preisachMeasure_def, MeasureTheory.withDensity_apply _ hE,
    Measure.restrict_restrict hE]
  exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
    (hq.integrableOn.mono_set Set.inter_subset_right)
    ((ae_restrict_mem (hE.inter measurableSet_preisachTriangle)).mono
      fun α hα ↦ (hq.2.1 α hα.2).le)).symm

private lemma tendsto_setIntegral_dirac_indicator {ι : Type*} {F : Filter ι}
    {q : ι → ℝ × ℝ → ℝ} (hq : ∀ i, IsPreisachDensity (q i)) {α_star : ℝ × ℝ}
    (hlim : Tendsto (fun i ↦ preisachProbMeasure (hq i)) F (𝓝 (diracProbMeasure α_star)))
    {E : Set (ℝ × ℝ)} (hE : MeasurableSet E) (hsub : E ⊆ preisachTriangle)
    (hfront : α_star ∉ frontier E) :
    Tendsto (fun i ↦ ∫ α in E, q i α) F (𝓝 (E.indicator 1 α_star)) := by
  have hnull : (diracProbMeasure α_star : Measure (ℝ × ℝ)) (frontier E) = 0 := by
    rw [coe_diracProbMeasure, Measure.dirac_apply' _ isClosed_frontier.measurableSet,
      Set.indicator_of_notMem hfront]
  have htr := (ENNReal.tendsto_toReal (measure_ne_top _ E)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlim hnull)
  have hfun : (fun i ↦ ((preisachProbMeasure (hq i) : Measure (ℝ × ℝ)) E).toReal) =
      fun i ↦ ∫ α in E, q i α := funext fun i ↦ by
    rw [preisachProbMeasure_apply_eq_ofReal (hq i) hE, Set.inter_eq_self_of_subset_left hsub,
      ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg hE
        fun α hα ↦ ((hq i).2.1 α (hsub hα)).le)]
  have hval : ((diracProbMeasure α_star : Measure (ℝ × ℝ)) E).toReal = E.indicator 1 α_star := by
    rw [coe_diracProbMeasure, Measure.dirac_apply' _ hE]
    by_cases hm : α_star ∈ E
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Pi.one_apply, Pi.one_apply,
        ENNReal.toReal_one]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, ENNReal.toReal_zero]
  rwa [Function.comp_def, hfun, hval] at htr

private lemma isOpen_strictTriangle : IsOpen {α : ℝ × ℝ | 0 < α.1 ∧ α.1 < α.2 ∧ α.2 < 1} :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const))

/-- Uniform upper-envelope concentration below `I_{int} - ε`. -/
theorem eventually_upperEnvelopeR0_gt_of_tendsto_dirac {ι : Type*} {F : Filter ι}
    {Rnat Rint Inat Iint : ℝ} (hR : Rint < Rnat) {q : ι → ℝ × ℝ → ℝ}
    (hq : ∀ i, IsPreisachDensity (q i))
    (hlim : Tendsto (fun i ↦ preisachProbMeasure (hq i)) F (𝓝 (diracProbMeasure (Inat, Iint))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ I ≤ Iint - ε, Rnat - ε < upperEnvelopeR0 Rnat Rint (q i) I := by
  have hcl : (Inat, Iint) ∉ closure (preisachUpperSubtriangle (Iint - ε)) := fun hc ↦ by
    have hle : Iint ≤ Iint - ε := closure_minimal
      (fun _ (h : _ ∈ preisachUpperSubtriangle _) ↦ h.2)
      (isClosed_le continuous_snd continuous_const) hc
    linarith
  have hint := tendsto_setIntegral_dirac_indicator hq hlim
    (measurableSet_preisachUpperSubtriangle _) (preisachUpperSubtriangle_subset _)
    (fun hf ↦ hcl hf.1)
  rw [Set.indicator_of_notMem (fun hm ↦ hcl (subset_closure hm))] at hint
  have hR_lim : Tendsto (fun i ↦ upperEnvelopeR0 Rnat Rint (q i) (Iint - ε)) F (𝓝 Rnat) := by
    simpa [upperEnvelopeR0_def] using tendsto_const_nhds.sub (hint.const_mul (Rnat - Rint))
  filter_upwards [hR_lim.eventually (Ioi_mem_nhds (by linarith : Rnat - ε < Rnat))] with i hi I hI
  exact hi.trans_le (antitone_upperEnvelopeR0 hR.le (hq i) hI)

/-- Uniform upper-envelope concentration above `I_{int} + ε` under `0 < I_{nat} < I_{int} < 1`. -/
theorem eventually_upperEnvelopeR0_lt_of_tendsto_dirac {ι : Type*} {F : Filter ι}
    {Rnat Rint Inat Iint : ℝ} (hR : Rint < Rnat) (hInat : 0 < Inat) (hII : Inat < Iint)
    (hIint : Iint < 1) {q : ι → ℝ × ℝ → ℝ} (hq : ∀ i, IsPreisachDensity (q i))
    (hlim : Tendsto (fun i ↦ preisachProbMeasure (hq i)) F (𝓝 (diracProbMeasure (Inat, Iint))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ I ≥ Iint + ε, upperEnvelopeR0 Rnat Rint (q i) I < Rint + ε := by
  have hmem : (Inat, Iint) ∈ interior (preisachUpperSubtriangle (Iint + ε)) :=
    mem_interior.mpr ⟨{α | 0 < α.1 ∧ α.1 < α.2 ∧ α.2 < 1} ∩ {α | α.2 < Iint + ε},
      fun _ ⟨⟨h1, h12, h2⟩, hi⟩ ↦ ⟨⟨h1.le, h12, h2.le⟩, hi.le⟩,
      isOpen_strictTriangle.inter (isOpen_lt continuous_snd continuous_const),
      ⟨⟨hInat, hII, hIint⟩, show Iint < Iint + ε by linarith⟩⟩
  have hint := tendsto_setIntegral_dirac_indicator hq hlim
    (measurableSet_preisachUpperSubtriangle _) (preisachUpperSubtriangle_subset _)
    (fun hf ↦ hf.2 hmem)
  rw [Set.indicator_of_mem (interior_subset hmem), Pi.one_apply] at hint
  have hR_lim : Tendsto (fun i ↦ upperEnvelopeR0 Rnat Rint (q i) (Iint + ε)) F (𝓝 Rint) := by
    have h1 := (tendsto_const_nhds (x := Rnat)).sub (hint.const_mul (Rnat - Rint))
    rw [mul_one, sub_sub_cancel] at h1; simpa only [← upperEnvelopeR0_def] using h1
  filter_upwards [hR_lim.eventually (Iio_mem_nhds (by linarith : Rint < Rint + ε))] with i hi I hI
  exact (antitone_upperEnvelopeR0 hR.le (hq i) hI).trans_lt hi

/-- Uniform lower-envelope concentration below `I_{nat} - ε` under `0 < I_{nat} < I_{int} < 1`. -/
theorem eventually_lowerEnvelopeR0_gt_of_tendsto_dirac {ι : Type*} {F : Filter ι}
    {Rnat Rint Inat Iint : ℝ} (hR : Rint < Rnat) (hInat : 0 < Inat) (hII : Inat < Iint)
    (hIint : Iint < 1) {q : ι → ℝ × ℝ → ℝ} (hq : ∀ i, IsPreisachDensity (q i))
    (hlim : Tendsto (fun i ↦ preisachProbMeasure (hq i)) F (𝓝 (diracProbMeasure (Inat, Iint))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ I ≤ Inat - ε, Rnat - ε < lowerEnvelopeR0 Rnat Rint (q i) I := by
  have hmem : (Inat, Iint) ∈ interior (preisachLowerSubtriangle (Inat - ε)) :=
    mem_interior.mpr ⟨{α | 0 < α.1 ∧ α.1 < α.2 ∧ α.2 < 1} ∩ {α | Inat - ε < α.1},
      fun _ ⟨⟨h1, h12, h2⟩, hi⟩ ↦ ⟨⟨h1.le, h12, h2.le⟩, hi.le⟩,
      isOpen_strictTriangle.inter (isOpen_lt continuous_const continuous_fst),
      ⟨⟨hInat, hII, hIint⟩, show Inat - ε < Inat by linarith⟩⟩
  have hint := tendsto_setIntegral_dirac_indicator hq hlim
    (measurableSet_preisachLowerSubtriangle _) (preisachLowerSubtriangle_subset _)
    (fun hf ↦ hf.2 hmem)
  rw [Set.indicator_of_mem (interior_subset hmem), Pi.one_apply] at hint
  have hR_lim : Tendsto (fun i ↦ lowerEnvelopeR0 Rnat Rint (q i) (Inat - ε)) F (𝓝 Rnat) := by
    have h1 := (tendsto_const_nhds (x := Rint)).add (hint.const_mul (Rnat - Rint))
    rw [mul_one, add_sub_cancel] at h1; simpa only [← lowerEnvelopeR0_def] using h1
  filter_upwards [hR_lim.eventually (Ioi_mem_nhds (by linarith : Rnat - ε < Rnat))] with i hi I hI
  exact hi.trans_le (antitone_lowerEnvelopeR0 hR.le (hq i) hI)

/-- Uniform lower-envelope concentration above `I_{nat} + ε`. -/
theorem eventually_lowerEnvelopeR0_lt_of_tendsto_dirac {ι : Type*} {F : Filter ι}
    {Rnat Rint Inat Iint : ℝ} (hR : Rint < Rnat) {q : ι → ℝ × ℝ → ℝ}
    (hq : ∀ i, IsPreisachDensity (q i))
    (hlim : Tendsto (fun i ↦ preisachProbMeasure (hq i)) F (𝓝 (diracProbMeasure (Inat, Iint))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ I ≥ Inat + ε, lowerEnvelopeR0 Rnat Rint (q i) I < Rint + ε := by
  have hcl : (Inat, Iint) ∉ closure (preisachLowerSubtriangle (Inat + ε)) := fun hc ↦ by
    have hge : Inat + ε ≤ Inat := closure_minimal
      (fun _ (h : _ ∈ preisachLowerSubtriangle _) ↦ h.2)
      (isClosed_le continuous_const continuous_fst) hc
    linarith
  have hint := tendsto_setIntegral_dirac_indicator hq hlim
    (measurableSet_preisachLowerSubtriangle _) (preisachLowerSubtriangle_subset _)
    (fun hf ↦ hcl hf.1)
  rw [Set.indicator_of_notMem (fun hm ↦ hcl (subset_closure hm))] at hint
  have hR_lim : Tendsto (fun i ↦ lowerEnvelopeR0 Rnat Rint (q i) (Inat + ε)) F (𝓝 Rint) := by
    simpa [lowerEnvelopeR0_def] using tendsto_const_nhds.add (hint.const_mul (Rnat - Rint))
  filter_upwards [hR_lim.eventually (Iio_mem_nhds (by linarith : Rint < Rint + ε))] with i hi I hI
  exact (antitone_lowerEnvelopeR0 hR.le (hq i) hI).trans_lt hi

/-! ### 3. Endpoint Convergence Formulas for `I^*_0`, `I^*_1`, `E_0`, and `E_1` -/

/-- Global strict monotonicity of `endemicBalanceFn Rnat Rint ρ q θ` on `ℝ` for `θ ∈ [0, 1]`. -/
theorem strictMono_endemicBalanceFn_I {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint ≤ Rnat)
    (hρ : 0 ≤ ρ) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    StrictMono (endemicBalanceFn Rnat Rint ρ q θ) := by
  intro I₁ I₂ hlt
  have hanti : thetaEnvelopeR0 Rnat Rint q θ I₂ ≤ thetaEnvelopeR0 Rnat Rint q θ I₁ := by
    rw [thetaEnvelopeR0_def, thetaEnvelopeR0_def]
    nlinarith [antitone_upperEnvelopeR0 hR hq hlt.le, antitone_lowerEnvelopeR0 hR hq hlt.le,
      hθ.1, hθ.2]
  have hb₂ := (thetaEnvelopeR0_bounds hR hq hθ I₂).1
  rw [endemicBalanceFn_def, endemicBalanceFn_def]
  nlinarith [one_div_le_one_div_of_le (by linarith) hanti]

/-- Clamped threshold formula matching the three-branch piecewise limit (`≥` in Case 3). -/
theorem max_min_endemicEq_fst_eq_ite {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (T : ℝ) : max (endemicEq Rint ρ).1 (min (endemicEq Rnat ρ).1 T) =
      if T ≤ (endemicEq Rint ρ).1 then (endemicEq Rint ρ).1
      else if T < (endemicEq Rnat ρ).1 then T else (endemicEq Rnat ρ).1 := by
  have hord : (endemicEq Rint ρ).1 < (endemicEq Rnat ρ).1 := by
    rw [endemicEq_fst, endemicEq_fst]; nlinarith [one_div_lt_one_div_of_lt (by linarith) hR]
  split_ifs with h1 h2
  · rw [min_eq_right (h1.trans hord.le), max_eq_left h1]
  · push Not at h1; rw [min_eq_right h2.le, max_eq_right h1.le]
  · push Not at h1 h2; rw [min_eq_left h2, max_eq_right hord.le]

private lemma balance_pos_of_envelope_lt_Rint_add {Rnat Rint ρ : ℝ} (hRint : 1 < Rint)
    (hR : Rint ≤ Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {θ ε I : ℝ} (hθ : θ ∈ Set.Icc 0 1) (hε : 0 < ε) (hI : (endemicEq Rint ρ).1 + ε ≤ I)
    (henv : thetaEnvelopeR0 Rnat Rint q θ I < Rint + ε) :
    0 < endemicBalanceFn Rnat Rint ρ q θ I := by
  have hb := (thetaEnvelopeR0_bounds hR hq hθ I).1
  have hinv := one_div_lt_one_div_of_lt (by linarith) henv
  have hpos_step : 0 < ε - ρ / Rint + ρ / (Rint + ε) := by
    rw [show ε - ρ / Rint + ρ / (Rint + ε) =
      ε * (Rint * (Rint + ε) - ρ) / (Rint * (Rint + ε)) by
        field_simp [(by linarith : Rint ≠ 0), (by linarith : Rint + ε ≠ 0)]; ring]
    exact div_pos (mul_pos hε (by nlinarith)) (by nlinarith)
  rw [endemicBalanceFn_def]; rw [endemicEq_fst] at hI
  nlinarith [show (1 - 1 / Rint) * ρ = ρ - ρ / Rint by ring,
    show (1 - 1 / thetaEnvelopeR0 Rnat Rint q θ I) * ρ =
      ρ - ρ * (1 / thetaEnvelopeR0 Rnat Rint q θ I) by ring,
    show ρ / (Rint + ε) = ρ * (1 / (Rint + ε)) by ring]

private lemma balance_neg_of_envelope_gt_Rnat_sub {Rnat Rint ρ : ℝ} (hRint : 1 < Rint)
    (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (q : ℝ × ℝ → ℝ)
    {θ ε I : ℝ} (hε : 0 < ε) (hε_hi : ε < Rnat - 1) (hI : I ≤ (endemicEq Rnat ρ).1 - ε)
    (henv : Rnat - ε < thetaEnvelopeR0 Rnat Rint q θ I) :
    endemicBalanceFn Rnat Rint ρ q θ I < 0 := by
  have hRnat : 1 < Rnat := hRint.trans hR
  have hinv := one_div_lt_one_div_of_lt (by linarith) henv
  have hneg_step : -ε - ρ / Rnat + ρ / (Rnat - ε) < 0 := by
    rw [show -ε - ρ / Rnat + ρ / (Rnat - ε) =
      -(ε * (Rnat * (Rnat - ε) - ρ) / (Rnat * (Rnat - ε))) by
        field_simp [(by linarith : Rnat ≠ 0), (by linarith : Rnat - ε ≠ 0)]; ring, neg_lt_zero]
    exact div_pos (mul_pos hε (by nlinarith)) (by nlinarith)
  rw [endemicBalanceFn_def]; rw [endemicEq_fst] at hI
  nlinarith [show (1 - 1 / Rnat) * ρ = ρ - ρ / Rnat by ring,
    show (1 - 1 / thetaEnvelopeR0 Rnat Rint q θ I) * ρ =
      ρ - ρ * (1 / thetaEnvelopeR0 Rnat Rint q θ I) by ring,
    show ρ / (Rnat - ε) = ρ * (1 / (Rnat - ε)) by ring]

private lemma tendsto_endemicContinuumI_of_envelope_conc {ι : Type*} {F : Filter ι}
    {Rnat Rint ρ T : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {q : ι → ℝ × ℝ → ℝ} (hq : ∀ i, IsPreisachDensity (q i)) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (hc_lo : ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ i in F, ∀ I ≤ T - ε, Rnat - ε < thetaEnvelopeR0 Rnat Rint (q i) θ I)
    (hc_hi : ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ i in F, ∀ I ≥ T + ε, thetaEnvelopeR0 Rnat Rint (q i) θ I < Rint + ε) :
    Tendsto (fun i ↦ endemicContinuumI hRint hR hρ hρ₁ (hq i) θ) F
      (𝓝 (max (endemicEq Rint ρ).1 (min (endemicEq Rnat ρ).1 T))) := by
  rw [max_min_endemicEq_fst_eq_ite hRint hR hρ T, Metric.tendsto_nhds]; intro ε₀ hε₀
  have hRnat : 1 < Rnat := hRint.trans hR
  let ε := min (ε₀ / 2) ((Rnat - 1) / 2)
  have hε : 0 < ε := lt_min (half_pos hε₀) (by linarith)
  have hε_lt_ε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀)
  have hε_hi : ε < Rnat - 1 := (min_le_right _ _).trans_lt (by linarith)
  have hsb (i) := endemicContinuumI_strict_bounds hRint hR hρ hρ₁ (hq i) hθ
  have hsp (i) := (endemicContinuumI_spec hRint hR hρ hρ₁ (hq i) hθ).2
  have hsm (i) := strictMono_endemicBalanceFn_I hRint hR.le hρ.le (hq i) hθ
  split_ifs with h1 h2
  · filter_upwards [hc_hi hε] with i hi
    have hlt := (hsm i).lt_iff_lt.mp ((hsp i).symm ▸ balance_pos_of_envelope_lt_Rint_add
      hRint hR.le hρ hρ₁ (hq i) hθ hε le_rfl (hi ((endemicEq Rint ρ).1 + ε) (by linarith)))
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [(hsb i).1], by linarith⟩
  · push Not at h1
    filter_upwards [hc_lo hε, hc_hi hε] with i hlo hhi
    have hlt := (hsm i).lt_iff_lt.mp ((hsp i).symm ▸ balance_pos_of_envelope_lt_Rint_add
      hRint hR.le hρ hρ₁ (hq i) hθ hε (by linarith) (hhi (T + ε) le_rfl))
    have hgt := (hsm i).lt_iff_lt.mp ((hsp i).symm ▸ balance_neg_of_envelope_gt_Rnat_sub
      hRint hR hρ hρ₁ (q i) hε hε_hi (by linarith) (hlo (T - ε) le_rfl))
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  · push Not at h1 h2
    filter_upwards [hc_lo hε] with i hlo
    have hgt := (hsm i).lt_iff_lt.mp ((hsp i).symm ▸ balance_neg_of_envelope_gt_Rnat_sub
      hRint hR hρ hρ₁ (q i) hε hε_hi le_rfl (hlo ((endemicEq Rnat ρ).1 - ε) (by linarith)))
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith [(hsb i).2]⟩

/-- Convergence of the upper-envelope equilibrium infection coordinate `I^*_0`. -/
theorem tendsto_endemicContinuumI_zero_dirac {ι : Type*} {F : Filter ι}
    {Rnat Rint ρ Inat Iint : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (hInat : 0 < Inat) (hII : Inat < Iint) (hIint : Iint < 1)
    {q : ι → ℝ × ℝ → ℝ} (hq : ∀ i, IsPreisachDensity (q i))
    (hlim : Tendsto (fun i ↦ preisachProbMeasure (hq i)) F (𝓝 (diracProbMeasure (Inat, Iint)))) :
    Tendsto (fun i ↦ endemicContinuumI hRint hR hρ hρ₁ (hq i) 0) F
      (𝓝 (max (endemicEq Rint ρ).1 (min (endemicEq Rnat ρ).1 Iint))) :=
  tendsto_endemicContinuumI_of_envelope_conc hRint hR hρ hρ₁ hq ⟨le_rfl, zero_le_one⟩
    (fun hε ↦ by simpa using eventually_upperEnvelopeR0_gt_of_tendsto_dirac hR hq hlim hε)
    (fun hε ↦ by
      simpa using eventually_upperEnvelopeR0_lt_of_tendsto_dirac hR hInat hII hIint hq hlim hε)

/-- Convergence of the lower-envelope equilibrium infection coordinate `I^*_1`. -/
theorem tendsto_endemicContinuumI_one_dirac {ι : Type*} {F : Filter ι}
    {Rnat Rint ρ Inat Iint : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (hInat : 0 < Inat) (hII : Inat < Iint) (hIint : Iint < 1)
    {q : ι → ℝ × ℝ → ℝ} (hq : ∀ i, IsPreisachDensity (q i))
    (hlim : Tendsto (fun i ↦ preisachProbMeasure (hq i)) F (𝓝 (diracProbMeasure (Inat, Iint)))) :
    Tendsto (fun i ↦ endemicContinuumI hRint hR hρ hρ₁ (hq i) 1) F
      (𝓝 (max (endemicEq Rint ρ).1 (min (endemicEq Rnat ρ).1 Inat))) :=
  tendsto_endemicContinuumI_of_envelope_conc hRint hR hρ hρ₁ hq ⟨zero_le_one, le_rfl⟩
    (fun hε ↦ by
      simpa using eventually_lowerEnvelopeR0_gt_of_tendsto_dirac hR hInat hII hIint hq hlim hε)
    (fun hε ↦ by simpa using eventually_lowerEnvelopeR0_lt_of_tendsto_dirac hR hq hlim hε)

private noncomputable def rhoLine (ρ x : ℝ) : ℝ × ℝ := (x, 1 - x / ρ)
@[simp] private lemma rhoLine_fst (ρ x : ℝ) : (rhoLine ρ x).1 = x := rfl
@[simp] private lemma rhoLine_snd (ρ x : ℝ) : (rhoLine ρ x).2 = 1 - x / ρ := rfl
private lemma endemicEq_eq_rhoLine {R ρ : ℝ} (hR : R ≠ 0) (hρ : 0 < ρ) :
    endemicEq R ρ = rhoLine ρ (endemicEq R ρ).1 := Prod.ext rfl (by
  simp only [endemicEq_fst, endemicEq_snd, rhoLine_snd]; field_simp [hR, hρ.ne']; ring)

private lemma tendsto_endemicContinuumEq_of_tendsto_I {ι : Type*} {F : Filter ι}
    {Rnat Rint ρ L θ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    {q : ι → ℝ × ℝ → ℝ} (hq : ∀ i, IsPreisachDensity (q i)) (hθ : θ ∈ Set.Icc 0 1)
    (hI : Tendsto (fun i ↦ endemicContinuumI hRint hR hρ hρ₁ (hq i) θ) F (𝓝 L)) :
    Tendsto (fun i ↦ endemicContinuumEq hRint hR hρ hρ₁ (hq i) θ) F (𝓝 (L, 1 - L / ρ)) := by
  have hc : Continuous (rhoLine ρ) :=
    continuous_id.prodMk (continuous_const.sub (continuous_id.div_const ρ))
  have hfun : (fun i ↦ rhoLine ρ (endemicContinuumI hRint hR hρ hρ₁ (hq i) θ)) =
      fun i ↦ endemicContinuumEq hRint hR hρ hρ₁ (hq i) θ := funext fun i ↦
    (Prod.ext (endemicContinuumEq_fst hRint hR hρ hρ₁ (hq i) hθ)
      (endemicContinuumEq_snd_eq_sub_div hRint hR hρ hρ₁ (hq i) hθ)).symm
  have hcomp := hc.continuousAt.tendsto.comp hI; rwa [Function.comp_def, hfun] at hcomp

/-- Convergence of the right endemic endpoint `E_0` in `(I, S)` coordinates. -/
theorem tendsto_endemicContinuumEq_zero_dirac {ι : Type*} {F : Filter ι}
    {Rnat Rint ρ Inat Iint : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (hInat : 0 < Inat) (hII : Inat < Iint) (hIint : Iint < 1)
    {q : ι → ℝ × ℝ → ℝ} (hq : ∀ i, IsPreisachDensity (q i))
    (hlim : Tendsto (fun i ↦ preisachProbMeasure (hq i)) F (𝓝 (diracProbMeasure (Inat, Iint)))) :
    let L₀ := max (endemicEq Rint ρ).1 (min (endemicEq Rnat ρ).1 Iint)
    Tendsto (fun i ↦ endemicContinuumEq hRint hR hρ hρ₁ (hq i) 0) F (𝓝 (L₀, 1 - L₀ / ρ)) :=
  tendsto_endemicContinuumEq_of_tendsto_I hRint hR hρ hρ₁ hq ⟨le_rfl, zero_le_one⟩
    (tendsto_endemicContinuumI_zero_dirac hRint hR hρ hρ₁ hInat hII hIint hq hlim)

/-- Convergence of the left endemic endpoint `E_1` in `(I, S)` coordinates. -/
theorem tendsto_endemicContinuumEq_one_dirac {ι : Type*} {F : Filter ι}
    {Rnat Rint ρ Inat Iint : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ)
    (hρ₁ : ρ ≤ 1) (hInat : 0 < Inat) (hII : Inat < Iint) (hIint : Iint < 1)
    {q : ι → ℝ × ℝ → ℝ} (hq : ∀ i, IsPreisachDensity (q i))
    (hlim : Tendsto (fun i ↦ preisachProbMeasure (hq i)) F (𝓝 (diracProbMeasure (Inat, Iint)))) :
    let L₁ := max (endemicEq Rint ρ).1 (min (endemicEq Rnat ρ).1 Inat)
    Tendsto (fun i ↦ endemicContinuumEq hRint hR hρ hρ₁ (hq i) 1) F (𝓝 (L₁, 1 - L₁ / ρ)) :=
  tendsto_endemicContinuumEq_of_tendsto_I hRint hR hρ hρ₁ hq ⟨zero_le_one, le_rfl⟩
    (tendsto_endemicContinuumI_one_dirac hRint hR hρ hρ₁ hInat hII hIint hq hlim)

/-! ### 4. Segment Geometry and Convergence of the Endemic Equilibrium Segment -/

private lemma segment_rhoLine_eq {ρ a b : ℝ} (hab : a ≤ b) :
    segment ℝ (rhoLine ρ a) (rhoLine ρ b) =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc a b ∧ p.2 = 1 - p.1 / ρ} := by
  ext p; rw [segment_eq_image]; simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred]
  have hcomb : ∀ t : ℝ, (1 - t) • rhoLine ρ a + t • rhoLine ρ b =
      rhoLine ρ ((1 - t) * a + t * b) := fun t ↦ by
    ext <;> simp only [rhoLine, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk]; ring
  refine ⟨fun ⟨t, ⟨ht0, ht1⟩, hp⟩ ↦ ?_, fun ⟨⟨ha, hb⟩, hp2⟩ ↦ ?_⟩
  · rw [← hp, hcomb t, rhoLine_fst, rhoLine_snd]; exact ⟨⟨by nlinarith, by nlinarith⟩, rfl⟩
  · have hp_eq : p = rhoLine ρ p.1 := Prod.ext rfl hp2
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩; rw [hp_eq, le_antisymm hb ha]; simp
    · have hpos : 0 < b - a := sub_pos.mpr hlt
      refine ⟨(p.1 - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr ha) hpos.le,
        (div_le_one hpos).mpr (by linarith)⟩, ?_⟩
      rw [hcomb, show (1 - (p.1 - a) / (b - a)) * a + (p.1 - a) / (b - a) * b = p.1 by
        field_simp [hpos.ne']; ring, ← hp_eq]

private lemma segment_subset_dist_le (a₁ b₁ a₂ b₂ : ℝ × ℝ) :
    ∀ x ∈ segment ℝ a₁ b₁, ∃ y ∈ segment ℝ a₂ b₂, dist x y ≤ max (dist a₁ a₂) (dist b₁ b₂) := by
  intro x hx; rw [segment_eq_image] at hx; obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
  refine ⟨(1 - t) • a₂ + t • b₂, by rw [segment_eq_image]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩, ?_⟩
  let r := max (dist a₁ a₂) (dist b₁ b₂)
  rw [dist_eq_norm, show ((1 - t) • a₁ + t • b₁) - ((1 - t) • a₂ + t • b₂) =
    (1 - t) • (a₁ - a₂) + t • (b₁ - b₂) by ext <;> simp <;> ring]
  calc ‖(1 - t) • (a₁ - a₂) + t • (b₁ - b₂)‖
      ≤ ‖(1 - t) • (a₁ - a₂)‖ + ‖t • (b₁ - b₂)‖ := norm_add_le _ _
    _ = (1 - t) * dist a₁ a₂ + t * dist b₁ b₂ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0, ← dist_eq_norm, ← dist_eq_norm]
    _ ≤ (1 - t) * r + t * r :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
    _ = r := by ring

private lemma tendsto_hausdorffDist_segment {ι : Type*} {F : Filter ι}
    {a b : ι → ℝ × ℝ} {a₀ b₀ : ℝ × ℝ} (ha : Tendsto a F (𝓝 a₀)) (hb : Tendsto b F (𝓝 b₀)) :
    Tendsto (fun i ↦ Metric.hausdorffDist (segment ℝ (a i) (b i)) (segment ℝ a₀ b₀)) F (𝓝 0) := by
  have hmax : Tendsto (fun i ↦ max (dist (a i) a₀) (dist (b i) b₀)) F (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp ha).max (tendsto_iff_dist_tendsto_zero.mp hb)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmax
    (fun _ ↦ Metric.hausdorffDist_nonneg) fun i ↦
      Metric.hausdorffDist_le_of_mem_dist (le_max_of_le_left dist_nonneg)
        (segment_subset_dist_le _ _ _ _) fun y hy ↦ ?_
  obtain ⟨x, hx, hxy⟩ := segment_subset_dist_le a₀ b₀ (a i) (b i) y hy
  exact ⟨x, hx, hxy.trans_eq (by rw [dist_comm a₀ (a i), dist_comm b₀ (b i)])⟩

/-- Coordinate characterization of the three positioning regimes of `segment ℝ E_{int} E_{nat}`. -/
theorem segment_endemicEq_threshold_iff {Rnat Rint ρ : ℝ} (hRint : 1 < Rint) (hR : Rint < Rnat)
    (hρ : 0 < ρ) (Inat Iint : ℝ) :
    ((∀ p ∈ segment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ), p.1 ≤ Inat) ↔
        (endemicEq Rnat ρ).1 ≤ Inat) ∧
    ((∀ p ∈ segment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ), Iint ≤ p.1) ↔
        Iint ≤ (endemicEq Rint ρ).1) ∧
    ((segment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ) ∩
        {p : ℝ × ℝ | Inat ≤ p.1 ∧ p.1 ≤ Iint}).Nonempty ↔
        (endemicEq Rint ρ).1 ≤ Iint ∧ Inat ≤ (endemicEq Rnat ρ).1 ∧ Inat ≤ Iint) := by
  have hord : (endemicEq Rint ρ).1 < (endemicEq Rnat ρ).1 := by
    rw [endemicEq_fst, endemicEq_fst]; nlinarith [one_div_lt_one_div_of_lt (by linarith) hR]
  have hseg : segment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ) =
      {p : ℝ × ℝ | p.1 ∈ Set.Icc (endemicEq Rint ρ).1 (endemicEq Rnat ρ).1 ∧
        p.2 = 1 - p.1 / ρ} := by
    rw [endemicEq_eq_rhoLine (R := Rint) (by linarith) hρ,
      endemicEq_eq_rhoLine (R := Rnat) (by linarith) hρ]; exact segment_rhoLine_eq hord.le
  refine ⟨⟨fun h ↦ h _ (right_mem_segment ℝ _ _),
      fun hle p hp ↦ by rw [hseg] at hp; exact hp.1.2.trans hle⟩,
    ⟨fun h ↦ h _ (left_mem_segment ℝ _ _),
      fun hge p hp ↦ by rw [hseg] at hp; exact hge.trans hp.1.1⟩, ?_⟩
  rw [hseg]
  exact ⟨fun ⟨p, ⟨⟨ha, hb⟩, _⟩, ⟨hlo, hhi⟩⟩ ↦ ⟨ha.trans hhi, hlo.trans hb, hlo.trans hhi⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨rhoLine ρ (max (endemicEq Rint ρ).1 Inat),
      ⟨⟨le_max_left _ _, max_le hord.le h2⟩, rfl⟩, ⟨le_max_right _ _, max_le h1 h3⟩⟩⟩

/-- Singular Dirac limit of the endemic equilibrium segment `E_0 E_1` along any filter `F` across
all three threshold positioning regimes (`E_{nat}`, `E_{int}`, or the clipped segment). -/
theorem proposition_three {ι : Type*} {F : Filter ι} {Rnat Rint ρ Inat Iint : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hInat : 0 < Inat) (hII : Inat < Iint) (hIint : Iint < 1)
    {q : ι → ℝ × ℝ → ℝ} (hq : ∀ i, IsPreisachDensity (q i))
    (hlim : Tendsto (fun i ↦ preisachProbMeasure (hq i)) F (𝓝 (diracProbMeasure (Inat, Iint)))) :
    let E₀ := fun i ↦ endemicContinuumEq hRint hR hρ hρ₁ (hq i) 0
    let E₁ := fun i ↦ endemicContinuumEq hRint hR hρ hρ₁ (hq i) 1
    ((∀ p ∈ segment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ), p.1 ≤ Inat) →
        Tendsto E₀ F (𝓝 (endemicEq Rnat ρ)) ∧ Tendsto E₁ F (𝓝 (endemicEq Rnat ρ)) ∧
        Tendsto (fun i ↦ Metric.hausdorffDist (segment ℝ (E₀ i) (E₁ i)) {endemicEq Rnat ρ})
          F (𝓝 0)) ∧
    ((∀ p ∈ segment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ), Iint ≤ p.1) →
        Tendsto E₀ F (𝓝 (endemicEq Rint ρ)) ∧ Tendsto E₁ F (𝓝 (endemicEq Rint ρ)) ∧
        Tendsto (fun i ↦ Metric.hausdorffDist (segment ℝ (E₀ i) (E₁ i)) {endemicEq Rint ρ})
          F (𝓝 0)) ∧
    ((segment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ) ∩
        {p : ℝ × ℝ | Inat ≤ p.1 ∧ p.1 ≤ Iint}).Nonempty →
        Tendsto (fun i ↦ Metric.hausdorffDist (segment ℝ (E₀ i) (E₁ i))
          (segment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ) ∩
            {p : ℝ × ℝ | Inat ≤ p.1 ∧ p.1 ≤ Iint})) F (𝓝 0)) := by
  intro E₀ E₁
  have hord : (endemicEq Rint ρ).1 < (endemicEq Rnat ρ).1 := by
    rw [endemicEq_fst, endemicEq_fst]; nlinarith [one_div_lt_one_div_of_lt (by linarith) hR]
  have hE0 := tendsto_endemicContinuumEq_zero_dirac hRint hR hρ hρ₁ hInat hII hIint hq hlim
  have hE1 := tendsto_endemicContinuumEq_one_dirac hRint hR hρ hρ₁ hInat hII hIint hq hlim
  have hiff := segment_endemicEq_threshold_iff hRint hR hρ Inat Iint
  have hsing : ∀ {R : ℝ}, R ≠ 0 →
      max (endemicEq Rint ρ).1 (min (endemicEq Rnat ρ).1 Iint) = (endemicEq R ρ).1 →
      max (endemicEq Rint ρ).1 (min (endemicEq Rnat ρ).1 Inat) = (endemicEq R ρ).1 →
      Tendsto E₀ F (𝓝 (endemicEq R ρ)) ∧ Tendsto E₁ F (𝓝 (endemicEq R ρ)) ∧
      Tendsto (fun i ↦ Metric.hausdorffDist (segment ℝ (E₀ i) (E₁ i)) {endemicEq R ρ}) F (𝓝 0) := by
    intro R hR0 h0 h1
    have ht0 : Tendsto E₀ F (𝓝 (endemicEq R ρ)) := by
      have h := hE0; dsimp only at h; rwa [h0, ← rhoLine, ← endemicEq_eq_rhoLine hR0 hρ] at h
    have ht1 : Tendsto E₁ F (𝓝 (endemicEq R ρ)) := by
      have h := hE1; dsimp only at h; rwa [h1, ← rhoLine, ← endemicEq_eq_rhoLine hR0 hρ] at h
    exact ⟨ht0, ht1, by simpa [segment_same] using tendsto_hausdorffDist_segment ht0 ht1⟩
  refine ⟨fun hleft ↦ ?_, fun hright ↦ ?_, fun hinter ↦ ?_⟩
  · have hb := hiff.1.mp hleft
    exact hsing (by linarith) (by rw [min_eq_left (hb.trans hII.le), max_eq_right hord.le])
      (by rw [min_eq_left hb, max_eq_right hord.le])
  · have ha := hiff.2.1.mp hright
    exact hsing (by linarith) (by rw [min_eq_right (ha.trans hord.le), max_eq_left ha])
      (by rw [min_eq_right ((hII.le.trans ha).trans hord.le), max_eq_left (hII.le.trans ha)])
  · obtain ⟨ha, hb, _⟩ := hiff.2.2.mp hinter
    let L₀ := max (endemicEq Rint ρ).1 (min (endemicEq Rnat ρ).1 Iint)
    let L₁ := max (endemicEq Rint ρ).1 (min (endemicEq Rnat ρ).1 Inat)
    have hL0_eq : L₀ = min (endemicEq Rnat ρ).1 Iint := max_eq_right (le_min hord.le ha)
    have hL1_eq : L₁ = max (endemicEq Rint ρ).1 Inat := by dsimp only [L₁]; rw [min_eq_right hb]
    have hL1_le_L0 : L₁ ≤ L₀ := hL1_eq ▸ hL0_eq ▸ max_le (le_min hord.le ha) (le_min hb hII.le)
    have hseg_inter : segment ℝ (rhoLine ρ L₀) (rhoLine ρ L₁) =
        segment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ) ∩
          {p : ℝ × ℝ | Inat ≤ p.1 ∧ p.1 ≤ Iint} := by
      rw [segment_symm ℝ (rhoLine ρ L₀) (rhoLine ρ L₁), segment_rhoLine_eq hL1_le_L0,
        endemicEq_eq_rhoLine (R := Rint) (by linarith) hρ,
        endemicEq_eq_rhoLine (R := Rnat) (by linarith) hρ]
      rw [segment_rhoLine_eq hord.le, hL1_eq, hL0_eq]
      ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred, Set.mem_Icc, max_le_iff, le_min_iff]
      tauto
    rw [← hseg_inter]; exact tendsto_hausdorffDist_segment hE0 hE1

/-- Specialization of `proposition_three` to a `σ > 0`-indexed Preisach density family `q σ` as
`σ → 0⁺` along `Filter.comap Subtype.val (𝓝 0)` on `{σ : ℝ // 0 < σ}`. -/
theorem proposition_three_nhds_zero {Rnat Rint ρ Inat Iint : ℝ}
    (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hInat : 0 < Inat) (hII : Inat < Iint) (hIint : Iint < 1)
    (q : ℝ → ℝ × ℝ → ℝ) (hq : ∀ {σ : ℝ}, 0 < σ → IsPreisachDensity (q σ))
    (hlim : Tendsto (fun s : {σ : ℝ // 0 < σ} ↦ preisachProbMeasure (hq s.2))
      (Filter.comap Subtype.val (𝓝 0)) (𝓝 (diracProbMeasure (Inat, Iint)))) :
    let F := Filter.comap (Subtype.val : {σ : ℝ // 0 < σ} → ℝ) (𝓝 0)
    let E₀ := fun s : {σ : ℝ // 0 < σ} ↦ endemicContinuumEq hRint hR hρ hρ₁ (hq s.2) 0
    let E₁ := fun s : {σ : ℝ // 0 < σ} ↦ endemicContinuumEq hRint hR hρ hρ₁ (hq s.2) 1
    ((∀ p ∈ segment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ), p.1 ≤ Inat) →
        Tendsto E₀ F (𝓝 (endemicEq Rnat ρ)) ∧ Tendsto E₁ F (𝓝 (endemicEq Rnat ρ)) ∧
        Tendsto (fun s ↦ Metric.hausdorffDist (segment ℝ (E₀ s) (E₁ s)) {endemicEq Rnat ρ})
          F (𝓝 0)) ∧
    ((∀ p ∈ segment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ), Iint ≤ p.1) →
        Tendsto E₀ F (𝓝 (endemicEq Rint ρ)) ∧ Tendsto E₁ F (𝓝 (endemicEq Rint ρ)) ∧
        Tendsto (fun s ↦ Metric.hausdorffDist (segment ℝ (E₀ s) (E₁ s)) {endemicEq Rint ρ})
          F (𝓝 0)) ∧
    ((segment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ) ∩
        {p : ℝ × ℝ | Inat ≤ p.1 ∧ p.1 ≤ Iint}).Nonempty →
        Tendsto (fun s ↦ Metric.hausdorffDist (segment ℝ (E₀ s) (E₁ s))
          (segment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ) ∩
            {p : ℝ × ℝ | Inat ≤ p.1 ∧ p.1 ≤ Iint})) F (𝓝 0)) :=
  proposition_three hRint hR hρ hρ₁ hInat hII hIint (fun s ↦ hq s.2) hlim

/-! ### 5. Weak Convergence of the Truncated Gaussian Family and Three-Regime Verification -/

private lemma truncatedGaussianUnnorm_eq (Inat Iint σ : ℝ) (α : ℝ × ℝ) :
    truncatedGaussianUnnorm Inat Iint σ α =
      Real.exp (-((α.1 - Inat) ^ 2 + (α.2 - Iint) ^ 2) / (2 * σ ^ 2)) := rfl
private lemma truncatedGaussianNorm_eq (Inat Iint σ : ℝ) : truncatedGaussianNorm Inat Iint σ =
    ∫ α in preisachTriangle, truncatedGaussianUnnorm Inat Iint σ α := rfl
private lemma truncatedGaussianDensity_eq (Inat Iint σ : ℝ) (α : ℝ × ℝ) :
    truncatedGaussianDensity Inat Iint σ α =
      (truncatedGaussianNorm Inat Iint σ)⁻¹ * truncatedGaussianUnnorm Inat Iint σ α := rfl

private lemma integral_truncatedGaussianDensity_compl_ball_le {Inat Iint δ σ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hball : Metric.ball (Inat, Iint) δ ⊆ preisachTriangle) :
    ∫ α in preisachTriangle \ Metric.ball (Inat, Iint) δ,
      truncatedGaussianDensity Inat Iint σ α ≤
        volume.real (preisachTriangle \ Metric.ball (Inat, Iint) δ) * (4 * σ ^ 2 / δ ^ 4) := by
  let x := δ ^ 2 / (4 * σ ^ 2)
  have hx_pos : 0 < x := by positivity
  let R := Set.Ioo (Inat - δ / 2) (Inat + δ / 2) ×ˢ Set.Ioo (Iint - δ / 2) (Iint + δ / 2)
  have hR_sub : R ⊆ preisachTriangle := fun α ⟨hx1, hx2⟩ ↦ hball (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (abs_lt.mpr ⟨by linarith [hx1.1], by linarith [hx1.2]⟩)
      (abs_lt.mpr ⟨by linarith [hx2.1], by linarith [hx2.2]⟩))
  have hR_fin : volume R < ⊤ := (measure_mono hR_sub).trans_lt volume_preisachTriangle_lt_top
  have hden : δ ^ 2 * Real.exp (-x) ≤ truncatedGaussianNorm Inat Iint σ := by
    have h1 := MeasureTheory.setIntegral_mono_on
      (integrableOn_const hR_fin.ne : IntegrableOn (fun _ ↦ Real.exp (-x)) R volume)
      ((integrableOn_truncatedGaussianUnnorm Inat Iint σ).mono_set hR_sub)
      (measurableSet_Ioo.prod measurableSet_Ioo) fun α ⟨hx1, hx2⟩ ↦ by
        rw [truncatedGaussianUnnorm_eq, Real.exp_le_exp,
          show -x = -(δ ^ 2 / 2) / (2 * σ ^ 2) by dsimp [x]; ring]
        exact div_le_div_of_nonneg_right (by nlinarith [hx1.1, hx1.2, hx2.1, hx2.2]) (by positivity)
    have hR_vol : (volume R).toReal = δ ^ 2 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
        show Inat + δ / 2 - (Inat - δ / 2) = δ by ring,
        show Iint + δ / 2 - (Iint - δ / 2) = δ by ring,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le]; ring
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, hR_vol] at h1
    rw [truncatedGaussianNorm_eq]
    exact h1.trans (MeasureTheory.setIntegral_mono_set
      (integrableOn_truncatedGaussianUnnorm Inat Iint σ)
      (Eventually.of_forall fun α ↦ (truncatedGaussianUnnorm_pos Inat Iint σ α).le)
      (Eventually.of_forall hR_sub))
  let C := preisachTriangle \ Metric.ball (Inat, Iint) δ
  have hC_fin : volume C < ⊤ := (measure_mono sdiff_subset).trans_lt volume_preisachTriangle_lt_top
  have hpos_den : 0 < δ ^ 2 * Real.exp (-x) := mul_pos (pow_pos hδ 2) (Real.exp_pos _)
  have hpt : ∀ α ∈ C, truncatedGaussianDensity Inat Iint σ α ≤ 4 * σ ^ 2 / δ ^ 4 := by
    intro α ⟨_, hnb⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, not_lt, le_max_iff] at hnb
    have hsq : δ ^ 2 ≤ (α.1 - Inat) ^ 2 + (α.2 - Iint) ^ 2 := by
      rcases hnb with h1 | h2 <;> nlinarith [abs_nonneg (α.1 - Inat), abs_nonneg (α.2 - Iint),
        sq_abs (α.1 - Inat), sq_abs (α.2 - Iint)]
    have hun : truncatedGaussianUnnorm Inat Iint σ α ≤ Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add, truncatedGaussianUnnorm_eq, Real.exp_le_exp,
        show -x + -x = -δ ^ 2 / (2 * σ ^ 2) by dsimp [x]; ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hexp : Real.exp (-x) ≤ 4 * σ ^ 2 / δ ^ 2 := by
      rw [Real.exp_neg]; exact (inv_anti₀ hx_pos (by linarith [Real.add_one_le_exp x])).trans_eq
        (by dsimp [x]; field_simp [hδ.ne', hσ.ne'])
    rw [truncatedGaussianDensity_eq]
    calc (truncatedGaussianNorm Inat Iint σ)⁻¹ * truncatedGaussianUnnorm Inat Iint σ α
        ≤ (δ ^ 2 * Real.exp (-x))⁻¹ * (Real.exp (-x) * Real.exp (-x)) :=
          mul_le_mul (inv_anti₀ hpos_den hden) hun
            (truncatedGaussianUnnorm_pos Inat Iint σ α).le (inv_pos.mpr hpos_den).le
      _ = Real.exp (-x) / δ ^ 2 := by field_simp [hδ.ne', (Real.exp_pos (-x)).ne']
      _ ≤ (4 * σ ^ 2 / δ ^ 2) / δ ^ 2 := div_le_div_of_nonneg_right hexp (by positivity)
      _ = 4 * σ ^ 2 / δ ^ 4 := by field_simp [hδ.ne']
  have hq := isPreisachDensity_truncatedGaussian Inat Iint hσ
  simpa only [MeasureTheory.setIntegral_const, smul_eq_mul] using
    MeasureTheory.setIntegral_mono_on (hq.integrableOn.mono_set Set.sdiff_subset)
      (integrableOn_const hC_fin.ne)
      (measurableSet_preisachTriangle.diff Metric.isOpen_ball.measurableSet) hpt

/-- Weak convergence of `truncatedGaussianDensity Inat Iint` to `diracProbMeasure (Inat, Iint)`
as `σ → 0⁺` for `0 < I_{nat} < I_{int} < 1`. -/
theorem tendsto_preisachProbMeasure_truncatedGaussianDensity {Inat Iint : ℝ}
    (hInat : 0 < Inat) (hII : Inat < Iint) (hIint : Iint < 1) :
    Tendsto (fun s : {σ : ℝ // 0 < σ} ↦
        preisachProbMeasure (isPreisachDensity_truncatedGaussian Inat Iint s.2))
      (Filter.comap Subtype.val (𝓝 0)) (𝓝 (diracProbMeasure (Inat, Iint))) := by
  have := neBot_comap_pos_nhds_zero
  refine MeasureTheory.tendsto_of_forall_isClosed_limsup_le' fun F hF ↦ ?_
  by_cases hmem : (Inat, Iint) ∈ F
  · rw [coe_diracProbMeasure, Measure.dirac_apply' _ hF.measurableSet, Set.indicator_of_mem hmem,
      Pi.one_apply]
    exact Filter.limsup_le_of_le (h := Eventually.of_forall fun _ ↦ prob_le_one)
  · obtain ⟨δ₁, hδ₁, hball_compl⟩ := Metric.isOpen_iff.mp hF.isOpen_compl (Inat, Iint) hmem
    let δ := min (min δ₁ Inat) (min (1 - Iint) ((Iint - Inat) / 3))
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hInat) (lt_min (sub_pos.mpr hIint) (by linarith))
    have hB_sub : Metric.ball (Inat, Iint) δ ⊆ preisachTriangle := fun α hα ↦ by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hα
      have h1 := abs_lt.mp ((le_max_left _ _).trans_lt hα)
      have h2 := abs_lt.mp ((le_max_right _ _).trans_lt hα)
      have hd1 : δ ≤ Inat := (min_le_left _ _).trans (min_le_right _ _)
      have hd2 : δ ≤ 1 - Iint := (min_le_right _ _).trans (min_le_left _ _)
      have hd3 : δ ≤ (Iint - Inat) / 3 := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith, by linarith, by linarith⟩
    have hsub_compl : F ∩ preisachTriangle ⊆ preisachTriangle \ Metric.ball (Inat, Iint) δ :=
      fun α ⟨hαF, hαT⟩ ↦ ⟨hαT, fun hαB ↦ hball_compl
        (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hαB) hαF⟩
    let K := volume.real (preisachTriangle \ Metric.ball (Inat, Iint) δ)
    have hle_tail : ∀ s : {σ : ℝ // 0 < σ},
        (preisachProbMeasure (isPreisachDensity_truncatedGaussian Inat Iint s.2) :
          Measure (ℝ × ℝ)) F ≤ ENNReal.ofReal (K * (4 * s.1 ^ 2 / δ ^ 4)) := fun s ↦ by
      have hq := isPreisachDensity_truncatedGaussian Inat Iint s.2
      rw [preisachProbMeasure_apply_eq_ofReal hq hF.measurableSet]
      exact ENNReal.ofReal_le_ofReal ((MeasureTheory.setIntegral_mono_set
        (hq.integrableOn.mono_set Set.sdiff_subset)
        ((ae_restrict_mem (measurableSet_preisachTriangle.diff
          Metric.isOpen_ball.measurableSet)).mono fun α hα ↦ (hq.2.1 α hα.1).le)
        (Eventually.of_forall hsub_compl)).trans
          (integral_truncatedGaussianDensity_compl_ball_le hδ s.2 hB_sub))
    have ht0 : Tendsto (fun s : {σ : ℝ // 0 < σ} ↦ ENNReal.ofReal (K * (4 * s.1 ^ 2 / δ ^ 4)))
        (Filter.comap Subtype.val (𝓝 0)) (𝓝 0) := by
      have hc : Continuous (fun u : ℝ ↦ ENNReal.ofReal (K * (4 * u ^ 2 / δ ^ 4))) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have h0 : ENNReal.ofReal (K * (4 * (0 : ℝ) ^ 2 / δ ^ 4)) = 0 := by simp
      simpa only [Function.comp_def, h0] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.comp tendsto_comap
    have hm0 : Tendsto (fun s : {σ : ℝ // 0 < σ} ↦
        (preisachProbMeasure (isPreisachDensity_truncatedGaussian Inat Iint s.2) :
          Measure (ℝ × ℝ)) F) (Filter.comap Subtype.val (𝓝 0)) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0 (fun _ ↦ zero_le) hle_tail
    rw [hm0.limsup_eq]; exact zero_le

/-- Concrete non-vacuity verification on `truncatedGaussianDensity` witnessing all three regimes
of `proposition_three` on the nontrivial (`NeBot`) zero-limit filter `σ → 0⁺`. -/
theorem truncatedGaussianDensity_proposition_three_regimes :
    let F := Filter.comap (Subtype.val : {σ : ℝ // 0 < σ} → ℝ) (𝓝 0)
    ∃ (Rnat Rint ρ : ℝ) (hRint : 1 < Rint) (hR : Rint < Rnat) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1),
      Rnat = 3 ∧ Rint = 2 ∧ ρ = 1 / 2 ∧ Filter.NeBot F ∧
      ((∀ p ∈ segment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ), p.1 ≤ 1 / 2) ∧
        Tendsto (fun s : {σ : ℝ // 0 < σ} ↦ endemicContinuumEq hRint hR hρ hρ₁
          (isPreisachDensity_truncatedGaussian (1 / 2) (3 / 4) s.2) 0) F (𝓝 (endemicEq Rnat ρ))) ∧
      ((∀ p ∈ segment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ), 1 / 5 ≤ p.1) ∧
        Tendsto (fun s : {σ : ℝ // 0 < σ} ↦ endemicContinuumEq hRint hR hρ hρ₁
          (isPreisachDensity_truncatedGaussian (1 / 10) (1 / 5) s.2) 0) F (𝓝 (endemicEq Rint ρ))) ∧
      ((segment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ) ∩
          {p : ℝ × ℝ | 1 / 5 ≤ p.1 ∧ p.1 ≤ 3 / 10}).Nonempty ∧
        Tendsto (fun s : {σ : ℝ // 0 < σ} ↦ Metric.hausdorffDist
            (segment ℝ (endemicContinuumEq hRint hR hρ hρ₁
                (isPreisachDensity_truncatedGaussian (1 / 5) (3 / 10) s.2) 0)
              (endemicContinuumEq hRint hR hρ hρ₁
                (isPreisachDensity_truncatedGaussian (1 / 5) (3 / 10) s.2) 1))
            (segment ℝ (endemicEq Rint ρ) (endemicEq Rnat ρ) ∩
              {p : ℝ × ℝ | 1 / 5 ≤ p.1 ∧ p.1 ≤ 3 / 10})) F (𝓝 0)) := by
  intro F
  have hRint : (1 : ℝ) < 2 := by norm_num
  have hR : (2 : ℝ) < 3 := by norm_num
  have hρ : (0 : ℝ) < 1 / 2 := by norm_num
  have hρ₁ : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hp3 : ∀ {a b : ℝ} (h1 : 0 < a) (h2 : a < b) (h3 : b < 1), _ := fun h1 h2 h3 ↦
    proposition_three_nhds_zero hRint hR hρ hρ₁ h1 h2 h3 (truncatedGaussianDensity _ _)
      (isPreisachDensity_truncatedGaussian _ _)
      (tendsto_preisachProbMeasure_truncatedGaussianDensity h1 h2 h3)
  refine ⟨3, 2, 1 / 2, hRint, hR, hρ, hρ₁, rfl, rfl, rfl, neBot_comap_pos_nhds_zero, ?_, ?_, ?_⟩
  · have hl := (segment_endemicEq_threshold_iff hRint hR hρ (1 / 2) (3 / 4)).1.mpr (by
      rw [endemicEq_fst]; norm_num)
    exact ⟨hl, ((hp3 (by norm_num) (by norm_num) (by norm_num)).1 hl).1⟩
  · have hr := (segment_endemicEq_threshold_iff hRint hR hρ (1 / 10) (1 / 5)).2.1.mpr (by
      rw [endemicEq_fst]; norm_num)
    exact ⟨hr, ((hp3 (by norm_num) (by norm_num) (by norm_num)).2.1 hr).1⟩
  · have hi := (segment_endemicEq_threshold_iff hRint hR hρ (1 / 5) (3 / 10)).2.2.mpr (by
      rw [endemicEq_fst, endemicEq_fst]; norm_num)
    exact ⟨hi, (hp3 (by norm_num) (by norm_num) (by norm_num)).2.2 hi⟩

/-! ### 6. Counterexample to the Literal Printed `≤` Condition in Case 3 -/

/-- Counterexample refuting the literal `≤` condition in Case 3 of the endpoint limits: for
`R₀^{nat} = 3`, `R₀^{int} = 2`, `ρ = 1 / 2`, `I_{nat} = 1 / 10`, `I_{int} = 1 / 5` and
`truncatedGaussianDensity`, neither `I^*_0(σ)` nor `I^*_1(σ)` tends to `ρ * (1 - 1 / R₀^{nat})`. -/
theorem exists_counterexample_diracLimit_case3_le_typo :
    let F := Filter.comap (Subtype.val : {σ : ℝ // 0 < σ} → ℝ) (𝓝 0)
    ∃ (Rnat Rint ρ Inat Iint : ℝ) (hRint : 1 < Rint) (hR : Rint < Rnat)
      (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1),
      ρ < 1 ∧ 0 < Inat ∧ Inat < Iint ∧ Iint < 1 ∧
      Tendsto (fun s : {σ : ℝ // 0 < σ} ↦
          preisachProbMeasure (isPreisachDensity_truncatedGaussian Inat Iint s.2))
        F (𝓝 (diracProbMeasure (Inat, Iint))) ∧
      Iint ≤ ρ * (1 - 1 / Rnat) ∧ Inat ≤ ρ * (1 - 1 / Rnat) ∧
      ¬ Tendsto (fun s : {σ : ℝ // 0 < σ} ↦ endemicContinuumI hRint hR hρ hρ₁
          (isPreisachDensity_truncatedGaussian Inat Iint s.2) 0) F (𝓝 (ρ * (1 - 1 / Rnat))) ∧
      ¬ Tendsto (fun s : {σ : ℝ // 0 < σ} ↦ endemicContinuumI hRint hR hρ hρ₁
          (isPreisachDensity_truncatedGaussian Inat Iint s.2) 1) F (𝓝 (ρ * (1 - 1 / Rnat))) := by
  intro F
  have hlim := tendsto_preisachProbMeasure_truncatedGaussianDensity
    (Inat := 1 / 10) (Iint := 1 / 5) (by norm_num) (by norm_num) (by norm_num)
  have := neBot_comap_pos_nhds_zero
  refine ⟨3, 2, 1 / 2, 1 / 10, 1 / 5, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hlim, by norm_num, by norm_num, ?_, ?_⟩
  · intro hbad
    have heq := tendsto_nhds_unique (tendsto_endemicContinuumI_zero_dirac _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) (fun s : {σ : ℝ // 0 < σ} ↦
        isPreisachDensity_truncatedGaussian (1 / 10) (1 / 5) s.2) hlim) hbad
    rw [endemicEq_fst, endemicEq_fst] at heq; norm_num at heq
  · intro hbad
    have heq := tendsto_nhds_unique (tendsto_endemicContinuumI_one_dirac _ _ _ _
      (by norm_num) (by norm_num) (by norm_num) (fun s : {σ : ℝ // 0 < σ} ↦
        isPreisachDensity_truncatedGaussian (1 / 10) (1 / 5) s.2) hlim) hbad
    rw [endemicEq_fst, endemicEq_fst] at heq; norm_num at heq

end Papers.arxiv_2103_07989

end
