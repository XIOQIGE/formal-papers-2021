module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Lanconelli, Ramiro Scorolli, "A
   small time approximation for the solution to the Zakai Equation", arXiv:2105.12416,
   https://arxiv.org/abs/2105.12416, DOI: https://doi.org/10.1007/s11118-021-09950-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12416.Operators
public import PaperLib.Probability.StochasticCalculus.GirsanovEnlargement
public import PaperLib.Probability.StochasticDifferentialEquation.MultidimLipschitzSDE

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Independence.Sup

/-!
# Nonlinear Filtering Setup, Girsanov Decoupling, and Discrepancy Counterexamples

Formalizes the signal-observation filtering system (`FilteringSystem`), the Girsanov measure `ℙ₁`
and Brownian decoupling (`girsanovProb`, `observationProcess`, `girsanov_decoupling`), a canonical
product-Wiener realization (`canonicalFilteringMeasure`, `canonicalFilteringSystem`,
`exists_filteringSystem_witness`), and counterexamples for discrepancies in `arXiv:2105.12416v1`.

## Main declarations

* `Papers.arxiv_2105_12416.FilteringSystem`, `FilteringSystem.sigSigmaAlg`,
  `FilteringSystem.enlargedFiltration`, `FilteringSystem.hW_enlarged`,
  `FilteringSystem.girsanovIntegrand`,
  `FilteringSystem.locallyBrownianIntegrable_girsanovIntegrand`, `FilteringSystem.girsanovProb`,
  `FilteringSystem.observationProcess`, `FilteringSystem.observationProcess_eq_of_le_one`,
  `FilteringSystem.girsanovProb_eq_on_sigSigmaAlg`, `FilteringSystem.girsanov_decoupling`.
* `Papers.arxiv_2105_12416.canonicalFilteringMeasure`, `canonicalFilteringSystem`,
  `exists_filteringSystem_witness`.
* `Papers.arxiv_2105_12416.exists_assumption1_sde_not_mao_bound_without_M`,
  `Papers.arxiv_2105_12416.exists_adjoint_growth_bound_mismatch`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.12416v1`):
* Section 1 (`main.tex:113-123`, Eq. (1.2), Eq. (1.3)): `FilteringSystem`,
  `FilteringSystem.observationProcess_eq_of_le_one`.
* Section 1 (`main.tex:147-165`, Assumption 1.1, Eq. (1.6)): `canonicalFilteringSystem`,
  `exists_filteringSystem_witness`, `FilteringSystem.girsanovProb`,
  `FilteringSystem.girsanov_decoupling`.
* Section 2 (`main.tex:383-385`) and Eq. (1.6) (`main.tex:154`):
  `exists_assumption1_sde_not_mao_bound_without_M`, `exists_adjoint_growth_bound_mismatch`.

## Formalization notes

* `main.tex:154` (Eq. (1.6)) leaves `|b⋆(x)|` unsquared in `max{|a(x)|^2, |b⋆(x)|} ≤ M(1+|x|²)`
  (`exists_adjoint_growth_bound_mismatch`).
* `main.tex:384` omits the leading factor `M` from Mao's increment bound
  (`exists_assumption1_sde_not_mao_bound_without_M`).
-/

public section

namespace Papers.arxiv_2105_12416

open MeasureTheory ProbabilityTheory Set Real Filter Finset TauCeti TauCeti.Probability
open scoped Matrix ENNReal NNReal Topology

/-! ### 1. Canonical Nonlinear Filtering System and Girsanov Decoupling -/

/-- Nonlinear signal-observation filtering system on `(Ω, mΩ, P)` with signal SDE
`dX_t = b(X_t) dt + σ(X_t) dB_t`, `L²` initial state `X₀` with Lebesgue density `u₀`, and
independent 1D observation noise `W` driving `dY_t = h(X_t) dt + dW_t`. -/
structure FilteringSystem (d : ℕ) (Ω : Type*) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u₀ h : EuclideanSpace ℝ (Fin d) → ℝ) (y₀ : ℝ) where
  /-- Standing regularity, ellipticity, density, and Lipschitz bounds. -/
  assumption : Assumption1 d b σ u₀ h
  /-- Signal-and-initial-data filtration `(ℱSig_t)_{t ≥ 0}`. -/
  ℱSig : Filtration ℝ≥0 mΩ
  /-- Ambient probability measure property. -/
  prob : IsProbabilityMeasure P
  /-- `d`-dimensional driving Brownian motion `B` of the signal SDE. -/
  B : Fin d → ℝ≥0 → Ω → ℝ
  /-- `B` is an independent filtered pre-Brownian family with respect to `ℱSig`. -/
  hB : IsFilteredIndepPreBrownian ℱSig B P
  /-- Almost-sure continuous paths of `B`. -/
  hB_cont : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω)
  /-- Random initial state `X₀`. -/
  X₀ : Ω → EuclideanSpace ℝ (Fin d)
  /-- `X₀` is `ℱSig 0`-strongly measurable. -/
  X₀_meas : StronglyMeasurable[ℱSig 0] X₀
  /-- `X₀` has finite second moment (`X₀ ∈ L²(P)`). -/
  X₀_memLp : MemLp X₀ 2 P
  /-- `X₀` has Lebesgue probability density `u₀`. -/
  X₀_law : P.map X₀ = volume.withDensity (fun x ↦ ENNReal.ofReal (u₀ x))
  /-- Strong solution `X` of the `d`-dimensional signal SDE. -/
  X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)
  /-- `X` solves the signal SDE driven by `(ℱSig, B, P)` starting at `X₀`. -/
  hX : IsMultiItoSDESolution ℱSig B P
    (fun k ↦ hB.coord_isFilteredPreBrownianReal k) b σ X₀ X
  /-- Observation filtration `(ℱW_t)_{t ≥ 0}` for the 1D observation noise `W`. -/
  ℱW : Filtration ℝ≥0 mΩ
  /-- One-dimensional observation noise `W`. -/
  W : ℝ≥0 → Ω → ℝ
  /-- `W` is a filtered pre-Brownian motion with respect to `ℱW`. -/
  hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱW W P
  /-- Almost-sure continuous paths of `W`. -/
  hW_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)
  /-- Independence between observation noise `W` and `(X₀, B)` (`⨆ s, ℱSig s`). -/
  indep_W_sig : Indep (⨆ s, ℱW s) (⨆ s, ℱSig s) P

section FilteringSystemDerived

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {u₀ h : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : ℝ}
/-- Full `σ`-algebra `⨆ s, sys.ℱSig s` generated by the signal and initial data. -/
@[instance_reducible] noncomputable def FilteringSystem.sigSigmaAlg
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) : MeasurableSpace Ω := ⨆ s, sys.ℱSig s
lemma FilteringSystem.sigSigmaAlg_def (sys : FilteringSystem d Ω P b σ u₀ h y₀) :
    sys.sigSigmaAlg = ⨆ s, sys.ℱSig s := by rfl
/-- `sys.sigSigmaAlg` is a sub-`σ`-algebra of the ambient `σ`-algebra `mΩ`. -/
theorem FilteringSystem.sigSigmaAlg_le (sys : FilteringSystem d Ω P b σ u₀ h y₀) :
    sys.sigSigmaAlg ≤ mΩ := iSup_le sys.ℱSig.le
/-- Each `sys.ℱSig s` is contained in `sys.sigSigmaAlg`. -/
theorem FilteringSystem.le_sigSigmaAlg (sys : FilteringSystem d Ω P b σ u₀ h y₀) (s : ℝ≥0) :
    sys.ℱSig s ≤ sys.sigSigmaAlg := le_iSup sys.ℱSig s
/-- Initial enlargement `sys.ℱW.join₂ (Filtration.const ℝ≥0 sys.sigSigmaAlg ...)` incorporating
the full signal path and initial-state `σ`-algebra at time `0`. -/
noncomputable def FilteringSystem.enlargedFiltration
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) : Filtration ℝ≥0 mΩ :=
  sys.ℱW.join₂ (Filtration.const ℝ≥0 sys.sigSigmaAlg sys.sigSigmaAlg_le)
lemma FilteringSystem.enlargedFiltration_def (sys : FilteringSystem d Ω P b σ u₀ h y₀) :
    sys.enlargedFiltration = sys.ℱW.join₂
      (Filtration.const ℝ≥0 sys.sigSigmaAlg sys.sigSigmaAlg_le) := by rfl
@[simp, grind =] lemma FilteringSystem.enlargedFiltration_apply
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) (t : ℝ≥0) :
    sys.enlargedFiltration t = sys.ℱW t ⊔ sys.sigSigmaAlg := by rfl
/-- The observation noise `W` remains filtered pre-Brownian for `sys.enlargedFiltration`. -/
theorem FilteringSystem.hW_enlarged (sys : FilteringSystem d Ω P b σ u₀ h y₀) :
    TauCeti.Probability.IsFilteredPreBrownianReal sys.enlargedFiltration sys.W P :=
  PaperLib.IsFilteredPreBrownianReal.join₂_const_of_indep sys.hW sys.sigSigmaAlg_le sys.indep_W_sig
/-- Girsanov drift integrand `H(s, ω) = -h(X_s(ω))` centering `Y_t - y₀`. -/
noncomputable def FilteringSystem.girsanovIntegrand
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) (s : ℝ≥0) (ω : Ω) : ℝ := -h (sys.X s ω)
lemma FilteringSystem.girsanovIntegrand_def (sys : FilteringSystem d Ω P b σ u₀ h y₀) :
    sys.girsanovIntegrand = fun s ω ↦ -h (sys.X s ω) := by rfl
@[simp, grind =] lemma FilteringSystem.girsanovIntegrand_apply
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) (s : ℝ≥0) (ω : Ω) :
    sys.girsanovIntegrand s ω = -h (sys.X s ω) := by rfl
/-- The Girsanov drift integrand `-h(X_s)` is locally Brownian-integrable with respect to
`(sys.enlargedFiltration, P)`. -/
theorem FilteringSystem.locallyBrownianIntegrable_girsanovIntegrand
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) :
    LocallyBrownianIntegrable sys.enlargedFiltration P sys.girsanovIntegrand := by
  have := sys.prob; obtain ⟨H₀, _, hH₀⟩ := sys.assumption.h_bdd
  have hpred : IsStronglyPredictable sys.ℱSig sys.girsanovIntegrand :=
    let _ : MeasurableSpace (ℝ≥0 × Ω) := sys.ℱSig.predictable
    sys.assumption.continuous_h.neg.comp_stronglyMeasurable sys.hX.isStronglyPredictable
  exact (brownianIntegrable_of_bound (hpred.mono (measurableSpace_le_predictable_of_measurableSet
    (fun _ hA ↦ measurableSet_predictable_singleton_bot_prod
      ((sys.le_sigSigmaAlg 0).trans le_sup_right _ hA))
    (fun _ _ hA ↦ measurableSet_predictable_Ioi_prod
      ((sys.le_sigSigmaAlg _).trans le_sup_right _ hA)))) (K := H₀) fun t ω ↦ by
    rw [girsanovIntegrand_apply, abs_neg]; exact hH₀ (sys.X t ω)).locallyBrownianIntegrable
/-- Girsanov probability measure `ℙ₁` on `(Ω, mΩ)` tilting `P` on `[0, 1]`. -/
noncomputable def FilteringSystem.girsanovProb (sys : FilteringSystem d Ω P b σ u₀ h y₀) :
    Measure Ω := girsanovMeasure P (sys.hW_enlarged.stochasticExp sys.girsanovIntegrand) 1
lemma FilteringSystem.girsanovProb_def (sys : FilteringSystem d Ω P b σ u₀ h y₀) :
    sys.girsanovProb = girsanovMeasure P
      (sys.hW_enlarged.stochasticExp sys.girsanovIntegrand) 1 := by rfl
/-- Observation process `Y_t(ω) = y₀ + W_t(ω) - ∫₀^{t ∧ 1} (-h(X_s(ω))) ds`. -/
noncomputable def FilteringSystem.observationProcess
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) (t : ℝ≥0) (ω : Ω) : ℝ :=
  y₀ + girsanovDrift sys.W sys.girsanovIntegrand 1 t ω
lemma FilteringSystem.observationProcess_def (sys : FilteringSystem d Ω P b σ u₀ h y₀) :
    sys.observationProcess = fun t ω ↦
      y₀ + girsanovDrift sys.W sys.girsanovIntegrand 1 t ω := by rfl
@[simp, grind =] lemma FilteringSystem.observationProcess_apply
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) (t : ℝ≥0) (ω : Ω) :
    sys.observationProcess t ω = y₀ + girsanovDrift sys.W sys.girsanovIntegrand 1 t ω := by rfl
/-- For `t ≤ 1`, `Y_t(ω) = y₀ + ∫₀ᵗ h(X_s(ω)) ds + W_t(ω)`. -/
theorem FilteringSystem.observationProcess_eq_of_le_one
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) {t : ℝ≥0} (ht : t ≤ 1) (ω : Ω) :
    sys.observationProcess t ω =
      y₀ + (∫ s in Set.Ioc 0 t, h (sys.X s ω) ∂nnvolume) + sys.W t ω := by
  rw [observationProcess_apply, girsanovDrift_apply, min_eq_left ht]
  simp_rw [girsanovIntegrand_apply, integral_neg]; ring
/-- `sys.girsanovProb` agrees identically with `P` on `sys.sigSigmaAlg`. -/
theorem FilteringSystem.girsanovProb_eq_on_sigSigmaAlg
    (sys : FilteringSystem d Ω P b σ u₀ h y₀)
    {A : Set Ω} (hA : MeasurableSet[sys.sigSigmaAlg] A) : sys.girsanovProb A = P A :=
  let ⟨H₀, _, hH₀⟩ := sys.assumption.h_bdd
  (PaperLib.IsFilteredPreBrownianReal.initialEnlarge_girsanov_of_bdd_on_Ioc.{_, 0} sys.hW
    sys.hW_cont sys.sigSigmaAlg_le sys.indep_W_sig
    sys.locallyBrownianIntegrable_girsanovIntegrand (T := 1) (K := H₀)
    fun s _ ω ↦ by rw [girsanovIntegrand_apply, abs_neg]; exact hH₀ (sys.X s ω)).2.2.2.2.2.1 A hA
/-- **Girsanov change of measure and Brownian decoupling**: under `sys.girsanovProb`,
1. `sys.girsanovProb` is a probability measure mutually absolutely continuous with `P`,
2. `(Y_t - y₀)_{t ≥ 0}` is a continuous `sys.enlargedFiltration`-Brownian motion,
3. every `sys.sigSigmaAlg`-measurable observable keeps its `P`-law and is independent of the
   entire path `ω ↦ (t ↦ Y_t(ω) - y₀)`, and
4. `comap (fun ω t ↦ Y_t(ω) - y₀)` is independent of `sys.sigSigmaAlg`. -/
theorem FilteringSystem.girsanov_decoupling (sys : FilteringSystem d Ω P b σ u₀ h y₀) :
    IsProbabilityMeasure sys.girsanovProb ∧
      (sys.girsanovProb ≪ P ∧ P ≪ sys.girsanovProb) ∧
      TauCeti.Probability.IsFilteredPreBrownianReal sys.enlargedFiltration
        (fun t ω ↦ sys.observationProcess t ω - y₀) sys.girsanovProb ∧
      IsBrownianReal (fun t ω ↦ sys.observationProcess t ω - y₀) sys.girsanovProb ∧
      (∀ {E : Type*} [MeasurableSpace E] (ξ : Ω → E), Measurable[sys.sigSigmaAlg] ξ →
        sys.girsanovProb.map ξ = P.map ξ ∧
          IndepFun (fun ω (t : ℝ≥0) ↦ sys.observationProcess t ω - y₀) ξ sys.girsanovProb) ∧
      Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ sys.observationProcess t ω - y₀)
        inferInstance) sys.sigSigmaAlg sys.girsanovProb := by
  obtain ⟨H₀, _, hH₀⟩ := sys.assumption.h_bdd
  simp only [observationProcess_apply, add_sub_cancel_left, girsanovProb_def]
  rcases PaperLib.IsFilteredPreBrownianReal.initialEnlarge_girsanov_of_bdd_on_Ioc sys.hW
    sys.hW_cont sys.sigSigmaAlg_le sys.indep_W_sig
    sys.locallyBrownianIntegrable_girsanovIntegrand (T := 1) (K := H₀)
    fun s _ ω ↦ by rw [girsanovIntegrand_apply, abs_neg]; exact hH₀ (sys.X s ω)
    with ⟨hQ, hQP, hPQ, hWf, hWb, -, hξ, hi⟩
  exact ⟨hQ, ⟨hQP, hPQ⟩, hWf, hWb, hξ, hi⟩

end FilteringSystemDerived

/-! ### 2. Canonical Product-Wiener Realization and Non-Degenerate Witness -/

section CanonicalRealization
open MeasurableSpace (comap)

private lemma signal_lipschitz_of_assumption1 {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u₀ h : EuclideanSpace ℝ (Fin d) → ℝ} (hA : Assumption1 d b σ u₀ h) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖b x - b y‖ ≤ L * ‖x - y‖ ∧ ∀ i k : Fin d, |σ x i k - σ y i k| ≤ L * ‖x - y‖ := by
  obtain ⟨B, hB_nn, hB⟩ := hA.coeff_bdd; obtain ⟨L_σ, hLσ_nn, hLσ⟩ := hA.σ_lipschitz
  refine ⟨max ((d : ℝ) ^ 2 * B) L_σ, le_max_of_le_right hLσ_nn, fun x y ↦ ⟨?_, fun i k ↦ ?_⟩⟩
  · have hcoord (i : Fin d) : |(b x - b y).ofLp i| ≤ ((d : ℝ) * B) * ‖x - y‖ := by
      refine (Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hA.b_contDiff i).differentiable (by norm_num) z)
        (fun z _ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
        convex_univ (mem_univ y) (mem_univ x)).trans_eq'
          (by simp [Real.norm_eq_abs, PiLp.sub_apply])
      have hmap : fderiv ℝ (fun z ↦ (b z).ofLp i) z v =
          ∑ k : Fin d, v.ofLp k * coordPartial k (fun z ↦ (b z).ofLp i) z := by
        conv_lhs => rw [show v = ∑ k : Fin d, v.ofLp k • EuclideanSpace.single k (1 : ℝ) by
          ext k; simp [EuclideanSpace.single, Pi.single_apply]]
        simp [coordPartial_apply]
      rw [hmap, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ ‖v‖ * B)
        fun k _ ↦ by
          rw [abs_mul, ← Real.norm_eq_abs (v.ofLp k)]
          exact mul_le_mul (PiLp.norm_apply_le v k) (((hB z).1 i).2.1 k)
            (abs_nonneg _) (norm_nonneg v)).trans_eq (by simp; ring))
    rw [show b x - b y = ∑ i : Fin d, (b x - b y).ofLp i • EuclideanSpace.single i (1 : ℝ) by
      ext k; simp [EuclideanSpace.single, Pi.single_apply]]
    exact ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ by
      simpa [norm_smul, EuclideanSpace.single, PiLp.norm_single] using hcoord i).trans_eq
        (by simp; ring))).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · exact (hLσ x y i k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

private lemma iIndep_comap_of_measurePreserving {ι Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω} {ν : Measure Ω'} {f : Ω → Ω'}
    (hf : MeasurePreserving f μ ν) {m : ι → MeasurableSpace Ω'}
    (hm : ∀ i, m i ≤ mΩ') (hInd : iIndep m ν) : iIndep (fun i ↦ (m i).comap f) μ := by
  rw [iIndep_iff] at hInd ⊢; intro s g hg
  choose A hAm hAeq using fun i : s ↦ hg i.1 i.2; classical
  let B : ι → Set Ω' := fun i ↦ if hi : i ∈ s then A ⟨i, hi⟩ else Set.univ
  have hBm : ∀ i ∈ s, MeasurableSet[m i] (B i) := fun i hi ↦ by simpa [B, hi] using hAm ⟨i, hi⟩
  have hgeq : ∀ i ∈ s, g i = f ⁻¹' B i := fun i hi ↦ by simpa [B, hi] using (hAeq ⟨i, hi⟩).symm
  have hinter : (⋂ i ∈ s, g i) = f ⁻¹' (⋂ i ∈ s, B i) := by
    ext ω; simp only [Set.mem_iInter, Set.mem_preimage]
    exact ⟨fun h i hi ↦ by change ω ∈ f ⁻¹' B i; rw [← hgeq i hi]; exact h i hi,
      fun h i hi ↦ by rw [hgeq i hi]; exact h i hi⟩
  have hm' : MeasurableSet[mΩ'] (⋂ i ∈ s, B i) :=
    MeasurableSet.biInter s.countable_toSet fun i hi ↦ hm i _ (hBm i hi)
  rw [hinter, hf.measure_preimage hm'.nullMeasurableSet, hInd s hBm]
  exact Finset.prod_congr rfl fun i hi ↦ by
    rw [hgeq i hi, hf.measure_preimage (hm i _ (hBm i hi)).nullMeasurableSet]

private lemma comap_fst_le {Ω₁ Ω₂ α : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace α] {f : Ω₁ → α} (hf : Measurable f) :
    comap (fun ω : Ω₁ × Ω₂ ↦ f ω.1) inferInstance ≤
      comap (Prod.fst : Ω₁ × Ω₂ → Ω₁) inferInstance :=
  (hf.comp (comap_measurable Prod.fst)).comap_le

/-- Canonical product probability measure `multiWienerMeasure (Fin (d + 1)) × (u₀ dx)` on
`MultiWienerSpace (Fin (d + 1)) × EuclideanSpace ℝ (Fin d)`. -/
noncomputable def canonicalFilteringMeasure {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (MultiWienerSpace (Fin (d + 1)) × EuclideanSpace ℝ (Fin d)) :=
  (multiWienerMeasure (Fin (d + 1))).prod (volume.withDensity (fun x ↦ ENNReal.ofReal (u₀ x)))
lemma canonicalFilteringMeasure_def {d : ℕ} (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    canonicalFilteringMeasure u₀ = (multiWienerMeasure (Fin (d + 1))).prod
      (volume.withDensity (fun x ↦ ENNReal.ofReal (u₀ x))) := by rfl

/-- Canonical product-Wiener realization of `FilteringSystem` for any coefficients `(b, σ, u₀, h)`
satisfying `Assumption1 d b σ u₀ h` and finite second moment `∫ ‖x‖² u₀(x) dx < ∞`. -/
noncomputable def canonicalFilteringSystem {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u₀ h : EuclideanSpace ℝ (Fin d) → ℝ} (hA : Assumption1 d b σ u₀ h)
    (hX₀_l2 : Integrable (fun x ↦ ‖x‖ ^ 2 * u₀ x) volume) (y₀ : ℝ) :
    FilteringSystem d (MultiWienerSpace (Fin (d + 1)) × EuclideanSpace ℝ (Fin d))
      (canonicalFilteringMeasure u₀) b σ u₀ h y₀ := by
  let Ω := MultiWienerSpace (Fin (d + 1)) × EuclideanSpace ℝ (Fin d)
  let μ₀ := volume.withDensity (fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (u₀ x))
  have : IsProbabilityMeasure μ₀ := ⟨by rw [withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hA.u₀_integral_one.1
      (.of_forall hA.u₀_nonneg), hA.u₀_integral_one.2, ENNReal.ofReal_one]⟩
  let P : Measure Ω := (multiWienerMeasure (Fin (d + 1))).prod μ₀
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let B₁ (t : ℝ≥0) (ω₁ : MultiWienerSpace (Fin (d + 1))) (k : Fin d) : ℝ :=
    multiWienerCoord k.castSucc t ω₁
  let B : Fin d → ℝ≥0 → Ω → ℝ := fun k t ω ↦ B₁ t ω.1 k
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ multiWienerCoord (Fin.last d) t ω.1
  let X₀ : Ω → EuclideanSpace ℝ (Fin d) := Prod.snd
  have hmB₁ (t : ℝ≥0) : Measurable (B₁ t) := measurable_pi_iff.mpr fun k ↦
    (measurable_gluedWienerProcess t).comp (measurable_pi_apply k.castSucc)
  have hmB (t : ℝ≥0) : StronglyMeasurable (fun ω (k : Fin d) ↦ B k t ω) :=
    ((hmB₁ t).comp measurable_fst).stronglyMeasurable
  have hmW (t : ℝ≥0) : StronglyMeasurable (W t) := ((measurable_gluedWienerProcess t).comp
    ((measurable_pi_apply (Fin.last d)).comp measurable_fst)).stronglyMeasurable
  let ℱ_B := Filtration.natural (fun t ω (k : Fin d) ↦ B k t ω) hmB
  have hm_X₀ : comap X₀ inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    (continuous_snd : Continuous (Prod.snd : Ω → EuclideanSpace ℝ (Fin d))).measurable.comap_le
  let ℱSig := ℱ_B.join₂ (Filtration.const ℝ≥0 (comap X₀ inferInstance) hm_X₀)
  let ℱW := Filtration.natural W hmW
  have hmp_fst : MeasurePreserving Prod.fst P _ := measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd P μ₀ := measurePreserving_snd
  have hm_fst (i : Fin (d + 1)) :
      comap (fun ω : Ω ↦ ω.1 i) inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    ((measurable_pi_apply i).comp measurable_fst).comap_le
  have hcoord_pre (j : Fin (d + 1)) : IsPreBrownianReal (fun t (ω : Ω) ↦
      multiWienerCoord j t ω.1) P := ⟨fun I ↦ (isPreBrownianReal_gluedWienerProcess.hasLaw I).comp
    (((show MeasurePreserving (Function.eval j) (multiWienerMeasure (Fin (d + 1)))
      stdWienerInfinitePi from by rw [multiWienerMeasure_def]; exact measurePreserving_eval _ j)
      |>.comp hmp_fst).hasLaw)⟩
  have hi_fst : iIndep (fun i : Fin (d + 1) ↦ comap (fun ω : Ω ↦ ω.1 i) inferInstance) P := by
    have hi_multi : iIndep (fun i : Fin (d + 1) ↦ comap (fun ω₁ : MultiWienerSpace (Fin (d + 1)) ↦
        ω₁ i) inferInstance) (multiWienerMeasure (Fin (d + 1))) := by
      rw [multiWienerMeasure_def]; exact (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).iIndep
    have h := iIndep_comap_of_measurePreserving hmp_fst
      (fun i ↦ (measurable_pi_apply i).comap_le) hi_multi
    convert h using 2 with i; rw [MeasurableSpace.comap_comp]; rfl
  have hB_iIndep : iIndepFun (fun k ω t ↦ B k t ω) P := (iIndepFun_iff_iIndep _ _ _).mpr
    (iIndep_of_iIndep_of_le (hi_fst.precomp (Fin.castSucc_injective d)) fun (k : Fin d) ↦
      ((measurable_pi_iff.mpr fun t ↦ measurable_gluedWienerProcess t).comp
        (comap_measurable fun ω : Ω ↦ ω.1 k.castSucc)).comap_le)
  have hFB := IsIndepPreBrownian.isFilteredIndepPreBrownian_natural
    ⟨hP_prob, fun (k : Fin d) ↦ hcoord_pre k.castSucc, hB_iIndep⟩ hmB
  have hInd_fst_snd : Indep (comap (Prod.fst : Ω → _) inferInstance) (comap X₀ inferInstance) P :=
    (IndepFun_iff_Indep _ _ P).mp (indepFun_prod
      (μ := multiWienerMeasure (Fin (d + 1))) (ν := μ₀) measurable_id measurable_id)
  have hB_filt : IsFilteredIndepPreBrownian ℱSig B P := by
    refine isFilteredIndepPreBrownian_iff.mpr ⟨hP_prob, fun k ↦ hcoord_pre k.castSucc,
      fun k t ↦ (hFB.2.2.1 k t).mono le_sup_left le_rfl, fun s t hst ↦ ⟨(hFB.2.2.2 hst).1, ?_⟩⟩
    have hm_diff := comap_fst_le (Ω₂ := EuclideanSpace ℝ (Fin d))
      (f := B₁ t - B₁ s) ((hmB₁ t).sub (hmB₁ s))
    exact ((hFB.2.2.2 hst).2.symm.sup_left (indep_of_indep_of_le_right hInd_fst_snd.symm
      (sup_le (iSup₂_le fun u _ ↦ comap_fst_le (f := B₁ u) (hmB₁ u)) hm_diff))
      (ℱ_B.le s) hm_X₀ (hm_diff.trans measurable_fst.comap_le)).symm
  have hX₀_meas : StronglyMeasurable[ℱSig 0] X₀ :=
    (continuous_id.stronglyMeasurable.comp_measurable (comap_measurable X₀)).mono le_sup_right
  have hX₀_memLp : MemLp X₀ 2 P := (memLp_two_iff_integrable_sq_norm
    continuous_snd.aestronglyMeasurable).mpr ((hmp_snd.integrable_comp (by fun_prop :
      AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) μ₀)).mpr
      ((integrable_withDensity_iff (ENNReal.measurable_ofReal.comp hA.u₀_meas)
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr (hX₀_l2.congr (.of_forall fun x ↦ by
          simp [ENNReal.toReal_ofReal (hA.u₀_nonneg x)]))))
  have hB_cont : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω) := fun k ↦
    .of_forall fun ω ↦ continuous_multiWienerCoord k.castSucc ω.1
  have hexX := exists_isMultiItoSDESolution_of_lipschitz ℱSig B P (fun k ↦
    hB_filt.coord_isFilteredPreBrownianReal k) hB_cont b σ
    (signal_lipschitz_of_assumption1 hA) X₀ hX₀_meas hX₀_memLp
  have hInd_W_sigB : Indep (comap (fun ω : Ω ↦ ω.1 (Fin.last d)) inferInstance)
      (⨆ k : Fin d, comap (fun ω : Ω ↦ ω.1 k.castSucc) inferInstance) P := by
    have hind := indep_iSup_of_disjoint hm_fst hi_fst
      ((Set.disjoint_singleton_left (a := Fin.last d) (s := Set.range
        (Fin.castSucc : Fin d → Fin (d + 1)))).mpr fun ⟨k, hk⟩ ↦ Fin.castSucc_ne_last k hk)
    simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, Set.mem_range, iSup_exists] at hind
    rw [iSup_comm] at hind; simpa only [iSup_iSup_eq_right] using hind
  have hInd_W_sig : Indep (⨆ s, ℱW s) (⨆ s, ℱSig s) P := by
    let m_W := comap (fun ω : Ω ↦ ω.1 (Fin.last d)) inferInstance
    let m_sigB := ⨆ k : Fin d, comap (fun ω : Ω ↦ ω.1 k.castSucc) inferInstance
    have h_full : Indep m_W (m_sigB ⊔ comap X₀ inferInstance) P :=
      (hInd_W_sigB.symm.sup_left (indep_of_indep_of_le_right hInd_fst_snd.symm (sup_le
        (iSup_le fun k ↦ comap_fst_le (measurable_pi_apply k.castSucc))
        (comap_fst_le (measurable_pi_apply (Fin.last d)))))
        (iSup_le fun k ↦ hm_fst k.castSucc) hm_X₀ (hm_fst (Fin.last d))).symm
    exact indep_of_indep_of_le h_full (iSup_le fun _ ↦ iSup₂_le fun u _ ↦
      ((measurable_gluedWienerProcess u).comp (comap_measurable _)).comap_le)
      (iSup_le fun _ ↦ sup_le (iSup₂_le fun u _ ↦ ((measurable_pi_iff.mpr fun k : Fin d ↦
        (measurable_gluedWienerProcess u).comp ((comap_measurable fun ω : Ω ↦ ω.1 k.castSucc).mono
          (le_iSup (fun j : Fin d ↦ comap (fun ω : Ω ↦ ω.1 j.castSucc) inferInstance) k)
          le_rfl)).comap_le : MeasurableSpace.comap (fun ω k ↦ B k u ω) _ ≤ m_sigB).trans
        le_sup_left) le_sup_right)
  exact
    { assumption := hA, ℱSig := ℱSig, prob := hP_prob, B := B, hB := hB_filt,
      hB_cont := hB_cont, X₀ := X₀, X₀_meas := hX₀_meas, X₀_memLp := hX₀_memLp,
      X₀_law := hmp_snd.map_eq, X := hexX.choose, hX := hexX.choose_spec, ℱW := ℱW, W := W,
      hW := (hcoord_pre (Fin.last d)).isFilteredPreBrownianReal_natural hmW,
      hW_cont := .of_forall fun ω ↦ continuous_multiWienerCoord (Fin.last d) ω.1,
      indep_W_sig := hInd_W_sig }

private noncomputable def stdGaussianDensity (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)

private lemma assumption1_const_gaussian {d : ℕ} (hd : 0 < d)
    (b₀ : EuclideanSpace ℝ (Fin d)) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    Assumption1 d (fun _ ↦ b₀) (fun _ ↦ σ₀ • 1) (stdGaussianDensity d)
        (fun x ↦ Real.sin (x.ofLp ⟨0, hd⟩)) ∧ (∀ x, 0 < stdGaussianDensity d x) ∧
      (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sin (x.ofLp ⟨0, hd⟩)) ≠ 0 ∧
      Integrable (fun x ↦ ‖x‖ ^ 2 * stdGaussianDensity d x) volume := by
  let i₀ : Fin d := ⟨0, hd⟩; let c_norm : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  let σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ σ₀ • 1
  let u₀ := stdGaussianDensity d; let g₁ : ℝ → ℝ := fun t ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.sin (x.ofLp i₀)
  have hc_pos : 0 < c_norm := Real.rpow_pos_of_pos (by positivity) _
  have hu₀_pos (x) : 0 < u₀ x := mul_pos hc_pos (Real.exp_pos _)
  have hu₀_meas : Measurable u₀ := by dsimp only [u₀]; unfold stdGaussianDensity; fun_prop
  have ha_const (x) : diffusionMatrix σ x = (σ₀ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [diffusionMatrix_def]; dsimp [σ]; simp [sq, smul_smul]
  have haij (i j) : (fun y ↦ diffusionMatrix σ y i j) =
      fun _ ↦ ((σ₀ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j := funext fun y ↦ by rw [ha_const y]
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hexp_pt (x : EuclideanSpace ℝ (Fin d)) : Real.exp (-‖x‖ ^ 2 / 2) = ∏ i, g₁ (e x i) := by
    simp only [e, MeasurableEquiv.coe_toLp_symm, g₁, ← Real.exp_sum]; congr 1
    rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs, neg_div, div_eq_mul_inv,
      Finset.sum_mul, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hu₀_int : Integrable u₀ volume ∧ ∫ x, u₀ x = 1 := by
    refine ⟨(((hmp.integrable_comp_emb e.measurableEmbedding).mpr (Integrable.fintype_prod fun _ ↦
      integrable_exp_neg_mul_sq (by norm_num))).congr (.of_forall fun x ↦
        (hexp_pt x).symm)).const_mul c_norm, ?_⟩
    change ∫ x, c_norm * Real.exp (-‖x‖ ^ 2 / 2) = 1; simp_rw [integral_const_mul, hexp_pt]
    rw [hmp.integral_comp' (fun y : Fin d → ℝ ↦ ∏ i, g₁ (y i)),
      integral_fintype_prod_volume_eq_pow g₁, Fintype.card_fin,
      show ∫ t : ℝ, g₁ t = (2 * Real.pi) ^ (1 / 2 : ℝ) by
        dsimp only [g₁]; rw [integral_gaussian (1 / 2),
          show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.sqrt_eq_rpow],
      ← Real.rpow_natCast ((2 * Real.pi) ^ (1 / 2 : ℝ)) d, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity), show -(d : ℝ) / 2 + 1 / 2 * (d : ℝ) = 0 by ring,
      Real.rpow_zero]
  have h_t2_g1 : Integrable (fun t : ℝ ↦ t ^ 2 * g₁ t) volume := by
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 4).mono'
      (by fun_prop) (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
    exact (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (t ^ 2 / 4)] :
        t ^ 2 ≤ 4 * Real.exp (t ^ 2 / 4)) (Real.exp_pos _).le).trans_eq
      (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
  have h_l2 : Integrable (fun x ↦ ‖x‖ ^ 2 * u₀ x) volume := by
    have hterm (i : Fin d) : Integrable (fun x ↦ (x.ofLp i) ^ 2 * u₀ x) volume := by
      let fac (j : Fin d) (t : ℝ) : ℝ := if j = i then t ^ 2 * g₁ t else g₁ t
      have heq : (fun x ↦ (x.ofLp i) ^ 2 * u₀ x) = fun x ↦ c_norm * ∏ j, fac j (e x j) := by
        ext x; rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        simp only [fac, ↓reduceIte, mul_assoc]
        rw [Finset.prod_congr rfl fun j hj ↦
            ite_eq_right_iff.mpr fun hji ↦ False.elim ((Finset.mem_erase.mp hj).1 hji),
          Finset.mul_prod_erase Finset.univ (fun j ↦ g₁ (e x j)) (Finset.mem_univ i),
          ← hexp_pt x]
        dsimp [u₀, e]; unfold stdGaussianDensity; ring
      rw [heq]; refine Integrable.const_mul ((hmp.integrable_comp_emb e.measurableEmbedding).mpr
        (Integrable.fintype_prod fun j ↦ ?_)) c_norm
      by_cases hij : j = i
      · subst hij; simpa [fac] using h_t2_g1
      · simpa [fac, hij, g₁] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (fun x ↦ ‖x‖ ^ 2 * u₀ x) = fun x ↦ ∑ i, (x.ofLp i) ^ 2 * u₀ x by
      ext x; rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs, Finset.sum_mul]]
    exact integrable_finsetSum Finset.univ fun i _ ↦ hterm i
  let B₀ : ℝ := ‖b₀‖ + σ₀ ^ 2; have hB₀ : 0 ≤ B₀ := by positivity
  refine ⟨⟨⟨σ₀ ^ 2 / 2, 2 * σ₀ ^ 2, (isUniformlyElliptic_iff _ _ _).mpr
      ⟨by positivity, by nlinarith [sq_pos_of_pos hσ₀], fun x z ↦ ?_⟩⟩, fun _ ↦ contDiff_const,
    fun i j ↦ by rw [haij i j]; exact contDiff_const, ⟨B₀, hB₀, fun x ↦ ?_⟩,
    ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩, hu₀_meas, fun x ↦ (hu₀_pos x).le,
    ⟨c_norm, hc_pos.le, fun x ↦ ?_⟩, hu₀_int, ⟨1, zero_le_one, fun x ↦ Real.abs_sin_le_one _⟩,
    ⟨1, zero_le_one, fun x₁ x₂ ↦ ?_⟩⟩, hu₀_pos, fun hh0 ↦ ?_, h_l2⟩
  · rw [show (∑ i : Fin d, ∑ j : Fin d, diffusionMatrix σ x i j * z.ofLp i * z.ofLp j) =
        σ₀ ^ 2 * ∑ i : Fin d, z.ofLp i ^ 2 by
      simp only [ha_const x, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp; ring]
    have hsq_nn : 0 ≤ ∑ i : Fin d, z.ofLp i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact ⟨by nlinarith, by nlinarith⟩
  · refine ⟨fun i ↦ ⟨(PiLp.norm_apply_le b₀ i).trans (by linarith [sq_nonneg σ₀]),
        by simp [hB₀]⟩, fun i j ↦ ⟨?_, by rw [haij i j]; simp [hB₀]⟩⟩
    rw [ha_const x]; by_cases hij : i = j
    · simp only [hij, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        abs_of_nonneg (sq_nonneg σ₀)]
      exact le_add_of_nonneg_left (norm_nonneg b₀)
    · simp [hij, hB₀]
  · rw [abs_of_pos (hu₀_pos x)]; exact (mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x‖])) hc_pos.le).trans_eq (mul_one _)
  · exact (Real.abs_sin_sub_sin_le _ _).trans
      (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x₁ - x₂) i₀)
  · have := congrFun hh0 (EuclideanSpace.single i₀ (Real.pi / 2))
    dsimp only [i₀] at this; simp [Real.sin_pi_div_two] at this

/-- Intended-domain witness for `FilteringSystem` in every dimension `d ≥ 1` with `b ≡ 0`,
`σ ≡ I_d`, standard multivariate Gaussian initial density `u₀`, and `h(x) = sin x₀`. -/
theorem exists_filteringSystem_witness {d : ℕ} (hd : 0 < d) (y₀ : ℝ) :
    ∃ (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (u₀ h : EuclideanSpace ℝ (Fin d) → ℝ),
      Integrable (fun x ↦ ‖x‖ ^ 2 * u₀ x) volume ∧
      ∃ sys : FilteringSystem d
          (MultiWienerSpace (Fin (d + 1)) × EuclideanSpace ℝ (Fin d))
          (canonicalFilteringMeasure u₀) b σ u₀ h y₀,
        (∀ x, 0 < u₀ x) ∧ h ≠ 0 ∧ IsProbabilityMeasure sys.girsanovProb ∧
        IsBrownianReal (fun t ω ↦ sys.observationProcess t ω - y₀) sys.girsanovProb ∧
        Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ sys.observationProcess t ω - y₀)
          inferInstance) sys.sigSigmaAlg sys.girsanovProb := by
  obtain ⟨hA, hu₀_pos, hh_ne, hl2⟩ := assumption1_const_gaussian hd 0 zero_lt_one
  let sys := canonicalFilteringSystem hA hl2 y₀
  obtain ⟨hQ_prob, _, _, hW'_bm, _, hInd⟩ := sys.girsanov_decoupling.{_, 0}
  exact ⟨_, _, _, _, hl2, sys, hu₀_pos, hh_ne, hQ_prob, hW'_bm, hInd⟩

end CanonicalRealization

/-! ### 3. Compiling Genuine-Carrier Counterexamples for Source Discrepancies -/

section Counterexamples

/-- Counterexample showing that omitting the leading growth factor `M` from Mao's `L²` increment
bound produces an inequality violated under all standing coefficient hypotheses (`d = 1`, `b ≡ 0`,
`σ ≡ 20`, Gaussian density `u₀`, `h(x) = sin x`, `L = 1`, `M = 160000`, `T = 10⁻¹⁰`,
`s = r = 0`, `x = 0`). -/
theorem exists_assumption1_sde_not_mao_bound_without_M :
    ∃ (b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (σ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ)
      (u₀ h : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1))
      (ξ : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (L M : ℝ) (T s r : ℝ≥0),
      Assumption1 1 b σ u₀ h ∧ IsObservationLipschitzConst h L ∧ IsAdjointGrowthConst b σ M ∧
      IsMultiItoSDESolution (multiWienerFiltration (Fin 1)) (multiWienerCoord (κ := Fin 1))
        (multiWienerMeasure (Fin 1)) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
        (adjointDrift b σ) σ (fun _ ↦ x) ξ ∧
      0 < T ∧ (T : ℝ) < 1 ∧ s ≤ T ∧ r ≤ T ∧
      2 * L ^ 2 * (1 + ‖x‖ ^ 2) * (1 + (T : ℝ)) *
          Real.exp (2 * (√M + M / 2) * (T : ℝ)) * |(T : ℝ) - (s : ℝ) - (r : ℝ)| <
        ∫ ω, |h (ξ (T - s) ω) - h (ξ r ω)| ^ 2 ∂(multiWienerMeasure (Fin 1)) := by
  let b : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let σ : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (20 : ℝ) • 1
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ Real.sin (z.ofLp ⟨0, Nat.zero_lt_one⟩)
  let ξ : ℝ≥0 → MultiWienerSpace (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun t ω ↦ (20 : ℝ) • WithLp.toLp 2 (fun i : Fin 1 ↦ multiWienerCoord i t ω)
  let T : ℝ≥0 := (1 : ℝ≥0) / 10 ^ 10
  have hA := (assumption1_const_gaussian Nat.zero_lt_one 0 (by norm_num : (0 : ℝ) < 20)).1
  have ha_const (z i j) : diffusionMatrix σ z i j = 400 := by
    fin_cases i; fin_cases j; rw [diffusionMatrix_apply, Fin.sum_univ_one]; simp [σ]; norm_num
  have hadj : adjointDrift b σ = b := by
    ext z i; rw [adjointDrift_apply, Fin.sum_univ_one, show (fun y ↦ diffusionMatrix σ y i 0) =
      fun _ ↦ (400 : ℝ) from funext fun y ↦ ha_const y i 0, coordPartial_const]; simp [b]
  have hL : IsObservationLipschitzConst h 1 := isObservationLipschitzConst_iff h 1 |>.mpr
    ⟨zero_lt_one, fun x₁ x₂ ↦ (Real.abs_sin_sub_sin_le _ _).trans
      (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x₁ - x₂) ⟨0, Nat.zero_lt_one⟩)⟩
  have hM : IsAdjointGrowthConst b σ 160000 := (isAdjointGrowthConst_iff b σ 160000).mpr
    ⟨by norm_num, fun z ↦ ⟨by rw [Fin.sum_univ_one, Fin.sum_univ_one, ha_const z]
                              nlinarith [sq_nonneg ‖z‖],
      by rw [hadj]; simp only [b, norm_zero]; positivity,
      by rw [hadj]; simp only [b, norm_zero, zero_pow two_ne_zero]; positivity,
      by rw [Fin.sum_univ_one, Fin.sum_univ_one]; simp [σ]; nlinarith [sq_nonneg ‖z‖]⟩⟩
  have hξ : IsMultiItoSDESolution (multiWienerFiltration (Fin 1)) (multiWienerCoord (κ := Fin 1))
      (multiWienerMeasure (Fin 1)) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (adjointDrift b σ) σ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) ξ := by
    rw [hadj, ← (show (fun _ : EuclideanSpace ℝ (Fin 1) ↦ Matrix.of fun _ _ ↦ (20 : ℝ)) = σ by
      ext _ i j; fin_cases i; fin_cases j; simp [σ])]
    exact isMultiItoSDESolution_smul_multiWienerCoord 20
  have hT_coe : (T : ℝ) = (10 : ℝ) ^ (-10 : ℤ) := by dsimp [T]; norm_num
  have hT_pos : (0 : ℝ≥0) < T := by dsimp [T]; positivity
  refine ⟨b, σ, stdGaussianDensity 1, h, 0, ξ, 1, 160000, T, 0, 0, hA, hL, hM, hξ, hT_pos,
    by rw [hT_coe]; norm_num, zero_le, zero_le, ?_⟩
  have hlhs_lt : 2 * (1 : ℝ) ^ 2 * (1 + ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2) * (1 + (T : ℝ)) *
      Real.exp (2 * (√160000 + 160000 / 2) * (T : ℝ)) * |(T : ℝ) - 0 - 0| < 2.01 * (T : ℝ) := by
    have hsqrtM : √(160000 : ℝ) = 400 := by
      rw [show (160000 : ℝ) = 400 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (-(2 / 1000 : ℝ))) (Real.exp_pos (2 / 1000 : ℝ)).le
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos (2 / 1000 : ℝ)).ne'] at h1
    have hexp_le : Real.exp (2 * (400 + 160000 / 2) * (T : ℝ)) ≤ 1000 / 998 := by
      refine (Real.exp_le_exp.mpr ?_).trans (by linarith : Real.exp (2 / 1000 : ℝ) ≤ 1000 / 998)
      rw [hT_coe]; norm_num
    have h_prod : (1 + (T : ℝ)) * Real.exp (2 * (400 + 160000 / 2) * (T : ℝ)) < 1.005 :=
      (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_lt (by rw [hT_coe]; norm_num)
    simp only [one_pow, mul_one, norm_zero, zero_pow two_ne_zero, add_zero, sub_zero,
      abs_of_nonneg T.coe_nonneg, hsqrtM]
    calc 2 * (1 + (T : ℝ)) * Real.exp (2 * (400 + 160000 / 2) * (T : ℝ)) * (T : ℝ)
      _ = 2 * ((1 + (T : ℝ)) * Real.exp (2 * (400 + 160000 / 2) * (T : ℝ))) * (T : ℝ) := by ring
      _ < 2 * 1.005 * (T : ℝ) := by gcongr
      _ = 2.01 * (T : ℝ) := by ring
  have hrhs_rew : ∫ ω, |h (ξ (T - 0) ω) - h (ξ 0 ω)| ^ 2 ∂(multiWienerMeasure (Fin 1)) =
      ∫ u : ℝ, gaussianPDFReal 0 T u * (Real.sin (20 * u)) ^ 2 := by
    have hlaw := hasLaw_sub_multiWienerCoord (κ := Fin 1) 0 (zero_le : 0 ≤ T)
    rw [tsub_zero] at hlaw
    rw [show (fun ω ↦ |h (ξ (T - 0) ω) - h (ξ 0 ω)| ^ 2) =
        (fun u : ℝ ↦ (Real.sin (20 * u)) ^ 2) ∘ (multiWienerCoord 0 T - multiWienerCoord 0 0) by
          ext ω; simp [h, ξ, multiWienerCoord_zero],
      hlaw.integral_comp (by fun_prop : Continuous fun u : ℝ ↦
        Real.sin (20 * u) ^ 2).aestronglyMeasurable,
      integral_gaussianReal_eq_integral_smul hT_pos.ne']; rfl
  have hrhs_gt : 2.01 * (T : ℝ) < ∫ u : ℝ, gaussianPDFReal 0 T u * (Real.sin (20 * u)) ^ 2 := by
    let a : ℝ := √(T : ℝ) / 2; let b_int : ℝ := √(T : ℝ)
    have ha_sq : √(T : ℝ) = (10 : ℝ) ^ (-5 : ℤ) := by
      rw [hT_coe, show (10 : ℝ) ^ (-10 : ℤ) = ((10 : ℝ) ^ (-5 : ℤ)) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have h_int_full :
        Integrable (fun u : ℝ ↦ gaussianPDFReal 0 T u * (Real.sin (20 * u)) ^ 2) volume :=
      (integrable_gaussianPDFReal 0 T).mono' (by fun_prop) (.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))]
        exact mul_le_of_le_one_right (gaussianPDFReal_nonneg _ _ _)
          (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)))
    have h_pt_lower : ∀ u ∈ Icc a b_int,
        (1 / 2 : ℝ) * (√(2 * Real.pi * (T : ℝ)))⁻¹ * ((20 / Real.pi) * √(T : ℝ)) ^ 2 ≤
          gaussianPDFReal 0 T u * (Real.sin (20 * u)) ^ 2 := fun u hu ↦ by
      have hu_nn : 0 ≤ u := (div_nonneg (Real.sqrt_nonneg _) (by norm_num) : 0 ≤ a).trans hu.1
      have h20 : 20 * u ≤ 20 * √(T : ℝ) := mul_le_mul_of_nonneg_left hu.2 (by norm_num)
      rw [ha_sq] at h20; norm_num at h20
      have hsin_lb : (20 / Real.pi) * √(T : ℝ) ≤ Real.sin (20 * u) :=
        ((by ring : (20 / Real.pi) * √(T : ℝ) = 2 / Real.pi * (20 * a)) ▸
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu.1 (by norm_num))
            (div_nonneg (by norm_num) Real.pi_pos.le)).trans
          (Real.mul_le_sin (mul_nonneg (by norm_num) hu_nn) (by linarith [Real.pi_gt_three]))
      have hu_sq : u ^ 2 ≤ (T : ℝ) :=
        (pow_le_pow_left₀ hu_nn hu.2 2).trans_eq (Real.sq_sqrt T.coe_nonneg)
      have hexp_lb : (1 / 2 : ℝ) ≤ Real.exp (-(u - 0) ^ 2 / (2 * (T : ℝ))) :=
        (by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)] : (1 / 2 : ℝ) ≤
          Real.exp (-1 / 2 : ℝ)).trans (Real.exp_le_exp.mpr (by
            rw [sub_zero, div_le_div_iff₀ (by norm_num) (by positivity)]; linarith))
      rw [gaussianPDFReal_def]
      refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) hsin_lb 2) (sq_nonneg _)
        (gaussianPDFReal_nonneg _ _ _)
      rw [mul_comm (1 / 2 : ℝ)]
      exact mul_le_mul_of_nonneg_left hexp_lb (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hlen : (volume (Icc a b_int)).toReal = √(T : ℝ) / 2 := by
      rw [Real.volume_Icc, ENNReal.toReal_ofReal
        (sub_nonneg.mpr (half_le_self (Real.sqrt_nonneg _)))]; ring
    have h_const_lb : (√(T : ℝ) / 2) *
        ((1 / 2 : ℝ) * (√(2 * Real.pi * (T : ℝ)))⁻¹ * ((20 / Real.pi) * √(T : ℝ)) ^ 2) ≤
        ∫ u in Icc a b_int, gaussianPDFReal 0 T u * (Real.sin (20 * u)) ^ 2 := by
      simpa only [Measure.real, hlen, smul_eq_mul] using setIntegral_ge_of_const_le
        measurableSet_Icc isCompact_Icc.measure_lt_top.ne h_pt_lower h_int_full.integrableOn
    have halg : (√(T : ℝ) / 2) * ((1 / 2 : ℝ) * (√(2 * Real.pi * (T : ℝ)))⁻¹ *
        ((20 / Real.pi) * √(T : ℝ)) ^ 2) = (100 / (Real.pi ^ 2 * √(2 * Real.pi))) * (T : ℝ) := by
      rw [Real.sqrt_mul (by positivity) _, mul_inv]
      field_simp [(Real.sqrt_pos.mpr hT_pos).ne', Real.pi_pos.ne']
      rw [Real.sq_sqrt T.coe_nonneg]; ring
    have hcoeff_gt : (2.01 : ℝ) < 100 / (Real.pi ^ 2 * √(2 * Real.pi)) := by
      have := pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le two_ne_zero
      have := (Real.sqrt_lt' (by norm_num)).mpr
        (by linarith [Real.pi_lt_d2] : 2 * Real.pi < 2.52 ^ 2)
      rw [lt_div_iff₀ (by positivity)]; nlinarith [Real.pi_pos, Real.sqrt_nonneg (2 * Real.pi)]
    exact (mul_lt_mul_of_pos_right hcoeff_gt (hT_pos : (0 : ℝ) < T)).trans_le
      (halg ▸ h_const_lb.trans (setIntegral_le_integral h_int_full (.of_forall fun u ↦
        mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _))))
  rw [hrhs_rew]; simpa only [NNReal.coe_zero] using hlhs_lt.trans hrhs_gt

/-- Counterexample in `d = 2` documenting both the missing square on `|b⋆|` in the growth
assumption and its necessity for Mao's bound: constant `b(x) = (-4, 0)` and `σ(x) = I₂` with
standard Gaussian density `u₀` and `h(x) = sin x₀` satisfy `Assumption1`,
`max{|a|², |b⋆|} ≤ 4(1 + |x|²)`, and `∑ σ_{ik}² ≤ 4(1 + |x|²)`, whereas `‖b⋆(0)‖² = 16 > 4`
violates `IsAdjointGrowthConst`. -/
theorem exists_adjoint_growth_bound_mismatch :
    ∃ (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (u₀ h : EuclideanSpace ℝ (Fin 2) → ℝ) (M : ℝ),
      Assumption1 2 b σ u₀ h ∧ 0 < M ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        max (∑ i : Fin 2, ∑ j : Fin 2, diffusionMatrix σ x i j ^ 2)
          ‖adjointDrift b σ x‖ ≤ M * (1 + ‖x‖ ^ 2)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        (∑ i : Fin 2, ∑ k : Fin 2, σ x i k ^ 2) ≤ M * (1 + ‖x‖ ^ 2)) ∧
      (∃ x : EuclideanSpace ℝ (Fin 2), M * (1 + ‖x‖ ^ 2) < ‖adjointDrift b σ x‖ ^ 2) ∧
      ¬ IsAdjointGrowthConst b σ M := by
  let b₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-4, 0]
  let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ b₀
  let σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ (1 : ℝ) • 1
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ Real.sin (z.ofLp ⟨0, by norm_num⟩)
  have hA := (assumption1_const_gaussian (by norm_num : 0 < 2) b₀ zero_lt_one).1
  have ha_const (z) : diffusionMatrix σ z = 1 := by
    ext i j; rw [diffusionMatrix_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [σ]
  have hadj_norm (z) : ‖adjointDrift b σ z‖ = 4 := by
    have hvec : adjointDrift b σ z = WithLp.toLp 2 ![4, 0] := by
      ext i; rw [adjointDrift_apply, Finset.sum_eq_zero fun j _ ↦ by
        rw [show (fun y ↦ diffusionMatrix σ y i j) = fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
          from funext fun y ↦ by rw [ha_const y], coordPartial_const], zero_sub]
      fin_cases i <;> simp [b, b₀]
    rw [hvec, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]; simp
  refine ⟨b, σ, stdGaussianDensity 2, h, 4, hA, by norm_num, fun z ↦ ?_, fun z ↦ ?_,
    ⟨0, by simp [hadj_norm]; norm_num⟩, fun hM ↦ ?_⟩
  · have ha_sum : (∑ i : Fin 2, ∑ j : Fin 2, diffusionMatrix σ z i j ^ 2) = 2 := by
      rw [ha_const z]; simp [Matrix.one_apply]
    rw [ha_sum, hadj_norm z, max_le_iff]; constructor <;> nlinarith [sq_nonneg ‖z‖]
  · simp [σ, Matrix.one_apply]; nlinarith [sq_nonneg ‖z‖]
  · rw [isAdjointGrowthConst_iff] at hM
    have hbad := (hM.2 0).2.2.1; simp [hadj_norm] at hbad; norm_num at hbad

end Counterexamples

end Papers.arxiv_2105_12416
