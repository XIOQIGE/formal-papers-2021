module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Yating Wang, Zecheng Zhang,
   "Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian
   physics-informed neural network", arXiv:2107.06330v1, https://arxiv.org/abs/2107.06330v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06330.Defs
public import Papers.arxiv_2107_06330.ReLDSpace
public import Papers.arxiv_2107_06330.ContinuousSwitching
public import Papers.arxiv_2107_06330.ContinuousIBP
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.Process.TimeMeasure

/-!
# Coordinate Step Formulas and Moments for `ibpPrim` (Subsection 4.1)

Formalizes the Wiener-space primitive `ibpPrimW`, increment decompositions, centered $L^2$ moments
for `ibpPrim` increments, and pathwise coordinate OU step identities on the first two Poisson
interarrival intervals (`contSwitchingBeta_coord_firstInterval_ae`,
`contSwitchingBeta_coord_secondInterval_ae`) for Subsection 4.1 of Lin–Wang–Zhang
(`arXiv:2107.06330`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2107.06330».ibpPrimW`, `Papers.«arxiv-2107.06330».ibpPrimW_def`,
  `Papers.«arxiv-2107.06330».ibpPrimW_zero`, `Papers.«arxiv-2107.06330».ibpPrim_eq_ibpPrimW`:
  pathwise IBP primitive on `MultiWienerSpace (Fin 2 × Fin d)`.
* `Papers.«arxiv-2107.06330».ibpPrimW_sub_eq_increment_integral`,
  `Papers.«arxiv-2107.06330».ibpPrim_sub_eq_increment_integral`,
  `Papers.«arxiv-2107.06330».integral_ibpPrim_sub`,
  `Papers.«arxiv-2107.06330».memLp_ibpPrim_sub`,
  `Papers.«arxiv-2107.06330».integral_sq_exp_neg_ibpPrim_sub`: increment decomposition,
  zero mean, $L^2$ membership, and exact discounted second moment.
* `Papers.«arxiv-2107.06330».ouPathSeq_zero_step_coord`,
  `Papers.«arxiv-2107.06330».ouPathSeq_one_step_coord`,
  `Papers.«arxiv-2107.06330».contSwitchingBeta_coord_firstInterval_ae`,
  `Papers.«arxiv-2107.06330».contSwitchingBeta_coord_secondInterval_ae`: exact coordinate OU
  recursions on the first two switching regimes.

## Source correspondence

* `main26.tex`:
  Subsection 4.1 (`\label{strong_form}`, lines 337–354).
-/

namespace Papers.arxiv_2107_06330

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Wiener-Space IBP Primitive and Moments -/

section IbpMoments

/-- Pathwise integration-by-parts primitive $\int_0^t e^s \, dW^{(j)}_s$ defined directly on
`MultiWienerSpace (Fin 2 × Fin d)`. -/
def ibpPrimW {d : ℕ} (j : Fin 2 × Fin d) (t : ℝ≥0)
    (ω₁ : MultiWienerSpace (Fin 2 × Fin d)) : ℝ :=
  Real.exp (t : ℝ) * multiWienerCoord j t ω₁ -
    ∫ s in Set.Ioc 0 t, Real.exp (s : ℝ) * multiWienerCoord j s ω₁ ∂nnvolume

/-- Definitional unfolding of `ibpPrimW`. -/
theorem ibpPrimW_def {d : ℕ} (j : Fin 2 × Fin d) (t : ℝ≥0)
    (ω₁ : MultiWienerSpace (Fin 2 × Fin d)) :
    ibpPrimW j t ω₁ =
      Real.exp (t : ℝ) * multiWienerCoord j t ω₁ -
        ∫ s in Set.Ioc 0 t, Real.exp (s : ℝ) * multiWienerCoord j s ω₁ ∂nnvolume := by rfl

/-- At `t = 0`, `ibpPrimW j 0 ω₁ = 0`. -/
@[simp]
theorem ibpPrimW_zero {d : ℕ} (j : Fin 2 × Fin d) (ω₁ : MultiWienerSpace (Fin 2 × Fin d)) :
    ibpPrimW j 0 ω₁ = 0 := by simp [ibpPrimW_def]

/-- Agreement of `ibpPrim` on `ReLDSpace d` with `ibpPrimW` on the first coordinate `ω.1`. -/
theorem ibpPrim_eq_ibpPrimW {d : ℕ} (j : Fin 2 × Fin d) (t : ℝ≥0) (ω : ReLDSpace d) :
    ibpPrim j t ω = ibpPrimW j t ω.1 := by
  rw [ibpPrim_def, ibpPrimW_def]; simp only [reLDBrownian_apply]

/-- Pathwise increment decomposition of `ibpPrimW j` on `[s, t]`. -/
theorem ibpPrimW_sub_eq_increment_integral {d : ℕ} (j : Fin 2 × Fin d)
    {s t : ℝ≥0} (hst : s ≤ t) (ω₁ : MultiWienerSpace (Fin 2 × Fin d)) :
    ibpPrimW j t ω₁ - ibpPrimW j s ω₁ =
      Real.exp (t : ℝ) * (multiWienerCoord j t ω₁ - multiWienerCoord j s ω₁) -
        ∫ u in Set.Ioc s t,
          Real.exp (u : ℝ) * (multiWienerCoord j u ω₁ - multiWienerCoord j s ω₁) ∂nnvolume := by
  let f : ℝ≥0 → ℝ := fun u ↦ Real.exp (u : ℝ) * multiWienerCoord j u ω₁
  have hf_cont : Continuous f :=
    (Real.continuous_exp.comp NNReal.continuous_coe).mul (continuous_multiWienerCoord j ω₁)
  have hf_int (a b : ℝ≥0) : IntegrableOn f (Set.Ioc a b) nnvolume :=
    (hf_cont.continuousOn.integrableOn_Icc (μ := nnvolume)).mono_set Set.Ioc_subset_Icc_self
  have hexp_int : IntegrableOn (fun u : ℝ≥0 ↦ Real.exp (u : ℝ)) (Set.Ioc s t) nnvolume :=
    ((Real.continuous_exp.comp NNReal.continuous_coe).continuousOn.integrableOn_Icc
      (μ := nnvolume)).mono_set Set.Ioc_subset_Icc_self
  have hsplit : (∫ u in Set.Ioc 0 t, f u ∂nnvolume) =
      (∫ u in Set.Ioc 0 s, f u ∂nnvolume) + (∫ u in Set.Ioc s t, f u ∂nnvolume) := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hf_int 0 s) (hf_int s t), Set.Ioc_union_Ioc_eq_Ioc zero_le hst]
  have hdiff : (∫ u in Set.Ioc s t,
        Real.exp (u : ℝ) * (multiWienerCoord j u ω₁ - multiWienerCoord j s ω₁) ∂nnvolume) =
      (∫ u in Set.Ioc s t, f u ∂nnvolume) -
        multiWienerCoord j s ω₁ * (Real.exp (t : ℝ) - Real.exp (s : ℝ)) := by
    rw [show (fun u : ℝ≥0 ↦
          Real.exp (u : ℝ) * (multiWienerCoord j u ω₁ - multiWienerCoord j s ω₁)) =
        fun u ↦ f u - multiWienerCoord j s ω₁ * Real.exp (u : ℝ) by ext u; simp only [f]; ring,
      integral_sub (hf_int s t) (hexp_int.const_mul _),
      integral_const_mul, exp_integral_Ioc_nnvolume hst]
  simp only [ibpPrimW_def]
  change Real.exp (t : ℝ) * multiWienerCoord j t ω₁ - (∫ u in Set.Ioc 0 t, f u ∂nnvolume) -
      (Real.exp (s : ℝ) * multiWienerCoord j s ω₁ - (∫ u in Set.Ioc 0 s, f u ∂nnvolume)) = _
  rw [hsplit, hdiff]; ring

/-- Pathwise increment decomposition of `ibpPrim j` on `[s, t]`:
$\int_s^t e^u \, dW^{(j)}_u = e^t (W^{(j)}_t - W^{(j)}_s) - \int_s^t e^u (W^{(j)}_u -
W^{(j)}_s)\,du$. -/
theorem ibpPrim_sub_eq_increment_integral {d : ℕ} (j : Fin 2 × Fin d)
    {s t : ℝ≥0} (hst : s ≤ t) (ω : ReLDSpace d) :
    ibpPrim j t ω - ibpPrim j s ω =
      Real.exp (t : ℝ) * (reLDBrownian d j t ω - reLDBrownian d j s ω) -
        ∫ u in Set.Ioc s t,
          Real.exp (u : ℝ) * (reLDBrownian d j u ω - reLDBrownian d j s ω) ∂nnvolume := by
  simpa only [ibpPrim_eq_ibpPrimW, reLDBrownian_apply] using
    ibpPrimW_sub_eq_increment_integral j hst ω.1

private lemma ae_ibpPrim_sub_eq_itoIntegral_sub {d : ℕ} (j : Fin 2 × Fin d) {s t : ℝ≥0}
    (hst : s ≤ t) :
    (fun ω ↦ ibpPrim j t ω - ibpPrim j s ω) =ᵐ[reLDMeasure d]
      fun ω ↦
        ((isFilteredIndepPreBrownian_reLD d 1).coord_isFilteredPreBrownianReal j).itoIntegral
          (fun u _ ↦ if u ≤ t then Real.exp (u : ℝ) else 0) t ω -
        ((isFilteredIndepPreBrownian_reLD d 1).coord_isFilteredPreBrownianReal j).itoIntegral
          (fun u _ ↦ if u ≤ t then Real.exp (u : ℝ) else 0) s ω := by
  filter_upwards [ae_ibpPrim_eq_itoIntegral 1 j t] with ω hω
  rw [hω t le_rfl, hω s hst]

/-- Every increment `ibpPrim j t - ibpPrim j s` has mean zero under `reLDMeasure d`. -/
theorem integral_ibpPrim_sub {d : ℕ} (j : Fin 2 × Fin d) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (ibpPrim j t ω - ibpPrim j s ω) ∂reLDMeasure d = 0 := by
  let hW := (isFilteredIndepPreBrownian_reLD d 1).coord_isFilteredPreBrownianReal j
  let H : ℝ≥0 → ReLDSpace d → ℝ := fun u _ ↦ if u ≤ t then Real.exp (u : ℝ) else 0
  have hc : ∀ᵐ ω ∂reLDMeasure d, Continuous (fun u ↦ reLDBrownian d j u ω) :=
    .of_forall (continuous_reLDBrownian d j)
  have hH : BrownianIntegrable (reLDFiltration d 1) (reLDMeasure d) H :=
    brownianIntegrable_exp_ite_le (reLDFiltration d 1) (reLDMeasure d) t
  rw [integral_congr_ae (ae_ibpPrim_sub_eq_itoIntegral_sub j hst),
    integral_sub ((hW.memLp_itoIntegral hc hH t).integrable one_le_two)
      ((hW.memLp_itoIntegral hc hH s).integrable one_le_two),
    hW.integral_itoIntegral_eq_zero hc hH t, hW.integral_itoIntegral_eq_zero hc hH s, sub_zero]

/-- Every increment `ibpPrim j t - ibpPrim j s` belongs to `L²(reLDMeasure d)`. -/
theorem memLp_ibpPrim_sub {d : ℕ} (j : Fin 2 × Fin d) {s t : ℝ≥0} (hst : s ≤ t) :
    MemLp (fun ω ↦ ibpPrim j t ω - ibpPrim j s ω) 2 (reLDMeasure d) := by
  let hW := (isFilteredIndepPreBrownian_reLD d 1).coord_isFilteredPreBrownianReal j
  let H : ℝ≥0 → ReLDSpace d → ℝ := fun u _ ↦ if u ≤ t then Real.exp (u : ℝ) else 0
  have hc : ∀ᵐ ω ∂reLDMeasure d, Continuous (fun u ↦ reLDBrownian d j u ω) :=
    .of_forall (continuous_reLDBrownian d j)
  have hH : BrownianIntegrable (reLDFiltration d 1) (reLDMeasure d) H :=
    brownianIntegrable_exp_ite_le (reLDFiltration d 1) (reLDMeasure d) t
  exact ((hW.memLp_itoIntegral hc hH t).sub (hW.memLp_itoIntegral hc hH s)).ae_eq
    (ae_ibpPrim_sub_eq_itoIntegral_sub j hst).symm

/-- Exact second moment of the discounted Itô increment:
$\mathbb{E}[(e^{-t}(\mathrm{ibpPrim}_t - \mathrm{ibpPrim}_s))^2] = \frac{1 - e^{-2(t - s)}}{2}$. -/
theorem integral_sq_exp_neg_ibpPrim_sub {d : ℕ} (j : Fin 2 × Fin d) {s t : ℝ≥0}
    (hst : s ≤ t) :
    ∫ ω, (Real.exp (-(t : ℝ)) * (ibpPrim j t ω - ibpPrim j s ω)) ^ 2 ∂reLDMeasure d =
      (1 - Real.exp (-2 * ((t : ℝ) - (s : ℝ)))) / 2 := by
  let P := reLDMeasure d
  let H : ℝ≥0 → ReLDSpace d → ℝ := fun u _ ↦ if u ≤ t then Real.exp (u : ℝ) else 0
  have hc : ∀ᵐ ω ∂P, Continuous (fun u ↦ reLDBrownian d j u ω) :=
    .of_forall (continuous_reLDBrownian d j)
  have hH : BrownianIntegrable (reLDFiltration d 1) P H :=
    brownianIntegrable_exp_ite_le (reLDFiltration d 1) P t
  have hae : (fun ω ↦ (ibpPrim j t ω - ibpPrim j s ω) ^ 2) =ᵐ[P]
      fun ω ↦
        (((isFilteredIndepPreBrownian_reLD d 1).coord_isFilteredPreBrownianReal j).itoIntegral
          H t ω -
        ((isFilteredIndepPreBrownian_reLD d 1).coord_isFilteredPreBrownianReal j).itoIntegral
          H s ω) ^ 2 :=
    (ae_ibpPrim_sub_eq_itoIntegral_sub j hst).mono fun _ h ↦ by dsimp only; exact congrArg (· ^ 2) h
  have htime_sq (u : ℝ≥0) (hut : u ≤ t) :
      ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure u).prod P) = (Real.exp (2 * (u : ℝ)) - 1) / 2 := by
    have hnull : ((timeMeasure u).prod P) ((Set.Ioc 0 u)ᶜ ×ˢ (Set.univ : Set (ReLDSpace d))) =
        0 := by
      rw [Measure.prod_prod, timeMeasure_def, Measure.restrict_apply measurableSet_Ioc.compl,
        Set.compl_inter_self, measure_empty, zero_mul]
    have hcongr : (fun p : ℝ≥0 × ReLDSpace d ↦ (H p.1 p.2) ^ 2) =ᵐ[(timeMeasure u).prod P]
        fun p ↦ Real.exp (2 * (p.1 : ℝ)) := by
      filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨v, ω⟩ hp
      have hv : v ∈ Set.Ioc 0 u := by simpa using hp
      dsimp only [H]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hv.2.trans hut) h, sq, ← Real.exp_add, two_mul]
    have hint : Integrable (fun p : ℝ≥0 × ReLDSpace d ↦ Real.exp (2 * (p.1 : ℝ)))
        ((timeMeasure u).prod P) :=
      Integrable.of_bound
        (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).measurable.comp
          measurable_fst).aestronglyMeasurable)
        (Real.exp (2 * (u : ℝ)))
        (Filter.eventually_of_mem (compl_mem_ae_iff.mpr hnull) fun ⟨v, _⟩ hp ↦ by
          have hv : v ∈ Set.Ioc 0 u := by simpa using hp
          dsimp only
          rw [Real.norm_eq_abs, Real.abs_exp]
          exact Real.exp_le_exp.mpr (by nlinarith [NNReal.coe_le_coe.mpr hv.2]))
    rw [integral_congr_ae hcongr,
      integral_prod (fun p : ℝ≥0 × ReLDSpace d ↦ Real.exp (2 * (p.1 : ℝ))) hint]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hmap : (timeMeasure u).map ((↑) : ℝ≥0 → ℝ) =
        volume.restrict (Set.Ioc (0 : ℝ) (u : ℝ)) := by
      simpa only [NNReal.coe_zero] using (by
        rw [timeMeasure_def, ← nnvolume_def, nnvolume_restrict_Ioc_map_coe] :
        (timeMeasure u).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Set.Ioc ((0 : ℝ≥0) : ℝ) (u : ℝ)))
    rw [(NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
        (g := fun y : ℝ ↦ Real.exp (2 * y))).symm, hmap,
      ← intervalIntegral.integral_of_le u.coe_nonneg]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (u : ℝ),
        HasDerivAt (fun y : ℝ ↦ Real.exp (2 * y) / 2) (Real.exp (2 * x)) x := fun x _ ↦ by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).exp.div_const 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]; ring
  have hsq : ∫ ω, (ibpPrim j t ω - ibpPrim j s ω) ^ 2 ∂P =
      (Real.exp (2 * (t : ℝ)) - Real.exp (2 * (s : ℝ))) / 2 := by
    let hWj := (isFilteredIndepPreBrownian_reLD d 1).coord_isFilteredPreBrownianReal j
    rw [integral_congr_ae hae, hWj.integral_sq_itoIntegral_sub hc hH hst,
      htime_sq t le_rfl, htime_sq s hst]
    ring
  rw [show (fun ω ↦ (Real.exp (-(t : ℝ)) * (ibpPrim j t ω - ibpPrim j s ω)) ^ 2) =
      fun ω ↦ Real.exp (-2 * (t : ℝ)) * (ibpPrim j t ω - ibpPrim j s ω) ^ 2 by
    ext ω; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf]
  rw [integral_const_mul, hsq, mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add,
    show -2 * (t : ℝ) + 2 * (t : ℝ) = 0 by ring, Real.exp_zero,
    show -2 * (t : ℝ) + 2 * (s : ℝ) = -2 * ((t : ℝ) - (s : ℝ)) by ring]

end IbpMoments

/-! ### 2. Coordinate Step Identities on the First Two Regimes -/

section CoordinateSteps

private lemma twoChainDiffCol_sum_coord {d : ℕ} (τ₁ τ₂ : ℝ) (z : Fin 2)
    (i : Fin 2 × Fin d) (a : Fin 2 × Fin d → ℝ) :
    (∑ j : Fin 2 × Fin d, a j • twoChainDiffCol d τ₁ τ₂ z j).ofLp i =
      a i * (twoChainDiffCol d τ₁ τ₂ z i).ofLp i := by
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun j _ hij ↦ by simp [twoChainDiffCol_apply, hij.symm])
    fun hi ↦ absurd (Finset.mem_univ i) hi]

/-- Coordinate step identity for `ouPathSeq ... 0` at arbitrary times `s, t : ℝ≥0`. -/
theorem ouPathSeq_zero_step_coord {d : ℕ} (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (s t : ℝ≥0) (i : Fin 2 × Fin d)
    (ω : ReLDSpace d) :
    (ouPathSeq τ₁ τ₂ r β₀ 0 t ω).ofLp i =
      Real.exp (-((t : ℝ) - (s : ℝ))) * (ouPathSeq τ₁ τ₂ r β₀ 0 s ω).ofLp i +
        (twoChainDiffCol d τ₁ τ₂ 0 i).ofLp i *
          (Real.exp (-(t : ℝ)) * (ibpPrim i t ω - ibpPrim i s ω)) := by
  have heval (u : ℝ≥0) : (ouPathSeq τ₁ τ₂ r β₀ 0 u ω).ofLp i =
      Real.exp (-(u : ℝ)) * (β₀.ofLp i +
        ibpPrim i u ω * (twoChainDiffCol d τ₁ τ₂ 0 i).ofLp i) := by
    simp only [ouPathSeq_def, ouPathFromState_def, zero_add, Finset.range_one,
      Finset.sum_singleton, lt_self_iff_false, ↓reduceIte, reLDArrival_zero, min_zero,
      ibpPrim_zero, sub_zero, switchJumpState_zero, WithLp.ofLp_smul, WithLp.ofLp_add,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, twoChainDiffCol_sum_coord]
  rw [heval t, heval s]
  have hexp : Real.exp (-((t : ℝ) - (s : ℝ))) * Real.exp (-(s : ℝ)) = Real.exp (-(t : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← mul_assoc (Real.exp (-((t : ℝ) - (s : ℝ)))), hexp]; ring

/-- Coordinate step identity for `ouPathSeq ... 1` when `reLDArrival r 1 ω ≤ s ≤ t`. -/
theorem ouPathSeq_one_step_coord {d : ℕ} (τ₁ τ₂ r : ℝ)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) {s t : ℝ≥0} {ω : ReLDSpace d}
    (hs : reLDArrival r 1 ω ≤ s) (hst : s ≤ t) (i : Fin 2 × Fin d) :
    (ouPathSeq τ₁ τ₂ r β₀ 1 t ω).ofLp i =
      Real.exp (-((t : ℝ) - (s : ℝ))) * (ouPathSeq τ₁ τ₂ r β₀ 1 s ω).ofLp i +
        (twoChainDiffCol d τ₁ τ₂ (switchJumpState τ₁ τ₂ r β₀ 1 ω) i).ofLp i *
          (Real.exp (-(t : ℝ)) * (ibpPrim i t ω - ibpPrim i s ω)) := by
  let S₁ := reLDArrival r 1 ω
  let c₀ := (twoChainDiffCol d τ₁ τ₂ 0 i).ofLp i
  let c₁ := (twoChainDiffCol d τ₁ τ₂ (switchJumpState τ₁ τ₂ r β₀ 1 ω) i).ofLp i
  have heval {u : ℝ≥0} (hu : S₁ ≤ u) : (ouPathSeq τ₁ τ₂ r β₀ 1 u ω).ofLp i =
      Real.exp (-(u : ℝ)) * (β₀.ofLp i + ibpPrim i S₁ ω * c₀ +
        (ibpPrim i u ω - ibpPrim i S₁ ω) * c₁) := by
    simp only [ouPathSeq_def, ouPathFromState_def, Finset.sum_range_succ, Finset.range_one,
      Finset.sum_singleton, Nat.zero_lt_one, lt_self_iff_false, ↓reduceIte,
      reLDArrival_zero, min_zero, ibpPrim_zero, sub_zero, switchJumpState_zero,
      WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      twoChainDiffCol_sum_coord]
    simp only [S₁, c₀, c₁, min_eq_right hu]
    ring
  rw [heval (hs.trans hst), heval hs]
  have hexp : Real.exp (-((t : ℝ) - (s : ℝ))) * Real.exp (-(s : ℝ)) = Real.exp (-(t : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← mul_assoc (Real.exp (-((t : ℝ) - (s : ℝ)))), hexp]; ring

/-- Almost surely on `[0, min T (reLDArrival r 1 ω)]`, `contSwitchingBeta` satisfies the exact
regime-0 coordinate OU recursion. -/
theorem contSwitchingBeta_coord_firstInterval_ae {d : ℕ} (τ₁ τ₂ : ℝ) {r : ℝ} (hr : 0 < r)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (T : ℝ≥0) :
    ∀ᵐ ω ∂reLDMeasure d, ∀ ⦃s t : ℝ≥0⦄, s ≤ t → t ≤ min T (reLDArrival r 1 ω) →
      ∀ i : Fin 2 × Fin d,
        (contSwitchingBeta τ₁ τ₂ r β₀ t ω).ofLp i =
          Real.exp (-((t : ℝ) - (s : ℝ))) * (contSwitchingBeta τ₁ τ₂ r β₀ s ω).ofLp i +
            (twoChainDiffCol d τ₁ τ₂ 0 i).ofLp i *
              (Real.exp (-(t : ℝ)) * (ibpPrim i t ω - ibpPrim i s ω)) := by
  filter_upwards [contSwitchingBeta_eq_ouPathSeq_ae τ₁ τ₂ hr β₀ 0 T] with ω hω s t hst ht i
  rw [hω t ht, hω s (hst.trans ht)]
  exact ouPathSeq_zero_step_coord τ₁ τ₂ r β₀ s t i ω

/-- Almost surely on `[reLDArrival r 1 ω, min T (reLDArrival r 2 ω)]`, `contSwitchingBeta`
satisfies the exact regime-1 coordinate OU recursion. -/
theorem contSwitchingBeta_coord_secondInterval_ae {d : ℕ} (τ₁ τ₂ : ℝ) {r : ℝ} (hr : 0 < r)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (T : ℝ≥0) :
    ∀ᵐ ω ∂reLDMeasure d, ∀ ⦃s t : ℝ≥0⦄,
      reLDArrival r 1 ω ≤ s → s ≤ t → t ≤ min T (reLDArrival r 2 ω) →
      ∀ i : Fin 2 × Fin d,
        (contSwitchingBeta τ₁ τ₂ r β₀ t ω).ofLp i =
          Real.exp (-((t : ℝ) - (s : ℝ))) * (contSwitchingBeta τ₁ τ₂ r β₀ s ω).ofLp i +
            (twoChainDiffCol d τ₁ τ₂ (switchJumpState τ₁ τ₂ r β₀ 1 ω) i).ofLp i *
              (Real.exp (-(t : ℝ)) * (ibpPrim i t ω - ibpPrim i s ω)) := by
  filter_upwards [contSwitchingBeta_eq_ouPathSeq_ae τ₁ τ₂ hr β₀ 1 T] with ω hω s t hs hst ht i
  rw [hω t ht, hω s (hst.trans ht)]
  exact ouPathSeq_one_step_coord τ₁ τ₂ r β₀ hs hst i

end CoordinateSteps

end

end

end Papers.arxiv_2107_06330
