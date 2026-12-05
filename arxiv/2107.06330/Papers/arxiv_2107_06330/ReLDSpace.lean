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
public import PaperLib.Probability.BrownianMotion.BesselProcess
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.LinearQuadraticGaussian.Picard
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Renewal.Exponential.Basic

import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# Enlarged Brownian–Poisson–Mark Space and Harmonic Energy (Subsection 4.1)

Constructive coupled probability space `ReLDSpace d`, causal filtrations `reLDFiltration` and
`reLDGridFiltration`, independence/distributional properties, and the canonical quadratic benchmark
energy `harmonicEnergy` for Subsection 4.1 of Lin–Wang–Zhang (`arXiv:2107.06330`).

## Main declarations

* **Enlarged space & laws**: `ClockMarkSpace`, `clockMarkMeasure`, `ReLDSpace`, `reLDMeasure`,
  `reLDBrownian`, `reLDExp`, `reLDArrival`, `reLDMark`, `reLDResMark`, `clockFiltration`,
  `reLDFiltration`, `resMarkFiltration`, `reLDGridFiltration`,
  `isFilteredIndepPreBrownian_reLD`, `isFilteredIndepPreBrownian_reLDGrid`, `iIndepFun_reLDExp`,
  `hasLaw_reLDExp`, `iIndepFun_reLDMark`, `hasLaw_reLDMark`, `iIndepFun_reLDResMark`,
  `hasLaw_reLDResMark`, `indepFun_fst_snd_reLD`, `ae_pos_reLDExp_and_tendsto_arrival`.
* **Quadratic energy & two-chain drift**: `harmonicEnergy`, `gradient_harmonicEnergy`,
  `isAlphaSmooth_harmonicEnergy`, `isDissipativeEnergy_harmonicEnergy`, `twoChainSplit₀`,
  `twoChainSplit₀_def`, `twoChainSplit₁`, `twoChainSplit₁_def`, `twoChainCombine`,
  `twoChainDrift`, `twoChainDrift_harmonicEnergy`.

## Source correspondence

* `main26.tex`:
  Subsection 4.1 (`\label{strong_form}`, `\label{full_discretization}`,
  `\label{semi_discretization}`, `\label{assumption1}`, `\label{assumption2}`, lines 337–381).
-/

namespace Papers.arxiv_2107_06330

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Enlarged Filtered Brownian–Poisson–Mark Space -/

section EnlargedSpace

/-- Product sample space `(ℕ → ℝ≥0) × (ℕ → ℝ) × (ℕ → ℝ)` carrying unit-rate exponential
interarrivals, Poisson thinning marks, and discrete grid residual uniform variables. -/
abbrev ClockMarkSpace : Type := (ℕ → ℝ≥0) × (ℕ → ℝ) × (ℕ → ℝ)

/-- Canonical product measure on `ClockMarkSpace`: i.i.d. `Exp(1)` interarrivals independent of two
independent sequences of i.i.d. `Uniform(0, 1)` marks. -/
def clockMarkMeasure : Measure ClockMarkSpace :=
  let _ : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    isProbabilityMeasure_nnrealExpMeasure one_pos
  (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1).prod
    ((Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1).prod
      (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1))

/-- Definitional unfolding of `clockMarkMeasure`. -/
theorem clockMarkMeasure_def :
    clockMarkMeasure =
      let _ : IsProbabilityMeasure (nnrealExpMeasure 1) :=
        isProbabilityMeasure_nnrealExpMeasure one_pos
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1).prod
        ((Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1).prod
          (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1)) := by rfl

/-- `clockMarkMeasure` is a probability measure. -/
instance isProbabilityMeasure_clockMarkMeasure : IsProbabilityMeasure clockMarkMeasure := by
  rw [clockMarkMeasure_def]
  let _ : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    isProbabilityMeasure_nnrealExpMeasure one_pos
  infer_instance

/-- Joint sample space `MultiWienerSpace (Fin 2 × Fin d) × ClockMarkSpace` supporting the
coupled continuous and semi-discrete replica-exchange switching diffusions. -/
abbrev ReLDSpace (d : ℕ) : Type := MultiWienerSpace (Fin 2 × Fin d) × ClockMarkSpace

/-- Canonical product probability measure on `ReLDSpace d`. -/
def reLDMeasure (d : ℕ) : Measure (ReLDSpace d) :=
  (multiWienerMeasure (Fin 2 × Fin d)).prod clockMarkMeasure

/-- Definitional unfolding of `reLDMeasure`. -/
theorem reLDMeasure_def (d : ℕ) :
    reLDMeasure d = (multiWienerMeasure (Fin 2 × Fin d)).prod clockMarkMeasure := by rfl

/-- `reLDMeasure d` is a probability measure. -/
instance isProbabilityMeasure_reLDMeasure (d : ℕ) : IsProbabilityMeasure (reLDMeasure d) := by
  rw [reLDMeasure_def]; infer_instance

/-- Coordinate Brownian motion on `ReLDSpace d` indexed by `j : Fin 2 × Fin d`. -/
def reLDBrownian (d : ℕ) (j : Fin 2 × Fin d) (t : ℝ≥0) (ω : ReLDSpace d) : ℝ :=
  multiWienerCoord j t ω.1

/-- Definitional unfolding of `reLDBrownian`. -/
theorem reLDBrownian_def (d : ℕ) (j : Fin 2 × Fin d) (t : ℝ≥0) :
    reLDBrownian d j t = fun ω ↦ multiWienerCoord j t ω.1 := by rfl

/-- Pointwise evaluation of `reLDBrownian`. -/
@[simp]
theorem reLDBrownian_apply (d : ℕ) (j : Fin 2 × Fin d) (t : ℝ≥0) (ω : ReLDSpace d) :
    reLDBrownian d j t ω = multiWienerCoord j t ω.1 := by rfl

/-- Every path of `reLDBrownian` starts at `0`. -/
theorem reLDBrownian_zero (d : ℕ) (j : Fin 2 × Fin d) (ω : ReLDSpace d) :
    reLDBrownian d j 0 ω = 0 :=
  multiWienerCoord_zero j ω.1

/-- Every path of `reLDBrownian` is continuous everywhere on `ℝ≥0`. -/
theorem continuous_reLDBrownian (d : ℕ) (j : Fin 2 × Fin d) (ω : ReLDSpace d) :
    Continuous (fun t ↦ reLDBrownian d j t ω) :=
  continuous_multiWienerCoord j ω.1

/-- `k`-th unit-rate exponential interarrival increment on `ReLDSpace d`. -/
def reLDExp {d : ℕ} (k : ℕ) (ω : ReLDSpace d) : ℝ≥0 := ω.2.1 k

/-- Definitional unfolding of `reLDExp`. -/
theorem reLDExp_def {d : ℕ} (k : ℕ) : reLDExp (d := d) k = fun ω ↦ ω.2.1 k := by rfl

/-- Pointwise evaluation of `reLDExp`. -/
@[simp]
theorem reLDExp_apply {d : ℕ} (k : ℕ) (ω : ReLDSpace d) : reLDExp k ω = ω.2.1 k := by rfl

/-- `m`-th Poisson clock arrival time at rate `r` (`0` at `m = 0`, `arrival ω.2.1 m / r` for
`0 < r`). -/
def reLDArrival {d : ℕ} (r : ℝ) (m : ℕ) (ω : ReLDSpace d) : ℝ≥0 :=
  if 0 < r then arrival (fun k (x : ReLDSpace d) ↦ x.2.1 k) m ω / r.toNNReal else 0

/-- Definitional unfolding of `reLDArrival`. -/
theorem reLDArrival_def {d : ℕ} (r : ℝ) (m : ℕ) (ω : ReLDSpace d) :
    reLDArrival r m ω =
      if 0 < r then arrival (fun k (x : ReLDSpace d) ↦ x.2.1 k) m ω / r.toNNReal else 0 := by
  rfl

/-- At `m = 0`, `reLDArrival` is `0`. -/
@[simp]
theorem reLDArrival_zero {d : ℕ} (r : ℝ) (ω : ReLDSpace d) : reLDArrival r 0 ω = 0 := by
  simp [reLDArrival_def]

/-- Formula for `reLDArrival` when `0 < r`. -/
theorem reLDArrival_of_pos {d : ℕ} {r : ℝ} (hr : 0 < r) (m : ℕ) (ω : ReLDSpace d) :
    reLDArrival r m ω = arrival (fun k (x : ReLDSpace d) ↦ x.2.1 k) m ω / r.toNNReal := by
  rw [reLDArrival_def, ite_eq_left_iff.mpr fun h ↦ absurd hr h]

/-- `reLDArrival` is nondecreasing in the arrival index `m`. -/
theorem monotone_reLDArrival {d : ℕ} (r : ℝ) (ω : ReLDSpace d) :
    Monotone (fun m ↦ reLDArrival r m ω) := by
  intro m n hmn
  by_cases hr : 0 < r
  · simp only [reLDArrival_of_pos hr]
    exact div_le_div_of_nonneg_right (monotone_arrival _ ω hmn) bot_le
  · simp [reLDArrival_def, hr]

/-- `k`-th `Uniform(0, 1)` Poisson thinning mark on `ReLDSpace d`. -/
def reLDMark {d : ℕ} (k : ℕ) (ω : ReLDSpace d) : ℝ := ω.2.2.1 k

/-- Definitional unfolding of `reLDMark`. -/
theorem reLDMark_def {d : ℕ} (k : ℕ) : reLDMark (d := d) k = fun ω ↦ ω.2.2.1 k := by rfl

/-- Pointwise evaluation of `reLDMark`. -/
@[simp]
theorem reLDMark_apply {d : ℕ} (k : ℕ) (ω : ReLDSpace d) : reLDMark k ω = ω.2.2.1 k := by rfl

/-- `k`-th `Uniform(0, 1)` residual step mark on `ReLDSpace d` used for exact `r * S * η`
Bernoulli matching in the discrete scheme. -/
def reLDResMark {d : ℕ} (k : ℕ) (ω : ReLDSpace d) : ℝ := ω.2.2.2 k

/-- Definitional unfolding of `reLDResMark`. -/
theorem reLDResMark_def {d : ℕ} (k : ℕ) : reLDResMark (d := d) k = fun ω ↦ ω.2.2.2 k := by rfl

/-- Pointwise evaluation of `reLDResMark`. -/
@[simp]
theorem reLDResMark_apply {d : ℕ} (k : ℕ) (ω : ReLDSpace d) :
    reLDResMark k ω = ω.2.2.2 k := by rfl

private lemma measurable_clockObs (r : ℝ) (m : ℕ) (s : ℝ≥0) :
    Measurable fun tv : ClockMarkSpace ↦
      (decide ((arrival (fun k (x : ClockMarkSpace) ↦ x.1 k) (m + 1) tv : ℝ) ≤ r * (s : ℝ)),
        if (arrival (fun k (x : ClockMarkSpace) ↦ x.1 k) (m + 1) tv : ℝ) ≤ r * (s : ℝ) then
          tv.2.1 m
        else 0) := by
  have harr : Measurable fun tv : ClockMarkSpace ↦
      (arrival (fun k (x : ClockMarkSpace) ↦ x.1 k) (m + 1) tv : ℝ) :=
    NNReal.continuous_coe.measurable.comp
      (measurable_arrival (fun k ↦ (measurable_pi_apply k).comp measurable_fst) (m + 1))
  have hset : MeasurableSet {tv : ClockMarkSpace |
      (arrival (fun k (x : ClockMarkSpace) ↦ x.1 k) (m + 1) tv : ℝ) ≤ r * (s : ℝ)} :=
    measurableSet_le harr measurable_const
  refine Measurable.prodMk ?_
    (Measurable.ite hset
      ((measurable_pi_apply m).comp (measurable_fst.comp measurable_snd)) measurable_const)
  rw [show (fun tv : ClockMarkSpace ↦
      decide ((arrival (fun k (x : ClockMarkSpace) ↦ x.1 k) (m + 1) tv : ℝ) ≤ r * (s : ℝ))) =
      fun tv ↦ if (arrival (fun k (x : ClockMarkSpace) ↦ x.1 k) (m + 1) tv : ℝ) ≤ r * (s : ℝ)
        then true else false by ext tv; simp]
  exact Measurable.ite hset measurable_const measurable_const

/-- Causal non-peeking clock-and-mark filtration on `ClockMarkSpace` generated up to time `t` by
arrival indicators `{(arrival (m + 1) ≤ r * s)}` and already-realized thinning marks
`1_{arrival (m + 1) ≤ r * s} * mark m` for `s ≤ t`. -/
def clockFiltration (r : ℝ) : Filtration ℝ≥0 (inferInstance : MeasurableSpace ClockMarkSpace) where
  seq t := ⨆ (m : ℕ) (s : Set.Iic t), MeasurableSpace.comap
    (fun tv : ClockMarkSpace ↦
      (decide ((arrival (fun k (x : ClockMarkSpace) ↦ x.1 k) (m + 1) tv : ℝ) ≤ r * (s.1 : ℝ)),
        if (arrival (fun k (x : ClockMarkSpace) ↦ x.1 k) (m + 1) tv : ℝ) ≤ r * (s.1 : ℝ) then
          tv.2.1 m
        else 0))
    inferInstance
  mono' _ _ hst := iSup_mono fun _ ↦ iSup_le fun s ↦ le_iSup_of_le ⟨s.1, s.2.trans hst⟩ le_rfl
  le' _ := iSup_le fun m ↦ iSup_le fun s ↦ (measurable_clockObs r m s.1).comap_le

/-- Definitional characterization of `clockFiltration`. -/
theorem clockFiltration_apply (r : ℝ) (t : ℝ≥0) :
    clockFiltration r t =
      ⨆ (m : ℕ) (s : Set.Iic t), MeasurableSpace.comap
        (fun tv : ClockMarkSpace ↦
          (decide ((arrival (fun k (x : ClockMarkSpace) ↦ x.1 k) (m + 1) tv : ℝ) ≤ r * (s.1 : ℝ)),
            if (arrival (fun k (x : ClockMarkSpace) ↦ x.1 k) (m + 1) tv : ℝ) ≤ r * (s.1 : ℝ) then
              tv.2.1 m
            else 0))
        inferInstance := by rfl

/-- Non-peeking causal residual-mark filtration on `ClockMarkSpace` for time step `η`, revealing
`reLDResMark k` at grid time `(k + 1) * η`. -/
def resMarkFiltration (η : ℝ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace ClockMarkSpace) where
  seq t := ⨆ (k : ℕ) (_ : ((k + 1 : ℕ) : ℝ) * η ≤ (t : ℝ)),
    MeasurableSpace.comap (fun tv : ClockMarkSpace ↦ tv.2.2 k) inferInstance
  mono' _ _ hst :=
    iSup_mono fun _ ↦ iSup_le fun h ↦ le_iSup_of_le (h.trans (NNReal.coe_le_coe.mpr hst)) le_rfl
  le' _ := iSup_le fun k ↦ iSup_le fun _ ↦
    ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)).comap_le

/-- Definitional characterization of `resMarkFiltration`. -/
theorem resMarkFiltration_apply (η : ℝ) (t : ℝ≥0) :
    resMarkFiltration η t =
      ⨆ (k : ℕ) (_ : ((k + 1 : ℕ) : ℝ) * η ≤ (t : ℝ)),
        MeasurableSpace.comap (fun tv : ClockMarkSpace ↦ tv.2.2 k) inferInstance := by rfl

/-- Non-peeking causal joint filtration on `ReLDSpace d`, joining the product Wiener filtration
and the causal Poisson clock-and-mark filtration. -/
def reLDFiltration (d : ℕ) (r : ℝ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ReLDSpace d)) where
  seq t := (multiWienerFiltration (Fin 2 × Fin d) t).comap Prod.fst ⊔
    (clockFiltration r t).comap Prod.snd
  mono' _ _ hst := sup_le_sup
    (MeasurableSpace.comap_mono ((multiWienerFiltration (Fin 2 × Fin d)).mono hst))
    (MeasurableSpace.comap_mono ((clockFiltration r).mono hst))
  le' t := sup_le
    ((MeasurableSpace.comap_mono ((multiWienerFiltration (Fin 2 × Fin d)).le t)).trans
      measurable_fst.comap_le)
    ((MeasurableSpace.comap_mono ((clockFiltration r).le t)).trans measurable_snd.comap_le)

/-- Definitional characterization of `reLDFiltration`. -/
theorem reLDFiltration_apply (d : ℕ) (r : ℝ) (t : ℝ≥0) :
    reLDFiltration d r t =
      (multiWienerFiltration (Fin 2 × Fin d) t).comap Prod.fst ⊔
        (clockFiltration r t).comap Prod.snd := by rfl

/-- Enlarged causal filtration on `ReLDSpace d` joining `reLDFiltration d r` with the discrete
grid residual-mark filtration `resMarkFiltration η`. -/
def reLDGridFiltration (d : ℕ) (r η : ℝ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ReLDSpace d)) where
  seq t := (multiWienerFiltration (Fin 2 × Fin d) t).comap Prod.fst ⊔
    (clockFiltration r t ⊔ resMarkFiltration η t).comap Prod.snd
  mono' _ _ hst := sup_le_sup
    (MeasurableSpace.comap_mono ((multiWienerFiltration (Fin 2 × Fin d)).mono hst))
    (MeasurableSpace.comap_mono (sup_le_sup ((clockFiltration r).mono hst)
      ((resMarkFiltration η).mono hst)))
  le' t := sup_le
    ((MeasurableSpace.comap_mono ((multiWienerFiltration (Fin 2 × Fin d)).le t)).trans
      measurable_fst.comap_le)
    ((MeasurableSpace.comap_mono (sup_le ((clockFiltration r).le t)
      ((resMarkFiltration η).le t))).trans measurable_snd.comap_le)

/-- Definitional characterization of `reLDGridFiltration`. -/
theorem reLDGridFiltration_apply (d : ℕ) (r η : ℝ) (t : ℝ≥0) :
    reLDGridFiltration d r η t =
      (multiWienerFiltration (Fin 2 × Fin d) t).comap Prod.fst ⊔
        (clockFiltration r t ⊔ resMarkFiltration η t).comap Prod.snd := by rfl

/-- `reLDFiltration d r` is a subfiltration of `reLDGridFiltration d r η`. -/
theorem reLDFiltration_le_reLDGridFiltration (d : ℕ) (r η : ℝ) :
    reLDFiltration d r ≤ reLDGridFiltration d r η := fun _ ↦
  sup_le_sup_left (MeasurableSpace.comap_mono le_sup_left) _

private lemma iIndepFun_comp_mp {ι Ω Ω' : Type*}
    {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} {β : ι → Type*} {mβ : ∀ i, MeasurableSpace (β i)}
    {g : Ω → Ω'} (hg : MeasurePreserving g P P') {X : ∀ i, Ω' → β i}
    (hX_meas : ∀ i, Measurable (X i)) (hX : iIndepFun X P') :
    iIndepFun (fun i ω ↦ X i (g ω)) P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hX ⊢
  intro s T hT
  have hinter : (⋂ i ∈ s, (fun ω ↦ X i (g ω)) ⁻¹' T i) = g ⁻¹' (⋂ i ∈ s, X i ⁻¹' T i) := by
    ext ω; simp
  have hm_inter : MeasurableSet (⋂ i ∈ s, X i ⁻¹' T i) :=
    MeasurableSet.biInter s.countable_toSet fun i hi ↦ (hX_meas i) (hT i hi)
  rw [hinter, hg.measure_preimage hm_inter.nullMeasurableSet, hX s hT]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [show (fun ω ↦ X i (g ω)) ⁻¹' T i = g ⁻¹' (X i ⁻¹' T i) from rfl,
    hg.measure_preimage ((hX_meas i) (hT i hi)).nullMeasurableSet]

private lemma isFilteredIndepPreBrownian_reLD_aux (d : ℕ)
    (𝒞 : Filtration ℝ≥0 (inferInstance : MeasurableSpace ClockMarkSpace)) :
    let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ReLDSpace d)) :=
      { seq t := (multiWienerFiltration (Fin 2 × Fin d) t).comap Prod.fst ⊔ (𝒞 t).comap Prod.snd
        mono' _ _ hst := sup_le_sup
          (MeasurableSpace.comap_mono ((multiWienerFiltration (Fin 2 × Fin d)).mono hst))
          (MeasurableSpace.comap_mono (𝒞.mono hst))
        le' t := sup_le
          ((MeasurableSpace.comap_mono ((multiWienerFiltration (Fin 2 × Fin d)).le t)).trans
            measurable_fst.comap_le)
          ((MeasurableSpace.comap_mono (𝒞.le t)).trans measurable_snd.comap_le) }
    IsFilteredIndepPreBrownian ℱ (reLDBrownian d) (reLDMeasure d) := by
  intro ℱ
  have hW := isFilteredIndepPreBrownian_multiWiener (Fin 2 × Fin d)
  have hmp : MeasurePreserving (Prod.fst : ReLDSpace d → MultiWienerSpace (Fin 2 × Fin d))
      (reLDMeasure d) (multiWienerMeasure (Fin 2 × Fin d)) := by
    rw [reLDMeasure_def]; exact measurePreserving_fst
  refine ⟨inferInstance, fun j ↦ ⟨fun I ↦ (hW.2.1 j |>.hasLaw I).comp hmp.hasLaw⟩,
    fun j t ↦ ?_, fun s t hst ↦ ⟨?_, ?_⟩⟩
  · exact ((hW.2.2.1 j t).comp (comap_measurable Prod.fst)).mono le_sup_left le_rfl
  · exact iIndepFun_comp_mp hmp
      (fun j ↦ ((hW.2.2.1 j t).mono ((multiWienerFiltration _).le t) le_rfl).sub
        ((hW.2.2.1 j s).mono ((multiWienerFiltration _).le s) le_rfl))
      (hW.2.2.2 hst).1
  · let f₁ : ReLDSpace d → (Fin 2 × Fin d → ℝ) :=
      fun ω j ↦ reLDBrownian d j t ω - reLDBrownian d j s ω
    have hf₁_meas : Measurable f₁ := measurable_pi_iff.mpr fun j ↦
      (((hW.2.2.1 j t).mono ((multiWienerFiltration _).le t) le_rfl).sub
        ((hW.2.2.1 j s).mono ((multiWienerFiltration _).le s) le_rfl)).comp measurable_fst
    let m₁ := MeasurableSpace.comap f₁ inferInstance
    refine IndepSets.indep hf₁_meas.comap_le (ℱ.le s)
      (@MeasurableSpace.isPiSystem_measurableSet _ m₁)
      (MeasurableSpace.isPiSystem_inter_measurableSet _ _)
      (@MeasurableSpace.generateFrom_measurableSet _ m₁).symm
      (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet _ _) ?_
    rw [IndepSets_iff]
    rintro E₁ _ hE₁ ⟨E₂, E₃, hE₂, hE₃, rfl⟩
    change MeasurableSet[MeasurableSpace.comap f₁ inferInstance] E₁ at hE₁
    have heq₁ : f₁ = (fun ω₁ : MultiWienerSpace (Fin 2 × Fin d) ↦
        fun j ↦ multiWienerCoord j t ω₁ - multiWienerCoord j s ω₁) ∘ Prod.fst := rfl
    rw [heq₁, ← MeasurableSpace.comap_comp] at hE₁
    obtain ⟨A₁, hA₁, rfl⟩ := hE₁
    obtain ⟨A₂, _, rfl⟩ := hE₂
    obtain ⟨B, _, rfl⟩ := hE₃
    change (reLDMeasure d) (Prod.fst ⁻¹' A₁ ∩ (Prod.fst ⁻¹' A₂ ∩ Prod.snd ⁻¹' B)) =
      (reLDMeasure d) (Prod.fst ⁻¹' A₁) * (reLDMeasure d) (Prod.fst ⁻¹' A₂ ∩ Prod.snd ⁻¹' B)
    have hind_W : multiWienerMeasure (Fin 2 × Fin d) (A₁ ∩ A₂) =
        multiWienerMeasure (Fin 2 × Fin d) A₁ * multiWienerMeasure (Fin 2 × Fin d) A₂ :=
      (Indep_iff _ _ _).mp (hW.2.2.2 hst).2 A₁ A₂ hA₁ (by assumption)
    have hs1 : Prod.fst ⁻¹' A₁ ∩ (Prod.fst ⁻¹' A₂ ∩ Prod.snd ⁻¹' B) = (A₁ ∩ A₂) ×ˢ B := by
      ext ω; simp [Set.mem_prod, and_assoc]
    have hs2 : Prod.fst ⁻¹' A₁ = A₁ ×ˢ (Set.univ : Set ClockMarkSpace) := by ext ω; simp
    have hs3 : Prod.fst ⁻¹' A₂ ∩ Prod.snd ⁻¹' B = A₂ ×ˢ B := by ext ω; simp
    rw [hs1, hs2, hs3, reLDMeasure_def, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, mul_one, hind_W, mul_assoc]

/-- The Brownian family `reLDBrownian d` is `IsFilteredIndepPreBrownian` relative to the
enlarged causal filtration `reLDFiltration d r` and product measure `reLDMeasure d`. -/
theorem isFilteredIndepPreBrownian_reLD (d : ℕ) (r : ℝ) :
    IsFilteredIndepPreBrownian (reLDFiltration d r) (reLDBrownian d) (reLDMeasure d) :=
  isFilteredIndepPreBrownian_reLD_aux d (clockFiltration r)

/-- The Brownian family `reLDBrownian d` is `IsFilteredIndepPreBrownian` relative to the
grid-enlarged causal filtration `reLDGridFiltration d r η` and `reLDMeasure d`. -/
theorem isFilteredIndepPreBrownian_reLDGrid (d : ℕ) (r η : ℝ) :
    IsFilteredIndepPreBrownian (reLDGridFiltration d r η) (reLDBrownian d) (reLDMeasure d) :=
  isFilteredIndepPreBrownian_reLD_aux d
    { seq t := clockFiltration r t ⊔ resMarkFiltration η t
      mono' _ _ hst := sup_le_sup ((clockFiltration r).mono hst) ((resMarkFiltration η).mono hst)
      le' t := sup_le ((clockFiltration r).le t) ((resMarkFiltration η).le t) }

/-- The exponential interarrival increments `(reLDExp k)_{k : ℕ}` are mutually independent under
`reLDMeasure d`. -/
theorem iIndepFun_reLDExp (d : ℕ) :
    iIndepFun (fun k (ω : ReLDSpace d) ↦ reLDExp k ω) (reLDMeasure d) := by
  let _ : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    isProbabilityMeasure_nnrealExpMeasure one_pos
  have hmp : MeasurePreserving (fun ω : ReLDSpace d ↦ ω.2.1) (reLDMeasure d)
      (Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1) := by
    rw [reLDMeasure_def, clockMarkMeasure_def]
    exact measurePreserving_fst.comp measurePreserving_snd
  exact iIndepFun_comp_mp hmp measurable_pi_apply
    (iIndepFun_infinitePi (X := fun _ (x : ℝ≥0) ↦ x) fun _ ↦ measurable_id)

/-- Each interarrival increment `(reLDExp k : ℝ)` has unit-rate exponential law `expMeasure 1`
under `reLDMeasure d`. -/
theorem hasLaw_reLDExp (d k : ℕ) :
    HasLaw (fun ω : ReLDSpace d ↦ (reLDExp k ω : ℝ)) (expMeasure 1) (reLDMeasure d) := by
  let _ : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    isProbabilityMeasure_nnrealExpMeasure one_pos
  have hmp : MeasurePreserving (fun ω : ReLDSpace d ↦ ω.2.1 k) (reLDMeasure d)
      (nnrealExpMeasure 1) := by
    rw [reLDMeasure_def, clockMarkMeasure_def]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure 1) k).comp
      (measurePreserving_fst.comp measurePreserving_snd)
  refine ⟨(NNReal.continuous_coe.measurable.comp hmp.measurable).aemeasurable, ?_⟩
  rw [show (fun ω : ReLDSpace d ↦ (reLDExp k ω : ℝ)) =
      ((↑) : ℝ≥0 → ℝ) ∘ (fun ω : ReLDSpace d ↦ ω.2.1 k) from rfl,
    ← Measure.map_map NNReal.continuous_coe.measurable hmp.measurable, hmp.map_eq,
    nnrealExpMeasure_def, Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
  have hae : ((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal =ᵐ[expMeasure 1] id := by
    filter_upwards [ae_pos_expMeasure 1] with x hx; exact Real.coe_toNNReal x hx.le
  rw [Measure.map_congr hae, Measure.map_id]

/-- The uniform Poisson thinning marks `(reLDMark k)_{k : ℕ}` are mutually independent under
`reLDMeasure d`. -/
theorem iIndepFun_reLDMark (d : ℕ) :
    iIndepFun (fun k (ω : ReLDSpace d) ↦ reLDMark k ω) (reLDMeasure d) := by
  let _ : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    isProbabilityMeasure_nnrealExpMeasure one_pos
  have hmp : MeasurePreserving (fun ω : ReLDSpace d ↦ ω.2.2.1) (reLDMeasure d)
      (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1) := by
    rw [reLDMeasure_def, clockMarkMeasure_def]
    exact measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)
  exact iIndepFun_comp_mp hmp measurable_pi_apply
    (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id)

/-- Each Poisson thinning mark `reLDMark k` has law `uniformMeasure 0 1` under `reLDMeasure d`. -/
theorem hasLaw_reLDMark (d k : ℕ) :
    HasLaw (fun ω : ReLDSpace d ↦ reLDMark k ω) (uniformMeasure 0 1) (reLDMeasure d) := by
  let _ : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    isProbabilityMeasure_nnrealExpMeasure one_pos
  have hmp : MeasurePreserving (fun ω : ReLDSpace d ↦ ω.2.2.1 k) (reLDMeasure d)
      (uniformMeasure 0 1) := by
    rw [reLDMeasure_def, clockMarkMeasure_def]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) k).comp
      (measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd))
  exact hmp.hasLaw

/-- The uniform residual grid marks `(reLDResMark k)_{k : ℕ}` are mutually independent under
`reLDMeasure d`. -/
theorem iIndepFun_reLDResMark (d : ℕ) :
    iIndepFun (fun k (ω : ReLDSpace d) ↦ reLDResMark k ω) (reLDMeasure d) := by
  let _ : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    isProbabilityMeasure_nnrealExpMeasure one_pos
  have hmp : MeasurePreserving (fun ω : ReLDSpace d ↦ ω.2.2.2) (reLDMeasure d)
      (Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1) := by
    rw [reLDMeasure_def, clockMarkMeasure_def]
    exact measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd)
  exact iIndepFun_comp_mp hmp measurable_pi_apply
    (iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id)

/-- Each residual grid mark `reLDResMark k` has law `uniformMeasure 0 1` under `reLDMeasure d`. -/
theorem hasLaw_reLDResMark (d k : ℕ) :
    HasLaw (fun ω : ReLDSpace d ↦ reLDResMark k ω) (uniformMeasure 0 1) (reLDMeasure d) := by
  let _ : IsProbabilityMeasure (nnrealExpMeasure 1) :=
    isProbabilityMeasure_nnrealExpMeasure one_pos
  have hmp : MeasurePreserving (fun ω : ReLDSpace d ↦ ω.2.2.2 k) (reLDMeasure d)
      (uniformMeasure 0 1) := by
    rw [reLDMeasure_def, clockMarkMeasure_def]
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) k).comp
      (measurePreserving_snd.comp (measurePreserving_snd.comp measurePreserving_snd))
  exact hmp.hasLaw

/-- The Brownian paths `ω ↦ ω.1` and the Poisson-clock/mark coordinates `ω ↦ ω.2` are
independent under `reLDMeasure d`. -/
theorem indepFun_fst_snd_reLD (d : ℕ) :
    IndepFun (Prod.fst : ReLDSpace d → MultiWienerSpace (Fin 2 × Fin d)) Prod.snd
      (reLDMeasure d) := by
  rw [reLDMeasure_def, indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t _ _
  have h1 : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ClockMarkSpace) := by ext ω; simp
  have h2 : Prod.snd ⁻¹' t = (Set.univ : Set (MultiWienerSpace (Fin 2 × Fin d))) ×ˢ t := by
    ext ω; simp
  rw [show Prod.fst ⁻¹' s ∩ Prod.snd ⁻¹' t = s ×ˢ t by ext ω; simp, h1, h2,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
    mul_one, one_mul]

/-- Almost surely under `reLDMeasure d`, all exponential interarrivals are strictly positive and
their partial sums tend to infinity. -/
theorem ae_pos_reLDExp_and_tendsto_arrival (d : ℕ) :
    ∀ᵐ ω ∂reLDMeasure d,
      (∀ m, 0 < reLDExp m ω) ∧
        Tendsto (fun m ↦ arrival (fun k (ω' : ReLDSpace d) ↦ reLDExp k ω') m ω) atTop atTop := by
  have hlaw (m : ℕ) :
      HasLaw (fun ω : ReLDSpace d ↦ (reLDExp m ω : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ))
        (reLDMeasure d) := by
    simpa only [NNReal.coe_one] using hasLaw_reLDExp d m
  have hpos (m : ℕ) : ∀ᵐ ω ∂reLDMeasure d, 0 < reLDExp m ω := by
    filter_upwards [ae_pos_of_hasLaw_expMeasure (hasLaw_reLDExp d m)] with ω hω
    exact NNReal.coe_pos.mp hω
  have htend := ae_tendsto_arrival_atTop_of_expMeasure (r := (1 : ℝ≥0))
    (iIndepFun_reLDExp d) hlaw
  filter_upwards [ae_all_iff.mpr hpos, htend] with ω h1 h2
  exact ⟨h1, h2⟩

end EnlargedSpace

/-! ### 2. Canonical Quadratic Energy & Two-Chain Drift -/

section HarmonicEnergy

/-- Canonical quadratic energy $U(x) = \frac{1}{2} \|x\|^2$ on `EuclideanSpace ℝ (Fin d)`. -/
def harmonicEnergy (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Definitional unfolding of `harmonicEnergy`. -/
theorem harmonicEnergy_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    harmonicEnergy d x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by rfl

/-- Exact gradient $\nabla U(x) = x$ of `harmonicEnergy d`. -/
@[simp]
theorem gradient_harmonicEnergy (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (harmonicEnergy d) x = x := by
  have h := TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) (0 : ℝ) x
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0) = harmonicEnergy d := by
    ext y; simp [harmonicEnergy_def]
  rw [heq, one_smul] at h
  exact h.gradient

/-- `harmonicEnergy d` is `1`-smooth (`IsAlphaSmooth (harmonicEnergy d) 1`). -/
theorem isAlphaSmooth_harmonicEnergy (d : ℕ) : IsAlphaSmooth (harmonicEnergy d) 1 := by
  rw [isAlphaSmooth_def]; refine ⟨one_pos, fun p q ↦ ?_⟩; simp [gradient_harmonicEnergy]

/-- `harmonicEnergy d` is `(1, 0)`-dissipative (`IsDissipativeEnergy (harmonicEnergy d) 1 0`). -/
theorem isDissipativeEnergy_harmonicEnergy (d : ℕ) :
    IsDissipativeEnergy (harmonicEnergy d) 1 0 := by
  rw [isDissipativeEnergy_def]; refine ⟨one_pos, le_rfl, fun p ↦ ?_⟩; simp [gradient_harmonicEnergy]

/-- Projection of a two-chain state `β ∈ EuclideanSpace ℝ (Fin 2 × Fin d)` onto chain `0`. -/
def twoChainSplit₀ {d : ℕ} (β : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ β.ofLp (0, j)

/-- Definitional unfolding of `twoChainSplit₀`. -/
theorem twoChainSplit₀_def {d : ℕ} (β : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    twoChainSplit₀ β = WithLp.toLp 2 fun j ↦ β.ofLp (0, j) := by rfl

/-- Coordinate evaluation of `twoChainSplit₀`. -/
@[simp]
theorem twoChainSplit₀_apply {d : ℕ} (β : EuclideanSpace ℝ (Fin 2 × Fin d)) (j : Fin d) :
    (twoChainSplit₀ β).ofLp j = β.ofLp (0, j) := by rfl

/-- Projection of a two-chain state `β ∈ EuclideanSpace ℝ (Fin 2 × Fin d)` onto chain `1`. -/
def twoChainSplit₁ {d : ℕ} (β : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun j ↦ β.ofLp (1, j)

/-- Definitional unfolding of `twoChainSplit₁`. -/
theorem twoChainSplit₁_def {d : ℕ} (β : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    twoChainSplit₁ β = WithLp.toLp 2 fun j ↦ β.ofLp (1, j) := by rfl

/-- Coordinate evaluation of `twoChainSplit₁`. -/
@[simp]
theorem twoChainSplit₁_apply {d : ℕ} (β : EuclideanSpace ℝ (Fin 2 × Fin d)) (j : Fin d) :
    (twoChainSplit₁ β).ofLp j = β.ofLp (1, j) := by rfl

/-- Pairing two chain states `β₁, β₂ ∈ EuclideanSpace ℝ (Fin d)` into
`EuclideanSpace ℝ (Fin 2 × Fin d)`. -/
def twoChainCombine {d : ℕ} (β₁ β₂ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin 2 × Fin d) :=
  WithLp.toLp 2 fun p : Fin 2 × Fin d ↦ if p.1 = 0 then β₁.ofLp p.2 else β₂.ofLp p.2

/-- Definitional unfolding of `twoChainCombine`. -/
theorem twoChainCombine_def {d : ℕ} (β₁ β₂ : EuclideanSpace ℝ (Fin d)) :
    twoChainCombine β₁ β₂ =
      WithLp.toLp 2 fun p : Fin 2 × Fin d ↦ if p.1 = 0 then β₁.ofLp p.2 else β₂.ofLp p.2 := by
  rfl

/-- Coordinate evaluation of `twoChainCombine`. -/
@[simp]
theorem twoChainCombine_apply {d : ℕ} (β₁ β₂ : EuclideanSpace ℝ (Fin d))
    (p : Fin 2 × Fin d) :
    (twoChainCombine β₁ β₂).ofLp p = if p.1 = 0 then β₁.ofLp p.2 else β₂.ofLp p.2 := by rfl

/-- Two-chain Langevin drift `[-∇U(β¹); -∇U(β²)]`. -/
def twoChainDrift {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : EuclideanSpace ℝ (Fin 2 × Fin d)) : EuclideanSpace ℝ (Fin 2 × Fin d) :=
  twoChainCombine (-gradient U (twoChainSplit₀ β)) (-gradient U (twoChainSplit₁ β))

/-- Definitional unfolding of `twoChainDrift`. -/
theorem twoChainDrift_def {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (β : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    twoChainDrift U β =
      twoChainCombine (-gradient U (twoChainSplit₀ β)) (-gradient U (twoChainSplit₁ β)) := by rfl

/-- For the harmonic energy `harmonicEnergy d`, `twoChainDrift` reduces to `-β`. -/
@[simp]
theorem twoChainDrift_harmonicEnergy (d : ℕ) (β : EuclideanSpace ℝ (Fin 2 × Fin d)) :
    twoChainDrift (harmonicEnergy d) β = -β := by
  apply WithLp.ofLp_injective 2; ext p
  rw [twoChainDrift_def, twoChainCombine_apply, gradient_harmonicEnergy, gradient_harmonicEnergy]
  rcases p with ⟨z, j⟩
  fin_cases z <;> simp

end HarmonicEnergy

end

end

end Papers.arxiv_2107_06330
