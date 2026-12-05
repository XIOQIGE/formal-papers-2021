module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Al Amin, Soo Young Shin, "Performance
   Evaluation of Cooperative NOMA-based Improved Hybrid SWIPT Protocol", arXiv:2106.10799 (v1),
   https://arxiv.org/abs/2106.10799. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
public import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# System Model for Cooperative NOMA with Improved Hybrid SWIPT

This module formalizes the wireless channel model, downlink NOMA power allocation, and
improved hybrid SWIPT (CNOMA-IHS) system configuration of Ahmed Al Amin and Soo Young Shin,
*Performance Evaluation of Cooperative NOMA-based Improved Hybrid SWIPT Protocol*
(`arXiv:2106.10799v1`), under standard Lean axioms.

## Main declarations

* `pathLossVariance`: Path-loss variance $d^{-v}$ with positivity and strict antitonicity on
  $(0, \infty)$.
* `RayleighRelayChannel`, `channelTuple`, `IsRayleighRelayChannel`: Three-link cooperative relay
  channel $(h_{S,1}, h_{S,2}, h_{1,2})$ over a probability space with independent exponentially
  distributed squared channel gains and ordered link variances $\lambda_{S,2} < \lambda_{S,1}$
  and $\lambda_{S,2} < \lambda_{1,2}$.
* `complexCircularGaussian`, `canonicalRayleighMeasure`, `canonicalRayleighChannel`,
  `isRayleighRelayChannel_canonical`: Explicit product complex circular Gaussian construction on
  $\mathbb{C} \times \mathbb{C} \times \mathbb{C}$ instantiating `IsRayleighRelayChannel`,
  specialized to the Section 3 benchmark geometry in `paperBenchmarkChannel`.
* `nomaPowerNear`, `nomaPowerFar`: Downlink NOMA power allocation coefficients $p_N$ and
  $p_F = 1 - p_N$ with positivity, unit-interval bounds, closed form, and $p_N < p_F$ for equal
  positive target rates.
* `SwiptNomaConfig`, `IsAdmissibleSwiptNoma`, `paperBenchmarkConfig`,
  `paperBenchmarkPerfectSicConfig`: System parameter carrier, admissibility predicate, and
  concrete Section 3 simulation benchmarks for imperfect ($\beta = 1$) and perfect ($\beta = 0$)
  successive interference cancellation.

## Source correspondence

* Section 2 (System Model and IHS Protocol): `pathLossVariance`, `RayleighRelayChannel`,
  `IsRayleighRelayChannel`, `SwiptNomaConfig`, and `IsAdmissibleSwiptNoma`.
* Section 2, Equations (1)–(2): `nomaPowerNear`, `nomaPowerFar`, and their algebraic/order API.
* Section 3 (Result Analysis): `paperBenchmarkChannel`, `paperBenchmarkConfig`, and
  `paperBenchmarkPerfectSicConfig`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder

namespace Papers.arxiv_2106_10799

/-! ### Path-Loss Variance -/

/-- Path-loss variance $d^{-v}$ at normalized distance $d$ and path-loss exponent $v$. -/
noncomputable def pathLossVariance (d v : ℝ) : ℝ :=
  d ^ (-v)

/-- Definitional equation for `pathLossVariance`. -/
theorem pathLossVariance_def (d v : ℝ) :
    pathLossVariance d v = d ^ (-v) := rfl

/-- Simplification rule for `pathLossVariance`. -/
@[simp, grind =]
theorem pathLossVariance_apply (d v : ℝ) :
    pathLossVariance d v = d ^ (-v) := rfl

/-- Path-loss variance is strictly positive for any positive normalized distance. -/
theorem pathLossVariance_pos {d : ℝ} (hd : 0 < d) (v : ℝ) :
    0 < pathLossVariance d v :=
  Real.rpow_pos_of_pos hd (-v)

/-- For a positive path-loss exponent, path-loss variance is strictly antitone on $(0, \infty)$. -/
theorem pathLossVariance_strictAntiOn {v : ℝ} (hv : 0 < v) :
    StrictAntiOn (fun d ↦ pathLossVariance d v) (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hlt
  simp only [pathLossVariance_apply]
  exact Real.rpow_lt_rpow_of_neg hd₁ hlt (neg_neg_of_pos hv)

/-- Shorter link distance yields strictly larger path-loss variance when $0 < v$. -/
theorem pathLossVariance_lt_of_lt {dS1 dS2 v : ℝ} (hdS1 : 0 < dS1) (hlt : dS1 < dS2)
    (hv : 0 < v) : pathLossVariance dS2 v < pathLossVariance dS1 v :=
  pathLossVariance_strictAntiOn hv hdS1 (hdS1.trans hlt) hlt

/-! ### Three-Link Rayleigh Relay Channel -/

/-- Carrier for the three complex fading links $(h_{S,1}, h_{S,2}, h_{1,2})$ and their average
channel power gains $(\lambda_{S,1}, \lambda_{S,2}, \lambda_{1,2})$. -/
@[ext]
structure RayleighRelayChannel (Ω : Type*) [MeasurableSpace Ω] where
  /-- Average channel gain $\lambda_{S,1}$ of the source-to-near-user link. -/
  «λS1» : ℝ
  /-- Average channel gain $\lambda_{S,2}$ of the source-to-far-user link. -/
  «λS2» : ℝ
  /-- Average channel gain $\lambda_{1,2}$ of the near-user-to-far-user relay link. -/
  «λ12» : ℝ
  /-- Fading coefficient $h_{S,1}$ of the source-to-near-user link. -/
  hS1 : Ω → ℂ
  /-- Fading coefficient $h_{S,2}$ of the source-to-far-user link. -/
  hS2 : Ω → ℂ
  /-- Fading coefficient $h_{1,2}$ of the near-user-to-far-user relay link. -/
  h12 : Ω → ℂ

/-- Indexed 3-tuple $(h_{S,1}, h_{S,2}, h_{1,2})$ of complex channel fading coefficients. -/
def channelTuple {Ω : Type*} [MeasurableSpace Ω] (ch : RayleighRelayChannel Ω) :
    Fin 3 → Ω → ℂ :=
  Fin.cases ch.hS1 (Fin.cases ch.hS2 (Fin.cases ch.h12 finZeroElim))

/-- Definitional equation for `channelTuple`. -/
theorem channelTuple_def {Ω : Type*} [MeasurableSpace Ω] (ch : RayleighRelayChannel Ω) :
    channelTuple ch = Fin.cases ch.hS1 (Fin.cases ch.hS2 (Fin.cases ch.h12 finZeroElim)) := rfl

/-- Coordinate `0` of `channelTuple` is `ch.hS1`. -/
@[simp]
theorem channelTuple_zero {Ω : Type*} [MeasurableSpace Ω] (ch : RayleighRelayChannel Ω) :
    channelTuple ch 0 = ch.hS1 := rfl

/-- Coordinate `1` of `channelTuple` is `ch.hS2`. -/
@[simp]
theorem channelTuple_one {Ω : Type*} [MeasurableSpace Ω] (ch : RayleighRelayChannel Ω) :
    channelTuple ch 1 = ch.hS2 := rfl

/-- Coordinate `2` of `channelTuple` is `ch.h12`. -/
@[simp]
theorem channelTuple_two {Ω : Type*} [MeasurableSpace Ω] (ch : RayleighRelayChannel Ω) :
    channelTuple ch 2 = ch.h12 := rfl

/-- Probabilistic specification of an independent Rayleigh cooperative relay channel with ordered
average link gains $\lambda_{S,2} < \lambda_{S,1}$ and $\lambda_{S,2} < \lambda_{1,2}$. -/
class IsRayleighRelayChannel {Ω : Type*} [MeasurableSpace Ω]
    (ch : RayleighRelayChannel Ω) (P : Measure Ω) : Prop where
  /-- Positivity of the direct far-link average gain $\lambda_{S,2}$. -/
  «λS2_pos» : 0 < ch.«λS2»
  /-- Near link has strictly stronger average gain than direct far link. -/
  «λS1_gt» : ch.«λS2» < ch.«λS1»
  /-- Relay link has strictly stronger average gain than direct far link. -/
  «λ12_gt» : ch.«λS2» < ch.«λ12»
  /-- Squared modulus $|h_{S,1}|^2$ follows the exponential law with rate $\lambda_{S,1}^{-1}$. -/
  hS1_law : ProbabilityTheory.HasLaw (fun ω ↦ ‖ch.hS1 ω‖ ^ 2)
    (ProbabilityTheory.expMeasure ch.«λS1»⁻¹) P
  /-- Squared modulus $|h_{S,2}|^2$ follows the exponential law with rate $\lambda_{S,2}^{-1}$. -/
  hS2_law : ProbabilityTheory.HasLaw (fun ω ↦ ‖ch.hS2 ω‖ ^ 2)
    (ProbabilityTheory.expMeasure ch.«λS2»⁻¹) P
  /-- Squared modulus $|h_{1,2}|^2$ follows the exponential law with rate $\lambda_{1,2}^{-1}$. -/
  h12_law : ProbabilityTheory.HasLaw (fun ω ↦ ‖ch.h12 ω‖ ^ 2)
    (ProbabilityTheory.expMeasure ch.«λ12»⁻¹) P
  /-- Mutual independence of the three complex channel coefficients
  $(h_{S,1}, h_{S,2}, h_{1,2})$. -/
  indep : ProbabilityTheory.iIndepFun (channelTuple ch) P

section RayleighHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {ch : RayleighRelayChannel Ω}

/-- Positivity of the source-to-near-user average channel gain $\lambda_{S,1}$. -/
theorem «λS1_pos» {P : Measure Ω} [hch : IsRayleighRelayChannel ch P] : 0 < ch.«λS1» :=
  hch.«λS2_pos».trans hch.«λS1_gt»

/-- Positivity of the near-to-far relay average channel gain $\lambda_{1,2}$. -/
theorem «λ12_pos» {P : Measure Ω} [hch : IsRayleighRelayChannel ch P] : 0 < ch.«λ12» :=
  hch.«λS2_pos».trans hch.«λ12_gt»

/-- Pairwise independence of $h_{S,1}$ and $h_{S,2}$. -/
theorem indepFun_hS1_hS2 {P : Measure Ω} [hch : IsRayleighRelayChannel ch P] :
    ProbabilityTheory.IndepFun ch.hS1 ch.hS2 P := by
  simpa using hch.indep.indepFun (by decide : (0 : Fin 3) ≠ 1)

/-- Pairwise independence of $h_{S,1}$ and $h_{1,2}$. -/
theorem indepFun_hS1_h12 {P : Measure Ω} [hch : IsRayleighRelayChannel ch P] :
    ProbabilityTheory.IndepFun ch.hS1 ch.h12 P := by
  simpa using hch.indep.indepFun (by decide : (0 : Fin 3) ≠ 2)

/-- Pairwise independence of $h_{S,2}$ and $h_{1,2}$. -/
theorem indepFun_hS2_h12 {P : Measure Ω} [hch : IsRayleighRelayChannel ch P] :
    ProbabilityTheory.IndepFun ch.hS2 ch.h12 P := by
  simpa using hch.indep.indepFun (by decide : (1 : Fin 3) ≠ 2)

private lemma indepFun_normSq_of_indepFun {P : Measure Ω} {X Y : Ω → ℂ}
    (hXY : ProbabilityTheory.IndepFun X Y P) :
    ProbabilityTheory.IndepFun (fun ω ↦ ‖X ω‖ ^ 2) (fun ω ↦ ‖Y ω‖ ^ 2) P :=
  hXY.comp (φ := fun z : ℂ ↦ ‖z‖ ^ 2) (ψ := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop) (by fun_prop)

/-- Pairwise independence of $|h_{S,1}|^2$ and $|h_{S,2}|^2$. -/
theorem indepFun_normSq_hS1_hS2 {P : Measure Ω} [IsRayleighRelayChannel ch P] :
    ProbabilityTheory.IndepFun (fun ω ↦ ‖ch.hS1 ω‖ ^ 2) (fun ω ↦ ‖ch.hS2 ω‖ ^ 2) P :=
  indepFun_normSq_of_indepFun indepFun_hS1_hS2

/-- Pairwise independence of $|h_{S,1}|^2$ and $|h_{1,2}|^2$. -/
theorem indepFun_normSq_hS1_h12 {P : Measure Ω} [IsRayleighRelayChannel ch P] :
    ProbabilityTheory.IndepFun (fun ω ↦ ‖ch.hS1 ω‖ ^ 2) (fun ω ↦ ‖ch.h12 ω‖ ^ 2) P :=
  indepFun_normSq_of_indepFun indepFun_hS1_h12

/-- Pairwise independence of $|h_{S,2}|^2$ and $|h_{1,2}|^2$. -/
theorem indepFun_normSq_hS2_h12 {P : Measure Ω} [IsRayleighRelayChannel ch P] :
    ProbabilityTheory.IndepFun (fun ω ↦ ‖ch.hS2 ω‖ ^ 2) (fun ω ↦ ‖ch.h12 ω‖ ^ 2) P :=
  indepFun_normSq_of_indepFun indepFun_hS2_h12

end RayleighHelpers

/-! ### Canonical Complex-Gaussian Channel Construction -/

/-- Centered circularly symmetric complex Gaussian measure $\mathcal{CN}(0, v)$ on $\mathbb{C}$
with complex variance $v$. -/
noncomputable def complexCircularGaussian (v : ℝ) : Measure ℂ :=
  (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
    (Matrix.diagonal fun _ ↦ (v : ℂ))).map (fun z ↦ z ())

/-- Definitional equation for `complexCircularGaussian`. -/
theorem complexCircularGaussian_def (v : ℝ) :
    complexCircularGaussian v =
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ ↦ (v : ℂ))).map (fun z ↦ z ()) := rfl

/-- `complexCircularGaussian v` is a probability measure for every $v \in \mathbb{R}$. -/
instance isProbabilityMeasure_complexCircularGaussian (v : ℝ) :
    IsProbabilityMeasure (complexCircularGaussian v) := by
  rw [complexCircularGaussian_def]
  have : Measurable (fun z : Unit → ℂ ↦ z ()) := by fun_prop
  infer_instance

/-- For $0 < v$, the squared modulus of a $\mathcal{CN}(0, v)$ random variable follows the
exponential law with rate $v^{-1}$. -/
theorem hasLaw_norm_sq_complexCircularGaussian {v : ℝ} (hv : 0 < v) :
    ProbabilityTheory.HasLaw (fun z : ℂ ↦ ‖z‖ ^ 2) (ProbabilityTheory.expMeasure v⁻¹)
      (complexCircularGaussian v) := by
  have hC : (Matrix.diagonal fun _ : Unit ↦ (v : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun _ ↦ by simp [hv.le]
  have hid : ProbabilityTheory.HasLaw (id : (Unit → ℂ) → Unit → ℂ)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ ↦ (v : ℂ)))
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ)
        (Matrix.diagonal fun _ ↦ (v : ℂ))) :=
    ProbabilityTheory.HasLaw.mk (by fun_prop) Measure.map_id
  have hsq := hid.norm_sq_sub_eval_properComplexGaussianMeasure hC ()
  refine ProbabilityTheory.HasLaw.mk (by fun_prop) ?_
  rw [complexCircularGaussian_def, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def, TauCeti.Probability.expMeasure_map_const_mul hv] using hsq.map_eq

/-- Product probability measure on $\mathbb{C} \times \mathbb{C} \times \mathbb{C}$ for three
independent circularly symmetric complex Gaussian links. -/
noncomputable def canonicalRayleighMeasure («λS1» «λS2» «λ12» : ℝ) : Measure (ℂ × ℂ × ℂ) :=
  (complexCircularGaussian «λS1»).prod
    ((complexCircularGaussian «λS2»).prod (complexCircularGaussian «λ12»))

/-- Definitional equation for `canonicalRayleighMeasure`. -/
theorem canonicalRayleighMeasure_def («λS1» «λS2» «λ12» : ℝ) :
    canonicalRayleighMeasure «λS1» «λS2» «λ12» =
      (complexCircularGaussian «λS1»).prod
        ((complexCircularGaussian «λS2»).prod (complexCircularGaussian «λ12»)) := rfl

/-- `canonicalRayleighMeasure` is a probability measure. -/
instance isProbabilityMeasure_canonicalRayleighMeasure («λS1» «λS2» «λ12» : ℝ) :
    IsProbabilityMeasure (canonicalRayleighMeasure «λS1» «λS2» «λ12») := by
  rw [canonicalRayleighMeasure_def]
  infer_instance

/-- Canonical three-link Rayleigh channel on $\mathbb{C} \times \mathbb{C} \times \mathbb{C}$
given by the three coordinate projections. -/
noncomputable def canonicalRayleighChannel («λS1» «λS2» «λ12» : ℝ) :
    RayleighRelayChannel (ℂ × ℂ × ℂ) where
  «λS1» := «λS1»
  «λS2» := «λS2»
  «λ12» := «λ12»
  hS1 := fun ω ↦ ω.1
  hS2 := fun ω ↦ ω.2.1
  h12 := fun ω ↦ ω.2.2

/-- The canonical coordinate channel on $\mathbb{C} \times \mathbb{C} \times \mathbb{C}$ satisfies
`IsRayleighRelayChannel` whenever $0 < \lambda_{S,2} < \min(\lambda_{S,1}, \lambda_{1,2})$. -/
theorem isRayleighRelayChannel_canonical {«λS1» «λS2» «λ12» : ℝ} (hS2 : 0 < «λS2»)
    (hS1 : «λS2» < «λS1») (h12 : «λS2» < «λ12») :
    IsRayleighRelayChannel (canonicalRayleighChannel «λS1» «λS2» «λ12»)
      (canonicalRayleighMeasure «λS1» «λS2» «λ12») := by
  let μ := canonicalRayleighMeasure «λS1» «λS2» «λ12»
  have hmap0 : μ.map (fun ω : ℂ × ℂ × ℂ ↦ ω.1) = complexCircularGaussian «λS1» := by
    simp [μ, canonicalRayleighMeasure_def]
  have hmap23 : μ.map (fun ω : ℂ × ℂ × ℂ ↦ ω.2) =
      (complexCircularGaussian «λS2»).prod (complexCircularGaussian «λ12») := by
    simp [μ, canonicalRayleighMeasure_def]
  have hmap1 : μ.map (fun ω : ℂ × ℂ × ℂ ↦ ω.2.1) = complexCircularGaussian «λS2» := by
    have hcomp : (fun ω : ℂ × ℂ × ℂ ↦ ω.2.1) = Prod.fst ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmap23, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hmap2 : μ.map (fun ω : ℂ × ℂ × ℂ ↦ ω.2.2) = complexCircularGaussian «λ12» := by
    have hcomp : (fun ω : ℂ × ℂ × ℂ ↦ ω.2.2) = Prod.snd ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmap23, Measure.map_snd_prod,
      measure_univ, one_smul]
  refine ⟨hS2, hS1, h12, ?_, ?_, ?_, ?_⟩
  · exact (hasLaw_norm_sq_complexCircularGaussian (hS2.trans hS1)).comp
      (ProbabilityTheory.HasLaw.mk measurable_fst.aemeasurable hmap0)
  · exact (hasLaw_norm_sq_complexCircularGaussian hS2).comp
      (ProbabilityTheory.HasLaw.mk (measurable_fst.comp measurable_snd).aemeasurable hmap1)
  · exact (hasLaw_norm_sq_complexCircularGaussian (hS2.trans h12)).comp
      (ProbabilityTheory.HasLaw.mk (measurable_snd.comp measurable_snd).aemeasurable hmap2)
  · have hcoord : ∀ i : Fin 3,
        Measurable (channelTuple (canonicalRayleighChannel «λS1» «λS2» «λ12») i) := by
      intro i
      fin_cases i
      · exact measurable_fst
      · exact measurable_fst.comp measurable_snd
      · exact measurable_snd.comp measurable_snd
    refine (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
      fun i ↦ (hcoord i).aemeasurable).2 ?_
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hmeas : Measurable (fun ω (i : Fin 3) ↦
        channelTuple (canonicalRayleighChannel «λS1» «λS2» «λ12») i ω) :=
      measurable_pi_iff.2 hcoord
    have hpre : (fun ω (i : Fin 3) ↦
        channelTuple (canonicalRayleighChannel «λS1» «λS2» «λ12») i ω) ⁻¹' (Set.univ.pi s) =
        (s 0) ×ˢ ((s 1) ×ˢ (s 2)) := by
      ext ⟨x, y, z⟩
      simp [canonicalRayleighChannel, Fin.forall_fin_succ]
    rw [Fin.prod_univ_three, channelTuple_zero, channelTuple_one, channelTuple_two,
      Measure.map_apply hmeas (MeasurableSet.univ_pi hs), hpre]
    simp only [canonicalRayleighChannel]
    rw [Measure.map_apply (by fun_prop) (hs 0), Measure.map_apply (by fun_prop) (hs 1),
      Measure.map_apply (by fun_prop) (hs 2)]
    rw [canonicalRayleighMeasure_def, Measure.prod_prod, Measure.prod_prod]
    rw [← Measure.map_apply (by fun_prop) (hs 0), ← Measure.map_apply (by fun_prop) (hs 1),
      ← Measure.map_apply (by fun_prop) (hs 2)]
    change complexCircularGaussian «λS1» (s 0) *
        (complexCircularGaussian «λS2» (s 1) * complexCircularGaussian «λ12» (s 2)) =
      μ.map (fun ω : ℂ × ℂ × ℂ ↦ ω.1) (s 0) *
        μ.map (fun ω : ℂ × ℂ × ℂ ↦ ω.2.1) (s 1) *
        μ.map (fun ω : ℂ × ℂ × ℂ ↦ ω.2.2) (s 2)
    rw [hmap0, hmap1, hmap2, mul_assoc]

/-- Concrete benchmark channel with normalized distances $d_{S,1} = 3/5$, $d_{S,2} = 1$,
$d_{1,2} = 2/5$, and path-loss exponent $v = 2$. -/
noncomputable def paperBenchmarkChannel : RayleighRelayChannel (ℂ × ℂ × ℂ) :=
  canonicalRayleighChannel (pathLossVariance (3 / 5) 2) (pathLossVariance 1 2)
    (pathLossVariance (2 / 5) 2)

/-- Proof that `paperBenchmarkChannel` is a valid Rayleigh relay channel under the canonical
product complex Gaussian measure. -/
instance isRayleighRelayChannel_paperBenchmark :
    IsRayleighRelayChannel paperBenchmarkChannel
      (canonicalRayleighMeasure (pathLossVariance (3 / 5) 2) (pathLossVariance 1 2)
        (pathLossVariance (2 / 5) 2)) :=
  isRayleighRelayChannel_canonical
    (pathLossVariance_pos zero_lt_one 2)
    (pathLossVariance_lt_of_lt (by norm_num) (by norm_num) (by norm_num))
    (pathLossVariance_lt_of_lt (by norm_num) (by norm_num) (by norm_num))

/-! ### NOMA Power Allocation -/

/-- Downlink NOMA power allocation factor $p_N$ for the near user $UE_1$. -/
noncomputable def nomaPowerNear (Rth1 Rth2 : ℝ) : ℝ :=
  (2 ^ (2 * Rth1) - 1) / (2 ^ (2 * Rth1 + 2 * Rth2) - 1)

/-- Downlink NOMA power allocation factor $p_F = 1 - p_N$ for the far user $UE_2$. -/
noncomputable def nomaPowerFar (Rth1 Rth2 : ℝ) : ℝ :=
  1 - nomaPowerNear Rth1 Rth2

/-- Definitional equation for `nomaPowerNear`. -/
theorem nomaPowerNear_def (Rth1 Rth2 : ℝ) :
    nomaPowerNear Rth1 Rth2 = (2 ^ (2 * Rth1) - 1) / (2 ^ (2 * Rth1 + 2 * Rth2) - 1) := rfl

/-- Simplification rule for `nomaPowerNear`. -/
@[simp, grind =]
theorem nomaPowerNear_apply (Rth1 Rth2 : ℝ) :
    nomaPowerNear Rth1 Rth2 = (2 ^ (2 * Rth1) - 1) / (2 ^ (2 * Rth1 + 2 * Rth2) - 1) := rfl

/-- Definitional equation for `nomaPowerFar`. -/
theorem nomaPowerFar_def (Rth1 Rth2 : ℝ) :
    nomaPowerFar Rth1 Rth2 = 1 - nomaPowerNear Rth1 Rth2 := rfl

/-- Simplification rule for `nomaPowerFar`. -/
@[simp, grind =]
theorem nomaPowerFar_apply (Rth1 Rth2 : ℝ) :
    nomaPowerFar Rth1 Rth2 = 1 - nomaPowerNear Rth1 Rth2 := rfl

/-- The NOMA power allocation coefficients sum to unity: $p_N + p_F = 1$. -/
theorem nomaPowerNear_add_nomaPowerFar (Rth1 Rth2 : ℝ) :
    nomaPowerNear Rth1 Rth2 + nomaPowerFar Rth1 Rth2 = 1 := by
  simp only [nomaPowerNear_apply, nomaPowerFar_apply]
  ring

private lemma rpow_two_gt_one {x : ℝ} (hx : 0 < x) : (1 : ℝ) < 2 ^ x :=
  Real.one_lt_rpow (by norm_num) hx

/-- For positive target rates $R_{\mathrm{th},1}, R_{\mathrm{th},2} > 0$, we have $p_N > 0$. -/
theorem nomaPowerNear_pos {Rth1 Rth2 : ℝ} (h1 : 0 < Rth1) (h2 : 0 < Rth2) :
    0 < nomaPowerNear Rth1 Rth2 := by
  simp only [nomaPowerNear_apply]
  have ha : (1 : ℝ) < 2 ^ (2 * Rth1) := rpow_two_gt_one (by linarith)
  have hab : (1 : ℝ) < 2 ^ (2 * Rth1 + 2 * Rth2) := rpow_two_gt_one (by linarith)
  exact div_pos (sub_pos.mpr ha) (sub_pos.mpr hab)

/-- For positive target rates $R_{\mathrm{th},1}, R_{\mathrm{th},2} > 0$, we have $p_N < 1$. -/
theorem nomaPowerNear_lt_one {Rth1 Rth2 : ℝ} (h1 : 0 < Rth1) (h2 : 0 < Rth2) :
    nomaPowerNear Rth1 Rth2 < 1 := by
  simp only [nomaPowerNear_apply]
  have hab : (1 : ℝ) < 2 ^ (2 * Rth1 + 2 * Rth2) := rpow_two_gt_one (by linarith)
  have hlt : (2 : ℝ) ^ (2 * Rth1) < 2 ^ (2 * Rth1 + 2 * Rth2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  rw [div_lt_one (sub_pos.mpr hab)]
  linarith

/-- Closed-form expression for $p_F$ when $R_{\mathrm{th},1}, R_{\mathrm{th},2} > 0$. -/
theorem nomaPowerFar_eq {Rth1 Rth2 : ℝ} (h1 : 0 < Rth1) (h2 : 0 < Rth2) :
    nomaPowerFar Rth1 Rth2 =
      2 ^ (2 * Rth1) * (2 ^ (2 * Rth2) - 1) / (2 ^ (2 * Rth1 + 2 * Rth2) - 1) := by
  have hab : (2 : ℝ) ^ (2 * Rth1 + 2 * Rth2) - 1 ≠ 0 :=
    (sub_pos.mpr (rpow_two_gt_one (by linarith))).ne'
  have hadd : (2 : ℝ) ^ (2 * Rth1 + 2 * Rth2) = 2 ^ (2 * Rth1) * 2 ^ (2 * Rth2) :=
    Real.rpow_add (by norm_num) (2 * Rth1) (2 * Rth2)
  simp only [nomaPowerFar_apply, nomaPowerNear_apply]
  rw [hadd]
  have hab' : (2 : ℝ) ^ (2 * Rth1) * 2 ^ (2 * Rth2) - 1 ≠ 0 := by rwa [← hadd]
  field_simp [hab']
  ring

/-- For positive target rates $R_{\mathrm{th},1}, R_{\mathrm{th},2} > 0$, we have $p_F > 0$. -/
theorem nomaPowerFar_pos {Rth1 Rth2 : ℝ} (h1 : 0 < Rth1) (h2 : 0 < Rth2) :
    0 < nomaPowerFar Rth1 Rth2 := by
  simp only [nomaPowerFar_apply, sub_pos]
  exact nomaPowerNear_lt_one h1 h2

/-- For positive target rates $R_{\mathrm{th},1}, R_{\mathrm{th},2} > 0$, we have $p_F < 1$. -/
theorem nomaPowerFar_lt_one {Rth1 Rth2 : ℝ} (h1 : 0 < Rth1) (h2 : 0 < Rth2) :
    nomaPowerFar Rth1 Rth2 < 1 := by
  simp only [nomaPowerFar_apply, sub_lt_self_iff]
  exact nomaPowerNear_pos h1 h2

/-- Characterization of $p_N < p_F$ in terms of target rates
$R_{\mathrm{th},1}, R_{\mathrm{th},2} > 0$. -/
theorem nomaPowerNear_lt_nomaPowerFar_iff {Rth1 Rth2 : ℝ} (h1 : 0 < Rth1) (h2 : 0 < Rth2) :
    nomaPowerNear Rth1 Rth2 < nomaPowerFar Rth1 Rth2 ↔
      (2 : ℝ) ^ (2 * Rth1 + 1) < (2 : ℝ) ^ (2 * Rth1 + 2 * Rth2) + 1 := by
  have hden : (0 : ℝ) < 2 ^ (2 * Rth1 + 2 * Rth2) - 1 :=
    sub_pos.mpr (rpow_two_gt_one (by linarith))
  have hmul : (2 : ℝ) ^ (2 * Rth1 + 1) = 2 * 2 ^ (2 * Rth1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    ring
  simp only [nomaPowerFar_apply, nomaPowerNear_apply]
  rw [lt_sub_iff_add_lt, ← two_mul, mul_div_assoc', div_lt_one hden, mul_sub, mul_one, ← hmul]
  constructor <;> intro h <;> linarith

/-- For equal positive target rates $R_{\mathrm{th},1} = R_{\mathrm{th},2} = R > 0$, the near-user
power factor is strictly smaller than the far-user power factor: $p_N < p_F$. -/
theorem nomaPowerNear_lt_nomaPowerFar_of_eq {R : ℝ} (hR : 0 < R) :
    nomaPowerNear R R < nomaPowerFar R R := by
  rw [nomaPowerNear_lt_nomaPowerFar_iff hR hR]
  have ha : (1 : ℝ) < 2 ^ (2 * R) := rpow_two_gt_one (by linarith)
  have h1 : (2 : ℝ) ^ (2 * R + 1) = 2 * 2 ^ (2 * R) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    ring
  have h2 : (2 : ℝ) ^ (2 * R + 2 * R) = 2 ^ (2 * R) * 2 ^ (2 * R) :=
    Real.rpow_add (by norm_num) (2 * R) (2 * R)
  rw [h1, h2]
  nlinarith

/-! ### System Configuration and Admissibility -/

/-- Parameter record for the downlink CNOMA-IHS system. -/
@[ext]
structure SwiptNomaConfig where
  /-- Total base-station transmit power $P$. -/
  power : ℝ
  /-- Additive white Gaussian noise variance $\sigma^2$. -/
  noiseVar : ℝ
  /-- Target data rate $R_{\mathrm{th},1}$ of the near user $UE_1$. -/
  rateTarget1 : ℝ
  /-- Target data rate $R_{\mathrm{th},2}$ of the far user $UE_2$. -/
  rateTarget2 : ℝ
  /-- Time-switching fraction $\theta \in (0, 1)$ for phase-1 energy harvesting. -/
  tsRatio : ℝ
  /-- Power-splitting fraction $\delta \in (0, 1)$ for phase-1 energy harvesting at $UE_1$. -/
  psRatio : ℝ
  /-- Energy conversion efficiency $\eta \in (0, 1]$ of the energy-harvesting circuitry. -/
  ehEff : ℝ
  /-- Residual interference factor $\beta \in [0, 1]$ from imperfect SIC at $UE_1$. -/
  sicFactor : ℝ
  /-- Total block duration $T > 0$ for one complete downlink transmission. -/
  blockTime : ℝ

/-- Admissibility predicate for a downlink CNOMA-IHS system configuration. -/
class IsAdmissibleSwiptNoma (cfg : SwiptNomaConfig) : Prop where
  /-- Positivity of total transmit power $P > 0$. -/
  power_pos : 0 < cfg.power
  /-- Positivity of noise variance $\sigma^2 > 0$. -/
  noiseVar_pos : 0 < cfg.noiseVar
  /-- Positivity of near-user target rate $R_{\mathrm{th},1} > 0$. -/
  rateTarget1_pos : 0 < cfg.rateTarget1
  /-- Positivity of far-user target rate $R_{\mathrm{th},2} > 0$. -/
  rateTarget2_pos : 0 < cfg.rateTarget2
  /-- Positivity of time-switching fraction $\theta > 0$. -/
  tsRatio_pos : 0 < cfg.tsRatio
  /-- Upper bound on time-switching fraction $\theta < 1$. -/
  tsRatio_lt_one : cfg.tsRatio < 1
  /-- Positivity of power-splitting fraction $\delta > 0$. -/
  psRatio_pos : 0 < cfg.psRatio
  /-- Upper bound on power-splitting fraction $\delta < 1$. -/
  psRatio_lt_one : cfg.psRatio < 1
  /-- Positivity of energy conversion efficiency $\eta > 0$. -/
  ehEff_pos : 0 < cfg.ehEff
  /-- Upper bound on energy conversion efficiency $\eta \le 1$. -/
  ehEff_le_one : cfg.ehEff ≤ 1
  /-- Nonnegativity of residual SIC factor $\beta \ge 0$. -/
  sicFactor_nonneg : 0 ≤ cfg.sicFactor
  /-- Upper bound on residual SIC factor $\beta \le 1$. -/
  sicFactor_le_one : cfg.sicFactor ≤ 1
  /-- Positivity of total block duration $T > 0$. -/
  blockTime_pos : 0 < cfg.blockTime

private lemma isAdmissibleSwiptNoma_benchmark_aux {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    IsAdmissibleSwiptNoma
      { power := (10 : ℝ) ^ (3 / 2 : ℝ)
        noiseVar := 1
        rateTarget1 := 3 / 10
        rateTarget2 := 3 / 10
        tsRatio := 2 / 5
        psRatio := 2 / 5
        ehEff := 1
        sicFactor := β
        blockTime := 1 } where
  power_pos := Real.rpow_pos_of_pos (by norm_num) (3 / 2)
  noiseVar_pos := by norm_num
  rateTarget1_pos := by norm_num
  rateTarget2_pos := by norm_num
  tsRatio_pos := by norm_num
  tsRatio_lt_one := by norm_num
  psRatio_pos := by norm_num
  psRatio_lt_one := by norm_num
  ehEff_pos := by norm_num
  ehEff_le_one := by norm_num
  sicFactor_nonneg := hβ0
  sicFactor_le_one := hβ1
  blockTime_pos := by norm_num

/-- Benchmark configuration with imperfect SIC ($\beta = 1$), $\rho = 15\text{ dB}$,
$R_{\mathrm{th},1} = R_{\mathrm{th},2} = 0.3$, $\theta = \delta = 0.4$, $\eta = 1$, and $T = 1$. -/
noncomputable def paperBenchmarkConfig : SwiptNomaConfig where
  power := (10 : ℝ) ^ (3 / 2 : ℝ)
  noiseVar := 1
  rateTarget1 := 3 / 10
  rateTarget2 := 3 / 10
  tsRatio := 2 / 5
  psRatio := 2 / 5
  ehEff := 1
  sicFactor := 1
  blockTime := 1

/-- Admissibility instance for `paperBenchmarkConfig`. -/
instance isAdmissibleSwiptNoma_paperBenchmark :
    IsAdmissibleSwiptNoma paperBenchmarkConfig :=
  isAdmissibleSwiptNoma_benchmark_aux zero_le_one le_rfl

/-- Benchmark configuration specialized to perfect SIC ($\beta = 0$). -/
noncomputable def paperBenchmarkPerfectSicConfig : SwiptNomaConfig where
  power := (10 : ℝ) ^ (3 / 2 : ℝ)
  noiseVar := 1
  rateTarget1 := 3 / 10
  rateTarget2 := 3 / 10
  tsRatio := 2 / 5
  psRatio := 2 / 5
  ehEff := 1
  sicFactor := 0
  blockTime := 1

/-- Admissibility instance for `paperBenchmarkPerfectSicConfig`. -/
instance isAdmissibleSwiptNoma_paperBenchmarkPerfectSic :
    IsAdmissibleSwiptNoma paperBenchmarkPerfectSicConfig :=
  isAdmissibleSwiptNoma_benchmark_aux le_rfl zero_le_one

end Papers.arxiv_2106_10799
