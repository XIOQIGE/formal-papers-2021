module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piergiacomo Sabino, "Normal Tempered Stable Processes and the Pricing of Energy Derivatives",
arXiv:2105.03071 (v1), https://arxiv.org/abs/2105.03071. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.BrownianMotion.WienerHopf
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.LevyProcess.SelfDecomposable
public import Papers.arxiv_2105_03071.OrnsteinUhlenbeckCharFun

import PaperLib.Probability.LevyProcess.SubordinatorFourier
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Independence.ConvolutionPower

/-!
# Self-Decomposability, Infinite Divisibility, and OU Processes (`arXiv:2105.03071`)

Lean 4 formalization of the self-decomposability and infinite-divisibility theory in Section 2.3
of Piergiacomo Sabino, *Normal Tempered Stable Processes and the Pricing
of Energy Derivatives* (`arXiv:2105.03071v1`, <https://arxiv.org/abs/2105.03071>), re-exporting
`Papers.arxiv_2105_03071.OrnsteinUhlenbeckPathwise` and
`Papers.arxiv_2105_03071.OrnsteinUhlenbeckCharFun`:
1. **Self-decomposability and stationary OU invariant laws**: random-variable characterization of
   canonical `ProbabilityTheory.IsSelfDecomposable` (`isSelfDecomposable_iff_exists_indep`),
   stationarity equivalence (`isStationaryLaw_ouProcess_iff`), $a$-remainder identification
   (`isARemainder_stationary_ouProcess`, `charFun_stationary_ouProcess_eq_mul_ouIntegralProcess`,
   `isSelfDecomposable_of_stationary_ouProcess`), and Gaussian self-decomposability
   (`isSelfDecomposable_gaussianReal`, `isSelfDecomposable_gaussianReal_zero_one`).
2. **Infinite divisibility of Lévy-driven OU stochastic convolutions**: `IsInfinitelyDivisible`
   for `P.map (L s)` of any Lévy process `L` (`isInfinitelyDivisible_levyProcess`) and for
   `P.map (ouIntegralProcess b L t)` (`isInfinitelyDivisible_ouIntegralProcess`,
   `isInfinitelyDivisible_aRemainder_of_stationary_ouProcess`,
   `isInfinitelyDivisible_ouIntegralProcess_unitPoissonProcess`).
3. **Witnesses and source erratum**: stationary Gaussian OU witness
   (`exists_stationary_ouProcess_gaussian`), unit-Poisson OU characteristic functions and
   non-triviality, and disproofs showing `ouIntegralProcess 1 unitPoissonProcess` neither has
   stationary increments (`not_isLevyProcess_ouIntegralProcess_unitPoissonProcess`) nor
   independent increments (`not_hasIndepIncrements_ouIntegralProcess_unitPoissonProcess`).

## Main declarations

* `Papers.arxiv_2105_03071.isSelfDecomposable_iff_exists_indep`,
  `Papers.arxiv_2105_03071.isStationaryLaw_ouProcess_iff`,
  `Papers.arxiv_2105_03071.isARemainder_stationary_ouProcess`,
  `Papers.arxiv_2105_03071.charFun_stationary_ouProcess_eq_mul_ouIntegralProcess`,
  `Papers.arxiv_2105_03071.isSelfDecomposable_of_stationary_ouProcess`,
  `Papers.arxiv_2105_03071.isSelfDecomposable_gaussianReal`,
  `Papers.arxiv_2105_03071.isSelfDecomposable_gaussianReal_zero_one`.
* `Papers.arxiv_2105_03071.isInfinitelyDivisible_levyProcess`,
  `Papers.arxiv_2105_03071.isInfinitelyDivisible_ouIntegralProcess`,
  `Papers.arxiv_2105_03071.isInfinitelyDivisible_aRemainder_of_stationary_ouProcess`,
  `Papers.arxiv_2105_03071.isInfinitelyDivisible_ouIntegralProcess_unitPoissonProcess`.
* `Papers.arxiv_2105_03071.exists_stationary_ouProcess_gaussian`,
  `Papers.arxiv_2105_03071.charFun_unitPoissonProcess`,
  `Papers.arxiv_2105_03071.charFun_ouIntegralProcess_unitPoissonProcess`,
  `Papers.arxiv_2105_03071.charFun_ouProcess_unitPoissonProcess`,
  `Papers.arxiv_2105_03071.exists_ouProcess_unitPoissonProcess_nontrivial`,
  `Papers.arxiv_2105_03071.not_isLevyProcess_ouIntegralProcess_unitPoissonProcess`,
  `Papers.arxiv_2105_03071.not_hasIndepIncrements_ouIntegralProcess_unitPoissonProcess`.

## Source correspondence

`arXiv:2105.03071v1` (`Sabino_NCTS.tex`, Section 2.3 `\label{sub:sec:ou:ts}`, lines 363–420):
`\label{aremchf}`, and the stationarity/$a$-remainder/infinite-divisibility
statements on lines 376–406.

## Formalization Notes

* `Sabino_NCTS.tex:384` (`arXiv:2105.03071v1`) states: *"We remark that the process $Z(\cdot)$
  is not a Lévy process, but rather an additive process."* In Lévy-process theory (Sato, Chapter 9),
  an additive process must have independent increments (`HasIndepIncrements`). For any `b > 0`
  and non-degenerate background driving Lévy process `L`, the identity
  `Z(t) - Z(s) = (exp(-b * (t - s)) - 1) * Z(s) + ouIncrement b L s t` couples `Z(t) - Z(s)`
  linearly to `Z(s) = Z(s) - Z(0)`. Thus `Z` does not have independent increments either, proved
  explicitly for the unit-Poisson driver in
  `not_hasIndepIncrements_ouIntegralProcess_unitPoissonProcess`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2105_03071

private lemma charFun_map_eq_integral_cexp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hXm : Measurable X) (u : ℝ) :
    charFun (P.map X) u = ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (X ω : ℂ)) ∂P := by
  rw [charFun_apply_real, integral_map hXm.aemeasurable (by fun_prop)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ congr_arg Complex.exp (by ring))

private lemma tendsto_integral_exp_I_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {Z₀ : Ω → ℝ}
    (hZm : ∀ n, Measurable (Z n)) (hZlim : ∀ ω, Tendsto (fun n ↦ Z n ω) atTop (𝓝 (Z₀ ω)))
    (u : ℝ) :
    Tendsto (fun n ↦ ∫ ω, Complex.exp (Complex.I * (u : ℂ) * (Z n ω : ℂ)) ∂P) atTop
      (𝓝 (∫ ω, Complex.exp (Complex.I * (u : ℂ) * (Z₀ ω : ℂ)) ∂P)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (hZm n)))).aestronglyMeasurable)
    (integrable_const 1)
    (fun n ↦ ae_of_all _ fun ω ↦ by
      rw [show Complex.I * (u : ℂ) * (Z n ω : ℂ) = ((u * Z n ω : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I])
    (ae_of_all _ fun ω ↦ Complex.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hZlim ω))))

/-! ### 1. Self-Decomposability and Stationary OU Laws -/

section SelfDecomposability

/-- Random-variable decomposition characterization of `ProbabilityTheory.IsSelfDecomposable`:
`μ` is self-decomposable if and only if for every `a ∈ (0, 1)`, there exist independent random
variables `Y ~ μ` and `Z` on some probability space such that `a * Y + Z ~ μ`. -/
theorem isSelfDecomposable_iff_exists_indep (μ : Measure ℝ) :
    IsSelfDecomposable μ ↔
      ∀ a ∈ Set.Ioo (0 : ℝ) 1,
        ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (Y Z : Ω' → ℝ),
          IsProbabilityMeasure P' ∧ IndepFun Y Z P' ∧ HasLaw Y μ P' ∧ Measurable Z ∧
            HasLaw (fun ω ↦ a * Y ω + Z ω) μ P' := by
  rw [isSelfDecomposable_iff]
  constructor
  · rintro ⟨hμ, hsd⟩ a ha
    obtain ⟨ν, hν⟩ := hsd a ha.1 ha.2
    have hν_prob := hν.isProbabilityMeasure_remainder
    have hprob_sum : IsProbabilityMeasure (Measure.map (fun p : ℝ × ℝ ↦ a * p.1 + p.2)
        (μ.prod ν)) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        a * p.1 + p.2).aemeasurable).mpr inferInstance
    refine ⟨ℝ × ℝ, inferInstance, μ.prod ν, Prod.fst, Prod.snd, inferInstance,
      indepFun_prod measurable_id measurable_id,
      ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod, hν_prob.measure_univ]⟩,
      measurable_snd,
      ⟨(by fun_prop : Measurable fun p : ℝ × ℝ ↦ a * p.1 + p.2).aemeasurable,
        Measure.ext_of_charFun (funext fun u ↦ ?_)⟩⟩
    have hind : IndepFun (fun p : ℝ × ℝ ↦ a * p.1) Prod.snd (μ.prod ν) :=
      (indepFun_prod measurable_id measurable_id).comp (measurable_const_mul a) measurable_id
    have h1 : charFun (Measure.map (fun x : ℝ ↦ a * x) μ) u = charFun μ (a * u) := by
      simpa [Measure.map_id] using charFun_map_mul_comp (μ := μ) measurable_id.aemeasurable a u
    rw [hind.charFun_map_fun_add_eq_mul (by fun_prop) measurable_snd.aemeasurable, Pi.mul_apply,
      show (fun p : ℝ × ℝ ↦ a * p.1) = (fun x : ℝ ↦ a * x) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_const_mul a) measurable_fst, Measure.map_fst_prod,
      Measure.map_snd_prod, hν_prob.measure_univ, hμ.measure_univ, one_smul, one_smul, h1]
    exact (hν.charFun_eq u).symm
  · intro h
    obtain ⟨Ω₀, mΩ₀, P₀, Y₀, Z₀, hP₀, _, hY₀, _, _⟩ := h (1 / 2) ⟨by norm_num, by norm_num⟩
    have hμ : IsProbabilityMeasure μ := by
      rw [← hY₀.map_eq]; exact (Measure.isProbabilityMeasure_map_iff hY₀.aemeasurable).mpr hP₀
    refine ⟨hμ, fun a ha0 ha1 ↦ ?_⟩
    obtain ⟨Ω', mΩ', P', Y, Z, hP', hind, hY, hZm, hYZ⟩ := h a ⟨ha0, ha1⟩
    have hprob_Z : IsProbabilityMeasure (P'.map Z) :=
      (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).mpr hP'
    refine ⟨P'.map Z, (isARemainder_iff_charFun a).mpr fun u ↦ ?_⟩
    have hind' : IndepFun (fun ω ↦ a * Y ω) Z P' :=
      hind.comp (measurable_const_mul a) measurable_id
    have hadd := congr_fun (hind'.charFun_map_fun_add_eq_mul
      (hY.aemeasurable.const_mul a) hZm.aemeasurable) u
    rw [Pi.mul_apply, charFun_map_mul_comp hY.aemeasurable a u, hY.map_eq, hYZ.map_eq] at hadd
    exact hadd

/-- Stationarity criterion for Lévy-driven OU processes: when `X₀` is independent of `L` with law
`μ`, `ouProcess b X₀ L` has invariant marginal law `μ` for all `t ≥ 0` if and only if
`charFun μ u = charFun μ (u * exp(-b * t)) * charFun (Measure.map (ouIntegralProcess b L t) P) u`
for all `t ≥ 0` and `u : ℝ`. -/
theorem isStationaryLaw_ouProcess_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (b : ℝ) {X₀ : Ω → ℝ} {L : ℝ → Ω → ℝ} {μ : Measure ℝ}
    (hL : IsLevyProcess P L) (hX₀ : Measurable X₀)
    (hind₀ : IndepFun X₀ (fun ω (u : ℝ≥0) ↦ L u ω) P) (hμ : HasLaw X₀ μ P) :
    (∀ t : ℝ, 0 ≤ t → Measure.map (ouProcess b X₀ L t) P = μ) ↔
      ∀ t : ℝ, 0 ≤ t → ∀ u : ℝ,
        charFun μ u =
          charFun μ (u * Real.exp (-b * t)) *
            charFun (Measure.map (ouIntegralProcess b L t) P) u := by
  have hP := hL.isProbabilityMeasure
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [← hμ.map_eq]; exact (Measure.isProbabilityMeasure_map_iff hμ.aemeasurable).mpr hP
  constructor
  · intro hstat t ht u
    have h1 := charFun_ouProcess_map_of_indep b hL hX₀ hind₀ ht u
    rwa [hstat t ht, hμ.map_eq] at h1
  · intro hcf t ht
    have hprob_t : IsProbabilityMeasure (Measure.map (ouProcess b X₀ L t) P) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_ouProcess b hX₀ hL ht).aemeasurable).mpr hP
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    rw [charFun_ouProcess_map_of_indep b hL hX₀ hind₀ ht u, hμ.map_eq, ← hcf t ht u]

/-- For `0 < b` and any invariant law `μ` of `ouProcess b X₀ L`, the stochastic convolution law
`Measure.map (ouIntegralProcess b L (-Real.log a / b)) P` is an `a`-remainder of `μ` for every
`a ∈ (0, 1)`. -/
theorem isARemainder_stationary_ouProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {b : ℝ} (hb : 0 < b) {X₀ : Ω → ℝ} {L : ℝ → Ω → ℝ} {μ : Measure ℝ}
    (hL : IsLevyProcess P L) (hX₀ : Measurable X₀)
    (hind₀ : IndepFun X₀ (fun ω (u : ℝ≥0) ↦ L u ω) P) (hμ : HasLaw X₀ μ P)
    (hstat : ∀ t : ℝ, 0 ≤ t → Measure.map (ouProcess b X₀ L t) P = μ)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsARemainder μ (Measure.map (ouIntegralProcess b L (-Real.log a / b)) P) a := by
  have hP := hL.isProbabilityMeasure
  have hμ_prob : IsProbabilityMeasure μ := by
    rw [← hμ.map_eq]; exact (Measure.isProbabilityMeasure_map_iff hμ.aemeasurable).mpr hP
  let t : ℝ := -Real.log a / b
  have ht : 0 ≤ t := div_nonneg (neg_nonneg.mpr (Real.log_nonpos ha.1.le ha.2.le)) hb.le
  have hprob_rem : IsProbabilityMeasure (Measure.map (ouIntegralProcess b L t) P) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_ouIntegralProcess b hL ht).aemeasurable).mpr hP
  have hexp : Real.exp (-b * t) = a := by
    have hb_ne : b ≠ 0 := hb.ne'
    have hbt : -b * t = Real.log a := by dsimp [t]; field_simp [hb_ne]
    rw [hbt, Real.exp_log ha.1]
  refine (isARemainder_iff_charFun a).mpr fun u ↦ ?_
  have hcf := (isStationaryLaw_ouProcess_iff b hL hX₀ hind₀ hμ).mp hstat t ht u
  rwa [hexp, mul_comm u a] at hcf

/-- Characteristic-function factorization for the `a`-remainder of a stationary OU invariant law:
for `0 < b` and `a ∈ (0, 1)`, `Measure.map (ouIntegralProcess b L (-Real.log a / b)) P` is a
probability measure satisfying
`charFun μ u = charFun μ (a * u) * charFun (P.map (Z (-log a / b))) u`. -/
theorem charFun_stationary_ouProcess_eq_mul_ouIntegralProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {b : ℝ} (hb : 0 < b) {X₀ : Ω → ℝ} {L : ℝ → Ω → ℝ} {μ : Measure ℝ}
    (hL : IsLevyProcess P L) (hX₀ : Measurable X₀)
    (hind₀ : IndepFun X₀ (fun ω (u : ℝ≥0) ↦ L u ω) P) (hμ : HasLaw X₀ μ P)
    (hstat : ∀ t : ℝ, 0 ≤ t → Measure.map (ouProcess b X₀ L t) P = μ)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsProbabilityMeasure (Measure.map (ouIntegralProcess b L (-Real.log a / b)) P) ∧
      ∀ u : ℝ,
        charFun μ u =
          charFun μ (a * u) *
            charFun (Measure.map (ouIntegralProcess b L (-Real.log a / b)) P) u := by
  have hrem := isARemainder_stationary_ouProcess hb hL hX₀ hind₀ hμ hstat ha
  exact ⟨hrem.isProbabilityMeasure_remainder, fun u ↦ hrem.charFun_eq u⟩

/-- Every invariant law `μ` of a Lévy-driven Ornstein–Uhlenbeck process `ouProcess b` (`0 < b`) is
self-decomposable (`ProbabilityTheory.IsSelfDecomposable μ`). -/
theorem isSelfDecomposable_of_stationary_ouProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {b : ℝ} (hb : 0 < b) {X₀ : Ω → ℝ} {L : ℝ → Ω → ℝ} {μ : Measure ℝ}
    (hL : IsLevyProcess P L) (hX₀ : Measurable X₀)
    (hind₀ : IndepFun X₀ (fun ω (u : ℝ≥0) ↦ L u ω) P) (hμ : HasLaw X₀ μ P)
    (hstat : ∀ t : ℝ, 0 ≤ t → Measure.map (ouProcess b X₀ L t) P = μ) :
    IsSelfDecomposable μ := by
  have hP := hL.isProbabilityMeasure
  have hprob : IsProbabilityMeasure μ := by
    rw [← hμ.map_eq]; exact (Measure.isProbabilityMeasure_map_iff hμ.aemeasurable).mpr hP
  exact ⟨hprob, fun a ha0 ha1 ↦ ⟨Measure.map (ouIntegralProcess b L (-Real.log a / b)) P,
    isARemainder_stationary_ouProcess hb hL hX₀ hind₀ hμ hstat ⟨ha0, ha1⟩⟩⟩

/-- Every real Gaussian measure `gaussianReal m v` is self-decomposable. -/
theorem isSelfDecomposable_gaussianReal (m : ℝ) (v : ℝ≥0) :
    IsSelfDecomposable (gaussianReal m v) := by
  refine ⟨inferInstance, fun a ha0 ha1 ↦ ?_⟩
  have ha2 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha0, ha1]
  refine ⟨gaussianReal ((1 - a) * m) (Real.toNNReal ((1 - a ^ 2) * v)),
    (isARemainder_iff_charFun a).mpr fun u ↦ ?_⟩
  simp only [charFun_gaussianReal, ← Complex.exp_add]
  congr 1; rw [Real.coe_toNNReal _ (mul_nonneg ha2 v.coe_nonneg)]; push_cast; ring

/-- Concrete non-vacuity witness: the standard normal law `gaussianReal 0 1` is self-decomposable.
-/
theorem isSelfDecomposable_gaussianReal_zero_one :
    IsSelfDecomposable (gaussianReal 0 1) :=
  isSelfDecomposable_gaussianReal 0 1

end SelfDecomposability

/-! ### 2. Infinite Divisibility of Lévy-Driven OU Stochastic Convolutions -/

section InfiniteDivisibilityOU

private lemma isInfinitelyDivisible_const_mul {μ : Measure ℝ} (hμ : IsInfinitelyDivisible μ)
    (c : ℝ) : IsInfinitelyDivisible (μ.map (fun x : ℝ ↦ c * x)) := by
  let f : ℝ →+ ℝ :=
    { toFun := fun x ↦ c * x
      map_zero' := mul_zero c
      map_add' := mul_add c }
  exact hμ.map f (measurable_const_mul c)

private lemma isInfinitelyDivisible_finset_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι : Type*} (s : Finset ι) {X : ι → Ω → ℝ}
    (hind : iIndepFun X P) (hXm : ∀ i, Measurable (X i))
    (hID : ∀ i, IsInfinitelyDivisible (P.map (X i))) :
    IsInfinitelyDivisible (P.map (fun ω ↦ ∑ i ∈ s, X i ω)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa [Measure.map_const] using (isInfinitelyDivisible_dirac_zero (E := ℝ))
  | @insert a s ha ih =>
    have hind_as : IndepFun (X a) (fun ω ↦ ∑ i ∈ s, X i ω) P := by
      have h1 := hind.indepFun_finset {a} s (Finset.disjoint_singleton_left.mpr ha) hXm
      have h2 := h1.comp (_mγ := inferInstance) (_mγ' := inferInstance)
        (φ := fun v : ({a} : Finset ι) → ℝ ↦ v ⟨a, Finset.mem_singleton_self a⟩)
        (ψ := fun v : s → ℝ ↦ ∑ i : s, v i) (measurable_pi_apply _)
        (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
      exact h2.congr (.of_forall fun _ ↦ rfl)
        (.of_forall fun ω ↦ Finset.sum_coe_sort s (fun i ↦ X i ω))
    have hm_sum : Measurable (fun ω ↦ ∑ i ∈ s, X i ω) :=
      Finset.measurable_sum s fun i _ ↦ hXm i
    have hprob_a : IsProbabilityMeasure (P.map (X a)) :=
      (Measure.isProbabilityMeasure_map_iff (hXm a).aemeasurable).mpr inferInstance
    have hprob_s : IsProbabilityMeasure (P.map (fun ω ↦ ∑ i ∈ s, X i ω)) :=
      (Measure.isProbabilityMeasure_map_iff hm_sum.aemeasurable).mpr inferInstance
    have hprob_ins : IsProbabilityMeasure (P.map (fun ω ↦ ∑ i ∈ insert a s, X i ω)) :=
      (Measure.isProbabilityMeasure_map_iff
        (Finset.measurable_sum (insert a s) fun i _ ↦ hXm i).aemeasurable).mpr inferInstance
    have hmap_conv : P.map (fun ω ↦ ∑ i ∈ insert a s, X i ω) =
        P.map (X a) ∗ P.map (fun ω ↦ ∑ i ∈ s, X i ω) := by
      refine Measure.ext_of_charFun (funext fun u ↦ ?_)
      have hsum_eq : (fun ω ↦ ∑ i ∈ insert a s, X i ω) =
          fun ω ↦ X a ω + ∑ i ∈ s, X i ω :=
        funext fun ω ↦ Finset.sum_insert ha
      rw [hsum_eq, hind_as.charFun_map_fun_add_eq_mul (hXm a).aemeasurable hm_sum.aemeasurable,
        Pi.mul_apply, charFun_conv]
    rw [hmap_conv]
    exact (hID a).conv ih

/-- For any càdlàg Lévy process `L` on `ℝ` and `s ≥ 0`, the marginal distribution `P.map (L s)` is
infinitely divisible (`ProbabilityTheory.IsInfinitelyDivisible`). -/
theorem isInfinitelyDivisible_levyProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {s : ℝ} (hs : 0 ≤ s) :
    IsInfinitelyDivisible (Measure.map (L s) P) := by
  have hP := hL.isProbabilityMeasure
  refine ⟨(Measure.isProbabilityMeasure_map_iff (hL.measurable_eval hs).aemeasurable).mpr hP,
    fun k hk ↦ ?_⟩
  have hsk : 0 ≤ s / (k : ℝ) := div_nonneg hs (Nat.cast_nonneg k)
  let ν : Measure ℝ := Measure.map (L (s / (k : ℝ))) P
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hL.measurable_eval hsk).aemeasurable).mpr hP
  refine ⟨ν, hν_prob, ?_⟩
  let g : ℕ → ℝ≥0 := fun i ↦ ⟨(i : ℝ) * (s / (k : ℝ)), by positivity⟩
  have hg_mono : Monotone g := fun i j hij ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hsk
  let δ : Fin k → Ω → ℝ := fun i ω ↦ L (g i.succ : ℝ) ω - L (g i.castSucc : ℝ) ω
  have hδ_ind : iIndepFun δ P :=
    hL.hasIndepIncrements k (fun i : Fin (k + 1) ↦ g i) (fun _ _ hij ↦ hg_mono hij)
  have hδ_law (i : Fin k) : HasLaw (δ i) ν P := by
    refine ⟨((hL.measurable_eval (g i.succ).2).sub
      (hL.measurable_eval (g i.castSucc).2)).aemeasurable, ?_⟩
    have hle : (g i.castSucc : ℝ) ≤ (g i.succ : ℝ) :=
      NNReal.coe_le_coe.mpr (hg_mono (Nat.le_succ i))
    have hid := hL.identDistrib_sub (g i.castSucc).2 hle
    have hstep : (g i.succ : ℝ) - (g i.castSucc : ℝ) = s / (k : ℝ) := by
      change ((i + 1 : ℕ) : ℝ) * (s / (k : ℝ)) - ((i : ℕ) : ℝ) * (s / (k : ℝ)) = s / (k : ℝ)
      push_cast; ring
    refine hid.map_eq.trans ?_
    congr 2
  have hsum_eq : (∑ i : Fin k, δ i) = L s := by
    ext ω
    have h1 : (∑ i : Fin k, δ i ω) =
        ∑ i ∈ Finset.range k, (L (g (i + 1) : ℝ) ω - L (g i : ℝ) ω) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ L (g (i + 1) : ℝ) ω - L (g i : ℝ) ω) k]; rfl
    rw [Finset.sum_apply, h1, Finset.sum_range_sub (fun i : ℕ ↦ L (g i : ℝ) ω) k]
    have hg0 : (g 0 : ℝ) = 0 := by change ((0 : ℕ) : ℝ) * (s / (k : ℝ)) = 0; simp
    have hgk : (g k : ℝ) = s := by
      change ((k : ℕ) : ℝ) * (s / (k : ℝ)) = s
      exact mul_div_cancel₀ s (Nat.cast_ne_zero.mpr hk.ne')
    rw [hg0, hgk, hL.zero_apply ω, sub_zero]
  have hpow := hδ_ind.hasLaw_sum_convolutionPower hδ_law
  rw [hsum_eq, Fintype.card_fin] at hpow
  exact hpow.map_eq.symm

/-- Infinite divisibility of the OU stochastic convolution `ouIntegralProcess b L t` for any
càdlàg Lévy process `L`, `b : ℝ`, and `t ≥ 0` (`Sabino_NCTS.tex:401–402`). -/
theorem isInfinitelyDivisible_ouIntegralProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (b : ℝ) {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L) {t : ℝ} (ht : 0 ≤ t) :
    IsInfinitelyDivisible (Measure.map (ouIntegralProcess b L t) P) := by
  have hP := hL.isProbabilityMeasure
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hzero : Measure.map (ouIntegralProcess b L 0) P = Measure.dirac 0 := by
      rw [show ouIntegralProcess b L 0 = fun _ ↦ (0 : ℝ) from
        funext fun ω ↦ ouIntegralProcess_zero b (hL.zero_apply ω), Measure.map_const,
        measure_univ, one_smul]
    rw [hzero]
    exact isInfinitelyDivisible_dirac_zero
  · let g (n : ℕ) := linGrid 0 t le_rfl ht_pos.le n
    let Δ (n : ℕ) (j : Fin (n + 1)) (ω : Ω) : ℝ :=
      L (g n ((j : ℕ) + 1) : ℝ) ω - L (g n (j : ℕ) : ℝ) ω
    let Z (n : ℕ) (ω : Ω) : ℝ :=
      ouRightApprox b t n (fun k ↦ L (((k : ℝ) + 1) * t / ((n : ℝ) + 1)) ω)
    have hZ_meas (n : ℕ) : Measurable (Z n) :=
      (measurable_ouRightApprox b t n).comp
        (Measurable.of_eval fun _ ↦ hL.measurable_eval (by positivity))
    have hZ_ID (n : ℕ) : IsInfinitelyDivisible (P.map (Z n)) := by
      have hind := hL.hasIndepIncrements (n + 1) (fun k : Fin (n + 2) ↦ g n k)
        (fun _ _ hij ↦ monotone_linGrid 0 t le_rfl ht_pos.le n hij)
      have hΔ_meas (j : Fin (n + 1)) : Measurable (Δ n j) :=
        (hL.measurable_eval (g n _).2).sub (hL.measurable_eval (g n _).2)
      let W (j : Fin (n + 1)) (ω : Ω) : ℝ := ouDiscCoeff b t n j * Δ n j ω
      have hW_ind : iIndepFun W P :=
        hind.comp (fun j (x : ℝ) ↦ ouDiscCoeff b t n j * x) (fun j ↦ measurable_const_mul _)
      have hW_meas (j : Fin (n + 1)) : Measurable (W j) :=
        (hΔ_meas j).const_mul (ouDiscCoeff b t n j)
      have hW_ID (j : Fin (n + 1)) : IsInfinitelyDivisible (P.map (W j)) := by
        have hid := hL.identDistrib_sub (g n (j : ℕ)).2
          (NNReal.coe_le_coe.mpr (monotone_linGrid 0 t le_rfl ht_pos.le n (Nat.le_succ j)))
        have hstep : (g n ((j : ℕ) + 1) : ℝ) - (g n (j : ℕ) : ℝ) = t / ((n : ℝ) + 1) := by
          dsimp only [g]; rw [coe_linGrid, coe_linGrid]; push_cast; ring
        have hid_map : P.map (Δ n j) = P.map (L (t / ((n : ℝ) + 1))) := by
          rw [← hstep]; exact hid.map_eq
        have hW_map : P.map (W j) = (P.map (Δ n j)).map (fun x ↦ ouDiscCoeff b t n j * x) := by
          rw [Measure.map_map (measurable_const_mul _) (hΔ_meas j)]; rfl
        rw [hW_map, hid_map]
        exact isInfinitelyDivisible_const_mul
          (isInfinitelyDivisible_levyProcess hL (by positivity)) (ouDiscCoeff b t n j)
      have hZ_sum : Z n = fun ω ↦ ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))), W j ω :=
        funext fun ω ↦ ouRightApprox_eq_sum_ouDiscCoeff b ht_pos n (hL.zero_apply ω)
      rw [hZ_sum]
      exact isInfinitelyDivisible_finset_sum Finset.univ hW_ind hW_meas hW_ID
    let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) := EuclideanSpace.finOneEquivReal.symm
    have he_meas : Measurable e := e.continuous.measurable
    have he_symm_meas : Measurable e.symm := e.symm.continuous.measurable
    have hmZ : Measurable (ouIntegralProcess b L t) := measurable_ouIntegralProcess b hL ht
    have hprob_Z : IsProbabilityMeasure (P.map (ouIntegralProcess b L t)) :=
      (Measure.isProbabilityMeasure_map_iff hmZ.aemeasurable).mpr hP
    have hprob_Ze : IsProbabilityMeasure ((P.map (ouIntegralProcess b L t)).map e) :=
      (Measure.isProbabilityMeasure_map_iff he_meas.aemeasurable).mpr hprob_Z
    have hID_e : IsInfinitelyDivisible ((P.map (ouIntegralProcess b L t)).map e) := by
      refine isInfinitelyDivisible_of_tendsto_charFun (fun n ↦ (hZ_ID n).map
        e.toLinearMap.toAddMonoidHom he_meas) fun v ↦ ?_
      let u : ℝ := e.symm v
      have hcf_e (μ : Measure ℝ) [IsProbabilityMeasure μ] :
          charFun (μ.map e) v = charFun μ u := by
        rw [charFun_apply, integral_map he_meas.aemeasurable (by fun_prop), charFun_apply_real]
        refine integral_congr_ae (ae_of_all _ fun x ↦ congr_arg Complex.exp ?_)
        have hinner : inner ℝ (e x) v = x * u := by
          have h1 : inner ℝ (e x) v = inner ℝ (e.symm (e x)) (e.symm v) :=
            (e.symm.inner_map_map (e x) v).symm
          rw [h1, e.symm_apply_apply, Real.inner_apply]
        rw [hinner]; push_cast; ring
      have hprob_Zn (n : ℕ) : IsProbabilityMeasure (P.map (Z n)) :=
        (Measure.isProbabilityMeasure_map_iff (hZ_meas n).aemeasurable).mpr hP
      change Tendsto (fun n ↦ charFun ((P.map (Z n)).map e) v) atTop
        (𝓝 (charFun ((P.map (ouIntegralProcess b L t)).map e) v))
      simp_rw [fun n ↦ hcf_e (P.map (Z n)), hcf_e (P.map (ouIntegralProcess b L t))]
      have htend := tendsto_integral_exp_I_mul (P := P) hZ_meas
        (fun ω ↦ tendsto_ouRightApprox_ouIntegralProcess b (hL.isCadlag ω) ht_pos) u
      rw [charFun_map_eq_integral_cexp hmZ u]
      exact htend.congr fun n ↦ (charFun_map_eq_integral_cexp (hZ_meas n) u).symm
    have hback : ((P.map (ouIntegralProcess b L t)).map e).map e.symm =
        P.map (ouIntegralProcess b L t) := by
      rw [Measure.map_map he_symm_meas he_meas]
      simp [e.symm_comp_self]
    rw [← hback]
    exact hID_e.map e.symm.toLinearMap.toAddMonoidHom he_symm_meas

/-- For any stationary Lévy-driven OU process `ouProcess b X₀ L` (`0 < b`) with invariant law `μ`
and any `a ∈ (0, 1)`, the `a`-remainder `Measure.map (ouIntegralProcess b L (-Real.log a / b)) P`
is infinitely divisible. -/
theorem isInfinitelyDivisible_aRemainder_of_stationary_ouProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (b : ℝ) (hb : 0 < b) {L : ℝ → Ω → ℝ} (hL : IsLevyProcess P L)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    IsInfinitelyDivisible (Measure.map (ouIntegralProcess b L (-Real.log a / b)) P) :=
  isInfinitelyDivisible_ouIntegralProcess b hL
    (div_nonneg (neg_nonneg.mpr (Real.log_nonpos ha.1.le ha.2.le)) hb.le)

/-- Concrete specialization: the unit-Poisson OU stochastic convolution
`ouIntegralProcess b unitPoissonProcess t` has an infinitely divisible distribution for `t ≥ 0`. -/
theorem isInfinitelyDivisible_ouIntegralProcess_unitPoissonProcess (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    IsInfinitelyDivisible (Measure.map (ouIntegralProcess b unitPoissonProcess t)
      (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw)) :=
  isInfinitelyDivisible_ouIntegralProcess b
    (isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one).1 ht

end InfiniteDivisibilityOU

/-! ### 3. Non-Vacuity Witnesses and Section 2.3 Erratum -/

section Witnesses

private lemma charFun_brownianRealExtend_glued {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    ∫ ω, Complex.exp (Complex.I * u * brownianRealExtend gluedWienerProcess t ω)
      ∂stdWienerInfinitePi =
      Complex.exp (t * (-(u : ℂ) ^ 2 / 2)) := by
  have hW := isPreBrownianReal_gluedWienerProcess.isLevyProcess
    measurable_gluedWienerProcess continuous_gluedWienerProcess gluedWienerProcess_zero
  have hlaw : HasLaw (brownianRealExtend gluedWienerProcess t) (gaussianReal 0 t.toNNReal)
      stdWienerInfinitePi := by
    have h0 := isPreBrownianReal_gluedWienerProcess.hasLaw_eval t.toNNReal
    refine ⟨(hW.measurable_eval ht).aemeasurable, ?_⟩
    rw [show brownianRealExtend gluedWienerProcess t = gluedWienerProcess t.toNNReal from rfl]
    exact h0.map_eq
  rw [← charFun_map_eq_integral_cexp (hW.measurable_eval ht) u, hlaw.map_eq, charFun_gaussianReal]
  congr 1
  rw [Real.coe_toNNReal t ht]
  push_cast; ring

/-- Concrete non-vacuity witness for stationary OU invariant laws and `a`-remainders: for any
`b > 0`, taking `X₀ ~ gaussianReal 0 (Real.toNNReal (1 / (2 * b)))` independent of a standard
Brownian motion `W = brownianRealExtend gluedWienerProcess` produces a stationary Gaussian OU
process with invariant law `gaussianReal 0 (Real.toNNReal (1 / (2 * b)))`. -/
theorem exists_stationary_ouProcess_gaussian {b : ℝ} (hb : 0 < b) :
    let μ := gaussianReal 0 (Real.toNNReal (1 / (2 * b)))
    let P := μ.prod stdWienerInfinitePi
    let X₀ : ℝ × (ℕ → C(unitInterval, ℝ)) → ℝ := Prod.fst
    let W : ℝ → ℝ × (ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun t p ↦ brownianRealExtend gluedWienerProcess t p.2
    IsProbabilityMeasure P ∧ IsLevyProcess P W ∧ Measurable X₀ ∧
      IndepFun X₀ (fun p (u : ℝ≥0) ↦ W u p) P ∧ HasLaw X₀ μ P ∧
      (∀ t : ℝ, 0 ≤ t → Measure.map (ouProcess b X₀ W t) P = μ) ∧
      IsSelfDecomposable μ := by
  let μ := gaussianReal 0 (Real.toNNReal (1 / (2 * b)))
  let P := μ.prod stdWienerInfinitePi
  let X₀ : ℝ × (ℕ → C(unitInterval, ℝ)) → ℝ := Prod.fst
  let W : ℝ → ℝ × (ℕ → C(unitInterval, ℝ)) → ℝ :=
    fun t p ↦ brownianRealExtend gluedWienerProcess t p.2
  have hW0 : IsLevyProcess stdWienerInfinitePi (brownianRealExtend gluedWienerProcess) :=
    isPreBrownianReal_gluedWienerProcess.isLevyProcess
      measurable_gluedWienerProcess continuous_gluedWienerProcess gluedWienerProcess_zero
  have hW : IsLevyProcess P W :=
    hW0.comp_measurePreserving MeasureTheory.measurePreserving_snd
  have hX₀ : Measurable X₀ := measurable_fst
  have hind₀ : IndepFun X₀ (fun p (u : ℝ≥0) ↦ W u p) P :=
    indepFun_prod measurable_id (Measurable.of_eval fun u ↦ hW0.measurable_eval u.2)
  have hμ : HasLaw X₀ μ P :=
    ⟨measurable_fst.aemeasurable, by simp [X₀, P, Measure.map_fst_prod]⟩
  have hW_cf : ∀ t : ℝ, 0 ≤ t → ∀ u : ℝ,
      ∫ p, Complex.exp (Complex.I * u * W t p) ∂P = Complex.exp (t * (-(u : ℂ) ^ 2 / 2)) := by
    intro t ht u
    have hm : Measurable (fun ω ↦ Complex.exp (Complex.I * (u : ℂ) *
        (brownianRealExtend gluedWienerProcess t ω : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (hW0.measurable_eval ht)))
    have hmp : MeasurePreserving Prod.snd P stdWienerInfinitePi :=
      MeasureTheory.measurePreserving_snd
    dsimp only [W]
    rw [← integral_map hmp.measurable.aemeasurable hm.aestronglyMeasurable,
      hmp.map_eq, charFun_brownianRealExtend_glued ht u]
  have hstat : ∀ t : ℝ, 0 ≤ t → Measure.map (ouProcess b X₀ W t) P = μ := by
    rw [isStationaryLaw_ouProcess_iff b hW hX₀ hind₀ hμ]
    intro t ht u
    have hψ : Continuous (fun x : ℝ ↦ -(x : ℂ) ^ 2 / 2) := by fun_prop
    have hZ_cf : charFun (Measure.map (ouIntegralProcess b W t) P) u =
        Complex.exp (∫ r in (0 : ℝ)..t, -((u * Real.exp (-b * r) : ℝ) : ℂ) ^ 2 / 2) := by
      rw [charFun_map_eq_integral_cexp (measurable_ouIntegralProcess b hW ht) u]
      exact charFun_ouIntegralProcess b hW hψ hW_cf ht u
    have hint : (∫ r in (0 : ℝ)..t, -((u * Real.exp (-b * r) : ℝ) : ℂ) ^ 2 / 2) =
        -((u : ℂ) ^ 2 / (4 * (b : ℂ))) * (1 - Real.exp (-2 * b * t)) := by
      have hreal : (∫ r in (0 : ℝ)..t, -((u * Real.exp (-b * r)) ^ 2 / 2)) =
          -(u ^ 2 / (4 * b)) * (1 - Real.exp (-2 * b * t)) := by
        have hint_exp := integral_mul_exp_neg_mul_sub (2 * b) 0 t
        have hsub : (∫ r in (0 : ℝ)..t, Real.exp (-(2 * b) * (t - r))) =
            ∫ r in (0 : ℝ)..t, Real.exp (-(2 * b) * r) := by
          simpa only [sub_self, sub_zero] using
            intervalIntegral.integral_comp_sub_left (fun r ↦ Real.exp (-(2 * b) * r)) t
              (a := 0) (b := t)
        have heq : (fun r : ℝ ↦ -((u * Real.exp (-b * r)) ^ 2 / 2)) =
            fun r : ℝ ↦ -(u ^ 2 / (4 * b)) * ((2 * b) * Real.exp (-(2 * b) * r)) := by
          ext r
          have hb_ne : b ≠ 0 := hb.ne'
          have hexp : (Real.exp (-b * r)) ^ 2 = Real.exp (-(2 * b) * r) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          rw [mul_pow, hexp]
          field_simp [hb_ne]
          ring
        have h1 : 2 * b * (∫ r in (0 : ℝ)..t, Real.exp (-(2 * b) * r)) =
            1 - Real.exp (-2 * b * t) := by
          rw [← hsub, ← intervalIntegral.integral_const_mul, hint_exp, sub_zero]
          congr 2; ring
        rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h1]
      have hofReal : (∫ r in (0 : ℝ)..t, -((u * Real.exp (-b * r) : ℝ) : ℂ) ^ 2 / 2) =
          ((∫ r in (0 : ℝ)..t, -((u * Real.exp (-b * r)) ^ 2 / 2) : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        refine intervalIntegral.integral_congr fun r _ ↦ ?_
        push_cast; ring
      rw [hofReal, hreal]
      push_cast; rfl
    rw [hZ_cf, hint, charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    have hnn : ((Real.toNNReal (1 / (2 * b)) : ℝ≥0) : ℝ) = 1 / (2 * b) :=
      Real.coe_toNNReal _ (by positivity)
    rw [hnn]
    have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have hexp2 : (Complex.exp (-(b : ℂ) * (t : ℂ))) ^ 2 = Complex.exp (-2 * (b : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    push_cast
    symm
    calc ((u : ℂ) * Complex.exp (-(b : ℂ) * (t : ℂ))) * (0 : ℂ) * Complex.I -
          (1 / (2 * (b : ℂ))) * ((u : ℂ) * Complex.exp (-(b : ℂ) * (t : ℂ))) ^ 2 / 2 +
          -((u : ℂ) ^ 2 / (4 * (b : ℂ))) * (1 - Complex.exp (-2 * (b : ℂ) * (t : ℂ)))
        = -((u : ℂ) ^ 2 / (4 * (b : ℂ))) * (Complex.exp (-(b : ℂ) * (t : ℂ))) ^ 2 -
          ((u : ℂ) ^ 2 / (4 * (b : ℂ))) * (1 - Complex.exp (-2 * (b : ℂ) * (t : ℂ))) := by
            ring
      _ = -((u : ℂ) ^ 2 / (4 * (b : ℂ))) * Complex.exp (-2 * (b : ℂ) * (t : ℂ)) -
          ((u : ℂ) ^ 2 / (4 * (b : ℂ))) * (1 - Complex.exp (-2 * (b : ℂ) * (t : ℂ))) := by
            rw [hexp2]
      _ = (u : ℂ) * (0 : ℂ) * Complex.I - (1 / (2 * (b : ℂ))) * (u : ℂ) ^ 2 / 2 := by
            ring
  exact ⟨inferInstance, hW, hX₀, hind₀, hμ, hstat,
    isSelfDecomposable_of_stationary_ouProcess hb hW hX₀ hind₀ hμ hstat⟩

/-- Characteristic function of the canonical unit-rate Poisson process `unitPoissonProcess` at
time `t ≥ 0`: `E[exp(i u N(t))] = exp(t * (exp(i u) - 1))`. -/
theorem charFun_unitPoissonProcess {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    ∫ ω, Complex.exp (Complex.I * u * unitPoissonProcess t ω)
      ∂(((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw) =
      Complex.exp (t * (Complex.exp (Complex.I * u) - 1)) := by
  have hL : IsLevyProcess
      (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw)
      unitPoissonProcess :=
    (isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one).1
  rw [← charFun_map_eq_integral_cexp (hL.measurable_eval ht) u,
    (hasLaw_unitPoissonProcess ht).map_eq, charFun_map_cast_poissonMeasure,
    Real.coe_toNNReal t ht]
  simp only [mul_comm (u : ℂ) Complex.I]

/-- Log-characteristic function of `ouIntegralProcess b unitPoissonProcess` driven by the
canonical unit Poisson process. -/
theorem charFun_ouIntegralProcess_unitPoissonProcess (b : ℝ) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    ∫ ω, Complex.exp (Complex.I * u * ouIntegralProcess b unitPoissonProcess t ω)
      ∂(((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw) =
      Complex.exp
        (∫ r in (0 : ℝ)..t, (Complex.exp (Complex.I * (u * Real.exp (-b * r))) - 1)) := by
  refine (charFun_ouIntegralProcess b
    (isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one).1
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)) - 1)
    (fun s hs v ↦ charFun_unitPoissonProcess hs v) ht u).trans ?_
  congr 1; exact intervalIntegral.integral_congr fun r _ ↦ by push_cast; rfl

/-- Log-characteristic function of the unit-Poisson-driven Ornstein–Uhlenbeck process starting at
`x₀ : ℝ`. -/
theorem charFun_ouProcess_unitPoissonProcess (b x₀ : ℝ) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    ∫ ω, Complex.exp (Complex.I * u * ouProcess b (fun _ ↦ x₀) unitPoissonProcess t ω)
      ∂(((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw) =
      Complex.exp (Complex.I * u * x₀ * Real.exp (-b * t) +
        ∫ r in (0 : ℝ)..t, (Complex.exp (Complex.I * (u * Real.exp (-b * r))) - 1)) := by
  refine (charFun_ouProcess_given_init b
    (isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one).1
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (Complex.I * (x : ℂ)) - 1)
    (fun s hs v ↦ charFun_unitPoissonProcess hs v) x₀ ht u).trans ?_
  congr 2; exact intervalIntegral.integral_congr fun r _ ↦ by push_cast; rfl

/-- Nontriviality witness: the unit-Poisson-driven OU process `ouProcess 1 (fun _ ↦ 0)
unitPoissonProcess 1` is nonzero with strictly positive probability. -/
theorem exists_ouProcess_unitPoissonProcess_nontrivial :
    0 < (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw)
      {ω | ouProcess 1 (fun _ ↦ 0) unitPoissonProcess 1 ω ≠ 0} := by
  have hsub := isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one
  refine lt_of_lt_of_le unitPoissonLaw_half_eq_one_pos (measure_mono fun ω (hω : _ = 1) ↦ ?_)
  simp only [mem_ofPred_eq]
  have h1 : 1 ≤ unitPoissonProcess 1 ω :=
    calc (1 : ℝ) = unitPoissonProcess (1 / 2) ω := hω.symm
      _ ≤ unitPoissonProcess 1 ω := hsub.monotoneOn ω (by norm_num) (by norm_num) (by norm_num)
  have hint_le : (∫ s in (0 : ℝ)..1, Real.exp (-1 * (1 - s)) * unitPoissonProcess s ω) ≤
      (∫ s in (0 : ℝ)..1, Real.exp (-1 * (1 - s))) * unitPoissonProcess 1 ω := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_exp_mul_of_isCadlag 1 (hsub.1.isCadlag ω) zero_le_one)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-1 * (1 - s)) *
        unitPoissonProcess 1 ω).intervalIntegrable 0 1) fun s hs ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (hsub.monotoneOn ω (mem_Ici.mpr hs.1) (mem_Ici.mpr zero_le_one) hs.2) (Real.exp_nonneg _)
  have hint_exp : (∫ s in (0 : ℝ)..1, Real.exp (-1 * (1 - s))) = 1 - Real.exp (-1) := by
    have h := integral_mul_exp_neg_mul_sub 1 0 1
    simp only [one_mul, sub_zero, mul_one] at h; exact h
  have hpos : 0 < ouProcess 1 (fun _ ↦ 0) unitPoissonProcess 1 ω := by
    rw [ouProcess_def, ouIntegralProcess_def]
    simp only [zero_mul, zero_add, one_mul]; nlinarith [hint_le, hint_exp, Real.exp_pos (-1 : ℝ)]
  exact hpos.ne'

private lemma sq_div_four_le_one_sub_cos {u : ℝ} (hu : |u| ≤ 1) :
    u ^ 2 / 4 ≤ 1 - Real.cos u := by
  have h1 : Real.cos u = Real.cos (2 * (|u| / 2)) := by
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cos_abs]
  have h0 : 0 ≤ |u| / 2 := div_nonneg (abs_nonneg u) zero_le_two
  have h2 : (3 / 4 : ℝ) * (|u| / 2) ≤ Real.sin (|u| / 2) := by
    nlinarith [Real.sin_ge_sub_cube h0, mul_nonneg h0 (by nlinarith : 0 ≤ 1 - (|u| / 2) ^ 2)]
  nlinarith [Real.sin_sq_eq_half_sub (|u| / 2), pow_le_pow_left₀ (by positivity) h2 2, sq_abs u, h1]

private lemma norm_charFun_ouIntegralProcess_unitPoisson_one_lt_one {w : ℝ} (hw0 : w ≠ 0)
    (hw1 : |w| ≤ 1) :
    ‖charFun (Measure.map (ouIntegralProcess 1 unitPoissonProcess 1)
      (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw)) w‖ < 1 := by
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw
  have hL : IsLevyProcess P unitPoissonProcess :=
    (isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one).1
  have hmZ1 : Measurable (ouIntegralProcess 1 unitPoissonProcess 1) :=
    measurable_ouIntegralProcess 1 hL zero_le_one
  have hcf_formula : charFun (P.map (ouIntegralProcess 1 unitPoissonProcess 1)) w =
      Complex.exp
        (∫ r in (0 : ℝ)..1, (Complex.exp (Complex.I * (w * Real.exp (-1 * r))) - 1)) := by
    rw [charFun_map_eq_integral_cexp hmZ1 w]
    exact charFun_ouIntegralProcess_unitPoissonProcess 1 zero_le_one w
  have hint_re_eq :
      (∫ r in (0 : ℝ)..1, (Complex.exp (Complex.I * (w * Real.exp (-1 * r))) - 1)).re =
      ∫ r in (0 : ℝ)..1, (Real.cos (w * Real.exp (-1 * r)) - 1) := by
    rw [← RCLike.re_to_complex, ← intervalIntegral.intervalIntegral_re
      ((by fun_prop : Continuous fun r : ℝ ↦
        Complex.exp (Complex.I * (w * Real.exp (-1 * r))) - 1).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    change (Complex.exp (Complex.I * (w * Real.exp (-1 * r))) - 1).re = _
    rw [Complex.sub_re, Complex.one_re, ← Complex.ofReal_mul, mul_comm Complex.I,
      Complex.exp_ofReal_mul_I_re]
  have hint_neg : (∫ r in (0 : ℝ)..1, (Real.cos (w * Real.exp (-1 * r)) - 1)) < 0 := by
    let c : ℝ := -((w * Real.exp (-1)) ^ 2 / 4)
    have hc_neg : c < 0 := by
      dsimp [c]; nlinarith [sq_pos_of_ne_zero (mul_ne_zero hw0 (Real.exp_pos (-1 : ℝ)).ne')]
    have hle : (∫ r in (0 : ℝ)..1, (Real.cos (w * Real.exp (-1 * r)) - 1)) ≤
        ∫ _ in (0 : ℝ)..1, c := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous fun r : ℝ ↦
          Real.cos (w * Real.exp (-1 * r)) - 1).intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1) fun r hr ↦ ?_
      have hexp_ge : Real.exp (-1) ≤ Real.exp (-1 * r) :=
        Real.exp_le_exp.mpr (by linarith [hr.2])
      have hexp_le : Real.exp (-1 * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hr.1])
      have habs : |w * Real.exp (-1 * r)| ≤ 1 := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        nlinarith [hw1, Real.exp_pos (-1 : ℝ), Real.exp_pos (-1 * r)]
      have hsq : (w * Real.exp (-1)) ^ 2 ≤ (w * Real.exp (-1 * r)) ^ 2 := by
        have h1 : |w * Real.exp (-1)| ≤ |w * Real.exp (-1 * r)| := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left hexp_ge (abs_nonneg w)
        nlinarith [sq_abs (w * Real.exp (-1)), sq_abs (w * Real.exp (-1 * r)),
          abs_nonneg (w * Real.exp (-1))]
      dsimp [c]; linarith [sq_div_four_le_one_sub_cos habs]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hle
    exact hle.trans_lt hc_neg
  rw [hcf_formula, Complex.norm_exp, hint_re_eq]
  exact Real.exp_lt_one_iff.mpr hint_neg

/-- Negative witness: the stochastic convolution `ouIntegralProcess 1 unitPoissonProcess` does not
have stationary increments and therefore is not a Lévy process. -/
theorem not_isLevyProcess_ouIntegralProcess_unitPoissonProcess :
    ¬ IsLevyProcess
      (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw)
      (ouIntegralProcess 1 unitPoissonProcess) := by
  intro hZ
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw
  have hL : IsLevyProcess P unitPoissonProcess :=
    (isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one).1
  let Z := ouIntegralProcess 1 unitPoissonProcess
  have hid := hZ.identDistrib_sub (s := 1) (t := 2) zero_le_one (by norm_num)
  have hmap_eq : P.map (fun ω ↦ Z 2 ω - Z 1 ω) = P.map (Z 1) := by
    have h := hid.map_eq; rw [show (2 : ℝ) - 1 = 1 by norm_num] at h; exact h
  have hZ2 : (fun ω ↦ Z 2 ω - Z 1 ω) =
      fun ω ↦ (Real.exp (-1) - 1) * Z 1 ω + ouIncrement 1 unitPoissonProcess 1 2 ω := by
    ext ω
    have hadd := ouIntegralProcess_add 1 (hL.isCadlag ω) zero_le_one (by norm_num : (1 : ℝ) ≤ 2)
    dsimp [Z]; rw [hadd, show (-1 : ℝ) * (2 - 1) = -1 by norm_num]; ring
  have hind := indepFun_ouProcess_ouIncrement 1 hL (measurable_const (a := (0 : ℝ)))
    (indepFun_const_left 0 _) zero_le_one (by norm_num : (1 : ℝ) ≤ 2)
  rw [show ouProcess 1 (fun _ ↦ 0) unitPoissonProcess 1 = Z 1 from
    by ext ω; simp [ouProcess_def, Z]] at hind
  have hind' : IndepFun (fun ω ↦ (Real.exp (-1) - 1) * Z 1 ω)
      (ouIncrement 1 unitPoissonProcess 1 2) P :=
    hind.comp (measurable_const_mul _) measurable_id
  have hmZ1 : Measurable (Z 1) := measurable_ouIntegralProcess 1 hL zero_le_one
  have hmInc : Measurable (ouIncrement 1 unitPoissonProcess 1 2) :=
    measurable_ouIncrement 1 hL zero_le_one (by norm_num)
  have hid_inc := identDistrib_ouIncrement 1 hL zero_le_one (by norm_num : (1 : ℝ) ≤ 2)
  have hcf_eq : charFun (P.map (Z 1)) (Real.exp (-1) - 1) * charFun (P.map (Z 1)) 1 =
      charFun (P.map (Z 1)) 1 := by
    have h1 := congrArg (fun μ ↦ charFun μ 1) hmap_eq
    rw [hZ2, hind'.charFun_map_fun_add_eq_mul (hmZ1.const_mul _).aemeasurable
      hmInc.aemeasurable, Pi.mul_apply, charFun_map_mul_comp hmZ1.aemeasurable _ 1, mul_one,
      hid_inc.map_eq, show (2 : ℝ) - 1 = 1 by norm_num] at h1
    exact h1
  have hcf_formula (w : ℝ) : charFun (P.map (Z 1)) w =
      Complex.exp (∫ r in (0 : ℝ)..1, (Complex.exp (Complex.I * (w * Real.exp (-1 * r))) - 1)) := by
    rw [charFun_map_eq_integral_cexp hmZ1 w]
    exact charFun_ouIntegralProcess_unitPoissonProcess 1 zero_le_one w
  have hnorm1 : ‖charFun (P.map (Z 1)) 1‖ ≠ 0 := by
    rw [hcf_formula 1, Complex.norm_exp]; exact (Real.exp_pos _).ne'
  have hnorm_v : ‖charFun (P.map (Z 1)) (Real.exp (-1) - 1)‖ = 1 := by
    have h := congrArg norm hcf_eq; rw [norm_mul] at h
    exact mul_right_cancel₀ hnorm1 (h.trans (one_mul _).symm)
  let v : ℝ := Real.exp (-1) - 1
  have hv_lt : v < 0 := sub_lt_zero.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have habs_v : |v| ≤ 1 := by
    rw [abs_of_neg hv_lt]
    linarith [Real.exp_pos (-1 : ℝ), Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hlt := norm_charFun_ouIntegralProcess_unitPoisson_one_lt_one hv_lt.ne habs_v
  exact hlt.ne hnorm_v

/-- Erratum witness (`Sabino_NCTS.tex:384`): the stochastic convolution
`ouIntegralProcess 1 unitPoissonProcess` does not have independent increments
(`HasIndepIncrements`), contradicting the claim in Section 2.3 (`Sabino_NCTS.tex:384`) that
`Z(·)` is an additive process. -/
theorem not_hasIndepIncrements_ouIntegralProcess_unitPoissonProcess :
    ¬ HasIndepIncrements (fun t : ℝ≥0 ↦ ouIntegralProcess 1 unitPoissonProcess (t : ℝ))
      (((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw) := by
  intro hInd
  let P := ((volume.restrict (Ioi (0 : ℝ))).prod (Measure.dirac (1 : ℝ))).poissonLaw
  have hL : IsLevyProcess P unitPoissonProcess :=
    (isSubordinator_prmSubordinator isSubordinatorLevyMeasure_dirac_one).1
  let Z : ℝ → Measure (ℝ × ℝ) → ℝ := ouIntegralProcess 1 unitPoissonProcess
  have h012 := hInd.indepFun_sub_sub (r := (0 : ℝ≥0)) (s := 1) (t := 2) zero_le_one
    (by norm_num)
  have hZ0 : (fun ω ↦ Z 1 ω - Z 0 ω) = Z 1 := by
    ext ω; dsimp [Z]; rw [ouIntegralProcess_zero 1 (hL.zero_apply ω), sub_zero]
  change IndepFun (fun ω ↦ Z 1 ω - Z 0 ω) (fun ω ↦ Z 2 ω - Z 1 ω) P at h012
  rw [hZ0] at h012
  let a : ℝ := Real.exp (-1) - 1
  have ha_lt : a < 0 := sub_lt_zero.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have ha_ne : a ≠ 0 := ha_lt.ne
  let I : Measure (ℝ × ℝ) → ℝ := ouIncrement 1 unitPoissonProcess 1 2
  have hZ2 : (fun ω ↦ Z 2 ω - Z 1 ω) = fun ω ↦ a * Z 1 ω + I ω := by
    ext ω
    have hadd := ouIntegralProcess_add 1 (hL.isCadlag ω) zero_le_one (by norm_num : (1 : ℝ) ≤ 2)
    dsimp [Z, a, I]; rw [hadd, show (-1 : ℝ) * (2 - 1) = -1 by norm_num]; ring
  rw [hZ2] at h012
  have hind_ZI : IndepFun (Z 1) I P := by
    have h := indepFun_ouProcess_ouIncrement 1 hL (measurable_const (a := (0 : ℝ)))
      (indepFun_const_left 0 _) zero_le_one (by norm_num : (1 : ℝ) ≤ 2)
    rwa [show ouProcess 1 (fun _ ↦ 0) unitPoissonProcess 1 = Z 1 from
      by ext ω; rw [ouProcess_def, zero_mul, zero_add]] at h
  have hmZ1 : Measurable (Z 1) := measurable_ouIntegralProcess 1 hL zero_le_one
  have hmI : Measurable I := measurable_ouIncrement 1 hL zero_le_one (by norm_num)
  have hid_inc : P.map I = P.map (Z 1) := by
    have h := (identDistrib_ouIncrement 1 hL zero_le_one (by norm_num : (1 : ℝ) ≤ 2)).map_eq
    simpa [Z, I, show (2 : ℝ) - 1 = 1 by norm_num] using h
  have hcf_eq (s t : ℝ) :
      charFun (P.map (Z 1)) (s + t * a) =
        charFun (P.map (Z 1)) s * charFun (P.map (Z 1)) (t * a) := by
    have hcomb :=
      (h012.comp (measurable_const_mul s) (measurable_const_mul t)).charFun_map_fun_add_eq_mul
        (hmZ1.const_mul s).aemeasurable
        (by fun_prop : Measurable fun ω ↦ t * (a * Z 1 ω + I ω)).aemeasurable
    have hadd1 : (fun ω ↦ s * Z 1 ω + t * (a * Z 1 ω + I ω)) =
        fun ω ↦ (s + t * a) * Z 1 ω + t * I ω := by
      ext ω; ring
    have hadd2 : (fun ω ↦ t * (a * Z 1 ω + I ω)) =
        fun ω ↦ (t * a) * Z 1 ω + t * I ω := by
      ext ω; ring
    have hind1 : IndepFun (fun ω ↦ (s + t * a) * Z 1 ω) (fun ω ↦ t * I ω) P :=
      hind_ZI.comp (measurable_const_mul _) (measurable_const_mul _)
    have hind2 : IndepFun (fun ω ↦ (t * a) * Z 1 ω) (fun ω ↦ t * I ω) P :=
      hind_ZI.comp (measurable_const_mul _) (measurable_const_mul _)
    have hlhs := congr_fun (hind1.charFun_map_fun_add_eq_mul
      (hmZ1.const_mul (s + t * a)).aemeasurable (hmI.const_mul t).aemeasurable) 1
    have hrhs := congr_fun (hind2.charFun_map_fun_add_eq_mul
      (hmZ1.const_mul (t * a)).aemeasurable (hmI.const_mul t).aemeasurable) 1
    have h0 := congr_fun hcomb 1
    rw [hadd1] at h0
    rw [hlhs, Pi.mul_apply, Pi.mul_apply] at h0
    have hterm2 : charFun (P.map (fun ω ↦ t * (a * Z 1 ω + I ω))) 1 =
        charFun (P.map (Z 1)) (t * a) * charFun (P.map I) t := by
      rw [hadd2, hrhs, Pi.mul_apply, charFun_map_mul_comp hmZ1.aemeasurable (t * a) 1,
        charFun_map_mul_comp hmI.aemeasurable t 1, mul_one, mul_one]
    rw [charFun_map_mul_comp hmZ1.aemeasurable s 1,
      charFun_map_mul_comp hmZ1.aemeasurable (s + t * a) 1,
      charFun_map_mul_comp hmI.aemeasurable t 1, hterm2, hid_inc, mul_one] at h0
    have hne : charFun (P.map (Z 1)) t ≠ 0 := by
      rw [charFun_map_eq_integral_cexp hmZ1 t,
        charFun_ouIntegralProcess_unitPoissonProcess 1 zero_le_one t]
      exact Complex.exp_ne_zero _
    simp only [mul_one] at h0
    exact mul_right_cancel₀ hne (by rw [h0]; ring)
  have hspec := hcf_eq (-1) (1 / a)
  have hprob_Z1 : IsProbabilityMeasure (P.map (Z 1)) :=
    (Measure.isProbabilityMeasure_map_iff hmZ1.aemeasurable).mpr hL.isProbabilityMeasure
  rw [div_mul_cancel₀ 1 ha_ne, neg_add_cancel, charFun_zero, probReal_univ,
    Complex.ofReal_one] at hspec
  have hnorm1 : ‖charFun (P.map (Z 1)) 1‖ = 1 := by
    have h1 := congrArg norm hspec.symm
    rw [norm_mul, charFun_neg, Complex.norm_conj, norm_one] at h1
    nlinarith [norm_nonneg (charFun (P.map (Z 1)) 1)]
  exact (norm_charFun_ouIntegralProcess_unitPoisson_one_lt_one one_ne_zero (by norm_num)).ne
    hnorm1

end Witnesses

end Papers.arxiv_2105_03071
